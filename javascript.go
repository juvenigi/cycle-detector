// JavaScript and TypeScript scanner implementation. Only ESM import
// declarations are considered; CommonJS require() calls are ignored.
package main

import (
	"context"
	"crypto/rand"
	"encoding/hex"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"io/fs"
	"log/slog"
	"net"
	"net/http"
	"os"
	"os/exec"
	"os/signal"
	"path/filepath"
	"runtime"
	"sort"
	"strings"
	"sync"
	"time"
)

type esmImport struct {
	Specifier string
	Line      int
	TypeOnly  bool
}

type jsSourceFile struct {
	Path         string
	Canonical    string
	Root         string
	Package      string
	ManifestName string
	ManifestDir  string
	Aliases      []jsPathAlias
	Imports      []esmImport
}

type jsPackageManifest struct {
	Name string
	Dir  string
}

type jsPathAlias struct {
	Pattern       string
	TargetPattern string
	ConfigDir     string
	BaseDir       string
}

type jsDependencyEvidence struct {
	From      string
	To        string
	File      string
	Line      int
	Specifier string
	TypeOnly  bool
}

type jsInternalViolation struct {
	Importer        string
	ImportedPackage string
	ImportedPath    string
	RequiredScope   string
	File            string
	Line            int
}

type jsPackageGraph map[string]map[string][]jsDependencyEvidence

type jsProcessor struct {
	roots           []string
	excluded        map[string]bool
	internalName    string
	includeTypes    bool
	quiet           bool
	packageOrder    bool
	graphView       bool
	graphServerPort int
	graphNoOpen     bool
}

func javascriptMain(options scannerOptions) int {
	if strings.TrimSpace(options.InternalName) == "" || strings.ContainsAny(options.InternalName, "/\\") {
		slog.Error("-internal-name must be one non-empty JavaScript package segment")
		return 2
	}
	processor := jsProcessor{
		roots:           options.Roots,
		excluded:        jsExcludedDirectories(options.Excludes),
		internalName:    options.InternalName,
		includeTypes:    options.IncludeTypes,
		quiet:           options.Quiet,
		packageOrder:    options.PackageOrder,
		graphView:       options.GraphView,
		graphServerPort: options.GraphServerPort,
		graphNoOpen:     options.GraphNoOpen,
	}
	return processor.process()
}

func (processor jsProcessor) process() int {
	files, packages, scanErrs := scanJavaScriptRoots(processor.roots, processor.excluded)
	if len(scanErrs) > 0 {
		for _, err := range scanErrs {
			slog.Error("scan error", "error", err)
		}
		return 2
	}

	graph, violations := buildJavaScriptGraph(files, packages, processor.internalName, processor.includeTypes)
	cycles := jsCyclicComponents(graph)
	if !processor.quiet {
		slog.Info("scan complete", "javascript_typescript_files", len(files), "packages", len(packages), "type_imports", processor.includeTypes)
	}

	printJSInternalViolations(violations)
	printJSCycles(cycles, graph)
	if processor.packageOrder {
		layers, blocked := jsDependencyLayers(graph)
		printJSPackageOrder(layers, blocked, graph)
	}

	exitCode := 0
	if len(violations) == 0 && len(cycles) == 0 {
		slog.Info("OK: no package cycles or internal-package violations found.")
	} else {
		slog.Info("FAILED", "internal_package_violations", len(violations), "cyclic_components", len(cycles))
		exitCode = 1
	}

	if processor.graphView {
		payload := makeJSGraphPayload(len(files), packages, graph, violations, cycles, processor.internalName)
		if err := serveJSGraph(payload, processor.graphServerPort, processor.graphNoOpen); err != nil {
			slog.Error("graph error", "error", err)
			return 2
		}
	}
	return exitCode
}

func jsExcludedDirectories(excludes []string) map[string]bool {
	excluded := map[string]bool{
		".git":             true,
		".idea":            true,
		".cache":           true,
		".next":            true,
		".nuxt":            true,
		".output":          true,
		".parcel-cache":    true,
		".svelte-kit":      true,
		".turbo":           true,
		".vite":            true,
		".yarn":            true,
		"bower_components": true,
		"build":            true,
		"coverage":         true,
		"dist":             true,
		"node_modules":     true,
		"out":              true,
	}
	for _, name := range excludes {
		excluded[name] = true
	}
	return excluded
}

type jsDiscoveredSource struct {
	Path      string
	Canonical string
	Root      string
}

func scanJavaScriptRoots(roots []string, excluded map[string]bool) ([]jsSourceFile, map[string][]jsSourceFile, []error) {
	var sources []jsDiscoveredSource
	var errs []error
	manifestByDir := make(map[string]jsPackageManifest)
	seenFiles := make(map[string]bool)
	seenManifests := make(map[string]bool)
	seenConfigs := make(map[string]bool)
	var aliases []jsPathAlias

	for _, root := range roots {
		absoluteRoot, err := filepath.Abs(root)
		if err != nil {
			errs = append(errs, fmt.Errorf("resolve root %q: %w", root, err))
			continue
		}
		info, err := os.Stat(absoluteRoot)
		if err != nil {
			errs = append(errs, fmt.Errorf("stat root %q: %w", root, err))
			continue
		}
		if !info.IsDir() {
			errs = append(errs, fmt.Errorf("root %q is not a directory", root))
			continue
		}
		ancestorAliases, ancestorErrs := discoverJSAncestorMetadata(absoluteRoot, manifestByDir, seenManifests, seenConfigs)
		aliases = append(aliases, ancestorAliases...)
		errs = append(errs, ancestorErrs...)
		err = filepath.WalkDir(absoluteRoot, func(path string, entry fs.DirEntry, walkErr error) error {
			if walkErr != nil {
				return walkErr
			}
			if entry.IsDir() {
				if path != absoluteRoot && excluded[entry.Name()] {
					return filepath.SkipDir
				}
				return nil
			}

			canonical := jsCanonicalPath(path)
			if entry.Name() == "package.json" {
				if seenManifests[canonical] {
					return nil
				}
				seenManifests[canonical] = true
				manifest, err := readJSPackageManifest(path)
				if err != nil {
					return err
				}
				manifestByDir[jsCanonicalPath(filepath.Dir(path))] = manifest
				return nil
			}
			if isJSTSConfig(entry.Name()) {
				if seenConfigs[canonical] {
					return nil
				}
				seenConfigs[canonical] = true
				configAliases, err := readJSPathAliases(path)
				if err != nil {
					return err
				}
				aliases = append(aliases, configAliases...)
				return nil
			}
			if !isJavaScriptSource(entry.Name()) || seenFiles[canonical] {
				return nil
			}
			seenFiles[canonical] = true
			sources = append(sources, jsDiscoveredSource{Path: path, Canonical: canonical, Root: filepath.Clean(absoluteRoot)})
			return nil
		})
		if err != nil {
			errs = append(errs, fmt.Errorf("walk root %q: %w", root, err))
		}
	}

	if len(errs) > 0 {
		return nil, nil, errs
	}

	packageDirs := make(map[string]string)
	var files []jsSourceFile
	packages := make(map[string][]jsSourceFile)
	for _, source := range sources {
		sourceDir := filepath.Dir(source.Canonical)
		manifest, hasManifest := nearestJSManifest(sourceDir, manifestByDir)
		applicableAliases := applicableJSPathAliases(source.Canonical, aliases)
		packageName, aliased := jsAliasedPackageName(sourceDir, applicableAliases)
		if !aliased && hasManifest {
			packageName = jsManifestDirectoryPackageName(manifest, sourceDir)
		}
		if !aliased && !hasManifest {
			packageName = jsImplicitDirectoryPackageName(source.Root, sourceDir)
		}

		if previousDir, duplicate := packageDirs[packageName]; duplicate && previousDir != sourceDir {
			errs = append(errs, fmt.Errorf("source package name %q refers to both %q and %q", packageName, previousDir, sourceDir))
			continue
		}
		packageDirs[packageName] = sourceDir

		imports, err := parseESMImports(source.Path)
		if err != nil {
			errs = append(errs, err)
			continue
		}
		file := jsSourceFile{
			Path:      source.Path,
			Canonical: source.Canonical,
			Root:      source.Root,
			Package:   packageName,
			Aliases:   applicableAliases,
			Imports:   imports,
		}
		if hasManifest {
			file.ManifestName = manifest.Name
			file.ManifestDir = manifest.Dir
		}
		files = append(files, file)
		packages[packageName] = append(packages[packageName], file)
	}
	if len(errs) > 0 {
		return nil, nil, errs
	}

	sort.Slice(files, func(i, j int) bool { return files[i].Path < files[j].Path })
	for name := range packages {
		sort.Slice(packages[name], func(i, j int) bool { return packages[name][i].Path < packages[name][j].Path })
	}
	return files, packages, nil
}

func discoverJSAncestorMetadata(
	root string,
	manifests map[string]jsPackageManifest,
	seenManifests map[string]bool,
	seenConfigs map[string]bool,
) ([]jsPathAlias, []error) {
	var aliases []jsPathAlias
	var errs []error
	for current := filepath.Clean(root); ; current = filepath.Dir(current) {
		manifestPath := filepath.Join(current, "package.json")
		if info, err := os.Stat(manifestPath); err == nil && !info.IsDir() {
			canonical := jsCanonicalPath(manifestPath)
			if !seenManifests[canonical] {
				seenManifests[canonical] = true
				manifest, readErr := readJSPackageManifest(manifestPath)
				if readErr != nil {
					errs = append(errs, readErr)
				} else {
					manifests[manifest.Dir] = manifest
				}
			}
		} else if err != nil && !errors.Is(err, fs.ErrNotExist) {
			errs = append(errs, fmt.Errorf("stat %q: %w", manifestPath, err))
		}

		configPath := filepath.Join(current, "tsconfig.json")
		if info, err := os.Stat(configPath); err == nil && !info.IsDir() {
			canonical := jsCanonicalPath(configPath)
			if !seenConfigs[canonical] {
				seenConfigs[canonical] = true
				configAliases, readErr := readJSPathAliases(configPath)
				if readErr != nil {
					errs = append(errs, readErr)
				} else {
					aliases = append(aliases, configAliases...)
				}
			}
		} else if err != nil && !errors.Is(err, fs.ErrNotExist) {
			errs = append(errs, fmt.Errorf("stat %q: %w", configPath, err))
		}

		parent := filepath.Dir(current)
		if parent == current {
			break
		}
	}
	return aliases, errs
}

func isJSTSConfig(name string) bool {
	lower := strings.ToLower(name)
	return lower == "tsconfig.json" || strings.HasPrefix(lower, "tsconfig.") && strings.HasSuffix(lower, ".json")
}

func readJSPathAliases(path string) ([]jsPathAlias, error) {
	content, err := os.ReadFile(path)
	if err != nil {
		return nil, fmt.Errorf("read %q: %w", path, err)
	}
	var config struct {
		CompilerOptions struct {
			BaseURL string              `json:"baseUrl"`
			Paths   map[string][]string `json:"paths"`
		} `json:"compilerOptions"`
	}
	if err := json.Unmarshal(stripJSONC(content), &config); err != nil {
		return nil, fmt.Errorf("parse %q: %w", path, err)
	}

	configDir := jsCanonicalPath(filepath.Dir(path))
	baseDir := configDir
	if strings.TrimSpace(config.CompilerOptions.BaseURL) != "" {
		baseDir = jsCanonicalPath(filepath.Join(configDir, filepath.FromSlash(config.CompilerOptions.BaseURL)))
	}
	patterns := make([]string, 0, len(config.CompilerOptions.Paths))
	for pattern := range config.CompilerOptions.Paths {
		patterns = append(patterns, pattern)
	}
	sort.Strings(patterns)

	var aliases []jsPathAlias
	for _, pattern := range patterns {
		for _, target := range config.CompilerOptions.Paths[pattern] {
			if strings.TrimSpace(target) == "" {
				continue
			}
			aliases = append(aliases, jsPathAlias{
				Pattern:       pattern,
				TargetPattern: absoluteJSAliasTarget(baseDir, target),
				ConfigDir:     configDir,
				BaseDir:       baseDir,
			})
		}
	}
	return aliases, nil
}

func stripJSONC(content []byte) []byte {
	clean := append([]byte(nil), content...)
	const (
		jsonNormal = iota
		jsonString
		jsonLineComment
		jsonBlockComment
	)
	state := jsonNormal
	for index := 0; index < len(clean); index++ {
		switch state {
		case jsonNormal:
			switch {
			case clean[index] == '"':
				state = jsonString
			case index+1 < len(clean) && clean[index] == '/' && clean[index+1] == '/':
				clean[index], clean[index+1] = ' ', ' '
				index++
				state = jsonLineComment
			case index+1 < len(clean) && clean[index] == '/' && clean[index+1] == '*':
				clean[index], clean[index+1] = ' ', ' '
				index++
				state = jsonBlockComment
			}
		case jsonString:
			if clean[index] == '\\' && index+1 < len(clean) {
				index++
			} else if clean[index] == '"' {
				state = jsonNormal
			}
		case jsonLineComment:
			if clean[index] == '\n' || clean[index] == '\r' {
				state = jsonNormal
			} else {
				clean[index] = ' '
			}
		case jsonBlockComment:
			if index+1 < len(clean) && clean[index] == '*' && clean[index+1] == '/' {
				clean[index], clean[index+1] = ' ', ' '
				index++
				state = jsonNormal
			} else if clean[index] != '\n' && clean[index] != '\r' {
				clean[index] = ' '
			}
		}
	}

	inString := false
	for index := 0; index < len(clean); index++ {
		if clean[index] == '"' {
			escaped := false
			for previous := index - 1; previous >= 0 && clean[previous] == '\\'; previous-- {
				escaped = !escaped
			}
			if !escaped {
				inString = !inString
			}
			continue
		}
		if inString || clean[index] != ',' {
			continue
		}
		next := index + 1
		for next < len(clean) && (clean[next] == ' ' || clean[next] == '\t' || clean[next] == '\r' || clean[next] == '\n') {
			next++
		}
		if next < len(clean) && (clean[next] == '}' || clean[next] == ']') {
			clean[index] = ' '
		}
	}
	return clean
}

func absoluteJSAliasTarget(baseDir, target string) string {
	const wildcard = "__JSDEPS_WILDCARD__"
	target = strings.Replace(target, "*", wildcard, 1)
	if !filepath.IsAbs(filepath.FromSlash(target)) {
		target = filepath.Join(baseDir, filepath.FromSlash(target))
	}
	target = filepath.Clean(target)
	return strings.Replace(target, wildcard, "*", 1)
}

func applicableJSPathAliases(sourcePath string, aliases []jsPathAlias) []jsPathAlias {
	var applicable []jsPathAlias
	for _, alias := range aliases {
		if jsPathWithin(sourcePath, alias.ConfigDir) {
			applicable = append(applicable, alias)
		}
	}
	sort.SliceStable(applicable, func(i, j int) bool {
		if len(applicable[i].ConfigDir) != len(applicable[j].ConfigDir) {
			return len(applicable[i].ConfigDir) > len(applicable[j].ConfigDir)
		}
		if len(applicable[i].Pattern) != len(applicable[j].Pattern) {
			return len(applicable[i].Pattern) > len(applicable[j].Pattern)
		}
		if applicable[i].Pattern != applicable[j].Pattern {
			return applicable[i].Pattern < applicable[j].Pattern
		}
		return false
	})
	return applicable
}

func jsAliasedPackageName(dir string, aliases []jsPathAlias) (string, bool) {
	type candidate struct {
		name       string
		targetRoot string
	}
	var candidates []candidate
	for _, alias := range aliases {
		patternStar := strings.Index(alias.Pattern, "*")
		targetStar := strings.Index(alias.TargetPattern, "*")
		if patternStar < 0 || targetStar < 0 {
			continue
		}
		if strings.Trim(alias.Pattern[patternStar+1:], "/\\") != "" || strings.Trim(alias.TargetPattern[targetStar+1:], "/\\") != "" {
			continue
		}
		targetRoot := filepath.Clean(strings.TrimSuffix(alias.TargetPattern[:targetStar], string(filepath.Separator)))
		if !jsPathWithin(dir, targetRoot) {
			continue
		}
		relative, err := filepath.Rel(targetRoot, dir)
		if err != nil {
			continue
		}
		wildcard := ""
		if relative != "." {
			wildcard = filepath.ToSlash(relative)
		}
		name := alias.Pattern[:patternStar] + wildcard + alias.Pattern[patternStar+1:]
		name = strings.TrimSuffix(name, "/")
		if name != "" {
			candidates = append(candidates, candidate{name: name, targetRoot: targetRoot})
		}
	}
	if len(candidates) == 0 {
		return "", false
	}
	sort.Slice(candidates, func(i, j int) bool {
		if len(candidates[i].targetRoot) != len(candidates[j].targetRoot) {
			return len(candidates[i].targetRoot) > len(candidates[j].targetRoot)
		}
		return candidates[i].name < candidates[j].name
	})
	return candidates[0].name, true
}

func jsManifestDirectoryPackageName(manifest jsPackageManifest, dir string) string {
	relative, err := filepath.Rel(manifest.Dir, dir)
	if err != nil || relative == "." {
		return manifest.Name
	}
	return strings.TrimSuffix(manifest.Name, "/") + "/" + filepath.ToSlash(relative)
}

func jsImplicitDirectoryPackageName(root, dir string) string {
	rootName := implicitJSPackageName(root)
	relative, err := filepath.Rel(root, dir)
	if err != nil || relative == "." {
		return rootName
	}
	return strings.TrimSuffix(rootName, "/") + "/" + filepath.ToSlash(relative)
}

func readJSPackageManifest(path string) (jsPackageManifest, error) {
	content, err := os.ReadFile(path)
	if err != nil {
		return jsPackageManifest{}, fmt.Errorf("read %q: %w", path, err)
	}
	var manifest struct {
		Name string `json:"name"`
	}
	if err := json.Unmarshal(content, &manifest); err != nil {
		return jsPackageManifest{}, fmt.Errorf("parse %q: %w", path, err)
	}
	dir := jsCanonicalPath(filepath.Dir(path))
	name := strings.TrimSpace(manifest.Name)
	if name == "" {
		name = implicitJSPackageName(dir)
	}
	return jsPackageManifest{Name: name, Dir: dir}, nil
}

func nearestJSManifest(dir string, manifests map[string]jsPackageManifest) (jsPackageManifest, bool) {
	for current := jsCanonicalPath(dir); ; current = filepath.Dir(current) {
		if manifest, ok := manifests[current]; ok {
			return manifest, true
		}
		parent := filepath.Dir(current)
		if parent == current {
			return jsPackageManifest{}, false
		}
	}
}

func implicitJSPackageName(dir string) string {
	absoluteDir, err := filepath.Abs(dir)
	if err != nil {
		return "unnamed:" + filepath.ToSlash(filepath.Clean(dir))
	}
	workingDir, err := os.Getwd()
	if err == nil {
		if relative, relErr := filepath.Rel(workingDir, absoluteDir); relErr == nil && relative != ".." && !strings.HasPrefix(relative, ".."+string(filepath.Separator)) {
			if relative == "." {
				return "unnamed:" + filepath.Base(absoluteDir)
			}
			return "unnamed:" + filepath.ToSlash(relative)
		}
	}
	return "unnamed:" + filepath.ToSlash(absoluteDir)
}

func jsCanonicalPath(path string) string {
	canonical, err := filepath.EvalSymlinks(path)
	if err != nil {
		canonical = path
	}
	absolute, err := filepath.Abs(canonical)
	if err != nil {
		return filepath.Clean(canonical)
	}
	return filepath.Clean(absolute)
}

func isJavaScriptSource(name string) bool {
	lower := strings.ToLower(name)
	for _, extension := range []string{".js", ".jsx", ".mjs", ".cjs", ".ts", ".tsx", ".mts", ".cts"} {
		if strings.HasSuffix(lower, extension) {
			return true
		}
	}
	return false
}

type jsTokenKind uint8

const (
	jsIdentifier jsTokenKind = iota
	jsString
	jsNumber
	jsPunctuation
)

type jsToken struct {
	Kind  jsTokenKind
	Value string
	Line  int
}

func parseESMImports(path string) ([]esmImport, error) {
	content, err := os.ReadFile(path)
	if err != nil {
		return nil, fmt.Errorf("read %q: %w", path, err)
	}
	tokens := lexJavaScript(content)
	declarationFile := isTypeScriptDeclaration(path)
	var imports []esmImport
	for index := 0; index < len(tokens); index++ {
		if tokens[index].Kind != jsIdentifier || tokens[index].Value != "import" {
			continue
		}
		parsed, next, ok := parseESMImportDeclaration(tokens, index)
		if !ok {
			continue
		}
		if declarationFile {
			parsed.TypeOnly = true
		}
		imports = append(imports, parsed)
		if next > index {
			index = next
		}
	}
	return imports, nil
}

func isTypeScriptDeclaration(path string) bool {
	lower := strings.ToLower(path)
	return strings.HasSuffix(lower, ".d.ts") || strings.HasSuffix(lower, ".d.mts") || strings.HasSuffix(lower, ".d.cts")
}

func lexJavaScript(source []byte) []jsToken {
	var tokens []jsToken
	line := 1
	for index := 0; index < len(source); {
		current := source[index]
		switch {
		case current == '\n':
			line++
			index++
		case current == ' ' || current == '\t' || current == '\r' || current == '\f':
			index++
		case index+1 < len(source) && current == '/' && source[index+1] == '/':
			index += 2
			for index < len(source) && source[index] != '\n' {
				index++
			}
		case index+1 < len(source) && current == '/' && source[index+1] == '*':
			index += 2
			for index < len(source) {
				if source[index] == '\n' {
					line++
				}
				if index+1 < len(source) && source[index] == '*' && source[index+1] == '/' {
					index += 2
					break
				}
				index++
			}
		case current == '/' && jsStartsRegularExpression(tokens):
			next, addedLines := skipJSRegularExpression(source, index)
			tokens = append(tokens, jsToken{Kind: jsString, Value: "<regular-expression>", Line: line})
			line += addedLines
			index = next
		case current == '\'' || current == '"':
			value, next, addedLines := readJSString(source, index, current)
			tokens = append(tokens, jsToken{Kind: jsString, Value: value, Line: line})
			line += addedLines
			index = next
		case current == '`':
			next, addedLines := skipJSTemplate(source, index)
			tokens = append(tokens, jsToken{Kind: jsString, Value: "<template>", Line: line})
			line += addedLines
			index = next
		case current >= '0' && current <= '9':
			start := index
			index++
			for index < len(source) && (isJSIdentifierPart(source[index]) || source[index] == '.') {
				index++
			}
			tokens = append(tokens, jsToken{Kind: jsNumber, Value: string(source[start:index]), Line: line})
		case isJSIdentifierStart(current):
			start := index
			index++
			for index < len(source) && isJSIdentifierPart(source[index]) {
				index++
			}
			tokens = append(tokens, jsToken{Kind: jsIdentifier, Value: string(source[start:index]), Line: line})
		default:
			tokens = append(tokens, jsToken{Kind: jsPunctuation, Value: string(current), Line: line})
			index++
		}
	}
	return tokens
}

func jsStartsRegularExpression(tokens []jsToken) bool {
	if len(tokens) == 0 {
		return true
	}
	previous := tokens[len(tokens)-1]
	if previous.Kind == jsIdentifier {
		switch previous.Value {
		case "await", "case", "delete", "else", "in", "instanceof", "of", "return", "throw", "typeof", "void", "yield":
			return true
		default:
			return false
		}
	}
	if previous.Kind == jsString || previous.Kind == jsNumber {
		return false
	}
	switch previous.Value {
	case ")", "]", "}":
		return false
	case "+", "-":
		if len(tokens) > 1 && tokens[len(tokens)-2].Value == previous.Value {
			return false
		}
		return true
	default:
		return true
	}
}

func skipJSRegularExpression(source []byte, start int) (int, int) {
	inCharacterClass := false
	lines := 0
	for index := start + 1; index < len(source); index++ {
		switch source[index] {
		case '\n', '\r':
			if source[index] == '\n' {
				lines++
			}
			return index, lines
		case '\\':
			if index+1 < len(source) {
				index++
			}
		case '[':
			inCharacterClass = true
		case ']':
			inCharacterClass = false
		case '/':
			if !inCharacterClass {
				index++
				for index < len(source) && isJSIdentifierPart(source[index]) {
					index++
				}
				return index, lines
			}
		}
	}
	return len(source), lines
}

func isJSIdentifierStart(value byte) bool {
	return value == '_' || value == '$' || value >= 'a' && value <= 'z' || value >= 'A' && value <= 'Z' || value >= 0x80
}

func isJSIdentifierPart(value byte) bool {
	return isJSIdentifierStart(value) || value >= '0' && value <= '9'
}

func readJSString(source []byte, start int, quote byte) (string, int, int) {
	var value strings.Builder
	lines := 0
	for index := start + 1; index < len(source); index++ {
		current := source[index]
		if current == quote {
			return value.String(), index + 1, lines
		}
		if current == '\n' {
			lines++
		}
		if current == '\\' && index+1 < len(source) {
			index++
			escaped := source[index]
			if escaped == '\n' {
				lines++
				continue
			}
			switch escaped {
			case 'n':
				value.WriteByte('\n')
			case 'r':
				value.WriteByte('\r')
			case 't':
				value.WriteByte('\t')
			default:
				value.WriteByte(escaped)
			}
			continue
		}
		value.WriteByte(current)
	}
	return value.String(), len(source), lines
}

func skipJSTemplate(source []byte, start int) (int, int) {
	lines := 0
	for index := start + 1; index < len(source); index++ {
		if source[index] == '\n' {
			lines++
		}
		if source[index] == '\\' && index+1 < len(source) {
			index++
			if source[index] == '\n' {
				lines++
			}
			continue
		}
		if source[index] == '`' {
			return index + 1, lines
		}
	}
	return len(source), lines
}

func parseESMImportDeclaration(tokens []jsToken, index int) (esmImport, int, bool) {
	if index+1 >= len(tokens) {
		return esmImport{}, index, false
	}
	next := tokens[index+1]
	if next.Kind == jsPunctuation && (next.Value == "(" || next.Value == ".") {
		// import(), import.meta, and TypeScript import-equals are not static ESM
		// import declarations and deliberately do not contribute graph edges.
		return esmImport{}, index, false
	}
	if next.Kind == jsString {
		return esmImport{Specifier: next.Value, Line: tokens[index].Line}, index + 1, true
	}

	from := -1
	end := index + 1
	for ; end < len(tokens); end++ {
		if tokens[end].Kind == jsPunctuation && tokens[end].Value == ";" {
			break
		}
		if tokens[end].Kind == jsIdentifier && tokens[end].Value == "from" {
			from = end
			break
		}
		if end > index+1 && tokens[end].Kind == jsIdentifier && (tokens[end].Value == "import" || tokens[end].Value == "export") {
			break
		}
	}
	if from < 0 || from+1 >= len(tokens) || tokens[from+1].Kind != jsString {
		return esmImport{}, index, false
	}

	clause := tokens[index+1 : from]
	return esmImport{
		Specifier: tokens[from+1].Value,
		Line:      tokens[index].Line,
		TypeOnly:  jsImportClauseIsTypeOnly(clause),
	}, from + 1, true
}

func jsImportClauseIsTypeOnly(clause []jsToken) bool {
	if len(clause) == 0 {
		return false
	}
	if clause[0].Kind == jsIdentifier && clause[0].Value == "type" {
		return true
	}
	if clause[0].Kind != jsPunctuation || clause[0].Value != "{" {
		return false
	}

	var specifier []jsToken
	found := false
	for _, token := range clause[1:] {
		if token.Kind == jsPunctuation && (token.Value == "," || token.Value == "}") {
			if len(specifier) > 0 {
				found = true
				if !jsNamedImportIsTypeOnly(specifier) {
					return false
				}
				specifier = nil
			}
			if token.Value == "}" {
				break
			}
			continue
		}
		specifier = append(specifier, token)
	}
	return found
}

func jsNamedImportIsTypeOnly(specifier []jsToken) bool {
	if len(specifier) < 2 || specifier[0].Kind != jsIdentifier || specifier[0].Value != "type" {
		return false
	}
	// `import { type as value }` imports the runtime export named "type".
	return specifier[1].Kind != jsIdentifier || specifier[1].Value != "as"
}

func buildJavaScriptGraph(files []jsSourceFile, packages map[string][]jsSourceFile, internalName string, includeTypes bool) (jsPackageGraph, []jsInternalViolation) {
	graph := make(jsPackageGraph, len(packages))
	for packageName := range packages {
		graph[packageName] = make(map[string][]jsDependencyEvidence)
	}

	fileByPath := make(map[string]jsSourceFile, len(files))
	for _, file := range files {
		fileByPath[file.Canonical] = file
	}

	var violations []jsInternalViolation
	for _, file := range files {
		for _, imported := range file.Imports {
			if imported.TypeOnly && !includeTypes {
				continue
			}
			resolved := resolveJSPackageImport(file, imported.Specifier, fileByPath)
			if scope, restricted := jsRestrictedImportScope(file, imported.Specifier, resolved, internalName); restricted {
				targetID := resolved.Package
				if targetID == "" {
					targetID = "external:" + stripJSImportSuffix(imported.Specifier)
				}
				violations = append(violations, jsInternalViolation{
					Importer:        file.Package,
					ImportedPackage: targetID,
					ImportedPath:    imported.Specifier,
					RequiredScope:   scope,
					File:            file.Path,
					Line:            imported.Line,
				})
			}

			if resolved.Package == "" || resolved.Package == file.Package {
				continue
			}
			graph[file.Package][resolved.Package] = append(graph[file.Package][resolved.Package], jsDependencyEvidence{
				From:      file.Package,
				To:        resolved.Package,
				File:      file.Path,
				Line:      imported.Line,
				Specifier: imported.Specifier,
				TypeOnly:  imported.TypeOnly,
			})
		}
	}

	sort.Slice(violations, func(i, j int) bool {
		if violations[i].File != violations[j].File {
			return violations[i].File < violations[j].File
		}
		if violations[i].Line != violations[j].Line {
			return violations[i].Line < violations[j].Line
		}
		return violations[i].ImportedPath < violations[j].ImportedPath
	})
	return graph, violations
}

type jsResolvedImport struct {
	Package string
	File    jsSourceFile
	Local   bool
}

func resolveJSPackageImport(importer jsSourceFile, specifier string, files map[string]jsSourceFile) jsResolvedImport {
	cleanSpecifier := stripJSImportSuffix(specifier)
	if target, ok := resolveJSImportAlias(importer, cleanSpecifier, files); ok {
		return jsResolvedImport{Package: target.Package, File: target, Local: true}
	}
	if strings.HasPrefix(cleanSpecifier, ".") {
		if target, ok := resolveJSRelativeFile(filepath.Dir(importer.Canonical), cleanSpecifier, files); ok {
			return jsResolvedImport{Package: target.Package, File: target, Local: true}
		}
		return jsResolvedImport{}
	}
	if strings.HasPrefix(cleanSpecifier, "/") || strings.HasPrefix(cleanSpecifier, "#") || strings.Contains(cleanSpecifier, ":") {
		return jsResolvedImport{}
	}
	if target, ok := resolveJSManifestImport(cleanSpecifier, files); ok {
		return jsResolvedImport{Package: target.Package, File: target, Local: true}
	}
	return jsResolvedImport{}
}

func resolveJSImportAlias(importer jsSourceFile, specifier string, files map[string]jsSourceFile) (jsSourceFile, bool) {
	for _, alias := range importer.Aliases {
		wildcard, matches := matchJSImportAlias(alias.Pattern, specifier)
		if !matches {
			continue
		}
		target := alias.TargetPattern
		if strings.Contains(target, "*") {
			target = strings.Replace(target, "*", filepath.FromSlash(wildcard), 1)
		}
		if resolved, ok := resolveJSFileFromBase(target, files); ok {
			return resolved, true
		}
	}

	// @/ is not a valid npm scope, and is the overwhelmingly common shorthand
	// for a scan root. Supporting it as a fallback also keeps focused `src/`
	// scans useful when their parent tsconfig is unavailable.
	if strings.HasPrefix(specifier, "@/") {
		target := filepath.Join(importer.Root, filepath.FromSlash(strings.TrimPrefix(specifier, "@/")))
		if resolved, ok := resolveJSFileFromBase(target, files); ok {
			return resolved, true
		}
	}
	return jsSourceFile{}, false
}

func matchJSImportAlias(pattern, specifier string) (string, bool) {
	star := strings.Index(pattern, "*")
	if star < 0 {
		return "", specifier == pattern
	}
	prefix := pattern[:star]
	suffix := pattern[star+1:]
	if !strings.HasPrefix(specifier, prefix) || !strings.HasSuffix(specifier, suffix) || len(specifier) < len(prefix)+len(suffix) {
		return "", false
	}
	return specifier[len(prefix) : len(specifier)-len(suffix)], true
}

func resolveJSManifestImport(specifier string, files map[string]jsSourceFile) (jsSourceFile, bool) {
	manifestDirs := make(map[string]string)
	for _, file := range files {
		if file.ManifestName != "" {
			manifestDirs[file.ManifestName] = file.ManifestDir
		}
	}
	manifestNames := make([]string, 0, len(manifestDirs))
	for name := range manifestDirs {
		manifestNames = append(manifestNames, name)
	}
	sort.Slice(manifestNames, func(i, j int) bool {
		if len(manifestNames[i]) != len(manifestNames[j]) {
			return len(manifestNames[i]) > len(manifestNames[j])
		}
		return manifestNames[i] < manifestNames[j]
	})

	for _, name := range manifestNames {
		if specifier != name && !strings.HasPrefix(specifier, name+"/") {
			continue
		}
		subpath := strings.TrimPrefix(specifier, name)
		subpath = strings.TrimPrefix(subpath, "/")
		if subpath != "" {
			if resolved, ok := resolveJSFileFromBase(filepath.Join(manifestDirs[name], filepath.FromSlash(subpath)), files); ok {
				return resolved, true
			}
		} else {
			for _, base := range []string{manifestDirs[name], filepath.Join(manifestDirs[name], "src")} {
				if resolved, ok := resolveJSFileFromBase(base, files); ok {
					return resolved, true
				}
			}
		}

		var candidates []jsSourceFile
		for _, file := range files {
			if file.ManifestName == name {
				candidates = append(candidates, file)
			}
		}
		sort.Slice(candidates, func(i, j int) bool {
			if len(candidates[i].Package) != len(candidates[j].Package) {
				return len(candidates[i].Package) < len(candidates[j].Package)
			}
			return candidates[i].Package < candidates[j].Package
		})
		if len(candidates) > 0 {
			return candidates[0], true
		}
	}
	return jsSourceFile{}, false
}

func jsRestrictedImportScope(importer jsSourceFile, specifier string, resolved jsResolvedImport, internalName string) (string, bool) {
	cleanSpecifier := stripJSImportSuffix(specifier)
	if strings.HasPrefix(cleanSpecifier, ".") {
		if !resolved.Local {
			return "", false
		}
		parent, internal := jsInternalDirectoryParent(filepath.Dir(resolved.File.Canonical), internalName)
		if !internal || jsPathWithin(filepath.Dir(importer.Canonical), parent) {
			return "", false
		}
		return filepath.ToSlash(parent), true
	}
	if strings.HasPrefix(cleanSpecifier, "/") || strings.HasPrefix(cleanSpecifier, "#") || strings.Contains(cleanSpecifier, ":") {
		return "", false
	}
	parent, internal := jsInternalParent(cleanSpecifier, internalName)
	if !internal || jsHasPackagePrefix(importer.Package, parent) {
		return "", false
	}
	if parent == "" {
		parent = "<scan root>"
	}
	return parent, true
}

func jsInternalDirectoryParent(dir, internalName string) (string, bool) {
	for current := filepath.Clean(dir); ; current = filepath.Dir(current) {
		if filepath.Base(current) == internalName {
			return filepath.Dir(current), true
		}
		parent := filepath.Dir(current)
		if parent == current {
			return "", false
		}
	}
}

func jsPathWithin(path, parent string) bool {
	relative, err := filepath.Rel(parent, path)
	return err == nil && relative != ".." && !strings.HasPrefix(relative, ".."+string(filepath.Separator))
}

func stripJSImportSuffix(specifier string) string {
	if index := strings.IndexAny(specifier, "?#"); index >= 0 {
		return specifier[:index]
	}
	return specifier
}

func resolveJSRelativeFile(importerDir, specifier string, files map[string]jsSourceFile) (jsSourceFile, bool) {
	base := jsCanonicalPath(filepath.Join(importerDir, filepath.FromSlash(specifier)))
	return resolveJSFileFromBase(base, files)
}

func resolveJSFileFromBase(base string, files map[string]jsSourceFile) (jsSourceFile, bool) {
	for _, candidate := range jsResolutionCandidates(base) {
		if file, ok := files[jsCanonicalPath(candidate)]; ok {
			return file, true
		}
	}
	return jsSourceFile{}, false
}

func jsResolutionCandidates(base string) []string {
	seen := make(map[string]bool)
	var candidates []string
	add := func(path string) {
		path = filepath.Clean(path)
		if !seen[path] {
			seen[path] = true
			candidates = append(candidates, path)
		}
	}

	add(base)
	extension := strings.ToLower(filepath.Ext(base))
	if extension == "" {
		for _, candidateExtension := range []string{".ts", ".tsx", ".mts", ".cts", ".js", ".jsx", ".mjs", ".cjs"} {
			add(base + candidateExtension)
		}
		for _, candidateExtension := range []string{".ts", ".tsx", ".mts", ".cts", ".js", ".jsx", ".mjs", ".cjs"} {
			add(filepath.Join(base, "index"+candidateExtension))
		}
	} else {
		stem := strings.TrimSuffix(base, filepath.Ext(base))
		switch extension {
		case ".js":
			add(stem + ".ts")
			add(stem + ".tsx")
		case ".jsx":
			add(stem + ".tsx")
		case ".mjs":
			add(stem + ".mts")
		case ".cjs":
			add(stem + ".cts")
		}
	}
	return candidates
}

func jsInternalParent(packageName, internalName string) (string, bool) {
	parts := strings.FieldsFunc(packageName, func(value rune) bool { return value == '/' || value == '\\' })
	last := -1
	for index, part := range parts {
		if part == internalName {
			last = index
		}
	}
	if last < 0 {
		return "", false
	}
	return strings.Join(parts[:last], "/"), true
}

func jsHasPackagePrefix(packageName, prefix string) bool {
	return prefix == "" || packageName == prefix || strings.HasPrefix(packageName, prefix+"/")
}

func jsSortedNeighbors(graph jsPackageGraph, node string) []string {
	neighbors := make([]string, 0, len(graph[node]))
	for neighbor := range graph[node] {
		neighbors = append(neighbors, neighbor)
	}
	sort.Strings(neighbors)
	return neighbors
}

func jsCyclicComponents(graph jsPackageGraph) [][]string {
	var (
		index      int
		stack      []string
		onStack    = make(map[string]bool)
		indices    = make(map[string]int)
		lowlink    = make(map[string]int)
		components [][]string
	)
	for node := range graph {
		indices[node] = -1
	}

	var strongConnect func(string)
	strongConnect = func(node string) {
		indices[node] = index
		lowlink[node] = index
		index++
		stack = append(stack, node)
		onStack[node] = true

		for _, neighbor := range jsSortedNeighbors(graph, node) {
			if indices[neighbor] == -1 {
				strongConnect(neighbor)
				if lowlink[neighbor] < lowlink[node] {
					lowlink[node] = lowlink[neighbor]
				}
			} else if onStack[neighbor] && indices[neighbor] < lowlink[node] {
				lowlink[node] = indices[neighbor]
			}
		}
		if lowlink[node] != indices[node] {
			return
		}

		var component []string
		for {
			member := stack[len(stack)-1]
			stack = stack[:len(stack)-1]
			onStack[member] = false
			component = append(component, member)
			if member == node {
				break
			}
		}
		if len(component) > 1 {
			sort.Strings(component)
			components = append(components, component)
		}
	}

	nodes := make([]string, 0, len(graph))
	for node := range graph {
		nodes = append(nodes, node)
	}
	sort.Strings(nodes)
	for _, node := range nodes {
		if indices[node] == -1 {
			strongConnect(node)
		}
	}
	sort.Slice(components, func(i, j int) bool {
		return strings.Join(components[i], "\x00") < strings.Join(components[j], "\x00")
	})
	return components
}

func jsRepresentativeCycle(component []string, graph jsPackageGraph) []string {
	allowed := make(map[string]bool, len(component))
	for _, packageName := range component {
		allowed[packageName] = true
	}
	state := make(map[string]int)
	position := make(map[string]int)
	var path, cycle []string
	var visit func(string) bool
	visit = func(node string) bool {
		state[node] = 1
		position[node] = len(path)
		path = append(path, node)
		for _, next := range jsSortedNeighbors(graph, node) {
			if !allowed[next] {
				continue
			}
			switch state[next] {
			case 0:
				if visit(next) {
					return true
				}
			case 1:
				cycle = append(cycle, path[position[next]:]...)
				cycle = append(cycle, next)
				return true
			}
		}
		path = path[:len(path)-1]
		delete(position, node)
		state[node] = 2
		return false
	}
	for _, packageName := range component {
		if state[packageName] == 0 && visit(packageName) {
			return cycle
		}
	}
	return nil
}

func jsDependencyLayers(graph jsPackageGraph) ([][]string, []string) {
	dependencyCount := make(map[string]int, len(graph))
	dependents := make(map[string][]string, len(graph))
	var ready []string
	for packageName, dependencies := range graph {
		dependencyCount[packageName] = len(dependencies)
		if len(dependencies) == 0 {
			ready = append(ready, packageName)
		}
		for dependency := range dependencies {
			dependents[dependency] = append(dependents[dependency], packageName)
		}
	}
	sort.Strings(ready)
	for dependency := range dependents {
		sort.Strings(dependents[dependency])
	}

	processed := make(map[string]bool, len(graph))
	var layers [][]string
	for len(ready) > 0 {
		layer := append([]string(nil), ready...)
		layers = append(layers, layer)
		var next []string
		for _, dependency := range layer {
			processed[dependency] = true
			for _, dependent := range dependents[dependency] {
				dependencyCount[dependent]--
				if dependencyCount[dependent] == 0 {
					next = append(next, dependent)
				}
			}
		}
		sort.Strings(next)
		ready = next
	}

	blocked := make([]string, 0, len(graph)-len(processed))
	for packageName := range graph {
		if !processed[packageName] {
			blocked = append(blocked, packageName)
		}
	}
	sort.Strings(blocked)
	return layers, blocked
}

func printJSInternalViolations(violations []jsInternalViolation) {
	if len(violations) == 0 {
		return
	}
	fmt.Println("\nInternal-package violations:")
	for _, violation := range violations {
		fmt.Printf("  %s:%d\n", violation.File, violation.Line)
		fmt.Printf("    package %s imports %s\n", violation.Importer, violation.ImportedPath)
		fmt.Printf("    allowed importers: %s and its subpackages\n", violation.RequiredScope)
	}
}

func printJSCycles(components [][]string, graph jsPackageGraph) {
	if len(components) == 0 {
		return
	}
	fmt.Println("\nPackage cycles:")
	for index, component := range components {
		fmt.Printf("  Cycle group %d (%d packages):\n", index+1, len(component))
		if cycle := jsRepresentativeCycle(component, graph); len(cycle) > 0 {
			fmt.Printf("    %s\n", strings.Join(cycle, " -> "))
		}
		members := make(map[string]bool, len(component))
		for _, packageName := range component {
			members[packageName] = true
		}
		for _, from := range component {
			for _, to := range jsSortedNeighbors(graph, from) {
				if !members[to] {
					continue
				}
				evidence := append([]jsDependencyEvidence(nil), graph[from][to]...)
				sortJSEvidence(evidence)
				first := evidence[0]
				kind := "import"
				if first.TypeOnly {
					kind = "type import"
				}
				fmt.Printf("    %s -> %s at %s:%d (%s %s)\n", from, to, first.File, first.Line, kind, first.Specifier)
				if len(evidence) > 1 {
					fmt.Printf("      plus %d more import(s) for this edge\n", len(evidence)-1)
				}
			}
		}
	}
}

type jsImportLayer struct {
	Level    int
	Packages []string
}

func jsDirectImportsByLayer(packageName string, graph jsPackageGraph, packageLevels map[string]int) ([]jsImportLayer, []string) {
	byLevel := make(map[int][]string)
	var unorderable []string
	for _, imported := range jsSortedNeighbors(graph, packageName) {
		level, ok := packageLevels[imported]
		if !ok {
			unorderable = append(unorderable, imported)
			continue
		}
		byLevel[level] = append(byLevel[level], imported)
	}
	levels := make([]int, 0, len(byLevel))
	for level := range byLevel {
		levels = append(levels, level)
	}
	sort.Ints(levels)
	imports := make([]jsImportLayer, 0, len(levels))
	for _, level := range levels {
		imports = append(imports, jsImportLayer{Level: level, Packages: byLevel[level]})
	}
	return imports, unorderable
}

func printJSPackageOrder(layers [][]string, blocked []string, graph jsPackageGraph) {
	fmt.Println("\nPackage dependency order:")
	if len(layers) == 0 && len(blocked) == 0 {
		fmt.Println("  (no packages)")
		return
	}
	packageLevels := make(map[string]int, len(graph))
	for level, packages := range layers {
		for _, packageName := range packages {
			packageLevels[packageName] = level
		}
	}
	for level, packages := range layers {
		fmt.Printf("Level %d:\n", level)
		for _, packageName := range packages {
			writeJSPackageImports(os.Stdout, packageName, graph, packageLevels)
		}
	}
	if len(blocked) > 0 {
		fmt.Println("Unorderable (part of or dependent on a package cycle):")
		for _, packageName := range blocked {
			writeJSPackageImports(os.Stdout, packageName, graph, packageLevels)
		}
	}
}

func writeJSPackageImports(writer io.Writer, packageName string, graph jsPackageGraph, packageLevels map[string]int) {
	fmt.Fprintf(writer, "  %s\n", packageName)
	fmt.Fprintln(writer, "    importsFrom:")
	imports, unorderable := jsDirectImportsByLayer(packageName, graph, packageLevels)
	if len(imports) == 0 && len(unorderable) == 0 {
		fmt.Fprintln(writer, "      [ ]")
		fmt.Fprintln(writer)
		return
	}
	for _, layer := range imports {
		fmt.Fprintf(writer, "      L%d : [\n", layer.Level)
		fmt.Fprintf(writer, "        %s\n", strings.Join(layer.Packages, " "))
		fmt.Fprintln(writer, "      ]")
	}
	if len(unorderable) > 0 {
		fmt.Fprintln(writer, "      unorderable : [")
		fmt.Fprintf(writer, "        %s\n", strings.Join(unorderable, " "))
		fmt.Fprintln(writer, "      ]")
	}
	fmt.Fprintln(writer)
}

func sortJSEvidence(evidence []jsDependencyEvidence) {
	sort.Slice(evidence, func(i, j int) bool {
		if evidence[i].File != evidence[j].File {
			return evidence[i].File < evidence[j].File
		}
		if evidence[i].Line != evidence[j].Line {
			return evidence[i].Line < evidence[j].Line
		}
		return evidence[i].Specifier < evidence[j].Specifier
	})
}

type jsGraphPayload struct {
	Stats    jsGraphStats    `json:"stats"`
	Elements jsGraphElements `json:"elements"`
}

type jsGraphStats struct {
	Files        int `json:"files"`
	Packages     int `json:"packages"`
	Dependencies int `json:"dependencies"`
	Cycles       int `json:"cycles"`
	Violations   int `json:"violations"`
}

type jsGraphElements struct {
	Nodes []jsGraphNode `json:"nodes"`
	Edges []jsGraphEdge `json:"edges"`
}

type jsGraphNode struct {
	Data    jsGraphNodeData `json:"data"`
	Classes string          `json:"classes,omitempty"`
}

type jsGraphNodeData struct {
	ID             string `json:"id"`
	Label          string `json:"label"`
	Kind           string `json:"kind"`
	Files          int    `json:"files"`
	Incoming       int    `json:"incoming"`
	Outgoing       int    `json:"outgoing"`
	CycleGroup     int    `json:"cycleGroup,omitempty"`
	ViolationCount int    `json:"violationCount,omitempty"`
}

type jsGraphEdge struct {
	Data    jsGraphEdgeData `json:"data"`
	Classes string          `json:"classes,omitempty"`
}

type jsGraphEdgeData struct {
	ID       string   `json:"id"`
	Source   string   `json:"source"`
	Target   string   `json:"target"`
	Kind     string   `json:"kind"`
	Count    int      `json:"count"`
	Evidence []string `json:"evidence"`
}

func makeJSGraphPayload(
	fileCount int,
	packages map[string][]jsSourceFile,
	graph jsPackageGraph,
	violations []jsInternalViolation,
	cycles [][]string,
	internalName string,
) jsGraphPayload {
	cycleGroup := make(map[string]int)
	for index, component := range cycles {
		for _, packageName := range component {
			cycleGroup[packageName] = index + 1
		}
	}
	violationCount := make(map[string]int)
	for _, violation := range violations {
		violationCount[violation.Importer]++
	}

	incoming := make(map[string]int)
	outgoing := make(map[string]int)
	dependencyCount := 0
	for from, targets := range graph {
		for to := range targets {
			outgoing[from]++
			incoming[to]++
			dependencyCount++
		}
	}

	packageNames := make([]string, 0, len(packages))
	for packageName := range packages {
		packageNames = append(packageNames, packageName)
	}
	sort.Strings(packageNames)
	payload := jsGraphPayload{Stats: jsGraphStats{
		Files:        fileCount,
		Packages:     len(packages),
		Dependencies: dependencyCount,
		Cycles:       len(cycles),
		Violations:   len(violations),
	}}

	for _, packageName := range packageNames {
		var classes []string
		if jsPackageContainsSegment(packageName, internalName) {
			classes = append(classes, "internal")
		}
		if cycleGroup[packageName] != 0 {
			classes = append(classes, "cyclic")
		}
		if violationCount[packageName] != 0 {
			classes = append(classes, "violator")
		}
		payload.Elements.Nodes = append(payload.Elements.Nodes, jsGraphNode{
			Data: jsGraphNodeData{
				ID:             packageName,
				Label:          packageName,
				Kind:           "package",
				Files:          len(packages[packageName]),
				Incoming:       incoming[packageName],
				Outgoing:       outgoing[packageName],
				CycleGroup:     cycleGroup[packageName],
				ViolationCount: violationCount[packageName],
			},
			Classes: strings.Join(classes, " "),
		})
	}

	for _, from := range packageNames {
		for _, to := range jsSortedNeighbors(graph, from) {
			evidence := append([]jsDependencyEvidence(nil), graph[from][to]...)
			sortJSEvidence(evidence)
			summaries := make([]string, 0, len(evidence))
			for _, item := range evidence {
				kind := "import"
				if item.TypeOnly {
					kind = "type import"
				}
				summaries = append(summaries, fmt.Sprintf("%s:%d — %s %s", filepath.ToSlash(item.File), item.Line, kind, item.Specifier))
			}
			classes := "dependency"
			if cycleGroup[from] != 0 && cycleGroup[from] == cycleGroup[to] {
				classes += " cycle"
			}
			payload.Elements.Edges = append(payload.Elements.Edges, jsGraphEdge{
				Data: jsGraphEdgeData{
					ID:       "dependency:" + from + "->" + to,
					Source:   from,
					Target:   to,
					Kind:     "dependency",
					Count:    len(evidence),
					Evidence: summaries,
				},
				Classes: classes,
			})
		}
	}

	externalNodes := make(map[string]bool)
	for index, violation := range violations {
		if strings.HasPrefix(violation.ImportedPackage, "external:") && !externalNodes[violation.ImportedPackage] {
			externalNodes[violation.ImportedPackage] = true
			payload.Elements.Nodes = append(payload.Elements.Nodes, jsGraphNode{
				Data: jsGraphNodeData{
					ID:    violation.ImportedPackage,
					Label: strings.TrimPrefix(violation.ImportedPackage, "external:"),
					Kind:  "unscanned import",
				},
				Classes: "external internal",
			})
		}
		payload.Elements.Edges = append(payload.Elements.Edges, jsGraphEdge{
			Data: jsGraphEdgeData{
				ID:     fmt.Sprintf("violation:%d:%s->%s", index, violation.Importer, violation.ImportedPackage),
				Source: violation.Importer,
				Target: violation.ImportedPackage,
				Kind:   "internal-violation",
				Count:  1,
				Evidence: []string{
					fmt.Sprintf("%s:%d — import %s", filepath.ToSlash(violation.File), violation.Line, violation.ImportedPath),
					fmt.Sprintf("allowed importers: %s and its subpackages", violation.RequiredScope),
				},
			},
			Classes: "violation",
		})
	}
	sort.Slice(payload.Elements.Nodes, func(i, j int) bool {
		return payload.Elements.Nodes[i].Data.ID < payload.Elements.Nodes[j].Data.ID
	})
	sort.Slice(payload.Elements.Edges, func(i, j int) bool {
		return payload.Elements.Edges[i].Data.ID < payload.Elements.Edges[j].Data.ID
	})
	return payload
}

func jsPackageContainsSegment(packageName, segment string) bool {
	for _, part := range strings.FieldsFunc(packageName, func(value rune) bool { return value == '/' || value == '\\' }) {
		if part == segment {
			return true
		}
	}
	return false
}

func serveJSGraph(payload jsGraphPayload, port int, noOpen bool) error {
	token, err := jsRandomToken()
	if err != nil {
		return fmt.Errorf("create shutdown token: %w", err)
	}
	listener, err := net.Listen("tcp", fmt.Sprintf("127.0.0.1:%d", port))
	if err != nil {
		return fmt.Errorf("listen on localhost: %w", err)
	}
	defer listener.Close()

	page := strings.ReplaceAll(jsGraphHTML, "__SHUTDOWN_TOKEN__", token)
	shutdownRequested := make(chan struct{})
	var shutdownOnce sync.Once
	mux := http.NewServeMux()
	mux.HandleFunc("/", func(writer http.ResponseWriter, request *http.Request) {
		if request.URL.Path != "/" {
			http.NotFound(writer, request)
			return
		}
		if request.Method != http.MethodGet {
			writer.Header().Set("Allow", http.MethodGet)
			http.Error(writer, "method not allowed", http.StatusMethodNotAllowed)
			return
		}
		writer.Header().Set("Content-Type", "text/html; charset=utf-8")
		writer.Header().Set("Cache-Control", "no-store")
		_, _ = io.WriteString(writer, page)
	})
	mux.HandleFunc("/api/graph", func(writer http.ResponseWriter, request *http.Request) {
		if request.Method != http.MethodGet {
			writer.Header().Set("Allow", http.MethodGet)
			http.Error(writer, "method not allowed", http.StatusMethodNotAllowed)
			return
		}
		writer.Header().Set("Content-Type", "application/json; charset=utf-8")
		writer.Header().Set("Cache-Control", "no-store")
		if err := json.NewEncoder(writer).Encode(payload); err != nil {
			slog.Error("graph response error", "error", err)
		}
	})
	mux.HandleFunc("/shutdown", func(writer http.ResponseWriter, request *http.Request) {
		if request.Method != http.MethodPost {
			writer.Header().Set("Allow", http.MethodPost)
			http.Error(writer, "method not allowed", http.StatusMethodNotAllowed)
			return
		}
		if request.Header.Get("X-Jsdeps-Token") != token {
			http.Error(writer, "forbidden", http.StatusForbidden)
			return
		}
		writer.WriteHeader(http.StatusNoContent)
		shutdownOnce.Do(func() { close(shutdownRequested) })
	})

	server := &http.Server{Handler: mux, ReadHeaderTimeout: 5 * time.Second, IdleTimeout: 30 * time.Second}
	serveResult := make(chan error, 1)
	go func() { serveResult <- server.Serve(listener) }()

	url := "http://" + listener.Addr().String() + "/"
	fmt.Printf("\nGraph viewer: %s\n", url)
	fmt.Println("The viewer is loopback-only. Stop it with Ctrl+C or the button in the page.")
	if !noOpen {
		if err := jsOpenBrowser(url); err != nil {
			slog.Warn("could not open the browser automatically", "error", err)
		}
	}

	signalContext, stopSignals := signal.NotifyContext(context.Background(), os.Interrupt)
	defer stopSignals()
	serveConsumed := false
	select {
	case <-signalContext.Done():
	case <-shutdownRequested:
	case err := <-serveResult:
		serveConsumed = true
		if err != nil && !errors.Is(err, http.ErrServerClosed) {
			return fmt.Errorf("serve graph: %w", err)
		}
	}

	ctx, cancel := context.WithTimeout(context.Background(), 3*time.Second)
	defer cancel()
	if err := server.Shutdown(ctx); err != nil {
		return fmt.Errorf("stop graph server: %w", err)
	}
	if !serveConsumed {
		if err := <-serveResult; err != nil && !errors.Is(err, http.ErrServerClosed) {
			return fmt.Errorf("serve graph: %w", err)
		}
	}
	return nil
}

func jsRandomToken() (string, error) {
	buffer := make([]byte, 16)
	if _, err := rand.Read(buffer); err != nil {
		return "", err
	}
	return hex.EncodeToString(buffer), nil
}

func jsOpenBrowser(url string) error {
	var command *exec.Cmd
	switch runtime.GOOS {
	case "windows":
		command = exec.Command("rundll32", "url.dll,FileProtocolHandler", url)
	case "darwin":
		command = exec.Command("open", url)
	case "linux":
		if jsIsWSL() {
			command = exec.Command("cmd.exe", "/c", "start", "", url)
		} else {
			command = exec.Command("xdg-open", url)
		}
	default:
		return fmt.Errorf("unsupported platform %s; open %s manually", runtime.GOOS, url)
	}
	return command.Start()
}

func jsIsWSL() bool {
	if os.Getenv("WSL_DISTRO_NAME") != "" || os.Getenv("WSL_INTEROP") != "" {
		return true
	}
	content, err := os.ReadFile("/proc/version")
	return err == nil && strings.Contains(strings.ToLower(string(content)), "microsoft")
}

const jsGraphHTML = `<!doctype html>
<html lang="en">
<head>
  <meta charset="utf-8">
  <meta name="viewport" content="width=device-width, initial-scale=1">
  <title>JavaScript package dependency graph</title>
  <script src="https://cdn.jsdelivr.net/npm/cytoscape@3.34.0/dist/cytoscape.min.js"></script>
  <style>
    :root { color-scheme: light dark; --bg:#f5f6f8; --panel:#fff; --text:#17191d; --muted:#616773; --border:#d8dce3; --accent:#315efb; --danger:#c9362b; --warning:#b55d00; --internal:#6941c6; }
    @media (prefers-color-scheme:dark) { :root { --bg:#111318; --panel:#1a1d24; --text:#f3f4f7; --muted:#a7adba; --border:#343944; --accent:#7c9cff; --danger:#ff756b; --warning:#ffad57; --internal:#b69cff; } }
    * { box-sizing:border-box } html,body,#app { width:100%;height:100%;margin:0 } body { overflow:hidden;font:14px/1.45 system-ui,sans-serif;background:var(--bg);color:var(--text) }
    #app { display:grid;grid-template-rows:auto 1fr } header { display:flex;flex-wrap:wrap;align-items:center;gap:9px;padding:10px 14px;background:var(--panel);border-bottom:1px solid var(--border) }
    h1 { margin:0 10px 0 0;font-size:16px } .stats { display:flex;gap:6px;flex-wrap:wrap } .chip { padding:3px 8px;border:1px solid var(--border);border-radius:999px;color:var(--muted) }
    .controls { margin-left:auto;display:flex;gap:7px;align-items:center } input,select,button { min-height:32px;border:1px solid var(--border);border-radius:6px;background:var(--panel);color:var(--text);padding:5px 9px }
    input { width:min(280px,30vw) } main { min-height:0;display:grid;grid-template-columns:minmax(0,1fr) 330px } #cy { min-width:0;min-height:0 } aside { overflow:auto;padding:14px;background:var(--panel);border-left:1px solid var(--border) }
    aside h2 { margin:0 0 8px;font-size:15px;overflow-wrap:anywhere } aside h3 { margin:18px 0 6px;font-size:13px } dl { display:grid;grid-template-columns:auto 1fr;gap:5px 10px } dt { color:var(--muted) } dd { margin:0;overflow-wrap:anywhere } li { margin:5px 0;overflow-wrap:anywhere } .error { color:var(--danger) }
    @media(max-width:900px) { main { grid-template-columns:1fr;grid-template-rows:minmax(0,1fr) 220px } aside { border-left:0;border-top:1px solid var(--border) } .controls { margin-left:0;width:100% } input { flex:1;width:auto } }
  </style>
</head>
<body><div id="app">
  <header><h1>JavaScript / TypeScript package dependencies</h1><div id="stats" class="stats"></div><div class="controls">
    <input id="search" type="search" placeholder="Find a package…"><select id="layout"><option value="cose">Force-directed</option><option value="breadthfirst">Dependency layers</option><option value="circle">Circle</option><option value="grid">Grid</option></select>
    <button id="fit">Fit</button><button id="shutdown">Stop server</button>
  </div></header>
  <main><div id="cy"></div><aside id="details"><h2>Graph view</h2><p>Click a package or dependency to inspect it.</p></aside></main>
</div><script>
(() => {
  const token="__SHUTDOWN_TOKEN__", details=document.getElementById('details'), search=document.getElementById('search'), layout=document.getElementById('layout'); let cy;
  const esc=v=>String(v??'').replaceAll('&','&amp;').replaceAll('<','&lt;').replaceAll('>','&gt;').replaceAll('"','&quot;').replaceAll("'",'&#039;');
  const layoutOptions=()=>({name:layout.value,directed:layout.value==='breadthfirst',animate:false,padding:35});
  fetch('/api/graph',{cache:'no-store'}).then(r=>{if(!r.ok)throw new Error('HTTP '+r.status);return r.json()}).then(payload=>{
    const s=payload.stats; document.getElementById('stats').innerHTML=[s.files+' files',s.packages+' packages',s.dependencies+' dependencies',s.cycles+' cycle groups',s.violations+' violations'].map(v=>'<span class="chip">'+v+'</span>').join('');
    cy=cytoscape({container:document.getElementById('cy'),elements:payload.elements,minZoom:.05,maxZoom:4,wheelSensitivity:.18,layout:layoutOptions(),style:[
      {selector:'node',style:{'background-color':'#e5e8ef','border-color':'#727a89','border-width':1.5,'label':'data(label)','font-size':10,'color':'#22252b','text-wrap':'wrap','text-max-width':150,'text-valign':'center','text-halign':'center','width':68,'height':42,'shape':'round-rectangle','padding':6}},
      {selector:'node.internal',style:{'border-color':'#6941c6','border-width':3}},{selector:'node.cyclic',style:{'border-color':'#c9362b','border-width':4,'background-color':'#ffe9e7'}},{selector:'node.violator',style:{'border-color':'#b55d00','border-width':4,'border-style':'double'}},
      {selector:'edge',style:{'width':'mapData(count,1,12,1.3,5)','line-color':'#9299a7','target-arrow-color':'#9299a7','target-arrow-shape':'triangle','curve-style':'bezier','opacity':.68}},{selector:'edge.cycle',style:{'line-color':'#c9362b','target-arrow-color':'#c9362b','width':3}},{selector:'edge.violation',style:{'line-color':'#b55d00','target-arrow-color':'#b55d00','line-style':'dashed','width':4}},{selector:'.dimmed',style:{'opacity':.08}},{selector:':selected',style:{'overlay-color':'#315efb','overlay-opacity':.12}}
    ]});
    cy.on('tap','node',event=>{const n=event.target,d=n.data();details.innerHTML='<h2>'+esc(d.label)+'</h2>'+(d.cycleGroup?'<p class="error">Member of cycle group '+d.cycleGroup+'</p>':'')+(d.violationCount?'<p class="error">Illegal internal imports: '+d.violationCount+'</p>':'')+'<dl><dt>Files</dt><dd>'+d.files+'</dd><dt>Incoming</dt><dd>'+d.incoming+'</dd><dt>Outgoing</dt><dd>'+d.outgoing+'</dd></dl><h3>Direct dependencies</h3><ul>'+n.outgoers('edge[kind="dependency"]').map(e=>'<li>'+esc(e.target().data('label'))+'</li>').join('')+'</ul>'});
    cy.on('tap','edge',event=>{const d=event.target.data();details.innerHTML='<h2>'+esc(d.kind)+'</h2><p><strong>'+esc(event.target.source().data('label'))+'</strong> → <strong>'+esc(event.target.target().data('label'))+'</strong></p><h3>Evidence</h3><ul>'+d.evidence.map(v=>'<li>'+esc(v)+'</li>').join('')+'</ul>'});
  }).catch(error=>{details.innerHTML='<h2 class="error">Could not load graph</h2><p>'+esc(error.message)+'</p>'});
  search.addEventListener('input',()=>{if(!cy)return;const q=search.value.trim().toLowerCase();cy.nodes().forEach(n=>n.toggleClass('dimmed',!!q&&!n.data('label').toLowerCase().includes(q)));cy.edges().forEach(e=>e.toggleClass('dimmed',!!q&&e.source().hasClass('dimmed')&&e.target().hasClass('dimmed')))});
  layout.addEventListener('change',()=>cy&&cy.layout(layoutOptions()).run()); document.getElementById('fit').addEventListener('click',()=>cy&&cy.fit(cy.elements(),35));
  document.getElementById('shutdown').addEventListener('click',async()=>{await fetch('/shutdown',{method:'POST',headers:{'X-Jsdeps-Token':token}});document.body.innerHTML='<main style="padding:2rem;font:16px system-ui"><h1>Graph server stopped</h1></main>'});
})();
</script></body></html>`
