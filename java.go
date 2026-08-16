// Java scanner implementation.
package main

import (
	"bytes"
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
	"regexp"
	"runtime"
	"sort"
	"strings"
	"sync"
	"time"
)

type importDecl struct {
	Path     string
	Static   bool
	Wildcard bool
	Module   bool
	Line     int
}

type javaFile struct {
	Path    string
	Package string
	Imports []importDecl
}

type edgeEvidence struct {
	From       string
	To         string
	File       string
	Line       int
	ImportPath string
}

type internalViolation struct {
	Importer      string
	ImportedPath  string
	RequiredScope string
	File          string
	Line          int
}

type packageGraph map[string]map[string][]edgeEvidence

var (
	javaIdent = `[A-Za-z_$][A-Za-z0-9_$]*`
	packageRE = regexp.MustCompile(`\bpackage\s+(` + javaIdent + `(?:\s*\.\s*` + javaIdent + `)*)\s*;`)
	importRE  = regexp.MustCompile(`\bimport\s+(?:(static)\s+)?(?:(module)\s+)?(` + javaIdent + `(?:\s*\.\s*(?:` + javaIdent + `|\*))*)\s*;`)
)

func javaMain(options scannerOptions) int {
	if strings.TrimSpace(options.InternalName) == "" || strings.Contains(options.InternalName, ".") {
		slog.Error("-internal-name must be one non-empty Java package segment")
		return 2
	}
	processor := &cycleProcessor{
		roots:                      options.Roots,
		excluded:                   buildExcludedMap(options.Excludes),
		internalPackageSegmentName: options.InternalName,
		quiet:                      options.Quiet,
		packageOrder:               options.PackageOrder,
		graphView:                  options.GraphView,
		graphServerPort:            options.GraphServerPort,
		graphNoOpen:                options.GraphNoOpen,
	}
	return processor.process()
}

type cycleProcessor struct {
	roots                      []string
	excluded                   map[string]bool
	internalPackageSegmentName string
	quiet                      bool
	packageOrder               bool
	graphView                  bool
	graphServerPort            int
	graphNoOpen                bool
}

func (pa *cycleProcessor) process() int {
	exitCode := 0

	files, scanErrs := scanRoots(pa.roots, pa.excluded)
	if len(scanErrs) > 0 {
		for _, err := range scanErrs {
			slog.Error("scan error", "error", err)
		}

		return 2
	}

	packages := indexPackages(files)
	graph, violations := buildGraph(files, packages, pa.internalPackageSegmentName)
	cycles := cyclicComponents(graph)

	if !pa.quiet {
		slog.Info("scan complete", "java_files", len(files), "packages", len(packages))
	}

	printInternalViolations(violations)
	printCycles(cycles, graph)
	if pa.packageOrder {
		layers, blocked := dependencyLayers(graph)
		printPackageOrder(layers, blocked, graph)
	}

	if len(violations) == 0 && len(cycles) == 0 {
		slog.Info("OK: no package cycles or internal-package violations found.")
	} else {
		slog.Info("FAILED", "internal_package_violations", len(violations), "cyclic_components", len(cycles))
		exitCode = 1
	}

	if pa.graphView {
		payload := makeGraphPayload(len(files), packages, graph, violations, cycles, pa.internalPackageSegmentName)
		if err := serveGraph(payload, pa.graphServerPort, pa.graphNoOpen); err != nil {
			slog.Error("graph error", "error", err)

			return 2
		}
	}

	return exitCode
}

func buildExcludedMap(excludes []string) map[string]bool {
	excluded := map[string]bool{
		".git":         true,
		".gradle":      true,
		".idea":        true,
		".mvn":         false,
		"node_modules": true,
		"target":       true,
		"build":        true,
		"out":          true,
		"dist":         true,
	}
	for _, name := range excludes {
		excluded[name] = true
	}

	return excluded
}

func scanRoots(roots []string, excluded map[string]bool) ([]javaFile, []error) {
	var files []javaFile
	var errs []error
	seen := make(map[string]bool)

	for _, root := range roots {
		absRoot, err := filepath.Abs(root)
		if err != nil {
			errs = append(errs, fmt.Errorf("resolve root %q: %w", root, err))
			continue
		}

		info, err := os.Stat(absRoot)
		if err != nil {
			errs = append(errs, fmt.Errorf("stat root %q: %w", root, err))
			continue
		}
		if !info.IsDir() {
			errs = append(errs, fmt.Errorf("root %q is not a directory", root))
			continue
		}

		err = filepath.WalkDir(absRoot, func(path string, entry fs.DirEntry, walkErr error) error {
			if walkErr != nil {
				return walkErr
			}
			if entry.IsDir() {
				if path != absRoot && excluded[entry.Name()] {
					return filepath.SkipDir
				}
				return nil
			}
			if !strings.EqualFold(filepath.Ext(entry.Name()), ".java") {
				return nil
			}

			canonical, err := filepath.EvalSymlinks(path)
			if err != nil {
				canonical = path
			}
			canonical, err = filepath.Abs(canonical)
			if err != nil {
				return fmt.Errorf("resolve Java file %q: %w", path, err)
			}
			if seen[canonical] {
				return nil
			}
			seen[canonical] = true

			parsed, err := parseJavaFile(path)
			if err != nil {
				return err
			}
			files = append(files, parsed)
			return nil
		})
		if err != nil {
			errs = append(errs, fmt.Errorf("walk root %q: %w", root, err))
		}
	}

	sort.Slice(files, func(i, j int) bool { return files[i].Path < files[j].Path })
	return files, errs
}

func parseJavaFile(path string) (javaFile, error) {
	content, err := os.ReadFile(path)
	if err != nil {
		return javaFile{}, fmt.Errorf("read %q: %w", path, err)
	}

	clean := maskCommentsAndLiterals(content)
	result := javaFile{Path: path}

	if match := packageRE.FindSubmatchIndex(clean); match != nil {
		result.Package = normalizeQualifiedName(string(clean[match[2]:match[3]]))
	}

	matches := importRE.FindAllSubmatchIndex(clean, -1)
	for _, match := range matches {
		staticImport := match[2] >= 0
		moduleImport := match[4] >= 0
		rawPath := normalizeQualifiedName(string(clean[match[6]:match[7]]))
		wildcard := strings.HasSuffix(rawPath, ".*")
		result.Imports = append(result.Imports, importDecl{
			Path:     rawPath,
			Static:   staticImport,
			Wildcard: wildcard,
			Module:   moduleImport,
			Line:     1 + bytes.Count(clean[:match[0]], []byte{'\n'}),
		})
	}

	return result, nil
}

// maskCommentsAndLiterals replaces comments and string/character/text-block
// contents with spaces while preserving newlines and byte offsets.
func maskCommentsAndLiterals(src []byte) []byte {
	out := append([]byte(nil), src...)

	const (
		normal = iota
		lineComment
		blockComment
		stringLiteral
		charLiteral
		textBlock
	)
	state := normal

	mask := func(i int) {
		if out[i] != '\n' && out[i] != '\r' {
			out[i] = ' '
		}
	}

	for i := 0; i < len(src); i++ {
		switch state {
		case normal:
			switch {
			case i+1 < len(src) && src[i] == '/' && src[i+1] == '/':
				mask(i)
				mask(i + 1)
				i++
				state = lineComment
			case i+1 < len(src) && src[i] == '/' && src[i+1] == '*':
				mask(i)
				mask(i + 1)
				i++
				state = blockComment
			case i+2 < len(src) && src[i] == '"' && src[i+1] == '"' && src[i+2] == '"':
				mask(i)
				mask(i + 1)
				mask(i + 2)
				i += 2
				state = textBlock
			case src[i] == '"':
				mask(i)
				state = stringLiteral
			case src[i] == '\'':
				mask(i)
				state = charLiteral
			}

		case lineComment:
			mask(i)
			if src[i] == '\n' || src[i] == '\r' {
				state = normal
			}

		case blockComment:
			mask(i)
			if i+1 < len(src) && src[i] == '*' && src[i+1] == '/' {
				mask(i + 1)
				i++
				state = normal
			}

		case stringLiteral:
			mask(i)
			if src[i] == '\\' && i+1 < len(src) {
				mask(i + 1)
				i++
			} else if src[i] == '"' {
				state = normal
			}

		case charLiteral:
			mask(i)
			if src[i] == '\\' && i+1 < len(src) {
				mask(i + 1)
				i++
			} else if src[i] == '\'' {
				state = normal
			}

		case textBlock:
			mask(i)
			if i+2 < len(src) && src[i] == '"' && src[i+1] == '"' && src[i+2] == '"' {
				mask(i + 1)
				mask(i + 2)
				i += 2
				state = normal
			}
		}
	}

	return out
}

func normalizeQualifiedName(value string) string {
	parts := strings.FieldsFunc(value, func(r rune) bool {
		return r == '.' || r == ' ' || r == '\t' || r == '\r' || r == '\n' || r == '\f'
	})
	if strings.HasSuffix(strings.TrimSpace(value), "*") {
		return strings.Join(parts[:len(parts)-1], ".") + ".*"
	}
	return strings.Join(parts, ".")
}

func indexPackages(files []javaFile) map[string][]javaFile {
	packages := make(map[string][]javaFile)
	for _, file := range files {
		if file.Package == "" {
			continue
		}
		packages[file.Package] = append(packages[file.Package], file)
	}
	return packages
}

func buildGraph(files []javaFile, packages map[string][]javaFile, internalSegment string) (packageGraph, []internalViolation) {
	graph := make(packageGraph, len(packages))
	for pkg := range packages {
		graph[pkg] = make(map[string][]edgeEvidence)
	}

	packageNames := make([]string, 0, len(packages))
	for pkg := range packages {
		packageNames = append(packageNames, pkg)
	}
	sort.Slice(packageNames, func(i, j int) bool {
		if len(packageNames[i]) != len(packageNames[j]) {
			return len(packageNames[i]) > len(packageNames[j])
		}
		return packageNames[i] < packageNames[j]
	})

	var violations []internalViolation
	for _, file := range files {
		if file.Package == "" {
			continue
		}
		for _, imp := range file.Imports {
			if imp.Module {
				continue
			}

			if parent, ok := internalParent(imp.Path, internalSegment); ok && !hasPackagePrefix(file.Package, parent) {
				scope := parent
				if scope == "" {
					scope = "<scan root>"
				}
				violations = append(violations, internalViolation{
					Importer:      file.Package,
					ImportedPath:  imp.Path,
					RequiredScope: scope,
					File:          file.Path,
					Line:          imp.Line,
				})
			}

			target := resolveImportedPackage(imp, packageNames)
			if target == "" || target == file.Package {
				continue
			}
			graph[file.Package][target] = append(graph[file.Package][target], edgeEvidence{
				From:       file.Package,
				To:         target,
				File:       file.Path,
				Line:       imp.Line,
				ImportPath: imp.Path,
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

func resolveImportedPackage(imp importDecl, packageNames []string) string {
	path := strings.TrimSuffix(imp.Path, ".*")

	for _, pkg := range packageNames {
		if imp.Wildcard && !imp.Static && path == pkg {
			return pkg
		}
		if path != pkg && strings.HasPrefix(path, pkg+".") {
			return pkg
		}
	}
	return ""
}

// internalParent implements the package-name analogue of Go's rule. The final
// "internal" segment wins, because it is the most restrictive one.
func internalParent(importPath, internalSegment string) (string, bool) {
	path := strings.TrimSuffix(importPath, ".*")
	parts := strings.Split(path, ".")
	last := -1
	for i, part := range parts {
		if part == internalSegment {
			last = i
		}
	}
	if last < 0 {
		return "", false
	}
	return strings.Join(parts[:last], "."), true
}

func hasPackagePrefix(pkg, prefix string) bool {
	return prefix == "" || pkg == prefix || strings.HasPrefix(pkg, prefix+".")
}

func cyclicComponents(graph packageGraph) [][]string {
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
	strongConnect = func(v string) {
		indices[v] = index
		lowlink[v] = index
		index++
		stack = append(stack, v)
		onStack[v] = true

		neighbors := sortedNeighbors(graph, v)
		for _, w := range neighbors {
			if indices[w] == -1 {
				strongConnect(w)
				if lowlink[w] < lowlink[v] {
					lowlink[v] = lowlink[w]
				}
			} else if onStack[w] && indices[w] < lowlink[v] {
				lowlink[v] = indices[w]
			}
		}

		if lowlink[v] != indices[v] {
			return
		}

		var component []string
		for {
			w := stack[len(stack)-1]
			stack = stack[:len(stack)-1]
			onStack[w] = false
			component = append(component, w)
			if w == v {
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

func sortedNeighbors(graph packageGraph, node string) []string {
	neighbors := make([]string, 0, len(graph[node]))
	for neighbor := range graph[node] {
		neighbors = append(neighbors, neighbor)
	}
	sort.Strings(neighbors)
	return neighbors
}

// dependencyLayers orders packages from dependencies to dependents. Packages
// in the same layer do not depend on one another, so an entire layer can be
// processed before moving to the next one.
func dependencyLayers(graph packageGraph) ([][]string, []string) {
	dependencyCount := make(map[string]int, len(graph))
	dependents := make(map[string][]string, len(graph))
	var ready []string

	for pkg, dependencies := range graph {
		dependencyCount[pkg] = len(dependencies)
		if len(dependencies) == 0 {
			ready = append(ready, pkg)
		}
		for dependency := range dependencies {
			dependents[dependency] = append(dependents[dependency], pkg)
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
	for pkg := range graph {
		if !processed[pkg] {
			blocked = append(blocked, pkg)
		}
	}
	sort.Strings(blocked)
	return layers, blocked
}

func representativeCycle(component []string, graph packageGraph) []string {
	allowed := make(map[string]bool, len(component))
	for _, pkg := range component {
		allowed[pkg] = true
	}

	state := make(map[string]int)
	position := make(map[string]int)
	var path []string
	var cycle []string

	var visit func(string) bool
	visit = func(node string) bool {
		state[node] = 1
		position[node] = len(path)
		path = append(path, node)

		for _, next := range sortedNeighbors(graph, node) {
			if !allowed[next] {
				continue
			}
			switch state[next] {
			case 0:
				if visit(next) {
					return true
				}
			case 1:
				start := position[next]
				cycle = append(cycle, path[start:]...)
				cycle = append(cycle, next)
				return true
			}
		}

		path = path[:len(path)-1]
		delete(position, node)
		state[node] = 2
		return false
	}

	for _, pkg := range component {
		if state[pkg] == 0 && visit(pkg) {
			return cycle
		}
	}
	return nil
}

func printInternalViolations(violations []internalViolation) {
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

func printCycles(components [][]string, graph packageGraph) {
	if len(components) == 0 {
		return
	}
	fmt.Println("\nPackage cycles:")
	for i, component := range components {
		fmt.Printf("  Cycle group %d (%d packages):\n", i+1, len(component))
		cycle := representativeCycle(component, graph)
		if len(cycle) > 0 {
			fmt.Printf("    %s\n", strings.Join(cycle, " -> "))
		}

		member := make(map[string]bool, len(component))
		for _, pkg := range component {
			member[pkg] = true
		}
		for _, from := range component {
			for _, to := range sortedNeighbors(graph, from) {
				if !member[to] {
					continue
				}
				evidence := graph[from][to]
				sort.Slice(evidence, func(i, j int) bool {
					if evidence[i].File != evidence[j].File {
						return evidence[i].File < evidence[j].File
					}
					return evidence[i].Line < evidence[j].Line
				})
				first := evidence[0]
				fmt.Printf("    %s -> %s at %s:%d (import %s)\n",
					from, to, first.File, first.Line, first.ImportPath)
				if len(evidence) > 1 {
					fmt.Printf("      plus %d more import(s) for this edge\n", len(evidence)-1)
				}
			}
		}
	}
}

func printPackageOrder(layers [][]string, blocked []string, graph packageGraph) {
	fmt.Println("\nPackage dependency order:")
	if len(layers) == 0 && len(blocked) == 0 {
		fmt.Println("  (no packages)")
		return
	}

	packageLevels := make(map[string]int, len(graph))
	for level, packages := range layers {
		for _, pkg := range packages {
			packageLevels[pkg] = level
		}
	}

	for level, packages := range layers {
		fmt.Printf("Level %d:\n", level)
		for _, pkg := range packages {
			printPackageImports(pkg, graph, packageLevels)
		}
	}

	if len(blocked) > 0 {
		fmt.Println("Unorderable (part of or dependent on a package cycle):")
		for _, pkg := range blocked {
			printPackageImports(pkg, graph, packageLevels)
		}
	}
}

type packageImportLayer struct {
	Level    int
	Packages []string
}

func directImportsByLayer(pkg string, graph packageGraph, packageLevels map[string]int) ([]packageImportLayer, []string) {
	byLevel := make(map[int][]string)
	var unorderable []string
	for _, imported := range sortedNeighbors(graph, pkg) {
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

	imports := make([]packageImportLayer, 0, len(levels))
	for _, level := range levels {
		imports = append(imports, packageImportLayer{Level: level, Packages: byLevel[level]})
	}
	return imports, unorderable
}

func printPackageImports(pkg string, graph packageGraph, packageLevels map[string]int) {
	writePackageImports(os.Stdout, pkg, graph, packageLevels)
}

func writePackageImports(w io.Writer, pkg string, graph packageGraph, packageLevels map[string]int) {
	fmt.Fprintf(w, "  %s\n", pkg)
	fmt.Fprintln(w, "    importsFrom:")

	imports, unorderable := directImportsByLayer(pkg, graph, packageLevels)
	if len(imports) == 0 && len(unorderable) == 0 {
		fmt.Fprintln(w, "      [ ]")
		fmt.Fprintln(w)
		return
	}

	for _, layer := range imports {
		fmt.Fprintf(w, "      L%d : [\n", layer.Level)
		fmt.Fprintf(w, "        %s\n", strings.Join(layer.Packages, " "))
		fmt.Fprintln(w, "      ]")
	}
	if len(unorderable) > 0 {
		fmt.Fprintln(w, "      unorderable : [")
		fmt.Fprintf(w, "        %s\n", strings.Join(unorderable, " "))
		fmt.Fprintln(w, "      ]")
	}
	fmt.Fprintln(w)
}

type graphPayload struct {
	Stats    graphStats    `json:"stats"`
	Elements graphElements `json:"elements"`
}

type graphStats struct {
	Files        int `json:"files"`
	Packages     int `json:"packages"`
	Dependencies int `json:"dependencies"`
	Cycles       int `json:"cycles"`
	Violations   int `json:"violations"`
}

type graphElements struct {
	Nodes []graphNode `json:"nodes"`
	Edges []graphEdge `json:"edges"`
}

type graphNode struct {
	Data    graphNodeData `json:"data"`
	Classes string        `json:"classes,omitempty"`
}

type graphNodeData struct {
	ID             string `json:"id"`
	Label          string `json:"label"`
	Kind           string `json:"kind"`
	Files          int    `json:"files"`
	Incoming       int    `json:"incoming"`
	Outgoing       int    `json:"outgoing"`
	CycleGroup     int    `json:"cycleGroup,omitempty"`
	ViolationCount int    `json:"violationCount,omitempty"`
}

type graphEdge struct {
	Data    graphEdgeData `json:"data"`
	Classes string        `json:"classes,omitempty"`
}

type graphEdgeData struct {
	ID       string   `json:"id"`
	Source   string   `json:"source"`
	Target   string   `json:"target"`
	Kind     string   `json:"kind"`
	Count    int      `json:"count"`
	Evidence []string `json:"evidence"`
}

func makeGraphPayload(
	fileCount int,
	packages map[string][]javaFile,
	graph packageGraph,
	violations []internalViolation,
	cycles [][]string,
	internalSegment string,
) graphPayload {
	cycleGroup := make(map[string]int)
	for i, component := range cycles {
		for _, pkg := range component {
			cycleGroup[pkg] = i + 1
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
	for pkg := range packages {
		packageNames = append(packageNames, pkg)
	}
	sort.Strings(packageNames)

	payload := graphPayload{
		Stats: graphStats{
			Files:        fileCount,
			Packages:     len(packages),
			Dependencies: dependencyCount,
			Cycles:       len(cycles),
			Violations:   len(violations),
		},
	}

	for _, pkg := range packageNames {
		var classes []string
		if packageContainsSegment(pkg, internalSegment) {
			classes = append(classes, "internal")
		}
		if cycleGroup[pkg] != 0 {
			classes = append(classes, "cyclic")
		}
		if violationCount[pkg] != 0 {
			classes = append(classes, "violator")
		}
		payload.Elements.Nodes = append(payload.Elements.Nodes, graphNode{
			Data: graphNodeData{
				ID:             pkg,
				Label:          pkg,
				Kind:           "package",
				Files:          len(packages[pkg]),
				Incoming:       incoming[pkg],
				Outgoing:       outgoing[pkg],
				CycleGroup:     cycleGroup[pkg],
				ViolationCount: violationCount[pkg],
			},
			Classes: strings.Join(classes, " "),
		})
	}

	for _, from := range packageNames {
		for _, to := range sortedNeighbors(graph, from) {
			evidence := append([]edgeEvidence(nil), graph[from][to]...)
			sort.Slice(evidence, func(i, j int) bool {
				if evidence[i].File != evidence[j].File {
					return evidence[i].File < evidence[j].File
				}
				if evidence[i].Line != evidence[j].Line {
					return evidence[i].Line < evidence[j].Line
				}
				return evidence[i].ImportPath < evidence[j].ImportPath
			})

			summaries := make([]string, 0, len(evidence))
			for _, item := range evidence {
				summaries = append(summaries, fmt.Sprintf("%s:%d — import %s", filepath.ToSlash(item.File), item.Line, item.ImportPath))
			}

			classes := "dependency"
			if cycleGroup[from] != 0 && cycleGroup[from] == cycleGroup[to] {
				classes += " cycle"
			}
			payload.Elements.Edges = append(payload.Elements.Edges, graphEdge{
				Data: graphEdgeData{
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

	resolutionOrder := append([]string(nil), packageNames...)
	sort.Slice(resolutionOrder, func(i, j int) bool {
		if len(resolutionOrder[i]) != len(resolutionOrder[j]) {
			return len(resolutionOrder[i]) > len(resolutionOrder[j])
		}
		return resolutionOrder[i] < resolutionOrder[j]
	})

	externalNodes := make(map[string]bool)
	for i, violation := range violations {
		wildcard := strings.HasSuffix(violation.ImportedPath, ".*")
		target := resolveImportedPackage(importDecl{Path: violation.ImportedPath, Wildcard: wildcard}, resolutionOrder)
		if target == "" {
			target = "external:" + violation.ImportedPath
			if !externalNodes[target] {
				externalNodes[target] = true
				payload.Elements.Nodes = append(payload.Elements.Nodes, graphNode{
					Data: graphNodeData{
						ID:    target,
						Label: violation.ImportedPath,
						Kind:  "unscanned import",
					},
					Classes: "external internal",
				})
			}
		}

		payload.Elements.Edges = append(payload.Elements.Edges, graphEdge{
			Data: graphEdgeData{
				ID:     fmt.Sprintf("violation:%d:%s->%s", i, violation.Importer, target),
				Source: violation.Importer,
				Target: target,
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

func packageContainsSegment(pkg, segment string) bool {
	for _, part := range strings.Split(pkg, ".") {
		if part == segment {
			return true
		}
	}
	return false
}

func serveGraph(payload graphPayload, port int, noOpen bool) error {
	token, err := randomToken()
	if err != nil {
		return fmt.Errorf("create shutdown token: %w", err)
	}

	listener, err := net.Listen("tcp", fmt.Sprintf("127.0.0.1:%d", port))
	if err != nil {
		return fmt.Errorf("listen on localhost: %w", err)
	}
	defer listener.Close()

	page := strings.ReplaceAll(graphHTML, "__SHUTDOWN_TOKEN__", token)
	shutdownRequested := make(chan struct{})
	var shutdownOnce sync.Once

	mux := http.NewServeMux()
	mux.HandleFunc("/", func(w http.ResponseWriter, r *http.Request) {
		if r.URL.Path != "/" {
			http.NotFound(w, r)
			return
		}
		if r.Method != http.MethodGet {
			w.Header().Set("Allow", http.MethodGet)
			http.Error(w, "method not allowed", http.StatusMethodNotAllowed)
			return
		}
		w.Header().Set("Content-Type", "text/html; charset=utf-8")
		w.Header().Set("Cache-Control", "no-store")
		_, _ = w.Write([]byte(page))
	})
	mux.HandleFunc("/api/graph", func(w http.ResponseWriter, r *http.Request) {
		if r.Method != http.MethodGet {
			w.Header().Set("Allow", http.MethodGet)
			http.Error(w, "method not allowed", http.StatusMethodNotAllowed)
			return
		}
		w.Header().Set("Content-Type", "application/json; charset=utf-8")
		w.Header().Set("Cache-Control", "no-store")
		if err := json.NewEncoder(w).Encode(payload); err != nil {
			slog.Error("graph response error", "error", err)
		}
	})
	mux.HandleFunc("/shutdown", func(w http.ResponseWriter, r *http.Request) {
		if r.Method != http.MethodPost {
			w.Header().Set("Allow", http.MethodPost)
			http.Error(w, "method not allowed", http.StatusMethodNotAllowed)
			return
		}
		if r.Header.Get("X-Javadeps-Token") != token {
			http.Error(w, "forbidden", http.StatusForbidden)
			return
		}
		w.WriteHeader(http.StatusNoContent)
		shutdownOnce.Do(func() { close(shutdownRequested) })
	})

	server := &http.Server{
		Handler:           mux,
		ReadHeaderTimeout: 5 * time.Second,
		IdleTimeout:       30 * time.Second,
	}
	serveResult := make(chan error, 1)
	go func() {
		serveResult <- server.Serve(listener)
	}()

	url := "http://" + listener.Addr().String() + "/"
	fmt.Printf("\nGraph viewer: %s\n", url)
	fmt.Println("The viewer is loopback-only. Stop it with Ctrl+C or the button in the page.")
	if !noOpen {
		if err := openBrowser(url); err != nil {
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

func randomToken() (string, error) {
	buffer := make([]byte, 16)
	if _, err := rand.Read(buffer); err != nil {
		return "", err
	}
	return hex.EncodeToString(buffer), nil
}

func openBrowser(url string) error {
	var command *exec.Cmd
	switch runtime.GOOS {
	case "windows":
		command = exec.Command("rundll32", "url.dll,FileProtocolHandler", url)
	case "darwin":
		command = exec.Command("open", url)
	case "linux":
		if isWSL() {
			command = exec.Command("cmd.exe", "/c", "start", "", url)
		} else {
			command = exec.Command("xdg-open", url)
		}
	default:
		return fmt.Errorf("unsupported platform %s; open %s manually", runtime.GOOS, url)
	}
	if err := command.Start(); err != nil {
		return err
	}
	return nil
}

func isWSL() bool {
	if os.Getenv("WSL_DISTRO_NAME") != "" || os.Getenv("WSL_INTEROP") != "" {
		return true
	}
	content, err := os.ReadFile("/proc/version")
	return err == nil && strings.Contains(strings.ToLower(string(content)), "microsoft")
}

const graphHTML = `<!doctype html>
<html lang="en">
<head>
  <meta charset="utf-8">
  <meta name="viewport" content="width=device-width, initial-scale=1">
  <title>Java package dependency graph</title>
  <script src="https://cdn.jsdelivr.net/npm/cytoscape@3.34.0/dist/cytoscape.min.js"></script>
  <style>
    :root {
      color-scheme: light dark;
      --background: #f5f6f8;
      --panel: #ffffff;
      --text: #17191d;
      --muted: #616773;
      --border: #d8dce3;
      --accent: #315efb;
      --danger: #c9362b;
      --warning: #b55d00;
      --internal: #6941c6;
    }
    @media (prefers-color-scheme: dark) {
      :root {
        --background: #111318;
        --panel: #1a1d24;
        --text: #f3f4f7;
        --muted: #a7adba;
        --border: #343944;
        --accent: #7c9cff;
        --danger: #ff756b;
        --warning: #ffad57;
        --internal: #b69cff;
      }
    }
    * { box-sizing: border-box; }
    html, body { width: 100%; height: 100%; margin: 0; overflow: hidden; }
    body { font: 14px/1.45 system-ui, -apple-system, BlinkMacSystemFont, "Segoe UI", sans-serif; background: var(--background); color: var(--text); }
    button, input, select { font: inherit; }
    #app { display: grid; grid-template-rows: auto 1fr; width: 100%; height: 100%; }
    header { display: flex; flex-wrap: wrap; align-items: center; gap: 10px; padding: 10px 14px; background: var(--panel); border-bottom: 1px solid var(--border); }
    h1 { margin: 0 10px 0 0; font-size: 16px; white-space: nowrap; }
    .stats { display: flex; flex-wrap: wrap; gap: 6px; }
    .chip { padding: 3px 8px; border: 1px solid var(--border); border-radius: 999px; color: var(--muted); background: var(--background); }
    .controls { margin-left: auto; display: flex; flex-wrap: wrap; align-items: center; gap: 7px; }
    input, select, button { min-height: 32px; border: 1px solid var(--border); border-radius: 6px; background: var(--panel); color: var(--text); }
    input { width: min(280px, 30vw); padding: 5px 9px; }
    select, button { padding: 5px 9px; cursor: pointer; }
    button:hover { border-color: var(--accent); }
    button.danger:hover { border-color: var(--danger); color: var(--danger); }
    label { display: flex; align-items: center; gap: 5px; color: var(--muted); white-space: nowrap; }
    label input { width: auto; min-height: auto; }
    main { min-height: 0; display: grid; grid-template-columns: minmax(0, 1fr) 330px; }
    #cy { min-width: 0; min-height: 0; background: var(--background); }
    aside { min-width: 0; overflow: auto; padding: 14px; background: var(--panel); border-left: 1px solid var(--border); }
    aside h2 { margin: 0 0 8px; font-size: 15px; overflow-wrap: anywhere; }
    aside h3 { margin: 18px 0 6px; font-size: 13px; }
    aside p { margin: 6px 0; }
    dl { display: grid; grid-template-columns: auto 1fr; gap: 5px 10px; margin: 10px 0; }
    dt { color: var(--muted); }
    dd { margin: 0; overflow-wrap: anywhere; }
    ul { margin: 6px 0; padding-left: 20px; }
    li { margin: 5px 0; overflow-wrap: anywhere; }
    .legend { display: grid; grid-template-columns: auto 1fr; gap: 7px 9px; margin-top: 10px; color: var(--muted); }
    .swatch { width: 18px; height: 12px; border: 2px solid var(--border); border-radius: 4px; }
    .swatch.cycle { border-color: var(--danger); }
    .swatch.internal { border-color: var(--internal); }
    .swatch.violation { border-color: var(--warning); background: color-mix(in srgb, var(--warning) 20%, transparent); }
    .notice { padding: 9px; border: 1px solid var(--border); border-radius: 6px; color: var(--muted); background: var(--background); }
    .error { color: var(--danger); }
    @media (max-width: 900px) {
      main { grid-template-columns: 1fr; grid-template-rows: minmax(0, 1fr) 220px; }
      aside { border-left: 0; border-top: 1px solid var(--border); }
      .controls { margin-left: 0; width: 100%; }
      input { flex: 1; width: auto; }
    }
  </style>
</head>
<body>
<div id="app">
  <header>
    <h1>Java package dependencies</h1>
    <div id="stats" class="stats"></div>
    <div class="controls">
      <input id="search" type="search" placeholder="Find a package…" autocomplete="off">
      <select id="layout" aria-label="Graph layout">
        <option value="cose">Force-directed</option>
        <option value="breadthfirst">Dependency layers</option>
        <option value="circle">Circle</option>
        <option value="concentric">Concentric</option>
        <option value="grid">Grid</option>
      </select>
      <label><input id="problemsOnly" type="checkbox"> Problems only</label>
      <button id="relayout" type="button">Re-layout</button>
      <button id="fit" type="button">Fit</button>
      <button id="shutdown" class="danger" type="button">Stop server</button>
    </div>
  </header>
  <main>
    <div id="cy" aria-label="Interactive package dependency graph"></div>
    <aside id="details">
      <h2>Graph view</h2>
      <p class="notice">Click a package or dependency to inspect it. Drag nodes, scroll to zoom, and drag the background to pan.</p>
      <div class="legend">
        <span class="swatch cycle"></span><span>Package or dependency in a cycle</span>
        <span class="swatch internal"></span><span>Internal package</span>
        <span class="swatch violation"></span><span>Illegal internal import</span>
      </div>
    </aside>
  </main>
</div>
<script>
(() => {
  const shutdownToken = "__SHUTDOWN_TOKEN__";
  const details = document.getElementById('details');
  const stats = document.getElementById('stats');
  const search = document.getElementById('search');
  const problemsOnly = document.getElementById('problemsOnly');
  const layoutSelect = document.getElementById('layout');
  let cy;
 
  const escapeHtml = value => String(value ?? '')
    .replaceAll('&', '&amp;').replaceAll('<', '&lt;').replaceAll('>', '&gt;')
    .replaceAll('"', '&quot;').replaceAll("'", '&#039;');
 
  const layoutOptions = () => {
    const name = layoutSelect.value;
    if (name === 'cose') {
      return { name, animate: false, randomize: true, nodeRepulsion: 850000, idealEdgeLength: 130, edgeElasticity: 90, gravity: 0.18, padding: 35 };
    }
    if (name === 'breadthfirst') {
      return { name, directed: true, spacingFactor: 1.25, padding: 35 };
    }
    return { name, animate: false, padding: 35 };
  };
 
  const renderNode = node => {
    const d = node.data();
    const cycle = d.cycleGroup ? '<p class="error">Member of cycle group ' + d.cycleGroup + '</p>' : '';
    const violations = d.violationCount ? '<p class="error">Illegal internal imports: ' + d.violationCount + '</p>' : '';
    details.innerHTML = '<h2>' + escapeHtml(d.label) + '</h2>' + cycle + violations +
      '<dl><dt>Kind</dt><dd>' + escapeHtml(d.kind) + '</dd>' +
      '<dt>Java files</dt><dd>' + d.files + '</dd>' +
      '<dt>Incoming</dt><dd>' + d.incoming + '</dd>' +
      '<dt>Outgoing</dt><dd>' + d.outgoing + '</dd></dl>' +
      '<h3>Direct dependencies</h3><ul>' +
      node.outgoers('edge[kind = "dependency"]').map(edge => '<li>' + escapeHtml(edge.target().data('label')) + ' (' + edge.data('count') + ' import' + (edge.data('count') === 1 ? '' : 's') + ')</li>').join('') +
      '</ul><h3>Imported by</h3><ul>' +
      node.incomers('edge[kind = "dependency"]').map(edge => '<li>' + escapeHtml(edge.source().data('label')) + '</li>').join('') +
      '</ul>';
  };
 
  const renderEdge = edge => {
    const d = edge.data();
    const heading = d.kind === 'internal-violation' ? 'Illegal internal import' : 'Package dependency';
    details.innerHTML = '<h2>' + heading + '</h2>' +
      '<p><strong>' + escapeHtml(edge.source().data('label')) + '</strong> → <strong>' + escapeHtml(edge.target().data('label')) + '</strong></p>' +
      '<dl><dt>Imports</dt><dd>' + d.count + '</dd><dt>Kind</dt><dd>' + escapeHtml(d.kind) + '</dd></dl>' +
      '<h3>Evidence</h3><ul>' + d.evidence.map(item => '<li>' + escapeHtml(item) + '</li>').join('') + '</ul>';
  };
 
  const applyFilters = () => {
    if (!cy) return;
    const query = search.value.trim().toLowerCase();
    const onlyProblems = problemsOnly.checked;
    cy.batch(() => {
      cy.elements().removeClass('filtered dimmed match');
      cy.nodes().forEach(node => {
        const problem = node.hasClass('cyclic') || node.hasClass('violator') || node.hasClass('external');
        if (onlyProblems && !problem) node.addClass('filtered');
        if (query && !node.data('label').toLowerCase().includes(query)) node.addClass('dimmed');
        if (query && node.data('label').toLowerCase().includes(query)) node.addClass('match');
      });
      cy.edges().forEach(edge => {
        if (edge.source().hasClass('filtered') || edge.target().hasClass('filtered')) edge.addClass('filtered');
        if (query && !edge.source().hasClass('match') && !edge.target().hasClass('match')) edge.addClass('dimmed');
      });
    });
  };
 
  fetch('/api/graph', { cache: 'no-store' })
    .then(response => {
      if (!response.ok) throw new Error('HTTP ' + response.status);
      return response.json();
    })
    .then(payload => {
      const s = payload.stats;
      stats.innerHTML = [
        s.files + ' files', s.packages + ' packages', s.dependencies + ' dependencies',
        s.cycles + ' cycle groups', s.violations + ' violations'
      ].map(value => '<span class="chip">' + value + '</span>').join('');
 
      cy = cytoscape({
        container: document.getElementById('cy'),
        elements: payload.elements,
        minZoom: 0.05,
        maxZoom: 4,
        wheelSensitivity: 0.18,
        layout: layoutOptions(),
        style: [
          { selector: 'node', style: {
            'background-color': '#e5e8ef', 'border-color': '#727a89', 'border-width': 1.5,
            'label': 'data(label)', 'font-size': 10, 'color': '#22252b',
            'text-wrap': 'wrap', 'text-max-width': 150, 'text-valign': 'center', 'text-halign': 'center',
            'width': 68, 'height': 42, 'shape': 'round-rectangle', 'padding': 6
          }},
          { selector: 'node.internal', style: { 'border-color': '#6941c6', 'border-width': 3 }},
          { selector: 'node.cyclic', style: { 'border-color': '#c9362b', 'border-width': 4, 'background-color': '#ffe9e7' }},
          { selector: 'node.violator', style: { 'border-color': '#b55d00', 'border-width': 4, 'border-style': 'double' }},
          { selector: 'node.external', style: { 'shape': 'diamond', 'background-color': '#eeeeee', 'border-style': 'dashed', 'width': 52, 'height': 52 }},
          { selector: 'edge', style: {
            'width': 'mapData(count, 1, 12, 1.3, 5)', 'line-color': '#9299a7', 'target-arrow-color': '#9299a7',
            'target-arrow-shape': 'triangle', 'curve-style': 'bezier', 'arrow-scale': 0.8, 'opacity': 0.68
          }},
          { selector: 'edge.cycle', style: { 'line-color': '#c9362b', 'target-arrow-color': '#c9362b', 'width': 3, 'opacity': 0.95 }},
          { selector: 'edge.violation', style: { 'line-color': '#b55d00', 'target-arrow-color': '#b55d00', 'line-style': 'dashed', 'width': 4, 'opacity': 1 }},
          { selector: ':selected', style: { 'overlay-color': '#315efb', 'overlay-opacity': 0.12, 'overlay-padding': 8 }},
          { selector: '.filtered', style: { 'display': 'none' }},
          { selector: '.dimmed', style: { 'opacity': 0.09 }},
          { selector: 'node.match', style: { 'border-color': '#315efb', 'border-width': 5, 'opacity': 1 }},
          { selector: 'edge.match', style: { 'opacity': 1 }}
        ]
      });
 
      cy.on('tap', 'node', event => renderNode(event.target));
      cy.on('tap', 'edge', event => renderEdge(event.target));
      cy.on('tap', event => {
        if (event.target === cy) {
          details.innerHTML = '<h2>Graph view</h2><p class="notice">Click a package or dependency to inspect it. Drag nodes, scroll to zoom, and drag the background to pan.</p>';
        }
      });
    })
    .catch(error => {
      details.innerHTML = '<h2 class="error">Could not load graph</h2><p>' + escapeHtml(error.message) + '</p>';
    });
 
  search.addEventListener('input', applyFilters);
  problemsOnly.addEventListener('change', () => { applyFilters(); if (cy) cy.fit(cy.elements(':visible'), 35); });
  document.getElementById('fit').addEventListener('click', () => cy && cy.fit(cy.elements(':visible'), 35));
  document.getElementById('relayout').addEventListener('click', () => cy && cy.layout(layoutOptions()).run());
  layoutSelect.addEventListener('change', () => cy && cy.layout(layoutOptions()).run());
  document.getElementById('shutdown').addEventListener('click', async () => {
    const button = document.getElementById('shutdown');
    button.disabled = true;
    button.textContent = 'Stopping…';
    try {
      await fetch('/shutdown', { method: 'POST', headers: { 'X-Javadeps-Token': shutdownToken } });
      document.body.innerHTML = '<main style="padding:2rem;font:16px system-ui"><h1>Graph server stopped</h1><p>You may close this tab.</p></main>';
    } catch (error) {
      button.disabled = false;
      button.textContent = 'Stop server';
      alert('Could not stop the server: ' + error.message);
    }
  });
})();
</script>
</body>
</html>`
