package main

import (
	"os"
	"path/filepath"
	"reflect"
	"sort"
	"strings"
	"testing"
)

func TestParseESMImports(t *testing.T) {
	path := filepath.Join(t.TempDir(), "source.ts")
	source := `import runtime from "@example/runtime";
import { type First, type Second as Alias } from './types.js';
import { type Shape, value } from "./mixed.js";
import type DefaultType from "./default.js";
import "./side-effect.js";
import * as namespace from "./namespace.js";
import { type as runtimeNamedType } from "./named-type.js";
const commonJS = require("./common.cjs");
const dynamic = import("./dynamic.js");
const text = ` + "`import fake from './template.js'`" + `;
const pattern = /import fake from "\.\/regex.js"/;
const quotient = 10 / 2;
import afterDivision from "./after-division.js";
function nested() { const word = "import nested from './nested.js'"; }
// import comment from "./comment.js";
`
	if err := os.WriteFile(path, []byte(source), 0o600); err != nil {
		t.Fatal(err)
	}

	imports, err := parseESMImports(path)
	if err != nil {
		t.Fatal(err)
	}
	want := []esmImport{
		{Specifier: "@example/runtime", Line: 1},
		{Specifier: "./types.js", Line: 2, TypeOnly: true},
		{Specifier: "./mixed.js", Line: 3},
		{Specifier: "./default.js", Line: 4, TypeOnly: true},
		{Specifier: "./side-effect.js", Line: 5},
		{Specifier: "./namespace.js", Line: 6},
		{Specifier: "./named-type.js", Line: 7},
		{Specifier: "./after-division.js", Line: 13},
	}
	if !reflect.DeepEqual(imports, want) {
		t.Fatalf("parseESMImports() = %#v, want %#v", imports, want)
	}
}

func TestScanAndBuildJavaScriptGraphWithOptionalTypes(t *testing.T) {
	root := t.TempDir()
	writeJSTestFile(t, filepath.Join(root, "packages", "app", "package.json"), `{"name":"@example/app"}`)
	writeJSTestFile(t, filepath.Join(root, "packages", "app", "src", "index.ts"), `
import { run } from "@example/runtime/subpath";
import type { Model } from "@example/model";
`)
	writeJSTestFile(t, filepath.Join(root, "packages", "runtime", "package.json"), `{"name":"@example/runtime"}`)
	writeJSTestFile(t, filepath.Join(root, "packages", "runtime", "index.js"), `export const run = () => {};`)
	writeJSTestFile(t, filepath.Join(root, "packages", "model", "package.json"), `{"name":"@example/model"}`)
	writeJSTestFile(t, filepath.Join(root, "packages", "model", "index.ts"), `export interface Model { id: string }`)

	files, packages, errs := scanJavaScriptRoots([]string{root}, jsExcludedDirectories(nil))
	if len(errs) > 0 {
		t.Fatalf("scanJavaScriptRoots() errors = %v", errs)
	}
	if len(files) != 3 || len(packages) != 3 {
		t.Fatalf("scanJavaScriptRoots() found %d files in %d packages, want 3 files in 3 packages", len(files), len(packages))
	}

	withoutTypes, violations := buildJavaScriptGraph(files, packages, "internal", false)
	if len(violations) != 0 {
		t.Fatalf("buildJavaScriptGraph() violations = %v, want none", violations)
	}
	if got := jsSortedNeighbors(withoutTypes, "@example/app/src"); !reflect.DeepEqual(got, []string{"@example/runtime"}) {
		t.Fatalf("without -types app imports = %v, want runtime only", got)
	}

	withTypes, violations := buildJavaScriptGraph(files, packages, "internal", true)
	if len(violations) != 0 {
		t.Fatalf("buildJavaScriptGraph() violations = %v, want none", violations)
	}
	want := []string{"@example/model", "@example/runtime"}
	if got := jsSortedNeighbors(withTypes, "@example/app/src"); !reflect.DeepEqual(got, want) {
		t.Fatalf("with -types app imports = %v, want %v", got, want)
	}
}

func TestAncestorTSConfigAliasCreatesSourceDirectoryPackages(t *testing.T) {
	project := t.TempDir()
	writeJSTestFile(t, filepath.Join(project, "package.json"), `{"name":"cockpit"}`)
	writeJSTestFile(t, filepath.Join(project, "tsconfig.json"), `{
  // JSONC comments and trailing commas are valid in tsconfig files.
  "compilerOptions": {
    "paths": {
      "@/*": ["./src/*"],
    },
  },
}`)
	writeJSTestFile(t, filepath.Join(project, "src", "api", "model.ts"), `export const model = true;`)
	writeJSTestFile(t, filepath.Join(project, "src", "store", "index.ts"), `import { model } from "@/api/model.js";`)

	sourceRoot := filepath.Join(project, "src")
	files, packages, errs := scanJavaScriptRoots([]string{sourceRoot}, jsExcludedDirectories(nil))
	if len(errs) > 0 {
		t.Fatalf("scanJavaScriptRoots() errors = %v", errs)
	}
	if _, ok := packages["@/api"]; !ok {
		t.Fatalf("packages = %v, missing @/api", sortedJSTestMapKeys(packages))
	}
	if _, ok := packages["@/store"]; !ok {
		t.Fatalf("packages = %v, missing @/store", sortedJSTestMapKeys(packages))
	}

	graph, violations := buildJavaScriptGraph(files, packages, "internal", false)
	if len(violations) != 0 {
		t.Fatalf("buildJavaScriptGraph() violations = %v, want none", violations)
	}
	if got := jsSortedNeighbors(graph, "@/store"); !reflect.DeepEqual(got, []string{"@/api"}) {
		t.Fatalf("@/store imports = %v, want [@/api]", got)
	}
}

func TestAtSlashAliasFallsBackToScanRoot(t *testing.T) {
	root := t.TempDir()
	writeJSTestFile(t, filepath.Join(root, "api", "model.ts"), `export const model = true;`)
	writeJSTestFile(t, filepath.Join(root, "store", "index.ts"), `import { model } from "@/api/model.ts";`)

	files, packages, errs := scanJavaScriptRoots([]string{root}, jsExcludedDirectories(nil))
	if len(errs) > 0 {
		t.Fatalf("scanJavaScriptRoots() errors = %v", errs)
	}
	graph, _ := buildJavaScriptGraph(files, packages, "internal", false)
	rootName := implicitJSPackageName(root)
	if got := jsSortedNeighbors(graph, rootName+"/store"); !reflect.DeepEqual(got, []string{rootName + "/api"}) {
		t.Fatalf("fallback @/ import dependencies = %v, want [%s/api]", got, rootName)
	}
}

func TestRelativeImportCrossesPackageBoundary(t *testing.T) {
	root := t.TempDir()
	writeJSTestFile(t, filepath.Join(root, "app", "package.json"), `{"name":"app"}`)
	writeJSTestFile(t, filepath.Join(root, "app", "index.ts"), `import { shared } from "../shared/index.js";`)
	writeJSTestFile(t, filepath.Join(root, "shared", "package.json"), `{"name":"shared"}`)
	writeJSTestFile(t, filepath.Join(root, "shared", "index.ts"), `export const shared = true;`)

	files, packages, errs := scanJavaScriptRoots([]string{root}, jsExcludedDirectories(nil))
	if len(errs) > 0 {
		t.Fatalf("scanJavaScriptRoots() errors = %v", errs)
	}
	graph, _ := buildJavaScriptGraph(files, packages, "internal", false)
	if got := jsSortedNeighbors(graph, "app"); !reflect.DeepEqual(got, []string{"shared"}) {
		t.Fatalf("relative import dependencies = %v, want [shared]", got)
	}
}

func TestInternalImportsUseESMSubpathsAndLocalDirectories(t *testing.T) {
	root := t.TempDir()
	writeJSTestFile(t, filepath.Join(root, "app", "package.json"), `{"name":"@scope/app"}`)
	writeJSTestFile(t, filepath.Join(root, "app", "index.ts"), `
import "@scope/lib/internal/secret";
import "external/internal/secret";
import "../lib/internal/secret.js";
`)
	writeJSTestFile(t, filepath.Join(root, "lib", "package.json"), `{"name":"@scope/lib"}`)
	writeJSTestFile(t, filepath.Join(root, "lib", "internal", "secret.ts"), `export const secret = true;`)

	files, packages, errs := scanJavaScriptRoots([]string{root}, jsExcludedDirectories(nil))
	if len(errs) > 0 {
		t.Fatalf("scanJavaScriptRoots() errors = %v", errs)
	}
	_, violations := buildJavaScriptGraph(files, packages, "internal", false)
	if len(violations) != 3 {
		t.Fatalf("buildJavaScriptGraph() found %d internal violations, want 3: %#v", len(violations), violations)
	}
	if violations[0].ImportedPackage != "@scope/lib/internal" || violations[0].RequiredScope != "@scope/lib" {
		t.Errorf("bare internal violation = %#v", violations[0])
	}
	if violations[1].ImportedPackage != "external:external/internal/secret" || violations[1].RequiredScope != "external" {
		t.Errorf("external internal violation = %#v", violations[1])
	}
	wantLocalScope := filepath.ToSlash(filepath.Join(root, "lib"))
	if violations[2].ImportedPackage != "@scope/lib/internal" || violations[2].RequiredScope != wantLocalScope {
		t.Errorf("relative internal violation = %#v, want scope %q", violations[2], wantLocalScope)
	}
}

func TestJSDependencyLayersAndOutput(t *testing.T) {
	graph := jsTestGraph(map[string][]string{
		"app":     {"model", "runtime"},
		"model":   nil,
		"runtime": {"model"},
	})
	layers, blocked := jsDependencyLayers(graph)
	wantLayers := [][]string{{"model"}, {"runtime"}, {"app"}}
	if !reflect.DeepEqual(layers, wantLayers) || len(blocked) != 0 {
		t.Fatalf("jsDependencyLayers() = %#v, %#v; want %#v, none", layers, blocked, wantLayers)
	}

	levels := map[string]int{"model": 0, "runtime": 1, "app": 2}
	var output strings.Builder
	writeJSPackageImports(&output, "app", graph, levels)
	wantOutput := "  app\n" +
		"    importsFrom:\n" +
		"      L0 : [\n" +
		"        model\n" +
		"      ]\n" +
		"      L1 : [\n" +
		"        runtime\n" +
		"      ]\n\n"
	if output.String() != wantOutput {
		t.Fatalf("writeJSPackageImports() = %q, want %q", output.String(), wantOutput)
	}
}

func TestJSGraphPayloadIncludesUnscannedInternalTarget(t *testing.T) {
	packages := map[string][]jsSourceFile{
		"app": {{Path: "app/index.ts", Package: "app"}},
	}
	graph := jsTestGraph(map[string][]string{"app": nil})
	violations := []jsInternalViolation{{
		Importer:        "app",
		ImportedPackage: "external:vendor/internal/secret",
		ImportedPath:    "vendor/internal/secret",
		RequiredScope:   "vendor",
		File:            "app/index.ts",
		Line:            1,
	}}

	payload := makeJSGraphPayload(1, packages, graph, violations, nil, "internal")
	if len(payload.Elements.Nodes) != 2 {
		t.Fatalf("makeJSGraphPayload() nodes = %#v, want app and external target", payload.Elements.Nodes)
	}
	if payload.Elements.Nodes[1].Data.ID != "external:vendor/internal/secret" {
		t.Fatalf("external graph node = %#v", payload.Elements.Nodes[1])
	}
	if len(payload.Elements.Edges) != 1 || payload.Elements.Edges[0].Data.Target != "external:vendor/internal/secret" {
		t.Fatalf("violation graph edge = %#v", payload.Elements.Edges)
	}
}

func writeJSTestFile(t *testing.T, path, content string) {
	t.Helper()
	if err := os.MkdirAll(filepath.Dir(path), 0o700); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(path, []byte(content), 0o600); err != nil {
		t.Fatal(err)
	}
}

func jsTestGraph(dependencies map[string][]string) jsPackageGraph {
	graph := make(jsPackageGraph, len(dependencies))
	for packageName, packageDependencies := range dependencies {
		graph[packageName] = make(map[string][]jsDependencyEvidence, len(packageDependencies))
		for _, dependency := range packageDependencies {
			graph[packageName][dependency] = nil
		}
	}
	return graph
}

func sortedJSTestMapKeys(values map[string][]jsSourceFile) []string {
	keys := make([]string, 0, len(values))
	for key := range values {
		keys = append(keys, key)
	}
	sort.Strings(keys)
	return keys
}
