package main

import (
	"reflect"
	"strings"
	"testing"
)

func TestDependencyLayers(t *testing.T) {
	graph := testGraph(map[string][]string{
		"app":      {"service", "shared"},
		"database": {"model"},
		"model":    nil,
		"service":  {"database", "shared"},
		"shared":   nil,
	})

	layers, blocked := dependencyLayers(graph)
	wantLayers := [][]string{
		{"model", "shared"},
		{"database"},
		{"service"},
		{"app"},
	}
	if !reflect.DeepEqual(layers, wantLayers) {
		t.Fatalf("dependencyLayers() layers = %#v, want %#v", layers, wantLayers)
	}
	if len(blocked) != 0 {
		t.Fatalf("dependencyLayers() blocked = %#v, want none", blocked)
	}
}

func TestDependencyLayersSeparatesCyclesAndTheirDependents(t *testing.T) {
	graph := testGraph(map[string][]string{
		"cycle.a":     {"cycle.b"},
		"cycle.b":     {"cycle.a"},
		"independent": nil,
		"ready.later": {"independent"},
		"blocked":     {"cycle.a", "independent"},
	})

	layers, blocked := dependencyLayers(graph)
	wantLayers := [][]string{
		{"independent"},
		{"ready.later"},
	}
	wantBlocked := []string{"blocked", "cycle.a", "cycle.b"}
	if !reflect.DeepEqual(layers, wantLayers) {
		t.Fatalf("dependencyLayers() layers = %#v, want %#v", layers, wantLayers)
	}
	if !reflect.DeepEqual(blocked, wantBlocked) {
		t.Fatalf("dependencyLayers() blocked = %#v, want %#v", blocked, wantBlocked)
	}
}

func TestDirectImportsByLayer(t *testing.T) {
	graph := testGraph(map[string][]string{
		"net.boxsix.cockengine.www": {"net.boxsix.cockengine.model", "net.boxsix.cockengine.api", "net.boxsix.cockengine.cycle"},
		"net.boxsix.cockengine.api": nil,
	})
	packageLevels := map[string]int{
		"net.boxsix.cockengine.api":   0,
		"net.boxsix.cockengine.model": 2,
		"net.boxsix.cockengine.www":   3,
	}

	imports, unorderable := directImportsByLayer("net.boxsix.cockengine.www", graph, packageLevels)
	wantImports := []packageImportLayer{
		{Level: 0, Packages: []string{"net.boxsix.cockengine.api"}},
		{Level: 2, Packages: []string{"net.boxsix.cockengine.model"}},
	}
	wantUnorderable := []string{"net.boxsix.cockengine.cycle"}
	if !reflect.DeepEqual(imports, wantImports) {
		t.Errorf("directImportsByLayer() imports = %#v, want %#v", imports, wantImports)
	}
	if !reflect.DeepEqual(unorderable, wantUnorderable) {
		t.Errorf("directImportsByLayer() unorderable = %#v, want %#v", unorderable, wantUnorderable)
	}
}

func TestWritePackageImports(t *testing.T) {
	graph := testGraph(map[string][]string{
		"net.boxsix.cockengine.www": {"net.boxsix.cockengine.model", "net.boxsix.cockengine.api"},
	})
	packageLevels := map[string]int{
		"net.boxsix.cockengine.api":   1,
		"net.boxsix.cockengine.model": 2,
	}

	var output strings.Builder
	writePackageImports(&output, "net.boxsix.cockengine.www", graph, packageLevels)
	want := "  net.boxsix.cockengine.www\n" +
		"    importsFrom:\n" +
		"      L1 : [\n" +
		"        net.boxsix.cockengine.api\n" +
		"      ]\n" +
		"      L2 : [\n" +
		"        net.boxsix.cockengine.model\n" +
		"      ]\n\n"
	if output.String() != want {
		t.Errorf("writePackageImports() output = %q, want %q", output.String(), want)
	}
}

func testGraph(dependencies map[string][]string) packageGraph {
	graph := make(packageGraph, len(dependencies))
	for pkg, packageDependencies := range dependencies {
		graph[pkg] = make(map[string][]edgeEvidence, len(packageDependencies))
		for _, dependency := range packageDependencies {
			graph[pkg][dependency] = nil
		}
	}
	return graph
}
