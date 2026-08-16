package main

import (
	"strings"
	"testing"
)

func TestParseArgumentsRequiresOneLanguage(t *testing.T) {
	tests := []struct {
		name    string
		args    []string
		wantErr string
	}{
		{name: "neither", args: nil, wantErr: "either -java or -js is required"},
		{name: "both", args: []string{"-java", "-js"}, wantErr: "-java and -js cannot be used together"},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			_, _, err := parseArguments(test.args, &strings.Builder{})
			if err == nil || err.Error() != test.wantErr {
				t.Fatalf("parseArguments() error = %v, want %q", err, test.wantErr)
			}
		})
	}
}

func TestParseArgumentsDelegationOptions(t *testing.T) {
	language, options, err := parseArguments([]string{
		"-js",
		"-root", "client/src",
		"-root", "shared/src",
		"-exclude-dir", "generated",
		"-types",
		"-order",
	}, &strings.Builder{})
	if err != nil {
		t.Fatal(err)
	}
	if language.Java || !language.JS {
		t.Fatalf("language = %#v, want JavaScript", language)
	}
	if got, want := strings.Join(options.Roots, ","), "client/src,shared/src"; got != want {
		t.Fatalf("roots = %q, want %q", got, want)
	}
	if got, want := strings.Join(options.Excludes, ","), "generated"; got != want {
		t.Fatalf("excludes = %q, want %q", got, want)
	}
	if !options.IncludeTypes || !options.PackageOrder {
		t.Fatalf("options = %#v, want types and order enabled", options)
	}
}

func TestParseArgumentsDefaultsRoot(t *testing.T) {
	language, options, err := parseArguments([]string{"-java"}, &strings.Builder{})
	if err != nil {
		t.Fatal(err)
	}
	if !language.Java || language.JS {
		t.Fatalf("language = %#v, want Java", language)
	}
	if len(options.Roots) != 1 || options.Roots[0] != "." {
		t.Fatalf("roots = %#v, want [.]", options.Roots)
	}
}

func TestParseArgumentsRejectsTypesForJava(t *testing.T) {
	if _, _, err := parseArguments([]string{"-java", "-types"}, &strings.Builder{}); err == nil {
		t.Fatal("parseArguments() error = nil, want -types language error")
	}
}
