// cycle-detector scans Java or JavaScript/TypeScript source packages, reports
// dependency cycles, and enforces Go-style "internal" visibility.
//
// Usage:
//
//	go run . -java -root .
//	go run . -js -root . -types
//	go run . -js -root . -order
//	go run . -java -root . -graph
//
// Exactly one of -java and -js is required.
//
// Exit codes:
//
//	0: no cycles or internal-package violations
//	1: at least one cycle or internal-package violation
//	2: invalid arguments or scanning/parsing failed
package main

import (
	"errors"
	"flag"
	"fmt"
	"io"
	"log/slog"
	"os"
	"strings"
)

type scannerOptions struct {
	Roots           []string
	Excludes        []string
	InternalName    string
	IncludeTypes    bool
	Quiet           bool
	PackageOrder    bool
	GraphView       bool
	GraphServerPort int
	GraphNoOpen     bool
}

type languageSelection struct {
	Java bool
	JS   bool
}

type repeatedString []string

func (values *repeatedString) String() string { return strings.Join(*values, ",") }
func (values *repeatedString) Set(value string) error {
	if strings.TrimSpace(value) == "" {
		return errors.New("value must not be empty")
	}
	*values = append(*values, value)
	return nil
}

func main() {
	os.Exit(run(os.Args[1:], os.Stderr))
}

func run(args []string, errorOutput io.Writer) int {
	language, options, err := parseArguments(args, errorOutput)
	if errors.Is(err, flag.ErrHelp) {
		return 0
	}
	if err != nil {
		slog.Error("invalid arguments", "error", err)
		return 2
	}
	if language.Java {
		return javaMain(options)
	}
	return javascriptMain(options)
}

func parseArguments(args []string, errorOutput io.Writer) (languageSelection, scannerOptions, error) {
	flags := flag.NewFlagSet("cycle-detector", flag.ContinueOnError)
	flags.SetOutput(errorOutput)
	var language languageSelection
	var roots, excludes repeatedString
	var options scannerOptions

	flags.BoolVar(&language.Java, "java", false, "scan Java source packages")
	flags.BoolVar(&language.JS, "js", false, "scan JavaScript and TypeScript source packages")
	flags.Var(&roots, "root", "directory to scan; repeatable (default: current directory)")
	flags.Var(&excludes, "exclude-dir", "directory basename to skip; repeatable")
	flags.StringVar(&options.InternalName, "internal-name", "internal", "package segment treated as internal")
	flags.BoolVar(&options.IncludeTypes, "types", false, "include type-only TypeScript imports (JavaScript/TypeScript only)")
	flags.BoolVar(&options.Quiet, "quiet", false, "suppress the scan summary")
	flags.BoolVar(&options.PackageOrder, "order", false, "print packages in dependency-first order")
	flags.BoolVar(&options.GraphView, "graph", false, "serve an interactive package graph on localhost and open it in the browser")
	flags.IntVar(&options.GraphServerPort, "graph-port", 8080, "localhost port for -graph; 0 chooses an available port")
	flags.BoolVar(&options.GraphNoOpen, "graph-no-open", false, "serve -graph without opening the browser")
	flags.Usage = func() {
		fmt.Fprintln(errorOutput, "Usage: cycle-detector (-java|-js) [options]")
		flags.PrintDefaults()
	}

	if err := flags.Parse(args); err != nil {
		return languageSelection{}, scannerOptions{}, err
	}
	if flags.NArg() != 0 {
		return languageSelection{}, scannerOptions{}, fmt.Errorf("unexpected positional arguments: %s", strings.Join(flags.Args(), " "))
	}
	if language.Java && language.JS {
		return languageSelection{}, scannerOptions{}, errors.New("-java and -js cannot be used together")
	}
	if !language.Java && !language.JS {
		return languageSelection{}, scannerOptions{}, errors.New("either -java or -js is required")
	}
	if options.IncludeTypes && language.Java {
		return languageSelection{}, scannerOptions{}, errors.New("-types is only valid with -js")
	}
	if options.GraphServerPort < 0 || options.GraphServerPort > 65535 {
		return languageSelection{}, scannerOptions{}, errors.New("-graph-port must be between 0 and 65535")
	}
	if len(roots) == 0 {
		roots = append(roots, ".")
	}
	options.Roots = append([]string(nil), roots...)
	options.Excludes = append([]string(nil), excludes...)
	return language, options, nil
}
