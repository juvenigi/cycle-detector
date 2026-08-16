# cycle-detector

Scans Java or JavaScript/TypeScript source packages, reports dependency cycles, and enforces Go-style `internal` visibility.

Exactly one language is required:

```sh
go run . -java -root .
go run . -js -root . -types
go run . -js -root . -order
go run . -java -root . -graph
```

**Options:**

- `-root`: directory to scan; repeatable.
- `-exclude-dir`: directory basename to skip; repeatable.
- `-order`: print packages in dependency-first order.
- `-types`: include type-only TypeScript imports; valid with `-js` only.
- `-graph`: open an interactive dependency graph.
- `-quiet`: suppress the scan summary.

The JavaScript scanner considers static ESM imports and understands `tsconfig` path aliases. Run `go run . -h` for every option.

**Exit codes:** `0` clean, `1` dependency or visibility violations, `2` invalid arguments or scan errors.
