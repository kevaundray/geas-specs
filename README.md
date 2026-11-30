# geas-specs

A Lean 4 specification of the [geas](https://github.com/fjl/geas) EVM assembler, version
`v0.3.3`: exactly which bytecode geas produces for a set of source files, and when it fails.

```lean
-- GeasSpec/Spec.lean
Assembles fs main out   -- `geas -a -no-stackcheck main` exits 0 and prints `out`
Rejects fs main         -- it exits non-zero (an error or a Go panic)
AssemblesCLI StackcheckOK fs main out   -- default `geas -a main` (stack checker as a parameter)
AssemblesSource fs src out              -- library `asm.New(fs).CompileString(src)`
AssemblesStdin input out                -- `geas -a -` (stdin truncated to 10 MiB)
```

It covers the whole pipeline: lexer, parser, `#include`/macro loading, expansion, expression
evaluation and builtins (incl. Keccak-256, SHA-256, `selector`, `address`, nested
`assemble()`), push sizing and label layout, and the per-fork instruction sets. Every rule cites
the Go source it models (`file:line`).

## Build

```
lake build
```

Lean `v4.34.1` (`lean-toolchain`); no dependencies.

## What is proved

No `sorry`, `axiom`, `native_decide` or `bv_decide`. Axioms used: `propext`, `Quot.sound`,
and `Classical.choice` for the termination results.

* Output is unique (`Assembles_functional`); more fuel never changes a result (`*Mono.lean`).
* Termination of the lexer, `selector()`, parsing and loading (`Termination/`).
* Sanity theorems about the spec itself: hash known-answer vectors (`HashKAT.lean`), op tables
  (`SanityTables.lean`), byte encodings (`SanityBytes.lean`), label/push layout
  (`SanityLayout.lean`), and 21 kernel-checked examples from geas's test suite and Go-observed
  quirks (`Examples.lean`).

## Validation against Go geas

`GeasSpec/tools/difftest.py` evaluates the spec against geas's own test suite and against the Go
binary: 0 mismatches on geas's 205 test cases, on every `.eas` file of ethereum/sys-asm (main
and PR branches), and on the quirk corpus in `GeasSpec/tools/corpus/`. A separate fuzzing
campaign (~135k cases) found no semantic mismatch.

## Known deviations

* The default CLI's stack checker can hang or panic on valid programs (reproducers in
  `GeasSpec/tools/corpus/`), so `Assembles` describes `-no-stackcheck` exactly and
  `AssemblesCLI` takes the stack checker's good behaviour as a parameter.
* Go's resource limits (memory, goroutine stack) are not modelled.
* Diagnostics (messages, positions, warnings) are not specified.

Full details: [`docs/geas-spec.md`](docs/geas-spec.md).
