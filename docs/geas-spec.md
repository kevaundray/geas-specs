# GeasSpec: specification of the geas v0.3.3 language

`GeasSpec/` specifies, in Lean 4, exactly which bytecode the Go assembler geas v0.3.3
(https://github.com/fjl/geas, tag `v0.3.3`, commit `b2e2b0003c01765e5a9bd68d992dddfc2067d0b0`,
the version ethereum/sys-asm pins) produces for a set of source files, and when it fails.
All Go citations below are `file:line` in that geas tree unless prefixed otherwise
(`go-ethereum` = `github.com/ethereum/go-ethereum@v1.16.8`, the version in geas's `go.mod`;
`go:` = the Go standard library).

Build: `lake build` (Lean `v4.34.1`, see `lean-toolchain`; no dependencies). No `sorry`, `axiom`
or `native_decide`; `#print axioms` of the theorems in `GeasSpec/Spec.lean`,
`GeasSpec/Examples.lean` and the `*Mono.lean` modules is `[propext, Quot.sound]`; the
termination theorems (`GeasSpec/Termination/Axioms.lean`) also use `Classical.choice`.

All statements describe geas **assuming unbounded memory and goroutine stack** (§5.1).

## 1. Top-level API (stable)

`GeasSpec/Spec.lean`:

| Lean | Meaning |
|---|---|
| `Bytes := List UInt8`, `Path := Bytes` | Go strings / `[]byte` / paths, as raw bytes |
| `FileSys := List (Path × Bytes)` | the regular files of the working directory (finite; first entry for a path wins); `FileSys.ofList` = identity |
| `cliPath? main` | the CLI's path handling (`convertToRelativePath`, `cmd/geas/geas.go:518-535`): `path.Clean(main)`, rejected if it starts with the bytes `..`; `none` also for `-`, `/dev/stdin` (stdin entry) and absolute paths (out of scope, §5.3) |
| `assembleFile (fuel) (fs) (main) : Res Bytes` | `geas -a -no-stackcheck main`: `cliPath?`, then `asm.Compiler.CompileFile` with the cwd as `os.Root` FS and default fork `osaka` (`geas.go:114-186`, `asm/compiler.go:136-145`) |
| `Assembles fs main out := ∃ fuel, assembleFile fuel fs main = .ok out` | `geas -a -no-stackcheck main` exits 0 and outputs `out` |
| `Rejects fs main := ∀ out, ¬ Assembles fs main out` | it exits non-zero (an error or a Go panic) |
| `AssemblesCLI StackcheckOK fs main out := StackcheckOK fs main ∧ Assembles fs main out` | the default `geas -a main` (stack checker on) exits 0 with `out`, where the *parameter* `StackcheckOK` states that `stackcheck.Check` terminates without panicking (§2, §5.2) |
| `assembleSource (fuel) (fs : Option FileSys) (src)`, `AssemblesSource`, `RejectsSource` | the library call `asm.New(fs).CompileString(src)` (`asm/compiler.go:122-131`); `none` = nil FS; the geas test suite uses `some (fstest.MapFS)` |
| `AssemblesStdin input out := AssemblesSource none (input.take stdinLimit) out` | `geas -a -no-stackcheck -`: standard input truncated to 10 MiB (`geas.go:112,138`), nil FS |
| `Assembles_functional`, `AssemblesSource_functional` | **proved**: the output is unique |
| `assembleFile_of_le`, `Rejects_of_error`, `RejectsSource_of_error` | **proved**: more fuel keeps a success; one run ending in an error proves rejection |
| `IsVerifiedAssembler run`, `IsVerifiedSourceAssembler run` | obligations for a concrete `run : FileSys → Path → Except String Bytes` (resp. `Option FileSys → Bytes → …`): soundness `run = .ok out → Assembles…` and completeness `Assembles… → run = .ok out` |
| `rejection_agreement`, `source_rejection_agreement`, `deterministic` | **proved** from the obligations: `(∃ e, run fs m = .error e) ↔ Rejects fs m`; a verified `run` returns the unique output |

`Res := Except Fail`, `Fail := .error msg | .fuel` (`GeasSpec/Basic.lean`). `.error` marks a
geas error *or panic* (the message is informative only); `.fuel` means the spec's recursion
budget ran out and says nothing about geas.

**Fuel.** The spec is an executable reference semantics. All non-structural recursion (lexer and
parser loops, include/macro nesting, expression macro calls, push sizing, nested `assemble()`)
is bounded by one `fuel : Nat`. A run that returns `.ok out` or `.error e` never hit the bound,
so it is literally geas' computation. **Fuel monotonicity is proved** for every fuel-indexed
function (`compileFile_mono`, `assembleFile_mono`, …; §7): in the flat order whose bottom is
`.error .fuel`, more fuel never changes a result that is not `.fuel`. Hence `Assembles` is
functional and a single erroring run proves `Rejects`. Not proved: that the spec always
terminates (some fuel gives a non-`.fuel` result). It is designed to (finite file system,
`assemble()` nesting check, include depth limit, macro recursion checks, push sizes ≤ 32), so
`Rejects` is meant to coincide with "the spec returns `.error`".

## 2. Errors, warnings, exit status

* geas collects errors and warnings in one list (`internal/loader/errorlist.go:67-84`); the CLI
  prints all of them and exits 1 iff there is at least one *error* (`c.Failed()`,
  `geas.go:156-162`, `errorlist.go:131-133`). Warnings never change the exit status or the
  output. Checked with the locally built binary (geas `v0.3.3`, `go build -o /tmp/geas
  ./cmd/geas`): `push 1 / stop / add / l:` prints an unused-label and an unreachable-code
  warning and exits 0 with `600100015b`.
* Warnings (all ignored by the spec): legacy `#define` syntax without `=`
  (`internal/ast/parse.go:343-350`), `#assemble` deprecation (`asm/compiler_expand.go:268`),
  `bytelen`/`bitlen` deprecation (`asm/evaluator_builtins.go:73-96`), unused labels
  (`asm/compiler_analysis.go:28-39`), unreachable code (`compiler_analysis.go:71-80`), overridden
  globals (`asm/compiler.go:192-196`, library only), and every stack-checker diagnostic
  (`internal/stackcheck/check.go:937`: `stackWarning.IsWarning() = true`).
* **The stack checker is not harmless.** The CLI runs it by default (`geas.go:120`) after an
  error-free compilation (`asm/compiler.go:240-241`; never for `assemble()` sub-compilations).
  It can *hang* (`check.go:233-241`, the `preGrow` loop around `propagateStates`, on a loop in an
  include or macro body checked without start comment, even in a never-called macro) and it can
  *panic* (`check.go:810`, `externalJumpEdges`: makeslice cap out of range, exit 2). Reproducers
  with their outcomes in both modes: `GeasSpec/tools/corpus/README.md`. Therefore `Assembles`
  specifies the `-no-stackcheck` mode exactly, and
  the default CLI is `AssemblesCLI StackcheckOK` with the stack checker's good behaviour as an
  explicit, unmodelled assumption. All sys-asm sources (main and the PR branches) assemble
  identically in both modes.
* Any error makes geas fail. Go keeps going after many errors (error recovery in the parser,
  continuing passes) and aborts after 10 (`errorlist.go:79-81`); since every later outcome is
  still "exit 1", the spec stops at the **first** error. Panics (crashes, exit 2) are likewise
  failures. The spec is therefore a *success semantics*: it describes the unique error-free run.
* The spec does not model messages, positions, or the order of diagnostics.

## 3. Language features: Lean definition ↔ Go source

### 3.1 Characters, files, paths

| Feature | Lean | Go |
|---|---|---|
| UTF-8 decoding (invalid byte ↦ U+FFFD, width 1) | `decodeRune`, `decodeChars` (`Unicode.lean`) | `go: unicode/utf8.DecodeRune`; `lexer.go:119-127` |
| `unicode.IsLetter/IsDigit/IsNumber/IsSpace/IsUpper` | `Unicode.isLetter` … (`Unicode.lean`), tables in `UnicodeTables.lean` generated by `GeasSpec/tools/unicodegen.go` over all runes (Unicode 15.0.0) | `lexer.go:440-454`, `internal/ast/names.go:25-27` |
| `strings.ToUpper`/`ToLower` (only results that are ASCII matter: ASCII, `ı→I`, `ſ→S`, `İ→i`, `K(U+212A)→k`) | `toUpperAscii`, `toLowerAscii` | `compiler_expand.go:81`, `internal/evm/instruction_set.go:52` |
| global vs. local names: first rune upper case | `isGlobalName` | `names.go:25-27` |
| file system access, `fs.ValidPath` (valid UTF-8, no empty/`.`/`..` elements, `"."` is a directory) | `FileSys` (finite list), `validPath`, `readFile` (`Path.lean`) | `go: io/fs/fs.go ValidPath`, `go: os/root.go isValidRootFSPath`, `geas.go:144-153` |
| `path.Clean`/`Join`/`Dir`, `ResolveRelative` (relative to the including file; results equal to `..` or starting with `../` are errors) | `cleanPath`, `joinPath`, `dirPath`, `resolveRelative` | `go: path/path.go`; `internal/loader/loader.go:213-219` |

### 3.2 Lexer (`GeasSpec/Lexer.lean`, `internal/ast/lexer.go`)

`lex fuel src` = `lineStart`, tokens, `eof` (`lexer.go:98-116`); `lexLoop` transcribes
`lexNext` (`lexer.go:192-292`) case by case, in Go's case order: comments `;` to end of line
(`lexComment` 296-300), `@name`/`@.name` (303-313), `$name` (409-413), strings (331-359),
single-character tokens `( ) { } [ ] , =`, directives `#name` (403-407), numbers and pc labels
(361-383), identifiers / labels `name:` / dotted `.name`, `.name:` (415-438), `<<`, `>>`
(385-401; a lone `<`/`>` is an invalid token), `%name` (instruction macro identifier) vs. `%`
(315-325), `+ - * / & | ^`, newline (`lineEnd` + `lineStart`), Unicode white space, everything
else (including NUL) invalid.

Quirks reproduced: identifiers may contain any Unicode letter/number; a number token starts with
any Unicode *decimal digit*; hex runs accept Unicode digits (`isHex`, 444-446); a number
followed by more hex characters and `:` is a pc label even without `0x` (rejected later); a
string is ended by an unescaped `"`, a backslash protects the next character unless it is NUL
or EOF, and a NUL or EOF makes the string unterminated (`lexString`).

### 3.3 Parser (`GeasSpec/Parser.lean`, `internal/ast/parse.go`)

Recursive descent over the token list, one Lean function per Go function (each cites its Go
lines): `statement` (`parseStatement` 187-245, with end-of-line handling 229-240: a statement may
be followed by another statement on the same line), `directive` (274-293: `#define`,
`#include`, `#assemble`, `#pragma`, `#bytes`), `macroDef`/`exprMacroDef` (295-353, legacy syntax
without `=`), `instrMacroDef` (355-411; a second `(` in the parameter part is silently skipped),
`skipBlankLines` (379-390), `bytesDir` (454-477, `#bytes name: expr` is a dotted label),
`opcode` (479-503), `immediates` (505-538: ≤ 2 numbers of ≤ 8 bits), `pushSize`
(`(?i)^PUSH([0-9]*)$`, 540-555, case folding incl. `ſ`), `pcLabel` (255-272: `0x`/`0X`
required, value < 2³²), `macroCall` (557-571), `expr`/`arith`/`arithInner` (574-651:
precedence 2 = `* / % << >> &`, 1 = `+ - | ^`, left-associative; `x %y` with `%y` lexed as a
macro identifier is modulo), `primary` (653-717: calls `f`, `f(args)`, builtin `.f(args)`,
`$var`, `@label`, `@.label`, number and string literals, unary minus binding to a primary,
parentheses), `closeParen`/`callArgs`/`listEnd`/`paramList` (734-809: newlines are allowed
before `,` or `)` but not after `,`; a trailing comma is allowed), `stringText` (812-860: escapes
`\\ \" \n \r \t \xHH`; other runes re-encoded as UTF-8).

Number literals (`parseNumberLiteral`, `GeasSpec/Value.lean`; `internal/lzint/value.go:94-126`):
`0x`/`0X` + ≥ 1 ASCII hex digits (leading zero nibbles and odd length recorded), or a decimal
without leading zero. Statements (`Stmt`, `GeasSpec/Ast.lean`) drop comments and positions.

### 3.4 Loading: includes, scopes, pragmas (`GeasSpec/Program.lean`, `internal/loader`)

| Feature | Lean | Go |
|---|---|---|
| document identities (pointer identity in Go) | `DocPath`, `StmtId`, `DocInfo` | `internal/ast/ast.go:26-36` |
| load order: register the statements of a document, then load macro bodies, then included documents (depth first) | `loadStmts`, `loadDoc` | `loader.go:104-162` |
| `#include "f"`: raw literal text (no escape processing), resolved relative to the including file, parsed once per `#include` statement, depth ≤ 128 counting enclosing includes *and macro bodies*, no file system ⇒ error | `.include` case of `loadStmts`, `parseIncludeFile`, `maxIncludeDepth` | `loader.go:41,141-151,183-211` |
| `#pragma target "name"`: only in the main document's top level (also not in macro bodies), at most once, fork name case-insensitive (`strings.ToLower`), aliases `eip150`, `eip158`, `merge`; unknown option ⇒ error; applies to the whole program regardless of position | `processPragma`, `Fork.find?` | `loader.go:164-181`, `instruction_set.go:51-76` |
| label definitions: local labels unique per document; global (upper-case) labels: first definition recorded, duplicates checked at instantiation | `registerLabel` | `program.go:156-176` |
| expression / instruction macro definitions unique per scope (document, or global) | `registerExpr`, `registerInstr` | `program.go:94-108,126-140` |
| named `#bytes n: e` = dotted label `n` + parameterless macro `n` with body `e` | `.bytes (some _)` case | `loader.go:129-139` |
| lookups: global names only in the global scope; local names along `doc, doc.Parent, …` (macro body → defining document; includes have no parent) | `lookupExpr`, `lookupInstr`, `lookupLabel`, `chain` | `program.go:81-92,110-124,144-154`, `parse.go:394`, `loader.go:203-209` |

### 3.5 Expansion (`GeasSpec/Expand.lean`, `asm/compiler_expand.go`)

`expandStmts` (`expand`, 28-48) produces `Item`s:

* label `name:` ⇒ marker + `JUMPDEST`; `.name:` ⇒ marker only; a global label may be
  instantiated once (`expandLabel`, 52-70). Label PCs are the output offset at the marker
  (equivalent to Go's linking to the next instruction, `compiler_prog.go:107-115,162-168`).
* opcodes (`expandOpcode`, 80-139): name upper-cased; `PUSH`/`PUSHn` need an argument
  (`PUSHn` must exist in the fork; bracketed immediates are ignored); `JUMP`/`JUMPI` with an
  argument require a literal, non-dotted, defined, non-dotted-definition label
  (`validateJumpArg`, 163-183, using global labels instantiated *so far*, else the first
  loaded definition) and become `push @label; jump`; any other op must exist in the fork
  (`resolveOp` 142-160), takes no argument, and needs exactly its immediates (`DUPN`, `SWAPN`,
  `EXCHANGE` encoding: `encodeImmediateArgs`, `internal/evm/ops.go:620-673`).
* instruction macro calls (`macroCallStatement`, 186-237): defined, not already being expanded,
  arity equal; body expanded as a fresh clone document (`DocRef.clone`) whose parent is the
  body document; arguments are kept unevaluated with the call-site environment (`SecEnv`).
* `#include` (253-264): the included document's statements, inheriting the current macro
  arguments (260). `#assemble "f"` = `#bytes assemble("f")` with the raw text (267-284).
  `#bytes` (287-296). `#define`s: duplicate parameter names are an error, checked only for
  definitions in expanded documents (`compiler_analysis.go:52-60`).

### 3.6 Values and expressions (`GeasSpec/Value.lean`, `GeasSpec/Eval.lean`)

| Feature | Lean | Go |
|---|---|---|
| values: integer + leading-zero nibbles + odd-hex flag | `Value` | `lzint/value.go:61-65` |
| byte conversion (negative / odd-length hex ⇒ error; leading zero bytes kept) | `Value.toBytes`, `byteLen` | `value.go:139-160` |
| arithmetic `+ - * / % << >> & | ^`, unary `-` on integers (results drop leading zeros); `/`,`%` Euclidean with zero-divisor errors; two's-complement bitwise ops; shift amount in `[0, 2⁶⁴-1]` | `arithInt`, `eval` | `evaluator.go:212-303` |
| label references: undefined ⇒ error; `@.x` to a non-dotted label ⇒ error; value = PC of the instance (global key, or nearest enclosing document key; last instance of the key wins) | `EvalCtx.labelValue` | `evaluator.go:106-160,198-210` |
| `$param`: in an expression macro body its parameters (last binding of a repeated name wins); in an instruction macro section the first parameter of that name, evaluated lazily in the call-site environment; no access to instruction-macro parameters from expression macro bodies | `.var` case | `evaluator.go:84-90,305-321` |
| macro calls: user definitions first (arity check, arguments evaluated in the caller before the recursion check, body in the definition's document), else builtin; `.f(...)` always builtin; recursion ⇒ error | `.call` case | `evaluator.go:323-385` |
| builtins `len abs intbits bytelen bitlen keccak256 sha256 address selector assemble` | `builtin` | `evaluator_builtins.go:36-222` |
| Keccak-256 (legacy padding) and SHA-256 defined in Lean | `keccak256`, `sha256` (`Hash.lean`) | `evaluator_builtins.go:109-133` |
| `selector("sig")`: literal argument; raw text must pass go-ethereum `abi.ParseSelector` (byte-level grammar, any byte separates tuple elements, a missing `(` after the name panics) ; value = first 4 hash bytes | `Selector.check` (`Builtins.lean`) | `evaluator_builtins.go:139-155`, `go-ethereum accounts/abi/selector_parser.go:42-177` |
| `address(lit)`: optional `0x`/`0X` + 40 hex digits; if the text contains `A`–`F` it must equal the EIP-55 `Address.Hex()` exactly | `Address.parse` | `evaluator_builtins.go:163-186`, `go-ethereum common/types.go:233-277`, `common/bytes.go:51-53` |
| `assemble(f)`: filename = argument bytes, resolved relative to the current document's file, compiled with the current fork as default fork; any sub-compilation error fails the whole compilation | `builtin`, `compileFile` | `evaluator_builtins.go:188-222` |

### 3.7 Compilation (`GeasSpec/Compile.lean`, `asm/compiler.go`, `asm/compiler_eval.go`)

1. pre-evaluation (`preEvalItem`, `compiler_eval.go:31-76`): `#bytes` must not reach a label
   reference; push arguments that reach one are deferred, others fixed; variable-size `push`
   gets the minimal size (`PUSH0` when available, else `PUSH1 00`, `autoPushSize` 136-144).
2. push sizing (`sizePushes`, `evalRound`, `compiler.go:204-227`, `compiler_eval.go:79-103`):
   deferred pushes start at size 1 (or `n`); repeat: compute PCs, evaluate deferred pushes in
   order, grow the first variable-size push that overflows by one byte, restart. Negative,
   > 256-bit, explicit-size overflow and evaluation errors at *any* round are fatal.
3. pc labels (`checkPCLabels`, `compiler_analysis.go:43-49`).
4. output (`Slot.output`, `compiler.go:249-317`): push = `0x5f + size`, value left-padded.
5. `compileFile fuel fs stack file fork` (`compiler.go:136-145`): read and parse `file`, then
   `compileStmts` with `assemble()` resolved by a nested `compileFile`. `stack` lists the
   (file, default fork) compilations in progress; a nested `assemble()` of a pair already in
   progress is an error: in Go the computation repeats itself until the goroutine stack
   overflows (crash, exit 2). A compilation is a deterministic function of (file, default
   fork), so a repeat really is infinite recursion in Go (`Examples.assemble_self`).

### 3.8 Instruction sets (`GeasSpec/Fork.lean`, `internal/evm`)

`Ops.all` (`ops.go:49-446`), `Fork` with `names`, `parent`, `added`, `removed`
(`forkdefs.go:5-290`), `opNames` (lineage fold, `instruction_set.go:139-196`), `opByName`,
`supportsPush0`, default `Fork.latest = osaka` (`forkdefs.go:3`). The op set of every fork was
compared with `geas -i -ops <fork>` (all 17 forks equal).

## 4. Validation

* `GeasSpec/Examples.lean`: 21 kernel-checked theorems (`decide +kernel`) for cases from
  `asm/testdata/compiler-tests.yaml`, Go-observed quirks, CLI path handling (`./main.eas`
  accepted, `..foo.eas` rejected), self-recursive `assemble()`, a stack-checker reproducer, and
  rejection proofs via `Rejects_of_error`.
* `GeasSpec/tools/difftest.py` (compiled evaluation of the spec vs. expected output; Go run
  with `-no-stackcheck`; the spec running out of fuel is reported separately and always fails):
  - `yaml` mode, `compiler-tests.yaml` + `stackcheck-tests.yaml`: 205 cases (all but the 3
    `globals` cases), 0 mismatches (success/failure and exact bytes);
  - `tree` mode with the Go binary, 0 mismatches on: every `.eas` file of ethereum/sys-asm
    `main` and its PR branches 54, 55, 56, 57 and 60 (112 cases); the corpus
    `GeasSpec/tools/corpus/` (quirks of §6, stack-checker reproducers); earlier also 300
    seeded random expressions and per-fork opcode listings.
  - Reproduce: `git clone -b v0.3.3 https://github.com/fjl/geas && cd geas && go build -o
    /tmp/geas ./cmd/geas`, then from this repository's root (after `lake build`)
    `python3 GeasSpec/tools/difftest.py tree /tmp/geas GeasSpec/tools/corpus`.
* Independent checks: a critique pass (218 extra differential cases) and a grammar-based fuzzer
  (135k cases) found no semantic mismatch besides the stack checker and the CLI path handling,
  both now part of the API (§1, §2).

## 5. Deviations and unspecified areas

1. **Resource exhaustion.** Go's limits are not modelled: huge shifts (`1 << 2^60`), enormous
   literals or exponential macro expansions that exhaust memory or time in Go are defined in
   the spec (e.g. `push (1 << 18446744073709551615) >> 18446744073709551615` panics in Go with
   "makeslice: len out of range" but assembles to `6001` in the spec). Very deep but
   non-repeating `assemble()` nesting could overflow Go's 1 GB goroutine stack; the spec
   accepts it. Repeating `assemble()` nesting is modelled (§3.7 item 5).
2. **Stack checker.** Not modelled; it can hang or panic (§2, reproducers in
   `GeasSpec/tools/corpus/`). `Assembles` is exact for `-no-stackcheck`; the default CLI is
   `AssemblesCLI StackcheckOK` with `StackcheckOK` a parameter.
3. **CLI front end.** Modelled: `-a <file>` with `convertToRelativePath` (`cliPath?`:
   `path.Clean`, then rejection of a `..` byte prefix — so `./main.eas` works and `..foo.eas`
   is rejected like in Go), `-a -` (`AssemblesStdin`: first 10 MiB of stdin, nil FS). Not
   modelled: absolute `main` paths and relative paths that leave the working directory and come
   back into it (`../<cwd name>/x.eas`), both of which depend on the working directory's own
   path — the spec rejects them; output formatting (hex + newline, `-no-nl`, `-bin`, `-o`);
   flag parsing.
4. **File system.** `FileSys` is a finite list of regular files; directories, symlinks (incl.
   `os.Root` escape checks), permissions and I/O errors are abstracted to "unreadable".
   Windows-specific path rules are not modelled (Linux/macOS).
5. **Platform.** 64-bit Go assumed (`math.MaxUint` = 2⁶⁴-1 for shift amounts).
6. **Unicode version.** Tables generated with Go 1.26-devel (Unicode 15.0.0, the version of Go
   ≥ 1.21); a geas binary built with a Go using another Unicode version may classify
   non-ASCII identifier characters differently. Regenerate with `GeasSpec/tools/unicodegen.go`.
7. **Library-only features.** `Compiler.SetGlobal` macro overrides, `SetDefaultFork`,
   `SetIncludeDepthLimit`, `SetMaxErrors` are not modelled (fixed CLI values: no overrides,
   `osaka`, 128).
8. **Diagnostics.** Messages, positions, warnings and their order are not specified.

## 6. Go quirks the spec reproduces (all checked against the binary or the test suite)

* A file `#include`d from a macro body is one document for all expansions; its local labels are
  instantiated per expansion but every reference resolves to the *last* instance
  (`Examples.shared_include_label`).
* `selector("name")` without parentheses panics in go-ethereum (exit 2) — rejected.
* `"\x٣٣"` (non-ASCII digits in a hex escape) panics (`parse.go:863-873`) — rejected.
* `push 1 }` closes a macro body but `add }` is a parse error (the argument parser consumes `}`).
* `push[3] 5` and `jump[1] @x` ignore bracketed immediates.
* `ſtop`, `puſh1`, `ıszero` are valid opcode spellings; `#pragma target "İSTANBUL"` selects
  istanbul.
* `len(0x0)` is 0 and `#bytes 0x0` fails (odd-length hex); `#bytes 0x0001 + 1` is `02`.
* `jump @LABEL` before the instantiation of a global label checks dottedness against the first
  *loaded* definition of `LABEL`, after it against the instantiated one.
* Push sizing is Go's greedy iteration: a push may end up larger than needed when label
  expressions are non-monotonic (sizes never shrink).
* Duplicate parameters are only rejected for definitions in expanded documents.

## 7. Status

Proved (no axioms beyond `propext`, `Quot.sound`; the termination results also use
`Classical.choice`):

* fuel monotonicity of every fuel-indexed function: `Lex.lexString_go_le_succ`,
  `lexLoop_mono` (`LexerMono.lean`), `Parse.le_succ` (all 19 mutually recursive parser
  functions, `ParserMono.lean`), `Selector.run_mono` (`Builtins.lean`), `loadStmts_mono`,
  `loadRun_mono` (`Program.lean`), `expandStmts_mono` (`ExpandMono.lean`), `eval_le` (jointly
  in the fuel and the `assemble()` callback, `EvalMono.lean`), `preEvalItem_le`,
  `evalRound_le`, `sizePushes_le`, `compileStmts_le`, `compileFile_mono`, `compileString_mono`
  (`CompileMono.lean`);
* `Assembles_functional`, `AssemblesSource_functional`, `assembleFile_of_le`,
  `Rejects_of_error`, `rejection_agreement`, `deterministic` (`Spec.lean`);
* the examples of `Examples.lean`;
* sanity theorems about the spec itself:
  - `HashKAT.lean`: Keccak-256 and SHA-256 known-answer vectors (inputs of 0, 1, 135, 136,
    137, 271, 272 resp. 0, 1, 55, 56, 63, 64, 65, 119, 120 bytes, i.e. at the padding
    boundaries; expected values from Go), by kernel evaluation;
  - `SanityBytes.lean`: `natToBytesBE` is inverted by `bytesToNatBE`, has no leading zero byte
    and is empty only for 0 (minimal big-endian encoding, `big.Int.Bytes`);
  - `SanityTables.lean`: op names of `Ops.all` unique, `PUSHk` has code `0x5f + k` (k ≤ 32),
    `PUSH1`..`PUSH32` belong to every fork (`push_in_every_fork`, justifying `0x5f + size` in
    `Slot.output`), PUSH0 exactly from shanghai on; Unicode tables sorted and disjoint,
    `isDigit ⊆ isNumber`, `isUpper ⊆ isLetter`;
  - `SanityLayout.lean`: a successful sizing ends with a round that keeps all slot sizes and
    label offsets (`evalRound_ok`, `marksOf_eq_of_round`, `sizePushes_ok`); every deferred
    `push @L` holds the minimal encoding of `L`'s offset in the *final* layout and fits its size
    (`labelPush_final`); non-dotted labels are followed by `JUMPDEST` (`label_jumpdest`);
    variable-size pushes without labels get the minimal size (`push_minimal`); macro expansion
    clone numbers are fresh (`macro_clone_fresh`, counter step only).

Proof technique (`Fuel.lean`, `MonoTactic.lean`): results are ordered by `Lean.Order`'s flat
order with bottom `.error .fuel` (`bind` is monotone), fuel by `≤`. Functions in step form
(`f (n+1) = S n (f n)`) use `fuel_mono` and Lean's `monotonicity` tactic on `S`; functions kept
in their original recursive form (the lexer, parser, expander, evaluator and the compile
functions) are handled by `chain_mono`, which replaces the
fuel-`n` callees by their fuel-`m` versions one at a time, each step justified by
`monotonicity`.

Termination (`Termination.lean`, `Termination/`): `lexLoop_noFuel`/`lex_noFuel` (fuel
`|chars| + 1` suffices for the lexer, `Lex.lexString_go_noFuel` for string literals),
`Selector.check_noFuel` (`4|t| + 4` suffices for `selector()`), and for the front end
`parseSource_eventually` and `loadProgram_eventually`: parsing and loading return a
non-fuel result at some fuel, for every input.

Not proved here: termination of expansion, evaluation, push sizing and `assemble()` nesting
(§1), and equivalence with Go, which is validated by the tests of §4 and by line-by-line
correspondence.
