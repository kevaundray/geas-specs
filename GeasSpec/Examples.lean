import GeasSpec.Spec

/-!
# Sanity checks of the geas specification

Each theorem states the exact output geas v0.3.3 produces for a small program; the program and the
expected bytecode come from geas v0.3.3's `asm/testdata/compiler-tests.yaml` (test name in the doc
comment) or from running the Go binary (`go build ./cmd/geas`, see `docs/geas-spec.md`). They are
proved by kernel evaluation of the spec at a concrete fuel (`decide +kernel`). The differential
test harness `GeasSpec/tools/difftest.py` checks many more cases by compiled evaluation.
-/

namespace Geas.Spec.Examples

open Geas.Spec

/-- compiler-tests `macro-call`: expression macro with parameters. -/
theorem macro_call : AssemblesSource none
    (bs "#define myMacro(a, b) = (100 + $a) / $b\nPUSH myMacro(4, 2)\nPUSH 2\nADD\n")
    [0x60, 0x34, 0x60, 0x02, 0x01] :=
  ⟨200, by decide +kernel⟩

/-- compiler-tests `jump`: `jump @label` is `push @label; jump`; the push gets size 1. -/
theorem jump : AssemblesSource none (bs "JUMP @label\nlabel:\n") [0x60, 0x03, 0x56, 0x5b] :=
  ⟨200, by decide +kernel⟩

/-- compiler-tests `label-def-after-use`. -/
theorem label_def_after_use : AssemblesSource none (bs "PUSH @label\nlabel:\n")
    [0x60, 0x02, 0x5b] :=
  ⟨200, by decide +kernel⟩

/-- compiler-tests `instr-macro-use-multiple-times`: local labels of macro expansions are
distinct. -/
theorem instr_macro_multiple : AssemblesSource none
    (bs "#define %macro() {\n  push @.label\n.label:\n}\n%macro()\n%macro()\n%macro()\n")
    [0x60, 0x02, 0x60, 0x04, 0x60, 0x06] :=
  ⟨300, by decide +kernel⟩

/-- compiler-tests `bytes-directive-named`: named `#bytes` define a label and a macro. -/
theorem bytes_named : AssemblesSource none
    (bs "push .len(named)\npush @named\n#bytes named: 127\n") [0x60, 0x01, 0x60, 0x04, 0x7f] :=
  ⟨200, by decide +kernel⟩

/-- compiler-tests `bytes-directive-literal-padding`: leading zero bytes of hex literals are
kept by `#bytes`. -/
theorem bytes_padding : AssemblesSource none (bs "#bytes 0x00010203\n#bytes 0x000405\n")
    [0x00, 0x01, 0x02, 0x03, 0x00, 0x04, 0x05] :=
  ⟨200, by decide +kernel⟩

/-- compiler-tests `push0-implicit` (default fork osaka). -/
theorem push0_implicit : AssemblesSource none (bs "push 0\n") [0x5f] :=
  ⟨200, by decide +kernel⟩

/-- compiler-tests `push0-implicit-not-in-fork`: without PUSH0, `push 0` is `PUSH1 0`. -/
theorem push0_not_in_fork : AssemblesSource none (bs "#pragma target \"frontier\"\npush 0\n")
    [0x60, 0x00] :=
  ⟨200, by decide +kernel⟩

/-- compiler-tests `immediates` (EIP-8024 immediates, amsterdam). -/
theorem immediates : AssemblesSource none
    (bs "dupn[17]\ndupn[18]\nadd\nexchange[2, 3]\nexchange[1, 19]\nsub\nswapn[19]\nswapn[108]\n#pragma target \"amsterdam\"\n")
    [0xe6, 0x00, 0xe6, 0x01, 0x01, 0xe8, 0x12, 0xe8, 0xd0, 0x03, 0xe7, 0x02, 0xe7, 0x80] :=
  ⟨300, by decide +kernel⟩

/-- compiler-tests `string-multiline`: string literals may span lines. -/
theorem string_multiline : AssemblesSource none (bs "#bytes \"Hello,\nworld.\"\n")
    (bs "Hello,\nworld.") :=
  ⟨200, by decide +kernel⟩

/-- compiler-tests `include-relative-path`: `#include` names are resolved relative to the
including file. -/
theorem include_relative : AssemblesSource
    (some (FileSys.ofList [
      (bs "dir/other/file.evm", bs "#include \"neighbor.evm\"\n"),
      (bs "dir/other/neighbor.evm", bs "push \"neighbor\"\n"),
      (bs "dir/subdir/file.evm", bs "#include \"../other/file.evm\"\n")]))
    (bs "#include \"dir/subdir/file.evm\"\n")
    [0x67, 0x6e, 0x65, 0x69, 0x67, 0x68, 0x62, 0x6f, 0x72] :=
  ⟨300, by decide +kernel⟩

/-- compiler-tests `assemble-macro-fork-override`: `assemble()` compiles another file with the
current fork as default; the file may override it. -/
theorem assemble_fork_override : AssemblesSource
    (some (FileSys.ofList [(bs "file.eas", bs "#pragma target \"paris\"\nrandom\n")]))
    (bs "#pragma target \"berlin\"\npush 1\n#bytes assemble(\"file.eas\")\n")
    [0x60, 0x01, 0x44] :=
  ⟨300, by decide +kernel⟩

/-- README: `selector()` is the first 4 bytes of the Keccak-256 hash of the signature. -/
theorem selector_transfer : AssemblesSource none
    (bs "push selector(\"transfer(address,uint256)\")") [0x63, 0xa9, 0x05, 0x9c, 0xbb] :=
  ⟨200, by decide +kernel⟩

/-- Go binary: a file included from a macro body is a single document shared by all expansions,
so both `push @l` resolve to the *last* instance of `l` (`evaluator.go:106-115`). -/
theorem shared_include_label : AssemblesSource
    (some (FileSys.ofList [(bs "inc.eas", bs "l: push @l\n")]))
    (bs "#define %M {\n#include \"inc.eas\"\n}\n%M\n%M\n")
    [0x5b, 0x60, 0x03, 0x5b, 0x60, 0x03] :=
  ⟨300, by decide +kernel⟩

/-- Go binary: opcode names are matched after `strings.ToUpper`, so `ſ` (U+017F) spells `S`. -/
theorem long_s_stop : AssemblesSource none (bs "puſh1 5\nſtop\n") [0x60, 0x05, 0x00] :=
  ⟨200, by decide +kernel⟩

/-- File mode (`geas -a main.eas`). -/
theorem file_mode : Assembles
    (FileSys.ofList [(bs "main.eas", bs "#include \"lib/a.eas\"\npush @end\nend:\n"),
                     (bs "lib/a.eas", bs "caller\n")])
    (bs "main.eas") [0x33, 0x60, 0x03, 0x5b] :=
  ⟨300, by decide +kernel⟩

/-- With a file system, a main file that cannot be read is rejected, for every fuel. -/
theorem compileFile_unreadable {n : Nat} {fs : FileSys} {stack : Nesting} {file : Bytes}
    {fork : Fork} (h : readFile fs file = none) :
    compileFile (n + 1) (some fs) stack file fork = err "file not found" := by
  simp only [compileFile, Res.ofOption, bind, Except.bind, h]
  rfl

/-- A missing main file is rejected. -/
theorem missing_main : Rejects (FileSys.ofList []) (bs "main.eas") :=
  Rejects_of_error (fuel := 10) (e := "file not found") (by decide +kernel)

/-- The CLI accepts `./main.eas` (cleaned to `main.eas`). -/
theorem cli_dot_slash : Assembles (FileSys.ofList [(bs "main.eas", bs "push 2\n")])
    (bs "./main.eas") [0x60, 0x02] :=
  ⟨50, by decide +kernel⟩

/-- The CLI rejects `..foo.eas` (`convertToRelativePath` checks the byte prefix `..`). -/
theorem cli_dotdot_prefix : Rejects (FileSys.ofList [(bs "..foo.eas", bs "push 1\n")])
    (bs "..foo.eas") :=
  Rejects_of_error (fuel := 10) (e := "invalid input path") (by decide +kernel)

/-- Self-referential `assemble()` (Go: goroutine stack overflow, exit 2) is rejected. -/
theorem assemble_self :
    Rejects (FileSys.ofList [(bs "a.eas", bs "#bytes assemble(\"a.eas\")\n")]) (bs "a.eas") :=
  Rejects_of_error (fuel := 100) (e := "panic: assemble() recursion (goroutine stack overflow)")
    (by decide +kernel)

/-- The stack-checker hang reproducer (`GeasSpec/tools/corpus/stackhang_include`): with
`-no-stackcheck` geas outputs these bytes (the default CLI hangs in the stack checker, so
`StackcheckOK` fails there). -/
theorem stackhang_include : Assembles
    (FileSys.ofList [(bs "main.eas", bs "#include \"inc.eas\"\n"),
                     (bs "inc.eas", bs "push 1\nl:\n    jumpi @l\n")])
    (bs "main.eas") [0x60, 0x01, 0x5b, 0x60, 0x02, 0x57] :=
  ⟨100, by decide +kernel⟩

end Geas.Spec.Examples
