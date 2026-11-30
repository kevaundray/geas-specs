import GeasSpec.CompileMono

/-!
# Top-level specification of geas v0.3.3

**Stable API** (renames are announced to the dependent agents):

* `FileSys := List (Path × Bytes)` (finite; first entry wins), `Path := Bytes`, `Bytes`.
* `assembleFile fuel fs main` / `Assembles fs main out` — `geas -a -no-stackcheck main`, run in
  a directory whose regular files are `fs`, exits with status 0 and writes the bytecode `out`.
  `Rejects fs main` — it exits with a non-zero status (an error or a Go panic).
* `AssemblesCLI StackcheckOK fs main out` — the default `geas -a main` (stack checker on), given
  the predicate `StackcheckOK` "the stack checker terminates without panicking on this input"
  (not modelled; see below).
* `assembleSource fuel fs src` / `AssemblesSource fs src out` / `RejectsSource` — the library
  call `asm.New(fs).CompileString(src)` (`fs = none`: nil file system).
  `AssemblesStdin input out` — `geas -a -no-stackcheck -` with standard input `input`.
* `Assembles_functional`, `AssemblesSource_functional` — the output is unique (proved from fuel
  monotonicity).
* `IsVerifiedAssembler run`, `IsVerifiedSourceAssembler run` — the obligations of a verified
  assembler; `rejection_agreement`, `deterministic` follow.

All statements describe geas **assuming unbounded memory and goroutine stack**: inputs on which
the Go program runs out of memory (e.g. `push 1 << (1 << 62)`) or overflows its stack through
very deep (non-repeating) nesting are not modelled (`docs/geas-spec.md` §5).

Warnings never change the outcome. The stack checker of the default CLI only produces warnings,
but it can hang or panic (`internal/stackcheck/check.go:233-241`, `check.go:810`); the
reproducers are in `GeasSpec/tools/corpus/` (`stackhang_*`, `stackpanic_*`). That is why the
exact meaning of `Assembles` is the `-no-stackcheck` mode and the default CLI is stated relative
to `StackcheckOK`.

The definitions are executable reference semantics with an explicit fuel bound. Fuel only ever
cuts a computation short (`Fail.fuel`), and more fuel never changes a result that is not
`.fuel` (`compileFile_mono`, proved), so `Assembles` (∃ fuel) is a function of its inputs.
-/

namespace Geas.Spec

open Lean.Order

/-- A file path as passed to geas (slash-separated, relative to the working directory). -/
abbrev Path := Bytes

/-- The path the CLI hands to `CompileFile` (`convertToRelativePath`, `cmd/geas/geas.go:518-535`,
and `geas.go:136-153`): `filepath.Rel(cwd, filepath.Abs(main))` is `path.Clean(main)` for a
relative `main`; it is rejected if it starts with the bytes `..` ("escapes current directory",
exit 2). `none` also for the stdin names `-` and `/dev/stdin` (a different entry point:
`AssemblesStdin`) and for absolute paths (out of scope: they depend on the working directory's
own path). -/
def cliPath? (main : Path) : Option Path :=
  if main == bs "-" || main == bs "/dev/stdin" then none
  else
    let rel := cleanPath main
    if rel.head? == some (ch '/') || (bs "..").isPrefixOf rel then none else some rel

/-- `geas -a -no-stackcheck main` (`cmd/geas/geas.go:114-186`): the CLI path, then
`CompileFile` with the working directory as file system and the default fork `osaka`;
fuel-bounded. -/
def assembleFile (fuel : Nat) (fs : FileSys) (main : Path) : Res Bytes :=
  match cliPath? main with
  | none => err "invalid input path"
  | some p => compileFile fuel (some fs) [] p Fork.latest

/-- `asm.New(fs).CompileString(src)` (`asm/compiler.go:122-131`), fuel-bounded. -/
def assembleSource (fuel : Nat) (fs : Option FileSys) (src : Bytes) : Res Bytes :=
  compileString fuel fs src Fork.latest

/-- `geas -a -no-stackcheck main` exits with status 0 and outputs exactly `out`
(assuming unbounded memory and stack). -/
def Assembles (fs : FileSys) (main : Path) (out : Bytes) : Prop :=
  ∃ fuel, assembleFile fuel fs main = .ok out

/-- `geas -a -no-stackcheck main` exits with a non-zero status (an error or a Go panic;
assuming unbounded memory and stack). -/
def Rejects (fs : FileSys) (main : Path) : Prop :=
  ∀ out, ¬ Assembles fs main out

/-- The default `geas -a main` (stack checker on) exits with status 0 and outputs `out`, where
`StackcheckOK fs main` means "`stackcheck.Check` terminates without panicking on this program"
(`asm/compiler.go:240-241`; it only runs when compilation has no errors, and only for the outer
program, not for `assemble()`). The stack checker itself is not modelled. -/
def AssemblesCLI (StackcheckOK : FileSys → Path → Prop) (fs : FileSys) (main : Path)
    (out : Bytes) : Prop :=
  StackcheckOK fs main ∧ Assembles fs main out

/-- `CompileString(src)` returns `out` without errors (assuming unbounded memory and stack). -/
def AssemblesSource (fs : Option FileSys) (src : Bytes) (out : Bytes) : Prop :=
  ∃ fuel, assembleSource fuel fs src = .ok out

/-- `CompileString(src)` reports an error or panics. -/
def RejectsSource (fs : Option FileSys) (src : Bytes) : Prop :=
  ∀ out, ¬ AssemblesSource fs src out

/-- Standard input is read up to 10 MiB (`io.LimitReader`, `cmd/geas/geas.go:112,138`). -/
def stdinLimit : Nat := 10 * 2 ^ 20

/-- `geas -a -no-stackcheck -` with standard input `input` exits with status 0 and outputs
`out`: `CompileString` of the first 10 MiB of the input, without file system
(`geas.go:133,137-142`). -/
def AssemblesStdin (input : Bytes) (out : Bytes) : Prop :=
  AssemblesSource none (input.take stdinLimit) out

/-! ## Uniqueness of the output -/

theorem assembleFile_mono (fs : FileSys) (main : Path) :
    monotone (fun n => assembleFile n fs main) := by
  intro n m h
  unfold assembleFile
  split
  · exact PartialOrder.rel_refl
  · exact compileFile_mono n m h _ _ _ _

theorem assembleSource_mono (fs : Option FileSys) (src : Bytes) :
    monotone (fun n => assembleSource n fs src) :=
  compileString_mono fs src Fork.latest

/-- Two fuel-indexed results that are monotone in the fuel and succeed agree. -/
theorem ok_unique {α : Type} {f : Nat → Res α} (hf : monotone f) {n m : Nat} {a b : α}
    (ha : f n = .ok a) (hb : f m = .ok b) : a = b := by
  have h1 := except_eq_of_le (hf n (max n m) (Nat.le_max_left n m)) (by rw [ha]; nofun)
  have h2 := except_eq_of_le (hf m (max n m) (Nat.le_max_right n m)) (by rw [hb]; nofun)
  rw [ha] at h1; rw [hb] at h2
  rw [← h1] at h2
  cases h2
  rfl

/-- **The output of geas is unique.** -/
theorem Assembles_functional {fs : FileSys} {main : Path} {o₁ o₂ : Bytes}
    (h₁ : Assembles fs main o₁) (h₂ : Assembles fs main o₂) : o₁ = o₂ := by
  obtain ⟨n, hn⟩ := h₁
  obtain ⟨m, hm⟩ := h₂
  exact ok_unique (assembleFile_mono fs main) hn hm

theorem AssemblesSource_functional {fs : Option FileSys} {src : Bytes} {o₁ o₂ : Bytes}
    (h₁ : AssemblesSource fs src o₁) (h₂ : AssemblesSource fs src o₂) : o₁ = o₂ := by
  obtain ⟨n, hn⟩ := h₁
  obtain ⟨m, hm⟩ := h₂
  exact ok_unique (assembleSource_mono fs src) hn hm

/-- More fuel preserves success. -/
theorem assembleFile_of_le {fs : FileSys} {main : Path} {n m : Nat} {out : Bytes} (h : n ≤ m)
    (hn : assembleFile n fs main = .ok out) : assembleFile m fs main = .ok out := by
  have h' : assembleFile n fs main ⊑ assembleFile m fs main := assembleFile_mono fs main n m h
  have := except_eq_of_le h' (by rw [hn]; nofun)
  rw [← this, hn]

/-- Two results of a fuel-monotone computation that are not "out of fuel" agree. -/
theorem res_unique {α : Type} {f : Nat → Res α} (hf : monotone f) {n m : Nat}
    (hn : f n ≠ .error .fuel) (hm : f m ≠ .error .fuel) : f n = f m := by
  have h1 := except_eq_of_le (hf n (max n m) (Nat.le_max_left n m)) hn
  have h2 := except_eq_of_le (hf m (max n m) (Nat.le_max_right n m)) hm
  rw [h1, h2]

/-- One run that reports an error proves rejection (no other fuel can succeed). -/
theorem Rejects_of_error {fs : FileSys} {main : Path} {fuel : Nat} {e : String}
    (h : assembleFile fuel fs main = err e) : Rejects fs main := by
  rintro out ⟨n, hn⟩
  have := res_unique (assembleFile_mono fs main) (n := fuel) (m := n)
    (by rw [h]; nofun) (by rw [hn]; nofun)
  rw [h, hn] at this
  cases this

theorem RejectsSource_of_error {fs : Option FileSys} {src : Bytes} {fuel : Nat} {e : String}
    (h : assembleSource fuel fs src = err e) : RejectsSource fs src := by
  rintro out ⟨n, hn⟩
  have := res_unique (assembleSource_mono fs src) (n := fuel) (m := n)
    (by rw [h]; nofun) (by rw [hn]; nofun)
  rw [h, hn] at this
  cases this

/-! ## Obligations of a verified assembler -/

/-- `run` (a total function; `.error` means "rejected", with any diagnostic) is a verified
implementation of `geas -a -no-stackcheck`: sound and complete for `Assembles`. -/
def IsVerifiedAssembler (run : FileSys → Path → Except String Bytes) : Prop :=
  (∀ fs main out, run fs main = .ok out → Assembles fs main out) ∧
  (∀ fs main out, Assembles fs main out → run fs main = .ok out)

/-- `run` is a verified implementation of `CompileString` (`fs = none`: nil file system). -/
def IsVerifiedSourceAssembler (run : Option FileSys → Bytes → Except String Bytes) : Prop :=
  (∀ fs src out, run fs src = .ok out → AssemblesSource fs src out) ∧
  (∀ fs src out, AssemblesSource fs src out → run fs src = .ok out)

/-- Rejection agreement: a verified assembler fails exactly on the inputs geas rejects. -/
theorem rejection_agreement {run : FileSys → Path → Except String Bytes}
    (hrun : IsVerifiedAssembler run) (fs : FileSys) (main : Path) :
    (∃ e, run fs main = .error e) ↔ Rejects fs main := by
  constructor
  · rintro ⟨e, he⟩ out hout
    have := hrun.2 fs main out hout
    rw [he] at this
    cases this
  · intro hrej
    cases h : run fs main with
    | error e => exact ⟨e, rfl⟩
    | ok out => exact absurd (hrun.1 fs main out h) (hrej out)

theorem source_rejection_agreement {run : Option FileSys → Bytes → Except String Bytes}
    (hrun : IsVerifiedSourceAssembler run) (fs : Option FileSys) (src : Bytes) :
    (∃ e, run fs src = .error e) ↔ RejectsSource fs src := by
  constructor
  · rintro ⟨e, he⟩ out hout
    have := hrun.2 fs src out hout
    rw [he] at this
    cases this
  · intro hrej
    cases h : run fs src with
    | error e => exact ⟨e, rfl⟩
    | ok out => exact absurd (hrun.1 fs src out h) (hrej out)

/-- A verified assembler outputs the unique geas output. -/
theorem deterministic {run : FileSys → Path → Except String Bytes}
    (hrun : IsVerifiedAssembler run) {fs : FileSys} {main : Path} {out : Bytes}
    (h : Assembles fs main out) : run fs main = .ok out :=
  hrun.2 fs main out h

end Geas.Spec
