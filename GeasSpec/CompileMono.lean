import GeasSpec.Compile
import GeasSpec.EvalMono
import GeasSpec.ExpandMono

/-!
# Fuel monotonicity of compilation

`compileStmts` and its parts (`Compile.lean`) are kept in their direct form; they are monotone
in the fuel and in the `assemble()` callback. `compileFile` is monotone in the fuel.
-/

namespace Geas.Spec

open Lean.Order

set_option synthInstance.maxSize 1024

/-- The flat order, by cases. -/
theorem except_le_cases {ε α : Type} [FuelBot ε] {r r' : Except ε α} (h : r ⊑ r') :
    r = .error FuelBot.bot ∨ r = r' := except_le_iff.mp h

/-- One step of the label-offset computation of `ctxFor`: label markers record the current
offset, other slots advance it by their size. -/
def marksStep (acc : List ((LabelKey × LabelDef) × Nat) × Nat) :
    Slot → List ((LabelKey × LabelDef) × Nat) × Nat
  | .label k l => (((k, l), acc.2) :: acc.1, acc.2)
  | s => (acc.1, acc.2 + s.size)

/-- Label offsets of `ctxFor` (independent of the callback). -/
def marksOf (slots : List Slot) : List ((LabelKey × LabelDef) × Nat) :=
  (slots.foldl marksStep ([], 0)).1.reverse

theorem ctxFor_eq (prog : Program) (globals : List (Bytes × LabelDef)) (asm : Bytes → Res Bytes)
    (valid : Bool) (slots : List Slot) :
    ctxFor prog globals asm valid slots = ⟨prog, valid, marksOf slots, globals, asm⟩ := rfl

/-- A `match` on an evaluation result that maps "out of fuel" to "out of fuel" is monotone in
the result; `k` is the rest of the computation. -/
theorem eres_case_le {α β : Type} {r r' : ERes α} (h : r ⊑ r') {k k' : ERes α → Res β}
    (hk : k (.error FuelBot.bot) = .error FuelBot.bot) (hkk : ∀ x, k x ⊑ k' x) : k r ⊑ k' r' := by
  rcases except_le_cases h with h | h
  · subst h; rw [hk]; exact except_bot_le _
  · subst h; exact hkk _

theorem preEvalItem_le' {n m : Nat} (h : n ≤ m) (prog : Program) (gl : List (Bytes × LabelDef))
    {asm asm' : Bytes → Res Bytes} (ha : asm ⊑ asm') (valid : Bool)
    (mk : List ((LabelKey × LabelDef) × Nat)) (it : Item) :
    preEvalItem n ⟨prog, valid, mk, gl, asm⟩ it ⊑ preEvalItem m ⟨prog, valid, mk, gl, asm'⟩ it := by
  cases it with
  | label k l => exact PartialOrder.rel_refl
  | op code imm => exact PartialOrder.rel_refl
  | pcLabel pc => exact PartialOrder.rel_refl
  | bytes e env =>
    exact eres_case_le (eval_le n m h prog valid _ gl asm asm' ha [] (.sec env) e)
      (k := fun (r : ERes Value) => match r with
        | .ok v => (Slot.fixed ·) <$> v.toBytes
        | .error .unassigned => err "labels can't be used in #bytes"
        | .error (.fail f) => .error f) rfl (fun _ => PartialOrder.rel_refl)
  | push explicit e env =>
    exact eres_case_le (eval_le n m h prog valid _ gl asm asm' ha [] (.sec env) e)
      (k := fun (r : ERes Value) => match r with
        | .error .unassigned => .ok (Slot.pushL explicit (explicit.getD 1) e env)
        | .error (.fail f) => .error f
        | .ok v => do
          match ← assignPushArg prog.fork explicit (explicit.getD 1) v true with
          | .ok size data => .ok (Slot.push size data)
          | .grow => err "instruction argument overflows push") rfl (fun _ => PartialOrder.rel_refl)

theorem preEvalItem_le {n m : Nat} (h : n ≤ m) (prog : Program) (gl : List (Bytes × LabelDef))
    {asm asm' : Bytes → Res Bytes} (ha : asm ⊑ asm') (valid : Bool) (slots : List Slot)
    (it : Item) :
    preEvalItem n (ctxFor prog gl asm valid slots) it ⊑
      preEvalItem m (ctxFor prog gl asm' valid slots) it :=
  preEvalItem_le' h prog gl ha valid (marksOf slots) it

@[partial_fixpoint_monotone]
theorem preEvalItem_mono' {γ : Type} [PartialOrder γ] {N : γ → Nat} (hN : monotone N)
    {A : γ → Bytes → Res Bytes} (hA : monotone A) (prog : Program) (gl : List (Bytes × LabelDef))
    (valid : Bool) (slots : List Slot) (it : Item) :
    monotone (fun x => preEvalItem (N x) (ctxFor prog gl (A x) valid slots) it) :=
  fun x y hxy => preEvalItem_le (hN x y hxy) prog gl (hA x y hxy) valid slots it

/-- The rest of a round after evaluating a deferred push (`R`: the rest of the round). -/
def roundK (prog : Program) (explicit : Option Nat) (size i : Nat) (R : Res (List Slot ⊕ Nat))
    (r : ERes Value) : Res (List Slot ⊕ Nat) :=
  match r with
  | .error .unassigned => err "label not instantiated in program"
  | .error (.fail f) => .error f
  | .ok v => do
    match ← assignPushArg prog.fork explicit size v false with
    | .grow => .ok (.inr i)
    | .ok size data => do
      match ← R with
      | .inl rest' => .ok (.inl (.push size data :: rest'))
      | .inr j => .ok (.inr j)

@[partial_fixpoint_monotone]
theorem preEvalItem_fuel_mono' {γ : Type} [PartialOrder γ] {N : γ → Nat} (hN : monotone N)
    (ctx : EvalCtx) (it : Item) : monotone (fun x => preEvalItem (N x) ctx it) := by
  intro x y hxy
  obtain ⟨prog, valid, mk, gl, asm⟩ := ctx
  exact preEvalItem_le' (hN x y hxy) prog gl (asm := asm) PartialOrder.rel_refl valid mk it

@[partial_fixpoint_monotone]
theorem preEvalItem_fuel_mono'' {γ : Type} [PartialOrder γ] {N : γ → Nat} (hN : monotone N)
    (ctx : EvalCtx) : monotone (fun x => preEvalItem (N x) ctx) :=
  fun x y hxy it => preEvalItem_fuel_mono' hN ctx it x y hxy

@[partial_fixpoint_monotone]
theorem preEvalItem_mono'' {γ : Type} [PartialOrder γ] {N : γ → Nat} (hN : monotone N)
    {A : γ → Bytes → Res Bytes} (hA : monotone A) (prog : Program) (gl : List (Bytes × LabelDef))
    (valid : Bool) (slots : List Slot) :
    monotone (fun x => preEvalItem (N x) (ctxFor prog gl (A x) valid slots)) :=
  fun x y hxy it => preEvalItem_mono' hN hA prog gl valid slots it x y hxy

theorem evalRound_le {n m : Nat} (h : n ≤ m) (prog : Program) (gl : List (Bytes × LabelDef))
    {asm asm' : Bytes → Res Bytes} (ha : asm ⊑ asm') (valid : Bool) (slots : List Slot) :
    ∀ (ss : List Slot) (i : Nat),
    evalRound n (ctxFor prog gl asm valid slots) ss i ⊑
      evalRound m (ctxFor prog gl asm' valid slots) ss i := by
  rw [ctxFor_eq, ctxFor_eq]
  intro ss
  induction ss with
  | nil => intro i; exact PartialOrder.rel_refl
  | cons s rest ih =>
    intro i
    have hR := ih (i + 1)
    cases s with
    | pushL explicit size e env =>
      unfold evalRound
      generalize evalRound n _ rest (i + 1) = R at hR ⊢
      generalize evalRound m _ rest (i + 1) = R' at hR ⊢
      exact eres_case_le (k := roundK prog explicit size i R) (k' := roundK prog explicit size i R')
        (eval_le n m h prog valid _ gl asm asm' ha [] (.sec env) e) rfl
        (fun _ => by unfold roundK; chain_mono [hR])
    | _ =>
      unfold evalRound
      chain_mono [hR]

theorem sizePushes_le (n : Nat) : ∀ (m : Nat), n ≤ m → ∀ (prog : Program)
    (gl : List (Bytes × LabelDef)) (asm asm' : Bytes → Res Bytes), asm ⊑ asm' →
    sizePushes n prog gl asm ⊑ sizePushes m prog gl asm' := by
  induction n with
  | zero => intro m _ prog gl asm asm' _; apply pi_le; intro _; exact except_bot_le _
  | succ n ih =>
    intro m hm prog gl asm asm' ha
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    apply pi_le; intro slots
    have hrec := ih m (by omega) prog gl asm asm' ha
    have hround := evalRound_le (n := n) (m := m) (by omega) prog gl ha true slots slots 0
    rw [sizePushes.eq_2, sizePushes.eq_2]
    chain_mono [hround, hrec]

@[partial_fixpoint_monotone]
theorem sizePushes_mono' {γ : Type} [PartialOrder γ] {N : γ → Nat} (hN : monotone N)
    {A : γ → Bytes → Res Bytes} (hA : monotone A) (prog : Program) (gl : List (Bytes × LabelDef))
    (slots : List Slot) :
    monotone (fun x => sizePushes (N x) prog gl (A x) slots) :=
  fun x y hxy => sizePushes_le (N x) (N y) (hN x y hxy) prog gl (A x) (A y) (hA x y hxy) slots

@[partial_fixpoint_monotone]
theorem loadProgram_mono' {γ : Type} [PartialOrder γ] {N : γ → Nat} (hN : monotone N)
    (fs : Option FileSys) (file : Bytes) (stmts : List Stmt) (fork : Fork) :
    monotone (fun x => loadProgram (N x) fs file stmts fork) :=
  monotone_compose (f := N) (g := fun n => loadProgram n fs file stmts fork) hN
    (loadProgram_mono fs file stmts fork)

@[partial_fixpoint_monotone]
theorem expandProgram_mono' {γ : Type} [PartialOrder γ] {N : γ → Nat} (hN : monotone N)
    (prog : Program) : monotone (fun x => expandProgram (N x) prog) :=
  monotone_compose (f := N) (g := fun n => expandProgram n prog) hN (expandProgram_mono prog)

theorem compileStmts_le {n m : Nat} (h : n ≤ m) (fs : Option FileSys) (file : Bytes)
    (stmts : List Stmt) (fork : Fork) {asm asm' : Bytes → Fork → Res Bytes} (ha : asm ⊑ asm') :
    compileStmts n fs file stmts fork asm ⊑ compileStmts m fs file stmts fork asm' := by
  have hn : n ⊑ m := h
  unfold compileStmts
  chain_mono [hn, ha]

@[partial_fixpoint_monotone]
theorem compileStmts_mono' {γ : Type} [PartialOrder γ] {N : γ → Nat} (hN : monotone N)
    {A : γ → Bytes → Fork → Res Bytes} (hA : monotone A) (fs : Option FileSys) (file : Bytes)
    (stmts : List Stmt) (fork : Fork) :
    monotone (fun x => compileStmts (N x) fs file stmts fork (A x)) :=
  fun x y hxy => compileStmts_le (hN x y hxy) fs file stmts fork (hA x y hxy)

theorem compileFile_mono : monotone compileFile :=
  fuel_mono (S := fun n g fs stack file fork => do
      let fsys ← Res.ofOption "panic: nil file system" fs
      let src ← Res.ofOption "file not found" (readFile fsys file)
      let stmts ← parseSource n src
      let stack := (file, fork) :: stack
      compileStmts n fs file stmts fork fun f fk =>
        if stack.contains (f, fk) then err "panic: assemble() recursion (goroutine stack overflow)"
        else g fs stack f fk)
    (fun _ => by iterate 4 (apply pi_le; intro _)
                 exact except_bot_le _)
    (fun _ => rfl) (fun _ => by mono) (fun _ => by mono)

theorem compileString_mono (fs : Option FileSys) (src : Bytes) (fork : Fork) :
    monotone (fun n => compileString n fs src fork) := by
  have h := compileFile_mono
  intro n m hnm
  unfold compileString
  refine MonoBind.bind_mono_left (parseSource_mono src n m hnm) |> PartialOrder.rel_trans <| ?_
  refine MonoBind.bind_mono_right fun stmts => ?_
  exact compileStmts_le hnm fs [] stmts fork (fun f fk => h n m hnm fs [] f fk)

end Geas.Spec
