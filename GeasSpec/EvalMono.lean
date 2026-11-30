import GeasSpec.Eval
import GeasSpec.MonoTactic

/-!
# Fuel monotonicity of expression evaluation

`eval` (`Eval.lean`) is kept in its direct recursive form. It is monotone in the fuel and in the
`assemble()` callback `EvalCtx.asm` (pointwise in the flat order); the other context fields are
fixed.
-/

namespace Geas.Spec

open Lean.Order

instance : FuelBot EFail := ⟨.fail .fuel⟩

@[partial_fixpoint_monotone]
theorem ERes.lift_mono' {γ α : Type} [PartialOrder γ] {f : γ → Res α} (hf : monotone f) :
    monotone (fun x => ERes.lift (f x)) :=
  fun x y h => except_map_le (ε := Fail) (ε' := EFail) ERes.lift rfl (hf x y h)

@[partial_fixpoint_monotone]
theorem labelValue_mono' {γ : Type} [PartialOrder γ] (p : Program) (v : Bool)
    (mk : List ((LabelKey × LabelDef) × Nat)) (gl : List (Bytes × LabelDef))
    {A : γ → Bytes → Res Bytes} (env : Env) (name : Bytes) (dotted : Bool) :
    monotone (fun x => EvalCtx.labelValue ⟨p, v, mk, gl, A x⟩ env name dotted) := by
  intro x y _
  apply PartialOrder.rel_of_eq
  rfl

/-- `builtin` is monotone in the `assemble()` callback, the fuel and the argument evaluator. -/
theorem builtin_le (p : Program) (v : Bool) (mk : List ((LabelKey × LabelDef) × Nat))
    (gl : List (Bytes × LabelDef)) {a a' : Bytes → Res Bytes} {n n' : Nat}
    {ev ev' : Expr → ERes Value} (file name : Bytes) (args : List Expr) (d : ERes Value)
    (ha : a ⊑ a') (hn : n ⊑ n') (hev : ev ⊑ ev') :
    (builtin ⟨p, v, mk, gl, a⟩ n file ev name args).getD d ⊑
      (builtin ⟨p, v, mk, gl, a'⟩ n' file ev' name args).getD d := by
  unfold builtin
  simp only [apply_ite (fun o : Option (ERes Value) => o.getD d), Option.getD_some,
    Option.getD_none]
  chain_mono [hev, hn, ha]

@[partial_fixpoint_monotone]
theorem builtin_mono' {γ : Type} [PartialOrder γ] (p : Program) (v : Bool)
    (mk : List ((LabelKey × LabelDef) × Nat)) (gl : List (Bytes × LabelDef))
    {A : γ → Bytes → Res Bytes} {N : γ → Nat} {EV : γ → Expr → ERes Value}
    (hA : monotone A) (hN : monotone N) (hEV : monotone EV)
    (file name : Bytes) (args : List Expr) (d : ERes Value) :
    monotone (fun x => (builtin ⟨p, v, mk, gl, A x⟩ (N x) file (EV x) name args).getD d) :=
  fun x y h => builtin_le p v mk gl file name args d (hA x y h) (hN x y h) (hEV x y h)

/-- **Fuel monotonicity of `eval`**, jointly with monotonicity in the `assemble()` callback. -/
theorem eval_le (n : Nat) : ∀ (m : Nat), n ≤ m → ∀ (p : Program) (v : Bool)
    (mk : List ((LabelKey × LabelDef) × Nat)) (gl : List (Bytes × LabelDef))
    (a a' : Bytes → Res Bytes), a ⊑ a' →
    eval n ⟨p, v, mk, gl, a⟩ ⊑ eval m ⟨p, v, mk, gl, a'⟩ := by
  induction n with
  | zero =>
    intro m _ p v mk gl a a' _
    iterate 3 (apply pi_le; intro _)
    exact except_bot_le _
  | succ n ih =>
    intro m hm p v mk gl a a' ha
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    apply pi_le; intro stack; apply pi_le; intro env; apply pi_le; intro e
    have hrec := ih m (by omega) p v mk gl a a' ha
    have hn : n ⊑ m := show n ≤ m by omega
    unfold eval
    dsimp only
    generalize eval n ⟨p, v, mk, gl, a⟩ = g at hrec ⊢
    generalize eval m ⟨p, v, mk, gl, a'⟩ = g' at hrec ⊢
    chain_mono [hrec, hn, ha]

@[partial_fixpoint_monotone]
theorem eval_mono' {γ : Type} [PartialOrder γ] {N : γ → Nat} (hN : monotone N) (p : Program)
    (v : Bool) (mk : List ((LabelKey × LabelDef) × Nat)) (gl : List (Bytes × LabelDef))
    {A : γ → Bytes → Res Bytes} (hA : monotone A) (stack : List StmtId) (env : Env) (e : Expr) :
    monotone (fun x => eval (N x) ⟨p, v, mk, gl, A x⟩ stack env e) :=
  fun x y h => eval_le (N x) (N y) (hN x y h) p v mk gl (A x) (A y) (hA x y h) stack env e

end Geas.Spec
