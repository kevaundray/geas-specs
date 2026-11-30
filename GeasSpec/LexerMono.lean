import GeasSpec.Lexer
import GeasSpec.MonoTactic

/-! # Fuel monotonicity of the lexer (`Lexer.lean` is kept in its direct recursive form) -/

namespace Geas.Spec

open Lean.Order

theorem Lex.lexString_go_le_succ (n : Nat) : Lex.lexString.go n ⊑ Lex.lexString.go (n + 1) := by
  induction n with
  | zero => iterate 2 (apply pi_le; intro _)
            exact except_bot_le _
  | succ n ih =>
    apply pi_le; intro cs; apply pi_le; intro acc
    match cs with
    | [] => rw [Lex.lexString.go.eq_2, Lex.lexString.go.eq_2]
    | [c] => rw [Lex.lexString.go.eq_3, Lex.lexString.go.eq_3]
    | c :: d :: rest =>
      rw [Lex.lexString.go.eq_4, Lex.lexString.go.eq_4]
      chain_mono [ih]

theorem Lex.lexString_le_succ (n : Nat) : Lex.lexString n ⊑ Lex.lexString (n + 1) :=
  fun cs => Lex.lexString_go_le_succ n cs []

theorem lexLoop_le_succ (n : Nat) : lexLoop n ⊑ lexLoop (n + 1) := by
  induction n with
  | zero => iterate 2 (apply pi_le; intro _)
            exact except_bot_le _
  | succ n ih =>
    apply pi_le; intro cs; apply pi_le; intro acc
    cases cs with
    | nil => rw [lexLoop.eq_2, lexLoop.eq_2]
    | cons c cs =>
      have hs := Lex.lexString_le_succ n cs
      unfold lexLoop
      dsimp only
      rcases except_le_iff.mp hs with h | h
      · rw [h]
        dsimp only
        chain_mono [ih, except_bot_le (ε := Fail) (α := List Token) _]
      · rw [h]
        chain_mono [ih]

theorem lexLoop_mono : monotone lexLoop := by
  intro n m h
  induction h with
  | refl => exact PartialOrder.rel_refl
  | step _ ih => exact PartialOrder.rel_trans ih (lexLoop_le_succ _)

theorem lex_mono (src : Bytes) : monotone (fun n => lex n src) :=
  fun n m h => lexLoop_mono n m h _ _

@[partial_fixpoint_monotone]
theorem lex_mono' {γ : Type} [PartialOrder γ] {N : γ → Nat} (hN : monotone N) (src : Bytes) :
    monotone (fun x => lex (N x) src) :=
  monotone_compose (f := N) (g := fun n => lex n src) hN (lex_mono src)

end Geas.Spec
