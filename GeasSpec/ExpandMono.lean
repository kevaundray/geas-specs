import GeasSpec.Expand
import GeasSpec.MonoTactic

/-! # Fuel monotonicity of expansion (`Expand.lean` is kept in its direct recursive form) -/

namespace Geas.Spec

open Lean.Order

set_option synthInstance.maxSize 1024

theorem expandStmts_le_succ (n : Nat) : expandStmts n ⊑ expandStmts (n + 1) := by
  induction n with
  | zero =>
    iterate 5 (apply pi_le; intro _)
    exact except_bot_le _
  | succ n ih =>
    apply pi_le; intro prog; apply pi_le; intro src; apply pi_le; intro env
    apply pi_le; intro stmts; apply pi_le; intro st
    cases stmts with
    | nil => rw [expandStmts.eq_2, expandStmts.eq_2]
    | cons hd rest =>
      obtain ⟨s, i⟩ := hd
      unfold expandStmts
      dsimp only
      chain_mono [ih]

theorem expandStmts_mono : monotone expandStmts := by
  intro n m h
  induction h with
  | refl => exact PartialOrder.rel_refl
  | step _ ih => exact PartialOrder.rel_trans ih (expandStmts_le_succ _)

theorem expandProgram_mono (prog : Program) : monotone (fun n => expandProgram n prog) := by
  intro n m h
  unfold expandProgram
  exact MonoBind.bind_mono_left (expandStmts_mono n m h _ _ _ _ _)

end Geas.Spec
