import Lean
import GeasSpec.Fuel

/-! `chain_mono`: relational monotonicity proofs for fuel-recursive definitions that are kept
in their direct recursive form (no step function). -/

namespace Geas.Spec

open Lean Meta Elab Tactic Lean.Order in
/-- `chain_mono [h₁, …, hₖ]` proves a goal `L ⊑ R` from hypotheses `hᵢ : aᵢ ⊑ bᵢ`: it replaces,
one after the other, every occurrence of `aᵢ` in the left-hand side by `bᵢ` (each replacement
justified by the `monotonicity` tactic on the abstracted function) and finally closes
`L[b/a] ⊑ R` by reflexivity. -/
elab "chain_mono" " [" hs:term,* "]" : tactic => do
  for h in hs.getElems do
    let goal ← getMainGoal
    goal.withContext do
      let hE ← Tactic.elabTerm h none
      let hT ← whnfR (← instantiateMVars (← inferType hE))
      let args := hT.getAppArgs
      unless hT.isAppOfArity ``PartialOrder.rel 4 do
        throwError "chain_mono: hypothesis is not of the form a ⊑ b: {hT}"
      let (a, b) := (args[2]!, args[3]!)
      let gT ← whnfR (← instantiateMVars (← goal.getType))
      unless gT.isAppOfArity ``PartialOrder.rel 4 do
        throwError "chain_mono: goal is not of the form L ⊑ R: {gT}"
      let gargs := gT.getAppArgs
      let (L, R) := (gargs[2]!, gargs[3]!)
      let body ← kabstract L a
      if !body.hasLooseBVars then return   -- `a` does not occur: nothing to do
      let aTy ← inferType a
      let F := Lean.mkLambda `x .default aTy body
      let monoT ← mkAppM ``monotone #[F]
      let hF ← mkFreshExprSyntheticOpaqueMVar monoT
      let h1 ← mkAppM ``rel_of_mono #[hF, hE]
      let L' := body.instantiate1 b
      let rest ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``PartialOrder.rel #[L', R])
      goal.assign (← mkAppM ``PartialOrder.rel_trans #[h1, rest])
      -- solve the monotonicity side goal right away
      let gs ← Lean.Elab.Term.TermElabM.run' (Tactic.run hF.mvarId! (evalTactic (← `(tactic| mono))))
      unless gs.isEmpty do throwError "chain_mono: could not prove monotonicity of{indentExpr F}"
      replaceMainGoal [rest.mvarId!]
  evalTactic (← `(tactic| exact Lean.Order.PartialOrder.rel_refl))

end Geas.Spec
