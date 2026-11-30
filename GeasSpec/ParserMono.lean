import GeasSpec.Parser
import GeasSpec.LexerMono
import GeasSpec.MonoTactic

/-!
# Fuel monotonicity of the parser

The parser (`Parser.lean`) is kept in its direct mutually recursive form; its monotonicity in
the fuel is proved here, one function at a time, with `chain_mono`.
-/

namespace Geas.Spec.Parse

open Lean.Order

/-- Every parser function at fuel `n` is below the same function at fuel `m`. -/
structure Le (n m : Nat) : Prop where
  expr : Parse.expr n ⊑ Parse.expr m
  arith : Parse.arith n ⊑ Parse.arith m
  arithInner : Parse.arithInner n ⊑ Parse.arithInner m
  primary : Parse.primary n ⊑ Parse.primary m
  closeParen : Parse.closeParen n ⊑ Parse.closeParen m
  callArgs : Parse.callArgs n ⊑ Parse.callArgs m
  listEnd : Parse.listEnd n ⊑ Parse.listEnd m
  paramList : Parse.paramList n ⊑ Parse.paramList m
  statement : Parse.statement n ⊑ Parse.statement m
  statements : Parse.statements n ⊑ Parse.statements m
  directive : Parse.directive n ⊑ Parse.directive m
  bytesDir : Parse.bytesDir n ⊑ Parse.bytesDir m
  macroDef : Parse.macroDef n ⊑ Parse.macroDef m
  exprMacroDef : Parse.exprMacroDef n ⊑ Parse.exprMacroDef m
  instrMacroDef : Parse.instrMacroDef n ⊑ Parse.instrMacroDef m
  skipBlankLines : Parse.skipBlankLines n ⊑ Parse.skipBlankLines m
  opcode : Parse.opcode n ⊑ Parse.opcode m
  immediates : Parse.immediates n ⊑ Parse.immediates m
  macroCall : Parse.macroCall n ⊑ Parse.macroCall m

macro "parse_step" ih:ident eqn:ident k:num : tactic =>
  `(tactic| (
    iterate $k (apply pi_le; intro _)
    rw [$eqn:ident, $eqn:ident]
    chain_mono [(Le.expr $ih), (Le.arith $ih), (Le.arithInner $ih), (Le.primary $ih), (Le.closeParen $ih), (Le.callArgs $ih), (Le.listEnd $ih), (Le.paramList $ih), (Le.statement $ih), (Le.statements $ih), (Le.directive $ih), (Le.bytesDir $ih), (Le.macroDef $ih), (Le.exprMacroDef $ih), (Le.instrMacroDef $ih), (Le.skipBlankLines $ih), (Le.opcode $ih), (Le.immediates $ih), (Le.macroCall $ih)]))

theorem le_succ (n : Nat) : Le n (n + 1) := by
  induction n with
  | zero =>
    constructor
    · iterate 2 (apply pi_le; intro _)
      exact except_bot_le _
    · iterate 4 (apply pi_le; intro _)
      exact except_bot_le _
    · iterate 3 (apply pi_le; intro _)
      exact except_bot_le _
    · iterate 2 (apply pi_le; intro _)
      exact except_bot_le _
    · iterate 1 (apply pi_le; intro _)
      exact except_bot_le _
    · iterate 2 (apply pi_le; intro _)
      exact except_bot_le _
    · iterate 1 (apply pi_le; intro _)
      exact except_bot_le _
    · iterate 2 (apply pi_le; intro _)
      exact except_bot_le _
    · iterate 2 (apply pi_le; intro _)
      exact except_bot_le _
    · iterate 3 (apply pi_le; intro _)
      exact except_bot_le _
    · iterate 3 (apply pi_le; intro _)
      exact except_bot_le _
    · iterate 2 (apply pi_le; intro _)
      exact except_bot_le _
    · iterate 1 (apply pi_le; intro _)
      exact except_bot_le _
    · iterate 3 (apply pi_le; intro _)
      exact except_bot_le _
    · iterate 3 (apply pi_le; intro _)
      exact except_bot_le _
    · iterate 1 (apply pi_le; intro _)
      exact except_bot_le _
    · iterate 2 (apply pi_le; intro _)
      exact except_bot_le _
    · iterate 2 (apply pi_le; intro _)
      exact except_bot_le _
    · iterate 2 (apply pi_le; intro _)
      exact except_bot_le _
  | succ n ih =>
    constructor
    · parse_step ih Parse.expr.eq_2 2
    · parse_step ih Parse.arith.eq_2 4
    · parse_step ih Parse.arithInner.eq_2 3
    · parse_step ih Parse.primary.eq_2 2
    · parse_step ih Parse.closeParen.eq_2 1
    · parse_step ih Parse.callArgs.eq_2 2
    · parse_step ih Parse.listEnd.eq_2 1
    · parse_step ih Parse.paramList.eq_2 2
    · parse_step ih Parse.statement.eq_2 2
    · parse_step ih Parse.statements.eq_2 3
    · parse_step ih Parse.directive.eq_2 3
    · parse_step ih Parse.bytesDir.eq_2 2
    · parse_step ih Parse.macroDef.eq_2 1
    · parse_step ih Parse.exprMacroDef.eq_2 3
    · parse_step ih Parse.instrMacroDef.eq_2 3
    · parse_step ih Parse.skipBlankLines.eq_2 1
    · parse_step ih Parse.opcode.eq_2 2
    · parse_step ih Parse.immediates.eq_2 2
    · parse_step ih Parse.macroCall.eq_2 2

theorem statements_mono : monotone Parse.statements := by
  intro n m h
  induction h with
  | refl => exact PartialOrder.rel_refl
  | step _ ih => exact PartialOrder.rel_trans ih (le_succ _).statements

end Geas.Spec.Parse

namespace Geas.Spec

open Lean.Order

@[partial_fixpoint_monotone]
theorem Parse.statements_mono' {γ : Type} [PartialOrder γ] {N : γ → Nat} (hN : monotone N)
    (top : Bool) (acc : List Stmt) (ts : Parse.Toks) :
    monotone (fun x => Parse.statements (N x) top acc ts) :=
  fun x y h => monotone_compose hN Parse.statements_mono x y h top acc ts

theorem parseSource_mono (src : Bytes) : monotone (fun n => parseSource n src) := by
  unfold parseSource parseDocument; mono

@[partial_fixpoint_monotone]
theorem parseSource_mono' {γ : Type} [PartialOrder γ] {N : γ → Nat} (hN : monotone N)
    (src : Bytes) : monotone (fun x => parseSource (N x) src) :=
  monotone_compose (f := N) (g := fun n => parseSource n src) hN (parseSource_mono src)

end Geas.Spec
