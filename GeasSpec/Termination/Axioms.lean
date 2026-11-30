import GeasSpec.Termination.Lexer
import GeasSpec.Termination.Parser
import GeasSpec.Termination.Load

/-! Axiom audit of the front-end termination theorems
(expected: only `propext`, `Classical.choice`, `Quot.sound`). -/

#print axioms Geas.Spec.lex_noFuel
#print axioms Geas.Spec.Selector.check_noFuel
#print axioms Geas.Spec.parseSource_eventually
#print axioms Geas.Spec.loadProgram_eventually
