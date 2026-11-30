import GeasSpec.Termination.Lexer
import GeasSpec.Termination.Parser
import GeasSpec.Termination.Load
import GeasSpec.Termination.Axioms

/-!
# Termination bounds (fuel sufficient for a non-`.fuel` result)

Front end (lexer, parser, loader). Fuel bounds the *depth* of recursion.

* `Termination/Lexer.lean`: `lex_noFuel` (fuel `|chars| + 1`), `Selector.check_noFuel`.
* `Termination/Parser.lean`: `Parse.statements_noFuel` (fuel `4 |tokens| + 2`),
  `parseSource_eventually`.
* `Termination/Ev.lean`: `Ev f` ("from some fuel on, not out of fuel") and its `bind` rules.
* `Termination/Load.lean`: `loadProgram_eventually`.
* `Termination/Axioms.lean`: axiom audit.
-/
