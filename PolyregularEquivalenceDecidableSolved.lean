import Proof.CombinatorCompiler

/-!
# Polyregular equivalence, solved

The challenge adapts the term language of Mikołaj Bojańczyk's *Transducers*,
Definitions C.5.3 and D.4.1. Both answers use the challenge's own evaluator.
-/

namespace PolyregularChallenge

def horizon (f g : Polyregular) : Nat := Compiler.horizon f g

theorem eq_of_agree_to_horizon (f g : Polyregular)
    (agree : ∀ w : List Alphabet, w.length ≤ horizon f g → run f w = run g w) :
    run f = run g := Compiler.eq_of_agree_to_horizon f g agree

end PolyregularChallenge
