import Proof.Origins.Interpretation

namespace PolyregularChallenge.Compiler

def horizon (f g : Polyregular) : Nat :=
  MSOPresentation.horizon Origins.alphabet.all (Origins.compile f) (Origins.compile g)

theorem eq_of_agree_to_horizon (f g : Polyregular)
    (agree : ∀ w : List Alphabet, w.length ≤ horizon f g → run f w = run g w) :
    run f = run g :=
  MSOPresentation.eq_of_agree Origins.alphabet.all Origins.alphabet.mem_all
    (Origins.compile f) (Origins.compile g) agree

end PolyregularChallenge.Compiler
