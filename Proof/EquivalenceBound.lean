import Proof.MSO.Compile
import General

namespace PolyregularChallenge

open PolyregularComparison.MSO

/-- Ordinary MSO syntax with its denotation certified against a word function. -/
structure MSOPresentation {A : Type} (f : List A → List A) where
  dimension : Nat
  tags : Nat
  spec : Spec A A dimension tags
  correct : ∀ w, ∃ output : Output spec w, output.word = f w

namespace MSOPresentation

variable {A : Type} {f g : List A → List A}

/-- Taelin's bound using exact reader counts computed directly from the formulas. -/
def horizon (alphabet : List A) (F : MSOPresentation f) (G : MSOPresentation g) : Nat :=
  Words.horizon (F.spec.readerCount alphabet) (G.spec.readerCount alphabet) alphabet.length
    F.dimension G.dimension (max F.tags G.tags + 1)

theorem eq_of_agree [DecidableEq A] (alphabet : List A) (mem_alphabet : ∀ a, a ∈ alphabet)
    (F : MSOPresentation f) (G : MSOPresentation g)
    (agree : ∀ w, w.length ≤ horizon alphabet F G → f w = g w) : f = g := by
  let outF (w : List A) := (F.correct w).choose
  let outG (w : List A) := (G.correct w).choose
  let T := F.spec.toWords outF alphabet mem_alphabet
  let U := G.spec.toWords outG alphabet mem_alphabet
  have tT : T.Tagged (max F.tags G.tags + 1) := by
    intro ws s live
    exact Nat.lt_of_lt_of_le
      (F.spec.toWords_tagged outF alphabet mem_alphabet ws s live)
      (Nat.succ_le_succ (Nat.le_max_left _ _))
  have tU : U.Tagged (max F.tags G.tags + 1) := by
    intro ws s live
    exact Nat.lt_of_lt_of_le
      (G.spec.toWords_tagged outG alphabet mem_alphabet ws s live)
      (Nat.succ_le_succ (Nat.le_max_right _ _))
  have countT : T.reader.count = F.spec.readerCount alphabet :=
    F.spec.toWords_reader_count outF alphabet mem_alphabet
  have countU : U.reader.count = G.spec.readerCount alphabet :=
    G.spec.toWords_reader_count outG alphabet mem_alphabet
  have runT (w : List A) : T.run w = f w := (F.correct w).choose_spec
  have runU (w : List A) : U.run w = g w := (G.correct w).choose_spec
  have equal := (Words.short_witness alphabet mem_alphabet T U _ tT tU).mpr fun w hw => by
    rw [countT, countU] at hw
    simpa only [runT, runU] using agree w hw
  exact funext fun w => (runT w).symm.trans ((equal w).trans (runU w))

end MSOPresentation

end PolyregularChallenge
