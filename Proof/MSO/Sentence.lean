import Proof.MSO.Scan

namespace PolyregularComparison.MSO

open PolyregularChallenge

/-- Read a right fold from left to right by composing endomorphisms of its finite state. -/
def Machine.ofRightFold (finite : FiniteData Q) (step : A → Q → Q) (init : Q)
    (finish : Q → B) : Machine A B :=
  let functions := FiniteData.functions finite finite
  ⟨_, functions, id,
    fun k x => k ∘ step x, fun k => finish (k init)⟩

theorem Machine.ofRightFold_run (finite : FiniteData Q) (step : A → Q → Q) (init : Q)
    (finish : Q → B) (w : List A) :
    (Machine.ofRightFold finite step init finish).run w = finish (w.foldr step init) := by
  have fold (k : Q → Q) : w.foldl (fun k x => k ∘ step x) k init = k (w.foldr step init) := by
    induction w generalizing k with
    | nil => rfl
    | cons x w ih => exact ih (k ∘ step x)
  exact congrArg finish (fold id)

end PolyregularComparison.MSO

namespace PolyregularChallenge

open PolyregularComparison.MSO

private theorem named_get (w : List A) (cs : List Nat) (i : Nat) (h : i < (named w cs).length) :
    (named w cs)[i] = (w[i]'(by simpa [named, decorate] using h), fun k => decide (valueAt w cs k = i)) := by
  simp [named, decorate, List.getElem_zipIdx]

private theorem before_named (w : List A) (cs : List Nat) (i j : Nat) :
    (Formula.before i j).holds (named w cs) ↔ valueAt w cs i < valueAt w cs j ∧ valueAt w cs j < w.length := by
  change hasBefore i j (named w cs) ↔ _
  rw [hasBefore_positions]
  constructor
  · rintro ⟨p, q, hp, hq, lt, left, right⟩
    simp only [named_get, decide_eq_true_eq] at left right
    refine ⟨by omega, ?_⟩
    simpa [named, decorate, right] using hq
  · rintro ⟨lt, hq⟩
    have hp : valueAt w cs i < w.length := by omega
    exact ⟨valueAt w cs i, valueAt w cs j, by simpa [named, decorate] using hp,
      by simpa [named, decorate] using hq, lt, by simp [named_get], by simp [named_get]⟩

private theorem exists_named (φ : Formula A) (w : List A) (cs : List Nat) :
    (φ.existsPos).holds (named w cs) ↔ ∃ p < w.length, φ.holds (named w (p :: cs)) := by
  change (φ.existsPositions 1).holds (named w cs) ↔ _
  rw [Formula.existsPositions_named]
  constructor
  · rintro ⟨xs, len, valid, h⟩
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp len
    exact ⟨x, valid x List.mem_cons_self, h⟩
  · rintro ⟨x, valid, h⟩
    exact ⟨[x], rfl, by simpa, h⟩

private def emptyWord : Formula A := .not (.existsPos .truth)

private def lastPosition : Formula A := .not (.existsPos (.before 1 0))

private theorem emptyWord_correct (w : List A) : evalTuple emptyWord w [] ↔ w = [] := by
  simp only [evalTuple, emptyWord, Formula.holds, exists_named]
  change (¬∃ p : Nat, p < w.length ∧ True) ↔ w = []
  cases w with
  | nil => simp
  | cons a w =>
    change (¬∃ p : Nat, p < w.length + 1 ∧ True) ↔ _
    exact ⟨fun h => (h ⟨0, by omega, trivial⟩).elim, fun h => (List.cons_ne_nil _ _ h).elim⟩

private theorem lastPosition_correct (w : List A) (i : Fin w.length) :
    evalTuple lastPosition w [i.val] ↔ i.val + 1 = w.length := by
  change (¬(Formula.before 1 0).existsPos.holds (named w [i.val])) ↔ _
  simp only [exists_named, before_named]
  change (¬∃ p : Nat, p < w.length ∧ (valueAt w [i.val] 0 < p ∧ p < w.length)) ↔ _
  simp only [valueAt, List.getElem?_cons_zero, Option.getD_some]
  constructor
  · intro h
    by_cases eq : i.val + 1 = w.length
    · exact eq
    · exact (h ⟨i.val + 1, by omega, by omega, by omega⟩).elim
  · rintro e ⟨p, hp, hi, _⟩
    omega

private def truthIf (b : Bool) : Formula A := if b then .truth else .falsity

@[simp] private theorem holds_truthIf (b : Bool) (w : List (Letter A)) :
    (truthIf b).holds w ↔ b = true := by cases b <;> simp [truthIf, Formula.holds]

/-- Test the final state of a finite-state scan, including the empty input. -/
def finalStateTest (alphabet : List A) (start : Fin n) (step : Fin n → A → Fin n)
    (accept : Fin n → Bool) : Formula A :=
  Formula.or (.and emptyWord (truthIf (accept start)))
    ((Formula.and lastPosition (prefixStateTest alphabet start step accept)).existsPositions 1)

theorem finalStateTest_correct {alphabet : List A} (all : ∀ a, a ∈ alphabet)
    (start : Fin n) (step : Fin n → A → Fin n) (accept : Fin n → Bool) (w : List A) :
    evalTuple (finalStateTest alphabet start step accept) w [] ↔ accept (w.foldl step start) = true := by
  have atLast (i : Fin w.length) (h : i.val + 1 = w.length) :
      prefixState step start w i.val = w.foldl step start := by simp [prefixState, h]
  have existsLast :
      evalTuple ((Formula.and lastPosition (prefixStateTest alphabet start step accept)).existsPositions 1)
        w [] ↔ w ≠ [] ∧ accept (w.foldl step start) = true := by
    unfold evalTuple
    rw [Formula.existsPositions_named]
    constructor
    · rintro ⟨xs, len, valid, yes⟩
      obtain ⟨p, rfl⟩ := List.length_eq_one_iff.mp len
      let i : Fin w.length := ⟨p, valid p List.mem_cons_self⟩
      have h := (lastPosition_correct w i).mp yes.1
      have acceptLast := (prefixStateTest_named all start step accept w i).mp yes.2
      exact ⟨fun e => by simp [e] at h, atLast i h ▸ acceptLast⟩
    · rintro ⟨hne, ha⟩
      have hpos : 0 < w.length := List.length_pos_iff.mpr hne
      let i : Fin w.length := ⟨w.length - 1, by omega⟩
      have h : i.val + 1 = w.length := by dsimp [i]; omega
      refine ⟨[i.val], rfl, fun p hp => (List.mem_singleton.mp hp).symm ▸ i.isLt, ?_⟩
      exact ⟨(lastPosition_correct w i).mpr h, (prefixStateTest_named all start step accept w i).mpr
        (by rwa [atLast i h])⟩
  change ((Formula.and emptyWord (truthIf (accept start))).or _).holds (named w []) ↔ _
  rw [holds_or]
  change (evalTuple emptyWord w [] ∧ (truthIf (A := A) (accept start)).holds (named w [])) ∨
    evalTuple _ w [] ↔ _
  rw [emptyWord_correct, holds_truthIf, existsLast]
  cases w <;> simp

/-- Express the acceptance test of an explicitly finite machine as a closed sentence. -/
def machineSentence (alphabet : List A) (M : Machine A Bool) : Formula A :=
  let F := M.states
  finalStateTest alphabet (F.index M.start) (fun s a => F.index (M.step (F.get s) a)) (M.finish ∘ F.get)

theorem machineSentence_correct {alphabet : List A} (all : ∀ a, a ∈ alphabet) (M : Machine A Bool)
    (w : List A) : evalTuple (machineSentence alphabet M) w [] ↔ M.run w = true := by
  rw [machineSentence, finalStateTest_correct all]
  exact iff_of_eq (congrArg (fun s => M.finish s = true)
    (M.states.indexedFold M.step w M.start))

end PolyregularChallenge
