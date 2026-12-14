import Proof.MSO.Reader

namespace PolyregularComparison.MSO

def valueAt (w : List A) (vs : List Nat) (i : Nat) : Nat := vs[i]?.getD w.length

def named (w : List A) (vs : List Nat) : List (Letter A) :=
  decorate w.zipIdx (fun i => some (valueAt w vs i))

theorem zipIdx_positions (w : List A) (i : Nat) :
    (w.zipIdx i).map Prod.snd = List.range' i w.length := by
  induction w generalizing i with
  | nil => rfl
  | cons a w ih => simp [List.zipIdx_cons, List.range'_succ, ih]

theorem zipIdx_nodup (w : List A) : (w.zipIdx.map Prod.snd).Nodup := by
  rw [zipIdx_positions]
  exact List.nodup_range'

theorem mem_zipIdx_positions (w : List A) (p : Nat) : p ∈ w.zipIdx.map Prod.snd ↔ p < w.length := by
  rw [zipIdx_positions]
  simp [List.mem_range']

private theorem reindex_bit (w : List A) (vs : List Nat) (p : Nat) (lt : p < w.length) (o : Option Nat) :
    decide (o.bind (fun i => some (valueAt w vs i)) = some p) =
      decide (some ((o.map (valueAt w vs)).getD w.length) = some p) := by
  cases o with
  | none =>
    have ne : w.length ≠ p := by omega
    simp [ne]
  | some i => rfl

theorem atTracks_named (φ : Formula A) (w : List A) (vs is : List Nat) :
    (φ.atTracks is).holds (named w vs) ↔ φ.holds (named w (is.map (valueAt w vs))) := by
  simp only [Formula.atTracks, named, Formula.holds_rename_decorate]
  apply iff_of_eq
  apply congrArg (φ.holds)
  unfold decorate
  apply List.map_congr_left
  intro ap h
  have lt := (mem_zipIdx_positions w ap.2).mp (List.mem_map.mpr ⟨ap, h, rfl⟩)
  obtain ⟨a, p⟩ := ap
  simp only [Prod.mk.injEq, true_and]
  funext i
  simp only [show valueAt w (is.map (valueAt w vs)) i = ((is[i]?).map (valueAt w vs)).getD w.length by
    simp only [valueAt, List.getElem?_map]]
  exact reindex_bit w vs p lt is[i]?

theorem singleton_named (w : List A) (vs : List Nat) (i : Nat) :
    (Formula.singleton i).holds (named w vs) ↔ valueAt w vs i < w.length := by
  rw [named, Formula.holds_singleton_decorate _ (zipIdx_nodup w)]
  constructor
  · rintro ⟨p, hp, e⟩
    rw [Option.some.inj e]
    exact (mem_zipIdx_positions _ _).mp hp
  · intro h
    exact ⟨_, (mem_zipIdx_positions _ _).mpr h, rfl⟩

def Formula.existsPositions (n : Nat) (φ : Formula A) : Formula A :=
  match n with
  | 0 => φ
  | n + 1 => .existsPos (φ.existsPositions n)

private theorem split_last (xs : List X) (h : xs ≠ []) : ∃ front x, xs = front ++ [x] := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    cases xs with
    | nil => exact ⟨[], a, rfl⟩
    | cons b xs =>
      obtain ⟨front, x, e⟩ := ih (by simp)
      exact ⟨a :: front, x, congrArg (a :: ·) e⟩

theorem Formula.existsPositions_named (φ : Formula A) (w : List A) (n : Nat) (vs : List Nat) :
    (φ.existsPositions n).holds (named w vs) ↔
      ∃ xs : List Nat, xs.length = n ∧ (∀ x ∈ xs, x < w.length) ∧ φ.holds (named w (xs ++ vs)) := by
  induction n generalizing vs with
  | zero => simp [Formula.existsPositions]
  | succ n ih =>
    simp only [Formula.existsPositions]
    rw [show named w vs = decorate w.zipIdx (fun i => some (valueAt w vs i)) from rfl,
      Formula.holds_existsPos _ _ (zipIdx_nodup w)]
    have env (p : Nat) : decorate w.zipIdx (prepend p (fun i => some (valueAt w vs i))) =
        named w (p :: vs) := by
      congr 1
      funext i
      cases i <;> rfl
    constructor
    · rintro ⟨p, hp, h⟩
      rw [env, ih] at h
      obtain ⟨xs, len, valid, yes⟩ := h
      refine ⟨xs ++ [p], by simp [len], ?_, ?_⟩
      · intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact valid x hx
        · have e : x = p := by simpa using hx
          exact e ▸ (mem_zipIdx_positions w p).mp hp
      · simpa only [List.append_assoc, List.singleton_append] using yes
    · rintro ⟨ys, len, valid, yes⟩
      have ne : ys ≠ [] := by intro e; simp [e] at len
      obtain ⟨xs, p, rfl⟩ := split_last ys ne
      refine ⟨p, (mem_zipIdx_positions w p).mpr (valid p (by simp)), ?_⟩
      rw [env, ih]
      refine ⟨xs, by simpa using len, fun x hx => valid x (by simp [hx]), ?_⟩
      simpa only [List.append_assoc, List.singleton_append] using yes

theorem variable_append_left (w : List A) (xs ys : List Nat) {i : Nat} (h : i < xs.length) :
    valueAt w (xs ++ ys) i = valueAt w xs i := by
  simp [valueAt, List.getElem?_append_left, h]

theorem variable_append_right (w : List A) (xs ys : List Nat) (i : Nat) :
    valueAt w (xs ++ ys) (xs.length + i) = valueAt w ys i := by
  simp [valueAt, List.getElem?_append_right]

theorem map_variable_range (w : List A) (xs : List Nat) :
    (List.range' 0 xs.length).map (valueAt w xs) = xs := by
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_map]
  by_cases h : i < xs.length
  · have hi : i < (List.range' 0 xs.length).length := by simpa using h
    rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem h]
    simp [List.getElem_range', valueAt, List.getElem?_eq_getElem h]
  · have hi : (List.range' 0 xs.length).length ≤ i := by simp; omega
    rw [List.getElem?_eq_none hi, List.getElem?_eq_none (by omega)]
    rfl

theorem map_variable_first (w : List A) (xs vs : List Nat) :
    (List.range' 0 xs.length).map (valueAt w (xs ++ vs)) = xs := by
  calc
    _ = (List.range' 0 xs.length).map (valueAt w xs) := by
      apply List.map_congr_left
      intro i hi
      have lt : i < xs.length := by simpa [List.mem_range'] using hi
      exact variable_append_left w xs vs lt
    _ = xs := map_variable_range w xs

theorem idxOf_eq_of_get [BEq P] [LawfulBEq P] (ps : List P) (nd : ps.Nodup)
    (i : Nat) (hi : i < ps.length) : ps.idxOf ps[i] = i := by
  have lo : ps.idxOf ps[i] < ps.length := List.idxOf_lt_length_iff.mpr (List.getElem_mem hi)
  have e := List.getElem_idxOf lo
  have pair := List.pairwise_iff_getElem.mp nd
  rcases Nat.lt_trichotomy (ps.idxOf ps[i]) i with lt | eq | gt
  · exact False.elim (pair _ _ lo hi lt e)
  · exact eq
  · exact False.elim (pair _ _ hi lo gt e.symm)

private theorem indexed_position [BEq P] [LawfulBEq P] {ps : List (A × P)}
    (nd : (ps.map Prod.snd).Nodup) {a : A} {p : P} {i : Nat} (h : ((a, p), i) ∈ ps.zipIdx) :
    i < ps.length ∧ (ps.map Prod.snd).idxOf p = i := by
  have elem := List.mem_zipIdx_iff_getElem?.mp h
  obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.mp elem
  have lt' : i < (ps.map Prod.snd).length := by simpa using lt
  have atI : (ps.map Prod.snd)[i] = p := by simp [e]
  exact ⟨lt, atI ▸ idxOf_eq_of_get _ nd i lt'⟩

private theorem finite_index [BEq P] [LawfulBEq P] (ps : List P) (c p : P) (mem : p ∈ ps) :
    ps.idxOf c = ps.idxOf p ↔ c = p := by
  constructor
  · intro e
    have hp := List.idxOf_lt_length_iff.mpr mem
    have hc : ps.idxOf c < ps.length := e ▸ hp
    calc
      c = ps[ps.idxOf c] := (List.getElem_idxOf hc).symm
      _ = ps[ps.idxOf p] := by simp only [e]
      _ = p := List.getElem_idxOf hp
  · rintro rfl; rfl

theorem decorate_linear [DecidableEq P] [BEq P] [LawfulBEq P] (ps : List (A × P)) (cs : List P)
    (nd : (ps.map Prod.snd).Nodup) :
    decorate ps (fun i => cs[i]?) = named (ps.map Prod.fst) (cs.map (ps.map Prod.snd).idxOf) := by
  rw [named, ← List.map_zipIdx (f := Prod.fst)]
  simp only [decorate, List.map_map]
  have fst : ps.zipIdx.map Prod.fst = ps := by simp
  have lift_left (f : A × P → Letter A) : ps.map f = ps.zipIdx.map (f ∘ Prod.fst) := by
    rw [← List.map_map, fst]
  rw [lift_left]
  apply List.map_congr_left
  intro apm hm
  obtain ⟨⟨a, p⟩, j⟩ := apm
  obtain ⟨lt, e⟩ := indexed_position (ps := ps) nd hm
  have mem : p ∈ ps.map Prod.snd := by
    apply List.idxOf_lt_length_iff.mp
    simpa [e] using lt
  simp only [Function.comp_apply, Prod.map_apply, Prod.mk.injEq, true_and]
  funext i
  have test (u : Option P) : decide (u = some p) =
      decide ((u.map (ps.map Prod.snd).idxOf).getD ps.length = j) := by
    cases u with
    | none =>
      have ne : ps.length ≠ j := by omega
      simp [ne]
    | some c =>
      simp only [Option.some.injEq, Option.map_some, Option.getD_some]
      rw [← e]
      by_cases h : c = p
      · simp [h]
      · have ne : (ps.map Prod.snd).idxOf c ≠ (ps.map Prod.snd).idxOf p := fun q =>
          h ((finite_index _ _ _ mem).mp q)
        simp [h, ne]
  simpa only [valueAt, List.getElem?_map, List.length_map, Option.some.injEq, id_eq] using test cs[i]?

end PolyregularComparison.MSO
