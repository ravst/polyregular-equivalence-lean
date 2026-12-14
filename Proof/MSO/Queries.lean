import Proof.MSO.Rank

namespace PolyregularComparison.MSO

open Words

structure Part where
  tag : Nat
  tracks : List Nat

def Part.node (p : Part) (w : List A) (vs : List Nat) : Node :=
  ⟨p.tag, p.tracks.map (valueAt w vs)⟩

def Part.shift (n : Nat) (p : Part) : Part := ⟨p.tag, p.tracks.map (n + ·)⟩

@[simp] theorem Part.node_shift (p : Part) (w : List A) (xs vs : List Nat) :
    (p.shift xs.length).node w (xs ++ vs) = p.node w vs := by
  simp [Part.shift, Part.node, variable_append_right]

def Part.orig (p : Part) : Formula A :=
  if p.tag = 0 ∧ p.tracks = [] then .truth else .falsity

@[simp] theorem Part.holds_orig (p : Part) (w : List A) (vs : List Nat) :
    p.orig.holds (named w vs) ↔ (p.node w vs).isOrigin := by
  by_cases h : p.tag = 0 ∧ p.tracks = [] <;> simp [Part.orig, Part.node, Node.isOrigin, Formula.holds, h]

def Spec.pick (S : Spec A B d t) (p : Part) : Formula A :=
  if 0 < p.tag ∧ p.tag ≤ t ∧ p.tracks.length = S.arity p.tag then
    .and (.all (p.tracks.map Formula.singleton)) ((S.domain p.tag).atTracks p.tracks)
  else .falsity

@[simp] theorem Spec.holds_pick (S : Spec A B d t) (p : Part) (w : List A) (vs : List Nat) :
    (S.pick p).holds (named w vs) ↔ S.selected w (p.node w vs) := by
  have guard : (.all (p.tracks.map Formula.singleton) : Formula A).holds (named w vs) ↔
      ∀ i ∈ p.tracks, valueAt w vs i < w.length := by
    simp only [Formula.holds_all, List.mem_map, forall_exists_index, and_imp]
    constructor
    · intro h i hi
      exact (singleton_named _ _ _).mp (h _ i hi rfl)
    · intro h _ i hi e
      exact e ▸ (singleton_named _ _ _).mpr (h i hi)
  unfold Spec.pick
  by_cases h : 0 < p.tag ∧ p.tag ≤ t ∧ p.tracks.length = S.arity p.tag
  · rw [ite_eq_left h]
    change ((.all _ : Formula A).holds _ ∧ ((S.domain p.tag).atTracks p.tracks).holds _) ↔ _
    rw [guard, atTracks_named]
    simp only [Spec.selected, Spec.valid, Part.node, List.length_map, h.1, h.2.1, h.2.2, true_and,
      evalTuple, List.mem_map, forall_exists_index, and_imp]
    constructor
    · rintro ⟨valid, dom⟩
      exact ⟨fun _ i hi e => e ▸ valid i hi, dom⟩
    · rintro ⟨valid, dom⟩
      exact ⟨fun i hi => valid _ i hi rfl, dom⟩
  · rw [ite_eq_right h]
    constructor
    · exact False.elim
    · rintro ⟨⟨a, b, len, _⟩, _⟩
      exact h ⟨a, b, by simpa [Part.node] using len⟩

def Spec.labelTest (S : Spec A B d t) (p : Part) (b : B) : Formula A :=
  .and (S.pick p) ((S.label p.tag b).atTracks p.tracks)

@[simp] theorem Spec.holds_labelTest (S : Spec A B d t) (p : Part) (w : List A) (vs : List Nat) (b : B) :
    (S.labelTest p b).holds (named w vs) ↔ S.selected w (p.node w vs) ∧ S.hasLabel w (p.node w vs) b := by
  simp [Spec.labelTest, Formula.holds, atTracks_named, Spec.hasLabel, evalTuple, Part.node]

def Spec.ltTest (S : Spec A B d t) (p q : Part) : Formula A :=
  .and (S.pick q) (.or p.orig (.and (S.pick p) ((S.order p.tag q.tag).atTracks (p.tracks ++ q.tracks))))

def Spec.ltNode (S : Spec A B d t) (w : List A) (p q : Node) : Prop :=
  S.selected w q ∧ (p.isOrigin ∨ S.selected w p ∧ S.before w p q)

theorem holds_or (p q : Formula A) (w : List (Letter A)) :
    (p.or q).holds w ↔ p.holds w ∨ q.holds w := by
  classical
  change (¬(¬p.holds w ∧ ¬q.holds w)) ↔ _
  by_cases h : p.holds w <;> simp [h]

@[simp] theorem Spec.holds_ltTest (S : Spec A B d t) (p q : Part) (w : List A) (vs : List Nat) :
    (S.ltTest p q).holds (named w vs) ↔ S.ltNode w (p.node w vs) (q.node w vs) := by
  change ((S.pick q).holds _ ∧ (p.orig.or _).holds _) ↔ _
  rw [holds_or]
  change ((S.pick q).holds _ ∧ (p.orig.holds _ ∨ (S.pick p).holds _ ∧
    ((S.order p.tag q.tag).atTracks (p.tracks ++ q.tracks)).holds _)) ↔ _
  simp only [Spec.holds_pick, Part.holds_orig, atTracks_named, List.map_append]
  rfl

private def boundPart (tag n : Nat) : Part := ⟨tag, List.range' 0 n⟩

private theorem boundPart_node (tag : Nat) (w : List A) (xs vs : List Nat) :
    (boundPart tag xs.length).node w (xs ++ vs) = ⟨tag, xs⟩ := by
  simp [boundPart, Part.node, map_variable_first]

def Spec.betweenTest (S : Spec A B d t) (p q : Part) : Formula A :=
  .any ((List.range' 1 t).map fun i =>
    let n := S.arity i
    (Formula.and (S.ltTest (p.shift n) (boundPart i n)) (S.ltTest (boundPart i n) (q.shift n))).existsPositions n)

theorem Spec.holds_betweenTest (S : Spec A B d t) (p q : Part) (w : List A) (vs : List Nat) :
    (S.betweenTest p q).holds (named w vs) ↔
      ∃ s, S.ltNode w (p.node w vs) s ∧ S.ltNode w s (q.node w vs) := by
  simp only [Spec.betweenTest, Formula.holds_any, List.mem_map]
  constructor
  · rintro ⟨_, ⟨i, _, rfl⟩, h⟩
    obtain ⟨xs, len, _, h⟩ := (Formula.existsPositions_named _ _ _ _).mp h
    rw [← len] at h
    simp only [Formula.holds, Spec.holds_ltTest, Part.node_shift, boundPart_node] at h
    exact ⟨⟨i, xs⟩, h⟩
  · rintro ⟨s, a, b⟩
    have v := a.1.1
    refine ⟨_, ⟨s.tag, ?_, rfl⟩, (Formula.existsPositions_named _ _ _ _).mpr ⟨s.coords, v.2.2.1, v.2.2.2, ?_⟩⟩
    · rw [List.mem_range'_1]
      exact ⟨v.1, by have := v.2.1; omega⟩
    · rw [← v.2.2.1]
      simp only [Formula.holds, Spec.holds_ltTest, Part.node_shift, boundPart_node]
      exact ⟨a, b⟩

def Spec.prevTest (S : Spec A B d t) (s p : Part) : Formula A :=
  .or (.and (.not (S.pick s)) p.orig) (.and (S.ltTest p s) (.not (S.betweenTest p s)))

def Spec.prevNode (S : Spec A B d t) (w : List A) (s p : Node) : Prop :=
  (¬S.selected w s ∧ p.isOrigin) ∨
    (S.ltNode w p s ∧ ¬∃ u, S.ltNode w p u ∧ S.ltNode w u s)

theorem Spec.holds_prevTest (S : Spec A B d t) (s p : Part) (w : List A) (vs : List Nat) :
    (S.prevTest s p).holds (named w vs) ↔ S.prevNode w (s.node w vs) (p.node w vs) := by
  rw [Spec.prevTest, holds_or]
  simp only [Formula.holds, Spec.holds_pick, Part.holds_orig, Spec.holds_ltTest,
    Spec.holds_betweenTest, Spec.prevNode]

end PolyregularComparison.MSO
