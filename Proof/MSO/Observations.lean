import Proof.MSO.Queries

namespace PolyregularComparison.MSO

open Words

variable {A B : Type} {d t : Nat} {S : Spec A B d t} {w : List A} {ws : List (List A)}

def Node.boundTag (t : Nat) (s : Node) : Node := ⟨min s.tag (t + 1), s.coords⟩

theorem Output.nodeRank_boundTag (O : Output (S : Spec A B d t) w) (s : Node) :
    O.nodeRank (s.boundTag t) = O.nodeRank s := by
  classical
  by_cases le : s.tag ≤ t
  · obtain ⟨tag, coords⟩ := s
    have h : tag ≤ t + 1 := Nat.le_trans le (Nat.le_succ t)
    simp [Node.boundTag, Nat.min_eq_left h]
  · have hn : (s.boundTag t).tag = t + 1 := Nat.min_eq_right (by omega)
    have ho₀ : ¬s.isOrigin := fun h => le (by have := h.1; omega)
    have ho₁ : ¬(s.boundTag t).isOrigin := fun h => by have := h.1; omega
    have hm₀ : s ∉ O.nodes := fun h => le ((O.mem_iff s).mp h).1.2.1
    have hm₁ : s.boundTag t ∉ O.nodes := fun h => by
      have := ((O.mem_iff _).mp h).1.2.1
      omega
    simp [Output.nodeRank, ho₀, ho₁, hm₀, hm₁]

theorem Output.nodeLive_iff (O : Output S w) (s : Node) :
    O.nodeRank s ≠ none ↔ s.isOrigin ∨ S.selected w s := by
  classical
  rw [← O.mem_iff]
  change O.nodeRank s ≠ none ↔ s.isOrigin ∨ s ∈ O.nodes
  by_cases origin : s.isOrigin <;> by_cases mem : s ∈ O.nodes <;> simp [Output.nodeRank, origin, mem]

theorem Output.nodeLabel_iff (O : Output S w) (s : Node) (b : B) :
    look O.word ((O.nodeRank s).getD 0) = some b ↔ S.selected w s ∧ S.hasLabel w s b := by
  by_cases h : s ∈ O.nodes
  · rw [O.nodeRank_of_mem h, ← O.mem_iff]
    change (O.word[O.nodes.idxOf s]? = some b) ↔ s ∈ O.nodes ∧ S.hasLabel w s b
    simp only [h, true_and]
    exact (O.labeled s b h).symm
  · rw [O.nodeRank_of_not_mem h, ← O.mem_iff]
    change (none = some b) ↔ s ∈ O.nodes ∧ S.hasLabel w s b
    simp [h]

theorem Output.positiveRank (O : Output S w) (s : Node) (i : Nat) :
    O.nodeRank s = some (i + 1) ↔ s ∈ O.nodes ∧ O.nodes.idxOf s = i := by
  classical
  by_cases mem : s ∈ O.nodes
  · simp [O.nodeRank_of_mem mem, mem]
  · by_cases orig : s.isOrigin <;> simp [Output.nodeRank, orig, mem]

theorem Output.nodeRank_exists (O : Output S w) (i : Nat) (hi : i ≤ O.nodes.length) :
    ∃ s, O.nodeRank s = some i := by
  cases i with
  | zero => exact ⟨⟨0, []⟩, (O.nodeRank_zero _).mpr ⟨rfl, rfl⟩⟩
  | succ i =>
    have lt : i < O.nodes.length := by omega
    exact ⟨O.nodes[i], (O.positiveRank _ i).mpr
      ⟨List.getElem_mem lt, idxOf_eq_of_get O.nodes O.distinct i lt⟩⟩

theorem Output.ltNode_iff (O : Output S w) (s p : Node) :
    S.ltNode w s p ↔ ∃ i j, O.nodeRank s = some i ∧ O.nodeRank p = some j ∧ i < j := by
  simp only [Spec.ltNode, ← O.mem_iff]
  constructor
  · rintro ⟨hp, orig | ⟨hs, order⟩⟩
    · exact ⟨0, O.nodes.idxOf p + 1, (O.nodeRank_zero s).mpr orig, O.nodeRank_of_mem hp, by omega⟩
    · have lt : O.nodes.idxOf s < O.nodes.idxOf p := (O.ordered s p hs hp).mp order
      exact ⟨O.nodes.idxOf s + 1, O.nodes.idxOf p + 1, O.nodeRank_of_mem hs, O.nodeRank_of_mem hp, by omega⟩
  · rintro ⟨i, j, hs, hp, lt⟩
    cases j with
    | zero => omega
    | succ j =>
      have ⟨mp, jp⟩ := (O.positiveRank p j).mp hp
      refine ⟨mp, ?_⟩
      cases i with
      | zero => exact Or.inl ((O.nodeRank_zero s).mp hs)
      | succ i =>
        have ⟨ms, is⟩ := (O.positiveRank s i).mp hs
        refine Or.inr ⟨ms, (O.ordered s p ms mp).mpr ?_⟩
        change O.nodes.idxOf s < O.nodes.idxOf p
        omega

theorem Output.prevNode_iff (O : Output S w) (s p : Node) :
    S.prevNode w s p ↔ O.nodeRank p = some ((O.nodeRank s).getD 0 - 1) := by
  by_cases ms : s ∈ O.nodes
  · have sel := (O.mem_iff _).mp ms
    have rs := O.nodeRank_of_mem ms
    rw [Spec.prevNode, rs]
    simp only [sel, not_true_eq_false, false_and, false_or, Option.getD_some, Nat.add_sub_cancel]
    constructor
    · rintro ⟨lt, no⟩
      obtain ⟨i, j, rp, sj, ij⟩ := (O.ltNode_iff p s).mp lt
      rw [rs, Option.some.injEq] at sj
      have ij' : i ≤ O.nodes.idxOf s := by omega
      by_cases e : i = O.nodes.idxOf s
      · simpa [e] using rp
      · have idx := List.idxOf_lt_length_iff.mpr ms
        obtain ⟨u, ru⟩ := O.nodeRank_exists (i + 1) (by omega)
        exact (no ⟨u, (O.ltNode_iff p u).mpr ⟨i, i + 1, rp, ru, by omega⟩,
          (O.ltNode_iff u s).mpr ⟨i + 1, O.nodes.idxOf s + 1, ru, rs, by omega⟩⟩).elim
    · intro rp
      refine ⟨(O.ltNode_iff p s).mpr ⟨_, _, rp, rs, by omega⟩, ?_⟩
      rintro ⟨u, pu, us⟩
      obtain ⟨i, j, pi, uj, ij⟩ := (O.ltNode_iff p u).mp pu
      obtain ⟨k, l, uk, sl, kl⟩ := (O.ltNode_iff u s).mp us
      have a := Option.some.inj (pi.symm.trans rp)
      have b := Option.some.inj (uj.symm.trans uk)
      have c := Option.some.inj (sl.symm.trans rs)
      omega
  · have no : ¬S.selected w s := fun h => ms ((O.mem_iff _).mpr h)
    have nl : ¬S.ltNode w p s := fun h => no h.1
    rw [O.nodeRank_of_not_mem ms]
    simp [Spec.prevNode, no, nl, O.nodeRank_zero]

theorem Output.view_less (O : Output S ws.flatten) (s p : Slot d) :
    (O.view (ws := ws)).less s p ↔ S.ltNode ws.flatten (linearNode ws p) (linearNode ws s) := by
  rw [O.ltNode_iff]
  change (O.nodeRank (linearNode ws p) ≠ none ∧ (O.nodeRank (linearNode ws p)).getD 0 <
    (O.nodeRank (linearNode ws s)).getD 0) ↔ _
  cases O.nodeRank (linearNode ws p) <;> cases O.nodeRank (linearNode ws s) <;> simp

end PolyregularComparison.MSO
