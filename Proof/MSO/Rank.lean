import Proof.MSO.Words

namespace PolyregularComparison.MSO

open Words

structure Node where
  tag : Nat
  coords : List Nat
  deriving DecidableEq

def Node.isOrigin (n : Node) : Prop := n.tag = 0 ∧ n.coords = []

/-- Normal word-to-word MSO syntax. Positive tags denote output positions.
Unused free tracks are interpreted as empty sets. -/
structure Spec (A B : Type) (d t : Nat) where
  arity : Nat → Nat
  arity_le : ∀ n, 0 < n → n ≤ t → arity n ≤ d
  domain : Nat → Formula A
  order : Nat → Nat → Formula A
  label : Nat → B → Formula A

def Spec.valid (S : Spec A B d t) (w : List A) (s : Node) : Prop :=
  0 < s.tag ∧ s.tag ≤ t ∧ s.coords.length = S.arity s.tag ∧ ∀ i ∈ s.coords, i < w.length

def evalTuple (φ : Formula A) (w : List A) (cs : List Nat) : Prop :=
  φ.holds (named w cs)

def Spec.selected (S : Spec A B d t) (w : List A) (s : Node) : Prop :=
  S.valid w s ∧ evalTuple (S.domain s.tag) w s.coords

def Spec.before (S : Spec A B d t) (w : List A) (s u : Node) : Prop :=
  evalTuple (S.order s.tag u.tag) w (s.coords ++ u.coords)

def Spec.hasLabel (S : Spec A B d t) (w : List A) (s : Node) (b : B) : Prop :=
  evalTuple (S.label s.tag b) w s.coords

/-- The ordinary semantics: enumerate the selected tuples in their interpreted
order and put the interpreted letter on each tuple. -/
structure Output (S : Spec A B d t) (w : List A) where
  entries : List (Node × B)
  distinct : (entries.map Prod.fst).Nodup
  mem_iff : ∀ s, s ∈ entries.map Prod.fst ↔ S.selected w s
  ordered : ∀ s u, s ∈ entries.map Prod.fst → u ∈ entries.map Prod.fst →
    (S.before w s u ↔ (entries.map Prod.fst).idxOf s < (entries.map Prod.fst).idxOf u)
  labeled : ∀ s b, s ∈ entries.map Prod.fst →
    (S.hasLabel w s b ↔ (entries.map Prod.snd)[(entries.map Prod.fst).idxOf s]? = some b)

variable {A B : Type} {d t : Nat} {S : Spec A B d t} {w : List A} {ws : List (List A)}

def Output.nodes (O : Output S w) : List Node := O.entries.map Prod.fst

def Output.word (O : Output S w) : List B := O.entries.map Prod.snd

@[simp] theorem Output.length_nodes (O : Output S w) : O.nodes.length = O.word.length := by
  simp [Output.nodes, Output.word]

def blockPositions (ws : List (List A)) : List Address := (addresses 0 ws).map Prod.snd

@[simp] theorem blockPositions_length (ws : List (List A)) :
    (blockPositions ws).length = ws.flatten.length := by
  simpa only [List.length_map, blockPositions] using congrArg List.length (addresses_letters 0 ws)

def linearNode (ws : List (List A)) (s : Slot d) : Node :=
  ⟨s.tag, s.coords.map (blockPositions ws).idxOf⟩

def origin (d : Nat) : Slot d := ⟨0, [], Nat.zero_le _⟩

theorem linearNode_valid (S : Spec A B d t) (ws : List (List A)) (s : Slot d) :
    S.valid ws.flatten (linearNode ws s) ↔
      0 < s.tag ∧ s.tag ≤ t ∧ s.coords.length = S.arity s.tag ∧ ∀ c ∈ s.coords, c ∈ blockPositions ws := by
  simp only [Spec.valid, linearNode, List.length_map, List.mem_map, forall_exists_index, and_imp]
  rw [← blockPositions_length ws]
  constructor
  · rintro ⟨ha, hb, hc, h⟩
    exact ⟨ha, hb, hc, fun c hc => List.idxOf_lt_length_iff.mp (h _ c hc rfl)⟩
  · rintro ⟨ha, hb, hc, h⟩
    exact ⟨ha, hb, hc, fun _ c hc eq => eq ▸ List.idxOf_lt_length_iff.mpr (h c hc)⟩

private theorem map_id_inj_on [BEq P] [LawfulBEq P] (ps xs ys : List P)
    (hx : ∀ x ∈ xs, x ∈ ps) (hy : ∀ y ∈ ys, y ∈ ps)
    (eq : xs.map ps.idxOf = ys.map ps.idxOf) : xs = ys := by
  induction xs generalizing ys with
  | nil => simpa using eq.symm
  | cons x xs ih =>
    cases ys with
    | nil => simp at eq
    | cons y ys =>
      have e := List.cons.inj eq
      have hx' := List.idxOf_lt_length_iff.mpr (hx x List.mem_cons_self)
      have hy' := List.idxOf_lt_length_iff.mpr (hy y List.mem_cons_self)
      have ix := List.getElem_idxOf hx'
      have iy := List.getElem_idxOf hy'
      have xy : x = y := by
        calc
          x = ps[ps.idxOf x] := ix.symm
          _ = ps[ps.idxOf y] := by simp only [e.1]
          _ = y := iy
      rw [xy, ih ys (fun z hz => hx z (List.mem_cons_of_mem _ hz))
        (fun z hz => hy z (List.mem_cons_of_mem _ hz)) e.2]

noncomputable def Output.nodeRank (O : Output S w) (s : Node) : Option Nat := by
  classical
  exact if s.isOrigin then some 0 else if s ∈ O.nodes then some (O.nodes.idxOf s + 1) else none

noncomputable def Output.rank (O : Output S ws.flatten) (s : Slot d) : Option Nat :=
  O.nodeRank (linearNode ws s)

theorem isOrigin_linear (ws : List (List A)) (s : Slot d) :
    (linearNode ws s).isOrigin ↔ s = origin d := by
  cases s with
  | mk tag coords arity =>
    constructor
    · intro h
      change tag = 0 ∧ coords.map _ = [] at h
      obtain ⟨rfl, e⟩ := h
      have h : coords = [] := by simpa using e
      subst coords
      rfl
    · intro e
      rw [e]
      exact ⟨rfl, rfl⟩

theorem Output.origin_not_mem (O : Output S w) {s : Node} (h : s.isOrigin) : s ∉ O.nodes := by
  intro mem
  have pos := ((O.mem_iff s).mp mem).1.1
  have zero := h.1
  omega

theorem Output.nodeRank_zero (O : Output S w) (s : Node) : O.nodeRank s = some 0 ↔ s.isOrigin := by
  classical
  by_cases h : s.isOrigin
  · simp [Output.nodeRank, h]
  · by_cases mem : s ∈ O.nodes <;> simp [Output.nodeRank, h, mem]

theorem Output.nodeRank_of_mem (O : Output S w) {s : Node} (mem : s ∈ O.nodes) :
    O.nodeRank s = some (O.nodes.idxOf s + 1) := by
  classical
  have h : ¬s.isOrigin := fun ho => O.origin_not_mem ho mem
  simp [Output.nodeRank, h, mem]

theorem Output.nodeRank_of_not_mem (O : Output S w) {s : Node} (mem : s ∉ O.nodes) :
    (O.nodeRank s).getD 0 = 0 := by
  classical
  by_cases o : s.isOrigin <;> simp [Output.nodeRank, mem, o]

private theorem rank_zero (O : Output S ws.flatten) (s : Slot d) :
    O.rank s = some 0 ↔ s = origin d := by
  rw [Output.rank, Output.nodeRank_zero, isOrigin_linear]

private theorem rank_succ (O : Output S ws.flatten) (s : Slot d) (i : Nat) :
    O.rank s = some (i + 1) ↔ O.nodes[i]? = some (linearNode ws s) := by
  classical
  unfold Output.rank
  by_cases mem : linearNode ws s ∈ O.nodes
  · rw [O.nodeRank_of_mem mem]
    simp only [Option.some.injEq, Nat.add_right_cancel_iff]
    constructor
    · intro e
      have lt := List.idxOf_lt_length_iff.mpr mem
      rw [← e, List.getElem?_eq_getElem lt, List.getElem_idxOf lt]
    · intro e
      obtain ⟨lt, h⟩ := List.getElem?_eq_some_iff.mp e
      have nd : O.nodes.Nodup := O.distinct
      simpa only [h] using idxOf_eq_of_get O.nodes nd i lt
  · have no : O.nodes[i]? ≠ some (linearNode ws s) := fun h => mem (List.mem_of_getElem? h)
    by_cases o : (linearNode ws s).isOrigin <;> simp [Output.nodeRank, o, mem, no]

private theorem rank_valid (O : Output S ws.flatten) (s : Slot d) (k : Nat)
    (h : O.rank s = some k) : k ≤ O.word.length := by
  cases k with
  | zero => omega
  | succ i =>
    obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp ((rank_succ O s i).mp h)
    rw [← O.length_nodes]
    omega

private def blockNode (ws : List (List A)) (n : Node) (h : n.coords.length ≤ d) : Slot d :=
  ⟨n.tag, n.coords.map (fun i => (blockPositions ws)[i]?.getD (0, 0)), by simpa using h⟩

private theorem linear_block (ws : List (List A)) (n : Node) (h : n.coords.length ≤ d)
    (valid : ∀ i ∈ n.coords, i < ws.flatten.length) : linearNode ws (blockNode ws n h) = n := by
  have size := blockPositions_length ws
  have nd : (blockPositions ws).Nodup := addresses_nodup 0 ws
  have coords : ((n.coords.map fun i => (blockPositions ws)[i]?.getD (0, 0)).map
      (blockPositions ws).idxOf) = n.coords := by
    rw [List.map_map]
    apply Eq.trans _ (List.map_id n.coords)
    apply List.map_congr_left
    intro i hi
    have lt : i < (blockPositions ws).length := by rw [size]; exact valid i hi
    simp only [Function.comp_apply, List.getElem?_eq_getElem lt, Option.getD_some, id_eq]
    exact idxOf_eq_of_get _ nd _ lt
  cases n
  change Node.mk _ _ = Node.mk _ _
  congr

private theorem slot_ext {s u : Slot d} (h : s.tag = u.tag) (e : s.coords = u.coords) : s = u := by
  cases s
  cases u
  congr

private theorem rank_exact (O : Output S ws.flatten) (k : Nat) (hk : k ≤ O.word.length) :
    ∃ s, O.rank s = some k ∧ ∀ u, O.rank u = some k → u = s := by
  cases k with
  | zero => exact ⟨origin d, (rank_zero O _).mpr rfl, fun u hu => (rank_zero O u).mp hu⟩
  | succ i =>
    have lt : i < O.nodes.length := by rw [O.length_nodes]; omega
    let n := O.nodes[i]
    have hits : O.nodes[i]? = some n := List.getElem?_eq_getElem lt
    have valid := ((O.mem_iff n).mp (List.getElem_mem lt)).1
    have h : n.coords.length ≤ d := by rw [valid.2.2.1]; exact S.arity_le n.tag valid.1 valid.2.1
    let s : Slot d := blockNode ws n h
    have decoded : linearNode ws s = n := linear_block ws n h valid.2.2.2
    refine ⟨s, (rank_succ O s i).mpr (by rw [decoded]; exact hits), ?_⟩
    intro u hu
    have eu : linearNode ws u = n := Option.some.inj (((rank_succ O u i).mp hu).symm.trans hits)
    have uv : S.valid ws.flatten (linearNode ws u) := by rw [eu]; exact valid
    have sv : S.valid ws.flatten (linearNode ws s) := by rw [decoded]; exact valid
    have ce := congrArg Node.coords (eu.trans decoded.symm)
    have eq := map_id_inj_on (blockPositions ws) u.coords s.coords
      ((linearNode_valid S ws u).mp uv).2.2.2 ((linearNode_valid S ws s).mp sv).2.2.2 ce
    have et := congrArg Node.tag (eu.trans decoded.symm)
    exact slot_ext et eq

noncomputable def Output.view (O : Output S ws.flatten) : View B d where
  word := O.word
  rank := O.rank
  valid := rank_valid O
  exact_pos := rank_exact O

theorem Output.live_iff (O : Output S ws.flatten) (s : Slot d) :
    O.view.live s ↔ s = origin d ∨ linearNode ws s ∈ O.nodes := by
  classical
  change O.nodeRank (linearNode ws s) ≠ none ↔ _
  rw [← isOrigin_linear ws s]
  by_cases h : (linearNode ws s).isOrigin <;> by_cases mem : linearNode ws s ∈ O.nodes <;>
    simp [Output.nodeRank, h, mem]

end PolyregularComparison.MSO
