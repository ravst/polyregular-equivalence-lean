import Proof.MSO.Observations

namespace PolyregularComparison.MSO

open Words

private abbrev Shape (d t : Nat) := Fin (t + 2) × Fin (d + 1)

private inductive Query (d t : Nat) where
  | one (s : Shape d t)
  | two (s p : Shape d t)

private def shapes (d t : Nat) : List (Shape d t) :=
  (List.ofFn (fun x : Fin (t + 2) => x)).flatMap fun x =>
    (List.ofFn (fun n : Fin (d + 1) => n)).map fun n => (x, n)

private theorem mem_shapes (s : Shape d t) : s ∈ shapes d t := by
  exact List.mem_flatMap.mpr ⟨s.1, List.mem_ofFn.mpr ⟨s.1, rfl⟩,
    List.mem_map.mpr ⟨s.2, List.mem_ofFn.mpr ⟨s.2, rfl⟩, rfl⟩⟩

private def queries (d t : Nat) : List (Query d t) :=
  (shapes d t).map Query.one ++ (shapes d t).flatMap fun x => (shapes d t).map (Query.two x)

private theorem mem_queries (q : Query d t) : q ∈ queries d t := by
  cases q with
  | one s => exact List.mem_append_left _ (List.mem_map.mpr ⟨s, mem_shapes s, rfl⟩)
  | two s p =>
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨s, mem_shapes s, List.mem_map.mpr ⟨p, mem_shapes p, rfl⟩⟩)

private def shape (d t tag arity : Nat) : Shape d t :=
  (⟨min tag (t + 1), by omega⟩, ⟨min arity d, by omega⟩)

private def query (d t : Nat) : List Nat → Query d t
  | [tag, arity] => .one (shape d t tag arity)
  | [tag, arity, tag', arity'] => .two (shape d t tag arity) (shape d t tag' arity')
  | _ => .one (shape d t 0 0)

private def part (s : Shape d t) : Part := ⟨s.1.val, List.range' 0 s.2.val⟩

private theorem part_node_first (w : List A) (tag : Nat) (xs vs : List Nat) (h : xs.length ≤ d) :
    (part (shape d t tag xs.length)).node w (xs ++ vs) = (Node.mk tag xs).boundTag t := by
  simp [part, shape, Part.node, Node.boundTag, Nat.min_eq_left h, map_variable_first]

private theorem part_node (w : List A) (tag : Nat) (xs : List Nat) (h : xs.length ≤ d) :
    (part (shape d t tag xs.length)).node w xs = (Node.mk tag xs).boundTag t := by
  simpa using part_node_first (t := t) w tag xs [] h

private def labelMachine [DecidableEq A] (tests : List (B × Formula A)) :
    Machine (Letter A) (Option B) :=
  match tests with
  | [] => .constant none
  | (b, φ) :: tests =>
    (φ.compile.zip (labelMachine tests)).map fun p => if p.1 then some b else p.2

private theorem labelMachine_sound [DecidableEq A] (tests : List (B × Formula A))
    (w : List (Letter A)) (b : B) (h : (labelMachine tests).run w = some b) :
    ∃ φ, (b, φ) ∈ tests ∧ φ.holds w := by
  induction tests with
  | nil => cases h
  | cons test tests ih =>
    obtain ⟨c, φ⟩ := test
    by_cases hφ : φ.compile.run w = true
    · have eq : c = b := by simpa [labelMachine, hφ] using h
      subst c
      exact ⟨φ, List.mem_cons_self, (φ.compile_correct _).mp hφ⟩
    · obtain ⟨ψ, hp, yes⟩ := ih (by simpa [labelMachine, hφ] using h)
      exact ⟨ψ, List.mem_cons_of_mem _ hp, yes⟩

private theorem labelMachine_complete [DecidableEq A] (tests : List (B × Formula A))
    (w : List (Letter A)) (b : B) (φ : Formula A) (mem : (b, φ) ∈ tests) (h : φ.holds w)
    (unique : ∀ c ψ, (c, ψ) ∈ tests → ψ.holds w → c = b) : (labelMachine tests).run w = some b := by
  induction tests with
  | nil => simp at mem
  | cons test tests ih =>
    obtain ⟨c, ψ⟩ := test
    by_cases hp : ψ.compile.run w = true
    · have eq := unique c ψ List.mem_cons_self ((ψ.compile_correct _).mp hp)
      simp [labelMachine, hp, eq]
    · have mem' : (b, φ) ∈ tests := by
        rcases List.mem_cons.mp mem with e | e
        · cases e
          exact (hp ((φ.compile_correct _).mpr h)).elim
        · exact e
      simpa [labelMachine, hp] using ih mem' (fun c ψ hc => unique c ψ (List.mem_cons_of_mem _ hc))

private def Spec.monitor [DecidableEq A] (S : Spec A B d t) (alphabet : List B) :
    Query d t → Machine (Letter A) (Answer B)
  | .one s =>
    let p := part s
    (((p.orig.or (S.pick p)).compile).zip
      (labelMachine (alphabet.map fun b => (b, S.labelTest p b)))).map fun out =>
      (out.1 = true, out.2, False)
  | .two s p =>
    let a := part s
    let b := (part p).shift s.2.val
    ((S.prevTest a b).compile.zip (S.ltTest b a).compile).map fun out =>
      (out.1 = true, none, out.2 = true)

private theorem labelMachine_count [DecidableEq A] (tests : List (B × Formula A)) :
    (labelMachine tests).states.all.length = (tests.map fun test => test.2.stateCount).prod := by
  induction tests with
  | nil => rfl
  | cons test tests ih =>
    obtain ⟨b, φ⟩ := test
    change (φ.compile.zip (labelMachine tests)).states.all.length = _
    simp [ih]

private def Spec.monitorCount (S : Spec A B d t) (alphabet : List B) : Query d t → Nat
  | .one s =>
    let p := part s
    (p.orig.or (S.pick p)).stateCount * (alphabet.map fun b => (S.labelTest p b).stateCount).prod
  | .two s p =>
    let a := part s
    let b := (part p).shift s.2.val
    (S.prevTest a b).stateCount * (S.ltTest b a).stateCount

private theorem Spec.monitor_count [DecidableEq A] (S : Spec A B d t) (alphabet : List B)
    (q : Query d t) : (S.monitor alphabet q).states.all.length = S.monitorCount alphabet q := by
  cases q <;> simp [Spec.monitor, Spec.monitorCount, Machine.map, labelMachine_count,
    List.map_map, Function.comp_def]

/-- The exact Taelin reader count, computed without evaluating any MSO formula. -/
def Spec.readerCount (S : Spec A B d t) (alphabet : List B) : Nat :=
  ((queries d t).map (S.monitorCount alphabet)).sum

private theorem option_ext {x y : Option B} (h : ∀ b, x = some b ↔ y = some b) : x = y := by
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some b => exact (h b).mpr rfl
  | some b => exact ((h b).mp rfl).symm

private theorem read_labels [DecidableEq A] (O : Output (S : Spec A B d t) w) (alphabet : List B)
    (all : ∀ b, b ∈ alphabet) (p : Part) (vs : List Nat) :
    (labelMachine (alphabet.map fun b => (b, S.labelTest p b))).run (named w vs) =
      look O.word ((O.nodeRank (p.node w vs)).getD 0) := by
  apply option_ext
  intro b
  rw [O.nodeLabel_iff]
  constructor
  · intro h
    obtain ⟨φ, mem, yes⟩ := labelMachine_sound _ _ _ h
    obtain ⟨c, _, eq⟩ := List.mem_map.mp mem
    cases eq
    exact (S.holds_labelTest p w vs b).mp yes
  · intro h
    have mem : (b, S.labelTest p b) ∈ alphabet.map (fun c => (c, S.labelTest p c)) :=
      List.mem_map.mpr ⟨b, all b, rfl⟩
    apply labelMachine_complete _ _ _ (S.labelTest p b) mem
      ((S.holds_labelTest p w vs b).mpr h)
    intro c ψ mem yes
    obtain ⟨a, _, eq⟩ := List.mem_map.mp mem
    cases eq
    have hc := (O.nodeLabel_iff (p.node w vs) c).mpr ((S.holds_labelTest p w vs c).mp yes)
    have hb := (O.nodeLabel_iff (p.node w vs) b).mpr h
    exact Option.some.inj (hc.symm.trans hb)

private theorem monitor_one [DecidableEq A] (O : Output (S : Spec A B d t) w) (alphabet : List B)
    (all : ∀ b, b ∈ alphabet) (s : Shape d t) (vs : List Nat) :
    (S.monitor alphabet (.one s)).run (named w vs) =
      (O.nodeRank ((part s).node w vs) ≠ none, look O.word ((O.nodeRank ((part s).node w vs)).getD 0), False) := by
  simp only [Spec.monitor, Machine.run_map, Machine.run_zip, read_labels O alphabet all]
  apply Prod.ext
  · apply propext
    change (((part s).orig.or (S.pick (part s))).compile.run (named w vs) = true) ↔ _
    rw [Formula.compile_correct, holds_or, Part.holds_orig, Spec.holds_pick, O.nodeLive_iff]
  · rfl

private theorem monitor_two [DecidableEq A] (S : Spec A B d t) (w : List A) (alphabet : List B)
    (s p : Shape d t) (vs : List Nat) :
    (S.monitor alphabet (.two s p)).run (named w vs) =
      (S.prevNode w ((part s).node w vs) (((part p).shift s.2.val).node w vs), none,
        S.ltNode w (((part p).shift s.2.val).node w vs) ((part s).node w vs)) := by
  simp only [Spec.monitor, Machine.run_map, Machine.run_zip]
  apply Prod.ext
  · exact propext (((S.prevTest _ _).compile_correct _).trans (S.holds_prevTest _ _ _ _))
  · apply Prod.ext
    · rfl
    · exact propext (((S.ltTest _ _).compile_correct _).trans (S.holds_ltTest _ _ _ _))

/-- Turn the formulas of a word interpretation and its ordinary semantics into
Taelin's marked-tuple interpretation. The reader works for every block split. -/
noncomputable def Spec.toWords [DecidableEq A] (S : Spec A B d t) (sem : ∀ w, Output S w)
    (alphabet : List B) (all : ∀ b, b ∈ alphabet) : Words.Interpretation A B d where
  run w := (sem w).word
  view ws := (sem ws.flatten).view
  word _ := rfl
  reader := reader (S.monitor alphabet) (queries d t) mem_queries (query d t)
  marked ws q := by
    rw [reader_read, decorate_linear _ _ (addresses_nodup 0 ws), addresses_letters]
    cases q with
    | one s =>
      simp only [Test.tags, Test.coords, query]
      rw [monitor_one (sem ws.flatten) alphabet all]
      have len : (s.coords.map (blockPositions ws).idxOf).length = s.coords.length := List.length_map _
      have node := part_node (t := t) ws.flatten s.tag (s.coords.map (blockPositions ws).idxOf)
        (by simpa using s.arity)
      rw [len] at node
      simp only [blockPositions] at node
      rw [node, Output.nodeRank_boundTag]
      rfl
    | two s p =>
      simp only [Test.tags, Test.coords, query, List.map_append]
      rw [monitor_two S ws.flatten]
      let xs := s.coords.map (blockPositions ws).idxOf
      let ys := p.coords.map (blockPositions ws).idxOf
      have lenS : xs.length = s.coords.length := List.length_map _
      have lenP : ys.length = p.coords.length := List.length_map _
      have nodeS := part_node_first (t := t) ws.flatten s.tag xs ys (by simpa [xs] using s.arity)
      rw [lenS] at nodeS
      have shift : (shape d t s.tag s.coords.length).2.val = xs.length := by
        simp [shape, lenS, Nat.min_eq_left s.arity]
      have nodeP := part_node (t := t) ws.flatten p.tag ys (by simpa [ys] using p.arity)
      rw [lenP] at nodeP
      change (S.prevNode ws.flatten ((part (shape d t s.tag s.coords.length)).node ws.flatten (xs ++ ys))
        (((part (shape d t p.tag p.coords.length)).shift (shape d t s.tag s.coords.length).2.val).node ws.flatten (xs ++ ys)), none,
        S.ltNode ws.flatten (((part (shape d t p.tag p.coords.length)).shift (shape d t s.tag s.coords.length).2.val).node ws.flatten (xs ++ ys))
          ((part (shape d t s.tag s.coords.length)).node ws.flatten (xs ++ ys))) = _
      rw [shift, Part.node_shift, nodeS, nodeP]
      apply Prod.ext
      · apply propext
        rw [(sem ws.flatten).prevNode_iff, Output.nodeRank_boundTag, Output.nodeRank_boundTag]
        rfl
      · apply Prod.ext
        · rfl
        · apply propext
          rw [(sem ws.flatten).ltNode_iff]
          simp only [Output.nodeRank_boundTag]
          have h := (sem ws.flatten).view_less s p
          rw [(sem ws.flatten).ltNode_iff] at h
          exact h.symm

@[simp] theorem Spec.toWords_reader_count [DecidableEq A] (S : Spec A B d t) (sem : ∀ w, Output S w)
    (alphabet : List B) (all : ∀ b, b ∈ alphabet) :
    (S.toWords sem alphabet all).reader.count = S.readerCount alphabet := by
  change (reader (S.monitor alphabet) (queries d t) mem_queries (query d t)).count = _
  simp only [reader_count, Spec.monitor_count, Spec.readerCount]

theorem Spec.toWords_tagged [DecidableEq A] (S : Spec A B d t) (sem : ∀ w, Output S w)
    (alphabet : List B) (all : ∀ b, b ∈ alphabet) : (S.toWords sem alphabet all).Tagged (t + 1) := by
  intro ws s live
  rcases ((sem ws.flatten).live_iff s).mp live with origin' | mem
  · subst s
    simp [origin]
  · have le := (((sem ws.flatten).mem_iff _).mp mem).1.2.1
    exact Nat.lt_succ_of_le le

end PolyregularComparison.MSO
