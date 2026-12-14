import Proof.FiniteData

namespace PolyregularComparison.MSO

open PolyregularChallenge

/-- A word position carries its letter and one membership bit per set variable. -/
abbrev Letter (A : Type) := A × (Nat → Bool)

structure Machine (A B : Type) where
  State : Type
  states : FiniteData State
  start : State
  step : State → A → State
  finish : State → B

def Machine.run (M : Machine A B) (w : List A) : B :=
  M.finish (w.foldl M.step M.start)

def Machine.map (M : Machine A B) (f : B → C) : Machine A C :=
  { M with finish := f ∘ M.finish }

def Machine.contramap (M : Machine A B) (f : C → A) : Machine C B :=
  { M with step := fun q a => M.step q (f a) }

@[simp] theorem Machine.run_map (M : Machine A B) (f : B → C) (w : List A) :
    (M.map f).run w = f (M.run w) := rfl

@[simp] theorem Machine.run_contramap (M : Machine A B) (f : C → A) (w : List C) :
    (M.contramap f).run w = M.run (w.map f) := by
  simp [Machine.run, Machine.contramap, List.foldl_map]

def Machine.zip (M : Machine A B) (N : Machine A C) : Machine A (B × C) where
  State := M.State × N.State
  states := M.states.prod N.states
  start := (M.start, N.start)
  step p a := (M.step p.1 a, N.step p.2 a)
  finish p := (M.finish p.1, N.finish p.2)

private theorem foldl_zip (f : Q → A → Q) (g : R → A → R) (w : List A) (q : Q) (r : R) :
    w.foldl (fun (p : Q × R) a => (f p.1 a, g p.2 a)) (q, r) = (w.foldl f q, w.foldl g r) := by
  induction w generalizing q r with
  | nil => rfl
  | cons a w ih => exact ih _ _

@[simp] theorem Machine.run_zip (M : Machine A B) (N : Machine A C) (w : List A) :
    (M.zip N).run w = (M.run w, N.run w) := by
  simp [Machine.run, Machine.zip, foldl_zip]

def Machine.constant (out : B) : Machine A B where
  State := Unit
  states := .unit
  start := ()
  step _ _ := ()
  finish _ := out

def Machine.any (p : A → Bool) : Machine A Bool where
  State := Bool
  states := .bool
  start := false
  step q a := q || p a
  finish := id

private theorem foldl_any (p : A → Bool) (w : List A) (seen : Bool) :
    w.foldl (fun q a => q || p a) seen = (seen || w.any p) := by
  induction w generalizing seen with
  | nil => simp
  | cons a w ih => simp [ih, Bool.or_assoc]

@[simp] theorem Machine.run_any (p : A → Bool) (w : List A) :
    (Machine.any p).run w = w.any p := by simp [Machine.run, Machine.any, foldl_any]

/-- All lifts of a word by one additional monadic track, including on the empty word. -/
def extend (put : A → Bool → B) : List A → List (List B)
  | [] => [[]]
  | a :: w => (extend put w).flatMap fun v => [put a false :: v, put a true :: v]

theorem mem_extend (put : A → Bool → B) (w : List A) (v : List B) :
    v ∈ extend put w ↔ ∃ bits : List Bool, bits.length = w.length ∧ v = w.zipWith put bits := by
  induction w generalizing v with
  | nil =>
    constructor
    · intro h
      exact ⟨[], rfl, by simpa [extend] using h⟩
    · rintro ⟨bits, _, rfl⟩
      simp [extend]
  | cons a w ih =>
    constructor
    · intro h
      obtain ⟨tail, ht, hm⟩ := List.mem_flatMap.mp h
      obtain ⟨bits, len, rfl⟩ := (ih tail).mp ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · exact ⟨false :: bits, by simp [len], rfl⟩
      · exact ⟨true :: bits, by simp [len], rfl⟩
    · rintro ⟨bits, len, rfl⟩
      cases bits with
      | nil => simp at len
      | cons bit bits =>
        apply List.mem_flatMap.mpr
        refine ⟨_, (ih _).mpr ⟨bits, by simpa using len, rfl⟩, ?_⟩
        cases bit <;> simp

private def Machine.advance (M : Machine B Bool) (put : A → Bool → B)
    (live : M.State → Bool) (a : A) (r : M.State) : Bool := by
  letI := M.states.decEq
  exact M.states.all.any fun q => live q && decide (M.step q (put a false) = r ∨ M.step q (put a true) = r)

private theorem Machine.advance_spec (M : Machine B Bool) (put : A → Bool → B)
    (live : M.State → Bool) (a : A) (r : M.State) : M.advance put live a r = true ↔
      ∃ q, live q = true ∧ ∃ bit, M.step q (put a bit) = r := by
  letI := M.states.decEq
  simp only [Machine.advance, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨q, _, h, e | e⟩
    · exact ⟨q, h, false, e⟩
    · exact ⟨q, h, true, e⟩
  · rintro ⟨q, h, bit, e⟩
    refine ⟨q, M.states.mem_all q, h, ?_⟩
    cases bit <;> simp [e]

private def Machine.projectStart (M : Machine B Bool) (i : Fin M.states.all.length) : Bool := by
  letI := M.states.decEq
  exact decide (M.states.get i = M.start)

private def Machine.projectStep (M : Machine B Bool) (put : A → Bool → B)
    (live : Fin M.states.all.length → Bool) (a : A) (i : Fin M.states.all.length) : Bool :=
  M.advance put (fun q => live (M.states.index q)) a (M.states.get i)

/-- Determinise a projection by storing one membership bit per listed state. -/
def Machine.project (M : Machine B Bool) (put : A → Bool → B) : Machine A Bool where
  State := Fin M.states.all.length → Bool
  states := .bits M.states.all.length
  start := M.projectStart
  step := M.projectStep put
  finish := fun live => M.states.all.any fun q => live (M.states.index q) && M.finish q

private theorem fold_project (M : Machine B Bool) (put : A → Bool → B) (w : List A)
    (live : Fin M.states.all.length → Bool) (r : M.State) :
    (w.foldl (M.projectStep put) live) (M.states.index r) = true ↔
      ∃ q, live (M.states.index q) = true ∧ ∃ v ∈ extend put w, v.foldl M.step q = r := by
  induction w generalizing live with
  | nil => simp [extend]
  | cons a w ih =>
    rw [List.foldl_cons, ih]
    simp only [Machine.projectStep, FiniteData.get_index, Machine.advance_spec]
    constructor
    · rintro ⟨p, ⟨q, lq, bit, rfl⟩, v, hv, e⟩
      refine ⟨q, lq, put a bit :: v, List.mem_flatMap.mpr ⟨v, hv, ?_⟩, e⟩
      cases bit <;> simp
    · rintro ⟨q, lq, v, hv, e⟩
      obtain ⟨tail, ht, hm⟩ := List.mem_flatMap.mp hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · exact ⟨_, ⟨q, lq, false, rfl⟩, tail, ht, e⟩
      · exact ⟨_, ⟨q, lq, true, rfl⟩, tail, ht, e⟩

private theorem project_start (M : Machine B Bool) (q : M.State) :
    M.projectStart (M.states.index q) = true ↔ q = M.start := by
  simp [Machine.projectStart]

@[simp] theorem Machine.run_project (M : Machine B Bool) (put : A → Bool → B) (w : List A) :
    (M.project put).run w = true ↔ ∃ v ∈ extend put w, M.run v = true := by
  change (M.states.all.any fun q => ((w.foldl (M.projectStep put) M.projectStart) (M.states.index q)) && M.finish q) = true ↔ _
  simp only [List.any_eq_true, Bool.and_eq_true, fold_project, project_start]
  constructor
  · rintro ⟨_, _, ⟨_, rfl, v, hv, rfl⟩, yes⟩
    exact ⟨v, hv, yes⟩
  · rintro ⟨v, hv, yes⟩
    exact ⟨_, M.states.mem_all _, ⟨M.start, rfl, v, hv, rfl⟩, yes⟩

/-- Add the bit of a newly bound set at De Bruijn index zero. -/
def push (a : Letter A) (bit : Bool) : Letter A :=
  (a.1, fun i => match i with | 0 => bit | j + 1 => a.2 j)

def changeTracks (pick : Nat → Option Nat) (a : Letter A) : Letter A :=
  (a.1, fun i => (pick i).any a.2)

/-- MSO in singleton-set form. A first-order variable is a singleton set,
and `existsPos` quantifies over precisely such sets. -/
inductive Formula (A : Type) where
  | truth | falsity
  | singleton (x : Nat)
  | subset (x y : Nat)
  | before (x y : Nat)
  | letter (x : Nat) (a : A)
  | not (φ : Formula A)
  | and (φ ψ : Formula A)
  | existsSet (φ : Formula A)
  | rename (pick : Nat → Option Nat) (φ : Formula A)

def Formula.existsPos (φ : Formula A) : Formula A := .existsSet (.and (.singleton 0) φ)

def Formula.or (φ ψ : Formula A) : Formula A := .not (.and (.not φ) (.not ψ))

def Formula.member (x X : Nat) : Formula A := .subset x X

/-- An `x` occurs before a `y`. On singleton tracks this is positional `<`. -/
def hasBefore (x y : Nat) : List (Letter A) → Prop
  | [] => False
  | a :: w => (a.2 x = true ∧ ∃ b ∈ w, b.2 y = true) ∨ hasBefore x y w

def Formula.holds (φ : Formula A) (w : List (Letter A)) : Prop :=
  match φ with
  | .truth => True
  | .falsity => False
  | .singleton x => (w.filter fun a => a.2 x).length = 1
  | .subset x y => ∀ a ∈ w, a.2 x = true → a.2 y = true
  | .before x y => hasBefore x y w
  | .letter x b => ∃ a ∈ w, a.2 x = true ∧ a.1 = b
  | .not φ => ¬φ.holds w
  | .and φ ψ => φ.holds w ∧ ψ.holds w
  | .existsSet φ => ∃ bits : List Bool, bits.length = w.length ∧ φ.holds (w.zipWith push bits)
  | .rename pick φ => φ.holds (w.map (changeTracks pick))

private abbrev singletonMachine (x : Nat) : Machine (Letter A) Bool where
  State := Fin 3
  states := ⟨List.ofFn id, fun q => List.mem_ofFn.mpr ⟨q, rfl⟩, inferInstance, 0⟩
  start := 0
  step q a := if a.2 x then ⟨min 2 (q.val + 1), by omega⟩ else q
  finish q := q.val == 1

private theorem singleton_fold (x : Nat) (w : List (Letter A)) (q : Fin 3) :
    (w.foldl (singletonMachine x).step q).val = min 2 (q.val + (w.filter fun a => a.2 x).length) := by
  induction w generalizing q with
  | nil => simp; omega
  | cons a w ih =>
    rw [List.foldl_cons, ih]
    cases h : a.2 x <;> simp [h] <;> omega

private theorem singleton_ok (x : Nat) (w : List (Letter A)) :
    (singletonMachine x).run w = true ↔ (w.filter fun a => a.2 x).length = 1 := by
  change ((w.foldl (singletonMachine x).step 0).val == 1) = true ↔ _
  rw [singleton_fold, beq_iff_eq]
  simp only [Fin.val_zero, Nat.zero_add]
  omega

private abbrev beforeMachine (x y : Nat) : Machine (Letter A) Bool where
  State := Bool × Bool
  states := .prod .bool .bool
  start := (false, false)
  step q a := (q.1 || a.2 x, q.2 || (q.1 && a.2 y))
  finish := Prod.snd

private theorem before_fold (x y : Nat) (w : List (Letter A)) (q : Bool × Bool) :
    (w.foldl (beforeMachine x y).step q).2 = true ↔
      q.2 = true ∨ (q.1 = true ∧ ∃ a ∈ w, a.2 y = true) ∨ hasBefore x y w := by
  induction w generalizing q with
  | nil => simp [hasBefore]
  | cons a w ih =>
    rw [List.foldl_cons, ih]
    simp only [Bool.or_eq_true, Bool.and_eq_true, hasBefore, List.mem_cons]
    constructor
    · rintro ((h | ⟨hx, hy⟩) | ⟨(hx | ha), b, hb, hy⟩ | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨hx, a, Or.inl rfl, hy⟩)
      · exact Or.inr (Or.inl ⟨hx, b, Or.inr hb, hy⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨ha, b, hb, hy⟩))
      · exact Or.inr (Or.inr (Or.inr h))
    · rintro (h | ⟨hx, b, (rfl | hb), hy⟩ | ⟨hx, b, hb, hy⟩ | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr ⟨hx, hy⟩)
      · exact Or.inr (Or.inl ⟨Or.inl hx, b, hb, hy⟩)
      · exact Or.inr (Or.inl ⟨Or.inr hx, b, hb, hy⟩)
      · exact Or.inr (Or.inr h)

def Formula.compile [DecidableEq A] : Formula A → Machine (Letter A) Bool
  | .truth => .constant true
  | .falsity => .constant false
  | .singleton x => singletonMachine x
  | .subset x y => (Machine.any fun a => a.2 x && !a.2 y).map Bool.not
  | .before x y => beforeMachine x y
  | .letter x b => Machine.any fun a => a.2 x && decide (a.1 = b)
  | .not φ => φ.compile.map Bool.not
  | .and φ ψ => (φ.compile.zip ψ.compile).map fun p => p.1 && p.2
  | .existsSet φ => φ.compile.project push
  | .rename pick φ => φ.compile.contramap (changeTracks pick)

/-- The exact size of the state list used by the compiler, computed from syntax. -/
def Formula.stateCount : Formula A → Nat
  | .truth | .falsity => 1
  | .singleton _ => 3
  | .subset .. | .letter .. => 2
  | .before .. => 4
  | .not φ | .rename _ φ => φ.stateCount
  | .and φ ψ => φ.stateCount * ψ.stateCount
  | .existsSet φ => 2 ^ φ.stateCount

@[simp] theorem Machine.length_states_zip (M : Machine A B) (N : Machine A C) :
    (M.zip N).states.all.length = M.states.all.length * N.states.all.length := by
  simp [Machine.zip, FiniteData.prod, List.length_flatMap, List.map_const']

@[simp] theorem Formula.compile_stateCount [DecidableEq A] (φ : Formula A) :
    φ.compile.states.all.length = φ.stateCount := by
  induction φ <;> simp [Formula.compile, Formula.stateCount, Machine.map, Machine.constant, Machine.any,
    Machine.contramap, Machine.project, *] <;> rfl

/-- The MSO-to-finite-state direction, including quantification over arbitrary sets. -/
theorem Formula.compile_correct [DecidableEq A] (φ : Formula A) (w : List (Letter A)) :
    φ.compile.run w = true ↔ φ.holds w := by
  induction φ generalizing w with
  | truth => exact iff_true_intro rfl
  | falsity => exact iff_false_intro Bool.false_ne_true
  | singleton x => exact singleton_ok x w
  | subset x y =>
    simp only [Formula.compile, Machine.run_map, Machine.run_any, Formula.holds]
    rw [Bool.not_eq_true', ← Bool.not_eq_true]
    simp only [List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true', not_exists]
    constructor
    · intro h a ha hx
      cases hy : a.2 y
      · exact (h a ⟨ha, hx, hy⟩).elim
      · rfl
    · intro h a ha
      rcases ha with ⟨mem, hx, hy⟩
      exact Bool.false_ne_true (hy.symm.trans (h a mem hx))
  | before x y =>
    change (w.foldl (beforeMachine x y).step (false, false)).2 = true ↔ _
    simpa [Formula.holds] using before_fold x y w (false, false)
  | letter x a => simp [Formula.compile, Formula.holds, List.any_eq_true, Bool.and_eq_true]
  | not φ ih =>
    simp only [Formula.compile, Machine.run_map, Formula.holds]
    have h : (!φ.compile.run w) = true ↔ ¬(φ.compile.run w = true) := by
      cases φ.compile.run w <;> decide
    exact h.trans (not_congr (ih w))
  | and φ ψ ihφ ihψ => simp [Formula.compile, Formula.holds, Bool.and_eq_true, ihφ, ihψ]
  | existsSet φ ih =>
    simp only [Formula.compile, Machine.run_project, ih, Formula.holds, mem_extend]
    constructor
    · rintro ⟨_, ⟨bits, len, rfl⟩, h⟩
      exact ⟨bits, len, h⟩
    · rintro ⟨bits, len, h⟩
      exact ⟨_, ⟨bits, len, rfl⟩, h⟩
  | rename pick φ ih => simp [Formula.compile, Formula.holds, ih]

end PolyregularComparison.MSO
