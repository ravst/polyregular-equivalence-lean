import Proof.MSO.Logic

namespace PolyregularComparison.MSO

/-- The two marked occurrences witnessing strict order. -/
theorem hasBefore_positions (w : List (Letter A)) (x y : Nat) :
    hasBefore x y w ↔
      ∃ i j, ∃ hi : i < w.length, ∃ hj : j < w.length,
        i < j ∧ (w[i]'hi).2 x = true ∧ (w[j]'hj).2 y = true := by
  induction w with
  | nil => simp [hasBefore]
  | cons a w ih =>
    rw [hasBefore, ih]
    constructor
    · rintro (⟨hx, b, hb, hy⟩ | ⟨i, j, hi, hj, lt, hx, hy⟩)
      · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
        exact ⟨0, j + 1, by simp, by simpa, by omega, hx, hy⟩
      · exact ⟨i + 1, j + 1, by simpa, by simpa, by omega, hx, hy⟩
    · rintro ⟨i, j, hi, hj, lt, hx, hy⟩
      cases j with
      | zero => omega
      | succ j =>
        have hj' : j < w.length := by simpa using hj
        cases i with
        | zero => exact Or.inl ⟨hx, w[j], List.getElem_mem hj', hy⟩
        | succ i => exact Or.inr ⟨i, j, by simpa using hi, hj', by omega, hx, hy⟩

def decorate [DecidableEq P] (w : List (A × P)) (env : Nat → Option P) : List (Letter A) :=
  w.map fun (a, p) => (a, fun i => decide (env i = some p))

def prepend (p : P) (env : Nat → Option P) : Nat → Option P
  | 0 => some p
  | i + 1 => env i

def Formula.atTracks (φ : Formula A) (xs : List Nat) : Formula A :=
  .rename (fun i => xs[i]?) φ

private theorem rename_bit [DecidableEq P] (env : Nat → Option P) (p : P) (pick : Option Nat) :
    pick.any (fun i => decide (env i = some p)) = decide (pick.bind env = some p) := by
  cases pick <;> rfl

@[simp] theorem decorate_rename [DecidableEq P] (ps : List (A × P))
    (env : Nat → Option P) (pick : Nat → Option Nat) :
    (decorate ps env).map (changeTracks pick) = decorate ps (fun i => (pick i).bind env) := by
  simp only [decorate, List.map_map]
  apply congrArg (fun f => ps.map f)
  funext ap
  obtain ⟨a, p⟩ := ap
  simp only [Function.comp_apply, changeTracks, Prod.mk.injEq, true_and]
  funext i
  exact rename_bit env p (pick i)

@[simp] theorem Formula.holds_rename_decorate [DecidableEq P] (φ : Formula A)
    (ps : List (A × P)) (env : Nat → Option P) (pick : Nat → Option Nat) :
    (Formula.rename pick φ).holds (decorate ps env) ↔ φ.holds (decorate ps (fun i => (pick i).bind env)) := by
  simp [Formula.holds]

def Formula.all (φs : List (Formula A)) : Formula A :=
  φs.foldr Formula.and Formula.truth

def Formula.any (φs : List (Formula A)) : Formula A :=
  φs.foldr Formula.or Formula.falsity

@[simp] theorem Formula.holds_all (φs : List (Formula A)) (w : List (Letter A)) :
    (Formula.all φs).holds w ↔ ∀ φ ∈ φs, φ.holds w := by
  induction φs with
  | nil => simp [Formula.all, Formula.holds]
  | cons φ φs ih =>
    change (φ.holds w ∧ (Formula.all φs).holds w) ↔ _
    rw [ih]
    simp

@[simp] theorem Formula.holds_any (φs : List (Formula A)) (w : List (Letter A)) :
    (Formula.any φs).holds w ↔ ∃ φ ∈ φs, φ.holds w := by
  classical
  induction φs with
  | nil => simp [Formula.any, Formula.holds]
  | cons φ φs ih =>
    change (¬(¬φ.holds w ∧ ¬(Formula.any φs).holds w)) ↔ _
    rw [ih]
    constructor
    · intro h
      by_cases yes : φ.holds w
      · exact ⟨φ, List.mem_cons_self, yes⟩
      · have some' : ∃ f ∈ φs, f.holds w := Classical.byContradiction fun no => h ⟨yes, no⟩
        obtain ⟨f, hf, he⟩ := some'
        exact ⟨f, List.mem_cons_of_mem _ hf, he⟩
    · rintro ⟨f, hf, he⟩ ⟨nφ, nfs⟩
      rcases List.mem_cons.mp hf with rfl | hf
      · exact nφ he
      · exact nfs ⟨f, hf, he⟩

private theorem single_filter_length [DecidableEq P] (ps : List (A × P))
    (env : Nat → Option P) (i : Nat) :
    ((decorate ps env).filter fun a => a.2 i).length = (ps.filter fun p => decide (env i = some p.2)).length := by
  induction ps with
  | nil => rfl
  | cons a ps ih =>
    rcases a with ⟨a, p⟩
    by_cases h : env i = some p <;> simp [decorate, h] at ih ⊢ <;> omega

private theorem filter_eq_single [DecidableEq P] (ps : List (A × P)) (p : P)
    (nd : (ps.map Prod.snd).Nodup) :
    (ps.filter fun ap => decide (some p = some ap.2)).length = 1 ↔ p ∈ ps.map Prod.snd := by
  induction ps with
  | nil => simp
  | cons a ps ih =>
    have nd' := List.nodup_cons.mp nd
    by_cases e : p = a.2
    · have hnot : p ∉ ps.map Prod.snd := e ▸ nd'.1
      have empty : ps.filter (fun ap => decide (some p = some ap.2)) = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro b hb
        obtain ⟨hb, hbp⟩ := List.mem_filter.mp hb
        exact hnot (List.mem_map.mpr ⟨b, hb, by simpa [eq_comm] using hbp⟩)
      have hhead : decide (some p = some a.2) = true := by simp [e]
      rw [List.filter_cons, hhead, ite_eq_left rfl, empty]
      simp [List.map_cons, List.mem_cons, e]
    · have e' : a.2 ≠ p := Ne.symm e
      simpa [e, e'] using ih nd'.2

@[simp] theorem Formula.holds_singleton_decorate [DecidableEq P] (ps : List (A × P))
    (nd : (ps.map Prod.snd).Nodup) (env : Nat → Option P) (i : Nat) :
    (.singleton i : Formula A).holds (decorate ps env) ↔
      ∃ p ∈ ps.map Prod.snd, env i = some p := by
  change ((decorate ps env).filter fun a => a.2 i).length = 1 ↔ _
  rw [single_filter_length]
  cases h : env i with
  | none =>
    have empty : ps.filter (fun _ => false) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro a ha
      have := (List.mem_filter.mp ha).2
      simp at this
    change (ps.filter (fun _ => false)).length = 1 ↔ _
    simp [empty]
  | some p => simpa [h] using filter_eq_single ps p nd

private theorem filter_pushed [DecidableEq P] (ps : List (A × P)) (env : Nat → Option P)
    (bits : List Bool) (len : bits.length = ps.length) :
    (((decorate ps env).zipWith push bits).filter fun a => a.2 0).length = (bits.filter id).length := by
  induction ps generalizing bits with
  | nil => simp at len; subst bits; rfl
  | cons a ps ih =>
    cases bits with
    | nil => simp at len
    | cons b bits =>
      have h := ih bits (by simpa using len)
      cases b <;> simp [decorate, push] at h ⊢ <;> omega

private theorem zero_bits (bits : List Bool) (h : (bits.filter id).length = 0) :
    bits = bits.map (fun _ => false) := by
  induction bits with
  | nil => rfl
  | cons a bits ih =>
    cases a with
    | false =>
      change (bits.filter id).length = 0 at h
      exact congrArg (false :: ·) (ih h)
    | true =>
      change (bits.filter id).length + 1 = 0 at h
      omega

private theorem choose_track [DecidableEq P] (ps : List P) (bits : List Bool)
    (nd : ps.Nodup) (len : bits.length = ps.length) (single : (bits.filter id).length = 1) :
    ∃ p ∈ ps, bits = ps.map (fun x => decide (p = x)) := by
  induction ps generalizing bits with
  | nil => simp at len; subst bits; simp at single
  | cons a ps ih =>
    obtain ⟨outside, nd'⟩ := List.nodup_cons.mp nd
    cases bits with
    | nil => simp at len
    | cons b bits =>
      have len' : bits.length = ps.length := by simpa using len
      cases b with
      | false =>
        obtain ⟨p, hp, rfl⟩ := ih _ nd' len' (by simpa using single)
        have e : p ≠ a := fun e => outside (e ▸ hp)
        exact ⟨p, by simp [hp], by simp [e]⟩
      | true =>
        change (bits.filter id).length + 1 = 1 at single
        have z : (bits.filter id).length = 0 := by omega
        refine ⟨a, by simp, ?_⟩
        simp only [List.map_cons, decide_true, List.cons.injEq, true_and]
        have eq : bits.map (fun _ => false) = ps.map (fun _ => false) := by
          simp [List.map_const', len']
        calc
          bits = bits.map (fun _ => false) := zero_bits bits z
          _ = ps.map (fun _ => false) := eq
          _ = ps.map (fun x => decide (a = x)) := by
            apply List.map_congr_left
            intro p hp
            have no : a ≠ p := fun e => outside (e.symm ▸ hp)
            simp [no]

private theorem zip_track [DecidableEq P] (ps : List (A × P)) (env : Nat → Option P) (p : P) :
    (decorate ps env).zipWith push (ps.map fun ap => decide (p = ap.2)) = decorate ps (prepend p env) := by
  induction ps with
  | nil => rfl
  | cons a ps ih =>
    rcases a with ⟨a, q⟩
    change push (a, fun i => decide (env i = some q)) (decide (p = q)) ::
      ((decorate ps env).zipWith push (ps.map fun ap => decide (p = ap.2))) =
      (a, fun i => decide (prepend p env i = some q)) :: decorate ps (prepend p env)
    rw [ih]
    congr 1
    simp only [push, Prod.mk.injEq, true_and]
    funext j
    cases j <;> first | rfl | simp [prepend]

theorem Formula.holds_existsPos [DecidableEq P] (φ : Formula A) (ps : List (A × P))
    (nd : (ps.map Prod.snd).Nodup) (env : Nat → Option P) :
    (Formula.existsPos φ).holds (decorate ps env) ↔
      ∃ p ∈ ps.map Prod.snd, φ.holds (decorate ps (prepend p env)) := by
  change (∃ bits : List Bool, bits.length = (decorate ps env).length ∧
    (((decorate ps env).zipWith push bits).filter fun a => a.2 0).length = 1 ∧
    φ.holds ((decorate ps env).zipWith push bits)) ↔ _
  constructor
  · rintro ⟨bits, len, single, h⟩
    have len' : bits.length = ps.length := by simpa [decorate] using len
    obtain ⟨p, hp, rfl⟩ := choose_track (ps.map Prod.snd) bits nd (by simpa using len')
      ((filter_pushed ps env bits len').symm ▸ single)
    exact ⟨p, hp, by simpa [List.map_map, Function.comp_def, zip_track] using h⟩
  · rintro ⟨p, hp, h⟩
    refine ⟨ps.map (fun ap => decide (p = ap.2)), by simp [decorate], ?_, ?_⟩
    · rw [zip_track]
      exact (Formula.holds_singleton_decorate ps nd (prepend p env) 0).mpr ⟨p, hp, rfl⟩
    · simpa only [zip_track] using h

end PolyregularComparison.MSO
