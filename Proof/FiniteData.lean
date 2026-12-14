import Init

namespace PolyregularChallenge

/-- Finite data with an executable enumeration and equality test. -/
structure FiniteData (A : Type) where
  all : List A
  mem_all : ∀ a, a ∈ all
  decEq : DecidableEq A
  default : A

namespace FiniteData

def unit : FiniteData Unit := ⟨[()], fun () => by simp, inferInstance, ()⟩

def prod (F : FiniteData A) (G : FiniteData B) : FiniteData (A × B) where
  all := F.all.flatMap fun a => G.all.map (a, ·)
  mem_all := fun (a, b) => List.mem_flatMap.mpr ⟨a, F.mem_all a, List.mem_map.mpr ⟨b, G.mem_all b, rfl⟩⟩
  decEq := by
    letI := F.decEq
    letI := G.decEq
    infer_instance
  default := (F.default, G.default)

def sum (F : FiniteData A) (G : FiniteData B) : FiniteData (Sum A B) where
  all := F.all.map Sum.inl ++ G.all.map Sum.inr
  mem_all := fun x => match x with
    | .inl a => List.mem_append_left _ (List.mem_map.mpr ⟨a, F.mem_all a, rfl⟩)
    | .inr b => List.mem_append_right _ (List.mem_map.mpr ⟨b, G.mem_all b, rfl⟩)
  decEq := by
    letI := F.decEq
    letI := G.decEq
    infer_instance
  default := .inl F.default

def option (F : FiniteData A) : FiniteData (Option A) where
  all := none :: F.all.map some
  mem_all := fun x => match x with
    | .none => List.mem_cons_self
    | .some a => List.mem_cons_of_mem _ (List.mem_map.mpr ⟨a, F.mem_all a, rfl⟩)
  decEq := by
    letI := F.decEq
    infer_instance
  default := none

private def tables [DecidableEq A] (G : FiniteData B) : List A → List (A → B)
  | [] => [fun _ => G.default]
  | a :: as => (tables G as).flatMap fun f => G.all.map fun b => fun x => if x = a then b else f x

private theorem tables_agree [DecidableEq A] (G : FiniteData B) (as : List A) (f : A → B) :
    ∃ g ∈ tables G as, ∀ x ∈ as, g x = f x := by
  induction as with
  | nil => exact ⟨fun _ => G.default, by simp [tables], by simp⟩
  | cons a as ih =>
    obtain ⟨g, hg, agree⟩ := ih
    refine ⟨fun x => if x = a then f a else g x, ?_, ?_⟩
    · exact List.mem_flatMap.mpr ⟨g, hg, List.mem_map.mpr ⟨f a, G.mem_all _, rfl⟩⟩
    · intro x hx
      by_cases e : x = a
      · simp [e]
      · simpa [e] using agree x ((List.mem_cons.mp hx).resolve_left e)

private def tablesData [DecidableEq A] (domain : List A) (covers : ∀ a, a ∈ domain)
    (G : FiniteData B) : FiniteData (A → B) where
  all := tables G domain
  mem_all := by
    intro f
    obtain ⟨g, hg, agree⟩ := tables_agree G domain f
    have eq : g = f := funext fun a => agree a (covers a)
    exact eq ▸ hg
  decEq := by
    letI := G.decEq
    intro f g
    by_cases h : domain.map f = domain.map g
    · refine isTrue (funext fun a => ?_)
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (covers a)
      have eq := congrArg (fun (l : List B) => l[i]?) h
      simpa [List.getElem?_map, List.getElem?_eq_getElem hi] using eq
    · exact isFalse fun e => h (congrArg (domain.map ·) e)
  default := fun _ => G.default

def functions (F : FiniteData A) (G : FiniteData B) : FiniteData (A → B) :=
  @tablesData A B F.decEq F.all F.mem_all G

def bool : FiniteData Bool := ⟨[false, true], fun b => by cases b <;> simp, inferInstance, false⟩

def bits (n : Nat) : FiniteData (Fin n → Bool) :=
  tablesData (List.ofFn id) (fun i => List.mem_ofFn.mpr ⟨i, rfl⟩) bool

private theorem length_tables [DecidableEq A] (G : FiniteData B) (xs : List A) :
    (tables G xs).length = G.all.length ^ xs.length := by
  induction xs with
  | nil => simp [tables]
  | cons x xs ih =>
    simp [tables, List.length_flatMap, List.map_const', ih, Nat.pow_succ]

@[simp] theorem length_bits (n : Nat) : (bits n).all.length = 2 ^ n := by
  simp [bits, tablesData, length_tables, bool]

def index (F : FiniteData A) (a : A) : Fin F.all.length := by
  letI := F.decEq
  exact ⟨F.all.idxOf a, List.idxOf_lt_length_iff.mpr (F.mem_all a)⟩

def get (F : FiniteData A) (i : Fin F.all.length) : A := F.all[i.val]

@[simp] theorem get_index (F : FiniteData A) (a : A) : F.get (F.index a) = a := by
  letI := F.decEq
  exact List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (F.mem_all a))

theorem indexedFold (F : FiniteData Q) (step : Q → A → Q) (w : List A) (start : Q) :
    F.get (w.foldl (fun s a => F.index (step (F.get s) a)) (F.index start)) =
      w.foldl step start := by
  induction w generalizing start with
  | nil => exact F.get_index start
  | cons a w ih =>
    change F.get (w.foldl _ (F.index (step (F.get (F.index start)) a))) = w.foldl step (step start a)
    rw [F.get_index]
    exact ih (step start a)

end FiniteData

end PolyregularChallenge
