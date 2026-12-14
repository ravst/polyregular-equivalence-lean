import Proof.Origins.Values

namespace PolyregularChallenge.Origins

def Addr.shape : Addr → Addr
  | .input _ => .input 0
  | .empty => .empty
  | .pair x y => .pair x.shape y.shape

def Addr.coords : Addr → List Nat
  | .input i => [i]
  | .empty => []
  | .pair x y => x.coords ++ y.coords

def Safe (n : Nat) (pool : List Addr) (p : Addr) :=
  p.shape ∈ pool ∧ ∀ i ∈ p.coords, i < n

def Good (n : Nat) (pool : List Addr) : {a : Ty} → Val a → Prop
  | .one => fun _ => True
  | .prod a b => fun x => Good n pool (a := a) x.1 ∧ Good n pool (a := b) x.2
  | .sum a b => Sum.elim (Good n pool (a := a)) (Good n pool (a := b))
  | .list a => fun xs => (xs.map Prod.fst).Nodup ∧
    ∀ x ∈ xs, Safe n pool x.1 ∧ Good n pool (a := a) x.2

private def extra (s : List Addr) := Addr.empty :: s.map fresh ++ s
private def pairs (s : List Addr) := (s.flatMap fun p => s.map (Addr.pair p)) ++ s

/-- Only concatenation can combine two independently varying tuples. -/
def pool : {a b : Ty} → PolyTerm a b → List Addr → List Addr
  | _, _, .cons _ | _, _, .splits _ => extra
  | _, _, .concat _ => pairs
  | _, _, .comp f g => pool g ∘ pool f
  | _, _, .prodMap f g | _, _, .sumMap f g => fun s => pool f s ++ pool g s
  | _, _, .map f => fun s => s ++ pool f s
  | _, _, _ => id

variable {n : Nat} {s t : List Addr}

theorem Good.weaken (sub : ∀ p ∈ s, p ∈ t) {a : Ty} {x : Val a} (h : Good n s (a := a) x) :
    Good n t (a := a) x := by
  induction a with
  | one => trivial
  | prod _ _ l r => exact ⟨l h.1, r h.2⟩
  | sum _ _ l r => cases x with
    | inl => exact l h
    | inr => exact r h
  | list _ ih =>
    refine ⟨h.1, fun e he => ?_⟩
    obtain ⟨⟨hs, hc⟩, hg⟩ := h.2 e he
    exact ⟨⟨sub _ hs, hc⟩, ih hg⟩

private theorem mem_extra (p : Addr) (h : p ∈ s) : p ∈ extra s := List.mem_append_right _ h
private theorem fresh_safe {p : Addr} (h : Safe n s p) : Safe n (extra s) (fresh p) :=
  ⟨List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, h.1, rfl⟩)), h.2⟩
private theorem empty_safe : Safe n (extra s) .empty := ⟨List.mem_append_left _ List.mem_cons_self, by simp [Addr.coords]⟩

theorem nodup_map_of_inj {xs : List X} {f : X → Y} (hinj : ∀ x y, f x = f y → x = y)
    (h : xs.Nodup) : (xs.map f).Nodup :=
  List.pairwise_map.mpr (h.imp fun ne eq => ne (hinj _ _ eq))

private theorem good_cons {a : Ty} {x : Val a} {xs : Val (.list a)}
    (hx : Good n s (a := a) x) (h : Good n s (a := .list a) xs) :
    Good n (extra s) (a := .list a) (cons x xs) := by
  constructor
  · have nd := nodup_map_of_inj (f := fresh) (by simp [fresh]) h.1
    simp [cons, List.map_map, Function.comp_def, fresh] at nd ⊢
    exact nd
  · intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨empty_safe, hx.weaken mem_extra⟩
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hy
      exact ⟨fresh_safe (h.2 e he).1, (h.2 e he).2.weaken mem_extra⟩

private theorem good_flatten {a : Ty} {xs : Val (.list (.list a))}
    (h : Good n s (a := .list (.list a)) xs) :
    Good n (pairs s) (a := .list a) (flatten xs) := by
  constructor
  · rw [flatten, List.map_flatMap]
    apply List.pairwise_flatMap.mpr
    constructor
    · intro r hr
      have nd := nodup_map_of_inj (f := Addr.pair r.1) (by simp) (h.2 r hr).2.1
      simpa only [List.map_map, Function.comp_def, List.Nodup] using nd
    · apply (List.pairwise_map.mp h.1).imp
      intro r u ne x hx y hy eq
      simp only [List.map_map, List.mem_map, Function.comp_apply] at hx hy
      obtain ⟨_, _, rfl⟩ := hx
      obtain ⟨_, _, rfl⟩ := hy
      exact ne (Addr.pair.inj eq).1
  · intro x hx
    obtain ⟨r, hr, hm⟩ := List.mem_flatMap.mp hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
    obtain ⟨hp, hg⟩ := h.2 r hr
    obtain ⟨hq, hi⟩ := hg.2 e he
    refine ⟨⟨List.mem_append_left _ (List.mem_flatMap.mpr ⟨_, hp.1, List.mem_map.mpr ⟨_, hq.1, rfl⟩⟩), ?_⟩,
      hi.weaken (fun _ h => List.mem_append_right _ h)⟩
    intro i mem
    exact (List.mem_append.mp mem).elim (hp.2 i) (hq.2 i)

private theorem list_cons {a : Ty} {x : Addr × Val a} {xs : Val (.list a)} :
    Good n s (a := .list a) (x :: xs) ↔ x.1 ∉ xs.map Prod.fst ∧
      (Safe n s x.1 ∧ Good n s (a := a) x.2) ∧ Good n s (a := .list a) xs := by
  simp only [Good, List.map_cons, List.nodup_cons, List.forall_mem_cons]
  exact ⟨fun ⟨⟨ne, nd⟩, hg, ht⟩ => ⟨ne, hg, nd, ht⟩, fun ⟨ne, hg, nd, ht⟩ => ⟨⟨ne, nd⟩, hg, ht⟩⟩

private theorem nil_good {a : Ty} : Good n s (a := .list a) [] := ⟨by simp, by simp⟩

private theorem block_mem (xs : List (Addr × Sum X Y)) (p : Addr) :
    p ∈ (block xs).1.map Prod.fst ∨ p ∈ (block xs).2.map Prod.fst → p ∈ xs.map Prod.fst := by
  induction xs with
  | nil => simp [block]
  | cons x xs ih =>
    obtain ⟨q, x⟩ := x
    cases x <;> simp only [block, List.map_cons, List.mem_cons, List.map_nil, List.not_mem_nil, false_or]
    · rintro ((eq | h) | h)
      · exact Or.inl eq
      · exact Or.inr (ih (.inl h))
      · exact Or.inr (ih (.inr h))
    · exact Or.imp_right fun h => ih (.inr h)

private theorem good_block {a b : Ty} {xs : Val (.list (.sum a b))} (h : Good n s (a := .list (.sum a b)) xs) :
    Good n s (a := .prod (.list a) (.list (.prod b (.list a)))) (block xs) := by
  induction xs with
  | nil => exact ⟨nil_good, nil_good⟩
  | cons x xs ih =>
    obtain ⟨p, x⟩ := x
    obtain ⟨ne, ⟨hp, hx⟩, ht⟩ := list_cons.mp h
    obtain ⟨front, rows⟩ := ih ht
    cases x with
    | inl => exact ⟨list_cons.mpr ⟨fun m => ne (block_mem xs p (.inl m)), ⟨hp, hx⟩, front⟩, rows⟩
    | inr => exact ⟨nil_good, list_cons.mpr ⟨fun m => ne (block_mem xs p (.inr m)), ⟨hp, hx, front⟩, rows⟩⟩

private theorem finite_good (a : Ty) (fin : a.Finite) (x : Val a) : Good n s (a := a) x := by
  induction fin with
  | one => trivial
  | prod _ _ l r => exact ⟨l _, r _⟩
  | sum _ _ l r => cases x with
    | inl => exact l _
    | inr => exact r _

private theorem scan_names (g : FiniteGroup a) (q : a.Elt) (xs : Val (.list a)) :
    (scan g q xs).map Prod.fst = xs.map Prod.fst := by
  induction xs generalizing q with
  | nil => rfl
  | cons x xs ih => cases x; simp [scan, ih]

private theorem good_scan (g : FiniteGroup a) (q : a.Elt) {xs : Val (.list a)}
    (h : Good n s (a := .list a) xs) : Good n s (a := .list a) (scan g q xs) := by
  refine ⟨by rw [scan_names]; exact h.1, fun x hx => ?_⟩
  have mem := List.mem_map.mpr ⟨x, hx, (rfl : Prod.fst x = x.1)⟩
  rw [scan_names] at mem
  obtain ⟨e, he, eq⟩ := List.mem_map.mp mem
  exact ⟨eq ▸ (h.2 e he).1, finite_good _ g.finite _⟩

private theorem cuts_names (xs : List (Addr × X)) :
    (cuts xs).map Prod.fst = .empty :: (xs.map Prod.fst).reverse.map fresh := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [cuts, List.map_map, Function.comp_def] at ih ⊢; rw [ih]; rfl

private theorem cuts_mem {xs : List (Addr × X)} {e : Addr × List (Addr × X) × List (Addr × X)}
    (h : e ∈ cuts xs) : e.2.1 ++ e.2.2 = xs := by
  induction xs generalizing e with
  | nil => simp [cuts] at h; rw [h]; rfl
  | cons x xs ih =>
    rw [cuts] at h
    rcases List.mem_append.mp h with h | h
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
      exact congrArg (x :: ·) (ih hr)
    · rw [List.mem_singleton.mp h]; rfl

private theorem good_cuts {a : Ty} {xs : Val (.list a)} (h : Good n s (a := .list a) xs) :
    Good n (extra s) (a := .list (.prod (.list a) (.list a))) (cuts xs) := by
  constructor
  · rw [cuts_names, List.nodup_cons]
    exact ⟨by simp [fresh], nodup_map_of_inj (by simp [fresh]) (by simpa [List.Nodup, List.pairwise_reverse, ne_comm] using h.1)⟩
  · intro e he
    have mem := List.mem_map.mpr ⟨e, he, (rfl : Prod.fst e = e.1)⟩
    rw [cuts_names] at mem
    have eq := cuts_mem he
    have hs : Good n (extra s) (a := .list a) (e.2.1 ++ e.2.2) := eq.symm ▸ h.weaken mem_extra
    have nd := hs.1
    rw [List.map_append, List.nodup_append] at nd
    refine ⟨?_, ⟨nd.1, fun _ m => hs.2 _ (List.mem_append_left _ m)⟩,
      nd.2.1, fun _ m => hs.2 _ (List.mem_append_right _ m)⟩
    rcases List.mem_cons.mp mem with eq | mem
    · rw [eq]; exact empty_safe
    · obtain ⟨p, hp, eq⟩ := List.mem_map.mp mem
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hp)
      rw [← eq]; exact fresh_safe (h.2 x hx).1

theorem good_eval (f : PolyTerm a b) {x : Val a} (h : Good n s (a := a) x) :
    Good n (pool f s) (a := b) (eval f x) := by
  induction f generalizing s with
  | id | inl | inr => exact h
  | fst => exact h.1
  | snd => exact h.2
  | diag => exact ⟨h, h⟩
  | codiag => cases x <;> exact h
  | distr => rcases x with ⟨x, y⟩; cases y <;> exact ⟨h.1, h.2⟩
  | cons =>
    cases x with
    | inl => exact nil_good
    | inr => exact good_cons h.1 h.2
  | uncons =>
    cases x with
    | nil => trivial
    | cons => exact ⟨(list_cons.mp h).2.1.2, (list_cons.mp h).2.2⟩
  | reverse =>
    refine ⟨?_, fun _ m => h.2 _ (List.mem_reverse.mp m)⟩
    simpa [eval, List.map_reverse, List.Nodup, List.pairwise_reverse, ne_comm] using h.1
  | concat => exact good_flatten h
  | block => exact good_block h
  | pref g => exact good_scan g g.one h
  | splits => exact good_cuts h
  | comp _ _ l r => exact r (l h)
  | prodMap _ _ l r =>
    exact ⟨(l h.1).weaken (fun _ m => List.mem_append_left _ m), (r h.2).weaken (fun _ m => List.mem_append_right _ m)⟩
  | sumMap _ _ l r =>
    cases x with
    | inl => exact (l h).weaken (fun _ m => List.mem_append_left _ m)
    | inr => exact (r h).weaken (fun _ m => List.mem_append_right _ m)
  | map f ih =>
    refine ⟨by simpa [eval, List.map_map, Function.comp_def] using h.1, fun y hy => ?_⟩
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hy
    obtain ⟨⟨m, b⟩, hx⟩ := h.2 e he
    exact ⟨⟨List.mem_append_left _ m, b⟩, (ih hx).weaken (fun _ m => List.mem_append_right _ m)⟩

end PolyregularChallenge.Origins
