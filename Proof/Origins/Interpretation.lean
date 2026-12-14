import Proof.Origins.Queries
import Proof.EquivalenceBound

namespace PolyregularChallenge.Origins

open PolyregularComparison.MSO

def entries (f : Polyregular) (w : List Alphabet) : List (Node × Alphabet) :=
  (output f w).map fun e => (node (shapes f) e.1, decode e.2)

private theorem distinct (f : Polyregular) (w : List Alphabet) :
    ((entries f w).map Prod.fst).Nodup := by
  let s := shapes f
  have good := output_good f w
  have ok (p : Addr) (hp : p ∈ (output f w).map Prod.fst) : untag s (tag s p.shape) = p.shape := by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
    exact untag_tag (good.2 x hx).1.1
  have nd : (((output f w).map Prod.fst).map (node s)).Nodup := by
    apply List.pairwise_map.mpr
    apply good.1.imp_of_mem
    intro x y hx hy ne eq
    obtain ⟨e, h⟩ := Node.mk.inj eq
    apply ne
    exact Addr.ext ((ok _ hx).symm.trans ((congrArg (untag s) e).trans (ok _ hy))) h
  simpa only [entries, List.map_map, Function.comp_def] using nd

private def find (f : Polyregular) (q : Nat) (test : Alphabet → Bool) : Formula Alphabet :=
  query f (probeAt (shapes f) q (arity (shapes f) q) 0) FiniteData.bool
    (fun flag a acc => (flag && test a) || acc) false id

private def orderStep (bits : Bool × Bool) (acc : Bool × Bool) : Bool × Bool :=
  (bits.2 || acc.1, (bits.1 && acc.1) || acc.2)

private def order (f : Polyregular) (q r : Nat) : Formula Alphabet :=
  let s := shapes f
  let n := arity s q + arity s r
  let T := (probeAt s q n 0).prod (probeAt s r n (arity s q))
  query f T (.prod FiniteData.bool FiniteData.bool) (fun bits _ => orderStep bits) (false, false) Prod.snd

def dim (s : List Addr) : Nat :=
  (0 :: ((List.range' 1 s.length).map (arity s))).max (by simp)

def spec (f : Polyregular) : Spec Alphabet Alphabet (dim (shapes f)) (shapes f).length where
  arity := arity (shapes f)
  arity_le q lo hi := List.le_max_of_mem (List.mem_cons_of_mem _ (List.mem_map.mpr
    ⟨q, List.mem_range'_1.mpr ⟨lo, by omega⟩, rfl⟩))
  domain q := find f q (fun _ => true)
  label q b := find f q (fun a => decide (a = b))
  order := order f

private theorem valid_entry (f : Polyregular) (w : List Alphabet) (x : Node)
    (hx : x ∈ (entries f w).map Prod.fst) : (spec f).valid w x := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
  obtain ⟨mem, bound⟩ := ((output_good f w).2 p hp).1
  refine ⟨Nat.succ_pos _, List.idxOf_lt_length_iff.mpr mem, ?_, bound⟩
  change p.1.coords.length = (untag (shapes f) (tag (shapes f) p.1.shape)).coords.length
  rw [untag_tag mem, Addr.shape_length]

private theorem fold_exists (xs : List X) (p : X → Bool) :
    xs.foldr (fun x acc => p x || acc) false = true ↔ ∃ x ∈ xs, p x = true := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih]

private theorem find_correct (f : Polyregular) (w : List Alphabet) (x : Node)
    (h : (spec f).valid w x) (test : Alphabet → Bool) :
    evalTuple (find f x.tag test) w x.coords ↔
      ∃ e ∈ entries f w, e.1 = x ∧ test e.2 = true := by
  let s := shapes f
  let T := probeAt s x.tag (arity s x.tag) 0
  have bit (e) (he : e ∈ output f w) :
      T.run w x.coords e.1 = true ↔ node s e.1 = x := by
    have hb := probeAt_run ((output_good f w).2 e he).1.1 w x.tag (arity s x.tag) [] x.coords [] h.2.2.1
      (by simp only [List.length_nil, Nat.zero_add]; exact Nat.le_of_eq h.2.2.1)
    simpa only [List.nil_append, List.append_nil, List.length_nil] using hb
  rw [find, query_correct]
  change ((output f w).foldr (fun e acc => (T.run w x.coords e.1 && test (decode e.2)) || acc) false) = true ↔ _
  rw [fold_exists (output f w) (fun e => T.run w x.coords e.1 && test (decode e.2))]
  simp only [entries, List.mem_map, Bool.and_eq_true]
  constructor
  · rintro ⟨e, he, b, t⟩
    exact ⟨_, ⟨e, he, rfl⟩, (bit _ he).mp b, t⟩
  · rintro ⟨_, ⟨e, he, rfl⟩, eq, t⟩
    exact ⟨e, he, (bit _ he).mpr eq, t⟩

private theorem selected_iff (f : Polyregular) (w : List Alphabet) (x : Node) :
    x ∈ (entries f w).map Prod.fst ↔ (spec f).selected w x := by
  constructor
  · intro hx
    have h := valid_entry f w x hx
    obtain ⟨e, he, eq⟩ := List.mem_map.mp hx
    exact ⟨h, (find_correct f w x h (fun _ => true)).mpr ⟨e, he, eq, rfl⟩⟩
  · rintro ⟨h, yes⟩
    obtain ⟨e, he, eq, _⟩ := (find_correct f w x h (fun _ => true)).mp yes
    exact List.mem_map.mpr ⟨e, he, eq⟩

private theorem label_iff (f : Polyregular) (w : List Alphabet) (x : Node) (b : Alphabet)
    (hx : x ∈ (entries f w).map Prod.fst) :
    (spec f).hasLabel w x b ↔
      ((entries f w).map Prod.snd)[((entries f w).map Prod.fst).idxOf x]? = some b := by
  have find := find_correct f w x (valid_entry f w x hx) (fun a => decide (a = b))
  apply find.trans
  let es := entries f w
  have lt := List.idxOf_lt_length_iff.mpr hx
  constructor
  · rintro ⟨e, he, rfl, eq⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
    have hn : i < (es.map Prod.fst).length := by simpa [es] using hi
    have rank : (es.map Prod.fst).idxOf es[i].1 = i := by
      simpa only [List.getElem_map] using idxOf_eq_of_get _ (distinct f w) i hn
    rw [rank, List.getElem?_map, List.getElem?_eq_getElem hi]
    exact congrArg some (of_decide_eq_true eq)
  · intro eq
    rw [List.getElem?_map] at eq
    have he : (es.map Prod.fst).idxOf x < es.length := by simpa [es] using lt
    rw [List.getElem?_eq_getElem he, Option.map_some, Option.some.injEq] at eq
    refine ⟨_, List.getElem_mem he, ?_, decide_eq_true eq⟩
    simpa only [List.getElem_map] using List.getElem_idxOf lt

private def ranks (x y : Node) (ns : List Node) :=
  ns.foldr (fun z => orderStep (decide (z = x), decide (z = y))) (false, false)

/-- In a right-to-left scan the first bit records whether y has been seen,
and the second records whether x has been encountered strictly to its left. -/
private theorem ranks_iff (x y : Node) (ns : List Node) (nd : ns.Nodup) :
    ((ranks x y ns).1 = true ↔ y ∈ ns) ∧
    ((ranks x y ns).2 = true ↔ x ∈ ns ∧ y ∈ ns ∧ ns.idxOf x < ns.idxOf y) := by
  induction ns with
  | nil => simp [ranks]
  | cons z ns ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    obtain ⟨seen, less⟩ := ih tail
    change ((decide (z = y) || (ranks x y ns).1) = true ↔ _) ∧
      (((decide (z = x) && (ranks x y ns).1) || (ranks x y ns).2) = true ↔ _)
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, seen, less, List.mem_cons,
      List.idxOf_cons, beq_iff_eq]
    by_cases ex : z = x
    · subst x
      by_cases ey : z = y
      · subst y; simp [fresh]
      · simp [fresh, ey, Ne.symm ey]
    · by_cases ey : z = y
      · subst y; simp [fresh, ex]
      · simp [ex, Ne.symm ex, ey, Ne.symm ey]

private theorem fold_agree (xs : List X) (f g : X → Q → Q) (q : Q)
    (h : ∀ x ∈ xs, f x = g x) : xs.foldr f q = xs.foldr g q := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldr_cons, List.foldr_cons, h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

private theorem ordered_iff (f : Polyregular) (w : List Alphabet) (x y : Node)
    (hx : x ∈ (entries f w).map Prod.fst) (hy : y ∈ (entries f w).map Prod.fst) :
    (spec f).before w x y ↔
      ((entries f w).map Prod.fst).idxOf x < ((entries f w).map Prod.fst).idxOf y := by
  let s := shapes f
  let n := arity s x.tag + arity s y.tag
  let l := probeAt s x.tag n 0
  let r := probeAt s y.tag n (arity s x.tag)
  let ns := (entries f w).map Prod.fst
  have lx : x.coords.length = arity s x.tag := (valid_entry f w x hx).2.2.1
  have ly : y.coords.length = arity s y.tag := (valid_entry f w y hy).2.2.1
  have eq :
      (output f w).foldr (fun e => orderStep ((l.prod r).run w (x.coords ++ y.coords) e.1)) (false, false) =
        ranks x y ns := by
    simp only [ranks, ns, entries, List.foldr_map]
    apply fold_agree
    intro e he
    have mem := ((output_good f w).2 e he).1.1
    have left := probeAt_run mem w x.tag n [] x.coords y.coords lx (by simp [n, lx])
    have right := probeAt_run mem w y.tag n x.coords y.coords [] ly (by simp [n, lx, ly])
    simp only [List.nil_append, List.append_nil, List.length_nil] at left right
    rw [lx] at right
    have a : l.run w (x.coords ++ y.coords) e.1 = decide (node s e.1 = x) :=
      Bool.eq_iff_iff.mpr (left.trans (iff_of_eq decide_eq_true_eq.symm))
    have b : r.run w (x.coords ++ y.coords) e.1 = decide (node s e.1 = y) :=
      Bool.eq_iff_iff.mpr (right.trans (iff_of_eq decide_eq_true_eq.symm))
    rw [Probe.prod_run, a, b]
  change evalTuple (order f x.tag y.tag) w (x.coords ++ y.coords) ↔ _
  rw [order, query_correct]
  rw [eq, (ranks_iff x y ns (distinct f w)).2]
  exact ⟨fun h => h.2.2, fun lt => ⟨hx, hy, lt⟩⟩

/-- Compile all typed combinator expressions with binary word endpoints.
The interpretation uses an address shape for its tag and its input leaves
for its tuple. Both the formulas and the arity bound are executable. -/
def compile (f : Polyregular) : MSOPresentation (run f) where
  dimension := dim (shapes f)
  tags := (shapes f).length
  spec := spec f
  correct w := by
    refine ⟨⟨entries f w, distinct f w, selected_iff f w, ordered_iff f w, label_iff f w⟩, ?_⟩
    change (entries f w).map Prod.snd = _
    rw [entries, List.map_map]
    exact output_word f w

end PolyregularChallenge.Origins
