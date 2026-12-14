import Proof.Origins.Bounds
import Proof.Origins.Observation
import Proof.MSO.Rank

namespace PolyregularChallenge.Origins

open PolyregularComparison.MSO

@[simp] theorem Addr.shape_length (p : Addr) : p.shape.coords.length = p.coords.length := by
  induction p <;> simp [shape, coords, *]

theorem Addr.ext {p q : Addr} (hs : p.shape = q.shape) (hc : p.coords = q.coords) : p = q := by
  induction p generalizing q with
  | input i => cases q <;> simp [shape, coords] at hs hc ⊢; exact hc
  | empty => cases q <;> simp [shape] at hs ⊢
  | pair x y l r =>
    cases q with
    | input | empty => contradiction
    | pair u v =>
      obtain ⟨hx, hy⟩ := Addr.pair.inj hs
      have len : x.coords.length = u.coords.length := by rw [← shape_length x, hx, shape_length]
      obtain ⟨a, b⟩ := List.append_inj (show x.coords ++ y.coords = u.coords ++ v.coords from hc) len
      rw [l hx a, r hy b]

/-- A test of an address whose leaves see the input's singleton tracks. -/
structure Probe (n : Nat) (B : Type) where
  paint : Paint
  feed : (Fin n → Bool) → paint.C
  answer : paint.C → B

def bitsAt (n : Nat) (w : List Alphabet) (cs : List Nat) (i : Nat) (j : Fin n) : Bool :=
  decide (valueAt w cs j.val = i)

namespace Probe

def run (T : Probe n B) (w : List Alphabet) (cs : List Nat) (p : Addr) : B :=
  T.answer (T.paint.shade (T.feed ∘ bitsAt n w cs) p)

def prod (T : Probe n B) (U : Probe n D) : Probe n (B × D) where
  paint := ⟨_, .prod T.paint.data U.paint.data, (T.paint.zero, U.paint.zero),
    fun x y => (T.paint.join x.1 y.1, U.paint.join x.2 y.2)⟩
  feed b := (T.feed b, U.feed b)
  answer x := (T.answer x.1, U.answer x.2)

private theorem prod_shade (T : Probe n B) (U : Probe n D) (v : Nat → Fin n → Bool) (p : Addr) :
    (T.prod U).paint.shade ((T.prod U).feed ∘ v) p =
      (T.paint.shade (T.feed ∘ v) p, U.paint.shade (U.feed ∘ v) p) := by
  induction p with
  | input | empty => rfl
  | pair x y l r => rw [Paint.shade, l, r]; rfl

@[simp] theorem prod_run (T : Probe n B) (U : Probe n D) (w : List Alphabet) (cs : List Nat) (p : Addr) :
    (T.prod U).run w cs p = (T.run w cs p, U.run w cs p) := by
  rw [run, prod_shade]; rfl

private def fork (T U : Probe n Bool) : Probe n Bool where
  paint := ⟨_, .prod FiniteData.bool (T.prod U).paint.data, (false, (T.prod U).paint.zero),
    fun x y => (T.answer x.2.1 && U.answer y.2.2, (T.prod U).paint.join x.2 y.2)⟩
  feed b := (false, (T.prod U).feed b)
  answer := Prod.fst

private theorem fork_shade (T U : Probe n Bool) (v : Nat → Fin n → Bool) (p : Addr) :
    ((T.fork U).paint.shade ((T.fork U).feed ∘ v) p).2 =
      (T.prod U).paint.shade ((T.prod U).feed ∘ v) p := by
  induction p with
  | input | empty => rfl
  | pair x y l r =>
    change (T.prod U).paint.join _ _ = (T.prod U).paint.join _ _
    exact (congrArg (fun z => (T.prod U).paint.join z _) l).trans (congrArg _ r)

private theorem fork_run (T U : Probe n Bool) (w : List Alphabet) (cs : List Nat) (x y : Addr) :
    (T.fork U).run w cs (.pair x y) = (T.run w cs x && U.run w cs y) := by
  let v := bitsAt n w cs
  let f := T.fork U
  change (T.answer (f.paint.shade (f.feed ∘ v) x).2.1 && U.answer (f.paint.shade (f.feed ∘ v) y).2.2) = _
  rw [fork_shade, fork_shade, prod_shade, prod_shade]
  rfl

private def seek (n : Nat) : Addr → Nat → Probe n Bool
  | .input k, i => ⟨⟨Bool, FiniteData.bool, false, fun _ _ => false⟩,
      fun b => if h : i < n then decide (k = 0) && b ⟨i, h⟩ else false, id⟩
  | .empty, _ => ⟨⟨Bool, FiniteData.bool, true, fun _ _ => false⟩, fun _ => false, id⟩
  | .pair l r, i => fork (seek n l i) (seek n r (i + l.coords.length))

private theorem seek_correct (n : Nat) (w : List Alphabet) (s p : Addr) (pre ys post : List Nat)
    (len : ys.length = s.coords.length) (bound : pre.length + ys.length ≤ n) :
    (seek n s pre.length).run w (pre ++ ys ++ post) p = true ↔ p.shape = s ∧ p.coords = ys := by
  induction s generalizing p pre ys post with
  | empty =>
    have e : ys = [] := List.length_eq_zero_iff.mp len
    subst ys
    cases p <;> simp [run, seek, Paint.shade, Addr.shape, Addr.coords]
  | input k =>
    obtain ⟨i, rfl⟩ := List.length_eq_one_iff.mp len
    have lt : pre.length < n := bound
    cases p <;> simp [run, seek, Paint.shade, Addr.shape, Addr.coords, lt, bitsAt, valueAt]
    exact and_congr eq_comm eq_comm
  | pair l r hl hr =>
    cases p with
    | empty | input => simp [run, seek, fork, Paint.shade, Addr.shape]
    | pair x y =>
      simp only [Addr.coords, List.length_append] at len
      let a := ys.take l.coords.length
      let b := ys.drop l.coords.length
      have la : a.length = l.coords.length := List.length_take_of_le (by omega)
      have lb : b.length = r.coords.length := by simp [b, len]
      have ab : a ++ b = ys := List.take_append_drop _ _
      have ht := hl x pre a (b ++ post) la (by omega)
      have hu := hr y (pre ++ a) b post lb (by rw [List.length_append]; omega)
      rw [List.length_append, la] at hu
      have eq : pre ++ a ++ (b ++ post) = pre ++ ys ++ post := by
        rw [← List.append_assoc, List.append_assoc pre a, ab]
      rw [eq] at ht
      rw [List.append_assoc pre a, ab] at hu
      rw [seek, fork_run, Bool.and_eq_true, ht, hu, Addr.shape, Addr.pair.injEq, Addr.coords]
      constructor
      · rintro ⟨⟨e, f⟩, g, h⟩
        exact ⟨⟨e, g⟩, by rw [f, h, ab]⟩
      · rintro ⟨⟨e, g⟩, eq⟩
        have lx : x.coords.length = a.length := by rw [la, ← e, Addr.shape_length]
        obtain ⟨f, h⟩ := List.append_inj (eq.trans ab.symm) lx
        exact ⟨⟨e, f⟩, g, h⟩

end Probe

def tag (s : List Addr) (p : Addr) := s.idxOf p + 1

def untag (s : List Addr) (q : Nat) := s[q - 1]?.getD .empty

theorem untag_tag {s : List Addr} {p : Addr} (hp : p ∈ s) : untag s (tag s p) = p := by
  have lt := List.idxOf_lt_length_iff.mpr hp
  simp [untag, tag, List.getElem?_eq_getElem lt, List.getElem_idxOf lt]

def node (s : List Addr) (p : Addr) : Node := ⟨tag s p.shape, p.coords⟩

def arity (s : List Addr) (q : Nat) := (untag s q).coords.length

/-- Check the canonical tag too, since the finite list of shapes may have duplicates. -/
def probeAt (s : List Addr) (q n start : Nat) : Probe n Bool :=
  let T := Probe.seek n (untag s q) start
  { T with answer := fun c => decide (tag s (untag s q) = q) && T.answer c }

theorem probeAt_run {s : List Addr} {p : Addr} (hp : p.shape ∈ s) (w : List Alphabet)
    (q n : Nat) (pre ys post : List Nat) (len : ys.length = arity s q) (bound : pre.length + ys.length ≤ n) :
    (probeAt s q n pre.length).run w (pre ++ ys ++ post) p = true ↔
      node s p = (⟨q, ys⟩ : Node) := by
  change (decide (tag s (untag s q) = q) &&
    (Probe.seek n (untag s q) pre.length).run w (pre ++ ys ++ post) p) = true ↔ _
  rw [Bool.and_eq_true, decide_eq_true_eq, Probe.seek_correct _ _ _ _ _ _ _ len bound]
  simp only [node, Node.mk.injEq]
  constructor
  · rintro ⟨h, e, c⟩; exact ⟨e.symm ▸ h, c⟩
  · rintro ⟨rfl, e⟩; rw [untag_tag hp]; exact ⟨rfl, rfl, e⟩

end PolyregularChallenge.Origins
