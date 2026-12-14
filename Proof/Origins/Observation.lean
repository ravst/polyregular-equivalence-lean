import Proof.Origins.Values
import Proof.FiniteData

namespace PolyregularChallenge.Origins

/-- A finite bottom-up computation on addresses. During the backward
translation, every list scan sees only the colour of the current cell. -/
structure Paint where
  C : Type
  data : FiniteData C
  zero : C
  join : C → C → C

def Paint.shade (P : Paint) (u : Nat → P.C) : Addr → P.C
  | .input i => u i
  | .empty => P.zero
  | .pair x y => P.join (P.shade u x) (P.shade u y)

variable {P : Paint}

inductive Obs (P : Paint) : Ty → Type → Type 1 where
  | unit : Obs P .one Unit
  | prod : Obs P a A → Obs P b B → Obs P (.prod a b) (A × B)
  | sum : Obs P a A → Obs P b B → Obs P (.sum a b) (Sum A B)
  | list : Obs P a A → FiniteData Q → (P.C → A → Q → Q) → Q → Obs P (.list a) Q

namespace Obs

def read (u : Nat → P.C) : {a : Ty} → {A : Type} → Obs P a A → Val a → A
  | .one, _, .unit => id
  | .prod _ _, _, .prod l r => fun (a, b) => (l.read u a, r.read u b)
  | .sum _ _, _, .sum l r => Sum.map (l.read u) (r.read u)
  | .list _, _, .list item _ step init =>
    fun xs => xs.foldr (fun x q => step (P.shade u x.1) (item.read u x.2) q) init

def finite : {a : Ty} → {A : Type} → (o : Obs P a A) → FiniteData A
  | _, _, .unit => .unit
  | _, _, .prod a b => .prod a.finite b.finite
  | _, _, .sum a b => .sum a.finite b.finite
  | _, _, .list _ data _ _ => data

/-- A new finite observation and an executable decoder for its result. -/
structure Factor (P : Paint) (a : Ty) (f : (Nat → P.C) → Val a → B) where
  State : Type
  observe : Obs P a State
  result : State → B
  correct : ∀ u x, result (observe.read u x) = f u x

def trivial : (a : Ty) → Factor P a (fun _ _ => ())
  | .one => ⟨Unit, .unit, id, fun _ _ => Subsingleton.elim _ _⟩
  | .prod a b =>
    let x := trivial a
    let y := trivial b
    ⟨x.State × y.State, .prod x.observe y.observe, fun _ => (), fun _ _ => rfl⟩
  | .sum a b =>
    let x := trivial a
    let y := trivial b
    ⟨Sum x.State y.State, .sum x.observe y.observe, fun _ => (), fun _ _ => rfl⟩
  | .list a =>
    let x := trivial a
    ⟨Unit, .list x.observe .unit (fun _ _ _ => ()) (), fun _ => (), fun _ _ => rfl⟩

private theorem foldr_pair (f : A → B → B) (g : A → C → C) (xs : List A) (b : B) (c : C) :
    xs.foldr (fun x acc => (f x acc.1, g x acc.2)) (b, c) = (xs.foldr f b, xs.foldr g c) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

private def togetherProd (a : Obs P p A) (b : Obs P q B)
    (c : Obs P p C) (d : Obs P q D)
    (ac : Factor P p (fun u x => (a.read u x, c.read u x))) (bd : Factor P q (fun u x => (b.read u x, d.read u x))) :
    Factor P (.prod p q) (fun u x => ((Obs.prod a b).read u x, (Obs.prod c d).read u x)) :=
  ⟨ac.State × bd.State, .prod ac.observe bd.observe,
    fun (x, y) => (((ac.result x).1, (bd.result y).1), ((ac.result x).2, (bd.result y).2)),
    fun u (x, y) => by simp [read, ac.correct, bd.correct]⟩

private def togetherSum (a : Obs P p A) (b : Obs P q B)
    (c : Obs P p C) (d : Obs P q D)
    (ac : Factor P p (fun u x => (a.read u x, c.read u x))) (bd : Factor P q (fun u x => (b.read u x, d.read u x))) :
    Factor P (.sum p q) (fun u x => ((Obs.sum a b).read u x, (Obs.sum c d).read u x)) :=
  ⟨Sum ac.State bd.State, .sum ac.observe bd.observe,
    fun v => match v with
      | .inl x => (.inl (ac.result x).1, .inl (ac.result x).2)
      | .inr y => (.inr (bd.result y).1, .inr (bd.result y).2),
    fun u v => by cases v <;> simp [read, ac.correct, bd.correct]⟩

private def togetherList (a : Obs P p A) (b : Obs P p B)
    (fd : FiniteData Q) (gd : FiniteData R) (f : P.C → A → Q → Q) (g : P.C → B → R → R) (x : Q) (y : R)
    (ab : Factor P p (fun u x => (a.read u x, b.read u x))) :
    Factor P (.list p) (fun u w => ((Obs.list a fd f x).read u w, (Obs.list b gd g y).read u w)) :=
  ⟨Q × R, .list ab.observe (.prod fd gd) (fun c v acc => (f c (ab.result v).1 acc.1, g c (ab.result v).2 acc.2)) (x, y),
    id, fun u xs => by simp [read, ab.correct, foldr_pair]⟩

/-- Refine two observations so that both of their answers are available. -/
def together : {a : Ty} → {A B : Type} → (p : Obs P a A) → (q : Obs P a B) →
    Factor P a (fun u x => (p.read u x, q.read u x))
  | .one, _, _, .unit, .unit => ⟨Unit, .unit, fun a => (a, a), fun _ _ => rfl⟩
  | .prod p q, _, _, .prod a b, .prod c d => togetherProd a b c d (@together p _ _ a c) (@together q _ _ b d)
  | .sum p q, _, _, .sum a b, .sum c d => togetherSum a b c d (@together p _ _ a c) (@together q _ _ b d)
  | .list p, _, _, .list a fd f x, .list b gd g y => togetherList a b fd gd f g x y (@together p _ _ a b)

/-- Observe every element of a type generated using unit, products and sums. -/
def exactValue : (a : Ty) → a.Finite → Obs P a a.Elt
  | .one, _ => .unit
  | .prod a b, h => .prod (exactValue a (by cases h; assumption)) (exactValue b (by cases h; assumption))
  | .sum a b, h => .sum (exactValue a (by cases h; assumption)) (exactValue b (by cases h; assumption))
  | .list _, h => False.elim (by cases h)

@[simp] theorem exactValue_read (u : Nat → P.C) (a : Ty) (h : a.Finite) (x : Val a) : (exactValue (P := P) a h).read u x = erase (a := a) x := by
  induction a with
  | one => rfl
  | prod a b ia ib => rcases x with ⟨x, y⟩; simp [exactValue, read, erase, ia, ib]
  | sum a b ia ib => cases x <;> simp [exactValue, read, erase, ia, ib]
  | list a _ => cases h

end Obs

end PolyregularChallenge.Origins
