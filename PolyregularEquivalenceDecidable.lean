import Init

/-!
# Polyregular equivalence challenge

The term language follows Mikołaj Bojańczyk's *Transducers*, Definitions C.5.3
and D.4.1. The challenge concerns word-to-word functions over a binary alphabet.
-/

namespace PolyregularChallenge

inductive Alphabet where
  | A
  | B
  deriving DecidableEq, Repr

inductive Ty where
  | one
  | prod (a b : Ty)
  | sum (a b : Ty)
  | list (a : Ty)

@[reducible] def Ty.Elt : Ty → Type
  | .one => Unit
  | .prod a b => a.Elt × b.Elt
  | .sum a b => Sum a.Elt b.Elt
  | .list a => List a.Elt

inductive Ty.Finite : Ty → Prop where
  | one : Finite .one
  | prod : Finite a → Finite b → Finite (.prod a b)
  | sum : Finite a → Finite b → Finite (.sum a b)

structure FiniteGroup (g : Ty) where
  finite : g.Finite
  one : g.Elt
  mul : g.Elt → g.Elt → g.Elt
  inv : g.Elt → g.Elt
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  inv_mul : ∀ a, mul (inv a) a = one
  mul_inv : ∀ a, mul a (inv a) = one

def blocks : List (Sum α β) → List α × List (β × List α)
  | [] => ([], [])
  | .inl a :: w =>
      let (head, rest) := blocks w
      (a :: head, rest)
  | .inr b :: w =>
      let (head, rest) := blocks w
      ([], (b, head) :: rest)

def prefixProducts (mul : α → α → α) (acc : α) : List α → List α
  | [] => []
  | x :: xs =>
      let next := mul acc x
      next :: prefixProducts mul next xs

/-- The regular atomic terms and combinators, extended with all prefix/suffix cuts. -/
inductive PolyTerm : Ty → Ty → Type where
  | id (a : Ty) : PolyTerm a a
  | fst (a b : Ty) : PolyTerm (.prod a b) a
  | snd (a b : Ty) : PolyTerm (.prod a b) b
  | inl (a b : Ty) : PolyTerm a (.sum a b)
  | inr (a b : Ty) : PolyTerm b (.sum a b)
  | diag (a : Ty) : PolyTerm a (.prod a a)
  | codiag (a : Ty) : PolyTerm (.sum a a) a
  | distr (a b c : Ty) : PolyTerm (.prod a (.sum b c)) (.sum (.prod a b) (.prod a c))
  | cons (a : Ty) : PolyTerm (.sum .one (.prod a (.list a))) (.list a)
  | uncons (a : Ty) : PolyTerm (.list a) (.sum .one (.prod a (.list a)))
  | reverse (a : Ty) : PolyTerm (.list a) (.list a)
  | concat (a : Ty) : PolyTerm (.list (.list a)) (.list a)
  | block (a b : Ty) : PolyTerm (.list (.sum a b)) (.prod (.list a) (.list (.prod b (.list a))))
  | pref (group : FiniteGroup g) : PolyTerm (.list g) (.list g)
  | splits (a : Ty) : PolyTerm (.list a) (.list (.prod (.list a) (.list a)))
  | comp : PolyTerm a b → PolyTerm b c → PolyTerm a c
  | prodMap : PolyTerm a b → PolyTerm c d → PolyTerm (.prod a c) (.prod b d)
  | sumMap : PolyTerm a b → PolyTerm c d → PolyTerm (.sum a c) (.sum b d)
  | map : PolyTerm a b → PolyTerm (.list a) (.list b)

def PolyTerm.eval : {a b : Ty} → PolyTerm a b → a.Elt → b.Elt
  | _, _, .id _ => fun x => x
  | _, _, .fst _ _ => Prod.fst
  | _, _, .snd _ _ => Prod.snd
  | _, _, .inl _ _ => Sum.inl
  | _, _, .inr _ _ => Sum.inr
  | _, _, .diag _ => fun x => (x, x)
  | _, _, .codiag _ => Sum.elim (fun x => x) (fun x => x)
  | _, _, .distr _ _ _ => fun (x, y) =>
      Sum.elim (fun l => .inl (x, l)) (fun r => .inr (x, r)) y
  | _, _, .cons _ => Sum.elim (fun _ => []) (fun (x, xs) => x :: xs)
  | _, _, .uncons _ => fun
      | [] => .inl ()
      | x :: xs => .inr (x, xs)
  | _, _, .reverse _ => List.reverse
  | _, _, .concat _ => List.flatten
  | _, _, .block _ _ => blocks
  | _, _, .pref group => prefixProducts group.mul group.one
  | _, _, .splits _ => fun w =>
      (List.range (w.length + 1)).reverse.map (fun i => (w.take i, w.drop i))
  | _, _, .comp f g => fun x => g.eval (f.eval x)
  | _, _, .prodMap f g => fun (x, y) => (f.eval x, g.eval y)
  | _, _, .sumMap f g => Sum.map f.eval g.eval
  | _, _, .map f => List.map f.eval

/-- The two letters are represented inside terms by a sum of two units. -/
abbrev letter : Ty := .sum .one .one

/-- A combinator expression defining a function from binary words to binary words. -/
abbrev Polyregular := PolyTerm (.list letter) (.list letter)

def run (f : Polyregular) (w : List Alphabet) : List Alphabet :=
  let encoded := w.map fun
    | .A => Sum.inl ()
    | .B => Sum.inr ()
  (f.eval encoded).map (Sum.elim (fun _ => .A) (fun _ => .B))

def horizon (f g : Polyregular) : Nat := by sorry

theorem eq_of_agree_to_horizon (f g : Polyregular)
    (agree : ∀ w : List Alphabet, w.length ≤ horizon f g → run f w = run g w) :
    run f = run g := by
  sorry

end PolyregularChallenge
