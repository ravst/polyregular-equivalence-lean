import CombinatorDefinitions

/-!
The operations interpreted here follow Mikołaj Bojańczyk's *Transducers*,
Definitions C.5.3 and D.4.1 (see the source links in the README).
The challenge calls the book formalization's `split` operation `block`
and reserves `splits` for the list of all prefix/suffix cuts.

For the encoding and induction on list functions, see Bojańczyk, Daviaud
and Krishna, *Regular and First-Order List Functions*, §§4 and 6. The
single-use variant is explained, for example, in Stefański, §4.2.5, Lemma 85.
Here the type records nesting. A local address distinguishes sibling cells,
and flattening pairs a row address with a cell address.
-/
namespace PolyregularChallenge.Origins

inductive Addr where
  | input (i : Nat)
  | empty
  | pair (left right : Addr)
  deriving DecidableEq

@[reducible] def Val : Ty → Type
  | .one => Unit
  | .prod a b => Val a × Val b
  | .sum a b => Sum (Val a) (Val b)
  | .list a => List (Addr × Val a)

def erase : {a : Ty} → Val a → a.Elt
  | .one => id
  | .prod a b => Prod.map (@erase a) (@erase b)
  | .sum a b => Sum.map (@erase a) (@erase b)
  | .list a => List.map (fun x => erase (a := a) x.2)

def embed : {a : Ty} → a.Elt → Val a
  | .one => id
  | .prod a b => Prod.map (@embed a) (@embed b)
  | .sum a b => Sum.map (@embed a) (@embed b)
  | .list a => List.map (fun x => (.empty, embed (a := a) x))

@[simp] theorem erase_embed (a : Ty) (x : a.Elt) : erase (a := a) (embed (a := a) x) = x := by
  induction a with
  | one => rfl
  | prod _ _ l r => cases x; simp [erase, embed, l, r]
  | sum _ _ l r => cases x <;> simp [erase, embed, l, r]
  | list _ ih => simp [erase, embed, List.map_map, Function.comp_def, ih]

def fresh (p : Addr) := Addr.pair .empty p

def cons (x : X) (xs : List (Addr × X)) :=
  (Addr.empty, x) :: xs.map (fun e => (fresh e.1, e.2))

def flatten (rows : List (Addr × List (Addr × X))) :=
  rows.flatMap fun r => r.2.map fun e => (Addr.pair r.1 e.1, e.2)

def block : List (Addr × Sum X Y) → List (Addr × X) × List (Addr × Y × List (Addr × X))
  | [] => ([], [])
  | (p, .inl x) :: xs =>
    let (front, rows) := block xs
    ((p, x) :: front, rows)
  | (p, .inr y) :: xs =>
    let (front, rows) := block xs
    ([], (p, y, front) :: rows)

def scan (g : FiniteGroup a) (q : a.Elt) : List (Addr × Val a) → List (Addr × Val a)
  | [] => []
  | (p, x) :: xs =>
    let next := g.mul q (erase (a := a) x)
    (p, embed (a := a) next) :: scan g next xs

/-- Cut order is longest prefix first. The last boundary of the input
has a nullary name, including when the input is empty. -/
def cuts : List (Addr × X) → List (Addr × List (Addr × X) × List (Addr × X))
  | [] => [(.empty, [], [])]
  | x :: xs => (cuts xs).map (fun c => (c.1, x :: c.2.1, c.2.2)) ++ [(fresh x.1, [], x :: xs)]

def eval : {a b : Ty} → PolyTerm a b → Val a → Val b
  | _, _, .id _ => id
  | _, _, .fst _ _ => Prod.fst
  | _, _, .snd _ _ => Prod.snd
  | _, _, .inl _ _ => Sum.inl
  | _, _, .inr _ _ => Sum.inr
  | _, _, .diag _ => fun x => (x, x)
  | _, _, .codiag _ => Sum.elim id id
  | _, _, .distr _ _ _ => fun (x, y) => y.elim (fun l => .inl (x, l)) (fun r => .inr (x, r))
  | _, _, .cons _ => Sum.elim (fun _ => []) (fun (x, xs) => cons x xs)
  | _, _, .uncons _ => fun
    | [] => .inl ()
    | x :: xs => .inr (x.2, xs)
  | _, _, .reverse _ => List.reverse
  | _, _, .concat _ => flatten
  | _, _, .block _ _ => block
  | _, _, .pref g => scan g g.one
  | _, _, .splits _ => cuts
  | _, _, .comp f g => eval g ∘ eval f
  | _, _, .prodMap f g => Prod.map (eval f) (eval g)
  | _, _, .sumMap f g => Sum.map (eval f) (eval g)
  | _, _, .map f => List.map (Prod.map id (eval f))

private theorem erase_block (a b : Ty) (w : Val (.list (.sum a b))) :
    erase (a := .prod (.list a) (.list (.prod b (.list a)))) (block w) =
    (PolyTerm.block a b).eval (erase (a := .list (.sum a b)) w) := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨p, x⟩ := x
    cases x with
    | inl x =>
      exact congrArg (fun (v : List a.Elt × List (b.Elt × List a.Elt)) =>
        (erase (a := a) x :: v.1, v.2)) ih
    | inr y =>
      exact congrArg (fun (v : List a.Elt × List (b.Elt × List a.Elt)) =>
        (([] : List a.Elt), (erase (a := b) y, v.1) :: v.2)) ih

private theorem erase_scan (g : FiniteGroup a) (w : Val (.list a)) :
    erase (a := .list a) (scan g g.one w) = (PolyTerm.pref g).eval (erase (a := .list a) w) := by
  simp only [PolyTerm.eval]
  generalize g.one = q
  induction w generalizing q with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨p, x⟩ := x
    rw [scan]
    change erase (a := a) (embed (a := a) (g.mul q (erase (a := a) x))) ::
      erase (a := .list a) (scan g (g.mul q (erase (a := a) x)) xs) = _
    rw [erase_embed, ih]
    rfl

private theorem splits_cons (a : Ty) (x : a.Elt) (xs : List a.Elt) :
    (PolyTerm.splits a).eval (x :: xs) =
      ((PolyTerm.splits a).eval xs).map (fun p => (x :: p.1, p.2)) ++ [([], x :: xs)] := by
  simp [PolyTerm.eval, List.range_succ_eq_map, List.map_map, Function.comp_def, ← List.map_reverse,
    List.take_succ_cons, List.drop_succ_cons]

private theorem erase_cuts (a : Ty) (w : Val (.list a)) :
    erase (a := .list (.prod (.list a) (.list a))) (cuts w) =
    (PolyTerm.splits a).eval (erase (a := .list a) w) := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    change _ = (PolyTerm.splits a).eval (erase (a := a) x.2 :: erase (a := .list a) xs)
    rw [splits_cons, ← ih]
    simp [cuts, erase, List.map_map, Function.comp_def]

theorem erase_eval (f : PolyTerm a b) (x : Val a) :
    erase (a := b) (eval f x) = f.eval (erase (a := a) x) := by
  induction f with
  | id | inl | inr | diag | fst | snd => rfl
  | codiag => cases x <;> rfl
  | distr => rcases x with ⟨x, y⟩; cases y <;> rfl
  | cons =>
    cases x with
    | inl => rfl
    | inr p => cases p; simp [eval, PolyTerm.eval, erase, cons, List.map_map, Function.comp_def]
  | uncons => cases x <;> rfl
  | reverse => exact List.map_reverse
  | concat => simp [eval, PolyTerm.eval, erase, flatten, List.map_map, Function.comp_def, List.flatMap_def]
  | block => exact erase_block _ _ x
  | pref g => exact erase_scan g x
  | splits => exact erase_cuts _ x
  | comp f g hf hg => exact (hg _).trans (congrArg g.eval (hf x))
  | prodMap _ _ hf hg => cases x; simp [eval, PolyTerm.eval, erase, hf, hg]
  | sumMap _ _ hf hg => cases x <;> simp [eval, PolyTerm.eval, erase, hf, hg]
  | map f hf => simp [eval, PolyTerm.eval, erase, List.map_map, Function.comp_def, hf]

end PolyregularChallenge.Origins
