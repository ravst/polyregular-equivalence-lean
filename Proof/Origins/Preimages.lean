import Proof.Origins.Observation

namespace PolyregularChallenge.Origins.Obs

variable {P : Paint}

/-- A row of a flattened list must supply its action for each possible parent colour. -/
private def row (p : Obs P a A) (fd : FiniteData Q) (step : P.C → A → Q → Q) :
    Obs P (.list a) (P.C → Q → Q) :=
  .list p (.functions P.data (.functions fd fd)) (fun d x k c q => step (P.join c d) x (k c q)) (fun _ => id)

private theorem row_read (p : Obs P a A) (fd : FiniteData Q) (step : P.C → A → Q → Q)
    (u : Nat → P.C) (xs : Val (.list a)) (r : Addr) (q : Q) :
    (row p fd step).read u xs (P.shade u r) q =
      (xs.map (fun x => (Addr.pair r x.1, x.2))).foldr
        (fun x => step (P.shade u x.1) (p.read u x.2)) q := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (step (P.join (P.shade u r) (P.shade u x.1)) (p.read u x.2)) ih

def inverseConcat (p : Obs P a A) (fd : FiniteData Q) (step : P.C → A → Q → Q) (init : Q) :
    Factor P (.list (.list a)) (fun u xs => (Obs.list p fd step init).read u (flatten xs)) :=
  ⟨Q, .list (row p fd step) fd (fun c k q => k c q) init, id, fun u xs => by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      change (row p fd step).read u x.2 (P.shade u x.1)
        ((Obs.list (row p fd step) fd (fun c k q => k c q) init).read u xs) = _
      rw [row_read]
      simp only [id_eq, read, flatten, List.flatMap_cons, List.foldr_append] at ih ⊢
      rw [ih]⟩

private def reverseAction (p : Obs P a A) (fd : FiniteData Q) (step : P.C → A → Q → Q) :
    Obs P (.list a) (Q → Q) := .list p (.functions fd fd) (fun c x k q => k (step c x q)) id

private theorem reverseAction_read (p : Obs P a A) (fd : FiniteData Q) (step : P.C → A → Q → Q)
    (u : Nat → P.C) (xs : Val (.list a)) (q : Q) :
    (reverseAction p fd step).read u xs q =
      xs.reverse.foldr (fun x => step (P.shade u x.1) (p.read u x.2)) q := by
  induction xs generalizing q with
  | nil => rfl
  | cons x xs ih =>
    change (reverseAction p fd step).read u xs (step (P.shade u x.1) (p.read u x.2) q) = _
    rw [ih, List.reverse_cons, List.foldr_append]
    rfl

def inverseReverse (p : Obs P a A) (fd : FiniteData Q) (step : P.C → A → Q → Q) (init : Q) :
    Factor P (.list a) (fun u w => (Obs.list p fd step init).read u w.reverse) :=
  ⟨Q → Q, reverseAction p fd step, fun k => k init, fun u w => reverseAction_read p fd step u w init⟩

def inverseCons (p : Obs P a A) (fd : FiniteData Q) (step : P.C → A → Q → Q) (init : Q) :
    Factor P (.sum .one (.prod a (.list a))) (fun u x =>
      (Obs.list p fd step init).read u (eval (.cons a) x)) :=
  ⟨Sum Unit (A × Q), .sum .unit (.prod p (.list p fd (fun c => step (P.join P.zero c)) init)),
    fun x => x.elim (fun _ => init) (fun (hd, tl) => step P.zero hd tl), fun u x => by
      cases x with
      | inl => rfl
      | inr x => cases x; simp [read, eval, cons, List.foldr_map, fresh, Paint.shade]⟩

private def headTail (head : Obs P a H) (p : Obs P a A) (fd : FiniteData Q)
    (step : P.C → A → Q → Q) (init : Q) (combined : Factor P a (fun u x => (head.read u x, p.read u x))) :
    Obs P (.list a) (Option (H × Q) × Q) :=
  .list combined.observe (.prod (.option (.prod head.finite fd)) fd)
    (fun c x acc => (some ((combined.result x).1, acc.2), step c (combined.result x).2 acc.2)) (none, init)

private theorem headTail_all (head : Obs P a H) (p : Obs P a A) (fd : FiniteData Q)
    (step : P.C → A → Q → Q) (init : Q) (combined : Factor P a (fun u x => (head.read u x, p.read u x)))
    (u : Nat → P.C) (xs : Val (.list a)) :
    ((headTail head p fd step init combined).read u xs).2 = (Obs.list p fd step init).read u xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change step (P.shade u x.1) (combined.result (combined.observe.read u x.2)).2
      ((headTail head p fd step init combined).read u xs).2 = _
    rw [combined.correct, ih]
    rfl

def inverseUncons (head : Obs P a H) (p : Obs P a A) (fd : FiniteData Q) (step : P.C → A → Q → Q) (init : Q) :
    Factor P (.list a) (fun u w => (Obs.sum .unit (.prod head (.list p fd step init))).read u
      (eval (.uncons a) w)) :=
  let combined := together head p
  ⟨Option (H × Q) × Q, headTail head p fd step init combined,
    fun v => v.1.elim (.inl ()) Sum.inr, fun u xs => by
      cases xs with
      | nil => rfl
      | cons x xs =>
        change Sum.inr ((combined.result (combined.observe.read u x.2)).1,
          ((headTail head p fd step init combined).read u xs).2) = _
        rw [combined.correct, headTail_all]
        rfl⟩

/-- On a finite type there are no list cells, so the colour assignment is irrelevant. -/
private theorem finite_read (fin : a.Finite) (p : Obs P a A) (u v : Nat → P.C) (x : Val a) :
    p.read u x = p.read v x := by
  induction fin generalizing A with
  | one => cases p; rfl
  | prod _ _ l r => cases p; cases x; simp [read, l _ _, r _ _]
  | sum _ _ l r => cases p; cases x <;> simp [read, l _ _, r _ _]

private def prefAction (g : FiniteGroup a) (p : Obs P a A) (fd : FiniteData Q) (step : P.C → A → Q → Q)
    (init : Q) (exactObs : Obs P a a.Elt) : Obs P (.list a) (a.Elt → Q) :=
  .list exactObs (.functions exactObs.finite fd)
    (fun c x k q => let next := g.mul q x
                    step c (p.read (fun _ => P.zero) (embed (a := a) next)) (k next)) (fun _ => init)

private theorem prefAction_read (g : FiniteGroup a) (p : Obs P a A) (fd : FiniteData Q)
    (step : P.C → A → Q → Q) (init : Q) (u : Nat → P.C) (xs : Val (.list a)) (q : a.Elt) :
    (prefAction g p fd step init (exactValue a g.finite)).read u xs q =
      (Obs.list p fd step init).read u (scan g q xs) := by
  induction xs generalizing q with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨r, x⟩ := x
    let next := g.mul q ((exactValue a g.finite).read u x)
    change step (P.shade u r) (p.read (fun _ => P.zero) (embed (a := a) next))
      ((prefAction g p fd step init (exactValue a g.finite)).read u xs next) = _
    dsimp only [next]
    rw [exactValue_read, ih, finite_read g.finite p _ u]
    rfl

def inversePref (g : FiniteGroup a) (p : Obs P a A) (fd : FiniteData Q) (step : P.C → A → Q → Q) (init : Q) :
    Factor P (.list a) (fun u w => (Obs.list p fd step init).read u (eval (.pref g) w)) :=
  ⟨a.Elt → Q, prefAction g p fd step init (exactValue a g.finite), fun k => k g.one,
    fun u w => prefAction_read g p fd step init u w g.one⟩

private def blockSummary (p : Obs P a A) (q : Obs P a B) (sep : Obs P b C)
    (front : FiniteData R) (row : FiniteData S) (out : FiniteData Q)
    (headStep : P.C → A → R → R) (rowStep : P.C → B → S → S) (outStep : P.C → (C × S) → Q → Q)
    (headInit : R) (rowInit : S) (outInit : Q) (both : Factor P a (fun u x => (p.read u x, q.read u x))) :
    Obs P (.list (.sum a b)) (R × S × Q) :=
  .list (.sum both.observe sep) (.prod front (.prod row out))
    (fun c x (h, r, acc) => match x with
      | .inl a => (headStep c (both.result a).1 h, rowStep c (both.result a).2 r, acc)
      | .inr b => (headInit, rowInit, outStep c (b, r) acc))
    (headInit, rowInit, outInit)

private theorem blockSummary_read (p : Obs P a A) (q : Obs P a B) (sep : Obs P b C)
    (front : FiniteData R) (row : FiniteData S) (out : FiniteData Q)
    (headStep : P.C → A → R → R) (rowStep : P.C → B → S → S) (outStep : P.C → (C × S) → Q → Q)
    (headInit : R) (rowInit : S) (outInit : Q) (both : Factor P a (fun u x => (p.read u x, q.read u x)))
    (u : Nat → P.C) (xs : Val (.list (.sum a b))) :
    (blockSummary p q sep front row out headStep rowStep outStep headInit rowInit outInit both).read u xs =
      let (head, rows) := block xs
      ((Obs.list p front headStep headInit).read u head,
       (Obs.list q row rowStep rowInit).read u head,
       (Obs.list (.prod sep (.list q row rowStep rowInit)) out outStep outInit).read u rows) := by
  induction xs with
  | nil => rfl
  | cons v xs ih =>
    let obs := blockSummary p q sep front row out headStep rowStep outStep headInit rowInit outInit both
    obtain ⟨r, v⟩ := v
    cases v with
    | inl x =>
      change (let (h, f, acc) := obs.read u xs
        (headStep (P.shade u r) (both.result (both.observe.read u x)).1 h,
          rowStep (P.shade u r) (both.result (both.observe.read u x)).2 f, acc)) = _
      rw [both.correct, ih]
      rfl
    | inr y =>
      change (headInit, rowInit, outStep (P.shade u r) (sep.read u y, (obs.read u xs).2.1) (obs.read u xs).2.2) = _
      rw [ih]
      rfl

def inverseBlock (p : Obs P a A) (q : Obs P a B) (sep : Obs P b C)
    (front : FiniteData R) (row : FiniteData S) (out : FiniteData Q)
    (headStep : P.C → A → R → R) (rowStep : P.C → B → S → S) (outStep : P.C → (C × S) → Q → Q)
    (headInit : R) (rowInit : S) (outInit : Q) :
    Factor P (.list (.sum a b)) (fun u w => (Obs.prod (.list p front headStep headInit)
      (.list (.prod sep (.list q row rowStep rowInit)) out outStep outInit)).read u (block w)) :=
  let both := together p q
  ⟨R × S × Q, blockSummary p q sep front row out headStep rowStep outStep headInit rowInit outInit both,
    fun v => (v.1, v.2.2), fun u xs => by rw [blockSummary_read]; rfl⟩

/-- Summarise all cuts at once. The second component takes the effect of
the prefix still to be read and the state following all the rows. -/
private def splitSummary (p : Obs P a A) (q : Obs P a B)
    (left : FiniteData L) (right : FiniteData R) (out : FiniteData Q)
    (leftStep : P.C → A → L → L) (rightStep : P.C → B → R → R) (outStep : P.C → (L × R) → Q → Q)
    (leftInit : L) (rightInit : R) (both : Factor P a (fun u x => (p.read u x, q.read u x))) :
    Obs P (.list a) (R × ((L → L) → Q → Q)) :=
  .list both.observe (.prod right (.functions (.functions left left) (.functions out out)))
    (fun c x (r, k) =>
      let (p, q) := both.result x
      let newR := rightStep c q r
      (newR, fun l acc => k (l ∘ leftStep c p) (outStep (P.join P.zero c) (l leftInit, newR) acc)))
    (rightInit, fun l acc => outStep P.zero (l leftInit, rightInit) acc)

private theorem splitSummary_read (p : Obs P a A) (q : Obs P a B)
    (left : FiniteData L) (right : FiniteData R) (out : FiniteData Q)
    (leftStep : P.C → A → L → L) (rightStep : P.C → B → R → R) (outStep : P.C → (L × R) → Q → Q)
    (leftInit : L) (rightInit : R) (both : Factor P a (fun u x => (p.read u x, q.read u x)))
    (u : Nat → P.C) (xs : Val (.list a)) :
    (splitSummary p q left right out leftStep rightStep outStep leftInit rightInit both).read u xs =
      ((Obs.list q right rightStep rightInit).read u xs, fun l acc => (cuts xs).foldr
        (fun v acc => outStep (P.shade u v.1) (l ((Obs.list p left leftStep leftInit).read u v.2.1),
          (Obs.list q right rightStep rightInit).read u v.2.2) acc) acc) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    let summary := splitSummary p q left right out leftStep rightStep outStep leftInit rightInit both
    let c := P.shade u x.1
    change (let (r, k) := summary.read u xs
      let (p', q') := both.result (both.observe.read u x.2)
      let next := rightStep c q' r
      (next, fun l acc => k (l ∘ leftStep c p') (outStep (P.join P.zero c) (l leftInit, next) acc))) = _
    rw [ih, both.correct, cuts]
    refine Prod.ext rfl ?_
    funext l acc
    simp [List.foldr_append, List.foldr_map, Obs.read, c, fresh, Paint.shade]

def inverseSplits (p : Obs P a A) (q : Obs P a B)
    (left : FiniteData L) (right : FiniteData R) (out : FiniteData Q)
    (leftStep : P.C → A → L → L) (rightStep : P.C → B → R → R) (outStep : P.C → (L × R) → Q → Q)
    (leftInit : L) (rightInit : R) (outInit : Q) :
    Factor P (.list a) (fun u w => (Obs.list (.prod (.list p left leftStep leftInit)
      (.list q right rightStep rightInit)) out outStep outInit).read u (cuts w)) :=
  let both := together p q
  ⟨R × ((L → L) → Q → Q), splitSummary p q left right out leftStep rightStep outStep leftInit rightInit both,
    fun v => v.2 id outInit, fun u xs => by rw [splitSummary_read]; rfl⟩

end PolyregularChallenge.Origins.Obs
