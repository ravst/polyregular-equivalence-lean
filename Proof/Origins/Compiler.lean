import Proof.Origins.Preimages

namespace PolyregularChallenge.Origins.Obs

variable {P : Paint}

private def inverseFst (p : Obs P a A) (b : Ty) :
    Factor P (.prod a b) (fun u x => p.read u (eval (.fst a b) x)) :=
  let unused := trivial (P := P) b
  ⟨A × unused.State, .prod p unused.observe, Prod.fst, fun _ (_, _) => rfl⟩

private def inverseSnd (a : Ty) (q : Obs P b B) :
    Factor P (.prod a b) (fun u x => q.read u (eval (.snd a b) x)) :=
  let unused := trivial (P := P) a
  ⟨unused.State × B, .prod unused.observe q, Prod.snd, fun _ (_, _) => rfl⟩

private def inverseDistr (p : Obs P a A) (q : Obs P a B) (left : Obs P b C)
    (right : Obs P c D) :
    Factor P (.prod a (.sum b c))
      (fun u x => (Obs.sum (.prod p left) (.prod q right)).read u (eval (.distr a b c) x)) :=
  let both := together p q
  ⟨both.State × Sum C D, .prod both.observe (.sum left right),
    fun (v, s) => s.elim (fun l => .inl ((both.result v).1, l)) (fun r => .inr ((both.result v).2, r)),
    fun u (x, y) => by cases y <;> simp [read, eval, both.correct]⟩

private def inverseProdMap (f : PolyTerm a b) (g : PolyTerm c d)
    (p : Obs P b A) (q : Obs P d B)
    (left : Factor P a (fun u x => p.read u (eval f x))) (right : Factor P c (fun u x => q.read u (eval g x))) :
    Factor P (.prod a c) (fun u x => (Obs.prod p q).read u (eval (.prodMap f g) x)) :=
  ⟨left.State × right.State, .prod left.observe right.observe,
    fun (x, y) => (left.result x, right.result y),
    fun u (x, y) => by simp [read, eval, left.correct, right.correct]⟩

private def inverseSumMap (f : PolyTerm a b) (g : PolyTerm c d)
    (p : Obs P b A) (q : Obs P d B)
    (left : Factor P a (fun u x => p.read u (eval f x))) (right : Factor P c (fun u x => q.read u (eval g x))) :
    Factor P (.sum a c) (fun u x => (Obs.sum p q).read u (eval (.sumMap f g) x)) :=
  ⟨Sum left.State right.State, .sum left.observe right.observe,
    Sum.map left.result right.result,
    fun u x => by cases x <;> simp [read, eval, left.correct, right.correct]⟩

private def inverseMap (f : PolyTerm a b) (p : Obs P b A) (fd : FiniteData Q)
    (step : P.C → A → Q → Q) (init : Q) (entry : Factor P a (fun u x => p.read u (eval f x))) :
    Factor P (.list a) (fun u x => (Obs.list p fd step init).read u (eval (.map f) x)) :=
  ⟨Q, .list entry.observe fd (fun c x q => step c (entry.result x) q) init, id,
    fun u w => by simp [read, eval, List.foldr_map, entry.correct]⟩

private def inverseComp (f : PolyTerm a b) (g : PolyTerm b c) (p : Obs P c C)
    (after : Factor P b (fun u x => p.read u (eval g x)))
    (before : Factor P a (fun u x => after.observe.read u (eval f x))) :
    Factor P a (fun u x => p.read u (eval (.comp f g) x)) :=
  ⟨before.State, before.observe, after.result ∘ before.result, fun u x =>
    (congrArg after.result (before.correct u x)).trans (after.correct u (eval f x))⟩

/-- Every typed term has an executable backward translation of finite observations. -/
def preimage : {a b : Ty} → (f : PolyTerm a b) → {B : Type} → (o : Obs P b B) →
    Factor P a (fun u x => o.read u (eval f x))
  | _, _, .id _, _, o => ⟨_, o, id, fun _ _ => rfl⟩
  | _, _, .fst _ b, _, o => inverseFst o b
  | _, _, .snd a _, _, o => inverseSnd a o
  | _, _, .inl _ _, _, .sum p _ => ⟨_, p, Sum.inl, fun _ _ => rfl⟩
  | _, _, .inr _ _, _, .sum _ q => ⟨_, q, Sum.inr, fun _ _ => rfl⟩
  | _, _, .diag _, _, .prod p q => together p q
  | _, _, .codiag _, _, o => ⟨_, .sum o o, Sum.elim id id, fun _ x => by cases x <;> rfl⟩
  | _, _, .distr _ _ _, _, .sum (.prod p l) (.prod q r) => inverseDistr p q l r
  | _, _, .cons _, _, .list p fd step init => inverseCons p fd step init
  | _, _, .uncons _, _, .sum .unit (.prod head (.list p fd step init)) => inverseUncons head p fd step init
  | _, _, .reverse _, _, .list p fd step init => inverseReverse p fd step init
  | _, _, .concat _, _, .list p fd step init => inverseConcat p fd step init
  | _, _, .block _ _, _, .prod (.list p front headStep headInit)
      (.list (.prod sep (.list q row rowStep rowInit)) out outStep outInit) =>
    inverseBlock p q sep front row out headStep rowStep outStep headInit rowInit outInit
  | _, _, .pref g, _, .list p fd step init => inversePref g p fd step init
  | _, _, .splits _, _, .list (.prod (.list p left leftStep leftInit) (.list q right rightStep rightInit)) out outStep outInit =>
    inverseSplits p q left right out leftStep rightStep outStep leftInit rightInit outInit
  | _, _, .comp f g, _, o =>
    let after := preimage g o
    inverseComp f g o after (preimage f after.observe)
  | _, _, .prodMap f g, _, .prod p q => inverseProdMap f g p q (preimage f p) (preimage g q)
  | _, _, .sumMap f g, _, .sum p q => inverseSumMap f g p q (preimage f p) (preimage g q)
  | _, _, .map f, _, .list p fd step init => inverseMap f p fd step init (preimage f p)
termination_by structural _ _ f _ _ => f

end PolyregularChallenge.Origins.Obs
