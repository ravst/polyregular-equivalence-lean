import Proof.MSO.Queries

namespace PolyregularComparison.MSO

private abbrev Tracks (w : List A) := Nat → Fin w.length → Bool

private def traceWord (w : List A) (tracks : Tracks w) : List (Letter A) :=
  List.ofFn fun i : Fin w.length => (w[i.val], fun k => tracks k i)

private def bindTrack (bits : Fin w.length → Bool) (tracks : Tracks w) : Tracks w
  | 0 => bits
  | k + 1 => tracks k

private def mark (i : Fin n) : Fin n → Bool := fun j => decide (i = j)

private theorem filter_unique (i : Fin n) (xs : List (Fin n)) (nd : xs.Nodup) (mem : i ∈ xs) :
    xs.filter (mark i) = [i] := by
  induction xs with
  | nil => simp at mem
  | cons j xs ih =>
    by_cases h : i = j
    · subst j
      have empty : xs.filter (mark i) = [] := List.filter_eq_nil_iff.mpr fun k hk yes =>
        (List.nodup_cons.mp nd).1 ((of_decide_eq_true yes).symm ▸ hk)
      rw [List.filter_cons, show mark i i = true by simp [mark], ite_eq_left rfl, empty]
    · have mem' : i ∈ xs := (List.mem_cons.mp mem).resolve_left h
      rw [List.filter_cons, show mark i j = false by simp [mark, h], ite_eq_right Bool.false_ne_true]
      exact ih (List.nodup_cons.mp nd).2 mem'

private theorem filter_fin_single (i : Fin n) :
    ((List.ofFn (id : Fin n → Fin n)).filter (mark i)) = [i] := by
  refine filter_unique i _ ?_ (List.mem_ofFn.mpr ⟨i, rfl⟩)
  apply List.pairwise_iff_getElem.mpr
  intro j k hj hk lt eq
  have val := congrArg Fin.val eq
  simp only [List.getElem_ofFn, id_eq] at val
  omega

private theorem trace_singleton {w : List A} {tracks : Tracks w} {k : Nat} :
    (Formula.singleton k).holds (traceWord w tracks) ↔ ∃ i, tracks k = mark i := by
  have count : ((traceWord w tracks).filter (fun a => a.2 k)).length =
      ((List.ofFn (id : Fin w.length → Fin w.length)).filter (tracks k)).length := by
    let decorate (p : Fin w.length) : Letter A := (w[p.val], fun t => tracks t p)
    have base : traceWord w tracks = (List.ofFn (id : Fin w.length → Fin w.length)).map decorate := by
      simp [traceWord, decorate, List.map_ofFn, Function.comp_def]
    rw [base, List.filter_map, List.length_map]
    rfl
  change ((traceWord w tracks).filter fun a => a.2 k).length = 1 ↔ _
  rw [count]
  constructor
  · intro length
    obtain ⟨i, hi⟩ := List.length_eq_one_iff.mp length
    refine ⟨i, funext fun j => Bool.eq_iff_iff.mpr ?_⟩
    have hmem : j ∈ (List.ofFn (id : Fin w.length → Fin w.length)).filter (tracks k) ↔ j ∈ [i] := by rw [hi]
    rw [List.mem_filter, List.mem_singleton] at hmem
    have inFin : j ∈ List.ofFn (id : Fin w.length → Fin w.length) := List.mem_ofFn.mpr ⟨j, rfl⟩
    exact ⟨fun on => decide_eq_true (hmem.mp ⟨inFin, on⟩).symm,
      fun on => (hmem.mpr (of_decide_eq_true on).symm).2⟩
  · rintro ⟨i, hi⟩
    simp [hi, filter_fin_single]

private theorem trace_existsSet (w : List A) (tracks : Tracks w) (φ : Formula A) :
    (Formula.existsSet φ).holds (traceWord w tracks) ↔
      ∃ bits, φ.holds (traceWord w (bindTrack bits tracks)) := by
  have push_eq (bits : Fin w.length → Bool) :
      (traceWord w tracks).zipWith push (List.ofFn bits) = traceWord w (bindTrack bits tracks) := by
    apply List.ext_getElem <;> simp [traceWord, push, bindTrack]
    intro i _ _
    funext k
    cases k <;> rfl
  change (∃ bits : List Bool, bits.length = (traceWord w tracks).length ∧
    φ.holds ((traceWord w tracks).zipWith push bits)) ↔ _
  constructor
  · rintro ⟨bits, size, holds⟩
    have len : bits.length = w.length := by simpa [traceWord] using size
    let b (i : Fin w.length) := bits[i.val]'(len.symm ▸ i.isLt)
    have hb : bits = List.ofFn b := by
      apply List.ext_getElem <;> simp [len, b]
    rw [hb, push_eq] at holds
    exact ⟨b, holds⟩
  · rintro ⟨b, holds⟩
    exact ⟨List.ofFn b, by simp [traceWord], (push_eq b).symm ▸ holds⟩

private theorem trace_existsPos (w : List A) (tracks : Tracks w) (φ : Formula A) :
    φ.existsPos.holds (traceWord w tracks) ↔
      ∃ i, φ.holds (traceWord w (bindTrack (mark i) tracks)) := by
  rw [Formula.existsPos, trace_existsSet]
  change (∃ bits, (Formula.singleton 0).holds (traceWord w (bindTrack bits tracks)) ∧
    φ.holds (traceWord w (bindTrack bits tracks))) ↔ _
  constructor
  · rintro ⟨bits, hb, holds⟩
    obtain ⟨i, hi⟩ := trace_singleton.mp hb
    change bits = mark i at hi
    exact ⟨i, hi ▸ holds⟩
  · rintro ⟨i, holds⟩
    exact ⟨mark i, trace_singleton.mpr ⟨i, rfl⟩, holds⟩

private theorem trace_before {w : List A} {tracks : Tracks w} {x y : Nat} {i j : Fin w.length}
    (hx : tracks x = mark i) (hy : tracks y = mark j) :
    (Formula.before x y).holds (traceWord w tracks) ↔ i.val < j.val := by
  change hasBefore x y (traceWord w tracks) ↔ _
  rw [hasBefore_positions]
  constructor
  · rintro ⟨p, q, hp, hq, lt, ha, hb⟩
    simp [traceWord, hx, mark] at ha
    simp [traceWord, hy, mark] at hb
    have a := congrArg Fin.val ha
    have b := congrArg Fin.val hb
    change i.val = p at a
    change j.val = q at b
    omega
  · intro lt
    refine ⟨i.val, j.val, by simp [traceWord], by simp [traceWord], lt, ?_, ?_⟩
    · simp [traceWord, hx, mark]
    · simp [traceWord, hy, mark]

private theorem trace_letter {w : List A} {tracks : Tracks w} {x : Nat} {i : Fin w.length}
    (hx : tracks x = mark i) (a : A) :
    (Formula.letter x a).holds (traceWord w tracks) ↔ w[i.val] = a := by
  change (∃ p ∈ traceWord w tracks, p.2 x = true ∧ p.1 = a) ↔ _
  constructor
  · rintro ⟨p, hp, yes, label⟩
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hp
    change tracks x j = true at yes
    have e : i = j := by simpa [hx, mark] using yes
    subst j
    exact label
  · intro h
    exact ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩, by simp [hx, mark], h⟩

private theorem trace_member {w : List A} {tracks : Tracks w} {x y : Nat} {i : Fin w.length}
    (hx : tracks x = mark i) :
    (Formula.member x y).holds (traceWord w tracks) ↔ tracks y i = true := by
  change (∀ p ∈ traceWord w tracks, p.2 x = true → p.2 y = true) ↔ _
  constructor
  · intro h
    exact h _ (List.mem_ofFn.mpr ⟨i, rfl⟩) (by simp [hx, mark])
  · intro yes p hp bit
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hp
    change tracks x j = true at bit
    have e : i = j := by simpa [hx, mark] using bit
    subst j
    exact yes

private def attachTracks (state : Fin n → Fin w.length → Bool) (tracks : Tracks w) : Tracks w :=
  fun k => if h : k < n then state ⟨k, h⟩ else tracks (k - n)

private def attachLast {P : Type} (state : Fin n → P) (last : P) (i : Fin (n + 1)) : P :=
  if h : i.val < n then state ⟨i.val, h⟩ else last

private theorem attach_succ (state : Fin n → Fin w.length → Bool) (bits : Fin w.length → Bool)
    (tracks : Tracks w) :
    attachTracks state (bindTrack bits tracks) = attachTracks (attachLast state bits) tracks := by
  funext k
  by_cases h : k < n
  · have hs : k < n + 1 := by omega
    simp [attachTracks, attachLast, h, hs]
  · by_cases eq : k = n
    · subst k
      simp [attachTracks, attachLast, bindTrack]
    · have hlt : n < k := by omega
      obtain ⟨m, hm⟩ : ∃ m, k = n + 1 + m := ⟨k - n - 1, by omega⟩
      subst k
      simp [attachTracks, bindTrack, h, show ¬n + 1 + m < n + 1 by omega,
        show n + 1 + m - n = m + 1 by omega]

private def existsSets (n : Nat) (φ : Formula A) : Formula A :=
  match n with
  | 0 => φ
  | n + 1 => .existsSet (existsSets n φ)

private theorem trace_existsSets (n : Nat) (w : List A) (tracks : Tracks w) (φ : Formula A) :
    (existsSets n φ).holds (traceWord w tracks) ↔
      ∃ state : Fin n → Fin w.length → Bool, φ.holds (traceWord w (attachTracks state tracks)) := by
  induction n generalizing tracks with
  | zero =>
    simp only [existsSets, show ∀ state : Fin 0 → Fin w.length → Bool, attachTracks state tracks = tracks by
      intro state; funext k; simp [attachTracks]]
    exact ⟨fun h => ⟨Fin.elim0, h⟩, fun h => h.choose_spec⟩
  | succ n ih =>
    rw [existsSets, trace_existsSet]
    simp only [ih, attach_succ]
    constructor
    · rintro ⟨bits, state, h⟩
      exact ⟨attachLast state bits, h⟩
    · rintro ⟨state, h⟩
      let init (q : Fin n) := state ⟨q.val, by omega⟩
      let tail := state ⟨n, by omega⟩
      have reconstructed : attachLast init tail = state := by
        funext q
        unfold attachLast
        split
        · rfl
        · have e : q = ⟨n, by omega⟩ := Fin.ext (by change q.val = n; omega)
          rw [e]
      exact ⟨tail, init, reconstructed.symm ▸ h⟩

private def forallPos (φ : Formula A) : Formula A := .not (.existsPos (.not φ))

private theorem trace_forallPos (w : List A) (tracks : Tracks w) (φ : Formula A) :
    (forallPos φ).holds (traceWord w tracks) ↔
      ∀ i, φ.holds (traceWord w (bindTrack (mark i) tracks)) := by
  classical
  simp [forallPos, Formula.holds, trace_existsPos]

private def first (x : Nat) : Formula A := .not (.existsPos (.before 0 (x + 1)))

private theorem trace_first {w : List A} {tracks : Tracks w} {x : Nat} {i : Fin w.length}
    (hx : tracks x = mark i) : (first x).holds (traceWord w tracks) ↔ i.val = 0 := by
  change (¬(Formula.existsPos (Formula.before 0 (x + 1))).holds (traceWord w tracks)) ↔ _
  rw [trace_existsPos]
  simp only [trace_before (x := 0) (y := x + 1) (tracks := bindTrack (mark _) tracks) rfl hx]
  constructor
  · intro h
    by_cases e : i.val = 0
    · exact e
    · exact (h ⟨⟨0, by omega⟩, by change 0 < i.val; omega⟩).elim
  · rintro e ⟨j, hj⟩
    omega

private def nextTo (x y : Nat) : Formula A :=
  .and (.before x y) (.not (.existsPos (.and (.before (x + 1) 0) (.before 0 (y + 1)))))

private theorem trace_nextTo {w : List A} {tracks : Tracks w} {x y : Nat} {i j : Fin w.length}
    (hx : tracks x = mark i) (hy : tracks y = mark j) :
    (nextTo x y).holds (traceWord w tracks) ↔ j.val = i.val + 1 := by
  change ((Formula.before x y).holds (traceWord w tracks) ∧
    ¬(Formula.existsPos (.and (.before (x + 1) 0) (.before 0 (y + 1)))).holds (traceWord w tracks)) ↔ _
  rw [trace_before hx hy, trace_existsPos]
  change (_ ∧ ¬∃ k : Fin w.length,
    (Formula.before (x + 1) 0).holds (traceWord w (bindTrack (mark k) tracks)) ∧
      (Formula.before 0 (y + 1)).holds (traceWord w (bindTrack (mark k) tracks))) ↔ _
  simp only [
    trace_before (x := x + 1) (y := 0) (tracks := bindTrack (mark _) tracks) hx rfl,
    trace_before (x := 0) (y := y + 1) (tracks := bindTrack (mark _) tracks) rfl hy]
  constructor
  · rintro ⟨lt, no⟩
    by_cases e : j.val = i.val + 1
    · exact e
    · exact (no ⟨⟨i.val + 1, by omega⟩, by change i.val < i.val + 1; omega,
        by change i.val + 1 < j.val; omega⟩).elim
  · intro e
    refine ⟨by omega, ?_⟩
    rintro ⟨k, h₁, h₂⟩
    omega

private def readsTransition (alphabet : List A) (step : Fin n → A → Fin n)
    (q r : Fin n) (x : Nat) : Formula A :=
  .any (alphabet.filterMap fun a => if step q a = r then some (.letter x a) else none)

private theorem trace_transition {alphabet : List A} (all : ∀ a, a ∈ alphabet)
    (step : Fin n → A → Fin n) (q r : Fin n) {w : List A} {tracks : Tracks w} {x : Nat}
    {i : Fin w.length} (hx : tracks x = mark i) :
    (readsTransition alphabet step q r x).holds (traceWord w tracks) ↔ step q w[i.val] = r := by
  simp only [readsTransition, Formula.holds_any, List.mem_filterMap]
  constructor
  · rintro ⟨φ, ⟨a, _, h⟩, holds⟩
    split at h
    · obtain rfl := Option.some.inj h
      rw [(trace_letter hx a).mp holds]
      assumption
    · contradiction
  · intro h
    exact ⟨_, ⟨w[i.val], all _, by simp [h]⟩, (trace_letter hx _).mpr rfl⟩

private def traceStep (alphabet : List A) (start : Fin n) (step : Fin n → A → Fin n)
    (r : Fin n) : Formula A :=
  Formula.or (.and (first 0) (readsTransition alphabet step start r 0))
    (.existsPos (.and (nextTo 0 1) (.any (List.ofFn fun q : Fin n =>
      .and (.member 0 (q.val + 2)) (readsTransition alphabet step q r 1)))))

private theorem traceStep_iff {alphabet : List A} (all : ∀ a, a ∈ alphabet)
    (start : Fin n) (step : Fin n → A → Fin n) (r : Fin n) (w : List A)
    (state : Fin n → Fin w.length → Bool) (tracks : Tracks w) (i : Fin w.length) :
    (traceStep alphabet start step r).holds (traceWord w (bindTrack (mark i) (attachTracks state tracks))) ↔
      (i.val = 0 ∧ step start w[i.val] = r) ∨
        ∃ j : Fin w.length, i.val = j.val + 1 ∧ ∃ q, state q j = true ∧ step q w[i.val] = r := by
  rw [traceStep, holds_or, trace_existsPos]
  change ((first 0).holds _ ∧ (readsTransition alphabet step start r 0).holds _) ∨
    (∃ j, (nextTo 0 1).holds _ ∧ (Formula.any _).holds _) ↔ _
  rw [trace_first rfl, trace_transition all _ _ _ rfl]
  apply or_congr Iff.rfl
  refine exists_congr fun j => and_congr (trace_nextTo rfl rfl) ?_
  rw [Formula.holds_any]
  constructor
  · rintro ⟨φ, mem, holds⟩
    obtain ⟨q, rfl⟩ := List.mem_ofFn.mp mem
    change (Formula.member 0 (q.val + 2)).holds _ ∧ (readsTransition alphabet step q r 1).holds _ at holds
    rw [trace_member rfl, trace_transition all _ _ _ rfl] at holds
    exact ⟨q, by simpa [bindTrack, attachTracks, q.isLt] using holds.1, holds.2⟩
  · rintro ⟨q, yes, out⟩
    refine ⟨_, List.mem_ofFn.mpr ⟨q, rfl⟩, ?_⟩
    change (Formula.member 0 (q.val + 2)).holds _ ∧ (readsTransition alphabet step q r 1).holds _
    rw [trace_member rfl, trace_transition all _ _ _ rfl]
    exact ⟨by simpa [bindTrack, attachTracks, q.isLt] using yes, out⟩

private def iffFormula (φ ψ : Formula A) : Formula A :=
  .and (.not (.and φ (.not ψ))) (.not (.and ψ (.not φ)))

private theorem holds_iffFormula (φ ψ : Formula A) (w : List (Letter A)) :
    (iffFormula φ ψ).holds w ↔ (φ.holds w ↔ ψ.holds w) := by
  classical
  simp [iffFormula, Formula.holds, iff_iff_implies_and_implies]

private def stateEquations (alphabet : List A) (start : Fin n) (step : Fin n → A → Fin n) : Formula A :=
  forallPos (.all (List.ofFn fun r : Fin n => iffFormula (.member 0 (r.val + 1))
    (traceStep alphabet start step r)))

private def IsTrace (w : List A) (start : Fin n) (step : Fin n → A → Fin n)
    (state : Fin n → Fin w.length → Bool) : Prop :=
  ∀ (i : Fin w.length) (r : Fin n), state r i = true ↔
      (i.val = 0 ∧ step start w[i.val] = r) ∨
        ∃ j : Fin w.length, i.val = j.val + 1 ∧ ∃ q, state q j = true ∧ step q w[i.val] = r

private theorem stateEquations_iff {alphabet : List A} (all : ∀ a, a ∈ alphabet)
    (start : Fin n) (step : Fin n → A → Fin n) (w : List A)
    (state : Fin n → Fin w.length → Bool) (tracks : Tracks w) :
    (stateEquations alphabet start step).holds (traceWord w (attachTracks state tracks)) ↔
      IsTrace w start step state := by
  simp only [stateEquations, trace_forallPos, Formula.holds_all, List.mem_ofFn]
  refine forall_congr' fun i => ?_
  constructor
  · intro h r
    have hr := h _ ⟨r, rfl⟩
    rw [holds_iffFormula, trace_member rfl, traceStep_iff all] at hr
    simpa [bindTrack, attachTracks, r.isLt] using hr
  · rintro h φ ⟨r, rfl⟩
    rw [holds_iffFormula, trace_member rfl, traceStep_iff all]
    simpa [bindTrack, attachTracks, r.isLt] using h r

/-- The state after reading the prefix ending at position `i`. -/
def prefixState (step : Q → A → Q) (start : Q) (w : List A) (i : Nat) : Q :=
  (w.take (i + 1)).foldl step start

private theorem prefixState_first (step : Q → A → Q) (start : Q) (w : List A) (h : 0 < w.length) :
    prefixState step start w 0 = step start w[0] := by
  rw [prefixState, List.take_succ_eq_append_getElem h]
  simp

private theorem prefixState_next (step : Q → A → Q) (start : Q) (w : List A) (i : Nat)
    (h : i + 1 < w.length) :
    prefixState step start w (i + 1) = step (prefixState step start w i) w[i + 1] := by
  change (w.take (i + 1 + 1)).foldl step start = _
  rw [List.take_succ_eq_append_getElem h]
  simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, prefixState]

private theorem trace_determined {w : List A} {start : Fin n} {step : Fin n → A → Fin n}
    {state : Fin n → Fin w.length → Bool} (run : IsTrace w start step state) :
    ∀ (i : Fin w.length) (r : Fin n), state r i = true ↔ prefixState step start w i.val = r := by
  have atNat (k : Nat) (lt : k < w.length) (r : Fin n) :
      state r ⟨k, lt⟩ = true ↔ prefixState step start w k = r := by
    induction k generalizing r with
    | zero =>
      rw [run ⟨0, lt⟩ r, prefixState_first step start w lt]
      simp only [true_and]
      exact ⟨fun h => h.elim id fun ⟨j, hj, _⟩ => (by change 0 = j.val + 1 at hj; omega), Or.inl⟩
    | succ k ih =>
      rw [run ⟨k + 1, lt⟩ r, prefixState_next step start w k lt]
      have hk : k < w.length := by omega
      constructor
      · rintro (⟨bad, _⟩ | ⟨j, hj, q, markQ, eq⟩)
        · change k + 1 = 0 at bad; omega
        · have e : j = ⟨k, hk⟩ := Fin.ext (by
            change k + 1 = j.val + 1 at hj
            change j.val = k
            omega)
          subst j
          rw [(ih hk q).mp markQ]
          exact eq
      · intro h
        exact Or.inr ⟨⟨k, hk⟩, rfl, _, (ih hk _).mpr rfl, h⟩
  exact fun i r => atNat i.val i.isLt r

private theorem trace_exists (w : List A) (start : Fin n) (step : Fin n → A → Fin n) :
    IsTrace w start step (fun q i => decide (prefixState step start w i.val = q)) := by
  intro i r
  change (decide (prefixState step start w i.val = r) = true) ↔ _
  rw [decide_eq_true_eq]
  obtain ⟨k, hk⟩ := i
  cases k with
  | zero =>
    rw [prefixState_first step start w hk]
    constructor
    · exact fun h => Or.inl ⟨rfl, h⟩
    · rintro (⟨_, h⟩ | ⟨j, hj, _⟩)
      · exact h
      · change 0 = j.val + 1 at hj; omega
  | succ k =>
    rw [prefixState_next step start w k hk]
    constructor
    · intro h
      exact Or.inr ⟨⟨k, by omega⟩, rfl, _, decide_eq_true rfl, h⟩
    · rintro (⟨bad, _⟩ | ⟨j, hj, q, yes, h⟩)
      · change k + 1 = 0 at bad; omega
      · have eq := of_decide_eq_true yes
        have jEq : j.val = k := by change k + 1 = j.val + 1 at hj; omega
        rw [jEq] at eq
        rw [eq]
        exact h

/-- Test the result of a finite-state scan at the named position on track `x`. -/
def prefixStateTest (alphabet : List A) (start : Fin n) (step : Fin n → A → Fin n)
    (accept : Fin n → Bool) (x : Nat := 0) : Formula A :=
  existsSets n (.and (stateEquations alphabet start step)
    (.any ((List.ofFn (id : Fin n → Fin n)).filterMap fun q =>
      if accept q then some (.member (n + x) q.val) else none)))

private theorem prefixStateTest_trace {alphabet : List A} (all : ∀ a, a ∈ alphabet)
    (start : Fin n) (step : Fin n → A → Fin n) (accept : Fin n → Bool) (w : List A)
    (tracks : Tracks w) {i : Fin w.length} {x : Nat} (hx : tracks x = mark i) :
    (prefixStateTest alphabet start step accept x).holds (traceWord w tracks) ↔
      accept (prefixState step start w i.val) = true := by
  rw [prefixStateTest, trace_existsSets]
  change (∃ state, (stateEquations alphabet start step).holds _ ∧ (Formula.any _).holds _) ↔ _
  simp only [stateEquations_iff all, Formula.holds_any, List.mem_filterMap]
  have getPos (s : Fin n → Fin w.length → Bool) : attachTracks s tracks (n + x) = mark i := by
    simp [attachTracks, hx, show ¬n + x < n by omega]
  constructor
  · rintro ⟨state, run, φ, ⟨q, _, sel⟩, holds⟩
    split at sel <;> rename_i h
    · obtain rfl := Option.some.inj sel
      rw [trace_member (getPos state)] at holds
      have yes : state q i = true := by simpa [attachTracks, q.isLt] using holds
      rw [(trace_determined run i q).mp yes]
      exact h
    · contradiction
  · intro h
    let state (q : Fin n) (j : Fin w.length) := decide (prefixState step start w j.val = q)
    let q := prefixState step start w i.val
    refine ⟨state, trace_exists w start step, .member (n + x) q.val,
      ⟨q, List.mem_ofFn.mpr ⟨q, rfl⟩, by simp [q, h]⟩, ?_⟩
    rw [trace_member (getPos state)]
    simp [attachTracks, q.isLt, state, q]

/-- Correctness at a singleton position in the ordinary tuple semantics. -/
theorem prefixStateTest_named {alphabet : List A} (all : ∀ a, a ∈ alphabet)
    (start : Fin n) (step : Fin n → A → Fin n) (accept : Fin n → Bool)
    (w : List A) (i : Fin w.length) :
    evalTuple (prefixStateTest alphabet start step accept 0) w [i.val] ↔
      accept (prefixState step start w i.val) = true := by
  let tracks (x : Nat) (j : Fin w.length) := decide (valueAt w [i.val] x = j.val)
  have e : named w [i.val] = traceWord w tracks := by
    apply List.ext_getElem <;> simp [named, decorate, traceWord, tracks, List.getElem_zipIdx]
  change (prefixStateTest alphabet start step accept 0).holds (named w [i.val]) ↔ _
  rw [e]
  apply prefixStateTest_trace all
  funext j
  simp [tracks, valueAt, mark, Fin.ext_iff]

private def encodedSymbol (marks : Fin n → Option Nat) (a : Letter A) : A × (Fin n → Bool) :=
  (a.1, fun i => (marks i).any a.2)

private def encodedLetter (env : Nat → Option Nat) (marks : Fin n → Option Nat)
    (a : Letter A) : Letter (A × (Fin n → Bool)) :=
  (encodedSymbol marks a, fun i => (env i).any a.2)

private def liftEnv (env : Nat → Option Nat) : Nat → Option Nat
  | 0 => some 0
  | i + 1 => (env i).map Nat.succ

private def afterPoint (i : Option Nat) : Formula A :=
  .rename (fun | 0 => some 0 | _ + 1 => i.map Nat.succ) (.member 0 1)

private def checkBit (i : Option Nat) (b : Bool) : Formula A :=
  if b then afterPoint i else .not (afterPoint i)

/-- Replace bits in alphabet symbols by tests of specified tracks of the input. -/
def Formula.useTracks (env : Nat → Option Nat) (marks : Fin n → Option Nat) :
    Formula (A × (Fin n → Bool)) → Formula A
  | .truth => .truth
  | .falsity => .falsity
  | .singleton i => .rename env (.singleton i)
  | .subset i j => .rename env (.subset i j)
  | .before i j => .rename env (.before i j)
  | .letter i (a, bits) => .existsPos
      (.and (afterPoint (env i)) (.and (.letter 0 a)
        (.all (List.ofFn fun j => checkBit (marks j) (bits j)))))
  | .not φ => .not (φ.useTracks env marks)
  | .and φ ψ => .and (φ.useTracks env marks) (ψ.useTracks env marks)
  | .existsSet φ => .existsSet (φ.useTracks (liftEnv env) (fun j => (marks j).map Nat.succ))
  | .rename pick φ => φ.useTracks (fun i => (pick i).bind env) marks

private theorem afterPoint_trace (i : Option Nat) (w : List A) (ts : Tracks w) (j : Fin w.length) :
    (afterPoint i).holds (traceWord w (bindTrack (mark j) ts)) ↔ i.any (fun k => ts k j) = true := by
  let t (k : Nat) (p : Fin w.length) :=
    (match k with | 0 => some 0 | _ + 1 => i.map Nat.succ).any
      (fun x => bindTrack (mark j) ts x p)
  have eq : (traceWord w (bindTrack (mark j) ts)).map
      (changeTracks (fun | 0 => some 0 | _ + 1 => i.map Nat.succ)) = traceWord w t := by
    rw [traceWord, List.map_ofFn]
    rfl
  change (Formula.member 0 1).holds _ ↔ _
  rw [eq, trace_member (show t 0 = mark j from rfl)]
  cases i <;> rfl

private theorem checkBit_trace (i : Option Nat) (b : Bool) (w : List A) (ts : Tracks w)
    (j : Fin w.length) :
    (checkBit i b).holds (traceWord w (bindTrack (mark j) ts)) ↔ i.any (fun k => ts k j) = b := by
  cases b <;> simp [checkBit, Formula.holds, afterPoint_trace]

private theorem existsEncodedLetter (env : Nat → Option Nat) (marks : Fin n → Option Nat)
    (x : Nat) (a : A) (bits : Fin n → Bool) (w : List A) (ts : Tracks w) :
    ((Formula.letter x (a, bits)).useTracks env marks).holds (traceWord w ts) ↔
      (Formula.letter x (a, bits)).holds ((traceWord w ts).map (encodedLetter env marks)) := by
  simp only [Formula.useTracks, trace_existsPos]
  let symbol (i : Fin w.length) := encodedLetter env marks (w[i.val], fun k => ts k i)
  have picked (i : Fin w.length) :
      (Formula.and (afterPoint (env x)) (.and (.letter 0 a)
        (.all (List.ofFn fun j => checkBit (marks j) (bits j))))).holds
        (traceWord w (bindTrack (mark i) ts)) ↔ (symbol i).2 x = true ∧ (symbol i).1 = (a, bits) := by
    change (afterPoint (env x)).holds _ ∧ (Formula.letter 0 a).holds _ ∧ (Formula.all _).holds _ ↔ _
    rw [afterPoint_trace, trace_letter (w := w) (i := i) (x := 0)
      (tracks := bindTrack (mark i) ts) rfl]
    have tests : (Formula.all (List.ofFn fun j => checkBit (marks j) (bits j))).holds
        (traceWord w (bindTrack (mark i) ts)) ↔
        (fun j => (marks j).any (fun k => ts k i)) = bits := by
      rw [Formula.holds_all, funext_iff]
      constructor
      · intro h j
        exact (checkBit_trace (marks j) (bits j) w ts i).mp (h _ (List.mem_ofFn.mpr ⟨j, rfl⟩))
      · intro h φ mem
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp mem
        exact (checkBit_trace (marks j) (bits j) w ts i).mpr (h j)
    rw [tests]
    simp only [symbol, encodedLetter, encodedSymbol, Prod.mk.injEq]
  rw [exists_congr picked]
  change (∃ i, (symbol i).2 x = true ∧ (symbol i).1 = (a, bits)) ↔
    ∃ b ∈ (traceWord w ts).map (encodedLetter env marks), b.2 x = true ∧ b.1 = (a, bits)
  rw [show (traceWord w ts).map (encodedLetter env marks) = List.ofFn symbol by
    rw [traceWord, List.map_ofFn]; rfl]
  exact ⟨fun ⟨i, h⟩ => ⟨symbol i, List.mem_ofFn.mpr ⟨i, rfl⟩, h⟩, fun ⟨_, mem, h⟩ => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp mem
    exact ⟨i, h⟩⟩

private theorem traceWord_reconstruct (w : List (Letter A)) :
    let base := w.map Prod.fst
    let ts : Tracks base := fun k i => (w[i.val]'(by simpa [base] using i.isLt)).2 k
    traceWord base ts = w := by
  dsimp only
  apply List.ext_getElem <;> simp [traceWord]

private theorem existsMapped (w : List X) (f : X → Y) (p : Y → Prop) :
    (∃ a ∈ w.map f, p a) ↔ ∃ a ∈ w, p (f a) := by
  constructor
  · rintro ⟨_, h, good⟩
    obtain ⟨a, mem, rfl⟩ := List.mem_map.mp h
    exact ⟨a, mem, good⟩
  · rintro ⟨a, mem, good⟩
    exact ⟨f a, List.mem_map.mpr ⟨a, mem, rfl⟩, good⟩

private theorem forallMapped (w : List X) (f : X → Y) (p : Y → Prop) :
    (∀ a ∈ w.map f, p a) ↔ ∀ a ∈ w, p (f a) := by
  constructor
  · exact fun h a mem => h (f a) (List.mem_map.mpr ⟨a, mem, rfl⟩)
  · intro h a mem
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp mem
    exact h b hb

private theorem before_encoded (env : Nat → Option Nat) (marks : Fin n → Option Nat)
    (x y : Nat) (w : List (Letter A)) :
    hasBefore x y (w.map (changeTracks env)) ↔ hasBefore x y (w.map (encodedLetter env marks)) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change ((_ ∧ (∃ b ∈ w.map (changeTracks env), b.2 y = true)) ∨ _) ↔
      ((_ ∧ (∃ b ∈ w.map (encodedLetter env marks), b.2 y = true)) ∨ _)
    rw [existsMapped, existsMapped, ih]
    rfl

private theorem zip_encoded (env : Nat → Option Nat) (marks : Fin n → Option Nat)
    (w : List (Letter A)) (bits : List Bool) :
    (w.zipWith push bits).map (encodedLetter (liftEnv env) (fun j => (marks j).map Nat.succ)) =
      (w.map (encodedLetter env marks)).zipWith push bits := by
  induction w generalizing bits with
  | nil => simp
  | cons a w ih =>
    cases bits with
    | nil => simp
    | cons b bits =>
      simp only [List.zipWith_cons_cons, List.map_cons, ih, List.cons.injEq, and_true]
      apply Prod.ext
      · refine Prod.ext rfl ?_
        funext j
        cases h : marks j <;> simp [encodedLetter, encodedSymbol, push, h]
      · funext i
        cases i with
        | zero => rfl
        | succ i => cases h : env i <;> simp [encodedLetter, liftEnv, push, h]

private theorem map_encoded_rename (env pick : Nat → Option Nat) (marks : Fin n → Option Nat)
    (w : List (Letter A)) :
    (w.map (encodedLetter env marks)).map (changeTracks pick) =
      w.map (encodedLetter (fun i => (pick i).bind env) marks) := by
  rw [List.map_map]
  apply List.map_congr_left
  intro a _
  refine Prod.ext rfl ?_
  funext i
  cases h : pick i <;> simp [changeTracks, encodedLetter, h]

theorem Formula.useTracks_holds (φ : Formula (A × (Fin n → Bool))) (env : Nat → Option Nat)
    (marks : Fin n → Option Nat) (w : List (Letter A)) :
    (φ.useTracks env marks).holds w ↔ φ.holds (w.map (encodedLetter env marks)) := by
  induction φ generalizing env marks w with
  | truth => rfl
  | falsity => rfl
  | singleton i =>
    change ((w.map (changeTracks env)).filter fun a => a.2 i).length = 1 ↔
      ((w.map (encodedLetter env marks)).filter fun a => a.2 i).length = 1
    rw [List.filter_map, List.filter_map, List.length_map, List.length_map]
    rfl
  | subset i j =>
    change (∀ a ∈ w.map (changeTracks env), a.2 i = true → a.2 j = true) ↔
      ∀ a ∈ w.map (encodedLetter env marks), a.2 i = true → a.2 j = true
    rw [forallMapped, forallMapped]
    rfl
  | before i j => exact before_encoded env marks i j w
  | letter i a =>
    obtain ⟨a, bits⟩ := a
    conv => congr <;> rw [← traceWord_reconstruct w]
    exact existsEncodedLetter env marks i a bits _ _
  | not φ ih => simp only [Formula.useTracks, Formula.holds, ih]
  | and φ ψ ihφ ihψ => simp only [Formula.useTracks, Formula.holds, ihφ, ihψ]
  | existsSet φ ih =>
    simp only [Formula.useTracks, Formula.holds, List.length_map, ih, zip_encoded]
  | rename pick φ ih =>
    simp only [Formula.useTracks, Formula.holds, ih, map_encoded_rename]

/-- Attach finite bits by reading supplied singleton tracks. -/
def markAlphabet (marks : Fin n → Option Nat) (w : List A) (cs : List Nat) :
    List (A × (Fin n → Bool)) := (named w cs).map (encodedSymbol marks)

theorem Formula.useTracks_named (φ : Formula (A × (Fin n → Bool))) (marks : Fin n → Option Nat)
    (w : List A) (cs : List Nat) :
    evalTuple (φ.useTracks (fun _ => none) marks) w cs ↔ evalTuple φ (markAlphabet marks w cs) [] := by
  rw [evalTuple, Formula.useTracks_holds]
  apply iff_of_eq
  apply congrArg φ.holds
  apply List.ext_getElem
  · simp [markAlphabet, named, decorate]
  · intro i hi hj
    simp only [List.getElem_map, encodedLetter, markAlphabet, named, decorate, List.getElem_zipIdx]
    refine Prod.ext rfl ?_
    funext j
    have bound : i < w.length := by simpa [named, decorate] using hi
    have ne : w.length ≠ i := by omega
    simp [valueAt, ne]

end PolyregularComparison.MSO
