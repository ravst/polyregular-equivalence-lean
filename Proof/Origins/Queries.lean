import Proof.Origins.Compiler
import Proof.Origins.Probes
import Proof.MSO.Sentence

namespace PolyregularChallenge.Origins

open PolyregularComparison.MSO

def encode : Alphabet → Val letter
  | .A => .inl ()
  | .B => .inr ()

def decode : Val letter → Alphabet := Sum.elim (fun _ => .A) (fun _ => .B)

def input (w : List Alphabet) : Val (.list letter) :=
  w.zipIdx.map fun x => (Addr.input x.2, encode x.1)

def output (f : Polyregular) (w : List Alphabet) := eval f (input w)

def shapes (f : Polyregular) := pool f [.input 0]

theorem output_good (f : Polyregular) (w : List Alphabet) :
    Good w.length (shapes f) (a := .list letter) (output f w) := by
  apply good_eval
  constructor
  · have nd := nodup_map_of_inj (f := Addr.input) (by simp) (zipIdx_nodup w)
    simpa only [input, List.map_map, Function.comp_def] using nd
  · intro e he
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
    refine ⟨⟨List.mem_cons_self, ?_⟩, ?_⟩
    · intro i hi
      have eq := List.mem_singleton.mp hi
      exact eq.symm ▸ (mem_zipIdx_positions w x.2).mp (List.mem_map.mpr ⟨x, hx, rfl⟩)
    · cases x; rename_i b j; cases b <;> trivial

theorem output_word (f : Polyregular) (w : List Alphabet) :
    (output f w).map (fun e => decode e.2) = run f w := by
  let enc := fun b => erase (a := letter) (encode b)
  have eq : erase (a := .list letter) (input w) = w.map enc := by
    have h := congrArg (List.map enc) (show w.zipIdx.map Prod.fst = w by simp)
    rw [List.map_map] at h
    change ((w.zipIdx.map fun x => (Addr.input x.2, encode x.1)).map (fun x => erase (a := letter) x.2)) = _
    rw [List.map_map]
    exact h
  have dec (x : Val letter) :
      Sum.elim (fun _ => Alphabet.A) (fun _ => Alphabet.B) (erase (a := letter) x) = decode x := by
    cases x <;> rfl
  let out := Sum.elim (fun _ : Unit => Alphabet.A) (fun _ : Unit => Alphabet.B)
  calc
    _ = (erase (a := .list letter) (output f w)).map out := by
      change _ = ((output f w).map (fun x => erase (a := letter) x.2)).map out
      simp only [List.map_map, Function.comp_def, out, dec]
    _ = (f.eval (w.map enc)).map out := by rw [output, erase_eval, eq]
    _ = _ := by
      unfold run
      apply congrArg (List.map out)
      apply congrArg f.eval
      apply List.map_congr_left
      intro b _
      cases b <;> rfl

def alphabet : FiniteData Alphabet :=
  ⟨[.A, .B], fun x => by cases x <;> simp, inferInstance, .A⟩

private abbrev marked (n : Nat) := alphabet.prod (FiniteData.bits n)

private abbrev tracks (n : Nat) := fun j : Fin n => some j.val

private def machine (T : Probe n B) (o : Obs T.paint (.list letter) Q) (finish : Q → Bool) :
    Machine (Alphabet × (Fin n → Bool)) Bool :=
  match o with
  | .list p data step init =>
    Machine.ofRightFold data (fun x => step (T.feed x.2) (p.read (fun _ => T.paint.zero) (encode x.1))) init finish

private theorem read_letter {P : Paint} (p : Obs P letter A) (u v : Nat → P.C) (x : Val letter) :
    p.read u x = p.read v x := by
  cases p with
  | sum l r => cases l; cases r; rfl

private theorem machine_run (T : Probe n B) (o : Obs T.paint (.list letter) Q) (finish : Q → Bool)
    (w : List Alphabet) (cs : List Nat) :
    (machine T o finish).run (markAlphabet (tracks n) w cs) =
      finish (o.read (T.feed ∘ bitsAt n w cs) (input w)) := by
  have eq : markAlphabet (tracks n) w cs = w.zipIdx.map (fun x => (x.1, bitsAt n w cs x.2)) := by
    simp only [markAlphabet, named, decorate, List.map_map]
    apply List.map_congr_left
    intro x _
    refine Prod.ext rfl ?_
    funext j
    change decide (some (valueAt w cs j.val) = some x.2) = decide (valueAt w cs j.val = x.2)
    simp
  cases o with
  | list p data step init =>
    rw [machine, Machine.ofRightFold_run, eq, input]
    simp only [Obs.read, List.foldr_map]
    simp only [Paint.shade, Function.comp_apply, read_letter p (fun _ => T.paint.zero) (T.feed ∘ bitsAt n w cs)]

private def observe (T : Probe n B) (fd : FiniteData Q) (step : B → Alphabet → Q → Q) (init : Q) :
    Obs T.paint (.list letter) Q :=
  .list (.sum .unit .unit) fd (fun c x => step (T.answer c) (decode x)) init

/-- Pull a finite query on addressed output letters all the way back to
one MSO formula on the original input, with the supplied free tracks. -/
def query (f : Polyregular) (T : Probe n B) (fd : FiniteData Q)
    (step : B → Alphabet → Q → Q) (init : Q) (finish : Q → Bool) : Formula Alphabet :=
  let pre := Obs.preimage f (observe T fd step init)
  (machineSentence (marked n).all (machine T pre.observe (finish ∘ pre.result))).useTracks
    (fun _ => none) (tracks n)

theorem query_correct (f : Polyregular) (T : Probe n B) (fd : FiniteData Q)
    (step : B → Alphabet → Q → Q) (init : Q) (finish : Q → Bool) (w : List Alphabet) (cs : List Nat) :
    evalTuple (query f T fd step init finish) w cs ↔
      finish ((output f w).foldr (fun e => step (T.run w cs e.1) (decode e.2)) init) = true := by
  rw [query, Formula.useTracks_named, machineSentence_correct (marked n).mem_all, machine_run,
    Function.comp_apply, Obs.Factor.correct]
  have h (x : Val letter) :
      (Obs.sum (P := T.paint) .unit .unit).read (T.feed ∘ bitsAt n w cs) x = x := by cases x <;> rfl
  simp only [observe, Obs.read, Probe.run, output] at h ⊢
  simp only [h]

end PolyregularChallenge.Origins
