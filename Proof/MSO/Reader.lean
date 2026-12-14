import Template
import Proof.MSO.Positions

namespace PolyregularComparison.MSO

open Words

abbrev Address := Nat × Nat

def addressesIn (b j : Nat) : List A → List (A × Address)
  | [] => []
  | a :: w => (a, (b, j)) :: addressesIn b (j + 1) w

def addresses (b : Nat) : List (List A) → List (A × Address)
  | [] => []
  | w :: ws => addressesIn b 0 w ++ addresses (b + 1) ws

@[simp] theorem addressesIn_letters (b j : Nat) (w : List A) :
    (addressesIn b j w).map Prod.fst = w := by
  induction w generalizing j with
  | nil => rfl
  | cons a w ih => simp [addressesIn, ih]

@[simp] theorem addresses_letters (b : Nat) (ws : List (List A)) :
    (addresses b ws).map Prod.fst = ws.flatten := by
  induction ws generalizing b with
  | nil => rfl
  | cons w ws ih => simp [addresses, ih]

private theorem mem_addressesIn (b j : Nat) (w : List A) {p : Address}
    (h : p ∈ (addressesIn b j w).map Prod.snd) : p.1 = b ∧ j ≤ p.2 := by
  induction w generalizing j with
  | nil => simp [addressesIn] at h
  | cons a w ih =>
    simp only [addressesIn, List.map_cons, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨rfl, Nat.le_refl _⟩
    · obtain ⟨e, le⟩ := ih _ h
      exact ⟨e, by omega⟩

private theorem mem_addresses (b : Nat) (ws : List (List A)) {p : Address}
    (h : p ∈ (addresses b ws).map Prod.snd) : b ≤ p.1 := by
  induction ws generalizing b with
  | nil => simp [addresses] at h
  | cons w ws ih =>
    simp only [addresses, List.map_append, List.mem_append] at h
    rcases h with h | h
    · exact Nat.le_of_eq (mem_addressesIn b 0 w h).1.symm
    · exact Nat.le_trans (Nat.le_succ _) (ih _ h)

private theorem addressesIn_nodup (b j : Nat) (w : List A) :
    ((addressesIn b j w).map Prod.snd).Nodup := by
  induction w generalizing j with
  | nil => simp [addressesIn]
  | cons a w ih =>
    refine List.nodup_cons.mpr ⟨?_, ih _⟩
    intro h
    have bad : j + 1 ≤ j := (mem_addressesIn b (j + 1) w h).2
    omega

theorem addresses_nodup (b : Nat) (ws : List (List A)) :
    ((addresses b ws).map Prod.snd).Nodup := by
  induction ws generalizing b with
  | nil => simp [addresses]
  | cons w ws ih =>
    simp only [addresses, List.map_append, List.nodup_append]
    refine ⟨addressesIn_nodup b 0 w, ih _, ?_⟩
    intro p hp q hq eq
    have x := (mem_addressesIn b 0 w hp).1
    have y := mem_addresses (b + 1) ws hq
    rw [eq] at x
    omega

private theorem marks_ge (cs : List Address) (b j first i : Nat) (h : i ∈ marks b j cs first) :
    first ≤ i := by
  induction cs generalizing first with
  | nil => simp [marks] at h
  | cons p cs ih =>
    rcases p with ⟨c, k⟩
    rw [marks] at h
    split at h
    · rcases List.mem_cons.mp h with rfl | h
      · omega
      · have := ih _ h; omega
    · have := ih _ h; omega

private theorem marks_index (cs : List Address) (b j first i : Nat) :
    first + i ∈ marks b j cs first ↔ cs[i]? = some (b, j) := by
  induction cs generalizing first i with
  | nil => simp [marks]
  | cons p cs ih =>
    rcases p with ⟨c, k⟩
    cases i with
    | zero =>
      have no : first ∉ marks b j cs (first + 1) := fun h => by
        have := marks_ge cs b j (first + 1) first h; omega
      by_cases same : c = b ∧ k = j <;> simp [marks, no, Prod.mk.injEq, same]
    | succ i =>
      have ne : first + 1 + i ≠ first := by omega
      have eq : first + (i + 1) = first + 1 + i := by omega
      by_cases same : c = b ∧ k = j <;> simp [marks, same, ne, eq, ih]

private theorem track_eq (cs : List Address) (b j : Nat) :
    (fun i => decide (i ∈ marks b j cs 0)) = (fun i => decide (cs[i]? = some (b, j))) := by
  funext i
  have e := marks_index cs b j 0 i
  rw [Nat.zero_add] at e
  by_cases h : i ∈ marks b j cs 0
  · simp [h, e.mp h]
  · have no : cs[i]? ≠ some (b, j) := fun hr => h (e.mpr hr)
    simp [h, no]

private def stateList (M : K → Machine (Letter A) (Answer B)) (keys : List K) : List ((k : K) × (M k).State) :=
  keys.flatMap fun k => (M k).states.all.map (Sigma.mk k)

private theorem stateList_covers (M : K → Machine (Letter A) (Answer B)) (keys : List K)
    (all : ∀ k, k ∈ keys) (p : (k : K) × (M k).State) : p ∈ stateList M keys := by
  obtain ⟨k, q⟩ := p
  exact List.mem_flatMap.mpr ⟨k, all k, List.mem_map.mpr ⟨q, (M k).states.mem_all q, rfl⟩⟩

private noncomputable def encodeState (M : K → Machine (Letter A) (Answer B)) (keys : List K)
    (p : (k : K) × (M k).State) : Nat := by
  classical
  exact (stateList M keys).idxOf p

private theorem encode_lt (M : K → Machine (Letter A) (Answer B)) (keys : List K)
    (all : ∀ k, k ∈ keys) (p : (k : K) × (M k).State) : encodeState M keys p < (stateList M keys).length := by
  classical
  exact List.idxOf_lt_length_iff.mpr (stateList_covers M keys all p)

private def decodeState (M : K → Machine (Letter A) (Answer B)) (keys : List K)
    (fallback : K) (n : Nat) : (k : K) × (M k).State :=
  ((stateList M keys)[n]?).getD ⟨fallback, (M fallback).start⟩

private theorem decode_encode (M : K → Machine (Letter A) (Answer B)) (keys : List K)
    (all : ∀ k, k ∈ keys) (p : (k : K) × (M k).State) (fallback : K) :
    decodeState M keys fallback (encodeState M keys p) = p := by
  classical
  have lt := encode_lt M keys all p
  unfold decodeState
  rw [List.getElem?_eq_getElem lt]
  exact List.getElem_idxOf lt

/-- Put finitely many monitors into the single numbered reader required upstream. -/
noncomputable def reader (M : K → Machine (Letter A) (Answer B)) (keys : List K)
    (all : ∀ k, k ∈ keys) (key : List Nat → K) : DFA A B where
  count := (stateList M keys).length
  start tags := encodeState M keys ⟨key tags, (M (key tags)).start⟩
  ready _ := encode_lt M keys all _
  step q a ms :=
    let p := decodeState M keys (key []) q
    encodeState M keys ⟨p.1, (M p.1).step p.2 (a, fun i => decide (i ∈ ms))⟩
  legal _ _ _ _ := encode_lt M keys all _
  finish q :=
    let p := decodeState M keys (key []) q
    (M p.1).finish p.2

theorem reader_count (M : K → Machine (Letter A) (Answer B)) (keys : List K)
    (all : ∀ k, k ∈ keys) (key : List Nat → K) :
    (reader M keys all key).count = (keys.map fun k => (M k).states.all.length).sum := by
  simp [reader, stateList, List.length_flatMap]

private theorem reader_step (M : K → Machine (Letter A) (Answer B)) (keys : List K)
    (all : ∀ k, k ∈ keys) (key : List Nat → K) (k : K) (q : (M k).State) (a : A) (ms : List Nat) :
    (reader M keys all key).step (encodeState M keys ⟨k, q⟩) a ms =
      encodeState M keys ⟨k, (M k).step q (a, fun i => decide (i ∈ ms))⟩ := by
  change (fun (p : (i : K) × (M i).State) =>
    encodeState M keys ⟨p.1, (M p.1).step p.2 (a, fun i => decide (i ∈ ms))⟩)
    (decodeState M keys (key []) (encodeState M keys ⟨k, q⟩)) = _
  rw [decode_encode M keys all]

private theorem reader_finish (M : K → Machine (Letter A) (Answer B)) (keys : List K)
    (all : ∀ k, k ∈ keys) (key : List Nat → K) (k : K) (q : (M k).State) :
    (reader M keys all key).finish (encodeState M keys ⟨k, q⟩) = (M k).finish q := by
  change (fun (p : (i : K) × (M i).State) => (M p.1).finish p.2)
    (decodeState M keys (key []) (encodeState M keys ⟨k, q⟩)) = _
  rw [decode_encode M keys all]

private theorem reader_chunk (M : K → Machine (Letter A) (Answer B)) (keys : List K)
    (all : ∀ k, k ∈ keys) (key : List Nat → K) (k : K) (q : (M k).State)
    (cs : List Address) (b j : Nat) (w : List A) :
    (reader M keys all key).chunk cs b w j (encodeState M keys ⟨k, q⟩) =
      encodeState M keys ⟨k, (decorate (addressesIn b j w) (fun i => cs[i]?)).foldl (M k).step q⟩ := by
  induction w generalizing j q with
  | nil => rfl
  | cons a w ih =>
    simp only [DFA.chunk, reader_step M keys all, addressesIn, decorate, List.map_cons,
      List.foldl_cons, track_eq]
    exact ih _ _

private theorem reader_scan (M : K → Machine (Letter A) (Answer B)) (keys : List K)
    (all : ∀ k, k ∈ keys) (key : List Nat → K) (k : K) (q : (M k).State)
    (cs : List Address) (b : Nat) (ws : List (List A)) :
    (reader M keys all key).scan cs ws b (encodeState M keys ⟨k, q⟩) =
      encodeState M keys ⟨k, (decorate (addresses b ws) (fun i => cs[i]?)).foldl (M k).step q⟩ := by
  induction ws generalizing b q with
  | nil => rfl
  | cons w ws ih =>
    simp only [DFA.scan, reader_chunk M keys all, ih, addresses, decorate, List.map_append,
      List.foldl_append]

theorem reader_read (M : K → Machine (Letter A) (Answer B)) (keys : List K)
    (all : ∀ k, k ∈ keys) (key : List Nat → K) (ws : List (List A)) (query : Test d) :
    (reader M keys all key).read ws query =
      (M (key query.tags)).run (decorate (addresses 0 ws) (fun i => query.coords[i]?)) := by
  unfold DFA.read
  change (reader M keys all key).finish
    ((reader M keys all key).scan query.coords ws 0
      (encodeState M keys ⟨key query.tags, (M (key query.tags)).start⟩)) = _
  rw [reader_scan M keys all, reader_finish M keys all]
  rfl

end PolyregularComparison.MSO
