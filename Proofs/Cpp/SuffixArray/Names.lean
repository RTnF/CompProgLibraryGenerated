import Proofs.Cpp.Lib.Basic

open Proofs.Cpp

namespace Proofs.Cpp.SuffixArray

variable {K : Type} [LinearOrder K]

/-- The label of the first key is zero. Moving past a different key
consumes one label. Only consecutive, sorted keys are compared. -/
def labelAt [Inhabited K] (keys : Array K) (i : Nat) : Nat :=
  (List.range i).countP (fun j => decide (keys[j]! ≠ keys[j + 1]!))

theorem label_succ [Inhabited K] (keys : Array K) (i : Nat) :
    labelAt keys (i + 1) = labelAt keys i + if keys[i]! = keys[i + 1]! then 0 else 1 := by
  by_cases h : keys[i]! = keys[i + 1]! <;> simp [labelAt, List.range_succ, h]

theorem label_le_index [Inhabited K] (keys : Array K) (i : Nat) :
    labelAt keys i ≤ i := by
  induction i with
  | zero => simp [labelAt]
  | succ i ih => rw [label_succ]; split <;> omega

theorem label_mono [Inhabited K] (keys : Array K) : Monotone (labelAt keys) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [label_succ]
  omega

theorem sorted_labels [Inhabited K] (keys : Array K)
    (sorted : ∀ i j : Nat, i ≤ j → j < keys.size → keys[i]! ≤ keys[j]!)
    {i j : Nat} (hij : i ≤ j) (hj : j < keys.size) :
    (labelAt keys i = labelAt keys j ↔ keys[i]! = keys[j]!) := by
  induction j generalizing i with
  | zero =>
    have h : i = 0 := by omega
    simp [h]
  | succ j ih =>
    by_cases e : i = j + 1
    · simp [e]
    · have hij' : i ≤ j := by omega
      have hprev := ih hij' (by omega)
      rw [label_succ]
      have ha := sorted i j hij' (by omega)
      have hb := sorted j (j + 1) (by omega) hj
      by_cases hsame : keys[j]! = keys[j + 1]!
      · simpa [hsame] using hprev
      · rw [ite_eq_right hsame]
        have hlabels := label_mono keys hij'
        constructor
        · omega
        · intro h
          have hh : keys[j + 1]! ≤ keys[j]! := by rw [← h]; exact ha
          exact (hsame (le_antisymm hb hh)).elim

theorem sorted_labels_lt [Inhabited K] (keys : Array K)
    (sorted : ∀ i j : Nat, i ≤ j → j < keys.size → keys[i]! ≤ keys[j]!)
    {i j : Nat} (hij : i ≤ j) (hj : j < keys.size) :
    labelAt keys i < labelAt keys j ↔ keys[i]! < keys[j]! := by
  have hmono := label_mono keys hij
  have hkeys := sorted i j hij hj
  rw [lt_iff_le_and_ne, lt_iff_le_and_ne]
  simp [hmono, hkeys, sorted_labels keys sorted hij hj]

end Proofs.Cpp.SuffixArray
