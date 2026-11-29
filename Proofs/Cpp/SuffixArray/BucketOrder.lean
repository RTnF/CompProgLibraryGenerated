import Proofs.Cpp.SuffixArray.Types

open Proofs.Cpp Proofs.Cpp.CommonPrefix Proofs.Cpp.SuffixOrder

namespace Proofs.Cpp.SuffixArray

theorem run_type {s : Array Int}
    (hp : ∀ i, 0 ≤ i → i < size s - 1 → 0 < get s i)
    (hz : get s (size s - 1) = 0)
    (d : Nat) {i : Int} (hi : 0 ≤ i) (hin : i + (d : Int) < size s)
    (hneq : get s (i + (d : Int)) ≠ get s i)
    (heq : ∀ k : Nat, k < d → get s (i + (k : Int)) = get s i) :
    IsS s i ↔ get s i < get s (i + (d : Int)) := by
  induction d generalizing i with
  | zero => simp at hneq
  | succ d ih =>
    rw [IsS.next hi (by omega) hp hz]
    by_cases hd : d = 0
    · subst d
      have hne : get s i ≠ get s (i + 1) := by simpa only [Int.natCast_succ, Int.natCast_zero, zero_add] using Ne.symm hneq
      simp [hne]
    · have he := heq 1 (by omega)
      change get s (i + 1) = get s i at he
      have hind : i + 1 + (d : Int) = i + ((d + 1 : Nat) : Int) := by omega
      have htail : ∀ k : Nat, k < d → get s (i + 1 + (k : Int)) = get s (i + 1) := by
        intro k hk
        rw [he, show i + 1 + (k : Int) = i + ((k + 1 : Nat) : Int) by omega]
        exact heq (k + 1) (by omega)
      have ht := ih (i := i + 1) (by omega) (by omega) (by rwa [hind, he]) htail
      rw [ht, hind, he]
      simp

theorem run_end {s : Array Int} {i : Int} (hi : 0 ≤ i) (hin : i < size s - 1)
    (hp : ∀ i, 0 ≤ i → i < size s - 1 → 0 < get s i)
    (hz : get s (size s - 1) = 0) :
    ∃ d : Nat, 0 < d ∧ i + (d : Int) < size s ∧ get s (i + (d : Int)) ≠ get s i ∧
      ∀ k : Nat, k < d → get s (i + (k : Int)) = get s i := by
  let ends (k : Nat) : Prop :=
    0 < k ∧ i + (k : Int) < size s ∧ get s (i + (k : Int)) ≠ get s i
  letI : DecidablePred ends := fun _ => inferInstanceAs (Decidable (_ ∧ _ ∧ _))
  have he : ∃ k, ends k := by
    let d := (size s - 1 - i).toNat
    have hidx : i + (d : Int) = size s - 1 := by dsimp [d]; omega
    refine ⟨d, by dsimp [d]; omega, by omega, ?_⟩
    have hpositive := hp i hi hin
    rw [hidx, hz]
    omega
  let d := Nat.find he
  obtain ⟨hd, hdn, hne⟩ := Nat.find_spec he
  refine ⟨d, hd, hdn, hne, ?_⟩
  intro k hk
  by_cases h0 : k = 0
  · simp [h0]
  · by_contra! hbad
    have hEnds : ends k := ⟨by omega, by omega, hbad⟩
    exact (Nat.find_min he hk) hEnds

theorem L_before_S {s : Array Int} {i j : Int} (hi : 0 ≤ i) (hin : i < size s)
    (hj : 0 ≤ j) (hjn : j < size s)
    (hp : ∀ i, 0 ≤ i → i < size s - 1 → 0 < get s i)
    (hz : get s (size s - 1) = 0)
    (hc : get s i = get s j) (hL : ¬IsS s i) (hS : IsS s j) : SuffixLT s i j := by
  have hli : i < size s - 1 := by
    by_contra! hbad
    exact hL (Or.inl (by omega))
  have hlj : j < size s - 1 := by
    by_contra! hbad
    have hpos := hp i hi hli
    have he : j = size s - 1 := by omega
    rw [he, hz] at hc
    omega
  obtain ⟨di, _, hin', hine, hie⟩ := run_end hi hli hp hz
  obtain ⟨dj, _, hjn', hjne, hje⟩ := run_end hj hlj hp hz
  have hLt : get s (i + (di : Int)) < get s i := by
    have hn : ¬ get s i < get s (i + (di : Int)) := fun h => hL ((run_type hp hz di hi hin' hine hie).mpr h)
    omega
  have hGt : get s j < get s (j + (dj : Int)) :=
    (run_type hp hz dj hj hjn' hjne hje).mp hS
  let d := min di dj
  have hdi : d ≤ di := min_le_left _ _
  have hdj : d ≤ dj := min_le_right _ _
  refine ⟨(d : Int), ⟨hi, hj, by omega, by omega, by omega, ?_⟩, Or.inr ⟨by omega, by omega, ?_⟩⟩
  · intro k hk hkd
    have hki := hie k.toNat (by omega)
    have hkj := hje k.toNat (by omega)
    have he : (k.toNat : Int) = k := by omega
    rw [he] at hki hkj
    exact hki.trans (hc.trans hkj.symm)
  · rcases lt_trichotomy di dj with h | rfl | h
    · have hd' : d = di := min_eq_left (le_of_lt h)
      rw [hd']
      exact hLt.trans_le (by rw [hje di h, hc])
    · have hd' : d = di := min_self _
      rw [hd']
      exact hLt.trans (hc ▸ hGt)
    · have hd' : d = dj := min_eq_right (le_of_lt h)
      rw [hd', hie dj h, hc]
      exact hGt

end Proofs.Cpp.SuffixArray
