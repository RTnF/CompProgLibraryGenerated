import Proofs.Cpp.SuffixArray.BucketOrder

open Proofs.Cpp Proofs.Cpp.CommonPrefix Proofs.Cpp.SuffixOrder

namespace Proofs.Cpp.SuffixArray

theorem symm_matches {s : Array Int} {i j k : Int} (h : Matches s i j k) : Matches s j i k := by
  obtain ⟨hi, hj, hk, hbi, hbj, he⟩ := h
  exact ⟨hj, hi, hk, hbj, hbi, fun d hd hdk => (he d hd hdk).symm⟩

theorem suffix_total {s : Array Int} {i j : Int} (hi : 0 ≤ i) (hin : i < size s)
    (hj : 0 ≤ j) (hjn : j < size s) (he : i ≠ j) :
    SuffixLT s i j ∨ SuffixLT s j i := by
  let m := min (size s - i) (size s - j)
  have hmi : m ≤ size s - i := min_le_left _ _
  have hmj : m ≤ size s - j := min_le_right _ _
  have hm : 0 < m := lt_min (by omega) (by omega)
  let mismatch (k : Nat) : Prop :=
    (k : Int) < m ∧ get s (i + (k : Int)) ≠ get s (j + (k : Int))
  let : DecidablePred mismatch := fun _ => inferInstanceAs (Decidable (_ ∧ _))
  by_cases hbad : ∃ k, mismatch k
  · let d := Nat.find hbad
    obtain ⟨hd, hdiff⟩ := Nat.find_spec hbad
    have heq : Matches s i j (d : Int) := by
      refine ⟨hi, hj, by omega, by omega, by omega, ?_⟩
      intro k hk hk'
      have hcast : (k.toNat : Int) = k := by omega
      by_contra! hn
      apply Nat.find_min hbad (m := k.toNat) (by omega)
      exact ⟨by omega, by rwa [hcast]⟩
    rcases lt_or_gt_of_ne hdiff with hlt | hlt
    · exact Or.inl ⟨(d : Int), heq, Or.inr ⟨by omega, by omega, hlt⟩⟩
    · exact Or.inr ⟨(d : Int), symm_matches heq, Or.inr ⟨by omega, by omega, hlt⟩⟩
  · have heq : Matches s i j m := by
      refine ⟨hi, hj, by omega, by omega, by omega, ?_⟩
      intro k hk hk'
      have hcast : (k.toNat : Int) = k := by omega
      by_contra! hn
      exact hbad ⟨k.toNat, by omega, by rwa [hcast]⟩
    rcases lt_or_gt_of_ne he with hlt | hlt
    · right
      have he' : m = size s - j := min_eq_right (by omega)
      exact ⟨m, symm_matches heq, Or.inl ⟨by omega, by omega⟩⟩
    · left
      have he' : m = size s - i := min_eq_left (by omega)
      exact ⟨m, heq, Or.inl ⟨by omega, by omega⟩⟩

theorem L_decreases {s : Array Int} {i : Int} (hi : 0 ≤ i) (hin : i + 1 < size s)
    (hL : ¬IsS s i) : SuffixLT s (i + 1) i := by
  exact (suffix_total hi (by omega) (by omega) hin (by omega)).resolve_left (fun h => hL (Or.inr h))

end Proofs.Cpp.SuffixArray
