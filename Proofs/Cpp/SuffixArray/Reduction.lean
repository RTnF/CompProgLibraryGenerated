import Proofs.Cpp.SuffixArray.BucketOrder
import Proofs.Cpp.SuffixArray.Lms

open Proofs.Cpp Proofs.Cpp.CommonPrefix Proofs.Cpp.SuffixOrder

namespace Proofs.Cpp.SuffixArray

theorem prepend_match {s : Array Int} {i j common : Int}
    (h : Matches s i j common) (ht : SuffixLT s (i + common) (j + common)) :
    SuffixLT s i j := by
  obtain ⟨hi, hj, hc, hbi, hbj, heq⟩ := h
  obtain ⟨l, ⟨_, _, hl, hli, hlj, htail⟩, hcmp⟩ := ht
  refine ⟨common + l, ⟨hi, hj, by omega, by omega, by omega, ?_⟩, ?_⟩
  · intro k hk hk'
    by_cases hshort : k < common
    · exact heq k hk hshort
    · have e := htail (k - common) (by omega) (by omega)
      rwa [show i + common + (k - common) = i + k by omega,
        show j + common + (k - common) = j + k by omega] at e
  · rwa [← add_assoc, ← add_assoc]

structure Reduction (s names : Array Int) (position : Int → Int) : Prop where
  sentinel : get names (size names - 1) = 0
  positive : ∀ i, 0 ≤ i → i < size names - 1 → 0 < get names i
  position_injective : ∀ i j, 0 ≤ i → i < size names → 0 ≤ j → j < size names →
    position i = position j → i = j
  ordered : ∀ i j, 0 ≤ i → i < size names → 0 ≤ j → j < size names →
    get names i < get names j → SuffixLT s (position i) (position j)
  equal : ∀ i j, 0 ≤ i → i < size names → 0 ≤ j → j < size names →
    i ≠ j → get names i = get names j →
    ∃ k, 0 < k ∧ Matches s (position i) (position j) k ∧
      position (i + 1) = position i + k ∧ position (j + 1) = position j + k

theorem no_proper_prefix {s : Array Int} {i j k : Int}
    (hz : get s (size s - 1) = 0)
    (hp : ∀ i, 0 ≤ i → i < size s - 1 → 0 < get s i)
    (hi : i < size s) (hm : Matches s i j k) :
    ¬ (i + k = size s ∧ j + k < size s) := by
  intro h
  have hk := hm.2.2.2.2.2 (k - 1) (by have := h.1; omega) (by omega)
  rw [show i + (k - 1) = size s - 1 by omega, hz] at hk
  have hp' := hp (j + (k - 1)) (by have := hm.2.1; omega) (by have := h.2; omega)
  omega

theorem Reduction.lift_order {s names : Array Int} {position : Int → Int}
    (red : Reduction s names position) {i j : Int} (hi : 0 ≤ i) (hin : i < size names)
    (hj : 0 ≤ j) (hjn : j < size names) (hlt : SuffixLT names i j) :
    SuffixLT s (position i) (position j) := by
  obtain ⟨h, hm, hcmp⟩ := hlt
  rcases hcmp with e | ⟨hbi, hbj, hcmp⟩
  · exact (no_proper_prefix red.sentinel red.positive hin hm e).elim
  have hn := hm.2.2.1
  let n := h.toNat
  have he : (n : Int) = h := by omega
  rw [← he] at hm hbi hbj hcmp
  clear_value n
  clear he hn h hin hjn
  induction n generalizing i j with
  | zero =>
    simp only [Int.natCast_zero, add_zero] at hbi hbj hcmp
    exact red.ordered i j hi hbi hj hbj hcmp
  | succ n ih =>
    have hneq : i ≠ j := by rintro rfl; exact lt_irrefl _ hcmp
    have hfirst : get names i = get names j := by
      simpa using hm.2.2.2.2.2 0 (by omega) (by omega)
    obtain ⟨k, _, hmatch, he, he'⟩ :=
      red.equal i j hi (by omega) hj (by omega) hneq hfirst
    have hm' : Matches names (i + 1) (j + 1) (n : Int) := by
      refine ⟨by omega, by omega, by omega, by omega, by omega, ?_⟩
      intro z hz hz'
      simpa only [← add_assoc] using hm.2.2.2.2.2 (1 + z) (by omega) (by omega)
    have hcmp' : get names (i + 1 + (n : Int)) < get names (j + 1 + (n : Int)) := by
      rwa [show i + 1 + (n : Int) = i + ((n + 1 : Nat) : Int) by omega,
        show j + 1 + (n : Int) = j + ((n + 1 : Nat) : Int) by omega]
    have htail := ih (by omega) (by omega) hcmp' (by omega) (by omega) hm'
    rw [he, he'] at htail
    exact prepend_match hmatch htail

end Proofs.Cpp.SuffixArray
