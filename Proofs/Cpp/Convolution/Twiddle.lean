import Proofs.Cpp.Convolution.Info
import Proofs.Math.NttMath

/-! # The twiddle factors of `butterfly` (library/fps/convolution.hpp)

`countr_zero(~s) = tz1 s` (the trailing ones of `s`); `om a ^ 2^b = om (a - b)`; consecutive blocks multiply the
twiddle `om (L+1) ^ rev L s` (radix 2) or `om (L+2) ^ rev L s` (radix 4) by `rate2[tz1 s]` / `rate3[tz1 s]`. -/

open Proofs.Cpp Proofs.Ntt Finset

namespace Proofs.Cpp.Convolution

theorem countrZero_compl : ∀ (w s : Nat), s + 1 < 2 ^ w → countrZero w (2 ^ w - 1 - s) = tz1 s
  | 0, s, h => by simp at h
  | w + 1, s, h => by
    simp only [countrZero]
    rcases Nat.mod_two_eq_zero_or_one s with hs | hs
    · have ht : tz1 s = 0 := by unfold tz1; simp [hs]
      rw [ht, if_neg]
      have : 2 ^ (w + 1) = 2 * 2 ^ w := by ring
      omega
    · have ht : tz1 s = tz1 (s / 2) + 1 := by rw [tz1]; simp [hs]
      have hp : 2 ^ (w + 1) = 2 * 2 ^ w := by ring
      rw [if_pos (by omega), ht, show (2 ^ (w + 1) - 1 - s) / 2 = 2 ^ w - 1 - s / 2 by omega,
        countrZero_compl w (s / 2) (by omega)]
      ring

theorem ctz_not (s : Int) (h0 : 0 ≤ s) (h : s + 1 < 2 ^ 31) :
    (Int.ofNat (countrZero 32 (~~~(UInt32.ofInt s)).toNat)) = (tz1 s.toNat : Int) := by
  have hs : (UInt32.ofInt s).toNat = s.toNat := by
    simp only [UInt32.ofInt, UInt32.toNat_ofNat']
    rw [Int.emod_eq_of_lt h0 (by omega), Nat.mod_eq_of_lt (by omega)]
  have hn : (~~~(UInt32.ofInt s)).toNat = 2 ^ 32 - 1 - s.toNat := by
    rw [UInt32.toNat_not, hs]; rfl
  rw [hn, countrZero_compl 32 s.toNat (by omega)]
  rfl

theorem om_pow (M : Nat) (g : Int) (a b R : Nat) (hR : 2 ^ R ∣ M - 1) (ha : a ≤ R) (hb : b ≤ a) :
    om M g a ^ 2 ^ b = om M g (a - b) := by
  unfold om
  rw [← pow_mul]
  congr 1
  obtain ⟨c, hc⟩ := Nat.dvd_trans (Nat.pow_dvd_pow 2 ha) hR
  rw [hc, Nat.mul_div_cancel_left _ (by positivity)]
  have : 2 ^ a = 2 ^ (a - b) * 2 ^ b := by rw [← pow_add]; congr 1; omega
  rw [this, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by positivity)]
  ring

theorem om_ne (M : Nat) [Fact M.Prime] (g : Int) (hg : (g : ZMod M) ≠ 0) (i : Nat) : om M g i ≠ 0 :=
  om_ne_zero M g hg i

/-- The twiddle update between blocks `s` and `s + 1` at level `L` (radix 2 with `off = 1`, radix 4 with `off = 2`):
`om (L+off) ^ rev L (s+1) = om (L+off) ^ rev L s * om (k+off+1) * (∏_{j<k} om (j+off+1))⁻¹`, `k = tz1 s`. -/
theorem twiddle_succ (M : Nat) [Fact M.Prime] (g : Int) (hg : (g : ZMod M) ≠ 0) (R L s off : Nat)
    (hR : 2 ^ R ∣ M - 1) (hL : L + off ≤ R) (hs : s + 1 < 2 ^ L) :
    om M g (L + off) ^ rev L (s + 1) =
      om M g (L + off) ^ rev L s * (om M g (tz1 s + off + 1) * (∏ j ∈ Finset.range (tz1 s), om M g (j + off + 1))⁻¹) := by
  obtain ⟨hrev, hk⟩ := rev_succ L s hs
  have hne := om_ne M g hg (L + off)
  have hpow : ∀ j, j < L → om M g (L + off) ^ 2 ^ (L - 1 - j) = om M g (j + off + 1) := by
    intro j hj
    rw [om_pow M g (L + off) (L - 1 - j) R hR hL (by omega)]
    congr 1; omega
  have key : om M g (L + off) ^ rev L (s + 1) * ∏ j ∈ Finset.range (tz1 s), om M g (j + off + 1) =
      om M g (L + off) ^ rev L s * om M g (tz1 s + off + 1) := by
    have e1 : ∏ j ∈ Finset.range (tz1 s), om M g (j + off + 1) =
        om M g (L + off) ^ (∑ j ∈ Finset.range (tz1 s), 2 ^ (L - 1 - j)) := by
      rw [← Finset.prod_pow_eq_pow_sum]
      apply Finset.prod_congr rfl; intro j hj
      exact (hpow j (by have := Finset.mem_range.1 hj; omega)).symm
    rw [e1, ← pow_add, hrev, pow_add, hpow (tz1 s) hk]
  have hprod : ∏ j ∈ Finset.range (tz1 s), om M g (j + off + 1) ≠ 0 := prod_ne_zero_iff.2 (fun j _ => om_ne M g hg _)
  rw [← mul_assoc, ← key]
  field_simp

end Proofs.Cpp.Convolution
