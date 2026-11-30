import Proofs.Cpp.Gen.Convolution
import Proofs.Cpp.Lib.Basic
import Proofs.Cpp.SafeMod
import Proofs.Cpp.PowMod

/-! # The scalar helpers of library/fps/convolution.hpp

`countr_zero_constexpr(n)` for `n ≠ 0`: the number of low zero bits, in `countrZero + 2` steps. -/

open Std.Do Proofs.Cpp Proofs.Cpp.Gen

namespace Proofs.Cpp.Convolution

theorem bit_low {n x : Nat} (h : 2 ^ (x + 1) ∣ n) : n / 2 ^ x % 2 = 0 := by
  obtain ⟨k, rfl⟩ := h
  rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by positivity)]; simp

theorem bit_at {n x : Nat} (h1 : 2 ^ x ∣ n) (h2 : ¬ 2 ^ (x + 1) ∣ n) : n / 2 ^ x % 2 = 1 := by
  obtain ⟨k, rfl⟩ := h1
  rw [Nat.mul_div_cancel_left _ (by positivity)]
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · exfalso; apply h2; obtain ⟨j, rfl⟩ := Nat.dvd_of_mod_eq_zero h
    exact ⟨j, by rw [Nat.pow_succ]; ring⟩
  · exact h

theorem shift_bit (n : UInt32) (x : Int) (h0 : 0 ≤ x) (h32 : x < 32) :
    ((n >>> UInt32.ofInt x) &&& (1 : UInt32) ≠ 0) ↔ n.toNat / 2 ^ x.toNat % 2 = 1 := by
  have hx : (UInt32.ofInt x).toNat = x.toNat := by
    simp only [UInt32.ofInt, UInt32.toNat_ofNat']
    rw [Int.emod_eq_of_lt h0 (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [ne_eq, ← UInt32.toNat_inj]
  simp only [UInt32.toNat_and, UInt32.toNat_shiftRight, hx, UInt32.toNat_one, UInt32.toNat_zero,
    Nat.mod_eq_of_lt (show x.toNat < 32 by omega), Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
  omega

/-- `countr_zero_constexpr(n)`, `n ≠ 0`. -/
theorem countr_zero_constexpr_spec (n : UInt32) (hn : n ≠ 0) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.countr_zero_constexpr n
    ⦃⇓ r c => ⌜r = (countrZero 32 n.toNat : Int) ∧ c = t0 + 2 + countrZero 32 n.toNat⌝⦄ := by
  have hn' : n.toNat ≠ 0 := by intro h; apply hn; exact UInt32.toNat_inj.mp (by simpa using h)
  have hlt := n.toNat_lt
  obtain ⟨hle, hdvd, hmax⟩ := countrZero_spec 32 n.toNat
  set z := countrZero 32 n.toNat with hz
  have hz32 : z < 32 := by
    rcases Nat.lt_or_ge z 32 with h | h
    · exact h
    · exfalso
      have : 2 ^ 32 ∣ n.toNat := Nat.pow_dvd_of_le_of_pow_dvd (by omega) hdvd
      exact hn' (Nat.eq_zero_of_dvd_of_lt this (by simpa using hlt))
  mvcgen [cp.countr_zero_constexpr]
  case vc1.inv =>
    exact ⟨fun b k => ⌜0 ≤ b ∧ b ≤ z ∧ k = t0 + 1 + b.toNat⌝, fun b k => ⌜b = z ∧ k = t0 + 2 + z⌝,
      fun b => 32 - b.toNat⟩
  case vc2.step.isTrue =>
    rename_i b k hinv hb
    obtain ⟨h0, hle', hk⟩ := hinv
    simp only [Bool.not_not, decide_eq_true_eq] at hb
    rw [shift_bit n b h0 (by omega)] at hb
    have : b.toNat = z := by
      by_contra hne
      have := bit_low (Nat.pow_dvd_of_le_of_pow_dvd (show b.toNat + 1 ≤ z by omega) hdvd)
      omega
    exact ⟨by omega, by omega⟩
  case vc3.step.isFalse =>
    rename_i b k hinv hb x
    obtain ⟨h0, hle', hk⟩ := hinv
    simp only [Bool.not_not, decide_eq_true_eq] at hb
    rw [shift_bit n b h0 (by omega)] at hb
    have hbz : b.toNat ≠ z := by
      intro he; apply hb; rw [he]; exact bit_at hdvd (hmax hz32)
    simp +zetaDelta only
    exact ⟨⟨by omega, by omega, by omega⟩, by omega⟩
  case vc4.pre => exact ⟨⟨le_refl _, by omega, by simp_all⟩, by unfold Cpp.fuel; simp⟩
  case vc5.post.success =>
    rename_i r k h
    obtain ⟨h1, h2⟩ := h
    exact ⟨by rw [h1], h2⟩

theorem cshr_one (n : Int) : Cpp.shr n 1 = n / 2 := by
  unfold Cpp.shr; rw [Int.shiftRight_eq_div_pow]; rfl

theorem cland_one (n : Int) (h : 0 ≤ n) : Cpp.land n 1 = n % 2 := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h
  show Int.ofNat (k &&& 1) = _
  rw [Nat.and_one_is_mod, Int.ofNat_eq_coe, Int.natCast_mod]; rfl

theorem mulmod32 (a b m : UInt64) (hm : m.toNat < 2 ^ 31) (ha : a.toNat < m.toNat) (hb : b.toNat < m.toNat) :
    (a * b % m).toNat = a.toNat * b.toNat % m.toNat := by
  have : a.toNat * b.toNat < 2 ^ 64 := by
    calc a.toNat * b.toNat < 2 ^ 31 * 2 ^ 31 := Nat.mul_lt_mul'' (by omega) (by omega)
      _ < 2 ^ 64 := by norm_num
  rw [UInt64.toNat_mod, UInt64.toNat_mul, Nat.mod_eq_of_lt this]

/-- `pow_mod_constexpr(x, n, m)` for `0 ≤ n < 2^63` and `1 ≤ m < 2^31`: `(x mod m)^n mod m`. -/
theorem pow_mod_constexpr_spec (x n m : Int) (hn : 0 ≤ n) (hn2 : n < 2 ^ 63) (hm1 : 1 ≤ m) (hm : m < 2 ^ 31)
    (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.pow_mod_constexpr x n m
    ⦃⇓ r c => ⌜r = (x % m) ^ n.toNat % m ∧ c ≤ t0 + 4 + bitWidth n.toNat⌝⦄ := by
  mvcgen [cp.pow_mod_constexpr, Proofs.Cpp.SafeMod.safe_mod_spec]
  case vc1.isTrue =>
    rename_i h; simp only [decide_eq_true_eq] at h; subst h
    exact ⟨by simp, by omega⟩
  case vc3.inv =>
    exact ⟨fun b k => ⌜0 ≤ b.1 ∧ b.2.1.toNat < m.toNat ∧ b.2.2.toNat < m.toNat ∧
              b.2.1.toNat * b.2.2.toNat ^ b.1.toNat % m.toNat = (x % m).toNat ^ n.toNat % m.toNat ∧
              k + bitWidth b.1.toNat = t0 + 2 + bitWidth n.toNat⌝,
           fun b k => ⌜b.2.1.toNat = (x % m).toNat ^ n.toNat % m.toNat ∧ k = t0 + 3 + bitWidth n.toNat⌝,
           fun b => b.1.toNat⟩
  case vc5.step.isFalse.isTrue =>
    rename_i b _ _ _ _ k hinv hnz _ hodd _ _ _
    obtain ⟨n0, r0, y0⟩ := b
    simp +zetaDelta only at hinv hnz hodd ⊢
    have hm32 : ((UInt32.ofInt m).toUInt64).toNat = m.toNat := by
      rw [UInt32.toNat_toUInt64]; simp only [UInt32.ofInt, UInt32.toNat_ofNat']
      rw [Int.emod_eq_of_lt (by omega) (by omega), Nat.mod_eq_of_lt (by omega)]
    obtain ⟨h0, hr, hy, he, hk⟩ := hinv
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_not, ne_eq] at hnz
    have hN : 0 < n0.toNat := by omega
    have hpar := cland_one n0 h0
    have hsh := cshr_one n0
    have hbw := bitWidth_div_two n0.toNat hN
    have hdiv : (n0 / 2).toNat = n0.toNat / 2 := by omega
    have key := Proofs.Cpp.PowMod.step_eq r0.toNat y0.toNat n0.toNat m.toNat
    simp only [decide_eq_true_eq] at hodd
    have hp : n0.toNat % 2 = 1 := by omega
    rw [if_pos hp] at key
    refine ⟨⟨by rw [hsh]; omega, ?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [UInt64.toNat_mod, hm32]; exact Nat.mod_lt _ (by omega)
    · rw [UInt64.toNat_mod, hm32]; exact Nat.mod_lt _ (by omega)
    · rw [hsh, hdiv, mulmod32 _ _ _ (by rw [hm32]; omega) (by rw [hm32]; exact hr) (by rw [hm32]; exact hy),
        mulmod32 _ _ _ (by rw [hm32]; omega) (by rw [hm32]; exact hy) (by rw [hm32]; exact hy), hm32, key, he]
    · rw [hsh, hdiv]; omega
    · rw [hsh]; omega
  case vc6.step.isFalse.isFalse =>
    rename_i b _ _ _ _ k hinv hnz _ hodd _ _
    obtain ⟨n0, r0, y0⟩ := b
    simp +zetaDelta only at hinv hnz hodd ⊢
    have hm32 : ((UInt32.ofInt m).toUInt64).toNat = m.toNat := by
      rw [UInt32.toNat_toUInt64]; simp only [UInt32.ofInt, UInt32.toNat_ofNat']
      rw [Int.emod_eq_of_lt (by omega) (by omega), Nat.mod_eq_of_lt (by omega)]
    obtain ⟨h0, hr, hy, he, hk⟩ := hinv
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_not, ne_eq] at hnz
    have hN : 0 < n0.toNat := by omega
    have hpar := cland_one n0 h0
    have hsh := cshr_one n0
    have hbw := bitWidth_div_two n0.toNat hN
    have hdiv : (n0 / 2).toNat = n0.toNat / 2 := by omega
    have key := Proofs.Cpp.PowMod.step_eq r0.toNat y0.toNat n0.toNat m.toNat
    simp only [decide_eq_true_eq, not_not] at hodd
    have hp : ¬ n0.toNat % 2 = 1 := by omega
    rw [if_neg hp] at key
    refine ⟨⟨by rw [hsh]; omega, hr, ?_, ?_, ?_⟩, ?_⟩
    · rw [UInt64.toNat_mod, hm32]; exact Nat.mod_lt _ (by omega)
    · rw [hsh, hdiv, mulmod32 _ _ _ (by rw [hm32]; omega) (by rw [hm32]; exact hy) (by rw [hm32]; exact hy),
        hm32, key, he]
    · rw [hsh, hdiv]; omega
    · rw [hsh]; omega
  case vc4.step.isTrue =>
    rename_i b _ _ _ _ k hinv hz
    obtain ⟨n0, r0, y0⟩ := b
    simp +zetaDelta only at hinv hz ⊢
    obtain ⟨h0, hr, hy, he, hk⟩ := hinv
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, ne_eq, not_not, Bool.not_eq_eq_eq_not,
      Bool.not_true, decide_eq_false_iff_not] at hz
    have hz' : n0 = 0 := by simpa using hz
    subst hz'
    simp only [Int.toNat_zero, pow_zero, Nat.mul_one, Nat.mod_eq_of_lt hr] at he
    have hb0 : bitWidth (0 : Int).toNat = 0 := rfl
    exact ⟨he, by omega⟩
  case vc7.isFalse.pre =>
    rename_i k hk hm' _ _
    simp +zetaDelta only [decide_eq_true_eq] at hm' ⊢
    have hx0 := Int.emod_nonneg x (show m ≠ 0 by omega)
    have hx1 := Int.emod_lt_of_pos x (show 0 < m by omega)
    have hy : (UInt64.ofInt (x % m)).toNat = (x % m).toNat := by
      simp only [UInt64.ofInt, UInt64.toNat_ofNat']
      rw [Int.emod_eq_of_lt hx0 (by omega), Nat.mod_eq_of_lt (by omega)]
    refine ⟨⟨hn, by simp; omega, by rw [hy]; omega, by rw [hy]; simp, by omega⟩, ?_⟩
    unfold Cpp.fuel; omega
  case vc8.isFalse.post.success =>
    rename_i _ _ _ _ b _ _ k hpost
    obtain ⟨he, hk⟩ := hpost
    simp +zetaDelta only at he hk ⊢
    have hx0 := Int.emod_nonneg x (show m ≠ 0 by omega)
    have hM : (m.toNat : Int) = m := by omega
    have hlt : b.2.1.toNat < m.toNat := by rw [he]; exact Nat.mod_lt _ (by omega)
    refine ⟨?_, by omega⟩
    unfold Cpp.toSigned
    rw [if_pos (by rw [Nat.mod_eq_of_lt (by omega)]; omega), Nat.mod_eq_of_lt (by omega), he]
    push_cast
    rw [Int.toNat_of_nonneg hx0, hM]

end Proofs.Cpp.Convolution
