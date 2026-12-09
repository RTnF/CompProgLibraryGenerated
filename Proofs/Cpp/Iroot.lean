import Proofs.Cpp.Gen.Iroot
import Proofs.Cpp.Lib.Basic

/-! `isqrt`, `iroot_le`, `iroot` (library/number_theory/iroot.hpp)

Integer square root and `k`-th root of a 64 bit unsigned integer by binary search on `[0, 2^32)`: the result `r`
satisfies `r^k ≤ n < (r + 1)^k`. The number of halvings is bounded by the potential `phi` (at most 32, from `Nat.log2`). -/

open Std.Do Proofs.Cpp Proofs.Cpp.Gen

namespace Proofs.Cpp.Iroot

/-- The potential of a binary search with gap `g = hi - lo`: the number of halvings left. -/
def phi (g : Nat) : Nat := if g ≤ 1 then 0 else (g - 1).log2 + 1

theorem phi_step {g g' : Nat} (hg : 2 ≤ g) (h : g' ≤ g - g / 2) : phi g' + 1 ≤ phi g := by
  unfold phi
  rw [if_neg (show ¬ g ≤ 1 by omega)]
  split
  · omega
  · have h1 : 2 ^ ((g' - 1).log2) ≤ g' - 1 := Nat.log2_self_le (by omega)
    have h2 : (g' - 1).log2 + 1 ≤ (g - 1).log2 := by
      apply (Nat.le_log2 (by omega)).mpr
      rw [pow_succ]; omega
    omega

theorem phi_le (g : Nat) (h : g ≤ 2 ^ 32) : phi g ≤ 32 := by
  unfold phi
  split
  · omega
  · have : (g - 1).log2 < 32 := (Nat.log2_lt (by omega)).mpr (by omega)
    omega

theorem hi0 : ((1 : UInt64) <<< (32 : UInt64)).toNat = 2 ^ 32 := by decide

theorem mid_toNat {lo hi : UInt64} (h : lo.toNat < hi.toNat) :
    (lo + (hi - lo) / 2).toNat = lo.toNat + (hi.toNat - lo.toNat) / 2 := by
  have hs : (hi - lo).toNat = hi.toNat - lo.toNat := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))
  have hd : ((hi - lo) / 2).toNat = (hi.toNat - lo.toNat) / 2 := by rw [UInt64.toNat_div, hs]; rfl
  rw [UInt64.toNat_add, hd]
  have := UInt64.toNat_lt hi
  exact Nat.mod_eq_of_lt (by omega)

theorem sq_toNat {m : UInt64} (h : m.toNat < 2 ^ 32) : (m * m).toNat = m.toNat * m.toNat := by
  rw [UInt64.toNat_mul]; apply Nat.mod_eq_of_lt
  have : m.toNat * m.toNat < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul'' h h
  simpa using this

theorem gap_toNat {lo hi : UInt64} (h : lo.toNat ≤ hi.toNat) : (hi - lo).toNat = hi.toNat - lo.toNat :=
  UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr h)

/-- `isqrt`: the result `r` satisfies `r² ≤ n < (r + 1)²`; at most 34 steps. -/
theorem isqrt_spec (n : UInt64) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.isqrt n
    ⦃⇓ r c => ⌜r.toNat * r.toNat ≤ n.toNat ∧ n.toNat < (r.toNat + 1) * (r.toNat + 1) ∧ c ≤ t0 + 34⌝⦄ := by
  mvcgen [cp.isqrt]
  case inv =>
    exact ⟨fun ⟨lo, hi⟩ c => ⌜lo.toNat < hi.toNat ∧ hi.toNat ≤ 2 ^ 32 ∧ lo.toNat * lo.toNat ≤ n.toNat ∧
        n.toNat < hi.toNat * hi.toNat ∧ c + phi (hi.toNat - lo.toNat) ≤ t0 + 33⌝,
      fun ⟨lo, hi⟩ c => ⌜lo.toNat * lo.toNat ≤ n.toNat ∧ n.toNat < (lo.toNat + 1) * (lo.toNat + 1) ∧ c ≤ t0 + 34⌝,
      fun ⟨lo, hi⟩ => hi.toNat - lo.toNat⟩
  case vc2.step.isTrue =>
    rename_i s0 h0 hiv b lo hi s hI hgap
    simp only [lo, hi] at hI hgap ⊢
    obtain ⟨h1, h2, h3, h4, h5⟩ := hI
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, gt_iff_lt, UInt64.lt_iff_toNat_lt, not_lt] at hgap
    rw [gap_toNat (by omega)] at hgap
    have : b.2.toNat = b.1.toNat + 1 := by simp at hgap; omega
    refine ⟨h3, by rw [← this]; exact h4, ?_⟩
    have : phi (b.2.toNat - b.1.toNat) = 0 := by unfold phi; rw [if_pos (by omega)]
    omega
  case vc3.step.isFalse.isTrue =>
    rename_i s0 h0 hiv b lo hi s hI hgap mid hc
    simp only [lo, hi, mid] at hI hgap hc ⊢
    obtain ⟨h1, h2, h3, h4, h5⟩ := hI
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, gt_iff_lt, UInt64.lt_iff_toNat_lt, not_lt,
      Bool.not_eq_false, decide_eq_true_eq] at hgap
    rw [gap_toNat (by omega)] at hgap
    simp at hgap
    have hm := mid_toNat (lo := b.1) (hi := b.2) h1
    simp only [decide_eq_true_eq, UInt64.le_iff_toNat_le] at hc
    rw [sq_toNat (by omega), hm] at hc
    have := phi_step (g := b.2.toNat - b.1.toNat) (g' := b.2.toNat - (b.1.toNat + (b.2.toNat - b.1.toNat) / 2))
      (by omega) (by omega)
    rw [hm]
    refine ⟨⟨by omega, h2, hc, h4, by omega⟩, by omega⟩
  case vc4.step.isFalse.isFalse =>
    rename_i s0 h0 hiv b lo hi s hI hgap mid hc
    simp only [lo, hi, mid] at hI hgap hc ⊢
    obtain ⟨h1, h2, h3, h4, h5⟩ := hI
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, gt_iff_lt, UInt64.lt_iff_toNat_lt, not_lt,
      Bool.not_eq_false, decide_eq_true_eq] at hgap
    rw [gap_toNat (by omega)] at hgap
    simp at hgap
    have hm := mid_toNat (lo := b.1) (hi := b.2) h1
    simp only [decide_eq_true_eq, UInt64.le_iff_toNat_le, not_le, Bool.not_eq_true, decide_eq_false_iff_not] at hc
    rw [sq_toNat (by omega), hm] at hc
    have := phi_step (g := b.2.toNat - b.1.toNat) (g' := b.1.toNat + (b.2.toNat - b.1.toNat) / 2 - b.1.toNat)
      (by omega) (by omega)
    rw [hm]
    refine ⟨⟨by omega, by omega, h3, hc, by omega⟩, by omega⟩
  case vc5.pre =>
    rename_i s h0 hiv
    have e : hiv.toNat = 2 ^ 32 := hi0
    simp only [UInt64.toNat_zero, e]
    have := UInt64.toNat_lt n
    have := phi_le (2 ^ 32) (le_refl _)
    refine ⟨⟨by norm_num, le_refl _, by simp, by norm_num; omega, by simp; have := phi_le 4294967296 (by norm_num); omega⟩, ?_⟩
    simp only [fuel]; norm_num
  case vc6.post.success =>
    rename_i hD
    exact hD


theorem pow_le_pow_of_one_le {r a b : Nat} (hr : 1 ≤ r) (h : a ≤ b) : r ^ a ≤ r ^ b := Nat.pow_le_pow_right hr h

/-- `iroot_le`: the result is `r^k ≤ n`, in at most `k + 2` steps. -/
theorem iroot_le_spec (r : UInt64) (k : Int) (n : UInt64) (hk : 1 ≤ k) (hk2 : k < 2 ^ 31) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.iroot_le r k n
    ⦃⇓ b c => ⌜(b = true ↔ r.toNat ^ k.toNat ≤ n.toNat) ∧ c ≤ t0 + 2 + k.toNat⌝⦄ := by
  mvcgen [cp.iroot_le]
  case inv =>
    exact ⟨fun ⟨p, i, ok⟩ c => ⌜0 ≤ i ∧ i ≤ k ∧ (ok = true → p.toNat = r.toNat ^ i.toNat ∧
        (i = 0 ∨ r.toNat ^ i.toNat ≤ n.toNat)) ∧ (ok = false → n.toNat < r.toNat ^ k.toNat ∧ i < k) ∧
        c ≤ t0 + 1 + i.toNat + (if ok then 0 else 1)⌝,
      fun ⟨_, _, ok⟩ c => ⌜(ok = true ↔ r.toNat ^ k.toNat ≤ n.toNat) ∧ c ≤ t0 + 2 + k.toNat⌝,
      fun ⟨_, i, ok⟩ => (k - i).toNat + (if ok then 1 else 0)⟩
  case vc2.step.isTrue =>
    rename_i s0 h0 b p ss i ok s hI hcond
    simp only [p, ss, i, ok] at *
    obtain ⟨P, I, O⟩ := b
    simp only at hI hcond ⊢
    obtain ⟨h1, h2, h3, h4, h5⟩ := hI
    cases O with
    | true =>
      simp at hcond h3 h5
      have hik : I = k := by omega
      subst hik
      refine ⟨⟨fun _ => ?_, fun _ => rfl⟩, by omega⟩
      rcases h3.2 with h | h
      · omega
      · exact h
    | false =>
      simp at h4 h5
      refine ⟨⟨fun h => absurd h (by simp), fun h => by omega⟩, by omega⟩
  case vc3.step.isFalse.isTrue =>
    rename_i s0 h0 b p ss i ok s hI hcond hc
    simp only [p, ss, i, ok] at *
    obtain ⟨P, I, O⟩ := b
    simp only at hI hcond hc ⊢
    obtain ⟨h1, h2, h3, h4, h5⟩ := hI
    simp only [Bool.and_eq_true, decide_eq_true_eq, gt_iff_lt, UInt64.lt_iff_toNat_lt, UInt64.toNat_div] at hc
    cases O with
    | false => simp at hcond
    | true =>
    simp at hcond h3 h5
    obtain ⟨hp, -⟩ := h3
    have hr0 : 0 < r.toNat := by
      rcases Nat.eq_zero_or_pos r.toNat with h | h
      · exact absurd (UInt64.toNat_inj.mp (by simpa using h)) hc.1
      · exact h
    rw [hp] at hc
    have hlt : n.toNat < r.toNat ^ I.toNat * r.toNat := (Nat.div_lt_iff_lt_mul hr0).mp hc.2
    have hmono : r.toNat ^ (I.toNat + 1) ≤ r.toNat ^ k.toNat := Nat.pow_le_pow_right hr0 (by omega)
    rw [pow_succ] at hmono
    refine ⟨⟨h1, h2, fun h => absurd h (by simp), fun _ => ⟨by omega, by omega⟩, by simp; omega⟩, by simp⟩
  case vc4.step.isFalse.isFalse =>
    rename_i s0 h0 b p0 ss i0 ok s hI hcond hc p i
    simp only [p0, ss, i0, ok, p, i] at *
    obtain ⟨P, I, O⟩ := b
    simp only at hI hcond hc ⊢
    obtain ⟨h1, h2, h3, h4, h5⟩ := hI
    simp only [Bool.and_eq_true, decide_eq_true_eq, gt_iff_lt, UInt64.lt_iff_toNat_lt, UInt64.toNat_div,
      not_and, not_lt] at hc
    cases O with
    | false => simp at hcond
    | true =>
    simp at hcond h3 h5
    obtain ⟨hp, -⟩ := h3
    have hi1 : (I + 1).toNat = I.toNat + 1 := by omega
    have hn := UInt64.toNat_lt n
    have key : (P * r).toNat = r.toNat ^ (I.toNat + 1) ∧ r.toNat ^ (I.toNat + 1) ≤ n.toNat := by
      by_cases hr : r = 0
      · subst hr; simp
      · have hr0 : 0 < r.toNat := by
          rcases Nat.eq_zero_or_pos r.toNat with h | h
          · exact absurd (UInt64.toNat_inj.mp (by simpa using h)) hr
          · exact h
        have hle := hc hr
        rw [hp] at hle
        have hm : r.toNat ^ I.toNat * r.toNat ≤ n.toNat := (Nat.le_div_iff_mul_le hr0).mp hle
        rw [UInt64.toNat_mul, hp, pow_succ]
        refine ⟨Nat.mod_eq_of_lt ?_, hm⟩
        have : UInt64.size = 2 ^ 64 := rfl
        omega
    rw [hi1]
    refine ⟨⟨by omega, by omega, fun _ => ⟨key.1, Or.inr key.2⟩, fun h => absurd h (by simp), by simp; omega⟩,
      by simp; omega⟩
  case vc5.pre =>
    rename_i s h0
    refine ⟨⟨le_refl _, by omega, fun _ => ⟨by simp, Or.inl rfl⟩, fun h => absurd h (by simp), by simp; omega⟩,
      by simp [fuel]; omega⟩
  case vc6.post.success =>
    rename_i hD
    exact hD


/-- `iroot`: the result `r` satisfies `r^k ≤ n < (r + 1)^k`; at most `2 + 32 (k + 3)` steps. -/
theorem iroot_spec (n : UInt64) (k : Int) (hk : 1 ≤ k) (hk2 : k < 2 ^ 31) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.iroot n k
    ⦃⇓ r c => ⌜r.toNat ^ k.toNat ≤ n.toNat ∧ n.toNat < (r.toNat + 1) ^ k.toNat ∧
      c ≤ t0 + 2 + 32 * (k.toNat + 3)⌝⦄ := by
  mvcgen [cp.iroot, iroot_le_spec]
  case inv =>
    exact ⟨fun ⟨lo, hi⟩ c => ⌜lo.toNat < hi.toNat ∧ hi.toNat ≤ 2 ^ 32 ∧ lo.toNat ^ k.toNat ≤ n.toNat ∧
        n.toNat < hi.toNat ^ k.toNat ∧ c + (k.toNat + 3) * phi (hi.toNat - lo.toNat) ≤ t0 + 1 + 32 * (k.toNat + 3)⌝,
      fun ⟨lo, hi⟩ c => ⌜lo.toNat ^ k.toNat ≤ n.toNat ∧ n.toNat < (lo.toNat + 1) ^ k.toNat ∧
        c ≤ t0 + 2 + 32 * (k.toNat + 3)⌝,
      fun ⟨lo, hi⟩ => hi.toNat - lo.toNat⟩
  case vc1.isTrue =>
    rename_i s0 h0 hk1
    simp only [decide_eq_true_eq] at hk1
    subst hk1
    simp only [Int.toNat_one, pow_one]
    omega
  case vc2.isFalse.isTrue =>
    rename_i s0 h0 hk1 hk64
    simp only [decide_eq_true_eq, ge_iff_le] at hk64
    have hn := UInt64.toNat_lt n
    have h64 : 2 ^ 64 ≤ 2 ^ k.toNat := Nat.pow_le_pow_right (by norm_num) (by omega)
    refine ⟨?_, ?_, by omega⟩ <;> by_cases hn0 : n = 0 <;> simp [hn0]
    · exact ⟨rfl, by omega⟩
    · have : n.toNat ≠ 0 := fun h => hn0 (UInt64.toNat_inj.mp (by simpa using h))
      omega
    · exact lt_of_lt_of_le hn h64
  case vc4.step.isTrue =>
    rename_i s0 h0 hk1 hk64 hiv b lo hi s hI hgap
    simp only [lo, hi] at hI hgap ⊢
    obtain ⟨h1, h2, h3, h4, h5⟩ := hI
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, gt_iff_lt, UInt64.lt_iff_toNat_lt, not_lt] at hgap
    rw [gap_toNat (by omega)] at hgap
    have : b.2.toNat = b.1.toNat + 1 := by simp at hgap; omega
    refine ⟨h3, by rw [← this]; exact h4, ?_⟩
    omega
  case vc7.step.isFalse.post.success.isTrue =>
    rename_i s0 h0 hk1 hk64 hiv b lo hi s1 hI hgap mid rb hrb s hR
    simp only [lo, hi, mid] at hI hgap hR ⊢
    obtain ⟨h1, h2, h3, h4, h5⟩ := hI
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, gt_iff_lt, UInt64.lt_iff_toNat_lt, not_lt,
      Bool.not_eq_false, decide_eq_true_eq] at hgap
    rw [gap_toNat (by omega)] at hgap
    simp at hgap
    have hm := mid_toNat (lo := b.1) (hi := b.2) h1
    have hle := hR.1.mp hrb
    rw [hm] at hle
    have hp := phi_step (g := b.2.toNat - b.1.toNat) (g' := b.2.toNat - (b.1.toNat + (b.2.toNat - b.1.toNat) / 2))
      (by omega) (by omega)
    have hp2 := Nat.mul_le_mul_left (k.toNat + 3) hp
    rw [Nat.mul_add] at hp2
    rw [hm]
    refine ⟨⟨by omega, h2, hle, h4, by omega⟩, by omega⟩
  case vc8.step.isFalse.post.success.isFalse =>
    rename_i s0 h0 hk1 hk64 hiv b lo hi s1 hI hgap mid rb hrb s hR
    simp only [lo, hi, mid] at hI hgap hR ⊢
    obtain ⟨h1, h2, h3, h4, h5⟩ := hI
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, gt_iff_lt, UInt64.lt_iff_toNat_lt, not_lt,
      Bool.not_eq_false, decide_eq_true_eq] at hgap
    rw [gap_toNat (by omega)] at hgap
    simp at hgap
    have hm := mid_toNat (lo := b.1) (hi := b.2) h1
    have hlt : n.toNat < (b.1 + (b.2 - b.1) / 2).toNat ^ k.toNat := by
      by_contra h; simp only [not_lt] at h; have := hR.1.mpr h; simp_all
    rw [hm] at hlt
    have hp := phi_step (g := b.2.toNat - b.1.toNat) (g' := b.1.toNat + (b.2.toNat - b.1.toNat) / 2 - b.1.toNat)
      (by omega) (by omega)
    have hp2 := Nat.mul_le_mul_left (k.toNat + 3) hp
    rw [Nat.mul_add] at hp2
    rw [hm]
    refine ⟨⟨by omega, by omega, h3, hlt, by omega⟩, by omega⟩
  case vc9.isFalse.isFalse.pre =>
    rename_i s h0 hk1 hk64 hiv
    simp only [decide_eq_true_eq, ge_iff_le, not_le] at hk1 hk64
    have e : hiv.toNat = 2 ^ 32 := hi0
    simp only [UInt64.toNat_zero, e]
    have hn := UInt64.toNat_lt n
    have hk0 : 0 < k.toNat := by omega
    have hpow : 2 ^ 64 ≤ (2 ^ 32) ^ k.toNat := by
      rw [← pow_mul]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have := phi_le 4294967296 (by norm_num)
    have hp2 := Nat.mul_le_mul_left (k.toNat + 3) this
    refine ⟨⟨by norm_num, le_refl _, by simp [Nat.zero_pow hk0], by simpa using (by omega : n.toNat < (2 ^ 32) ^ k.toNat),
      by simp; omega⟩, ?_⟩
    simp only [fuel]; norm_num
  case vc10.isFalse.isFalse.post.success =>
    rename_i hD
    exact hD


end Proofs.Cpp.Iroot
