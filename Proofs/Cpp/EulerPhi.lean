import Mathlib.Data.Nat.Totient
import Proofs.Cpp.Gen.EulerPhi
import Proofs.Cpp.Lib.Basic
import Proofs.Math.PhiMath

/-! # `euler_phi` (library/number_theory/euler_phi.hpp)

The trial-division loop keeps `PhiMath.PhiInv`; the inner loop removes the factor `p` completely (`phi_div`), and the
remaining `m` is `1` or a prime (`phi_end`). The result is `Nat.totient n` in `O(√n)` steps. -/

open Std.Do Proofs.Cpp Proofs.Cpp.Gen Proofs.PhiMath

namespace Proofs.Cpp.EulerPhi

theorem mod_zero_iff {m p : Int} (hm : 0 ≤ m) (hp : 0 < p) : mod m p = 0 ↔ p.toNat ∣ m.toNat := by
  simp only [mod]; rw [Int.tmod_eq_emod_of_nonneg hm]
  rw [← Int.natCast_dvd_natCast, Int.toNat_of_nonneg hm, Int.toNat_of_nonneg hp.le]
  exact Int.dvd_iff_emod_eq_zero.symm

theorem div_toNat {m p : Int} (hm : 0 ≤ m) (hp : 0 < p) : (div m p).toNat = m.toNat / p.toNat := by
  simp only [div]; rw [Int.tdiv_eq_ediv_of_nonneg hm]
  have : m / p = ((m.toNat / p.toNat : Nat) : Int) := by
    rw [Int.natCast_ediv, Int.toNat_of_nonneg hm, Int.toNat_of_nonneg hp.le]
  rw [this, Int.toNat_natCast]

theorem euler_phi_spec (n : Nat) (h1 : 1 ≤ n) (hn : n < 2 ^ 62) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.euler_phi n
    ⦃⇓ r c => ⌜r = (Nat.totient n : Int) ∧ c ≤ t0 + 5 + 2 * Nat.sqrt n + 2 * Nat.log2 n⌝⦄ := by
  mvcgen [cp.euler_phi]
  case vc1.inv =>
    exact ⟨fun W c => ⌜1 ≤ W.1 ∧ 2 ≤ W.2.2 ∧ 0 ≤ W.2.1 ∧ PhiInv n W.1.toNat W.2.2.toNat W.2.1.toNat ∧
        (W.2.2 - 1) * (W.2.2 - 1) ≤ n ∧ ∃ D : Nat, 2 ^ D * W.1.toNat ≤ n ∧ c ≤ t0 + 1 + 2 * W.2.2.toNat + 2 * D⌝,
      fun W c => ⌜1 ≤ W.1 ∧ 2 ≤ W.2.2 ∧ 0 ≤ W.2.1 ∧ PhiInv n W.1.toNat W.2.2.toNat W.2.1.toNat ∧
        (W.2.2 - 1) * (W.2.2 - 1) ≤ n ∧ W.1 < W.2.2 * W.2.2 ∧
        ∃ D : Nat, 2 ^ D * W.1.toNat ≤ n ∧ c ≤ t0 + 2 + 2 * W.2.2.toNat + 2 * D⌝,
      fun W => ((n : Int) + 2 - W.2.2).toNat⟩
  case vc3.inv =>
    rename_i s0 h0 n00 W N1 S1 R1 P s1 hI hcond jp hdiv R2
    exact ⟨fun m c => ⌜1 ≤ m ∧ ∃ k : Nat, N1.toNat = P.toNat ^ k * m.toNat ∧ (k = 0 → P.toNat ∣ m.toNat) ∧
        c ≤ s1 + 1 + k⌝,
      fun m c => ⌜1 ≤ m ∧ ∃ k : Nat, 1 ≤ k ∧ N1.toNat = P.toNat ^ k * m.toNat ∧ ¬ P.toNat ∣ m.toNat ∧
        c ≤ s1 + 2 + k⌝,
      fun m => m.toNat⟩
  case vc9.pre =>
    rename_i s0 h0 n00
    refine ⟨⟨by simp only [n00]; omega, by simp, by simp only [n00]; omega, ?_, by simp; omega, 0, by simp [n00], ?_⟩, ?_⟩
    · simp only [n00, Int.toNat_natCast]; exact phi_start h1
    · simp; omega
    · simp only [fuel, n00]; have : (2:Nat) ^ 62 < 2 ^ 64 := by decide
      omega
  case vc2.step.isTrue =>
    rename_i s0 h0 n00 W N1 S1 R1 P s hinv hcond
    obtain ⟨i1, i2, i3, i4, i5, D, i6, i7⟩ := hinv
    have hc : ¬ (P * P ≤ N1) := by simpa using hcond
    dsimp only [N1, S1, R1, P] at *
    exact ⟨i1, i2, i3, i4, i5, by omega, D, i6, by omega⟩
  case vc8.step.isFalse.isFalse =>
    rename_i s0 h0 n00 W N1 S1 R1 P s hinv hcond jp hnd P'
    obtain ⟨i1, i2, i3, i4, i5, D, i6, i7⟩ := hinv
    have hc : P * P ≤ N1 := by simpa using hcond
    have hnd2 : ¬ mod N1 P = 0 := by simpa using hnd
    dsimp only [N1, S1, R1, P, P'] at *
    have hNn : W.1 ≤ n := by
      have := Nat.le_of_dvd (by omega) i4.2.1; omega
    have hpn : W.2.2 ≤ n := by nlinarith
    have hnd' : ¬ W.2.2.toNat ∣ W.1.toNat := fun h => hnd2 ((mod_zero_iff (by omega) (by omega)).mpr h)
    have hP : (W.2.2 + 1).toNat = W.2.2.toNat + 1 := by omega
    refine ⟨⟨i1, by omega, i3, by rw [hP]; exact phi_skip i4 hnd', by nlinarith, D, i6, by rw [hP]; omega⟩, ?_⟩
    omega
  case vc6.step.isFalse.isTrue.pre =>
    rename_i s0 h0 n00 W N1 S1 R1 P s1 hI hcond jp hdiv R2
    obtain ⟨i1, i2, i3, i4, i5, D, i6, i7⟩ := hI
    have hdiv2 : mod N1 P = 0 := by simpa using hdiv
    have hc : P * P ≤ N1 := by simpa using hcond
    dsimp only [N1, S1, R1, P, R2] at *
    have hNn : W.1 ≤ n := by
      have := Nat.le_of_dvd (by omega) i4.2.1; omega
    have hpn : W.2.2 ≤ n := by nlinarith
    have hd : W.2.2.toNat ∣ W.1.toNat := (mod_zero_iff (by omega) (by omega)).mp hdiv2
    refine ⟨⟨i1, 0, by simp, fun _ => hd, by simp⟩, ?_⟩
    simp only [fuel]; have : (2:Nat) ^ 62 < 2 ^ 64 := by decide
    omega
  case vc4.step.isTrue =>
    rename_i s0 h0 n00 W N1 S1 R1 P s1 hI hcond jp hdiv R2 m s hinv hc2
    obtain ⟨j1, k, j2, j3, j4⟩ := hinv
    have hP2 : 2 ≤ P := hI.2.1
    have hc2' : ¬ mod m P = 0 := by simpa using hc2
    have hnd : ¬ P.toNat ∣ m.toNat := fun h => hc2' ((mod_zero_iff (by omega) (by omega)).mpr h)
    refine ⟨j1, k, ?_, j2, hnd, by omega⟩
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · exact absurd (j3 h0) hnd
    · omega
  case vc5.step.isFalse =>
    rename_i s0 h0 n00 W N1 S1 R1 P s1 hI hcond jp hdiv R2 m s hinv hc2 m'
    obtain ⟨j1, k, j2, j3, j4⟩ := hinv
    have hP2 : 2 ≤ P := hI.2.1
    have hd : P.toNat ∣ m.toNat := (mod_zero_iff (by omega) (by omega)).mp (by simpa using hc2)
    obtain ⟨q, hq⟩ := hd
    have hq1 : 1 ≤ q := by
      rcases Nat.eq_zero_or_pos q with h0 | h0
      · rw [h0] at hq; omega
      · exact h0
    have hm' : m'.toNat = q := by
      simp only [m']; rw [div_toNat (by omega) (by omega), hq, Nat.mul_div_cancel_left _ (by omega)]
    refine ⟨⟨by omega, k + 1, ?_, fun h => absurd h (by omega), by omega⟩, ?_⟩
    · rw [hm', j2, hq, pow_succ]; ring
    · simp only; rw [hm']
      have : 2 * q ≤ P.toNat * q := Nat.mul_le_mul_right _ (by omega)
      omega
  case vc7.step.isFalse.isTrue.post.success =>
    rename_i s0 h0 n00 W N1 S1 R1 P s1 hI hcond jp hdiv R2 m P' s hdone
    obtain ⟨i1, i2, i3, i4, i5, D, i6, i7⟩ := hI
    obtain ⟨j1, k, j2, j3, j4, j5⟩ := hdone
    have hc : P * P ≤ N1 := by simpa using hcond
    have hdiv2 : mod N1 P = 0 := by simpa using hdiv
    dsimp only [N1, S1, R1, P, R2, P'] at *
    have hNn : W.1 ≤ n := by
      have := Nat.le_of_dvd (by omega) i4.2.1; omega
    have hpn : W.2.2 ≤ n := by nlinarith
    have hpr : W.2.2.toNat.Prime := phi_prime i4 (by omega) ((mod_zero_iff (by omega) (by omega)).mp hdiv2)
    have key := phi_div i4 hpr j2 j3 j4
    have hle : div W.2.1 W.2.2 ≤ W.2.1 := by
      simp only [div]; rw [Int.tdiv_eq_ediv_of_nonneg i3]; exact Int.ediv_le_self _ i3
    have hd0 : 0 ≤ div W.2.1 W.2.2 := by
      simp only [div]; rw [Int.tdiv_eq_ediv_of_nonneg i3]; exact Int.ediv_nonneg i3 (by omega)
    have hdt := div_toNat (m := W.2.1) (p := W.2.2) i3 (by omega)
    have hres : (W.2.1 - div W.2.1 W.2.2).toNat = W.2.1.toNat - W.2.1.toNat / W.2.2.toNat := by omega
    have hP : (W.2.2 + 1).toNat = W.2.2.toNat + 1 := by omega
    have h2k : 2 ^ k ≤ W.2.2.toNat ^ k := Nat.pow_le_pow_left (by omega) k
    have hpk : 1 ≤ W.2.2.toNat ^ k := Nat.one_le_pow _ _ (by omega)
    have hmn : m.toNat ≤ W.1.toNat := by rw [j3]; exact Nat.le_mul_of_pos_left _ hpk
    refine ⟨⟨j1, by omega, by omega, by rw [hP, hres]; exact key, by nlinarith, D + k, ?_, ?_⟩, ?_⟩
    · calc 2 ^ (D + k) * m.toNat = 2 ^ D * (2 ^ k * m.toNat) := by ring
        _ ≤ 2 ^ D * (W.2.2.toNat ^ k * m.toNat) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h2k)
        _ = 2 ^ D * W.1.toNat := by rw [j3]
        _ ≤ n := i6
    · rw [hP]; omega
    · omega
  case vc10.post.success.isTrue =>
    rename_i s0 h0 n00 R N1 S1 R1 jp hgt R2 s hdone
    obtain ⟨i1, i2, i3, i4, i5, i6, D, i7, i8⟩ := hdone
    have hgt2 : 1 < N1 := by simpa using hgt
    dsimp only [R2] at *
    dsimp only [N1, S1, R1] at *
    have hNn : R.1 ≤ n := by
      have := Nat.le_of_dvd (by omega) i4.2.1; omega
    have hlt : R.1.toNat < R.2.2.toNat * R.2.2.toNat := by
      have : (R.1.toNat : Int) < (R.2.2.toNat : Int) * (R.2.2.toNat : Int) := by
        rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]; exact i6
      exact_mod_cast this
    have hend := phi_end i4 hlt
    have hsq : R.2.2.toNat - 1 ≤ Nat.sqrt n := by
      apply Nat.le_sqrt'.mpr
      have : ((R.2.2.toNat - 1 : Nat) : Int) ^ 2 ≤ (n : Int) := by
        rw [show ((R.2.2.toNat - 1 : Nat) : Int) = R.2.2 - 1 by omega, sq]; exact i5
      exact_mod_cast this
    have hlog : D ≤ Nat.log2 n := by
      rw [Nat.le_log2 (by omega)]
      have : 1 ≤ R.1.toNat := by omega
      calc 2 ^ D ≤ 2 ^ D * R.1.toNat := Nat.le_mul_of_pos_right _ this
        _ ≤ n := i7
    rw [if_pos (by omega)] at hend
    have hle : div R.2.1 R.1 ≤ R.2.1 := by
      simp only [div]; rw [Int.tdiv_eq_ediv_of_nonneg i3]; exact Int.ediv_le_self _ i3
    have hd0 : 0 ≤ div R.2.1 R.1 := by
      simp only [div]; rw [Int.tdiv_eq_ediv_of_nonneg i3]; exact Int.ediv_nonneg i3 (by omega)
    have hdt := div_toNat (m := R.2.1) (p := R.1) i3 (by omega)
    refine ⟨?_, by omega⟩
    rw [← hend]; push_cast; omega
  case vc11.post.success.isFalse =>
    rename_i s0 h0 n00 R N1 S1 R1 jp hgt s hdone
    obtain ⟨i1, i2, i3, i4, i5, i6, D, i7, i8⟩ := hdone
    have hgt2 : ¬ 1 < N1 := by simpa using hgt
    dsimp only [N1, S1, R1] at *
    have hNn : R.1 ≤ n := by
      have := Nat.le_of_dvd (by omega) i4.2.1; omega
    have hlt : R.1.toNat < R.2.2.toNat * R.2.2.toNat := by
      have : (R.1.toNat : Int) < (R.2.2.toNat : Int) * (R.2.2.toNat : Int) := by
        rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]; exact i6
      exact_mod_cast this
    have hend := phi_end i4 hlt
    have hsq : R.2.2.toNat - 1 ≤ Nat.sqrt n := by
      apply Nat.le_sqrt'.mpr
      have : ((R.2.2.toNat - 1 : Nat) : Int) ^ 2 ≤ (n : Int) := by
        rw [show ((R.2.2.toNat - 1 : Nat) : Int) = R.2.2 - 1 by omega, sq]; exact i5
      exact_mod_cast this
    have hlog : D ≤ Nat.log2 n := by
      rw [Nat.le_log2 (by omega)]
      have : 1 ≤ R.1.toNat := by omega
      calc 2 ^ D ≤ 2 ^ D * R.1.toNat := Nat.le_mul_of_pos_right _ this
        _ ≤ n := i7
    rw [if_neg (by omega)] at hend
    refine ⟨?_, by omega⟩
    rw [← hend]; omega
  all_goals simp

end Proofs.Cpp.EulerPhi
