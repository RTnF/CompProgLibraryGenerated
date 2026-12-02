import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.LinearCombination

/-! # The merge step of the Chinese remainder theorem (library/number_theory/crt.hpp)

One iteration of `crt` merges the system `x ≡ R0 (mod M0)` with `x ≡ R1 (mod M1)` (both residues reduced). After the
swap that makes `M1 ≤ M0`:

* `merge_dvd`: if `M1 ∣ M0`, the system is `x ≡ R0 (mod M0)` when `R0 mod M1 = R1`, and has no solution otherwise;
* `merge_gen`: otherwise, with `g = gcd M0 M1` and `im · M0 ≡ g (mod M1)`, there is no solution when `g ∤ R1 - R0`,
  and else the C++ value `r` (with `x = ((R1 - R0) / g % u1 · im) % u1`, truncating division) satisfies
  `0 ≤ r < M0 · u1 = lcm M0 M1` and the system is `x ≡ r (mod lcm M0 M1)`.
-/

namespace Proofs.CrtMath

/-- Both congruences hold. -/
def Both (R0 M0 R1 M1 x : Int) : Prop := M0 ∣ x - R0 ∧ M1 ∣ x - R1

theorem both_comm (R0 M0 R1 M1 x : Int) : Both R0 M0 R1 M1 x ↔ Both R1 M1 R0 M0 x := And.comm

theorem dvd_lcm_iff (a b y : Int) :
    (a ∣ y ∧ b ∣ y) ↔ (Int.lcm a b : Int) ∣ y :=
  ⟨fun h => Int.coe_lcm_dvd h.1 h.2, fun h => ⟨Int.dvd_trans (Int.dvd_lcm_left a b) h, Int.dvd_trans (Int.dvd_lcm_right a b) h⟩⟩

theorem merge_dvd (R0 M0 R1 M1 : Int) (hM1 : 0 < M1) (hM0 : 0 < M0) (hR0 : 0 ≤ R0)
    (hR1 : 0 ≤ R1) (hR1' : R1 < M1) (hd : M1 ∣ M0) :
    (Int.lcm M0 M1 : Int) = M0 ∧
    (R0.tmod M1 = R1 → ∀ x, Both R0 M0 R1 M1 x ↔ M0 ∣ x - R0) ∧
    (R0.tmod M1 ≠ R1 → ∀ x, ¬ Both R0 M0 R1 M1 x) := by
  rw [Int.tmod_eq_emod_of_nonneg hR0]
  refine ⟨?_, fun he x => ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩, fun hne x h => hne ?_⟩
  · have : Int.lcm M0 M1 = M0.natAbs := by
      unfold Int.lcm
      exact Nat.lcm_eq_left (Int.natAbs_dvd_natAbs.mpr hd)
    rw [this]; omega
  · have h1 : M1 ∣ x - R0 := Int.dvd_trans hd h
    have h2 : M1 ∣ R0 - R1 := by
      refine ⟨R0 / M1, ?_⟩
      have := Int.emod_add_mul_ediv R0 M1
      rw [he] at this; linarith
    have := Int.dvd_add h1 h2
    rwa [show x - R0 + (R0 - R1) = x - R1 by ring] at this
  · obtain ⟨h1, h2⟩ := h
    have h3 : M1 ∣ R0 - R1 := by
      have := Int.dvd_sub (Int.dvd_trans hd h1) h2
      rwa [show x - R0 - (x - R1) = -(R0 - R1) by ring, Int.dvd_neg] at this
    have := Int.emod_emod_of_dvd R0 (Int.dvd_refl M1)
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd h3), Int.emod_eq_of_lt hR1 hR1']

theorem tmod_bounds (a b : Int) (hb : 0 < b) : -b < a.tmod b ∧ a.tmod b < b := by
  exact ⟨Int.lt_tmod_of_pos a hb, Int.tmod_lt_of_pos a hb⟩

theorem merge_gen (R0 M0 R1 M1 im : Int) (hM1 : 0 < M1) (hM0 : 0 < M0) (hR0 : 0 ≤ R0) (hR0' : R0 < M0)
    (hR1 : 0 ≤ R1) (hR1' : R1 < M1) (him : M1 ∣ im * M0 - (Int.gcd M0 M1 : Int)) :
    let g : Int := Int.gcd M0 M1
    let u1 := M1.tdiv g
    ((R1 - R0).tmod g ≠ 0 → ∀ x, ¬ Both R0 M0 R1 M1 x) ∧
    ((R1 - R0).tmod g = 0 →
      let x := (((R1 - R0).tdiv g).tmod u1 * im).tmod u1
      let r := R0 + x * M0
      let r' := if r < 0 then r + M0 * u1 else r
      M0 * u1 = (Int.lcm M0 M1 : Int) ∧ 0 ≤ r' ∧ r' < M0 * u1 ∧
        ∀ y, Both R0 M0 R1 M1 y ↔ (Int.lcm M0 M1 : Int) ∣ y - r') := by
  intro g u1
  have hg : 0 < g := by
    have := Int.gcd_pos_of_ne_zero_left M1 (by omega : M0 ≠ 0); simp only [g]; omega
  have hgM0 : g ∣ M0 := Int.gcd_dvd_left M0 M1
  have hgM1 : g ∣ M1 := Int.gcd_dvd_right M0 M1
  have hu1 : u1 * g = M1 := by simp only [u1]; exact Int.tdiv_mul_cancel hgM1
  have hu1p : 0 < u1 := by
    rcases Int.lt_or_le 0 u1 with h | h
    · exact h
    · exfalso; have : u1 * g ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg h (by omega); omega
  have hlcm : M0 * u1 = (Int.lcm M0 M1 : Int) := by
    have e := Int.gcd_mul_lcm M0 M1
    have : (g : Int) * (Int.lcm M0 M1 : Int) = M0 * M1 := by
      simp only [g]; rw [← Int.natCast_mul, e]; push_cast
      rw [abs_of_pos hM0, abs_of_pos hM1]
    have h2 : g * (M0 * u1) = M0 * M1 := by rw [← hu1]; ring
    exact Int.eq_of_mul_eq_mul_left (by omega) (h2.trans this.symm)
  refine ⟨fun hne x h => hne ?_, fun he => ?_⟩
  · obtain ⟨h1, h2⟩ := h
    apply Int.tmod_eq_zero_of_dvd
    have := Int.dvd_sub (Int.dvd_trans hgM1 h2) (Int.dvd_trans hgM0 h1)
    rwa [show x - R1 - (x - R0) = -(R1 - R0) by ring, Int.dvd_neg] at this
  intro x r r'
  have hdg : g ∣ R1 - R0 := Int.dvd_of_tmod_eq_zero he
  set d := (R1 - R0).tdiv g with hd
  have hdd : d * g = R1 - R0 := Int.tdiv_mul_cancel hdg
  -- x ≡ d · im (mod u1)
  have hx1 : u1 ∣ x - d * im := by
    have e1 := Int.tmod_add_tdiv_mul (d.tmod u1 * im) u1
    have e2 := Int.tmod_add_tdiv_mul d u1
    refine ⟨-((d.tmod u1 * im).tdiv u1) - d.tdiv u1 * im, ?_⟩
    simp only [x]
    linear_combination e1 + im * e2
  obtain ⟨xl, xu⟩ := tmod_bounds (d.tmod u1 * im) u1 hu1p
  have hxl : -u1 < x := xl
  have hxu : x < u1 := xu
  -- r ≡ R1 (mod M1)
  have hM1r : M1 ∣ r - R1 := by
    obtain ⟨k, hk⟩ := hx1
    obtain ⟨j, hj⟩ := him
    -- r - R1 = x M0 - (R1 - R0) = (d im + k u1) M0 - d g = d (im M0 - g) + k (u1 M0)
    refine ⟨d * j + k * (M0.tdiv g), ?_⟩
    have hM0g : M0.tdiv g * g = M0 := Int.tdiv_mul_cancel hgM0
    have hx : x = d * im + u1 * k := by linarith
    have : r - R1 = d * (im * M0 - g) + k * (u1 * M0) := by simp only [r]; rw [hx]; linear_combination hdd
    rw [this, hj]
    have : u1 * M0 = M1 * M0.tdiv g := by
      calc u1 * M0 = u1 * (M0.tdiv g * g) := by rw [hM0g]
        _ = (u1 * g) * M0.tdiv g := by ring
        _ = M1 * M0.tdiv g := by rw [hu1]
    rw [this]; ring
  have hM0r : M0 ∣ r - R0 := ⟨x, by simp only [r]; ring⟩
  -- the bounds of r'
  have hxm1 : x * M0 ≤ (u1 - 1) * M0 := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
  have hxm2 : (-(u1 - 1)) * M0 ≤ x * M0 := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
  have hrl : -(M0 * u1) < r := by simp only [r]; nlinarith
  have hru : r < M0 * u1 := by simp only [r]; nlinarith
  have hcong : ∀ y, Both R0 M0 R1 M1 y ↔ (M0 ∣ y - r' ∧ M1 ∣ y - r') := by
    have hM0u : M0 ∣ M0 * u1 := ⟨u1, rfl⟩
    have hM1u : M1 ∣ M0 * u1 := ⟨M0.tdiv g, by rw [← hu1]; linear_combination (-u1) * Int.tdiv_mul_cancel hgM0⟩
    have h0 : M0 ∣ r' - R0 := by
      simp only [r']; split
      · rw [show r + M0 * u1 - R0 = (r - R0) + M0 * u1 by ring]; exact Int.dvd_add hM0r hM0u
      · exact hM0r
    have h1 : M1 ∣ r' - R1 := by
      simp only [r']; split
      · rw [show r + M0 * u1 - R1 = (r - R1) + M0 * u1 by ring]; exact Int.dvd_add hM1r hM1u
      · exact hM1r
    intro y
    constructor
    · rintro ⟨a1, a2⟩
      refine ⟨?_, ?_⟩
      · have := Int.dvd_sub a1 h0; rwa [show y - R0 - (r' - R0) = y - r' by ring] at this
      · have := Int.dvd_sub a2 h1; rwa [show y - R1 - (r' - R1) = y - r' by ring] at this
    · rintro ⟨a1, a2⟩
      refine ⟨?_, ?_⟩
      · have := Int.dvd_add a1 h0; rwa [show y - r' + (r' - R0) = y - R0 by ring] at this
      · have := Int.dvd_add a2 h1; rwa [show y - r' + (r' - R1) = y - R1 by ring] at this
  refine ⟨hlcm, ?_, ?_, fun y => (hcong y).trans (dvd_lcm_iff M0 M1 _)⟩
  · simp only [r']; split <;> omega
  · simp only [r']; split <;> omega

end Proofs.CrtMath
