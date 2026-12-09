import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Error propagation through the Box-Muller formula `sqrt(-2 log u) cos(2 pi v)` (docs/xorshift.md). -/


namespace Proofs.Cpp.Xorshift

/-! ### NormalError -/

noncomputable def normalValue (u v : ℝ) : ℝ := Real.sqrt (-2 * Real.log u) * Real.cos (2 * Real.pi * v)

theorem log_relative_error {x y e : ℝ} (hx : 0 < x) (hy : 0 < y)
    (small : e ≤ 1 / 2) (close : |y - x| ≤ e * x) :
    |Real.log y - Real.log x| ≤ 2 * e := by
  obtain ⟨lower, upper⟩ := abs_le.mp close
  have e0 : 0 ≤ e := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans close) hx
  have half : x / 2 ≤ y := by
    have := mul_le_mul_of_nonneg_right small hx.le
    linarith
  have lowerBound : x / y - 1 ≤ 2 * e := by
    have bound := mul_le_mul_of_nonneg_right half (show 0 ≤ 2 * e by positivity)
    have step : x ≤ (1 + 2 * e) * y := by nlinarith only [lower, bound]
    have := (div_le_iff₀ hy).2 step
    linarith
  have upperBound : y / x - 1 ≤ e := by
    have step : y ≤ (1 + e) * x := by linarith only [upper, add_mul (1 : ℝ) e x, one_mul x]
    have := (div_le_iff₀ hx).2 step
    linarith
  apply abs_le.mpr
  constructor
  · have h := Real.log_le_sub_one_of_pos (div_pos hx hy)
    rw [Real.log_div hx.ne' hy.ne'] at h
    linarith
  · have h := Real.log_le_sub_one_of_pos (div_pos hy hx)
    rw [Real.log_div hy.ne' hx.ne'] at h
    linarith

private theorem sqrt_diff_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.sqrt a - Real.sqrt b| ≤ Real.sqrt |a - b| := by
  suffices forward : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x ≤ y →
      Real.sqrt y - Real.sqrt x ≤ Real.sqrt (y - x) by
    rcases le_total a b with le | le
    · rw [abs_of_nonpos (sub_nonpos.mpr (Real.sqrt_le_sqrt le)),
        abs_of_nonpos (sub_nonpos.mpr le), neg_sub, neg_sub]
      exact forward a b ha hb le
    · rw [abs_of_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt le)), abs_of_nonneg (sub_nonneg.mpr le)]
      exact forward b a hb ha le
  intro x y hx hy hxy
  have follows := Real.sqrt_le_sqrt hxy
  have product := mul_nonneg (Real.sqrt_nonneg x) (sub_nonneg.mpr follows)
  have sqX := Real.sq_sqrt hx
  have sqY := Real.sq_sqrt hy
  have sqD := Real.sq_sqrt (sub_nonneg.mpr hxy)
  nlinarith only [product, follows, sqX, sqY, sqD, Real.sqrt_nonneg (y-x),
    sq_nonneg (Real.sqrt (y-x) - (Real.sqrt y - Real.sqrt x))]

private theorem radius_upper {x : ℝ} (hx : (1 : ℝ) / 2 ^ 64 ≤ x) :
    Real.sqrt (-2 * Real.log x) ≤ 12 := by
  have boundPos : (0 : ℝ) < 1 / 2 ^ 64 := by positivity
  have h := Real.log_le_log boundPos hx
  have logBound : Real.log ((1 : ℝ) / 2 ^ 64) = -(64 * Real.log 2) := by
    rw [Real.log_div (by norm_num) (by positivity), Real.log_one, Real.log_pow]
    norm_num
  rw [logBound] at h
  have two := Real.log_le_sub_one_of_pos (x := 2) (by norm_num)
  apply Real.sqrt_le_iff.mpr
  constructor <;> linarith

/-- Composes the rounding and libm error contracts for the Box–Muller expression.
The bounds describe arithmetic on a fixed pair of draws. -/
theorem normal_absolute_error
    {x y roundedX angle radicand radius cosine result : ℝ}
    (hxLow : (1 : ℝ) / 2 ^ 64 ≤ x) (hxHigh : x ≤ 1) (hRounded : 0 < roundedX)
    (xError : |roundedX - x| ≤ (3 / 2 ^ 53) * x)
    (angleError : |angle - 2 * Real.pi * y| ≤ 32 / 2 ^ 53)
    (radicandNonneg : 0 ≤ radicand)
    (radicandError : |radicand - (-2 * Real.log roundedX)| ≤ 256 / 2 ^ 53)
    (radiusError : |radius - Real.sqrt radicand| ≤ 16 / 2 ^ 53)
    (cosineError : |cosine - Real.cos angle| ≤ 8 / 2 ^ 53)
    (productError : |result - radius * cosine| ≤ 16 / 2 ^ 53) :
    |result - normalValue x y| ≤ 1 / 1000000 := by
  have hx : 0 < x := lt_of_lt_of_le (by positivity) hxLow
  have idealNonneg : 0 ≤ -2 * Real.log x := by
    have := Real.log_nonpos hx.le hxHigh
    linarith
  have logClose := log_relative_error hx hRounded (by norm_num : (3 : ℝ) / 2 ^ 53 ≤ 1 / 2) xError
  have scaledLog : |(-2 * Real.log roundedX) - (-2 * Real.log x)| ≤ 12 / 2 ^ 53 := by
    rw [← mul_sub, abs_mul]
    norm_num at logClose ⊢
    linarith
  have compareRadicand : |radicand - (-2 * Real.log x)| ≤ 268 / 2 ^ 53 := by
    have tri := abs_sub_le radicand (-2 * Real.log roundedX) (-2 * Real.log x)
    linarith
  have compareRoot := sqrt_diff_le radicandNonneg idealNonneg
  have smallRoot : Real.sqrt |radicand - (-2 * Real.log x)| ≤ 1 / 5000000 := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · exact compareRadicand.trans (by norm_num)
  have radiusClose : |radius - Real.sqrt (-2 * Real.log x)| ≤ 1 / 5000000 + 16 / 2 ^ 53 := by
    have tri := abs_sub_le radius (Real.sqrt radicand) (Real.sqrt (-2 * Real.log x))
    have := compareRoot.trans smallRoot
    linarith
  have cosClose : |cosine - Real.cos (2 * Real.pi * y)| ≤ 40 / 2 ^ 53 := by
    have tri := abs_sub_le cosine (Real.cos angle) (Real.cos (2 * Real.pi * y))
    have h := (Real.abs_cos_sub_cos_le angle _).trans angleError
    linarith
  have cosLimit : |cosine| ≤ 2 := by
    have h := abs_sub_le cosine (Real.cos angle) 0
    rw [sub_zero, sub_zero] at h
    have := Real.abs_cos_le_one angle
    linarith
  have radiusLimit : |Real.sqrt (-2 * Real.log x)| ≤ 12 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact radius_upper hxLow
  have firstPart : |(radius - Real.sqrt (-2 * Real.log x)) * cosine| ≤
      (1 / 5000000 + 16 / 2 ^ 53) * 2 := by
    rw [abs_mul]
    exact mul_le_mul radiusClose cosLimit (abs_nonneg _) (by positivity)
  have secondPart : |Real.sqrt (-2 * Real.log x) * (cosine - Real.cos (2 * Real.pi * y))| ≤
      12 * (40 / 2 ^ 53) := by
    rw [abs_mul]
    exact mul_le_mul radiusLimit cosClose (abs_nonneg _) (by positivity)
  have distributive : radius * cosine - normalValue x y =
      (radius - Real.sqrt (-2 * Real.log x)) * cosine +
        Real.sqrt (-2 * Real.log x) * (cosine - Real.cos (2 * Real.pi * y)) := by
    unfold normalValue
    ring
  have parts := abs_add_le ((radius - Real.sqrt (-2 * Real.log x)) * cosine)
    (Real.sqrt (-2 * Real.log x) * (cosine - Real.cos (2 * Real.pi * y)))
  have tri := abs_sub_le result (radius * cosine) (normalValue x y)
  rw [distributive] at tri
  apply (tri.trans (add_le_add (le_refl _) parts)).trans
  apply (add_le_add productError (add_le_add firstPart secondPart)).trans
  norm_num

end Proofs.Cpp.Xorshift
