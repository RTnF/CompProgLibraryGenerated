import Proofs.Cpp.XorshiftInterval
import Proofs.Math.XorshiftNormalMath
import Mathlib.Analysis.Real.Pi.Bounds

/-! The generated `Xor64::get_normal` (docs/xorshift.md). -/
open Proofs.Cpp Proofs.Cpp.Gen Std.Do

namespace Proofs.Cpp.Xorshift

/-! ### NormalArithmetic -/

noncomputable abbrev normalEps : ℝ := 1 / 2 ^ 53

theorem real_round_error {q v : Rat} (h : F64.round q = .finite v) :
    |(v : ℝ) - (q : ℝ)| ≤ |(q : ℝ)| * normalEps + normalEps := by
  have tiny : tiny64 ≤ epsilon64 := by
    unfold tiny64 minSubnormal64 epsilon64
    rw [div_div, ← pow_succ]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num : (1 : Rat) ≤ 2) (by decide))
  have bound := (finiteRound_error h).trans (add_le_add_right tiny _)
  have casted := (Rat.cast_le (K := ℝ)).2 bound
  simpa only [Rat.cast_abs, Rat.cast_sub, Rat.cast_mul, Rat.cast_add, epsilon64,
    Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat] using casted

theorem bounded_real_round (k : Nat) (kBound : k ≤ 132) {q : Rat}
    (size : |(q : ℝ)| ≤ k) :
    ∃ v, F64.round q = .finite v ∧ |(v : ℝ) - (q : ℝ)| ≤ (k + 1 : ℝ) * normalEps := by
  have kMax : (k : Rat) ≤ maxFinite64 := by
    have a : (k : Rat) ≤ 132 := by exact_mod_cast kBound
    exact a.trans ((by norm_num : (132 : Rat) ≤ 2 ^ 64).trans finite_limit64)
  have ratSize : |q| ≤ (k : Rat) := by exact_mod_cast size
  obtain ⟨v, eq, _⟩ := roundF64_in_bounds (ratSize.trans kMax)
  refine ⟨v, eq, ?_⟩
  have h := mul_le_mul_of_nonneg_right size (by positivity : 0 ≤ normalEps)
  linarith [real_round_error eq]

abbrev doubleTwoPi : Rat := 7074237752028440 / 1125899906842624

theorem round_twoPi : F64.round doubleTwoPi = .finite doubleTwoPi := by
  rw [finite_normal_round (k := 3)]
  · rw [round53_exact (level := 2) (mantissa := 7074237752028440)] <;> norm_num [doubleTwoPi, pow2]
  · have h : minNormal64 ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ (by decide : (1 : Rat) ≤ 2))
    exact h.trans (by norm_num [doubleTwoPi])
  · norm_num [doubleTwoPi, pow2]
  · exact (by norm_num [pow2] : pow2 3 ≤ (2 : Rat) ^ 64).trans finite_limit64

theorem round_two : F64.round ((20 : Rat) / 10) = .finite 2 := by
  rw [show (20 : Rat) / 10 = 2 by norm_num, finite_normal_round (k := 1)]
  · rw [round53_exact (level := 1) (mantissa := 4503599627370496)] <;> norm_num [pow2]
  · have h : minNormal64 ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ (by decide : (1 : Rat) ≤ 2))
    exact h.trans (by norm_num)
  · norm_num [pow2]
  · exact (by norm_num [pow2] : pow2 1 ≤ (2 : Rat) ^ 64).trans finite_limit64

theorem normal_angle {y ideal : Rat} (y0 : 0 ≤ y) (y1 : y ≤ 1)
    (drift : |(y : ℝ) - (ideal : ℝ)| ≤ 3 * normalEps) :
    ∃ a, F64.mul (F64.round doubleTwoPi) (.finite y) = .finite a ∧
      |(a : ℝ) - 2 * Real.pi * (ideal : ℝ)| ≤ 32 * normalEps := by
  have y0R : (0 : ℝ) ≤ y := by exact_mod_cast y0
  have y1R : (y : ℝ) ≤ 1 := by exact_mod_cast y1
  have p0 : (0 : ℝ) ≤ (doubleTwoPi : ℝ) := by norm_num [doubleTwoPi]
  have p1 : (doubleTwoPi : ℝ) ≤ 7 := by norm_num [doubleTwoPi]
  have piClose : |(doubleTwoPi : ℝ) - 2 * Real.pi| ≤ 3 * normalEps := by
    apply abs_le.mpr
    have low := Real.pi_gt_d20
    have high := Real.pi_lt_d20
    norm_num [doubleTwoPi, normalEps]
    constructor <;> linarith
  have piBound : |2 * Real.pi| ≤ 7 := by
    rw [abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    linarith [Real.pi_lt_d20]
  have size : |((doubleTwoPi * y : Rat) : ℝ)| ≤ (7 : Nat) := by
    rw [Rat.cast_mul, abs_mul, abs_of_nonneg y0R, abs_of_nonneg p0]
    exact (mul_le_of_le_one_right p0 y1R).trans p1
  obtain ⟨a, eq, err⟩ := bounded_real_round 7 (by decide) size
  have p := mul_le_of_le_one_right (abs_nonneg ((doubleTwoPi : ℝ) - 2 * Real.pi)) y1R
  have theta := mul_le_mul piBound drift (abs_nonneg _) (by positivity)
  have cd : |((doubleTwoPi : ℝ) - 2 * Real.pi) * (y : ℝ)| ≤ 3 * normalEps := by
    rw [abs_mul, abs_of_nonneg y0R]
    exact p.trans piClose
  have yd : |2 * Real.pi * ((y : ℝ) - (ideal : ℝ))| ≤ 21 * normalEps := by
    rw [abs_mul]
    linarith only [theta]
  refine ⟨a, by simpa [round_twoPi, F64.mul] using eq, ?_⟩
  rw [Rat.cast_mul] at err
  let r := (a : ℝ) - (doubleTwoPi : ℝ) * y
  let c := ((doubleTwoPi : ℝ) - 2 * Real.pi) * y
  let d := 2 * Real.pi * ((y : ℝ) - (ideal : ℝ))
  rw [show (a : ℝ) - 2 * Real.pi * ideal = r + c + d by dsimp [r, c, d]; ring]
  have rc := (abs_add_le r c).trans (add_le_add err cd)
  exact ((abs_add_le (r + c) d).trans (add_le_add rc yd)).trans (by norm_num)

theorem normal_log_abs {x : Rat} (hx : (1 : Rat) / 2 ^ 65 ≤ x) (h1 : x ≤ 1) :
    |Real.log (x : ℝ)| ≤ 65 := by
  have hxR : (1 : ℝ) / 2 ^ 65 ≤ (x : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).2 hx
  have h1R : (x : ℝ) ≤ 1 := by exact_mod_cast h1
  have x0 : (0 : ℝ) < x := (by positivity : (0 : ℝ) < 1 / 2 ^ 65).trans_le hxR
  have bot := Real.log_le_log (by positivity : (0 : ℝ) < 1 / 2 ^ 65) hxR
  have top := Real.log_nonpos x0.le h1R
  have hlog : Real.log ((1 : ℝ) / 2 ^ 65) = -(65 * Real.log 2) := by
    rw [Real.log_div (by norm_num) (by positivity), Real.log_one, Real.log_pow]
    norm_num
  rw [hlog] at bot
  have two := Real.log_le_sub_one_of_pos (x := 2) (by norm_num)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem normal_radicand {x logX : Rat} (hx : (1 : Rat) / 2 ^ 65 ≤ x) (h1 : x ≤ 1)
    (logSign : logX ≤ 0) (logError : |(logX : ℝ) - Real.log (x : ℝ)| ≤ 60 * normalEps) :
    ∃ r, F64.mul (F64.negate (F64.round ((20 : Rat) / 10))) (.finite logX) = .finite r ∧
      0 ≤ r ∧ r ≤ 132 ∧ |(r : ℝ) - (-2 * Real.log (x : ℝ))| ≤ 256 * normalEps := by
  have logSize : |(logX : ℝ)| ≤ 131 / 2 := by
    have h := abs_sub_le (logX : ℝ) (Real.log (x : ℝ)) 0
    simp only [sub_zero] at h
    have logMax := normal_log_abs hx h1
    norm_num [normalEps] at logError ⊢
    linarith
  have size : |(((-2 : Rat) * logX : Rat) : ℝ)| ≤ (132 : Nat) := by
    push_cast
    rw [abs_mul]
    norm_num
    linarith
  obtain ⟨r, rEq, err⟩ := bounded_real_round 132 (by decide) size
  have lo : 0 ≤ r := roundF64_finite_nonnegative (mul_nonneg_of_nonpos_of_nonpos (by norm_num) logSign) rEq
  have rBound : r ≤ 132 := by
    have m : (-2 : ℝ) * (logX : ℝ) ≤ 131 := by
      rw [abs_le] at logSize
      linarith
    have rR : (r : ℝ) ≤ 132 := by
      norm_num [normalEps] at err
      linarith [(abs_le.mp err).2, show ((132 : ℝ) + 1) * normalEps ≤ 1 by norm_num]
    exact_mod_cast rR
  have inputErr : |(-2 : ℝ) * (logX : ℝ) - (-2 * Real.log (x : ℝ))| ≤ 120 * normalEps := by
    rw [← mul_sub, abs_mul]
    norm_num [normalEps] at logError ⊢
    linarith
  refine ⟨r, by simpa [round_two, F64.negate, F64.mul] using rEq, lo, rBound, ?_⟩
  rw [Rat.cast_mul, Rat.cast_neg, Rat.cast_ofNat] at err
  have tri := abs_sub_le (r : ℝ) ((-2 : ℝ) * (logX : ℝ)) (-2 * Real.log (x : ℝ))
  exact (tri.trans (add_le_add err inputErr)).trans (by norm_num [normalEps])

theorem normal_product {r a radius cosine : Rat} (r1 : r ≤ 132)
    (rootError : |(radius : ℝ) - Real.sqrt (r : ℝ)| ≤ 16 * normalEps)
    (cosError : |(cosine : ℝ) - Real.cos (a : ℝ)| ≤ 8 * normalEps) :
    ∃ result, F64.mul (.finite radius) (.finite cosine) = .finite result ∧
      |(result : ℝ) - (radius : ℝ) * (cosine : ℝ)| ≤ 16 * normalEps := by
  have sqrtBound : Real.sqrt (r : ℝ) ≤ 23 / 2 := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · norm_num
    · have hi : (r : ℝ) ≤ 132 := by exact_mod_cast r1
      linarith
  have radiusBound : |(radius : ℝ)| ≤ 12 := by
    have rootSign := Real.sqrt_nonneg (r : ℝ)
    have h := abs_sub_le (radius : ℝ) (Real.sqrt (r : ℝ)) 0
    simp only [sub_zero, abs_of_nonneg rootSign] at h
    norm_num [normalEps] at rootError
    linarith
  have cosineBound : |(cosine : ℝ)| ≤ 5 / 4 := by
    have h := abs_sub_le (cosine : ℝ) (Real.cos (a : ℝ)) 0
    simp only [sub_zero] at h
    norm_num [normalEps] at cosError
    linarith [Real.abs_cos_le_one (a : ℝ)]
  have size : |((radius * cosine : Rat) : ℝ)| ≤ (15 : Nat) := by
    push_cast
    rw [abs_mul]
    exact (mul_le_mul radiusBound cosineBound (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  obtain ⟨v, eq, err⟩ := bounded_real_round 15 (by decide) size
  refine ⟨v, eq, ?_⟩
  push_cast at err
  norm_num at err ⊢
  exact err

/-! ### Binary64Spacing -/

private def bits16 : Nat := 1027 * fractionCount

private theorem bits16_value : magnitudeValue bits16 = 16 := by
  have ee : magnitudeExponent bits16 = 1027 := by decide
  have mm : magnitudeMantissa bits16 = 2 ^ 52 := by decide
  unfold magnitudeValue
  rw [ee, mm, show magnitudeScale 1027 = -48 by decide]
  norm_num [pow2]

private theorem below16_gap {n : Nat} (below : n < bits16) :
    magnitudeValue (n + 1) - magnitudeValue n ≤ (1 : Rat) / 2 ^ 49 := by
  rw [magnitudeValue_gap]
  have h : magnitudeExponent n < 1027 := by
    have h := (Nat.div_lt_iff_lt_mul (by decide : 0 < fractionCount)).mpr below
    exact h
  have scale : magnitudeScale (magnitudeExponent n) ≤ -49 := by
    unfold magnitudeScale
    omega
  have order := zpow_le_zpow_right₀ (by norm_num : (1 : Rat) ≤ 2) scale
  rw [← pow2_eq, ← pow2_eq] at order
  exact order.trans_eq (by norm_num [pow2])

theorem representable64_near16 {x : ℝ} (lower : 0 ≤ x) (upper : x < 16) :
    ∃ q : Rat, representable64 q ∧ |(q : ℝ) - x| ≤ 8 * normalEps := by
  classical
  let hasUpper : Nat → Prop := fun n : Nat => x < (magnitudeValue n : ℝ)
  have existsUpper : ∃ j, hasUpper j := ⟨bits16, by simpa [hasUpper, bits16_value] using upper⟩
  let j := Nat.find existsUpper
  have found : hasUpper j := Nat.find_spec existsUpper
  have jPos : 0 < j := by
    by_contra! nope
    have eq : j = 0 := by omega
    rw [eq] at found
    simp [hasUpper, magnitudeValue_zero, not_lt.mpr lower] at found
  let i := j - 1
  have iNext : i + 1 = j := by dsimp [i]; omega
  have jb : j ≤ bits16 := Nat.find_min' existsUpper (by simpa [hasUpper, bits16_value] using upper : hasUpper bits16)
  have iBelow : i < bits16 := by omega
  have jFinite : j < infinityMagnitude := jb.trans_lt (by decide)
  have iFinite : i < infinityMagnitude := (by omega : i < j).trans jFinite
  have lo : (magnitudeValue i : ℝ) ≤ x := le_of_not_gt (Nat.find_min existsUpper (by omega : i < j))
  have hi : x < (magnitudeValue j : ℝ) := found
  have closeRat := below16_gap iBelow
  rw [iNext] at closeRat
  have close : (magnitudeValue j : ℝ) - (magnitudeValue i : ℝ) ≤ 16 * normalEps := by
    have h := (Rat.cast_le (K := ℝ)).2 closeRat
    simp only [Rat.cast_sub, Rat.cast_div, Rat.cast_pow, Rat.cast_one, Rat.cast_ofNat] at h
    exact h.trans_eq (by norm_num [normalEps])
  by_cases chooseLower : x - (magnitudeValue i : ℝ) ≤ 8 * normalEps
  · exact ⟨_, ⟨i, iFinite, Or.inl rfl⟩,
      by rw [abs_of_nonpos (sub_nonpos.mpr lo), neg_sub]; exact chooseLower⟩
  · exact ⟨_, ⟨j, jFinite, Or.inl rfl⟩,
      by rw [abs_of_pos (sub_pos.mpr hi)]; linarith⟩

/-- Correct nearest rounding on the relevant square-root range gives an absolute
error at most half of the largest binary64 spacing below 16. -/
theorem sqrt_nearest_error {r nearest : Rat} (r1 : r ≤ 132)
    (nearestProperty : ∀ q, representable64 q →
      |(nearest : ℝ) - Real.sqrt (r : ℝ)| ≤ |(q : ℝ) - Real.sqrt (r : ℝ)|) :
    |(nearest : ℝ) - Real.sqrt (r : ℝ)| ≤ 8 * normalEps := by
  have below : Real.sqrt (r : ℝ) < 16 := by
    apply (Real.sqrt_lt' (by norm_num)).2
    have top : (r : ℝ) ≤ 132 := by exact_mod_cast r1
    linarith
  obtain ⟨q, hq, error⟩ := representable64_near16 (Real.sqrt_nonneg _) below
  exact (nearestProperty q hq).trans error

/-! ### GeneratedNormalError -/

/-- The scalar contracts needed from the target numerical library, on the ranges used here. -/
structure NormalLibmAccuracy [F64.Libm] : Prop where
  logError : ∀ x : Rat, (1 : Rat) / 2 ^ 65 ≤ x → x ≤ 1 →
    ∃ v, F64.Libm.log (.finite x) = .finite v ∧ v ≤ 0 ∧
      |(v : ℝ) - Real.log (x : ℝ)| ≤ 60 * normalEps
  sqrtNearest : ∀ r : Rat, 0 ≤ r → r ≤ 132 →
    ∃ v, F64.Libm.sqrt (.finite r) = .finite v ∧ representable64 v ∧
      ∀ q, representable64 q →
        |(v : ℝ) - Real.sqrt (r : ℝ)| ≤ |(q : ℝ) - Real.sqrt (r : ℝ)|
  cosError : ∀ a : Rat, 0 ≤ a → a ≤ 8 →
    ∃ v, F64.Libm.cos (.finite a) = .finite v ∧
      |(v : ℝ) - Real.cos (a : ℝ)| ≤ 8 * normalEps

def exactDraw (word : UInt64) : Rat := (word.toNat : Rat) / 2 ^ 64

private theorem drawRelative (w : UInt64) :
    |(scaledUnit w : ℝ) - (exactDraw w : ℝ)| ≤ (3 / 2 ^ 53) * (exactDraw w : ℝ) := by
  have h := (Rat.cast_le (K := ℝ)).2 (scaledUnit_relative w)
  simpa only [exactDraw, Rat.cast_abs, Rat.cast_sub, Rat.cast_mul, Rat.cast_div,
    Rat.cast_pow, Rat.cast_ofNat] using h

private theorem drawUpper (w : UInt64) : (exactDraw w : ℝ) ≤ 1 := by
  have h : exactDraw w ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast w.toNat_lt.le)
  exact_mod_cast h

theorem normal_formula_error [F64.Libm] (libm : NormalLibmAccuracy)
    (w z : UInt64) (wNonzero : w ≠ 0) (zNonzero : z ≠ 0) :
    ∃ value, normalFromUnits (rawUnit64 w) (rawUnit64 z) = .finite value ∧
      |(value : ℝ) - normalValue (exactDraw w : ℝ) (exactDraw z : ℝ)| ≤ 1 / 1000000 := by
  let x := scaledUnit w
  let y := scaledUnit z
  obtain ⟨xl, xh⟩ := scaled_unit_nonzero w wNonzero
  obtain ⟨yl, yh⟩ := scaled_unit_nonzero z zNonzero
  have y0 : 0 ≤ y := (by positivity : (0 : Rat) ≤ 1 / 2 ^ 65).trans yl
  have x0 : (0 : ℝ) < x := by
    have h : (0 : Rat) < x := (by positivity : (0 : Rat) < 1 / 2 ^ 65).trans_le xl
    exact_mod_cast h
  have yErr : |(y : ℝ) - (exactDraw z : ℝ)| ≤ 3 * normalEps := by
    have h := (drawRelative z).trans
      (mul_le_of_le_one_right (by positivity : (0 : ℝ) ≤ 3 / 2 ^ 53) (drawUpper z))
    norm_num at h ⊢
    exact h
  obtain ⟨a, aEq, aError⟩ := normal_angle y0 yh yErr
  have around : F64.round (doubleTwoPi * y) = .finite a := by
    simpa [round_twoPi, F64.mul] using aEq
  have aNonneg : 0 ≤ a := roundF64_finite_nonnegative (mul_nonneg (by norm_num [doubleTwoPi]) y0) around
  have aUpper : a ≤ 8 := by
    have h : |(doubleTwoPi : ℝ)| ≤ 7 := by norm_num [doubleTwoPi]
    have h0 : (0 : ℝ) ≤ y := by exact_mod_cast y0
    have h1 : (y : ℝ) ≤ 1 := by exact_mod_cast yh
    have arg : (doubleTwoPi : ℝ) * (y : ℝ) ≤ 7 := by
      rw [← abs_of_nonneg h0] at h1
      have prod := mul_le_mul h h1 (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 7)
      exact (le_abs_self _).trans (by rw [abs_mul]; simpa using prod)
    have err := real_round_error around
    rw [Rat.cast_mul] at err
    have mag : |(doubleTwoPi : ℝ) * (y : ℝ)| ≤ 7 := by
      rw [abs_of_nonneg (mul_nonneg (by norm_num [doubleTwoPi]) h0)]
      exact arg
    have aR : (a : ℝ) ≤ 8 := by
      have bound := mul_le_mul_of_nonneg_right mag (by positivity : (0 : ℝ) ≤ normalEps)
      linarith [(abs_le.mp err).2, show (8 : ℝ) * normalEps ≤ 1 by norm_num]
    exact_mod_cast aR
  obtain ⟨l, logEq, logSign, logError⟩ := libm.logError x xl xh
  obtain ⟨r, rEq, r0, r1, rError⟩ := normal_radicand xl xh logSign logError
  obtain ⟨radius, sqrtEq, _, nearest⟩ := libm.sqrtNearest r r0 r1
  have rootError := (sqrt_nearest_error r1 nearest).trans
    (mul_le_mul_of_nonneg_right (by norm_num : (8 : ℝ) ≤ 16) (by positivity : 0 ≤ normalEps))
  obtain ⟨cosine, cosEq, cosError⟩ := libm.cosError a aNonneg aUpper
  obtain ⟨value, valueEq, productError⟩ := normal_product r1 rootError cosError
  have wmin : (1 : ℝ) / 2 ^ 64 ≤ (exactDraw w : ℝ) := by
    have h := (Rat.cast_le (K := ℝ)).2 (exact_unit_nonzero w wNonzero).1
    simpa only [exactDraw, Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat] using h
  have r0R : (0 : ℝ) ≤ r := by exact_mod_cast r0
  refine ⟨value, ?_, ?_⟩
  · unfold normalFromUnits
    rw [rawUnit64_eq, rawUnit64_eq]
    change (F64.Libm.sqrt (F64.mul (F64.negate (F64.round ((20 : Rat) / 10))) (F64.Libm.log (.finite x)))).mul
      (F64.Libm.cos (F64.mul (F64.round doubleTwoPi) (.finite y))) = .finite value
    rw [logEq, rEq, sqrtEq, aEq, cosEq, valueEq]
  · exact normal_absolute_error wmin (drawUpper w) x0 (drawRelative w) (by simpa [normalEps, div_eq_mul_inv] using aError)
      r0R (by simpa [normalEps, div_eq_mul_inv] using rError) (by simpa [normalEps, div_eq_mul_inv] using rootError)
      (by simpa [normalEps, div_eq_mul_inv] using cosError) (by simpa [normalEps, div_eq_mul_inv] using productError)

theorem generated_normal_error [F64.Libm] (libm : NormalLibmAccuracy) (self : cp.Xor64) (t : Nat)
    (nonzero : self.s ≠ 0) :
    let x := exactDraw (nextWord self.s)
    let y := exactDraw (nextWord (nextWord self.s))
    ⦃fun c => ⌜c = t⌝⦄ cp.Xor64.get_normal self
    ⦃⇓ out c => ⌜(∃ value, out.1 = .finite value ∧
        |(value : ℝ) - normalValue (x : ℝ) (y : ℝ)| ≤ 1 / 1000000) ∧
      out.2.s = nextWord (nextWord self.s) ∧ c = t + 8⌝⦄ := by
  dsimp only
  have nz1 := nextWord_ne_zero nonzero
  have nz2 := nextWord_ne_zero nz1
  obtain ⟨v, eq, err⟩ := normal_formula_error libm _ _ nz1 nz2
  mvcgen [generated_normal]
  intro result state ticks
  rw [eq] at result
  exact ⟨⟨v, result, err⟩, state, by omega⟩

/-! ### GeneratedNormalZero -/

/-- Special cases of the IEC 60559 scalar functions at zero and positive infinity. -/
structure NormalLibmZero [F64.Libm] : Prop where
  logZero : F64.Libm.log (.finite 0) = .negInf
  sqrtInf : F64.Libm.sqrt .posInf = .posInf
  cosZero : F64.Libm.cos (.finite 0) = .finite 1

theorem normal_formula_zero [F64.Libm] (libm : NormalLibmZero) :
    normalFromUnits (rawUnit64 0) (rawUnit64 0) = .posInf := by
  have zero : rawUnit64 (0 : UInt64) = .finite 0 := by
    rw [rawUnit64_eq]
    simp [scaledUnit, roundP]
  unfold normalFromUnits
  rw [zero, libm.logZero, round_two]
  change (F64.Libm.sqrt (.posInf)).mul
    (F64.Libm.cos (F64.mul (F64.round doubleTwoPi) (.finite 0))) = .posInf
  rw [libm.sqrtInf, round_twoPi]
  simp only [F64.mul, mul_zero, F64_round_zero, libm.cosZero]
  decide

theorem generated_normal_zero [F64.Libm] (libm : NormalLibmZero) (self : cp.Xor64) (t : Nat)
    (zero : self.s = 0) :
    ⦃fun c => ⌜c = t⌝⦄ cp.Xor64.get_normal self
    ⦃⇓ out c => ⌜out.1 = .posInf ∧ out.2.s = 0 ∧ c = t + 8⌝⦄ := by
  have formula := normal_formula_zero libm
  mvcgen [generated_normal]
  intro result state ticks
  have n0 : nextWord 0 = 0 := by decide
  simp only [zero, n0, formula] at result
  simp only [zero, n0] at state
  exact ⟨result, state, by omega⟩


end Proofs.Cpp.Xorshift
