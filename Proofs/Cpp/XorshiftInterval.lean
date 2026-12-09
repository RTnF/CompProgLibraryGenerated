import Proofs.Cpp.Gen.Xorshift
import Proofs.Cpp.Lib.Basic
import Proofs.Cpp.Lib.Binary64
import Proofs.Math.XorshiftMath

/-! The generated `Xor64` integer, unit and interval draws (docs/xorshift.md). -/
open Proofs.Cpp Proofs.Cpp.Gen Std.Do

namespace Proofs.Cpp.Xorshift

/-! ### WeightedSpec -/

def nextWord (s : UInt64) : UInt64 :=
  let x := s ^^^ (s <<< 7)
  x ^^^ (x >>> 9)

theorem generated_word (self : cp.Xor64) (t : Nat) :
    ⦃fun c => ⌜c = t⌝⦄ cp.Xor64.get_ self
    ⦃⇓ out c => ⌜out.1 = nextWord self.s ∧ out.2.s = nextWord self.s ∧ c = t + 1⌝⦄ := by
  mvcgen [cp.Xor64.get_]
  simp_all +zetaDelta [nextWord]

def rawUnit64 (word : UInt64) : F64 :=
  F64.divPositive (F64.round (word.toNat : Rat)) (F64.round 18446744073709551616)

theorem generated_rounded (self : cp.Xor64) (t : Nat) :
    ⦃fun c => ⌜c = t⌝⦄ cp.Xor64.rounded_unit self
    ⦃⇓ out c => ⌜out.1 = rawUnit64 (nextWord self.s) ∧ out.2.s = nextWord self.s ∧ c = t + 2⌝⦄ := by
  mvcgen [cp.Xor64.rounded_unit, generated_word]
  simp_all +zetaDelta [rawUnit64]

theorem nextAfter_down {lo hi : Rat} (ordered : lo < hi)
    (low : representable64 lo) (high : representable64 hi) :
    ∃ pred, F64.nextAfter (.finite hi) (.finite lo) = .finite pred ∧ Predecessor64 hi pred := by
  obtain ⟨pred, eq, previous⟩ := nextDown_spec low high ordered
  refine ⟨pred, ?_, previous⟩
  simp [F64.nextAfter, F64.less, ordered, F64.down, eq]

private theorem inside_compared {lo hi : Rat} {result : F64}
    (lower : F64.lessEqual (.finite lo) result = true)
    (upper : F64.lessEqual (.finite hi) result = false) :
    ∃ value, result = .finite value ∧ lo ≤ value ∧ value < hi := by
  cases result with
  | nan => simp [F64.lessEqual, F64.less, F64.equal] at lower
  | negInf => simp [F64.lessEqual, F64.less, F64.equal] at lower
  | posInf => simp [F64.lessEqual, F64.less, F64.equal] at upper
  | finite value =>
    simp [F64.lessEqual, F64.less, F64.equal] at lower upper
    rcases lower with lt | eq
    · exact ⟨value, rfl, lt.le, lt_of_le_of_ne upper.1 (fun same => upper.2 same.symm)⟩
    · exact ⟨value, rfl, eq.le, lt_of_le_of_ne upper.1 (fun same => upper.2 same.symm)⟩

/-- Finite, strictly ordered binary64 endpoints produce a finite result in the
half-open interval, with one word consumed even on the overflow path. -/
theorem generated_interval (self : cp.Xor64) (t : Nat) (lo hi : Rat)
    (ordered : lo < hi) (low : representable64 lo) (high : representable64 hi) :
    ⦃fun c => ⌜c = t⌝⦄ cp.Xor64.get_double_real_real self (.finite lo) (.finite hi)
    ⦃⇓ out c => ⌜(∃ value, out.1 = .finite value ∧ lo ≤ value ∧ value < hi) ∧
      out.2.s = nextWord self.s ∧ c ≤ t + 7⌝⦄ := by
  obtain ⟨pred, afterEq, neighbor⟩ := nextAfter_down ordered low high
  have predLo := neighbor.greatest lo low ordered
  have predHi := neighbor.strictlyBelow
  mvcgen [cp.Xor64.get_double_real_real, generated_rounded]
  all_goals simp +zetaDelta [F64.finiteValue, F64.less, ordered] at *
  all_goals try omega
  all_goals obtain ⟨_, state, ticks⟩ :=
    ‹_ = rawUnit64 (nextWord self.s) ∧ _ = nextWord self.s ∧ _ = _›
  case vc14.post.success.isFalse.isFalse.isFalse.isTrue =>
    exact ⟨⟨pred, afterEq, predLo, predHi⟩, state, by omega⟩
  case vc15.post.success.isFalse.isFalse.isFalse.isFalse.isTrue =>
    exact ⟨state, by omega⟩
  case vc16.post.success.isFalse.isFalse.isFalse.isFalse.isFalse =>
    exact ⟨inside_compared ‹F64.lessEqual (.finite lo) _ = true›
      ‹F64.lessEqual (.finite hi) _ = false›, state, by omega⟩

def normalFromUnits [F64.Libm] (x y : F64) : F64 :=
  let a := F64.mul (F64.negate (F64.round ((20 : Rat) / 10))) (F64.Libm.log x)
  let b := F64.mul (F64.round ((7074237752028440 : Rat) / 1125899906842624)) y
  F64.mul (F64.Libm.sqrt a) (F64.Libm.cos b)

theorem generated_normal [F64.Libm] (self : cp.Xor64) (t : Nat) :
    ⦃fun c => ⌜c = t⌝⦄ cp.Xor64.get_normal self
    ⦃⇓ out c => ⌜out.1 = normalFromUnits (rawUnit64 (nextWord self.s)) (rawUnit64 (nextWord (nextWord self.s))) ∧
      out.2.s = nextWord (nextWord self.s) ∧ c = t + 8⌝⦄ := by
  mvcgen [cp.Xor64.get_normal, generated_rounded]
  simp_all +zetaDelta [normalFromUnits]

/-! ### GeneratedUnit -/

theorem round53_exact {q : Rat} {level mantissa : Int}
    (positive : 0 < q) (floorLow : pow2 level ≤ q) (floorHigh : q < pow2 (level + 1))
    (mantissaValue : q / pow2 (level - 52) = (mantissa : Rat)) :
    roundP 53 q = q := by
  have twoMonotone {a b : Int} (le : a ≤ b) : pow2 a ≤ pow2 b := by
    rw [pow2_eq, pow2_eq]
    exact zpow_le_zpow_right₀ (by norm_num) le
  have levelEq : log2Floor q = level := by
    by_contra unequal
    rcases lt_or_gt_of_ne unequal with low | high
    · exact (not_lt_of_ge floorLow)
        ((lt_log2Floor q positive).trans_le (twoMonotone (by omega)))
    · exact (not_lt_of_ge ((twoMonotone (by omega : level + 1 ≤ log2Floor q)).trans
        (log2Floor_le q positive))) floorHigh
  unfold roundP
  rw [if_neg positive.ne', if_neg positive.not_gt]
  simp only [if_neg positive.not_gt, one_mul, levelEq]
  change (roundEven (q / pow2 (level - 52)) : Rat) * pow2 (level - 52) = q
  rw [mantissaValue, roundEven_int, ← mantissaValue, div_mul_cancel₀ _ (pow2_pos _).ne']

private theorem upper_literal :
    roundP 53 ((9007199254740991 : Rat) / 9007199254740992) = 1 - 1 / 2 ^ 53 := by
  rw [round53_exact (level := -1) (mantissa := 9007199254740991)]
  all_goals norm_num [pow2]

private theorem scale_literal : roundP 53 (18446744073709551616 : Rat) = 2 ^ 64 := by
  rw [round53_exact (level := 64) (mantissa := 4503599627370496)]
  all_goals norm_num [pow2]

private theorem normal_limit64 : minNormal64 ≤ (1 : Rat) / 2 ^ 65 := by
  have h : (2 : Rat) ^ 65 ≤ 2 ^ 1022 := pow_le_pow_right₀ (by norm_num) (by decide)
  unfold minNormal64
  exact one_div_le_one_div_of_le (by positivity) h

theorem finite_limit64 : (2 : Rat) ^ 64 ≤ maxFinite64 := by
  unfold maxFinite64
  have upper : (2 : Rat) ^ 64 ≤ 2 ^ 971 := pow_le_pow_right₀ (by norm_num) (by decide)
  apply upper.trans
  have mantissa : (1 : Rat) ≤ (2 ^ 53 - 1) := by norm_num
  exact (one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right mantissa (by positivity))

theorem finite_normal_round {q : Rat} {k : Int} (positive : minNormal64 ≤ q)
    (bound : q ≤ pow2 k) (finite : pow2 k ≤ maxFinite64) :
    F64.round q = .finite (roundP 53 q) := by
  have q0 : 0 ≤ q := (by unfold minNormal64; positivity : 0 ≤ minNormal64).trans positive
  obtain ⟨lo, hi⟩ := roundP_53_pow_limit q0 bound
  have max0 : 0 ≤ maxFinite64 := (pow2_pos k).le.trans finite
  simp [F64.round, roundBinary64_regular q (by rwa [abs_of_nonneg q0])
    ((neg_nonpos.mpr max0).trans lo) (hi.trans finite)]

theorem F64_round_zero : F64.round 0 = .finite 0 := by
  have tiny : |(0 : Rat)| < minNormal64 := by unfold minNormal64; rw [abs_zero]; positivity
  have h : roundEven (0 / minSubnormal64) = 0 := by
    rw [zero_div, show (0 : Rat) = ((0 : Int) : Rat) by simp, roundEven_int]
  unfold F64.round
  rw [roundBinary64_underflow 0 tiny, h]
  simp

private theorem F64_power_64 : F64.round 18446744073709551616 = .finite (2 ^ 64) := by
  have power : pow2 64 = (2 : Rat) ^ 64 := by rw [pow2_eq]; norm_num
  have lower : minNormal64 ≤ (18446744073709551616 : Rat) := normal_limit64.trans (by norm_num)
  have upper : (18446744073709551616 : Rat) ≤ pow2 64 := by rw [power]; norm_num
  rw [finite_normal_round lower upper (power ▸ finite_limit64), scale_literal]

private theorem F64_cap : F64.round ((9007199254740991 : Rat) / 9007199254740992) =
    .finite (1 - 1 / 2 ^ 53) := by
  have power : pow2 0 = (1 : Rat) := by rw [pow2_eq]; norm_num
  have lower : minNormal64 ≤ (9007199254740991 : Rat) / 9007199254740992 := normal_limit64.trans (by norm_num)
  have upper : (9007199254740991 : Rat) / 9007199254740992 ≤ pow2 0 := by rw [power]; norm_num
  have finite : pow2 0 ≤ maxFinite64 := by rw [power]; exact (by norm_num : (1 : Rat) ≤ 2^64).trans finite_limit64
  rw [finite_normal_round lower upper finite, upper_literal]

theorem rawUnit64_eq (word : UInt64) :
    rawUnit64 word = .finite (scaledUnit word) := by
  unfold rawUnit64
  rw [F64_power_64]
  have exponentPositive : (0 : Rat) < 2 ^ 64 := by positivity
  by_cases zero : word.toNat = 0
  · simp [scaledUnit, F64_round_zero, F64.divPositive, exponentPositive, zero, roundP]
  have pos : (1 : Rat) ≤ (word.toNat : Rat) := by
    exact_mod_cast (show 1 ≤ word.toNat by omega)
  have power64 : pow2 64 = (2 : Rat) ^ 64 := by rw [pow2_eq]; norm_num
  have power0 : pow2 0 = (1 : Rat) := by rw [pow2_eq]; norm_num
  have upper : (word.toNat : Rat) ≤ pow2 64 := by
    rw [power64]
    exact_mod_cast (le_of_lt word.toNat_lt)
  have scaledRaw0 : 0 ≤ (word.toNat : Rat) := by positivity
  have firstLow : minNormal64 ≤ (word.toNat : Rat) := normal_limit64.trans ((by norm_num : (1 : Rat) / 2 ^ 65 ≤ 1).trans pos)
  have firstFinite : pow2 64 ≤ maxFinite64 := by rw [power64]; exact finite_limit64
  rw [finite_normal_round firstLow upper firstFinite]
  simp only [F64.divPositive, if_pos exponentPositive]
  have secondArg := roundP_53_pow_limit scaledRaw0 upper
  have secondUpper : roundP 53 (word.toNat : Rat) / 2 ^ 64 ≤ pow2 0 := by
    rw [power0]
    apply (div_le_iff₀ exponentPositive).mpr
    rw [one_mul, ← power64]
    exact secondArg.2
  have castGe : (1 : Rat) / 2 ≤ roundP 53 (word.toNat : Rat) := by
    have lower := (abs_le.mp (roundP_err 53 (by decide) (word.toNat : Rat))).1
    rw [abs_of_nonneg scaledRaw0] at lower
    norm_num at lower
    linarith
  have secondLow : minNormal64 ≤ roundP 53 (word.toNat : Rat) / 2 ^ 64 := by
    apply normal_limit64.trans
    apply (le_div_iff₀ exponentPositive).mpr
    rw [show ((1 : Rat) / 2 ^ 65) * 2 ^ 64 = 1 / 2 by
      rw [show (2 : Rat) ^ 65 = 2 ^ 64 * 2 by rw [← pow_succ]]
      field_simp]
    exact castGe
  have secondFinite : pow2 0 ≤ maxFinite64 :=
    (by rw [power0]; norm_num : pow2 0 ≤ (2 : Rat) ^ 64).trans finite_limit64
  rw [finite_normal_round secondLow secondUpper secondFinite]
  rfl

theorem scaledUnit_range (word : UInt64) : 0 ≤ scaledUnit word ∧ scaledUnit word ≤ 1 := by
  have power64 : pow2 64 = (2 : Rat) ^ 64 := by rw [pow2_eq]; norm_num
  have power0 : pow2 0 = (1 : Rat) := by rw [pow2_eq]; norm_num
  have rawBelow : (word.toNat : Rat) ≤ pow2 64 := by
    rw [power64]
    exact_mod_cast (le_of_lt word.toNat_lt)
  obtain ⟨p, b⟩ := roundP_53_pow_limit (by positivity : (0 : Rat) ≤ word.toNat) rawBelow
  rw [power64] at b
  have upper : roundP 53 (word.toNat : Rat) / 2 ^ 64 ≤ pow2 0 := by
    rw [power0]
    exact (div_le_one (by positivity)).2 b
  have result := roundP_53_pow_limit (div_nonneg p (by positivity)) upper
  rw [power0] at result
  exact result

theorem generated_unit (self : cp.Xor64) (t : Nat) :
    ⦃fun c => ⌜c = t⌝⦄ cp.Xor64.get_double_0 self
    ⦃⇓ out c => ⌜out.1 = .finite (unitDouble (nextWord self.s)) ∧
      out.2.s = nextWord self.s ∧ c = t + 3⌝⦄ := by
  mvcgen [cp.Xor64.get_double_0, generated_rounded]
  simp_all +zetaDelta [rawUnit64_eq, F64_cap, F64.less]
  split
  · rename_i h
    simp [unitDouble]
    exact h.le
  · rename_i h
    simp [unitDouble]
    linarith [le_of_not_gt h]

/-! ### OverflowInterpolation -/

theorem representable64_max {q : Rat} (h : representable64 q) : |q| ≤ maxFinite64 := by
  obtain ⟨m, hb, sign⟩ := h
  have adjacent : m ≤ infinityMagnitude - 1 := by omega
  have ep : magnitudeExponent (infinityMagnitude - 1) = 2046 := by decide
  have ma : magnitudeMantissa (infinityMagnitude - 1) = 2 ^ 53 - 1 := by decide
  have last : magnitudeValue (infinityMagnitude - 1) = maxFinite64 := by
    unfold magnitudeValue
    rw [ep, ma, show magnitudeScale 2046 = 971 by decide, maxFinite_as_grid]
  have upper := magnitudeValue_strict.monotone adjacent
  rw [last] at upper
  rcases sign with h | h
  · rwa [h, abs_of_nonneg (magnitudeValue_nonnegative _)]
  · rwa [h, abs_neg, abs_of_nonneg (magnitudeValue_nonnegative _)]

theorem width_overflow_straddles {lo hi : Rat} (left : representable64 lo) (right : representable64 hi)
    (ordered : lo < hi) (overflow : F64.finiteValue (F64.sub (.finite hi) (.finite lo)) = false) :
    lo < 0 ∧ 0 < hi := by
  have loRange := abs_le.mp (representable64_max left)
  have hiRange := abs_le.mp (representable64_max right)
  have widthPos := sub_pos.mpr ordered
  have impossible (widthBound : hi - lo ≤ maxFinite64) : False := by
    obtain ⟨v, value, _⟩ := roundF64_in_bounds (q := hi - lo) (by rwa [abs_of_pos widthPos])
    change F64.finiteValue (F64.round (hi + -lo)) = false at overflow
    rw [← sub_eq_add_neg, value] at overflow
    contradiction
  constructor
  · by_contra! bad
    exact impossible (by linarith [hiRange.2])
  · by_contra! bad
    exact impossible (by linarith [loRange.1])

theorem one_rational : F64.round ((10 : Rat) / 10) = .finite 1 := by
  rw [show (10 : Rat) / 10 = 1 by norm_num]
  have ex : roundP 53 1 = 1 := by
    simpa using roundP_int 53 (by decide) 1 (by norm_num)
  have lo : minNormal64 ≤ 1 := by
    unfold minNormal64
    exact (div_le_iff₀ (by positivity)).mpr (by simpa using (one_le_pow₀ (by decide : (1 : Rat) ≤ 2) (n := 1022)))
  have hi : (1 : Rat) ≤ maxFinite64 := by
    unfold maxFinite64
    have m : (1 : Rat) ≤ 2 ^ 53 - 1 := by norm_num
    have p : (1 : Rat) ≤ 2 ^ 971 := one_le_pow₀ (by decide)
    simpa using mul_le_mul m p zero_le_one (zero_le_one.trans m)
  have result := roundBinary64_regular 1 (by simpa using lo)
    (by rw [ex]; linarith [maxFinite_positive]) (by rwa [ex])
  simp [F64.round, result, ex]

theorem one_minus_unit {u : Rat} (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    ∃ t, F64.sub (F64.round ((10 : Rat) / 10)) (.finite u) = .finite t ∧ 0 ≤ t ∧ t ≤ 1 := by
  have pow : pow2 0 = (1 : Rat) := by rw [pow2_eq]; norm_num
  have low : minNormal64 ≤ pow2 0 := by
    rw [pow]
    unfold minNormal64
    exact (div_le_iff₀ (by positivity)).mpr (by simpa using (one_le_pow₀ (by decide : (1 : Rat) ≤ 2) (n := 1022)))
  have high : pow2 0 ≤ maxFinite64 := by
    rw [pow, maxFinite_as_grid]
    have m : (1 : Rat) ≤ ((2 ^ 53 - 1 : Nat) : Rat) := by norm_num
    have p : (1 : Rat) ≤ pow2 971 := by
      rw [pow2_eq, show (971 : Int) = (971 : Nat) by rfl, zpow_natCast]
      exact one_le_pow₀ (by decide)
    simpa using mul_le_mul m p zero_le_one (zero_le_one.trans m)
  rw [one_rational]
  obtain ⟨t, h, t0, t1⟩ := roundF64_nonnegative_pow_limit (q := 1 - u) (by linarith)
    (by rw [pow]; linarith) low high
  refine ⟨t, ?_, t0, by rwa [pow] at t1⟩
  simpa [F64.sub, F64.add, F64.negate, sub_eq_add_neg] using h

def weightedValue (lo hi : Rat) (u : F64) : F64 :=
  F64.add (F64.mul (F64.sub (F64.round ((10 : Rat) / 10)) u) (.finite lo)) (F64.mul u (.finite hi))

theorem weightedValue_finite {lo hi u : Rat} (left : representable64 lo) (right : representable64 hi)
    (loSign : lo ≤ 0) (hiSign : 0 ≤ hi) (u0 : 0 ≤ u) (u1 : u ≤ 1) :
    ∃ v, weightedValue lo hi (.finite u) = .finite v ∧ |v| ≤ maxFinite64 := by
  obtain ⟨t, tEq, t0, t1⟩ := one_minus_unit u0 u1
  have prodGood {a x : Rat} (a0 : 0 ≤ a) (a1 : a ≤ 1) (xFinite : representable64 x) :
      |a * x| ≤ maxFinite64 := by
    rw [abs_mul, abs_of_nonneg a0]
    exact (mul_le_of_le_one_left (abs_nonneg x) a1).trans (representable64_max xFinite)
  obtain ⟨p, hp, pBound⟩ := roundF64_in_bounds (prodGood t0 t1 left)
  obtain ⟨q, hq, qBound⟩ := roundF64_in_bounds (prodGood u0 u1 right)
  have pSign := roundF64_finite_nonpositive (mul_nonpos_of_nonneg_of_nonpos t0 loSign) hp
  have qSign := roundF64_finite_nonnegative (mul_nonneg u0 hiSign) hq
  have sum : |p + q| ≤ maxFinite64 := by
    have pb := (abs_le.mp pBound).1
    have qb := (abs_le.mp qBound).2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  obtain ⟨v, hv, interval⟩ := roundF64_in_bounds sum
  refine ⟨v, ?_, interval⟩
  unfold weightedValue
  rw [tEq]
  simp only [F64.mul, hp, hq, F64.add, hv]

theorem weightedOverflow_finite {lo hi : Rat} (word : UInt64) (left : representable64 lo)
    (right : representable64 hi) (ordered : lo < hi)
    (overflow : F64.finiteValue (F64.sub (.finite hi) (.finite lo)) = false) :
    ∃ v, weightedValue lo hi (rawUnit64 word) = .finite v ∧ |v| ≤ maxFinite64 := by
  obtain ⟨loSign, hiSign⟩ := width_overflow_straddles left right ordered overflow
  rw [rawUnit64_eq]
  exact weightedValue_finite left right loSign.le hiSign.le (scaledUnit_range word).1 (scaledUnit_range word).2

/-! ### WeightedError -/

def epsilon64 : Rat := 1 / 2 ^ 53
def tiny64 : Rat := minSubnormal64 / 2

theorem finiteRound_error {q v : Rat} (value : F64.round q = .finite v) :
    |v - q| ≤ |q| * epsilon64 + tiny64 := by
  have err := roundBinary64_finite_error (F64_round_finite_iff.mp value)
  rw [show |q| / 2 ^ 53 = |q| * epsilon64 by unfold epsilon64; ring] at err
  exact err.trans (max_le (le_add_of_nonneg_right (by unfold tiny64 minSubnormal64; positivity))
    (le_add_of_nonneg_left (by unfold epsilon64; positivity)))

private theorem abs_mul_weight {weight value : Rat} (low : 0 ≤ weight) (high : weight ≤ 1) :
    |weight * value| ≤ |value| := by
  rw [abs_mul, abs_of_nonneg low]
  exact mul_le_of_le_one_left (abs_nonneg _) high


theorem weightedValue_error {lo hi u ideal : Rat} (left : representable64 lo) (right : representable64 hi)
    (loSign : lo ≤ 0) (hiSign : 0 ≤ hi) (u0 : 0 ≤ u) (u1 : u ≤ 1)
    (unitDrift : |u - ideal| ≤ 3 * epsilon64) :
    ∃ v, weightedValue lo hi (.finite u) = .finite v ∧
      |v - ((1 - ideal) * lo + ideal * hi)| ≤ 8 * epsilon64 * (|lo| + |hi|) + 5 * tiny64 := by
  obtain ⟨t, tEq, t0, t1⟩ := one_minus_unit u0 u1
  have e0 : 0 ≤ epsilon64 := by unfold epsilon64; positivity
  have e1 : epsilon64 ≤ 1 := by norm_num [epsilon64]
  have ubar : 0 ≤ 1 - u := sub_nonneg.mpr u1
  have tErr : |t - (1 - u)| ≤ epsilon64 + tiny64 := by
    have rounding : F64.round (1 - u) = .finite t := by
      rw [one_rational] at tEq
      simpa [F64.sub, F64.add, F64.negate, sub_eq_add_neg] using tEq
    have arg : |1 - u| ≤ 1 := by rw [abs_of_nonneg ubar]; linarith
    exact (finiteRound_error rounding).trans
      (by simpa using add_le_add_left (mul_le_mul_of_nonneg_right arg e0) tiny64)
  have pArg := abs_mul_weight (value := lo) t0 t1
  have qArg := abs_mul_weight (value := hi) u0 u1
  obtain ⟨p, hp, pBound⟩ := roundF64_in_bounds (pArg.trans (representable64_max left))
  obtain ⟨q, hq, qBound⟩ := roundF64_in_bounds (qArg.trans (representable64_max right))
  have pSign := roundF64_finite_nonpositive (mul_nonpos_of_nonneg_of_nonpos t0 loSign) hp
  have qSign := roundF64_finite_nonnegative (mul_nonneg u0 hiSign) hq
  have sum : |p + q| ≤ maxFinite64 := by
    have pb := (abs_le.mp pBound).1
    have qb := (abs_le.mp qBound).2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  obtain ⟨v, hv, _⟩ := roundF64_in_bounds sum
  have pErr := (finiteRound_error hp).trans (add_le_add_left (mul_le_mul_of_nonneg_right pArg e0) tiny64)
  have qErr := (finiteRound_error hq).trans (add_le_add_left (mul_le_mul_of_nonneg_right qArg e0) tiny64)
  have pSize : |p| ≤ 2 * |lo| + tiny64 := by
    have h := (abs_sub_le p (t * lo) 0)
    simp only [sub_zero] at h
    have extra := mul_le_of_le_one_right (abs_nonneg lo) e1
    linarith
  have qSize : |q| ≤ 2 * |hi| + tiny64 := by
    have h := abs_sub_le q (u * hi) 0
    simp only [sub_zero] at h
    have extra := mul_le_of_le_one_right (abs_nonneg hi) e1
    linarith
  have vErr : |v - (p + q)| ≤ (2 * (|lo| + |hi|)) * epsilon64 + 3 * tiny64 := by
    have s : |p + q| ≤ 2 * (|lo| + |hi|) + 2 * tiny64 := by linarith [abs_add_le p q]
    have tiny0 : 0 ≤ tiny64 := by unfold tiny64 minSubnormal64; positivity
    have z := mul_le_of_le_one_right tiny0 e1
    have a := mul_le_mul_of_nonneg_right s e0
    linarith [finiteRound_error hv]
  have tinyLe : tiny64 ≤ epsilon64 := by
    unfold tiny64 minSubnormal64 epsilon64
    rw [div_div, ← pow_succ]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num : (1 : Rat) ≤ 2) (by decide))
  have tContribution : |(t - (1 - u)) * lo| ≤ 2 * epsilon64 * |lo| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (tErr.trans (by linarith)) (abs_nonneg lo)
  have uContribution : |(u - ideal) * (hi - lo)| ≤ 3 * epsilon64 * (|lo| + |hi|) := by
    rw [abs_mul]
    exact mul_le_mul unitDrift (by simpa [sub_eq_add_neg, abs_neg, add_comm] using abs_add_le hi (-lo))
      (abs_nonneg _) (by positivity)
  refine ⟨v, ?_, ?_⟩
  · unfold weightedValue
    rw [tEq]
    simp only [F64.mul, hp, hq, F64.add, hv]
  · let a := v - (p + q)
    let b := p - t * lo
    let c := q - u * hi
    let d := (t - (1 - u)) * lo
    let f := (u - ideal) * (hi - lo)
    have split : v - ((1 - ideal) * lo + ideal * hi) = a + b + c + d + f := by
      dsimp [a, b, c, d, f]
      ring
    have ab := (abs_add_le a b).trans (add_le_add vErr pErr)
    have abc := (abs_add_le (a + b) c).trans (add_le_add ab qErr)
    have abcd := (abs_add_le (a + b + c) d).trans (add_le_add abc tContribution)
    have abcdf := (abs_add_le (a + b + c + d) f).trans (add_le_add abcd uContribution)
    rw [split]
    have extra := mul_nonneg e0 (abs_nonneg hi)
    nlinarith only [abcdf, extra]

theorem weightedOverflow_error {lo hi : Rat} (word : UInt64) (left : representable64 lo)
    (right : representable64 hi) (ordered : lo < hi)
    (overflow : F64.finiteValue (F64.sub (.finite hi) (.finite lo)) = false) :
    ∃ v, weightedValue lo hi (rawUnit64 word) = .finite v ∧
      |v - (lo + ((word.toNat : Rat) / 2 ^ 64) * (hi - lo))| ≤
        8 * epsilon64 * (|lo| + |hi|) + 5 * tiny64 := by
  let ideal : Rat := (word.toNat : Rat) / 2 ^ 64
  have ideal1 : ideal ≤ 1 := (div_le_one (by positivity)).mpr (by
    exact_mod_cast word.toNat_lt.le)
  have e0 : 0 ≤ 3 * epsilon64 := by unfold epsilon64; positivity
  have unit : |scaledUnit word - ideal| ≤ 3 * epsilon64 := by
    have h := scaledUnit_relative word
    change |scaledUnit word - ideal| ≤ (3 / 2 ^ 53) * ideal at h
    rw [show (3 / 2 ^ 53 : Rat) = 3 * epsilon64 by unfold epsilon64; ring] at h
    exact h.trans (mul_le_of_le_one_right e0 ideal1)
  obtain ⟨loSign, hiSign⟩ := width_overflow_straddles left right ordered overflow
  obtain ⟨v, hv, err⟩ :=
    weightedValue_error left right loSign.le hiSign.le (scaledUnit_range word).1 (scaledUnit_range word).2 unit
  rw [rawUnit64_eq, show lo + ideal * (hi - lo) = (1 - ideal) * lo + ideal * hi by ring]
  exact ⟨v, hv, err⟩

/-! ### GeneratedOverflow -/

theorem finite_interval_correction (lo hi pred v ideal bound : Rat)
    (ordered : lo ≤ pred) (below : pred < hi) (low : lo ≤ ideal) (high : ideal ≤ hi)
    (error : |v - ideal| ≤ bound) :
    let result := if hi ≤ v then pred else if v < lo then lo else v
    lo ≤ result ∧ result < hi ∧ |result - ideal| ≤ max bound (hi - pred) := by
  dsimp only
  obtain ⟨minus, plus⟩ := abs_le.mp error
  have larger := le_max_left bound (hi - pred)
  have spacing := le_max_right bound (hi - pred)
  split
  · rename_i overshot
    exact ⟨ordered, below, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  · rename_i less
    split
    · rename_i undershot
      exact ⟨le_rfl, ordered.trans_lt below, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    · rename_i above
      exact ⟨le_of_not_gt above, lt_of_not_ge less, error.trans larger⟩

theorem ordered_finite_compare (a b : Rat) :
    F64.lessEqual (.finite a) (.finite b) = decide (a ≤ b) := by
  by_cases h : a ≤ b
  · rcases lt_or_eq_of_le h with lt | eq
    · simp [F64.lessEqual, F64.less, F64.equal, lt, h]
    · subst b
      simp [F64.lessEqual, F64.less, F64.equal]
  · have lt := lt_of_not_ge h
    simp [F64.lessEqual, F64.less, F64.equal, not_lt_of_ge lt.le, lt.ne', h]

theorem generated_overflow_error (self : cp.Xor64) (t : Nat) (lo hi : Rat)
    (ordered : lo < hi) (low : representable64 lo) (high : representable64 hi)
    (overflow : F64.finiteValue (F64.sub (.finite hi) (.finite lo)) = false) :
    let ideal := lo + (((nextWord self.s).toNat : Rat) / 2 ^ 64) * (hi - lo)
    let bound := 8 * epsilon64 * (|lo| + |hi|) + 5 * tiny64
    ⦃fun c => ⌜c = t⌝⦄ cp.Xor64.get_double_real_real self (.finite lo) (.finite hi)
    ⦃⇓ out c => ⌜(∃ v pred, out.1 = .finite v ∧ Predecessor64 hi pred ∧
        lo ≤ v ∧ v < hi ∧ |v - ideal| ≤ max bound (hi - pred)) ∧
      out.2.s = nextWord self.s ∧ c ≤ t + 7⌝⦄ := by
  dsimp only
  obtain ⟨pred, afterEq, neighbor⟩ := nextAfter_down ordered low high
  obtain ⟨v, hv, err⟩ := weightedOverflow_error (nextWord self.s) low high ordered overflow
  let u : Rat := ((nextWord self.s).toNat : Rat) / 2 ^ 64
  have u0 : 0 ≤ u := by dsimp [u]; positivity
  have u1 : u ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast (nextWord self.s).toNat_lt.le)
  have drift0 := mul_nonneg u0 (sub_nonneg.mpr ordered.le)
  have drift1 := mul_le_of_le_one_left (sub_nonneg.mpr ordered.le) u1
  have bounds := finite_interval_correction lo hi pred v (lo + u * (hi - lo)) _
    (neighbor.greatest lo low ordered) neighbor.strictlyBelow (by linarith) (by linarith) err
  unfold weightedValue at hv
  have finite (a : Rat) : F64.finiteValue (.finite a) = true := rfl
  mvcgen [cp.Xor64.get_double_real_real, generated_rounded]
  all_goals simp +zetaDelta [F64.less, ordered, finite, overflow] at *
  all_goals obtain ⟨unitEq, state, ticks⟩ :=
    ‹_ = rawUnit64 (nextWord self.s) ∧ _ = nextWord self.s ∧ _ = _›
  case vc14.post.success.isFalse.isFalse.isFalse.isTrue =>
    have above := ‹F64.lessEqual (.finite hi) _ = true›
    rw [unitEq, hv, ordered_finite_compare, decide_eq_true_eq] at above
    simp [above] at bounds
    exact ⟨⟨pred, afterEq, pred, neighbor, bounds⟩, state, by omega⟩
  case vc15.post.success.isFalse.isFalse.isFalse.isFalse.isTrue =>
    have above := ‹F64.lessEqual (.finite hi) _ = false›
    have below := ‹F64.lessEqual (.finite lo) _ = false›
    rw [unitEq, hv, ordered_finite_compare, decide_eq_false_iff_not] at above below
    simp [above, lt_of_not_ge below] at bounds
    exact ⟨⟨pred, neighbor, bounds.2⟩, state, by omega⟩
  case vc16.post.success.isFalse.isFalse.isFalse.isFalse.isFalse =>
    have above := ‹F64.lessEqual (.finite hi) _ = false›
    have below := ‹F64.lessEqual (.finite lo) _ = true›
    rw [unitEq, hv, ordered_finite_compare, decide_eq_false_iff_not] at above
    rw [unitEq, hv, ordered_finite_compare, decide_eq_true_eq] at below
    simp [above, not_lt_of_ge below] at bounds
    rw [unitEq, hv]
    exact ⟨⟨v, rfl, pred, neighbor, bounds⟩, state, by omega⟩

/-! ### OrdinaryError -/

private theorem normal_le_max : minNormal64 ≤ maxFinite64 := by
  have tiny : minNormal64 ≤ 1 := by
    unfold minNormal64
    exact (div_le_one (by positivity)).mpr (one_le_pow₀ (by decide : (1 : Rat) ≤ 2))
  have huge : (1 : Rat) ≤ maxFinite64 := by
    unfold maxFinite64
    have m : (1 : Rat) ≤ 2 ^ 53 - 1 := by norm_num
    have p : (1 : Rat) ≤ 2 ^ 971 := one_le_pow₀ (by decide)
    simpa using mul_le_mul m p zero_le_one (zero_le_one.trans m)
  exact tiny.trans huge

theorem finiteRound_size {q v : Rat} (h : F64.round q = .finite v) : |v| ≤ maxFinite64 := by
  by_cases small : |q| < minNormal64
  · obtain ⟨w, eq, bound⟩ := roundF64_in_bounds (small.le.trans normal_le_max)
    rw [h] at eq
    cases eq
    exact bound
  · have eq := F64_round_finite_iff.mp h
    unfold roundBinary64 at eq
    simp only [small, ite_false] at eq
    split at eq
    · contradiction
    · rename_i low
      split at eq
      · contradiction
      · rename_i high
        cases eq
        exact abs_le.mpr ⟨le_of_not_gt low, le_of_not_gt high⟩

private theorem abs_mul_unit {u w : Rat} (u0 : 0 ≤ u) (u1 : u ≤ 1) :
    |u * w| ≤ |w| := by
  rw [abs_mul, abs_of_nonneg u0]
  exact mul_le_of_le_one_left (abs_nonneg _) u1

theorem ordinary_core {lo hi w u ideal : Rat} (ord : lo < hi)
    (widthEq : F64.sub (.finite hi) (.finite lo) = .finite w)
    (u0 : 0 ≤ u) (u1 : u ≤ 1) (unitDrift : |u - ideal| ≤ 3 * epsilon64) :
    ∃ p, F64.mul (.finite u) (.finite w) = .finite p ∧
      |(lo + p) - (lo + ideal * (hi - lo))| ≤ 6 * (hi - lo) * epsilon64 + 3 * tiny64 ∧
      |lo + p| ≤ |lo| + 4 * (hi - lo) + 3 * tiny64 := by
  let width := hi - lo
  have wEq : F64.round width = .finite w := by
    simpa [width, F64.sub, F64.add, F64.negate, sub_eq_add_neg] using widthEq
  have width0 : 0 ≤ width := sub_nonneg.mpr ord.le
  have w0 := roundF64_finite_nonnegative width0 wEq
  have e0 : 0 ≤ epsilon64 := by unfold epsilon64; positivity
  have e1 : epsilon64 ≤ 1 := by norm_num [epsilon64]
  have tiny0 : 0 ≤ tiny64 := by unfold tiny64 minSubnormal64; positivity
  have tinyE := mul_le_of_le_one_right tiny0 e1
  have wErr := finiteRound_error wEq
  rw [abs_of_nonneg width0] at wErr
  have wSize : w ≤ 2 * width + tiny64 := by
    linarith [(abs_le.mp wErr).2, mul_le_of_le_one_right width0 e1]
  have arg := abs_mul_unit (w := w) u0 u1
  obtain ⟨p, pEq, _⟩ := roundF64_in_bounds (arg.trans (finiteRound_size wEq))
  have argW : |u * w| ≤ w := by simpa [abs_of_nonneg w0] using arg
  have pErr := finiteRound_error pEq
  have pBound : |p - u * w| ≤ 2 * width * epsilon64 + 2 * tiny64 := by
    have m := mul_le_mul_of_nonneg_right (argW.trans wSize) e0
    linarith [m, tinyE]
  have wBound : |u * w - u * width| ≤ width * epsilon64 + tiny64 := by
    rw [← mul_sub]
    exact (abs_mul_unit u0 u1).trans wErr
  have unitBound : |u * width - ideal * width| ≤ 3 * epsilon64 * width := by
    rw [← sub_mul, abs_mul, abs_of_nonneg width0]
    exact mul_le_mul_of_nonneg_right unitDrift width0
  have pSize : |p| ≤ 4 * width + 3 * tiny64 := by
    have h := abs_sub_le p (u * w) 0
    simp only [sub_zero] at h
    have x := mul_le_of_le_one_right (abs_nonneg (u * w)) e1
    linarith
  have rSize := (abs_add_le lo p).trans (add_le_add_right pSize |lo|)
  refine ⟨p, pEq, ?_, by linarith⟩
  change |(lo + p) - (lo + ideal * width)| ≤ 6 * width * epsilon64 + 3 * tiny64
  rw [show lo + p - (lo + ideal * width) = (p - u * w) + (u * w - u * width) +
      (u * width - ideal * width) by ring]
  have pw := (abs_add_le (p - u * w) (u * w - u * width)).trans (add_le_add pBound wBound)
  have pwu := (abs_add_le (p - u * w + (u * w - u * width)) (u * width - ideal * width)).trans
    (add_le_add pw unitBound)
  nlinarith only [pwu]

theorem ordinary_final_finite {lo hi p ideal v : Rat}
    (core : |(lo + p) - (lo + ideal * (hi - lo))| ≤ 6 * (hi - lo) * epsilon64 + 3 * tiny64)
    (size : |lo + p| ≤ |lo| + 4 * (hi - lo) + 3 * tiny64)
    (value : F64.round (lo + p) = .finite v) :
    |v - (lo + ideal * (hi - lo))| ≤ (|lo| + 10 * (hi - lo)) * epsilon64 + 7 * tiny64 := by
  have e0 : 0 ≤ epsilon64 := by unfold epsilon64; positivity
  have e1 : epsilon64 ≤ 1 := by norm_num [epsilon64]
  have tiny0 : 0 ≤ tiny64 := by unfold tiny64 minSubnormal64; positivity
  have tinyE := mul_le_of_le_one_right tiny0 e1
  have err := finiteRound_error value
  have tri := abs_sub_le v (lo + p) (lo + ideal * (hi - lo))
  have m := mul_le_mul_of_nonneg_right size e0
  linarith [m, tinyE]

private theorem roundP_pos_sign {q : Rat} (nonneg : 0 ≤ q) : 0 ≤ roundP 53 q := by
  by_cases z : q = 0
  · simp [z, roundP]
  · exact (roundP_53_pow_limit nonneg (lt_log2Floor q (lt_of_le_of_ne nonneg (Ne.symm z))).le).1

private theorem round_overflow_outside {r : Rat} (notFinite : F64.finiteValue (F64.round r) = false) :
    maxFinite64 < |r| := by
  by_contra! h
  obtain ⟨v, eq, _⟩ := roundF64_in_bounds h
  rw [eq] at notFinite
  contradiction

theorem round_negInf_below {r : Rat} (overflow : F64.round r = .negInf) :
    r < -maxFinite64 := by
  have outside := round_overflow_outside (by rw [overflow]; rfl)
  have sign : r < 0 := by
    by_contra! h
    have pos := roundP_pos_sign h
    have lower : ¬ roundP 53 r < -maxFinite64 := by
      linarith [maxFinite_positive]
    by_cases small : |r| < minNormal64
    · simp [F64.round, roundBinary64, small] at overflow
    · by_cases top : maxFinite64 < roundP 53 r <;>
        simp [F64.round, roundBinary64, small, lower, top] at overflow
  rwa [abs_of_neg sign, lt_neg] at outside

theorem round_posInf_above {r : Rat} (overflow : F64.round r = .posInf) :
    maxFinite64 < r := by
  have outside := round_overflow_outside (by rw [overflow]; rfl)
  have sign : 0 < r := by
    by_contra! h
    have nonpos := roundP_pos_sign (neg_nonneg.mpr h)
    rw [roundP_negate] at nonpos
    have upper : ¬ maxFinite64 < roundP 53 r := by
      linarith [maxFinite_positive]
    by_cases small : |r| < minNormal64
    · simp [F64.round, roundBinary64, small] at overflow
    · by_cases bottom : roundP 53 r < -maxFinite64 <;>
        simp [F64.round, roundBinary64, small, bottom, upper] at overflow
  rwa [abs_of_pos sign] at outside

theorem round_not_nan (r : Rat) : F64.round r ≠ .nan := by
  unfold F64.round
  cases roundBinary64 r <;> simp

/-! ### GeneratedOrdinary -/

def correctedInterval (lo hi : Rat) (value : F64) : F64 :=
  if F64.lessEqual (.finite hi) value then F64.nextAfter (.finite hi) (.finite lo)
  else if F64.lessEqual (.finite lo) value then value else .finite lo

theorem generated_interval_core (self : cp.Xor64) (t : Nat) (lo hi w : Rat)
    (ordered : lo < hi) (width : F64.sub (.finite hi) (.finite lo) = .finite w) :
    ⦃fun c => ⌜c = t⌝⦄ cp.Xor64.get_double_real_real self (.finite lo) (.finite hi)
    ⦃⇓ out c => ⌜out.1 = correctedInterval lo hi (F64.add (.finite lo)
        (F64.mul (rawUnit64 (nextWord self.s)) (.finite w))) ∧
      out.2.s = nextWord self.s ∧ c ≤ t + 7⌝⦄ := by
  mvcgen [cp.Xor64.get_double_real_real, generated_rounded]
  all_goals simp +zetaDelta [F64.finiteValue, F64.less, ordered, width] at *
  all_goals obtain ⟨unitEq, state, ticks⟩ :=
    ‹_ = rawUnit64 (nextWord self.s) ∧ _ = nextWord self.s ∧ _ = _›
  all_goals refine ⟨?_, state, by omega⟩
  case vc14.post.success.isFalse.isFalse.isFalse.isTrue =>
    have above := ‹F64.lessEqual (.finite hi) _ = true›
    rw [unitEq] at above
    simp [correctedInterval, above]
  case vc15.post.success.isFalse.isFalse.isFalse.isFalse.isTrue =>
    have above := ‹F64.lessEqual (.finite hi) _ = false›
    have below := ‹F64.lessEqual (.finite lo) _ = false›
    rw [unitEq] at above below
    simp [correctedInterval, above, below]
  case vc16.post.success.isFalse.isFalse.isFalse.isFalse.isFalse =>
    have above := ‹F64.lessEqual (.finite hi) _ = false›
    have below := ‹F64.lessEqual (.finite lo) _ = true›
    rw [unitEq] at above below
    simp [correctedInterval, above, below, unitEq]

private theorem corrected_round_error {lo hi pred r ideal intermediate bound : Rat}
    (ordered : lo < hi) (low : representable64 lo) (high : representable64 hi)
    (afterEq : F64.nextAfter (.finite hi) (.finite lo) = .finite pred)
    (neighbor : Predecessor64 hi pred) (loIdeal : lo ≤ ideal) (hiIdeal : ideal ≤ hi)
    (preError : |r - ideal| ≤ intermediate) (larger : intermediate ≤ bound)
    (roundedError : ∀ v, F64.round r = .finite v → |v - ideal| ≤ bound) :
    ∃ v, correctedInterval lo hi (F64.round r) = .finite v ∧
      lo ≤ v ∧ v < hi ∧ |v - ideal| ≤ max bound (hi - pred) := by
  have loPred := neighbor.greatest lo low ordered
  have spacing := le_max_right bound (hi - pred)
  have preBound := preError.trans (larger.trans (le_max_left bound (hi - pred)))
  cases h : F64.round r with
  | nan => exact False.elim (round_not_nan r h)
  | finite v =>
    have branch := finite_interval_correction lo hi pred v ideal bound loPred neighbor.strictlyBelow
      loIdeal hiIdeal (roundedError v h)
    refine ⟨if hi ≤ v then pred else if v < lo then lo else v, ?_, branch⟩
    simp only [correctedInterval, ordered_finite_compare, afterEq]
    by_cases a : hi ≤ v
    · simp [a]
    · simp only [a, ite_false]
      by_cases b : v < lo
      · simp [b, not_le.mpr b]
      · simp [b, le_of_not_gt b]
  | negInf =>
    have rLo := (round_negInf_below h).le.trans (abs_le.mp (representable64_max low)).1
    have atLo : |lo - ideal| ≤ max bound (hi - pred) := by
      obtain ⟨a, b⟩ := abs_le.mp preBound
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    exact ⟨lo, by simp [correctedInterval, F64.lessEqual, F64.less, F64.equal], le_rfl, ordered, atLo⟩
  | posInf =>
    have hiR := (abs_le.mp (representable64_max high)).2.trans (round_posInf_above h).le
    have atPred : |pred - ideal| ≤ max bound (hi - pred) := by
      obtain ⟨a, b⟩ := abs_le.mp preBound
      have below := neighbor.strictlyBelow
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    exact ⟨pred, by simp [correctedInterval, F64.lessEqual, F64.less, afterEq],
      loPred, neighbor.strictlyBelow, atPred⟩

theorem generated_ordinary_error (self : cp.Xor64) (t : Nat) (lo hi w : Rat)
    (ordered : lo < hi) (low : representable64 lo) (high : representable64 hi)
    (width : F64.sub (.finite hi) (.finite lo) = .finite w) :
    let ideal := lo + (((nextWord self.s).toNat : Rat) / 2 ^ 64) * (hi - lo)
    let bound := (|lo| + 10 * (hi - lo)) * epsilon64 + 7 * tiny64
    ⦃fun c => ⌜c = t⌝⦄ cp.Xor64.get_double_real_real self (.finite lo) (.finite hi)
    ⦃⇓ out c => ⌜(∃ v pred, out.1 = .finite v ∧ Predecessor64 hi pred ∧
        lo ≤ v ∧ v < hi ∧ |v - ideal| ≤ max bound (hi - pred)) ∧
      out.2.s = nextWord self.s ∧ c ≤ t + 7⌝⦄ := by
  dsimp only
  let word := nextWord self.s
  let u : Rat := (word.toNat : Rat) / 2 ^ 64
  have u0 : 0 ≤ u := by dsimp [u]; positivity
  have u1 : u ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast word.toNat_lt.le)
  have e0 : 0 ≤ epsilon64 := by unfold epsilon64; positivity
  have drift : |scaledUnit word - u| ≤ 3 * epsilon64 := by
    have h := scaledUnit_relative word
    rw [show (3 / 2 ^ 53 : Rat) = 3 * epsilon64 by unfold epsilon64; ring] at h
    exact h.trans (mul_le_of_le_one_right (mul_nonneg (by norm_num) e0) u1)
  obtain ⟨p, prod, preError, size⟩ := ordinary_core ordered width
    (scaledUnit_range word).1 (scaledUnit_range word).2 drift
  obtain ⟨pred, afterEq, neighbor⟩ := nextAfter_down ordered low high
  have loIdeal := mul_nonneg u0 (sub_nonneg.mpr ordered.le)
  have hiIdeal := mul_le_of_le_one_left (sub_nonneg.mpr ordered.le) u1
  have larger : 6 * (hi - lo) * epsilon64 + 3 * tiny64 ≤
      (|lo| + 10 * (hi - lo)) * epsilon64 + 7 * tiny64 := by
    have h := mul_le_mul_of_nonneg_right (by linarith [abs_nonneg lo, sub_pos.mpr ordered] :
      6 * (hi - lo) ≤ |lo| + 10 * (hi - lo)) e0
    have z : 0 ≤ tiny64 := by unfold tiny64 minSubnormal64; positivity
    linarith
  obtain ⟨v, vEq, vlo, vhi, verr⟩ := corrected_round_error ordered low high afterEq neighbor
    (show lo ≤ lo + u * (hi - lo) by linarith) (show lo + u * (hi - lo) ≤ hi by linarith)
    preError larger (fun _ h => ordinary_final_finite preError size h)
  have spec := generated_interval_core self t lo hi w ordered width
  mvcgen [spec]
  intro value state ticks
  rw [rawUnit64_eq] at value
  change _ = correctedInterval lo hi (F64.add (.finite lo) (F64.mul (.finite (scaledUnit word)) (.finite w))) at value
  rw [prod] at value
  change _ = correctedInterval lo hi (F64.round (lo + p)) at value
  rw [vEq] at value
  exact ⟨⟨v, pred, value, neighbor, vlo, vhi, verr⟩, state, ticks⟩

/-! ### GeneratedIntervalError -/

def intervalError64 (lo hi : Rat) : Rat :=
  if F64.finiteValue (F64.sub (.finite hi) (.finite lo)) then
    (|lo| + 10 * (hi - lo)) * epsilon64 + 7 * tiny64
  else
    8 * epsilon64 * (|lo| + |hi|) + 5 * tiny64

theorem generated_interval_error (self : cp.Xor64) (t : Nat) (lo hi : Rat)
    (ordered : lo < hi) (low : representable64 lo) (high : representable64 hi) :
    let ideal := lo + (((nextWord self.s).toNat : Rat) / 2 ^ 64) * (hi - lo)
    ⦃fun c => ⌜c = t⌝⦄ cp.Xor64.get_double_real_real self (.finite lo) (.finite hi)
    ⦃⇓ out c => ⌜(∃ v pred, out.1 = .finite v ∧ Predecessor64 hi pred ∧
        lo ≤ v ∧ v < hi ∧ |v - ideal| ≤ max (intervalError64 lo hi) (hi - pred)) ∧
      out.2.s = nextWord self.s ∧ c ≤ t + 7⌝⦄ := by
  dsimp only
  cases width : F64.sub (.finite hi) (.finite lo) with
  | finite w =>
    simpa only [intervalError64, width, F64.finiteValue, ite_true] using
      generated_ordinary_error self t lo hi w ordered low high width
  | negInf | posInf | nan =>
    have overflow : F64.finiteValue (F64.sub (.finite hi) (.finite lo)) = false := by rw [width]; rfl
    simpa only [intervalError64, overflow, Bool.false_eq_true, ite_false] using
      generated_overflow_error self t lo hi ordered low high overflow


/-! ### NonzeroWeighted -/

private def leftRound (count : Nat) (x : BitVec 64) : BitVec 64 := x ^^^ (x <<< count)
private def rightRound (count : Nat) (x : BitVec 64) : BitVec 64 := x ^^^ (x >>> count)

private theorem left_twice (amount : Nat) (x : BitVec 64) :
    leftRound amount (leftRound amount x) = leftRound (amount + amount) x := by
  simp only [leftRound, BitVec.shiftLeft_xor_distrib, BitVec.shiftLeft_add]
  simp [BitVec.xor_assoc, ← BitVec.xor_assoc (x <<< amount)]

private theorem right_twice (amount : Nat) (x : BitVec 64) :
    rightRound amount (rightRound amount x) = rightRound (amount + amount) x := by
  simp only [rightRound, BitVec.ushiftRight_xor_distrib, BitVec.shiftRight_add]
  simp [BitVec.xor_assoc, ← BitVec.xor_assoc (x >>> amount)]

private theorem left_injective : Function.Injective (leftRound 7) := by
  intro x y same
  have h14 := congrArg (leftRound 7) same
  simp only [left_twice] at h14
  have h28 := congrArg (leftRound 14) h14
  simp only [left_twice] at h28
  have h56 := congrArg (leftRound 28) h28
  simp only [left_twice] at h56
  have h112 := congrArg (leftRound 56) h56
  simp only [left_twice] at h112
  simpa [leftRound, BitVec.shiftLeft_eq_zero (by decide : 64 ≤ 56 + 56)] using h112

private theorem right_injective : Function.Injective (rightRound 9) := by
  intro x y same
  have h18 := congrArg (rightRound 9) same
  simp only [right_twice] at h18
  have h36 := congrArg (rightRound 18) h18
  simp only [right_twice] at h36
  have h72 := congrArg (rightRound 36) h36
  simp only [right_twice] at h72
  simpa [rightRound, BitVec.ushiftRight_eq_zero (by decide : 64 ≤ 36 + 36)] using h72

private theorem next_as_bits (x : UInt64) :
    (nextWord x).toBitVec = rightRound 9 (leftRound 7 x.toBitVec) := by
  simp [nextWord, rightRound, leftRound]

theorem nextWord_injective : Function.Injective nextWord := by
  intro x y h
  have bits := congrArg UInt64.toBitVec h
  rw [next_as_bits, next_as_bits] at bits
  exact UInt64.toBitVec_inj.mp (left_injective (right_injective bits))

theorem nextWord_ne_zero {x : UInt64} (nonzero : x ≠ 0) : nextWord x ≠ 0 := by
  intro zero
  apply nonzero
  apply nextWord_injective
  simpa [nextWord] using zero

/-! ### NormalDomain -/

theorem exact_unit_nonzero (word : UInt64) (nonzero : word ≠ 0) :
    (1 : Rat) / 2 ^ 64 ≤ (word.toNat : Rat) / 2 ^ 64 ∧ (word.toNat : Rat) / 2 ^ 64 ≤ 1 := by
  have nat : 1 ≤ word.toNat := by
    by_contra! h
    apply nonzero
    apply UInt64.toNat_inj.mp
    norm_num
    omega
  exact ⟨div_le_div_of_nonneg_right (by exact_mod_cast nat) (by positivity),
    (div_le_one (by positivity)).mpr (by exact_mod_cast word.toNat_lt.le)⟩

theorem scaled_unit_nonzero (word : UInt64) (nonzero : word ≠ 0) :
    (1 : Rat) / 2 ^ 65 ≤ scaledUnit word ∧ scaledUnit word ≤ 1 := by
  let u : Rat := (word.toNat : Rat) / 2 ^ 64
  have uMin : (1 : Rat) / 2 ^ 64 ≤ u := (exact_unit_nonzero word nonzero).1
  have u0 : 0 ≤ u := (by positivity : (0 : Rat) ≤ (1 : Rat) / 2 ^ 64).trans uMin
  have drift : |scaledUnit word - u| ≤ (3 / 2 ^ 53) * u := scaledUnit_relative word
  have driftSmall := mul_le_mul_of_nonneg_right (by norm_num : (3 : Rat) / 2 ^ 53 ≤ 1 / 2) u0
  have h := (abs_le.mp (drift.trans driftSmall)).1
  have half : u / 2 ≤ scaledUnit word := by linarith
  exact ⟨le_trans (by convert div_le_div_of_nonneg_right uMin (by norm_num : (0 : Rat) ≤ 2) using 1 <;> norm_num) half,
    (scaledUnit_range word).2⟩

/-- The two generated calls use finite, strictly positive arguments for every nonzero seed. -/
theorem generated_normal_input_domain (self : cp.Xor64) (nonzero : self.s ≠ 0) :
    ∃ x y, rawUnit64 (nextWord self.s) = .finite x ∧ rawUnit64 (nextWord (nextWord self.s)) = .finite y ∧
      (1 : Rat) / 2 ^ 65 ≤ x ∧ x ≤ 1 ∧ (1 : Rat) / 2 ^ 65 ≤ y ∧ y ≤ 1 := by
  have s1 := nextWord_ne_zero nonzero
  have s2 := nextWord_ne_zero s1
  have x := scaled_unit_nonzero _ s1
  have y := scaled_unit_nonzero _ s2
  exact ⟨_, _, rawUnit64_eq _, rawUnit64_eq _, x.1, x.2, y.1, y.2⟩

/-! ### IntegerProof -/

private theorem word32 (x : Int) : (UInt32.ofInt x).toNat = (x % (2 ^ 32 : Int)).toNat := by
  unfold UInt32.ofInt
  rw [UInt32.toNat_ofNat']
  exact Nat.mod_eq_of_lt (by omega)

private theorem word64 (x : Int) : (UInt64.ofInt x).toNat = (x % (2 ^ 64 : Int)).toNat := by
  unfold UInt64.ofInt
  rw [UInt64.toNat_ofNat']
  exact Nat.mod_eq_of_lt (by omega)

private theorem positive_sub {low high : Int} (less : low < high) :
    0 ≤ high - low := by omega

theorem signed_residue (w : Nat) (x : Int) (low : -(2 ^ w) ≤ x) (high : x < 2 ^ w) :
    Cpp.toSigned (w + 1) (x % (2 ^ (w + 1))).toNat = x := by
  have half0 : 0 < (2 ^ w : Nat) := Nat.pow_pos (by decide)
  have splitPower : (2 : Int) ^ (w + 1) = ((2 ^ w : Nat) : Int) * 2 := by rw [Int.pow_succ]; simp
  have splitNat : (2 ^ (w + 1) : Nat) = 2 ^ w * 2 := Nat.pow_succ _ _
  change -((2 ^ w : Nat) : Int) ≤ x at low
  change x < ((2 ^ w : Nat) : Int) at high
  unfold Cpp.toSigned
  simp only [Nat.add_sub_cancel, splitPower, splitNat]
  by_cases h : 0 ≤ x
  · have stay : x % (((2 ^ w : Nat) : Int) * 2) = x := Int.emod_eq_of_lt h (by omega)
    have resume : x.toNat % (2 ^ w * 2) = x.toNat := Nat.mod_eq_of_lt (by omega)
    rw [stay, resume, if_pos (by omega : x.toNat < 2 ^ w)]
    exact Int.toNat_of_nonneg h
  · let shifted := x + ((2 ^ w : Nat) : Int) * 2
    have inside : 0 ≤ shifted ∧ shifted < ((2 ^ w : Nat) : Int) * 2 := by dsimp [shifted]; omega
    have extra : x % (((2 ^ w : Nat) : Int) * 2) = shifted := by
      have wrap := Int.add_emod_right x (((2 ^ w : Nat) : Int) * 2)
      exact wrap.symm.trans (Int.emod_eq_of_lt inside.1 inside.2)
    have resume : shifted.toNat % (2 ^ w * 2) = shifted.toNat := Nat.mod_eq_of_lt (by omega)
    rw [extra, resume, if_neg (by dsimp [shifted]; omega : ¬shifted.toNat < 2 ^ w)]
    have equality := Int.toNat_of_nonneg inside.1
    dsimp [shifted] at equality
    omega

private theorem width32 (mi ma : Int) (less : mi < ma) (span : ma - mi < 2 ^ 32) :
    (UInt32.ofInt ma - UInt32.ofInt mi).toNat = (ma - mi).toNat := by
  have eq : UInt32.ofInt ma - UInt32.ofInt mi = UInt32.ofInt (ma - mi) := by
    rw [UInt32.sub_eq_iff_eq_add, ← UInt32.ofInt_add]
    simp
  rw [eq, word32, Int.emod_eq_of_lt (positive_sub less) span]

private theorem width64 (mi ma : Int) (less : mi < ma) (span : ma - mi < 2 ^ 64) :
    (UInt64.ofInt ma - UInt64.ofInt mi).toNat = (ma - mi).toNat := by
  have eq : UInt64.ofInt ma - UInt64.ofInt mi = UInt64.ofInt (ma - mi) := by
    rw [UInt64.sub_eq_iff_eq_add, ← UInt64.ofInt_add]
    simp
  rw [eq, word64, Int.emod_eq_of_lt (positive_sub less) span]

private theorem range32 (draw : UInt64) (mi ma : Int) (lower : -(2 ^ 31) ≤ mi)
    (upper : ma ≤ 2 ^ 31 - 1) (less : mi < ma) :
    let width := UInt32.ofInt ma - UInt32.ofInt mi
    Cpp.toSigned 32 (UInt32.ofInt mi + (draw % width.toUInt64).toUInt32).toNat =
      mi + (draw.toNat % (ma - mi).toNat : Nat) := by
  intro width
  have span : ma - mi < 2 ^ 32 := by omega
  let offset := draw.toNat % (ma - mi).toNat
  have offsetBound : offset < (ma - mi).toNat := Nat.mod_lt _ (by omega)
  have canonical : ((draw % width.toUInt64).toUInt32).toNat = offset := by
    rw [UInt64.toNat_toUInt32, UInt64.toNat_mod, UInt32.toNat_toUInt64, width32 mi ma less span]
    exact Nat.mod_eq_of_lt (by omega)
  have represented : (draw % width.toUInt64).toUInt32 = UInt32.ofInt (offset : Int) := by
    apply UInt32.toNat_inj.mp
    rw [canonical, word32, Int.emod_eq_of_lt (by omega) (by omega)]
    simp
  rw [represented, ← UInt32.ofInt_add, word32]
  exact signed_residue 31 _ (by omega) (by omega)

private theorem range64 (draw : UInt64) (mi ma : Int) (lower : -(2 ^ 63) ≤ mi)
    (upper : ma ≤ 2 ^ 63 - 1) (less : mi < ma) :
    let width := UInt64.ofInt ma - UInt64.ofInt mi
    Cpp.toSigned 64 (UInt64.ofInt mi + draw % width).toNat =
      mi + (draw.toNat % (ma - mi).toNat : Nat) := by
  intro width
  have span : ma - mi < 2 ^ 64 := by omega
  let offset := draw.toNat % (ma - mi).toNat
  have offsetBound : offset < (ma - mi).toNat := Nat.mod_lt _ (by omega)
  have represented : draw % width = UInt64.ofInt (offset : Int) := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_mod, width64 mi ma less span, word64, Int.emod_eq_of_lt (by omega) (by omega)]
    change offset = (offset : Int).toNat
    simp
  rw [represented, ← UInt64.ofInt_add, word64]
  exact signed_residue 63 _ (by omega) (by omega)

theorem get_int_spec (self : cp.Xor64) (mi ma : Int) (ticks : Nat)
    (lower : -(2 ^ 31) ≤ mi) (upper : ma ≤ 2 ^ 31 - 1) (less : mi < ma) :
    ⦃fun c => ⌜c = ticks⌝⦄ cp.Xor64.get_int self mi ma
    ⦃⇓ out c => ⌜out.1 = mi + ((nextWord self.s).toNat % (ma - mi).toNat : Nat) ∧
      mi ≤ out.1 ∧ out.1 < ma ∧ out.2.s = nextWord self.s ∧ c = ticks + 2⌝⦄ := by
  mvcgen [cp.Xor64.get_int, generated_word]
  simp +zetaDelta only at *
  obtain ⟨result, state, used⟩ := ‹_ = _ ∧ _ = _ ∧ _ = _›
  rw [result, state, used]
  have value := range32 (nextWord self.s) mi ma lower upper less
  dsimp only at value
  have offset := Nat.mod_lt (nextWord self.s).toNat (show 0 < (ma - mi).toNat by omega)
  exact ⟨value, by rw [value]; omega, by rw [value]; omega, rfl, by omega⟩

theorem get_ll_spec (self : cp.Xor64) (mi ma : Int) (ticks : Nat)
    (lower : -(2 ^ 63) ≤ mi) (upper : ma ≤ 2 ^ 63 - 1) (less : mi < ma) :
    ⦃fun c => ⌜c = ticks⌝⦄ cp.Xor64.get_ll self mi ma
    ⦃⇓ out c => ⌜out.1 = mi + ((nextWord self.s).toNat % (ma - mi).toNat : Nat) ∧
      mi ≤ out.1 ∧ out.1 < ma ∧ out.2.s = nextWord self.s ∧ c = ticks + 2⌝⦄ := by
  mvcgen [cp.Xor64.get_ll, generated_word]
  simp +zetaDelta only at *
  obtain ⟨result, state, used⟩ := ‹_ = _ ∧ _ = _ ∧ _ = _›
  rw [result, state, used]
  have value := range64 (nextWord self.s) mi ma lower upper less
  dsimp only at value
  have offset := Nat.mod_lt (nextWord self.s).toNat (show 0 < (ma - mi).toNat by omega)
  exact ⟨value, by rw [value]; omega, by rw [value]; omega, rfl, by omega⟩

end Proofs.Cpp.Xorshift
