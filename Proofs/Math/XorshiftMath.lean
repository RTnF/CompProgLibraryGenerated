import Proofs.Cpp.Lib.RoundLD

/-! Pure models of the binary64 unit draw `word / 2^64` and the interval draw of `Xor64` (docs/xorshift.md). -/
open Proofs.Cpp

namespace Proofs.Cpp.Xorshift

/-! ### UnitDoubleModel -/

def scaledUnit (word : UInt64) : Rat :=
  roundP 53 (roundP 53 (word.toNat : Rat) / 2 ^ 64)

def unitDouble (word : UInt64) : Rat :=
  min (scaledUnit word) (1 - 1 / 2 ^ 53)

private theorem round53_pos (q : Rat) (positive : 0 < q) : 0 < roundP 53 q := by
  have error := (abs_le.mp (roundP_err 53 (by decide) q)).1
  rw [abs_of_pos positive] at error
  norm_num at error
  linarith

theorem unitDouble_zero : unitDouble 0 = 0 := by
  norm_num [unitDouble, scaledUnit, roundP]

theorem unitDouble_nonzero (word : UInt64) (nonzero : word ≠ 0) :
    0 < unitDouble word ∧ unitDouble word < 1 := by
  have integer : 0 < word.toNat := by
    by_contra! no
    apply nonzero
    apply UInt64.toNat_inj.mp
    simp
    omega
  have exactPos : (0 : Rat) < (word.toNat : Rat) := by exact_mod_cast integer
  have castPos := round53_pos _ exactPos
  have quotient : 0 < roundP 53 (word.toNat : Rat) / (2 ^ 64 : Rat) :=
    div_pos castPos (by norm_num)
  apply And.intro
  · exact lt_min (round53_pos _ quotient) (by norm_num)
  · exact (min_le_right _ _).trans_lt (by norm_num)

theorem unitDouble_range (word : UInt64) : 0 ≤ unitDouble word ∧ unitDouble word < 1 := by
  by_cases h : word = 0
  · simpa [h, unitDouble_zero]
  · obtain ⟨positive, below⟩ := unitDouble_nonzero word h
    exact ⟨positive.le, below⟩

theorem unitDouble_error (word : UInt64) :
    |unitDouble word - (word.toNat : Rat) / 2 ^ 64| ≤ 1 / 2 ^ 51 := by
  let raw : Rat := word.toNat
  let cast : Rat := roundP 53 raw
  let unit : Rat := raw / 2 ^ 64
  let rounded : Rat := cast / 2 ^ 64
  have raw0 : 0 ≤ raw := by simp [raw]
  have rawBound : raw ≤ 2 ^ 64 := by
    unfold raw
    exact_mod_cast (show word.toNat ≤ 2 ^ 64 from Nat.le_of_lt word.toNat_lt)
  obtain ⟨castLower, castUpper⟩ := abs_le.mp (roundP_err 53 (by decide) raw)
  rw [abs_of_nonneg raw0] at castLower castUpper
  change -(raw / 2 ^ 53) ≤ cast - raw at castLower
  change cast - raw ≤ raw / 2 ^ 53 at castUpper
  have probability : unit ≤ 1 := by dsimp [unit]; norm_num at *; linarith
  have almost : |rounded| ≤ 2 := by
    apply abs_le.mpr
    dsimp [rounded]
    norm_num at *
    constructor <;> linarith
  obtain ⟨opLower, opUpper⟩ := abs_le.mp (roundP_err 53 (by decide) rounded)
  have scaledLower : -(1 / 2 ^ 51 : Rat) ≤ scaledUnit word - unit := by
    change -(1 / 2 ^ 51 : Rat) ≤ roundP 53 rounded - unit
    dsimp [unit, rounded] at *
    norm_num at *
    linarith
  have scaledUpper : scaledUnit word - unit ≤ (1 / 2 ^ 51 : Rat) := by
    change roundP 53 rounded - unit ≤ (1 / 2 ^ 51 : Rat)
    dsimp [unit, rounded] at *
    norm_num at *
    linarith
  change |unitDouble word - unit| ≤ _
  apply abs_le.mpr
  unfold unitDouble
  rw [min_def]
  split
  · exact ⟨scaledLower, scaledUpper⟩
  · rename_i notSmaller
    constructor <;> norm_num at * <;> linarith

/-! ### IntervalDoubleModel -/

def scaledInterval (low high unit : Rat) : Rat :=
  roundP 53 (low + roundP 53 (unit * roundP 53 (high - low)))

def clampInterval (low upper value : Rat) : Rat :=
  max low (min upper value)

/-- Clamping preserves the absolute error except for the final representable spacing below the
upper endpoint. -/
theorem clampInterval_error {low upper high ideal value bound : Rat}
    (lo : low ≤ ideal) (hi : ideal ≤ high)     (spacing : high - upper ≤ bound) (input : |value - ideal| ≤ bound) :
    |clampInterval low upper value - ideal| ≤ bound := by
  obtain ⟨under, over⟩ := abs_le.mp input
  apply abs_le.mpr
  unfold clampInterval
  constructor
  · have minBound := le_min (by linarith : ideal - bound ≤ upper) (by linarith : ideal - bound ≤ value)
    have := minBound.trans (le_max_right low (min upper value))
    linarith
  · have minBound := (min_le_right upper value).trans (by linarith : value ≤ ideal + bound)
    have maxBound := max_le (by linarith : low ≤ ideal + bound) minBound
    linarith [abs_nonneg (value - ideal)]

theorem clampInterval_range {low upper high : Rat} (valid : low ≤ upper) (below : upper < high) (value : Rat) :
    low ≤ clampInterval low upper value ∧ clampInterval low upper value < high :=
  ⟨le_max_left _ _, (max_le valid (min_le_left _ _)).trans_lt below⟩

private theorem scaled_width_bounds (width w epsilon : Rat) (wPositive : 0 < width)
    (epsSmall : epsilon ≤ 1 / 4) (erWidth : |w - width| ≤ width * epsilon) :
    0 ≤ w ∧ w ≤ 3 / 2 * width := by
  obtain ⟨lowerWidth, upperWidth⟩ := abs_le.mp erWidth
  have limitWidth := mul_le_mul_of_nonneg_left epsSmall wPositive.le
  have wNonnegative : 0 ≤ w := by linarith only [lowerWidth, limitWidth, wPositive]
  exact ⟨wNonnegative, by linarith only [upperWidth, limitWidth, wPositive]⟩

private theorem scaled_unit_drift (u ideal width tolerance : Rat) (pos : 0 < width)
    (err : |u - ideal| ≤ tolerance) : |u * width - ideal * width| ≤ tolerance * width := by
  calc
    |u * width - ideal * width| = |(u - ideal) * width| := congrArg abs (sub_mul u ideal width).symm
    _ = |u - ideal| * width := by rw [abs_mul, abs_of_pos pos]
    _ ≤ tolerance * width := mul_le_mul_of_nonneg_right err pos.le

private theorem abs_add_four (a b c d : Rat) (aa bb cc dd : Rat)
    (ha : |a| ≤ aa) (hb : |b| ≤ bb) (hc : |c| ≤ cc) (hd : |d| ≤ dd) :
    |a + b + c + d| ≤ aa + bb + cc + dd := by
  have ab := (abs_add_le a b).trans (add_le_add ha hb)
  have abc := (abs_add_le (a+b) c).trans (add_le_add ab hc)
  exact (abs_add_le (a+b+c) d).trans (add_le_add abc hd)

private theorem interval_error (low width ideal u w p result epsilon : Rat)
    (wPositive : 0 < width) (uNonnegative : 0 ≤ u) (uAtMost : u ≤ 1)
    (eps0 : 0 ≤ epsilon) (epsSmall : epsilon ≤ 1 / 4)
    (erWidth : |w - width| ≤ width * epsilon)
    (erProduct : |p - u * w| ≤ |u * w| * epsilon)
    (erSum : |result - (low + p)| ≤ |low + p| * epsilon)
    (exactScale : |u - ideal| ≤ 4 * epsilon) :
    |result - (low + ideal * width)| ≤ (|low| + 9 * width) * epsilon := by
  obtain ⟨wNonnegative, wAtMost⟩ := scaled_width_bounds width w epsilon wPositive epsSmall erWidth
  have uWNonnegative : 0 ≤ u * w := mul_nonneg uNonnegative wNonnegative
  have uWAtMost : u * w ≤ w := (mul_le_mul_of_nonneg_right uAtMost wNonnegative).trans_eq (one_mul _)
  rw [abs_of_nonneg uWNonnegative] at erProduct
  obtain ⟨pLower, pUpper⟩ := abs_le.mp erProduct
  have limitProduct := mul_le_mul_of_nonneg_left epsSmall uWNonnegative
  have pBounds : |p| ≤ 2 * width := by
    apply abs_le.mpr
    constructor <;> linarith only [pLower, pUpper, limitProduct, uWAtMost, uWNonnegative, wAtMost, wPositive]
  have widthDrift : |u * w - u * width| ≤ width * epsilon := by
    rw [← mul_sub, abs_mul, abs_of_nonneg uNonnegative]
    exact (mul_le_mul_of_nonneg_right uAtMost (abs_nonneg (w - width))).trans
      (by simpa only [one_mul] using erWidth)
  have unitDrift := scaled_unit_drift u ideal width (4 * epsilon) wPositive exactScale
  have sumBound : |low + p| ≤ |low| + 2 * width :=
    (abs_add_le low p).trans (add_le_add (le_refl |low|) pBounds)
  let a := result - (low + p)
  let b := p - u * w
  let c := u * w - u * width
  let d := u * width - ideal * width
  have split : result - (low + ideal * width) = a + b + c + d := by dsimp [a, b, c, d]; ring
  rw [split]
  have twoWidth : u * w ≤ 2 * width := by linarith only [uWAtMost, wAtMost, wPositive]
  have product := erProduct.trans (mul_le_mul_of_nonneg_right twoWidth eps0)
  have total := erSum.trans (mul_le_mul_of_nonneg_right sumBound eps0)
  have accumulated := abs_add_four a b c d ((|low| + 2 * width) * epsilon) ((2 * width) * epsilon)
    (width * epsilon) ((4 * epsilon) * width) total product widthDrift unitDrift
  convert accumulated using 1 <;> ring

theorem scaledInterval_error (word : UInt64) (low high : Rat) (bounds : low < high) :
    |scaledInterval low high (unitDouble word) -
      (low + ((word.toNat : Rat) / 2 ^ 64) * (high - low))| ≤
      (|low| + 9 * (high - low)) / 2 ^ 53 := by
  let width := high - low
  let u := unitDouble word
  let w := roundP 53 width
  let p := roundP 53 (u * w)
  change |roundP 53 (low + p) - (low + ((word.toNat : Rat) / 2 ^ 64) * width)| ≤ _
  have pos : 0 < width := sub_pos.mpr bounds
  have scale_identity (x : Rat) : x / 2 ^ 53 = x * (1 / 2 ^ 53) := by ring
  have err := roundP_err 53 (by decide) width
  rw [abs_of_pos pos] at err
  have scale := unitDouble_error word
  rw [show (1 / 2 ^ 51 : Rat) = 4 * (1 / 2 ^ 53) by norm_num] at scale
  rw [scale_identity (|low| + 9 * (high - low))]
  exact interval_error low width _ u w p _ (1 / 2 ^ 53) pos (unitDouble_range word).1 (unitDouble_range word).2.le
    (by norm_num) (by norm_num) (by rw [← scale_identity width]; exact err)
    (by rw [← scale_identity |u * w|]; exact roundP_err 53 (by decide) (u * w))
    (by rw [← scale_identity |low + p|]; exact roundP_err 53 (by decide) (low + p)) scale

/-! ### RawUnit -/

private theorem double_round_relative {x a b e : Rat} (nonnegative : 0 ≤ x)
    (eps0 : 0 ≤ e) (epsSmall : e ≤ 1)
    (first : |a - x| ≤ x * e) (second : |b - a| ≤ |a| * e) :
    |b - x| ≤ 3 * e * x := by
  obtain ⟨firstLower, firstUpper⟩ := abs_le.mp first
  have ex := mul_nonneg nonnegative eps0
  have exAtMost : x * e ≤ x := mul_le_of_le_one_right nonnegative epsSmall
  have sizeA : |a| ≤ 2 * x := by
    apply abs_le.mpr
    constructor <;> linarith
  have secondBound := second.trans (mul_le_mul_of_nonneg_right sizeA eps0)
  have split := abs_sub_le b a x
  calc |b - x| ≤ |b - a| + |a - x| := split
    _ ≤ (2 * x) * e + x * e := add_le_add secondBound first
    _ = 3 * e * x := by ring

theorem scaledUnit_relative (word : UInt64) :
    |scaledUnit word - (word.toNat : Rat) / 2 ^ 64| ≤
      (3 / 2 ^ 53) * ((word.toNat : Rat) / 2 ^ 64) := by
  let k : Rat := 2 ^ 64
  let raw : Rat := word.toNat
  let x := raw / k
  let a := roundP 53 raw / k
  have k0 : 0 < k := by norm_num [k]
  have raw0 : 0 ≤ raw := by simp [raw]
  have er := roundP_err 53 (by decide) raw
  rw [abs_of_nonneg raw0] at er
  have first : |a - x| ≤ x * (1 / 2 ^ 53) := by
    dsimp [a, x]
    rw [← sub_div, abs_div, abs_of_pos k0]
    calc |roundP 53 raw - raw| / k ≤ (raw / 2 ^ 53) / k :=
          div_le_div_of_nonneg_right er k0.le
      _ = raw / k * (1 / 2 ^ 53) := by ring
  have second : |roundP 53 a - a| ≤ |a| * (1 / 2 ^ 53) := by
    have h := roundP_err 53 (by decide) a
    rw [show |a| * (1 / 2 ^ 53) = |a| / 2 ^ 53 by ring]
    exact h
  have proof := double_round_relative (div_nonneg raw0 k0.le) (by norm_num : 0 ≤ (1 : Rat) / 2 ^ 53)
    (by norm_num) first second
  change |roundP 53 a - x| ≤ (3 / 2 ^ 53) * x
  rw [show (3 / 2 ^ 53 : Rat) = 3 * (1 / 2 ^ 53) by ring]
  exact proof

end Proofs.Cpp.Xorshift
