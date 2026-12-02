import Proofs.Cpp.Lib.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Data.Rat.Floor
import Mathlib.Algebra.Order.Field.Power

/-! # The error of `long double` rounding

`roundLD q` is within a relative error of `2^-64` of `q` (round to nearest with a 64-bit significand). -/

namespace Proofs.Cpp

theorem pow2_eq (z : Int) : pow2 z = (2 : Rat) ^ z := by
  unfold pow2
  split_ifs with h
  · rw [show z = (z.toNat : Int) by omega, zpow_natCast]; push_cast; simp [max_eq_left h]
  · rw [show z = -((-z).toNat : Int) by omega, zpow_neg, zpow_natCast]; push_cast
    simp [max_eq_left (show (0 : Int) ≤ -z by omega)]

theorem pow2_pos (z : Int) : 0 < pow2 z := by rw [pow2_eq]; positivity

theorem pow2_succ (z : Int) : pow2 (z + 1) = 2 * pow2 z := by
  rw [pow2_eq, pow2_eq, zpow_add_one₀ (by norm_num)]; ring

theorem pow2_sub (z : Int) (k : Nat) : pow2 (z - k) * 2 ^ k = pow2 z := by
  rw [pow2_eq, pow2_eq, zpow_sub₀ (by norm_num), zpow_natCast]; field_simp

/-- `2 ^ ⌊log₂ a⌋ ≤ a`. -/
theorem log2Floor_le (a : Rat) (ha : 0 < a) : pow2 (log2Floor a) ≤ a := by
  unfold log2Floor
  simp only
  split_ifs with h
  · exact h
  · -- a > 2^(p - q - 1) from num ≥ 2^p and den < 2^(q+1)
    have hn : 0 < a.num := Rat.num_pos.2 ha
    have hnum : (2 : Rat) ^ a.num.toNat.log2 ≤ a.num := by
      have := Nat.log2_self_le (n := a.num.toNat) (by omega)
      have h2 : ((2 ^ a.num.toNat.log2 : Nat) : Rat) ≤ (a.num.toNat : Rat) := by exact_mod_cast this
      push_cast at h2; rw [show ((a.num.toNat : Nat) : Rat) = (a.num : Rat) by
        rw [show (a.num.toNat : Rat) = ((a.num.toNat : Int) : Rat) by push_cast; rfl]; congr 1; omega] at h2
      exact h2
    have hden : (a.den : Rat) < 2 ^ (a.den.log2 + 1) := by exact_mod_cast Nat.lt_log2_self
    have hd : (0 : Rat) < a.den := by exact_mod_cast a.den_pos
    have ha' : a = a.num / a.den := (Rat.num_div_den a).symm
    rw [pow2_eq]
    have : (2 : Rat) ^ ((a.num.toNat.log2 : Int) - (a.den.log2 : Int) - 1) =
        2 ^ a.num.toNat.log2 / 2 ^ (a.den.log2 + 1) := by
      rw [show ((a.num.toNat.log2 : Int) - (a.den.log2 : Int) - 1) = (a.num.toNat.log2 : Int) - ((a.den.log2 + 1 : Nat) : Int) by
        push_cast; ring, zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast]
    rw [this]
    have hnum' : (2 : Rat) ^ a.num.toNat.log2 ≤ a.num := hnum
    calc (2 : Rat) ^ a.num.toNat.log2 / 2 ^ (a.den.log2 + 1) ≤ a.num / 2 ^ (a.den.log2 + 1) := by gcongr
      _ ≤ a.num / a.den := by
          apply div_le_div_of_nonneg_left (by exact_mod_cast hn.le) hd hden.le
      _ = a := Rat.num_div_den a

theorem roundEven_err (m : Rat) : |(roundEven m : Rat) - m| ≤ 1 / 2 := by
  unfold roundEven
  have h1 : ((m.floor : Int) : Rat) ≤ m := Int.floor_le m
  have h2 : m < ((m.floor : Int) : Rat) + 1 := Int.lt_floor_add_one m
  simp only
  split_ifs <;> push_cast <;> rw [abs_le] <;> constructor <;> linarith

/-- The relative error of rounding to `p` significant bits is at most `2^-p`. -/
theorem roundP_err (p : Nat) (hp : 1 ≤ p) (q : Rat) : |roundP p q - q| ≤ |q| / 2 ^ p := by
  unfold roundP
  by_cases h0 : q = 0
  · simp [h0]
  rw [if_neg h0]
  simp only
  set a := (if q < 0 then -q else q) with ha_def
  have ha : 0 < a := by
    rw [ha_def]; by_cases h : q < 0
    · rw [if_pos h]; linarith
    · rw [if_neg h]; exact lt_of_le_of_ne (not_lt.1 h) (Ne.symm h0)
  have habs : |q| = a := by
    rw [ha_def]; by_cases h : q < 0
    · rw [if_pos h]; exact abs_of_neg h
    · rw [if_neg h]; exact abs_of_nonneg (not_lt.1 h)
  set e := log2Floor a - ((p - 1 : Nat) : Int)
  have he : 0 < pow2 e := pow2_pos e
  have hlow : pow2 e * 2 ^ (p - 1) ≤ a := by
    have := pow2_sub (log2Floor a) (p - 1); rw [this]; exact log2Floor_le a ha
  set m := a / pow2 e
  have hm : a = m * pow2 e := by simp only [m]; field_simp
  have hr := roundEven_err m
  have h2p : (2 : Rat) ^ p = 2 * 2 ^ (p - 1) := by
    rw [← pow_succ']; congr 1; omega
  have key : |(roundEven m : Rat) * pow2 e - a| ≤ a / 2 ^ p := by
    rw [hm, show (roundEven m : Rat) * pow2 e - m * pow2 e = ((roundEven m : Rat) - m) * pow2 e by ring, abs_mul,
      abs_of_pos he]
    calc |(roundEven m : Rat) - m| * pow2 e ≤ 1 / 2 * pow2 e := by gcongr
      _ ≤ m * pow2 e / 2 ^ p := by
          rw [← hm, h2p, le_div_iff₀ (by positivity)]; nlinarith
  rw [habs]
  by_cases hq : q < 0
  · rw [if_pos hq]
    have : q = -a := by rw [ha_def, if_pos hq]; ring
    rw [this, show (-1 : Rat) * ((roundEven m : Rat) * pow2 e) - -a = -((roundEven m : Rat) * pow2 e - a) by ring,
      abs_neg]; exact key
  · rw [if_neg hq]
    have : q = a := by rw [ha_def, if_neg hq]
    rw [this, one_mul]; exact key

/-- The relative error of `long double` rounding is at most `2^-64`. -/
theorem roundLD_err (q : Rat) : |roundLD q - q| ≤ |q| / 2 ^ 64 := roundP_err 64 (by norm_num) q

/-- Rounding stays within the relative error: `q (1 - 2^-64) ≤ roundLD q ≤ q (1 + 2^-64)` for `q ≥ 0`. -/
theorem roundLD_bounds_nonneg (q : Rat) (hq : 0 ≤ q) :
    q - q / 2 ^ 64 ≤ roundLD q ∧ roundLD q ≤ q + q / 2 ^ 64 := by
  have := roundLD_err q
  rw [abs_of_nonneg hq, abs_le] at this
  constructor <;> linarith [this.1, this.2]

theorem roundLD_pos (q : Rat) (hq : 0 < q) : 0 < roundLD q := by
  have := (roundLD_bounds_nonneg q hq.le).1
  have : q / 2 ^ 64 < q := by
    rw [div_lt_iff₀ (by positivity)]; nlinarith
  linarith

/-- `a < 2 ^ (⌊log₂ a⌋ + 1)`. -/
theorem lt_log2Floor (a : Rat) (ha : 0 < a) : a < pow2 (log2Floor a + 1) := by
  unfold log2Floor
  simp only
  split_ifs with h
  · have hn : 0 < a.num := Rat.num_pos.2 ha
    have hnum : (a.num : Rat) < 2 ^ (a.num.toNat.log2 + 1) := by
      have := Nat.lt_log2_self (n := a.num.toNat)
      have h2 : ((a.num.toNat : Nat) : Rat) < ((2 ^ (a.num.toNat.log2 + 1) : Nat) : Rat) := by exact_mod_cast this
      push_cast at h2; rw [show ((a.num.toNat : Nat) : Rat) = (a.num : Rat) by
        rw [show (a.num.toNat : Rat) = ((a.num.toNat : Int) : Rat) by push_cast; rfl]; congr 1; omega] at h2
      exact h2
    have hden : (2 : Rat) ^ a.den.log2 ≤ a.den := by exact_mod_cast Nat.log2_self_le (Nat.pos_iff_ne_zero.1 a.den_pos)
    have hd : (0 : Rat) < a.den := by exact_mod_cast a.den_pos
    rw [pow2_eq]
    have : (2 : Rat) ^ ((a.num.toNat.log2 : Int) - (a.den.log2 : Int) + 1) =
        2 ^ (a.num.toNat.log2 + 1) / 2 ^ a.den.log2 := by
      rw [show ((a.num.toNat.log2 : Int) - (a.den.log2 : Int) + 1) = ((a.num.toNat.log2 + 1 : Nat) : Int) - (a.den.log2 : Int) by
        push_cast; ring, zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast]
    rw [this]
    calc a = a.num / a.den := (Rat.num_div_den a).symm
      _ < 2 ^ (a.num.toNat.log2 + 1) / a.den := by gcongr
      _ ≤ 2 ^ (a.num.toNat.log2 + 1) / 2 ^ a.den.log2 := by
          apply div_le_div_of_nonneg_left (by positivity) (by positivity) hden
  · rw [show (a.num.toNat.log2 : Int) - (a.den.log2 : Int) - 1 + 1 = (a.num.toNat.log2 : Int) - (a.den.log2 : Int) by ring]
    exact lt_of_not_ge h

theorem roundEven_int (n : Int) : roundEven (n : Rat) = n := by
  unfold roundEven
  have : (n : Rat).floor = n := by
    show ⌊(n : Rat)⌋ = n
    exact Int.floor_intCast n
  simp [this]

/-- Integers below `2^p` in absolute value have `p` significant bits: rounding leaves them unchanged. -/
theorem roundP_int (p : Nat) (hp : 1 ≤ p) (n : Int) (hn : |n| < 2 ^ p) : roundP p (n : Rat) = n := by
  unfold roundP
  by_cases h0 : n = 0
  · simp [h0]
  rw [if_neg (by exact_mod_cast h0)]
  simp only
  set a : Rat := if (n : Rat) < 0 then -(n : Rat) else (n : Rat) with ha_def
  have hna : a = ((|n| : Int) : Rat) := by
    rw [ha_def]; by_cases h : (n : Rat) < 0
    · rw [if_pos h]; have : n < 0 := by exact_mod_cast h
      rw [abs_of_neg this]; push_cast; ring
    · rw [if_neg h]; have : 0 ≤ n := by exact_mod_cast not_lt.1 h
      rw [abs_of_nonneg this]
  have ha : 0 < a := by rw [hna]; exact_mod_cast abs_pos.2 h0
  -- the exponent is at most 0
  have hk : log2Floor a ≤ ((p - 1 : Nat) : Int) := by
    have h1 := log2Floor_le a ha
    by_contra hc
    have : pow2 (p : Int) ≤ pow2 (log2Floor a) := by
      rw [pow2_eq, pow2_eq]; exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h64 : a < 2 ^ p := by rw [hna]; exact_mod_cast hn
    rw [show pow2 (p : Int) = 2 ^ p by rw [pow2_eq, zpow_natCast]] at this
    linarith
  set e := log2Floor a - ((p - 1 : Nat) : Int)
  obtain ⟨k, hek⟩ : ∃ k : Nat, e = -(k : Int) := ⟨(-e).toNat, by omega⟩
  have hm : a / pow2 e = ((|n| * 2 ^ k : Int) : Rat) := by
    rw [hna, pow2_eq, hek, zpow_neg, zpow_natCast]; push_cast; field_simp
  rw [hm, roundEven_int, ← hm]
  have hp : 0 < pow2 e := pow2_pos e
  rw [div_mul_cancel₀ _ hp.ne']
  rw [ha_def]
  by_cases h : (n : Rat) < 0
  · rw [if_pos h, if_pos h]; ring
  · rw [if_neg h, if_neg h]; ring

theorem roundLD_int (n : Int) (hn : |n| < 2 ^ 64) : roundLD (n : Rat) = n := roundP_int 64 (by norm_num) n hn

end Proofs.Cpp
