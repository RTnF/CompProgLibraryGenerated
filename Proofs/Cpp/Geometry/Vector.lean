import Proofs.Cpp.Gen.Vector
import Proofs.Cpp.Lib.RoundLD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # `Vec2<T>` and `sign` (library/geometry/vector.hpp)

The member functions compute the stated formulas for every `T` (exact arithmetic: for `long double` the rounding
error is not part of the theorems, docs/trust_policy.md). For `T = long long` (`Int`): `sign` is `Int.sign`, `==` is
equality and `compare_x` is the lexicographic order. Each call takes a constant number of ticks. -/

open Std.Do Proofs.Cpp Proofs.Cpp.Gen

namespace Proofs.Cpp.Vector

variable {T : Type}

/-- `sign(x)` with the tolerance `EPS = 10^-12` on the value converted to `long double`. -/
def signVal [Cpp.ToReal T] (x : T) : Int :=
  if Cpp.ToReal.toReal x > cp.EPS then 1 else if Cpp.ToReal.toReal x < -cp.EPS then -1 else 0

theorem sign_spec [Cpp.ToReal T] (x : T) (t : Nat) :
    ⦃fun k => ⌜k = t⌝⦄ cp.sign x ⦃⇓ r k => ⌜r = signVal x ∧ k = t + 1⌝⦄ := by
  mvcgen [cp.sign]
  simp_all [signVal]

/-- `EPS` is the `long double` nearest to `10^-12`: positive and far below 1. -/
theorem eps_bounds : 0 < cp.EPS ∧ cp.EPS < 1 / 1000000000 := by
  unfold cp.EPS
  refine ⟨roundLD_pos _ (by norm_num), ?_⟩
  have := (roundLD_bounds_nonneg ((1 : Rat) / 1000000000000) (by norm_num)).2
  linarith [show (1 : Rat) / 1000000000000 + 1 / 1000000000000 / 2 ^ 64 < 1 / 1000000000 by norm_num]

/-- On integers the tolerance does not matter: `sign` is the sign. -/
theorem signVal_int (x : Int) : signVal x = Int.sign x := by
  unfold signVal
  simp only [Cpp.ToReal.toReal]
  obtain ⟨e0, e1⟩ := eps_bounds
  rcases lt_trichotomy x 0 with h | h | h
  · have h1 : (x : Rat) ≤ -1 := by exact_mod_cast (show x ≤ -1 by omega)
    rw [if_neg (by intro h2; linarith), if_pos (by linarith), Int.sign_eq_neg_one_of_neg h]
  · subst h; simp [show ¬ cp.EPS < 0 by linarith]
  · have h1 : (1 : Rat) ≤ x := by exact_mod_cast (show 1 ≤ x by omega)
    rw [if_pos (by linarith), Int.sign_eq_one_of_pos h]

theorem init_0_spec [Zero T] (t : Nat) :
    ⦃fun k => ⌜k = t⌝⦄ cp.Vec2.init_0 (T := T) ⦃⇓ r k => ⌜r = ⟨0, 0⟩ ∧ k = t + 1⌝⦄ := by
  mvcgen [cp.Vec2.init_0]
  simp_all

theorem init_spec (x y : T) (t : Nat) :
    ⦃fun k => ⌜k = t⌝⦄ cp.Vec2.init_T_T x y ⦃⇓ r k => ⌜r = ⟨x, y⟩ ∧ k = t + 1⌝⦄ := by
  mvcgen [cp.Vec2.init_T_T]
  simp_all

theorem op_add_spec [Add T] (a b : cp.Vec2 T) (t : Nat) :
    ⦃fun k => ⌜k = t⌝⦄ cp.Vec2.op_add a b ⦃⇓ r k => ⌜r = ⟨a.x + b.x, a.y + b.y⟩ ∧ k = t + 2⌝⦄ := by
  mvcgen [cp.Vec2.op_add, init_spec]
  simp_all

theorem op_sub_spec [Sub T] (a b : cp.Vec2 T) (t : Nat) :
    ⦃fun k => ⌜k = t⌝⦄ cp.Vec2.op_sub a b ⦃⇓ r k => ⌜r = ⟨a.x - b.x, a.y - b.y⟩ ∧ k = t + 2⌝⦄ := by
  mvcgen [cp.Vec2.op_sub, init_spec]
  simp_all

theorem op_mul_T_spec [Mul T] (a : cp.Vec2 T) (c : T) (t : Nat) :
    ⦃fun k => ⌜k = t⌝⦄ cp.Vec2.op_mul_T a c ⦃⇓ r k => ⌜r = ⟨a.x * c, a.y * c⟩ ∧ k = t + 2⌝⦄ := by
  mvcgen [cp.Vec2.op_mul_T, init_spec]
  simp_all

theorem op_div_T_spec [Div T] (a : cp.Vec2 T) (c : T) (t : Nat) :
    ⦃fun k => ⌜k = t⌝⦄ cp.Vec2.op_div_T a c ⦃⇓ r k => ⌜r = ⟨a.x / c, a.y / c⟩ ∧ k = t + 2⌝⦄ := by
  mvcgen [cp.Vec2.op_div_T, init_spec]
  simp_all

/-- The complex product `(a.x + i a.y)(b.x + i b.y)`. -/
theorem op_mul_Vec2_spec [Add T] [Sub T] [Mul T] (a b : cp.Vec2 T) (t : Nat) :
    ⦃fun k => ⌜k = t⌝⦄ cp.Vec2.op_mul_Vec2 a b
    ⦃⇓ r k => ⌜r = ⟨a.x * b.x - a.y * b.y, a.x * b.y + a.y * b.x⟩ ∧ k = t + 2⌝⦄ := by
  mvcgen [cp.Vec2.op_mul_Vec2, init_spec]
  simp_all

/-- The complex quotient `a / b` (for `b ≠ 0` in C++). -/
theorem op_div_Vec2_spec [Add T] [Sub T] [Mul T] [Div T] (a b : cp.Vec2 T) (t : Nat) :
    ⦃fun k => ⌜k = t⌝⦄ cp.Vec2.op_div_Vec2 a b
    ⦃⇓ r k => ⌜r = ⟨(a.x * b.x + a.y * b.y) / (b.x * b.x + b.y * b.y),
      (a.y * b.x - a.x * b.y) / (b.x * b.x + b.y * b.y)⟩ ∧ k = t + 2⌝⦄ := by
  mvcgen [cp.Vec2.op_div_Vec2, init_spec]
  simp_all

/-- `a == b`: both differences have sign 0 (within `EPS`). -/
def eqVal [Sub T] [Cpp.ToReal T] (a b : cp.Vec2 T) : Bool := signVal (a.x - b.x) = 0 && signVal (a.y - b.y) = 0

theorem op_eq_spec [Sub T] [Cpp.ToReal T] (a b : cp.Vec2 T) (t : Nat) :
    ⦃fun k => ⌜k = t⌝⦄ cp.Vec2.op_eq a b ⦃⇓ r k => ⌜r = eqVal a b ∧ k ≤ t + 3⌝⦄ := by
  mvcgen [cp.Vec2.op_eq, sign_spec]
  all_goals (casesm* _ ∧ _; subst_vars; simp_all +zetaDelta [eqVal]; try omega)

theorem op_ne_spec [Sub T] [Cpp.ToReal T] (a b : cp.Vec2 T) (t : Nat) :
    ⦃fun k => ⌜k = t⌝⦄ cp.Vec2.op_ne a b ⦃⇓ r k => ⌜r = !eqVal a b ∧ k ≤ t + 4⌝⦄ := by
  mvcgen [cp.Vec2.op_ne, op_eq_spec]
  all_goals (casesm* _ ∧ _; subst_vars; simp_all +zetaDelta; try omega)

/-- On integers `==` is equality. -/
theorem eqVal_int (a b : cp.Vec2 Int) : eqVal a b = true ↔ a = b := by
  unfold eqVal
  rw [signVal_int, signVal_int]
  cases a; cases b
  simp only [Int.sign_eq_zero_iff_zero, sub_eq_zero, Bool.and_eq_true, decide_eq_true_eq, cp.Vec2.mk.injEq]

/-- The zone of the direction: `-3 … 4` in the order of the angle in `(-π, π]` (`0` for the positive x axis and
the origin). -/
def zone [Cpp.ToReal T] (a : cp.Vec2 T) : Int :=
  if signVal a.x < 0 then (if signVal a.y < 0 then -3 else if signVal a.y = 0 then 4 else 3)
  else if signVal a.x = 0 then (if signVal a.y < 0 then -2 else if signVal a.y = 0 then 0 else 2)
  else (if signVal a.y < 0 then -1 else if signVal a.y = 0 then 0 else 1)

theorem signVal_cases [Cpp.ToReal T] (x : T) : signVal x = -1 ∨ signVal x = 0 ∨ signVal x = 1 := by
  unfold signVal; split <;> [simp; split <;> simp]

theorem arg_zone_spec [Cpp.ToReal T] (a : cp.Vec2 T) (t : Nat) :
    ⦃fun k => ⌜k = t⌝⦄ cp.Vec2.arg_zone a ⦃⇓ r k => ⌜r = zone a ∧ k = t + 3⌝⦄ := by
  mvcgen [cp.Vec2.arg_zone, sign_spec]
  rename_i r1 k1 h1 r2 k2 h2
  obtain ⟨rfl, rfl⟩ := h1
  obtain ⟨rfl, rfl⟩ := h2
  refine ⟨?_, by omega⟩
  unfold zone
  rcases signVal_cases a.x with hx | hx | hx <;> rcases signVal_cases a.y with hy | hy | hy <;>
    simp +zetaDelta [hx, hy, Cpp.get]

theorem cross_spec [Sub T] [Mul T] (a b : cp.Vec2 T) (t : Nat) :
    ⦃fun k => ⌜k = t⌝⦄ cp.Vec2.cross a b ⦃⇓ r k => ⌜r = a.x * b.y - a.y * b.x ∧ k = t + 1⌝⦄ := by
  mvcgen [cp.Vec2.cross]
  simp_all

/-- `compare_arg(a, b)`: the zone of `a` is smaller, or the zones agree and `b` turns counter-clockwise from `a`. -/
def argLt [Sub T] [Mul T] [Cpp.ToReal T] (a b : cp.Vec2 T) : Bool :=
  if zone a = zone b then signVal (a.x * b.y - a.y * b.x) > 0 else zone a < zone b

theorem compare_arg_spec [Sub T] [Mul T] [Cpp.ToReal T] (a b : cp.Vec2 T) (t : Nat) :
    ⦃fun k => ⌜k = t⌝⦄ cp.Vec2.compare_arg a b ⦃⇓ r k => ⌜r = argLt a b ∧ k ≤ t + 9⌝⦄ := by
  mvcgen [cp.Vec2.compare_arg, arg_zone_spec, cross_spec, sign_spec]
  all_goals (casesm* _ ∧ _; subst_vars; simp_all +zetaDelta [argLt]; try omega)

/-- `compare_x(a, b)`: `a.x < b.x`, or the x coordinates agree (within `EPS`) and `a.y < b.y`. -/
def xLt [Sub T] [LT T] [DecidableLT T] [Cpp.ToReal T] (a b : cp.Vec2 T) : Bool :=
  if signVal (a.x - b.x) = 0 then decide (a.y < b.y) else decide (a.x < b.x)

theorem compare_x_spec [Sub T] [LT T] [DecidableLT T] [Cpp.ToReal T] (a b : cp.Vec2 T) (t : Nat) :
    ⦃fun k => ⌜k = t⌝⦄ cp.Vec2.compare_x a b ⦃⇓ r k => ⌜r = xLt a b ∧ k = t + 2⌝⦄ := by
  mvcgen [cp.Vec2.compare_x, sign_spec]
  all_goals (casesm* _ ∧ _; subst_vars; simp_all +zetaDelta [xLt]; try omega)

/-- On integers `compare_x` is the lexicographic order. -/
theorem xLt_int (a b : cp.Vec2 Int) : xLt a b = decide (a.x < b.x ∨ (a.x = b.x ∧ a.y < b.y)) := by
  unfold xLt
  rw [signVal_int]
  by_cases h : a.x = b.x
  · simp [h]
  · have : Int.sign (a.x - b.x) ≠ 0 := by rw [ne_eq, Int.sign_eq_zero_iff_zero]; omega
    simp [this, h]

end Proofs.Cpp.Vector
