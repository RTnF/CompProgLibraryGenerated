import Proofs.Cpp.Gen.Line
import Proofs.Cpp.Geometry.Vector
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # `Line<T>` and the intersections (library/geometry/line.hpp)

The constructor keeps its two points (it asserts `p != q`). For `T = long double`, modelled by exact rationals (`Rat`,
docs/trust_policy.md: the rounding error is not part of the theorems), `vector_intersection(l, m)` returns `none` when
the directions are parallel within `EPS` and otherwise the parameters `(s, u)` with
`l.p + s (l.q - l.p) = m.p + u (m.q - m.p)`; `line_intersection` returns that common point and `segment_intersection`
returns it when `0 ≤ s, u ≤ 1`. `find_point(l, x)` is the point of the line above `x`. Each call takes a constant
number of ticks. -/

open Std.Do Proofs.Cpp Proofs.Cpp.Gen Proofs.Cpp.Vector

namespace Proofs.Cpp.Line

variable {T : Type}

theorem optionalValue_some_spec {α : Type} (v : α) (t : Nat) :
    ⦃fun k => ⌜k = t⌝⦄ Cpp.optionalValue (some v) ⦃⇓ r k => ⌜r = v ∧ k = t⌝⦄ := by
  mvcgen [Cpp.optionalValue]
  all_goals simp_all

theorem init_spec [Sub T] [Cpp.ToReal T] (p q : cp.Vec2 T) (hpq : eqVal p q = false) (t : Nat) :
    ⦃fun k => ⌜k = t⌝⦄ cp.Line.init p q ⦃⇓ r k => ⌜r = ⟨p, q⟩ ∧ k ≤ t + 5⌝⦄ := by
  mvcgen [cp.Line.init, op_ne_spec]
  all_goals (casesm* _ ∧ _; subst_vars; simp_all +zetaDelta; try omega)

/-- The cross product of the two directions. -/
def dirCross (l m : cp.Line Rat) : Rat :=
  (l.q.x - l.p.x) * (m.q.y - m.p.y) - (l.q.y - l.p.y) * (m.q.x - m.p.x)

/-- The parameters of the intersection (Cramer's rule, as the C++ code computes them). -/
def params (l m : cp.Line Rat) : Rat × Rat :=
  let a := l.q.x - l.p.x
  let b := -(m.q.x - m.p.x)
  let c := l.q.y - l.p.y
  let d := -(m.q.y - m.p.y)
  let e := m.p.x - l.p.x
  let f := m.p.y - l.p.y
  let g := a * d - b * c
  ((d * e - b * f) / g, (a * f - c * e) / g)

theorem vector_intersection_spec (l m : cp.Line Rat) (t : Nat) :
    ⦃fun k => ⌜k = t⌝⦄ cp.vector_intersection l m
    ⦃⇓ r k => ⌜r = (if signVal (dirCross l m) = 0 then none else some (params l m)) ∧ k ≤ t + 7⌝⦄ := by
  mvcgen [cp.vector_intersection, op_sub_spec, cross_spec, sign_spec]
  all_goals (casesm* _ ∧ _; subst_vars; simp_all +zetaDelta [dirCross, params]; try omega)

/-- Cramer's rule on the atoms: `A s + B u = E`, `C s + D u = F` with `G = A D - B C ≠ 0`. -/
theorem cramer (A B C D E F : Rat) (hG : A * D - B * C ≠ 0) :
    A * ((D * E - B * F) / (A * D - B * C)) + B * ((A * F - C * E) / (A * D - B * C)) = E ∧
    C * ((D * E - B * F) / (A * D - B * C)) + D * ((A * F - C * E) / (A * D - B * C)) = F := by
  generalize hg : A * D - B * C = G at hG ⊢
  constructor <;> field_simp <;> rw [← hg] <;> ring

/-- A nonzero cross product gives the common point: `l.p + s (l.q - l.p) = m.p + u (m.q - m.p)`. -/
theorem params_meet (l m : cp.Line Rat) (h : dirCross l m ≠ 0) :
    l.p.x + (params l m).1 * (l.q.x - l.p.x) = m.p.x + (params l m).2 * (m.q.x - m.p.x) ∧
    l.p.y + (params l m).1 * (l.q.y - l.p.y) = m.p.y + (params l m).2 * (m.q.y - m.p.y) := by
  unfold dirCross at h
  simp only [params]
  have hG : (l.q.x - l.p.x) * -(m.q.y - m.p.y) - -(m.q.x - m.p.x) * (l.q.y - l.p.y) ≠ 0 := by
    intro h0; apply h; linarith
  obtain ⟨c1, c2⟩ := cramer (l.q.x - l.p.x) (-(m.q.x - m.p.x)) (l.q.y - l.p.y) (-(m.q.y - m.p.y))
    (m.p.x - l.p.x) (m.p.y - l.p.y) hG
  constructor <;> linarith

theorem signVal_ne (x : Rat) (h : signVal x ≠ 0) : x ≠ 0 := by
  intro h0; subst h0; apply h; unfold signVal
  have := eps_bounds.1
  simp [Cpp.ToReal.toReal, show ¬ cp.EPS < 0 by linarith]

/-- The common point `l.p + s (l.q - l.p)` of the parameters. -/
def meet (l m : cp.Line Rat) : cp.Vec2 Rat :=
  ⟨l.p.x + (l.q.x - l.p.x) * (params l m).1, l.p.y + (l.q.y - l.p.y) * (params l m).1⟩

theorem line_intersection_spec (l m : cp.Line Rat) (t : Nat) :
    ⦃fun k => ⌜k = t⌝⦄ cp.line_intersection l m
    ⦃⇓ r k => ⌜r = (if signVal (dirCross l m) = 0 then none else some (meet l m)) ∧ k ≤ t + 14⌝⦄ := by
  mvcgen [cp.line_intersection, vector_intersection_spec, op_sub_spec, op_mul_T_spec, op_add_spec,
    optionalValue_some_spec]
  all_goals (casesm* _ ∧ _; subst_vars; simp_all +zetaDelta [meet]; try omega)
  all_goals (mvcgen [optionalValue_some_spec, op_sub_spec, op_mul_T_spec, op_add_spec]
             all_goals (casesm* _ ∧ _; subst_vars; simp_all +zetaDelta [meet]; try omega))

/-- The common point lies on both lines. -/
theorem meet_on_both (l m : cp.Line Rat) (h : signVal (dirCross l m) ≠ 0) :
    meet l m = ⟨l.p.x + (params l m).1 * (l.q.x - l.p.x), l.p.y + (params l m).1 * (l.q.y - l.p.y)⟩ ∧
    meet l m = ⟨m.p.x + (params l m).2 * (m.q.x - m.p.x), m.p.y + (params l m).2 * (m.q.y - m.p.y)⟩ := by
  obtain ⟨hx, hy⟩ := params_meet l m (signVal_ne _ h)
  unfold meet
  constructor
  · congr 1 <;> ring
  · rw [← hx, ← hy]; congr 1 <;> ring

/-- `segment_intersection`: the common point when both parameters lie in `[0, 1]`. -/
def segVal (l m : cp.Line Rat) : Option (cp.Vec2 Rat) :=
  if signVal (dirCross l m) = 0 then none
  else if (params l m).1 < 0 ∨ 1 < (params l m).1 ∨ (params l m).2 < 0 ∨ 1 < (params l m).2 then none
  else some (meet l m)

theorem segment_intersection_spec (l m : cp.Line Rat) (t : Nat) :
    ⦃fun k => ⌜k = t⌝⦄ cp.segment_intersection l m ⦃⇓ r k => ⌜r = segVal l m ∧ k ≤ t + 14⌝⦄ := by
  mvcgen [cp.segment_intersection, vector_intersection_spec, op_sub_spec, op_mul_T_spec, op_add_spec,
    optionalValue_some_spec]
  all_goals (casesm* _ ∧ _; subst_vars; simp_all +zetaDelta [segVal, meet]; try omega)
  all_goals (mvcgen [optionalValue_some_spec, op_sub_spec, op_mul_T_spec, op_add_spec]
             all_goals (casesm* _ ∧ _; subst_vars; simp_all +zetaDelta [segVal, meet]; try omega))

/-- `find_point(l, x)`: the ordinate above `x` on the line through `l.p` and `l.q` (not vertical within `EPS`). -/
def lineY (l : cp.Line Rat) (x : Rat) : Rat :=
  (l.q.y - l.p.y) / (l.q.x - l.p.x) * x + (l.p.y - (l.q.y - l.p.y) / (l.q.x - l.p.x) * l.p.x)

theorem find_point_spec (l : cp.Line Rat) (x : Rat) (hv : signVal (l.p.x - l.q.x) ≠ 0) (t : Nat) :
    ⦃fun k => ⌜k = t⌝⦄ cp.find_point l x ⦃⇓ r k => ⌜r = lineY l x ∧ k = t + 2⌝⦄ := by
  mvcgen [cp.find_point, sign_spec]
  all_goals (casesm* _ ∧ _; subst_vars; simp_all +zetaDelta [lineY]; try omega)

/-- The point `(x, lineY l x)` is on the line: collinear with `l.p` and `l.q`. -/
theorem lineY_on (l : cp.Line Rat) (x : Rat) (hv : l.p.x ≠ l.q.x) :
    (lineY l x - l.p.y) * (l.q.x - l.p.x) = (x - l.p.x) * (l.q.y - l.p.y) := by
  have : l.q.x - l.p.x ≠ 0 := sub_ne_zero.2 (Ne.symm hv)
  unfold lineY
  field_simp
  ring

/-! ## Every `T`: the formulas (for integers with C++'s truncating division) -/

/-- The cross product of the two directions, in `T`. -/
def dirCrossT [Sub T] [Mul T] (l m : cp.Line T) : T :=
  (l.q.x - l.p.x) * (m.q.y - m.p.y) - (l.q.y - l.p.y) * (m.q.x - m.p.x)

/-- The parameters as the C++ code computes them, in `T`. -/
def paramsT [Sub T] [Mul T] [Neg T] [Div T] (l m : cp.Line T) : T × T :=
  let a := l.q.x - l.p.x
  let b := -(m.q.x - m.p.x)
  let c := l.q.y - l.p.y
  let d := -(m.q.y - m.p.y)
  let e := m.p.x - l.p.x
  let f := m.p.y - l.p.y
  let g := a * d - b * c
  ((d * e - b * f) / g, (a * f - c * e) / g)

theorem vector_intersection_specT [Sub T] [Mul T] [Neg T] [Div T] [Cpp.ToReal T] (l m : cp.Line T) (t : Nat) :
    ⦃fun k => ⌜k = t⌝⦄ cp.vector_intersection l m
    ⦃⇓ r k => ⌜r = (if signVal (dirCrossT l m) = 0 then none else some (paramsT l m)) ∧ k ≤ t + 7⌝⦄ := by
  mvcgen [cp.vector_intersection, op_sub_spec, cross_spec, sign_spec]
  all_goals (casesm* _ ∧ _; subst_vars; simp_all +zetaDelta [dirCrossT, paramsT]; try omega)

/-- `line_intersection` for every `T`: `l.p + (l.q - l.p) s` at the computed parameter. -/
def meetT [Add T] [Sub T] [Mul T] [Neg T] [Div T] (l m : cp.Line T) : cp.Vec2 T :=
  ⟨l.p.x + (l.q.x - l.p.x) * (paramsT l m).1, l.p.y + (l.q.y - l.p.y) * (paramsT l m).1⟩

theorem line_intersection_specT [Add T] [Sub T] [Mul T] [Neg T] [Div T] [Cpp.ToReal T] (l m : cp.Line T) (t : Nat) :
    ⦃fun k => ⌜k = t⌝⦄ cp.line_intersection l m
    ⦃⇓ r k => ⌜r = (if signVal (dirCrossT l m) = 0 then none else some (meetT l m)) ∧ k ≤ t + 14⌝⦄ := by
  mvcgen [cp.line_intersection, vector_intersection_specT, op_sub_spec, op_mul_T_spec, op_add_spec,
    optionalValue_some_spec]
  all_goals (casesm* _ ∧ _; subst_vars; simp_all +zetaDelta [meetT]; try omega)
  all_goals (mvcgen [optionalValue_some_spec, op_sub_spec, op_mul_T_spec, op_add_spec]
             all_goals (casesm* _ ∧ _; subst_vars; simp_all +zetaDelta [meetT]; try omega))

def segValT [Zero T] [One T] [Add T] [Sub T] [Mul T] [Neg T] [Div T] [LT T] [DecidableLT T] [Cpp.ToReal T]
    (l m : cp.Line T) : Option (cp.Vec2 T) :=
  if signVal (dirCrossT l m) = 0 then none
  else if (paramsT l m).1 < 0 ∨ 1 < (paramsT l m).1 ∨ (paramsT l m).2 < 0 ∨ 1 < (paramsT l m).2 then none
  else some (meetT l m)

theorem segment_intersection_specT [Zero T] [One T] [Add T] [Sub T] [Mul T] [Neg T] [Div T] [LT T] [DecidableLT T]
    [Cpp.ToReal T] (l m : cp.Line T) (t : Nat) :
    ⦃fun k => ⌜k = t⌝⦄ cp.segment_intersection l m ⦃⇓ r k => ⌜r = segValT l m ∧ k ≤ t + 14⌝⦄ := by
  mvcgen [cp.segment_intersection, vector_intersection_specT, op_sub_spec, op_mul_T_spec, op_add_spec,
    optionalValue_some_spec]
  all_goals (casesm* _ ∧ _; subst_vars; simp_all +zetaDelta [segValT, meetT]; try omega)
  all_goals (mvcgen [optionalValue_some_spec, op_sub_spec, op_mul_T_spec, op_add_spec]
             all_goals (casesm* _ ∧ _; subst_vars; simp_all +zetaDelta [segValT, meetT]; try omega))

def lineYT [Add T] [Sub T] [Mul T] [Div T] (l : cp.Line T) (x : T) : T :=
  (l.q.y - l.p.y) / (l.q.x - l.p.x) * x + (l.p.y - (l.q.y - l.p.y) / (l.q.x - l.p.x) * l.p.x)

theorem find_point_specT [Add T] [Sub T] [Mul T] [Div T] [Cpp.ToReal T] (l : cp.Line T) (x : T)
    (hv : signVal (l.p.x - l.q.x) ≠ 0) (t : Nat) :
    ⦃fun k => ⌜k = t⌝⦄ cp.find_point l x ⦃⇓ r k => ⌜r = lineYT l x ∧ k = t + 2⌝⦄ := by
  mvcgen [cp.find_point, sign_spec]
  all_goals (casesm* _ ∧ _; subst_vars; simp_all +zetaDelta [lineYT]; try omega)

end Proofs.Cpp.Line
