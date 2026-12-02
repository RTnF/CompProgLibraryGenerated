import Proofs.Cpp.Gen.Point
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # `Point<T>`: the point for sorting by argument (library/geometry/point.hpp)

Every member computes the stated value for every `T` in a constant number of ticks. The quadrant is `0` for
`x < 0, y < 0`, `1` for `x ≥ 0, y < 0`, `2` for `x ≥ 0, y ≥ 0` (with the origin) and `3` for `x < 0, y ≥ 0`, so that
increasing quadrants follow the argument in `(-π, π]` (the origin with argument 0). On `long long` (`Int`) points whose
quadrant field is the quadrant of their coordinates (the constructors and setters keep it so), `operator<` is a strict
total order: by quadrant, then counterclockwise (`cross > 0`), then the lexicographic order of the coordinates for
points on one ray. -/

open Std.Do Proofs.Cpp Proofs.Cpp.Gen

namespace Proofs.Cpp.Point

variable {T : Type}

/-- The quadrant `setQuadrant` stores. -/
def quadVal [Zero T] [LT T] [DecidableLT T] (x y : T) : Int :=
  (if y < 0 then 0 else 2) + (if (decide (x < 0)) != (decide (y < 0)) then 1 else 0)

theorem quad_formula (xm ym : Bool) :
    Cpp.shl (if (!(decide ((if ym then (1 : Int) else 0) ≠ 0))) then (1 : Int) else 0) 1 +
      Cpp.lxor (if xm then (1 : Int) else 0) (if ym then (1 : Int) else 0) =
    (if ym then 0 else 2) + (if xm != ym then 1 else 0) := by
  cases xm <;> cases ym <;> decide

theorem setQuadrant_spec [Zero T] [LT T] [DecidableLT T] (p : cp.Point T) (t : Nat) :
    ⦃fun k => ⌜k = t⌝⦄ cp.Point.setQuadrant p ⦃⇓ r k => ⌜r = ⟨p.x, p.y, quadVal p.x p.y⟩ ∧ k = t + 1⌝⦄ := by
  mvcgen [cp.Point.setQuadrant]
  rename_i h
  refine ⟨?_, by omega⟩
  simp +zetaDelta only [quadVal]
  rw [quad_formula]
  simp

theorem init_0_spec [Zero T] [LT T] [DecidableLT T] (t : Nat) :
    ⦃fun k => ⌜k = t⌝⦄ cp.Point.init_0 (T := T) ⦃⇓ r k => ⌜r = ⟨0, 0, quadVal (0 : T) 0⟩ ∧ k = t + 2⌝⦄ := by
  mvcgen [cp.Point.init_0, setQuadrant_spec]
  all_goals (rename_i h; obtain ⟨rfl, _⟩ := h; simp +zetaDelta; omega)

theorem init_spec [Zero T] [LT T] [DecidableLT T] (x y : T) (t : Nat) :
    ⦃fun k => ⌜k = t⌝⦄ cp.Point.init_T_T x y ⦃⇓ r k => ⌜r = ⟨x, y, quadVal x y⟩ ∧ k = t + 2⌝⦄ := by
  mvcgen [cp.Point.init_T_T, setQuadrant_spec]
  all_goals (rename_i h; obtain ⟨rfl, _⟩ := h; simp +zetaDelta; omega)

theorem setX_spec [Zero T] [LT T] [DecidableLT T] (p : cp.Point T) (x : T) (t : Nat) :
    ⦃fun k => ⌜k = t⌝⦄ cp.Point.setX p x ⦃⇓ r k => ⌜r = ⟨x, p.y, quadVal x p.y⟩ ∧ k = t + 2⌝⦄ := by
  mvcgen [cp.Point.setX, setQuadrant_spec]
  all_goals (rename_i h; obtain ⟨rfl, _⟩ := h; simp +zetaDelta; omega)

theorem setY_spec [Zero T] [LT T] [DecidableLT T] (p : cp.Point T) (y : T) (t : Nat) :
    ⦃fun k => ⌜k = t⌝⦄ cp.Point.setY p y ⦃⇓ r k => ⌜r = ⟨p.x, y, quadVal p.x y⟩ ∧ k = t + 2⌝⦄ := by
  mvcgen [cp.Point.setY, setQuadrant_spec]
  all_goals (rename_i h; obtain ⟨rfl, _⟩ := h; simp +zetaDelta; omega)

theorem point3_init_spec (x y z : T) (t : Nat) :
    ⦃fun k => ⌜k = t⌝⦄ cp.Point3.init x y z ⦃⇓ r k => ⌜r = ⟨x, y, z⟩ ∧ k = t + 1⌝⦄ := by
  mvcgen [cp.Point3.init]
  simp_all

/-- `a < b` as the C++ code computes it. -/
def ptLt [Zero T] [Sub T] [Mul T] [LT T] [DecidableLT T] [DecidableEq T] (a b : cp.Point T) : Bool :=
  if a.quadrant ≠ b.quadrant then decide (a.quadrant < b.quadrant)
  else if a.x * b.y - b.x * a.y ≠ 0 then decide (a.x * b.y - b.x * a.y > 0)
  else if a.x ≠ b.x then decide (a.x < b.x) else decide (a.y < b.y)

theorem op_lt_spec [Zero T] [Sub T] [Mul T] [LT T] [DecidableLT T] [DecidableEq T] (a b : cp.Point T) (t : Nat) :
    ⦃fun k => ⌜k = t⌝⦄ cp.op_lt_Point_Point a b ⦃⇓ r k => ⌜r = ptLt a b ∧ k = t + 1⌝⦄ := by
  mvcgen [cp.op_lt_Point_Point]
  all_goals (refine ⟨?_, by omega⟩; unfold ptLt; (try simp +zetaDelta only at *); simp_all)

/-! ## `long long` points: a strict total order -/

/-- The quadrant field is the quadrant of the coordinates (every constructor and setter keeps this). -/
def WF (a : cp.Point Int) : Prop := a.quadrant = quadVal a.x a.y

/-- The cross product `a.x b.y - b.x a.y`. -/
def cr (a b : cp.Point Int) : Int := a.x * b.y - b.x * a.y

/-- The coefficients of a linear functional positive on quadrant `q`. -/
def coef (q : Int) : Int × Int :=
  if q = 0 then (-1, -1) else if q = 1 then (1, -1) else if q = 2 then (1, 1) else (-1, 1)

def fq (q : Int) (a : cp.Point Int) : Int := (coef q).1 * a.x + (coef q).2 * a.y

theorem quadVal_cases (x y : Int) :
    (x < 0 ∧ y < 0 ∧ quadVal x y = 0) ∨ (0 ≤ x ∧ y < 0 ∧ quadVal x y = 1) ∨
      (0 ≤ x ∧ 0 ≤ y ∧ quadVal x y = 2) ∨ (x < 0 ∧ 0 ≤ y ∧ quadVal x y = 3) := by
  unfold quadVal
  by_cases hx : x < 0 <;> by_cases hy : y < 0 <;> simp [hx, hy] <;> omega

/-- On a point of quadrant `q` the functional is positive, except at the origin (quadrant 2) where it is 0. -/
theorem fq_pos (a : cp.Point Int) (ha : WF a) : 0 ≤ fq a.quadrant a ∧ (fq a.quadrant a = 0 → a.x = 0 ∧ a.y = 0) := by
  unfold WF at ha; rw [ha]
  rcases quadVal_cases a.x a.y with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
    simp only [h3, fq, coef] <;> norm_num <;> omega

/-- The origin is the only point of quadrant 2 with `x = 0, y = 0`; it has quadrant 2. -/
theorem origin_quad (a : cp.Point Int) (ha : WF a) (h : a.x = 0 ∧ a.y = 0) : a.quadrant = 2 := by
  unfold WF quadVal at ha; rw [ha, h.1, h.2]; decide

/-- Points of quadrant 2 are lexicographically at least the origin; in the other quadrants they are not 0. -/
theorem quad_signs (a : cp.Point Int) (ha : WF a) :
    (a.quadrant = 2 → 0 ≤ a.x ∧ 0 ≤ a.y) ∧ (a.quadrant ≠ 2 → ¬ (a.x = 0 ∧ a.y = 0)) := by
  unfold WF at ha; rw [ha]
  rcases quadVal_cases a.x a.y with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
    rw [h3] <;> omega

/-- Plücker's identity with the functional of one quadrant. -/
theorem plucker (q : Int) (a b c : cp.Point Int) : fq q b * cr a c = cr a b * fq q c + cr b c * fq q a := by
  unfold cr fq; ring

theorem cr_anti (a b : cp.Point Int) : cr b a = -cr a b := by unfold cr; ring

theorem cr_self (a : cp.Point Int) : cr a a = 0 := by unfold cr; ring

/-- `operator<` on `long long` points, in terms of `cr`. -/
theorem ptLt_int (a b : cp.Point Int) :
    ptLt a b = (if a.quadrant ≠ b.quadrant then decide (a.quadrant < b.quadrant)
      else if cr a b ≠ 0 then decide (0 < cr a b)
      else if a.x ≠ b.x then decide (a.x < b.x) else decide (a.y < b.y)) := by
  unfold ptLt cr; rfl

def lexLt (a b : cp.Point Int) : Prop := a.x < b.x ∨ (a.x = b.x ∧ a.y < b.y)

theorem ptLt_iff (a b : cp.Point Int) :
    ptLt a b = true ↔ (a.quadrant < b.quadrant ∨ (a.quadrant = b.quadrant ∧
      (0 < cr a b ∨ (cr a b = 0 ∧ lexLt a b)))) := by
  rw [ptLt_int]; unfold lexLt
  by_cases h1 : a.quadrant = b.quadrant <;> by_cases h2 : cr a b = 0 <;> by_cases h3 : a.x = b.x <;>
    simp [h1, h2, h3] <;> omega

theorem ptLt_irrefl (a : cp.Point Int) : ptLt a a = false := by
  have := (ptLt_iff a a).not
  unfold lexLt at this; simp [cr_self] at this; simpa using this

/-- Two points of one quadrant with `cr a b = 0` lie on one ray from the origin (or one is the origin): their
functional values and cross products with every third point are proportional. -/
theorem same_quadrant_trans (a b c : cp.Point Int) (ha : WF a) (hb : WF b) (hc : WF c)
    (hab : a.quadrant = b.quadrant) (hbc : b.quadrant = c.quadrant)
    (h1 : 0 < cr a b ∨ (cr a b = 0 ∧ lexLt a b)) (h2 : 0 < cr b c ∨ (cr b c = 0 ∧ lexLt b c)) :
    0 < cr a c ∨ (cr a c = 0 ∧ lexLt a c) := by
  have hp := plucker a.quadrant a b c
  obtain ⟨fa0, fa⟩ := fq_pos a ha
  obtain ⟨fb0, fb⟩ := fq_pos b hb
  obtain ⟨fc0, fc⟩ := fq_pos c hc
  rw [hab] at fa0 fa hp; rw [← hbc] at fc0 fc
  have sa := quad_signs a ha; have sb := quad_signs b hb; have sc := quad_signs c hc
  -- a nonzero b: fq b > 0
  rcases h1 with h1 | ⟨h1, l1⟩ <;> rcases h2 with h2 | ⟨h2, l2⟩
  · -- both counterclockwise: b and c are not the origin
    have hb0 : 0 < fq b.quadrant b := by
      rcases lt_or_eq_of_le fb0 with h | h; exact h
      obtain ⟨e1, e2⟩ := fb h.symm; unfold cr at h1; rw [e1, e2] at h1; simp at h1
    have hc0 : 0 < fq b.quadrant c := by
      rcases lt_or_eq_of_le fc0 with h | h; exact h
      obtain ⟨e1, e2⟩ := fc h.symm; unfold cr at h2; rw [e1, e2] at h2; simp at h2
    left
    have : 0 < fq b.quadrant b * cr a c := by rw [hp]; nlinarith
    exact pos_of_mul_pos_right this (le_of_lt hb0) |> fun h => by
      rcases lt_trichotomy (cr a c) 0 with h' | h' | h'
      · nlinarith
      · rw [h'] at this; simp at this
      · exact h'
  · -- counterclockwise, then on one ray: b is not the origin
    have hb0 : 0 < fq b.quadrant b := by
      rcases lt_or_eq_of_le fb0 with h | h; exact h
      obtain ⟨e1, e2⟩ := fb h.symm; unfold cr at h1; rw [e1, e2] at h1; simp at h1
    by_cases hc0 : fq b.quadrant c = 0
    · -- c is the origin: lexLt b c is impossible in quadrant 2
      obtain ⟨e1, e2⟩ := fc hc0
      have hq := origin_quad c hc ⟨e1, e2⟩
      have := (sb.1 (by rw [hbc]; exact hq)); unfold lexLt at l2; rw [e1, e2] at l2; omega
    · have hc0' : 0 < fq b.quadrant c := lt_of_le_of_ne fc0 (Ne.symm hc0)
      left
      have : 0 < fq b.quadrant b * cr a c := by rw [hp, h2]; nlinarith
      rcases lt_trichotomy (cr a c) 0 with h' | h' | h'
      · nlinarith
      · rw [h'] at this; simp at this
      · exact h'
  · -- on one ray, then counterclockwise
    have hb0 : 0 < fq b.quadrant b := by
      rcases lt_or_eq_of_le fb0 with h | h; exact h
      obtain ⟨e1, e2⟩ := fb h.symm; unfold cr at h2; rw [e1, e2] at h2; simp at h2
    by_cases ha0 : fq b.quadrant a = 0
    · -- a is the origin: cr a c = 0 and the origin is lexicographically first in quadrant 2
      obtain ⟨e1, e2⟩ := fa ha0
      have hq := origin_quad a ha ⟨e1, e2⟩
      have hcq : c.quadrant = 2 := by rw [← hbc, ← hab]; exact hq
      have := sc.1 hcq
      have hc0 : ¬ (c.x = 0 ∧ c.y = 0) := by
        intro e; unfold cr at h2; rw [e.1, e.2] at h2; simp at h2
      right; unfold cr lexLt; rw [e1, e2]; constructor; ring; omega
    · have ha0' : 0 < fq b.quadrant a := lt_of_le_of_ne fa0 (Ne.symm ha0)
      left
      have : 0 < fq b.quadrant b * cr a c := by rw [hp, h1]; nlinarith
      rcases lt_trichotomy (cr a c) 0 with h' | h' | h'
      · nlinarith
      · rw [h'] at this; simp at this
      · exact h'
  · -- all on one ray
    right
    refine ⟨?_, ?_⟩
    · by_cases hb0 : fq b.quadrant b = 0
      · -- b is the origin: lexLt a b is impossible
        obtain ⟨e1, e2⟩ := fb hb0
        have hq := origin_quad b hb ⟨e1, e2⟩
        have := sa.1 (by rw [hab]; exact hq); unfold lexLt at l1; rw [e1, e2] at l1; omega
      · have hb0' : 0 < fq b.quadrant b := lt_of_le_of_ne fb0 (Ne.symm hb0)
        rw [h1, h2] at hp; simp at hp
        rcases hp with h | h; omega; exact h
    · unfold lexLt at *; omega

theorem ptLt_trans (a b c : cp.Point Int) (ha : WF a) (hb : WF b) (hc : WF c)
    (h1 : ptLt a b = true) (h2 : ptLt b c = true) : ptLt a c = true := by
  rw [ptLt_iff] at *
  rcases h1 with h1 | ⟨e1, h1⟩ <;> rcases h2 with h2 | ⟨e2, h2⟩
  · left; omega
  · left; omega
  · left; omega
  · right; exact ⟨e1.trans e2, same_quadrant_trans a b c ha hb hc e1 e2 h1 h2⟩

theorem ptLt_total (a b : cp.Point Int) (hne : a.x ≠ b.x ∨ a.y ≠ b.y) : ptLt a b = true ∨ ptLt b a = true := by
  rw [ptLt_iff, ptLt_iff, show cr b a = -cr a b from cr_anti a b]
  unfold lexLt
  rcases lt_trichotomy a.quadrant b.quadrant with h | h | h
  · left; left; exact h
  · rcases lt_trichotomy (cr a b) 0 with g | g | g
    · right; right; exact ⟨h.symm, Or.inl (by omega)⟩
    · rcases lt_trichotomy a.x b.x with k | k | k
      · left; right; exact ⟨h, Or.inr ⟨g, Or.inl k⟩⟩
      · rcases lt_trichotomy a.y b.y with l | l | l
        · left; right; exact ⟨h, Or.inr ⟨g, Or.inr ⟨k, l⟩⟩⟩
        · omega
        · right; right; exact ⟨h.symm, Or.inr ⟨by omega, Or.inr ⟨k.symm, l⟩⟩⟩
      · right; right; exact ⟨h.symm, Or.inr ⟨by omega, Or.inl k⟩⟩
    · left; right; exact ⟨h, Or.inl g⟩
  · right; left; exact h

theorem ptLt_asymm (a b : cp.Point Int) (ha : WF a) (hb : WF b) (h : ptLt a b = true) : ptLt b a = false := by
  cases h' : ptLt b a
  · rfl
  · have := ptLt_trans a b a ha hb ha h h'; rw [ptLt_irrefl] at this; exact absurd this (by simp)

/-- Every constructor and setter produces a well-formed point. -/
theorem wf_mk (x y : Int) : WF ⟨x, y, quadVal x y⟩ := rfl

end Proofs.Cpp.Point
