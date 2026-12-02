import Proofs.Cpp.Lib.LongDouble
import Proofs.Cpp.Gen.GroupLibrary3
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # `cp::library3::GroupSum`, `GroupAffine` (library/algebraic_structure/group_library3.hpp)

Every member computes the stated value for every `T` in a constant number of ticks. With `T` a commutative ring
(`long long` as `Int`) `GroupSum` is a group; with `T` a field (`double` as exact rationals, without its rounding
error) `GroupAffine` is a group on the maps with `a ≠ 0`. -/

open Std.Do Proofs.Cpp Proofs.Cpp.Gen.library3

namespace Proofs.Cpp.GroupLibrary3

variable {T : Type}

theorem sum_init_spec (x : T) (t : Nat) :
    ⦃fun k => ⌜k = t⌝⦄ cp.GroupSum.init_T x ⦃⇓ r k => ⌜r = ⟨x⟩ ∧ k = t + 1⌝⦄ := by
  mvcgen [cp.GroupSum.init_T]; simp_all

theorem sum_e_spec [Zero T] (t : Nat) :
    ⦃fun k => ⌜k = t⌝⦄ cp.GroupSum.e (T := T) ⦃⇓ r k => ⌜r = ⟨0⟩ ∧ k = t + 2⌝⦄ := by
  mvcgen [cp.GroupSum.e, sum_init_spec]; all_goals simp_all

theorem sum_init_default_spec [Zero T] (t : Nat) :
    ⦃fun k => ⌜k = t⌝⦄ cp.GroupSum.init_0 (T := T) ⦃⇓ r k => ⌜r = ⟨0⟩ ∧ k = t + 3⌝⦄ := by
  mvcgen [cp.GroupSum.init_0, sum_e_spec]
  all_goals (rename_i h; obtain ⟨rfl, _⟩ := h; simp +zetaDelta; omega)

theorem sum_op_spec [Add T] (a b : cp.GroupSum T) (t : Nat) :
    ⦃fun k => ⌜k = t⌝⦄ cp.op_GroupSum_GroupSum a b ⦃⇓ r k => ⌜r = ⟨a.x + b.x⟩ ∧ k = t + 2⌝⦄ := by
  mvcgen [cp.op_GroupSum_GroupSum, sum_init_spec]; all_goals simp_all

theorem sum_inv_spec [Zero T] [Sub T] (a : cp.GroupSum T) (t : Nat) :
    ⦃fun k => ⌜k = t⌝⦄ cp.GroupSum.inv a ⦃⇓ r k => ⌜r = ⟨0 - a.x⟩ ∧ k = t + 4⌝⦄ := by
  mvcgen [cp.GroupSum.inv, sum_e_spec, sum_init_spec]
  all_goals (try (rename_i h; obtain ⟨rfl, _⟩ := h)); all_goals (simp_all +zetaDelta; try omega)

/-- `GroupSum` on a commutative ring: associative, `e` is the identity, `inv` the inverse. -/
theorem sum_group [CommRing T] (a b c : T) :
    (a + b) + c = a + (b + c) ∧ (0 : T) + a = a ∧ a + 0 = a ∧ a + (0 - a) = 0 ∧ (0 - a) + a = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem affine_init_spec (a b : T) (t : Nat) :
    ⦃fun k => ⌜k = t⌝⦄ cp.GroupAffine.init_T_T a b ⦃⇓ r k => ⌜r = ⟨a, b⟩ ∧ k = t + 1⌝⦄ := by
  mvcgen [cp.GroupAffine.init_T_T]; simp_all

theorem affine_e_spec [Zero T] [One T] (t : Nat) :
    ⦃fun k => ⌜k = t⌝⦄ cp.GroupAffine.e (T := T) ⦃⇓ r k => ⌜r = ⟨1, 0⟩ ∧ k = t + 2⌝⦄ := by
  mvcgen [cp.GroupAffine.e, affine_init_spec]; all_goals simp_all

theorem affine_init_default_spec [Zero T] [One T] (t : Nat) :
    ⦃fun k => ⌜k = t⌝⦄ cp.GroupAffine.init_0 (T := T) ⦃⇓ r k => ⌜r = ⟨1, 0⟩ ∧ k = t + 3⌝⦄ := by
  mvcgen [cp.GroupAffine.init_0, affine_e_spec]
  all_goals (rename_i h; obtain ⟨rfl, _⟩ := h; simp +zetaDelta; omega)

theorem affine_op_spec [Add T] [Mul T] (p q : cp.GroupAffine T) (t : Nat) :
    ⦃fun k => ⌜k = t⌝⦄ cp.op_GroupAffine_GroupAffine p q
    ⦃⇓ r k => ⌜r = ⟨p.a * q.a, p.b * q.a + q.b⟩ ∧ k = t + 2⌝⦄ := by
  mvcgen [cp.op_GroupAffine_GroupAffine, affine_init_spec]; all_goals simp_all

theorem affine_inv_spec [One T] [Neg T] [Div T] (p : cp.GroupAffine T) (t : Nat) :
    ⦃fun k => ⌜k = t⌝⦄ cp.GroupAffine.inv p ⦃⇓ r k => ⌜r = ⟨1 / p.a, -p.b / p.a⟩ ∧ k = t + 2⌝⦄ := by
  mvcgen [cp.GroupAffine.inv, affine_init_spec]; all_goals simp_all

/-- The composition `op(p, q)` (first `p`, then `q`) of affine maps `x ↦ a x + b`. -/
def opA [Add T] [Mul T] (p q : T × T) : T × T := (p.1 * q.1, p.2 * q.1 + q.2)

def invA [One T] [Neg T] [Div T] (p : T × T) : T × T := (1 / p.1, -p.2 / p.1)

/-- `GroupAffine` on a field: `op` composes the maps, is associative with identity `e = (1, 0)`, and `inv` is the
inverse of a map with `a ≠ 0`. -/
theorem affine_group [_root_.Field T] (p q r : T × T) (x : T) (hp : p.1 ≠ 0) :
    (opA p q).1 * x + (opA p q).2 = q.1 * (p.1 * x + p.2) + q.2 ∧
    opA (opA p q) r = opA p (opA q r) ∧ opA (1, 0) p = p ∧ opA p (1, 0) = p ∧
    opA p (invA p) = (1, 0) ∧ opA (invA p) p = (1, 0) := by
  obtain ⟨a, b⟩ := p
  simp only at hp
  obtain ⟨c, d⟩ := q
  obtain ⟨e, f⟩ := r
  simp only [opA, invA, Prod.mk.injEq]
  refine ⟨by ring, ⟨by ring, by ring⟩, ⟨by ring, by ring⟩, ⟨by ring, by ring⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    field_simp <;> ring

/-! ## Floating types (`Flt p`: `float` 24, `double` 53, `long double` 64 bits; finite values)

The theorems above hold for `T = Flt p`, whose `+ - * /` round to `p` significant bits. Each operation is within a
relative `2^-p` of the exact one; `inv` of `GroupSum` is `e().x - x`, the rounded `0 - x`. -/

theorem sum_op_float {p : Nat} (hp : 1 ≤ p) (x y : Flt p) : Approx (x + y).v (x.v + y.v) (uP p * |x.v + y.v|) :=
  Flt.add_err hp x y

theorem sum_inv_float {p : Nat} (hp : 1 ≤ p) (x : Flt p) : Approx ((0 : Flt p) - x).v (0 - x.v) (uP p * |0 - x.v|) := by
  simpa using Flt.sub_err hp 0 x

theorem affine_op_float {p : Nat} (hp : 1 ≤ p) (pa pb qa qb : Flt p) :
    Approx (pa * qa).v (pa.v * qa.v) (uP p * |pa.v * qa.v|) ∧
    Approx (pb * qa + qb).v (pb.v * qa.v + qb.v)
      (uP p * |pb.v * qa.v| + 0 + uP p * (|pb.v * qa.v + qb.v| + (uP p * |pb.v * qa.v| + 0))) :=
  ⟨Flt.mul_err hp pa qa, Flt.add_ap hp (Flt.mul_err hp pb qa) (Approx.exact qb.v)⟩

theorem affine_inv_float {p : Nat} (hp : 1 ≤ p) (a b : Flt p) (ha : a.v ≠ 0) :
    Approx ((1 : Flt p) / a).v (1 / a.v) (uP p * |1 / a.v|) ∧ Approx (-b / a).v (-b.v / a.v) (uP p * |-b.v / a.v|) :=
  ⟨by simpa using Flt.div_err hp 1 a ha, by simpa using Flt.div_err hp (-b) a ha⟩

end Proofs.Cpp.GroupLibrary3
