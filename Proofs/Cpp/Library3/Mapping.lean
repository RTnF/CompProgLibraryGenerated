import Proofs.Cpp.Lib.LongDouble
import Proofs.Cpp.Gen.MappingLibrary3
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # `cp::library3::Affine` (library/algebraic_structure/mapping_library3.hpp)

Every member computes the stated value for every `T` (and `U` for `apply`: C++'s `a * x + b` with the instance's
operators, converted to `U`) in a constant number of ticks. With `T = U` a commutative ring the maps form a monoid
under `compose` (first `p`, then `q`) with identity `ide`, and `apply (compose p q) x = apply q (apply p x)`; with `T`
a field, `inv` is the inverse of a map with `a ≠ 0`. -/

open Std.Do Proofs.Cpp Proofs.Cpp.Gen.library3

namespace Proofs.Cpp.MappingLibrary3

variable {T : Type}

theorem init_spec (a b : T) (t : Nat) :
    ⦃fun k => ⌜k = t⌝⦄ cp.Affine.init_T_T a b ⦃⇓ r k => ⌜r = ⟨a, b⟩ ∧ k = t + 1⌝⦄ := by
  mvcgen [cp.Affine.init_T_T]; simp_all

theorem ide_spec [Zero T] [One T] (t : Nat) :
    ⦃fun k => ⌜k = t⌝⦄ cp.Affine.ide (T := T) ⦃⇓ r k => ⌜r = ⟨1, 0⟩ ∧ k = t + 2⌝⦄ := by
  mvcgen [cp.Affine.ide, init_spec]; all_goals simp_all

theorem init_default_spec [Zero T] [One T] (t : Nat) :
    ⦃fun k => ⌜k = t⌝⦄ cp.Affine.init_0 (T := T) ⦃⇓ r k => ⌜r = ⟨1, 0⟩ ∧ k = t + 3⌝⦄ := by
  mvcgen [cp.Affine.init_0, ide_spec]
  all_goals (rename_i h; obtain ⟨rfl, _⟩ := h; simp +zetaDelta; omega)

theorem compose_spec [Add T] [Mul T] (p q : cp.Affine T) (t : Nat) :
    ⦃fun k => ⌜k = t⌝⦄ cp.compose p q ⦃⇓ r k => ⌜r = ⟨p.a * q.a, p.b * q.a + q.b⟩ ∧ k = t + 2⌝⦄ := by
  mvcgen [cp.compose, init_spec]; all_goals simp_all

theorem inv_spec [One T] [Neg T] [Div T] (p : cp.Affine T) (t : Nat) :
    ⦃fun k => ⌜k = t⌝⦄ cp.Affine.inv p ⦃⇓ r k => ⌜r = ⟨1 / p.a, -p.b / p.a⟩ ∧ k = t + 2⌝⦄ := by
  mvcgen [cp.Affine.inv, init_spec]; all_goals simp_all

theorem apply_spec {U : Type} [Cpp.MulResult T U] [Cpp.AddResult (Cpp.MulResult.Value (Left := T) (Right := U)) T]
    [Cpp.Conv (Cpp.AddResult.Value (Left := (Cpp.MulResult.Value (Left := T) (Right := U))) (Right := T)) U]
    (p : cp.Affine T) (x : U) (t : Nat) :
    ⦃fun k => ⌜k = t⌝⦄ cp.Affine.apply p x
    ⦃⇓ r k => ⌜r = Cpp.Conv.conv (Cpp.AddResult.add (Cpp.MulResult.mul p.a x) p.b) ∧ k = t + 1⌝⦄ := by
  mvcgen [cp.Affine.apply]; exact ⟨rfl, by omega⟩

/-- C++'s `a * x + b` with `T = U` an arithmetic type: the ring operations. -/
@[instance_reducible] def ringMul (T : Type) [CommRing T] : Cpp.MulResult T T where
  Value := T
  mul := (· * ·)

@[instance_reducible] def ringAdd (T : Type) [CommRing T] : Cpp.AddResult (@Cpp.MulResult.Value T T (ringMul T)) T where
  Value := T
  add := (· + ·)

theorem apply_ring [CommRing T] (p : cp.Affine T) (x : T) (t : Nat) :
    ⦃fun k => ⌜k = t⌝⦄ @cp.Affine.apply T T (ringMul T) (ringAdd T) (inferInstanceAs (Cpp.Conv T T)) p x
    ⦃⇓ r k => ⌜r = p.a * x + p.b ∧ k = t + 1⌝⦄ := by
  mvcgen [cp.Affine.apply]
  exact ⟨rfl, by omega⟩

/-- The maps on a commutative ring: `compose` is the composition (first `p`), associative, with identity `ide`; on a
field `inv` is the inverse of a map with `a ≠ 0`. -/
theorem affine_laws [_root_.Field T] (a b c d e f x : T) (ha : a ≠ 0) :
    (a * c) * x + (b * c + d) = c * (a * x + b) + d ∧
    ((a * c) * e, (b * c + d) * e + f) = (a * (c * e), b * (c * e) + (d * e + f)) ∧
    ((1 : T) * a, 0 * a + b) = (a, b) ∧ (a * 1, b * 1 + 0) = (a, b) ∧
    (a * (1 / a), b * (1 / a) + -b / a) = (1, 0) ∧ ((1 / a) * a, (-b / a) * a + b) = (1, 0) := by
  simp only [Prod.mk.injEq]
  refine ⟨by ring, ⟨by ring, by ring⟩, ⟨by ring, by ring⟩, ⟨by ring, by ring⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    field_simp <;> ring

/-! ## Floating types (`Flt p`) -/

/-- `apply(x) = a x + b` with `T = U = Flt p` (the instances of C++'s arithmetic on one floating type): two
roundings. -/
@[instance_reducible] def fltMul (p : Nat) : Cpp.MulResult (Flt p) (Flt p) where
  Value := Flt p
  mul := (· * ·)

@[instance_reducible] def fltAdd (p : Nat) : Cpp.AddResult (@Cpp.MulResult.Value (Flt p) (Flt p) (fltMul p)) (Flt p) where
  Value := Flt p
  add a b := (show Flt p from a) + b

theorem apply_float {p : Nat} (hp : 1 ≤ p) (f : cp.Affine (Flt p)) (x : Flt p) (t : Nat) :
    ⦃fun k => ⌜k = t⌝⦄ @cp.Affine.apply (Flt p) (Flt p) (fltMul p) (fltAdd p) (inferInstanceAs (Cpp.Conv (Flt p) (Flt p))) f x
    ⦃⇓ r k => ⌜Approx r.v (f.a.v * x.v + f.b.v)
        (uP p * |f.a.v * x.v| + 0 + uP p * (|f.a.v * x.v + f.b.v| + (uP p * |f.a.v * x.v| + 0))) ∧ k = t + 1⌝⦄ := by
  mvcgen [cp.Affine.apply]
  rename_i h
  refine ⟨?_, by omega⟩
  exact Flt.add_ap hp (Flt.mul_err hp f.a x) (Approx.exact f.b.v)

theorem compose_float {p : Nat} (hp : 1 ≤ p) (pa pb qa qb : Flt p) :
    Approx (pa * qa).v (pa.v * qa.v) (uP p * |pa.v * qa.v|) ∧
    Approx (pb * qa + qb).v (pb.v * qa.v + qb.v)
      (uP p * |pb.v * qa.v| + 0 + uP p * (|pb.v * qa.v + qb.v| + (uP p * |pb.v * qa.v| + 0))) :=
  ⟨Flt.mul_err hp pa qa, Flt.add_ap hp (Flt.mul_err hp pb qa) (Approx.exact qb.v)⟩

end Proofs.Cpp.MappingLibrary3
