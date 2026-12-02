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

end Proofs.Cpp.MappingLibrary3
