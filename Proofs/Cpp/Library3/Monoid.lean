import Proofs.Cpp.Lib.LongDouble
import Proofs.Cpp.Gen.MonoidLibrary3
import Mathlib.Tactic.Ring

/-! # `cp::library3::MonoidMul` (library/algebraic_structure/monoid_library3.hpp)

Every member computes the stated value for every `T` in a constant number of ticks; with `T` a commutative ring
(`long long` as `Int`) `op` is associative with identity `e`. -/

open Std.Do Proofs.Cpp Proofs.Cpp.Gen.library3

namespace Proofs.Cpp.MonoidLibrary3

variable {T : Type}

theorem init_spec (x : T) (t : Nat) :
    ⦃fun k => ⌜k = t⌝⦄ cp.MonoidMul.init_T x ⦃⇓ r k => ⌜r = ⟨x⟩ ∧ k = t + 1⌝⦄ := by
  mvcgen [cp.MonoidMul.init_T]; simp_all

theorem e_spec [One T] (t : Nat) :
    ⦃fun k => ⌜k = t⌝⦄ cp.MonoidMul.e (T := T) ⦃⇓ r k => ⌜r = ⟨1⟩ ∧ k = t + 2⌝⦄ := by
  mvcgen [cp.MonoidMul.e, init_spec]; all_goals simp_all

theorem init_default_spec [One T] (t : Nat) :
    ⦃fun k => ⌜k = t⌝⦄ cp.MonoidMul.init_0 (T := T) ⦃⇓ r k => ⌜r = ⟨1⟩ ∧ k = t + 3⌝⦄ := by
  mvcgen [cp.MonoidMul.init_0, e_spec]
  all_goals (rename_i h; obtain ⟨rfl, _⟩ := h; simp +zetaDelta; omega)

theorem op_spec [Mul T] (a b : cp.MonoidMul T) (t : Nat) :
    ⦃fun k => ⌜k = t⌝⦄ cp.op a b ⦃⇓ r k => ⌜r = ⟨a.x * b.x⟩ ∧ k = t + 2⌝⦄ := by
  mvcgen [cp.op, init_spec]; all_goals simp_all

theorem monoid_laws [CommRing T] (a b c : T) : (a * b) * c = a * (b * c) ∧ 1 * a = a ∧ a * 1 = a := by
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- On a floating type `op` is the rounded product: within a relative `2^-p`. -/
theorem op_float {p : Nat} (hp : 1 ≤ p) (x y : Flt p) : Approx (x * y).v (x.v * y.v) (uP p * |x.v * y.v|) :=
  Flt.mul_err hp x y

end Proofs.Cpp.MonoidLibrary3
