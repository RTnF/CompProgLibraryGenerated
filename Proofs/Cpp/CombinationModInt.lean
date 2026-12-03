import Proofs.Cpp.Combination
import Proofs.Cpp.CombinationOps
import Proofs.Cpp.Convolution.Info

/-! # `Combination<cp::ModInt<p>>` for a prime `p` (library/modint/combination.hpp)

`rep_modint`: the residue map `z : cp::ModInt<p> → ZMod p` satisfies `Combination.Rep` (`1 / a` is the inverse of a
nonzero `a`; its cost `7 + bitWidth (p - 2)` is `ModIntPowerModel.division_run`). With `p > N` (`hchar_modint`), the specs of `Proofs.Cpp.Combination` give the binomial
coefficients modulo `p`. -/

open Std.Do Proofs.Cpp Proofs.Cpp.Gen Proofs.Cpp.Convolution

namespace Proofs.Cpp.Combination

variable {m : UInt32} [TemplateConstraint ((2 : UInt32) ≤ m)]

theorem rep_modint [Fact m.toNat.Prime] : Rep (mint := cp.ModInt m) (F := ZMod m.toNat) z := by
  refine ⟨fun a b => (mul_spec a b).2, one_spec.2, ?_, fun i => (intCast_spec i).2, fun a ha => ?_⟩
  · show z ((0 : Int) : cp.ModInt m) = 0
    rw [(intCast_spec 0).2]; simp
  · have hx := x_ne_zero_of_z a ha
    obtain ⟨r, hr, hv, -⟩ := ModIntPowerModel.division_run m 1 a (Fact.out : m.toNat.Prime).two_le hx 0
    have e : (1 : cp.ModInt m) / a = r := valueOf_run hr
    have h1 : (1 : cp.ModInt m).x.toNat = 1 := by
      have hv1 := one_spec (m := m)
      have h2 : 2 ≤ m.toNat := (Fact.out : m.toNat.Prime).two_le
      unfold V at hv1; unfold z at hv1
      have := hv1.2
      rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hv1.1, Nat.mod_eq_of_lt (by omega)] at this
      exact this
    rw [h1, one_mul] at hv
    rw [e]
    exact z_inv_word ha (by rw [hv, Nat.mod_mod])

omit [TemplateConstraint ((2 : UInt32) ≤ m)] in
theorem hchar_modint [Fact m.toNat.Prime] (N : Nat) (hN : N < m.toNat) :
    ∀ k : Nat, 1 ≤ k → k ≤ N → ((k : ZMod m.toNat)) ≠ 0 := by
  intro k h1 h2 h0
  rw [ZMod.natCast_eq_zero_iff] at h0
  have := Nat.le_of_dvd (by omega) h0
  omega

end Proofs.Cpp.Combination
