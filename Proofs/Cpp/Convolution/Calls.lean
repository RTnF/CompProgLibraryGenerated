import Proofs.Cpp.Convolution.ModZ
import Proofs.Cpp.Convolution.Scalar

/-! # The member calls on `mint = cp::ModInt<m>` (library/fps/convolution.hpp)

Triples for `mint::mod()`, `x.get()`, `x.inv()`, `x.pow(e)` and `fft_info<mint>::rank2` (`countr_zero` of `m - 1`). -/

open Std.Do Proofs.Cpp Proofs.Cpp.Gen

namespace Proofs.Cpp.Convolution

variable {m : UInt32} [TemplateConstraint ((2 : UInt32) ≤ m)]

theorem mod_triple (t : Nat) :
    ⦃fun k => ⌜k = t⌝⦄ Cpp.StaticCall.call (name := "mod") (T := cp.ModInt m) (R := UInt32)
    ⦃⇓ r k => ⌜r = m ∧ k = t + 1⌝⦄ :=
  triple_of_run _ _ (ModIntConstructorModel.modulus_run m t) ⟨rfl, rfl⟩

theorem get_triple (a : cp.ModInt m) (t : Nat) :
    ⦃fun k => ⌜k = t⌝⦄ Cpp.Method0.call (name := "get") (R := UInt32) a
    ⦃⇓ r k => ⌜r = a.x ∧ k = t + 1⌝⦄ :=
  triple_of_run _ _ (ModIntConstructorModel.get_run m a t) ⟨rfl, rfl⟩

theorem inv_triple (a : cp.ModInt m) (hx : a.x ≠ 0) (t : Nat) :
    ⦃fun k => ⌜k = t⌝⦄ Cpp.Method0.call (name := "inv") (R := cp.ModInt m) a
    ⦃⇓ r k => ⌜V r ∧ r.x.toNat = a.x.toNat ^ (m.toNat - 2) % m.toNat ∧ k = t + 4 + bitWidth (m.toNat - 2)⌝⦄ := by
  have hm := m_pos (m := m)
  have h2 : 2 ≤ m.toNat := by
    have h := (inferInstance : TemplateConstraint ((2 : UInt32) ≤ m)).holds
    have : (2 : UInt32).toNat ≤ m.toNat := UInt32.le_iff_toNat_le.mp h
    simpa using this
  obtain ⟨r, hr, hv, hb⟩ := ModIntPowerModel.inverse_run m a h2 hx t
  exact triple_of_run _ _ hr ⟨hb, hv, rfl⟩

theorem pow_triple (a : cp.ModInt m) (e : UInt32) (t : Nat) :
    ⦃fun k => ⌜k = t⌝⦄ Cpp.Method1.call (name := "pow") (A := UInt32) (R := cp.ModInt m) a e
    ⦃⇓ r k => ⌜V r ∧ r.x.toNat = a.x.toNat ^ e.toNat % m.toNat ∧ k = t + 4 + bitWidth e.toNat⌝⦄ := by
  have h2 : 2 ≤ m.toNat := by
    have h := (inferInstance : TemplateConstraint ((2 : UInt32) ≤ m)).holds
    have : (2 : UInt32).toNat ≤ m.toNat := UInt32.le_iff_toNat_le.mp h
    simpa using this
  obtain ⟨r, hr, hv, hb⟩ := ModIntPowerModel.power_nonnegative_run m a (e.toNat : Int) h2 (by omega)
    (by have := e.toNat_lt; omega) t
  simp only [Int.toNat_natCast] at hr hv
  exact triple_of_run _ _ hr ⟨hb, hv, rfl⟩

/-- `fft_info<mint>::rank2`: the number of low zero bits of `m - 1`. -/
theorem rank2_triple (g : Int) (t : Nat) :
    ⦃fun k => ⌜k = t⌝⦄ cp.fft_info.rank2 (mint := cp.ModInt m) (g := g)
    ⦃⇓ r k => ⌜r = (countrZero 32 (m - 1).toNat : Int) ∧ k = t + 4 + countrZero 32 (m - 1).toNat⌝⦄ := by
  have h2 : 2 ≤ m.toNat := by
    have h := (inferInstance : TemplateConstraint ((2 : UInt32) ≤ m)).holds
    have : (2 : UInt32).toNat ≤ m.toNat := UInt32.le_iff_toNat_le.mp h
    simpa using this
  have hne : m - 1 ≠ 0 := by
    intro h; have := congrArg UInt32.toNat h
    rw [UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le]; simp; omega)] at this; simp at this; omega
  mvcgen [cp.fft_info.rank2, mod_triple, countr_zero_constexpr_spec]
  all_goals simp_all

end Proofs.Cpp.Convolution
