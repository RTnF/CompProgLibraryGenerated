import Proofs.Cpp.Convolution.ModIntOps
import Proofs.Cpp.Modint
import Mathlib.Data.ZMod.Basic

/-! # `cp::ModInt<m>` values as residues (library/fps/convolution.hpp)

A value `a` is valid (`V a`) when its word is below `m`; `z a` is its residue. The operators of `ModIntOps` keep
values valid and map to the operations of `ZMod m`; the constructors from integers map to the casts. -/

open Proofs.Cpp Proofs.Cpp.Gen

namespace Proofs.Cpp.Convolution

variable {m : UInt32} [TemplateConstraint ((2 : UInt32) ≤ m)]

def V (a : cp.ModInt m) : Prop := a.x.toNat < m.toNat

def z (a : cp.ModInt m) : ZMod m.toNat := (a.x.toNat : ZMod m.toNat)

theorem m_pos : 0 < m.toNat := by
  have h := (inferInstance : TemplateConstraint ((2 : UInt32) ≤ m)).holds
  have : (2 : UInt32).toNat ≤ m.toNat := UInt32.le_iff_toNat_le.mp h
  simp at this; omega

theorem valueOf_run {α : Type} [Inhabited α] {x : Cpp.M α} {r : α} {k : Nat} (h : x.run 0 = some (r, k)) :
    valueOf x = r := by
  unfold valueOf; rw [h]

theorem add_spec (a b : cp.ModInt m) (ha : V a) (hb : V b) : V (a + b) ∧ z (a + b) = z a + z b := by
  obtain ⟨r, hr, hv, hb'⟩ := ModIntArithmeticModel.add_correct m a b 0 ha hb
  have : a + b = r := valueOf_run hr
  rw [this]; refine ⟨hb', ?_⟩
  unfold z; rw [hv]; push_cast [ZMod.natCast_mod]; rfl

theorem sub_spec (a b : cp.ModInt m) (ha : V a) (hb : V b) : V (a - b) ∧ z (a - b) = z a - z b := by
  obtain ⟨r, hr, hv, hb'⟩ := ModIntArithmeticModel.sub_correct m a b 0 ha hb
  have : a - b = r := valueOf_run hr
  rw [this]; refine ⟨hb', ?_⟩
  unfold z; rw [hv, ZMod.natCast_mod, Nat.cast_sub (by unfold V at hb; omega)]
  push_cast; rw [ZMod.natCast_self]; ring

theorem mul_spec (a b : cp.ModInt m) : V (a * b) ∧ z (a * b) = z a * z b := by
  obtain ⟨r, hr, hv, hb'⟩ := ModIntArithmeticModel.mul_correct m a b 0 m_pos
  have : a * b = r := valueOf_run hr
  rw [this]; refine ⟨hb', ?_⟩
  unfold z; rw [hv, ZMod.natCast_mod]; push_cast; rfl

theorem natCast_spec (k : Nat) (hk : k < 2 ^ 64) :
    V (k : cp.ModInt m) ∧ z (k : cp.ModInt m) = (k : ZMod m.toNat) := by
  have hv := ModIntMath.u64_remainder "U" (UInt64.ofNat k) m m_pos
  letI : TypeTraits "U" UInt64 := ⟨false, false⟩
  haveI : TemplateConstraint ((TypeTraits.isSigned (tag := "U") (α := UInt64) ||
      TypeTraits.isCvInt128 (tag := "U") (α := UInt64)) = false) := ⟨by decide⟩
  obtain ⟨r, hr, hrv, hb⟩ := ModIntConstructorModel.unsigned_ctor_correct (U := UInt64) m (UInt64.ofNat k) k 0 m_pos
    (by rw [hv, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hk])
  have : (k : cp.ModInt m) = r := valueOf_run hr
  rw [this]; refine ⟨hb, ?_⟩
  unfold z; rw [hrv, ZMod.natCast_mod]

theorem intCast_emod (k : Int) (M : Nat) (hM : 0 < M) : (((Int.emod k M).toNat : Nat) : ZMod M) = (k : ZMod M) := by
  have h0 : 0 ≤ Int.emod k M := Int.emod_nonneg k (by omega)
  rw [← Int.cast_natCast, Int.toNat_of_nonneg h0]
  exact ZMod.intCast_mod k M

theorem intCast_spec (k : Int) : V (k : cp.ModInt m) ∧ z (k : cp.ModInt m) = (k : ZMod m.toNat) := by
  letI : TypeTraits "T" Int := ⟨true, false⟩
  letI : Mod Int := ⟨Int.tmod⟩
  haveI : TemplateConstraint ((TypeTraits.isSigned (tag := "T") (α := Int) ||
      TypeTraits.isCvInt128 (tag := "T") (α := Int)) = true) := ⟨by decide⟩
  obtain ⟨r, hr, hrv, hb⟩ := ModIntConstructorModel.signed_ctor_correct m k 0 m_pos
  have : (k : cp.ModInt m) = r := valueOf_run hr
  rw [this]; refine ⟨hb, ?_⟩
  unfold z; rw [hrv]
  exact intCast_emod k m.toNat m_pos

theorem one_spec : V (1 : cp.ModInt m) ∧ z (1 : cp.ModInt m) = 1 := by
  have h := intCast_spec (m := m) 1
  exact ⟨h.1, by rw [show (1 : cp.ModInt m) = ((1 : Int) : cp.ModInt m) from rfl, h.2, Int.cast_one]⟩

theorem default_spec : V (default : cp.ModInt m) ∧ z (default : cp.ModInt m) = 0 := by
  refine ⟨?_, ?_⟩
  · show (0 : UInt32).toNat < m.toNat; simp; exact m_pos
  · show ((0 : UInt32).toNat : ZMod m.toNat) = 0; simp

end Proofs.Cpp.Convolution
