import Proofs.Cpp.Convolution.Butterfly

/-! # The stages of `butterfly_inv` (library/fps/convolution.hpp)

`inew2` / `inew4`: the values after an inverse radix-2 / radix-4 stage; `istage2` / `istage4`: from the blocks of
level `L + 1` / `L + 2` (polynomial `f · P`) to the blocks of level `L` (`2 f · P` / `4 f · P`). `ilazy2` / `ilazy4`:
the lazy reductions of the inverse butterflies. -/

open Proofs.Cpp Proofs.Cpp.Gen Proofs.Ntt Proofs.PrimitiveRoot

namespace Proofs.Cpp.Convolution

def inew2 {F : Type} [_root_.Field F] (O : ℕ → F) (p : ℕ) (ir : ℕ → F) (j : ℕ) : F :=
  if j % (2 * p) < p then O (j / (2 * p) * (2 * p) + j % (2 * p)) + O (j / (2 * p) * (2 * p) + p + j % (2 * p))
  else (O (j / (2 * p) * (2 * p) + (j % (2 * p) - p)) - O (j / (2 * p) * (2 * p) + j % (2 * p))) * ir (j / (2 * p))

def inew4 {F : Type} [_root_.Field F] (O : ℕ → F) (p : ℕ) (ir : ℕ → F) (iim : F) (j : ℕ) : F :=
  let b := j / (4 * p) * (4 * p)
  let i := j % (4 * p) % p
  let e := ir (j / (4 * p))
  let a0 := O (b + i)
  let a1 := O (b + p + i)
  let a2 := O (b + 2 * p + i)
  let a3 := O (b + 3 * p + i)
  if j % (4 * p) / p = 0 then a0 + a1 + a2 + a3
  else if j % (4 * p) / p = 1 then (a0 - a1 + (a2 - a3) * iim) * e
  else if j % (4 * p) / p = 2 then (a0 + a1 - a2 - a3) * e ^ 2
  else (a0 - a1 - (a2 - a3) * iim) * e ^ 3

theorem inew4_at {F : Type} [_root_.Field F] (O : ℕ → F) (P : ℕ) (ir : ℕ → F) (iim : F) (c q i : ℕ) (hP : 0 < P)
    (hq : q < 4) (hi : i < P) :
    inew4 O P ir iim (c * (4 * P) + q * P + i) =
      let a0 := O (c * (4 * P) + i)
      let a1 := O (c * (4 * P) + P + i)
      let a2 := O (c * (4 * P) + 2 * P + i)
      let a3 := O (c * (4 * P) + 3 * P + i)
      let e := ir c
      if q = 0 then a0 + a1 + a2 + a3
      else if q = 1 then (a0 - a1 + (a2 - a3) * iim) * e
      else if q = 2 then (a0 + a1 - a2 - a3) * e ^ 2
      else (a0 - a1 - (a2 - a3) * iim) * e ^ 3 := by
  have hlt : q * P + i < 4 * P := by nlinarith
  have e : c * (4 * P) + q * P + i = (q * P + i) + c * (4 * P) := by ring
  have h1 : (c * (4 * P) + q * P + i) / (4 * P) = c := by
    rw [e, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hlt]; simp
  have h2 : (c * (4 * P) + q * P + i) % (4 * P) % P = i := by
    rw [e, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt, Nat.add_comm, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt hi]
  have h3 : (c * (4 * P) + q * P + i) % (4 * P) / P = q := by
    rw [e, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt, Nat.add_comm, Nat.add_mul_div_right _ _ hP,
      Nat.div_eq_of_lt hi, Nat.zero_add]
  unfold inew4
  simp only [h1, h2, h3]

section Lazy
variable {m : UInt32} [TemplateConstraint ((2 : UInt32) ≤ m)]

theorem ilazy2 (l r ir : cp.ModInt m) (hl : V l) (hr : V r) (hir : V ir) (hM : m.toNat < 2 ^ 31) :
    V ((((m + l.x - r.x).toUInt64 * ir.x.toUInt64).toNat : Nat) : cp.ModInt m) ∧
    z ((((m + l.x - r.x).toUInt64 * ir.x.toUInt64).toNat : Nat) : cp.ModInt m) = (z l - z r) * z ir := by
  unfold V at *
  have e1 : (m + l.x).toNat = m.toNat + l.x.toNat := by
    rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have e2 : (m + l.x - r.x).toNat = m.toNat + l.x.toNat - r.x.toNat := by
    rw [UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le, e1]; omega), e1]
  have hp : (m.toNat + l.x.toNat - r.x.toNat) * ir.x.toNat < 2 * m.toNat * m.toNat := by
    have : m.toNat + l.x.toNat - r.x.toNat < 2 * m.toNat := by omega
    exact Nat.mul_lt_mul'' this hir
  have hMM : 2 * m.toNat * m.toNat < 2 ^ 64 := by
    have : m.toNat * m.toNat < 2 ^ 62 := by
      calc m.toNat * m.toNat < 2 ^ 31 * 2 ^ 31 := Nat.mul_lt_mul'' hM hM
        _ = 2 ^ 62 := by norm_num
    calc 2 * m.toNat * m.toNat = 2 * (m.toNat * m.toNat) := by ring
      _ < 2 ^ 64 := by omega
  have e4 : (m + l.x - r.x).toUInt64.toNat = m.toNat + l.x.toNat - r.x.toNat := by
    rw [UInt32.toNat_toUInt64, e2]
  have e3 : ((m + l.x - r.x).toUInt64 * ir.x.toUInt64).toNat = (m.toNat + l.x.toNat - r.x.toNat) * ir.x.toNat := by
    rw [u64_mul _ _ (by rw [e4, UInt32.toNat_toUInt64]; omega), e4, UInt32.toNat_toUInt64]
  obtain ⟨hV, hz⟩ := natCast_spec (m := m) _ (UInt64.toNat_lt ((m + l.x - r.x).toUInt64 * ir.x.toUInt64))
  refine ⟨hV, ?_⟩
  rw [hz, e3, Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast
  rw [ZMod.natCast_self]; simp only [z]; ring

theorem ilazy4 (x0 x1 x2 x3 ir ir2 ir3 iim : cp.ModInt m) (h0 : V x0) (h1 : V x1) (h2 : V x2) (h3 : V x3)
    (hr : V ir) (hr2 : V ir2) (hr3 : V ir3) (him : V iim) (hM : m.toNat < 2 ^ 31) :
    let a0 : UInt64 := 1 * x0.x.toUInt64
    let a1 : UInt64 := 1 * x1.x.toUInt64
    let a2 : UInt64 := 1 * x2.x.toUInt64
    let a3 : UInt64 := 1 * x3.x.toUInt64
    let t : cp.ModInt m := ((((m.toUInt64 + a2 - a3) * iim.x.toUInt64).toNat : Nat) : cp.ModInt m)
    let b : UInt64 := 1 * t.x.toUInt64
    (V ((((a0 + a1 + a2 + a3).toNat : Nat) : cp.ModInt m)) ∧
      z ((((a0 + a1 + a2 + a3).toNat : Nat) : cp.ModInt m)) = z x0 + z x1 + z x2 + z x3) ∧
    (V (((((a0 + (m.toUInt64 - a1) + b) * ir.x.toUInt64).toNat : Nat) : cp.ModInt m)) ∧
      z (((((a0 + (m.toUInt64 - a1) + b) * ir.x.toUInt64).toNat : Nat) : cp.ModInt m)) =
        (z x0 - z x1 + (z x2 - z x3) * z iim) * z ir) ∧
    (V (((((a0 + a1 + (m.toUInt64 - a2) + (m.toUInt64 - a3)) * ir2.x.toUInt64).toNat : Nat) : cp.ModInt m)) ∧
      z (((((a0 + a1 + (m.toUInt64 - a2) + (m.toUInt64 - a3)) * ir2.x.toUInt64).toNat : Nat) : cp.ModInt m)) =
        (z x0 + z x1 - z x2 - z x3) * z ir2) ∧
    (V (((((a0 + (m.toUInt64 - a1) + (m.toUInt64 - b)) * ir3.x.toUInt64).toNat : Nat) : cp.ModInt m)) ∧
      z (((((a0 + (m.toUInt64 - a1) + (m.toUInt64 - b)) * ir3.x.toUInt64).toNat : Nat) : cp.ModInt m)) =
        (z x0 - z x1 - (z x2 - z x3) * z iim) * z ir3) := by
  intro a0 a1 a2 a3 t b
  unfold V at *
  have hw : ∀ w : UInt32, w.toUInt64.toNat = w.toNat := fun w => UInt32.toNat_toUInt64 w
  have hM2 : m.toNat * m.toNat < 2 ^ 62 := by
    calc m.toNat * m.toNat < 2 ^ 31 * 2 ^ 31 := Nat.mul_lt_mul'' hM hM
      _ = 2 ^ 62 := by norm_num
  have one : ∀ u : cp.ModInt m, (1 * u.x.toUInt64).toNat = u.x.toNat := fun u => by
    have := u.x.toNat_lt
    rw [u64_mul _ _ (by simp [hw]; omega)]; simp [hw]
  have ea0 : a0.toNat = x0.x.toNat := one x0
  have ea1 : a1.toNat = x1.x.toNat := one x1
  have ea2 : a2.toNat = x2.x.toNat := one x2
  have ea3 : a3.toNat = x3.x.toNat := one x3
  have hm : m.toUInt64.toNat = m.toNat := hw m
  have hM4 : 4 * m.toNat * m.toNat < 2 ^ 64 := by
    calc 4 * m.toNat * m.toNat = 4 * (m.toNat * m.toNat) := by ring
      _ < 2 ^ 64 := by omega
  have etn : ((m.toUInt64 + a2 - a3) * iim.x.toUInt64).toNat = (m.toNat + x2.x.toNat - x3.x.toNat) * iim.x.toNat := by
    have hs : (m.toUInt64 + a2 - a3).toNat = m.toNat + x2.x.toNat - x3.x.toNat := by
      rw [u64_sub _ _ (by rw [u64_add _ _ (by omega)]; omega), u64_add _ _ (by omega), hm, ea2, ea3]
    have : (m.toNat + x2.x.toNat - x3.x.toNat) * iim.x.toNat < 4 * m.toNat * m.toNat :=
      Nat.mul_lt_mul'' (by omega) him
    rw [u64_mul _ _ (by rw [hs, hw]; omega), hs, hw]
  obtain ⟨hVt, hzt⟩ := natCast_spec (m := m) _ (UInt64.toNat_lt ((m.toUInt64 + a2 - a3) * iim.x.toUInt64))
  have eb : b.toNat = t.x.toNat := one t
  have hzx : ∀ u : cp.ModInt m, z u = (u.x.toNat : ZMod m.toNat) := fun u => rfl
  have hMz : ((m.toNat : Nat) : ZMod m.toNat) = 0 := ZMod.natCast_self _
  have zt : z t = (z x2 - z x3) * z iim := by
    rw [hzt, etn, Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; rw [hMz]; simp only [hzx]; ring
  have hbM : b.toNat < m.toNat := by rw [eb]; exact hVt
  have big : ∀ (u : UInt64) (w : cp.ModInt m), u.toNat < 4 * m.toNat → w.x.toNat < m.toNat →
      (u * w.x.toUInt64).toNat = u.toNat * w.x.toNat := fun u w hu hw' => by
    have : u.toNat * w.x.toNat < 4 * m.toNat * m.toNat := Nat.mul_lt_mul'' hu hw'
    rw [u64_mul _ _ (by rw [hw]; omega), hw]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have e : (a0 + a1 + a2 + a3).toNat = x0.x.toNat + x1.x.toNat + x2.x.toNat + x3.x.toNat := by
      rw [u64_add _ _ (by rw [u64_add _ _ (by rw [u64_add _ _ (by omega)]; omega), u64_add _ _ (by omega)]; omega),
        u64_add _ _ (by rw [u64_add _ _ (by omega)]; omega), u64_add _ _ (by omega), ea0, ea1, ea2, ea3]
    obtain ⟨hV, hz⟩ := natCast_spec (m := m) _ (UInt64.toNat_lt (a0 + a1 + a2 + a3))
    refine ⟨hV, ?_⟩; rw [hz, e]; push_cast; simp only [hzx]
  · have hs : (a0 + (m.toUInt64 - a1) + b).toNat = x0.x.toNat + (m.toNat - x1.x.toNat) + b.toNat := by
      rw [u64_add _ _ (by rw [u64_add _ _ (by rw [u64_sub _ _ (by omega)]; omega), u64_sub _ _ (by omega)]; omega),
        u64_add _ _ (by rw [u64_sub _ _ (by omega)]; omega), u64_sub _ _ (by omega), ea0, hm, ea1]
    have e := big _ ir (by rw [hs]; omega) hr
    obtain ⟨hV, hz⟩ := natCast_spec (m := m) _ (UInt64.toNat_lt ((a0 + (m.toUInt64 - a1) + b) * ir.x.toUInt64))
    refine ⟨hV, ?_⟩
    rw [hz, e, hs, Nat.cast_mul, Nat.cast_add, Nat.cast_add, Nat.cast_sub (by omega), eb, ← hzx t, zt, hMz]
    simp only [hzx]; ring
  · have hs : (a0 + a1 + (m.toUInt64 - a2) + (m.toUInt64 - a3)).toNat =
        x0.x.toNat + x1.x.toNat + (m.toNat - x2.x.toNat) + (m.toNat - x3.x.toNat) := by
      rw [u64_add _ _ (by rw [u64_add _ _ (by rw [u64_add _ _ (by omega)]; rw [u64_sub _ _ (by omega)]; omega),
          u64_sub _ _ (by omega), u64_add _ _ (by omega), u64_sub _ _ (by omega)]; omega),
        u64_add _ _ (by rw [u64_add _ _ (by omega), u64_sub _ _ (by omega)]; omega), u64_add _ _ (by omega),
        u64_sub _ _ (by omega), u64_sub _ _ (by omega), ea0, ea1, hm, ea2, ea3]
    have e := big _ ir2 (by rw [hs]; omega) hr2
    obtain ⟨hV, hz⟩ := natCast_spec (m := m) _
      (UInt64.toNat_lt ((a0 + a1 + (m.toUInt64 - a2) + (m.toUInt64 - a3)) * ir2.x.toUInt64))
    refine ⟨hV, ?_⟩
    rw [hz, e, hs, Nat.cast_mul, Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_sub (by omega),
      Nat.cast_sub (by omega), hMz]
    simp only [hzx]; ring
  · have hs : (a0 + (m.toUInt64 - a1) + (m.toUInt64 - b)).toNat =
        x0.x.toNat + (m.toNat - x1.x.toNat) + (m.toNat - b.toNat) := by
      rw [u64_add _ _ (by rw [u64_add _ _ (by rw [u64_sub _ _ (by omega)]; omega), u64_sub _ _ (by omega),
          u64_sub _ _ (by omega)]; omega),
        u64_add _ _ (by rw [u64_sub _ _ (by omega)]; omega), u64_sub _ _ (by omega), u64_sub _ _ (by omega), ea0, hm, ea1]
    have e := big _ ir3 (by rw [hs]; omega) hr3
    obtain ⟨hV, hz⟩ := natCast_spec (m := m) _
      (UInt64.toNat_lt ((a0 + (m.toUInt64 - a1) + (m.toUInt64 - b)) * ir3.x.toUInt64))
    refine ⟨hV, ?_⟩
    rw [hz, e, hs, Nat.cast_mul, Nat.cast_add, Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_sub (by omega), eb,
      ← hzx t, zt, hMz]
    simp only [hzx]; ring

end Lazy

section
variable (M : Nat) [Fact M.Prime] (g : Int) (hg : (g : ZMod M) ≠ 0)
include hg

theorem istage2 (R L p : Nat) (hR : 2 ^ R ∣ M - 1) (hL : L + 1 ≤ R) (hm1 : om M g 1 = -1) (hp : 0 < p)
    (O A : ℕ → ZMod M) (P : ZMod M → ZMod M) (f : ZMod M)
    (hO : ∀ s, s < 2 ^ (L + 1) → Holds O (s * p) p (om M g (L + 1) ^ rev (L + 1) s) (fun y => f * P y))
    (hA : ∀ j, j < 2 ^ L * (2 * p) → A j = inew2 O p (fun s => (om M g (L + 1) ^ rev L s)⁻¹) j) :
    ∀ s, s < 2 ^ L → Holds A (s * (2 * p)) (2 * p) (om M g L ^ rev L s) (fun y => 2 * f * P y) := by
  intro t ht
  have hd : om M g (L + 1) ^ rev L t * om M g (L + 1) ^ rev L t = om M g L ^ rev L t := by
    rw [← mul_pow, om_sq M g L R hR hL]
  have hneg : om M g (L + 1) ^ 2 ^ L = -1 := by
    rw [om_pow M g (L + 1) L R hR hL (by omega), show L + 1 - L = 1 by omega, hm1]
  have hne : om M g (L + 1) ^ rev L t ≠ 0 := pow_ne_zero _ (om_ne M g hg _)
  have hpos : ∀ i, i < p → t * (2 * p) + i < 2 ^ L * (2 * p) := fun i hi => by
    have : (t + 1) * (2 * p) ≤ 2 ^ L * (2 * p) := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  have hpos2 : ∀ i, i < p → t * (2 * p) + p + i < 2 ^ L * (2 * p) := fun i hi => by
    have : (t + 1) * (2 * p) ≤ 2 ^ L * (2 * p) := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  have hdiv1 : ∀ i, i < p → (t * (2 * p) + i) / (2 * p) = t ∧ (t * (2 * p) + i) % (2 * p) = i := fun i hi =>
    ⟨by rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega)]; simp,
     by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]⟩
  have hdiv2 : ∀ i, i < p → (t * (2 * p) + p + i) / (2 * p) = t ∧ (t * (2 * p) + p + i) % (2 * p) = p + i :=
    fun i hi => ⟨by rw [show t * (2 * p) + p + i = (p + i) + t * (2 * p) by ring, Nat.add_mul_div_right _ _ (by omega),
      Nat.div_eq_of_lt (by omega)]; simp,
     by rw [show t * (2 * p) + p + i = (p + i) + t * (2 * p) by ring, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt (by omega)]⟩
  have h0 := hO (2 * t) (by rw [pow_succ]; omega)
  have h1 := hO (2 * t + 1) (by rw [pow_succ]; omega)
  rw [rev_two_mul, show 2 * t * p = t * (2 * p) by ring] at h0
  rw [rev_two_mul_add_one, pow_add, hneg, neg_one_mul, show (2 * t + 1) * p = t * (2 * p) + p by ring] at h1
  have := istep2 (a := O) (a' := A) (base := t * (2 * p)) (q := p) hne h0 h1
    (fun i hi => by rw [hA _ (hpos i hi), inew2, (hdiv1 i hi).1, (hdiv1 i hi).2, if_pos hi])
    (fun i hi => by
      rw [hA _ (hpos2 i hi), inew2, (hdiv2 i hi).1, (hdiv2 i hi).2, if_neg (by omega),
        show p + i - p = i by omega, show t * (2 * p) + (p + i) = t * (2 * p) + p + i by ring])
  rw [hd, show p + p = 2 * p by ring] at this
  exact this

theorem istage4 (R L p : Nat) (hR : 2 ^ R ∣ M - 1) (hL : L + 2 ≤ R) (hm1 : om M g 1 = -1) (hp : 0 < p)
    (O A : ℕ → ZMod M) (P : ZMod M → ZMod M) (f : ZMod M)
    (hO : ∀ s, s < 2 ^ (L + 2) → Holds O (s * p) p (om M g (L + 2) ^ rev (L + 2) s) (fun y => f * P y))
    (hA : ∀ j, j < 2 ^ L * (4 * p) →
      A j = inew4 O p (fun s => (om M g (L + 2) ^ rev L s)⁻¹) (om M g 2)⁻¹ j) :
    ∀ s, s < 2 ^ L → Holds A (s * (4 * p)) (4 * p) (om M g L ^ rev L s) (fun y => 4 * f * P y) := by
  intro t ht
  have him : om M g 2 * om M g 2 = -1 := by rw [om_sq M g 1 R hR (by omega), hm1]
  have hr4 : (om M g (L + 2) ^ rev L t) ^ 4 = om M g L ^ rev L t := by
    rw [← pow_mul, mul_comm, pow_mul, show (4 : Nat) = 2 ^ 2 by norm_num,
      om_pow M g (L + 2) 2 R hR hL (by omega), show L + 2 - 2 = L by omega]
  have hneg : om M g (L + 2) ^ 2 ^ (L + 1) = -1 := by
    rw [om_pow M g (L + 2) (L + 1) R hR hL (by omega), show L + 2 - (L + 1) = 1 by omega, hm1]
  have him2 : om M g (L + 2) ^ 2 ^ L = om M g 2 := by
    rw [om_pow M g (L + 2) L R hR hL (by omega), show L + 2 - L = 2 by omega]
  have hne : om M g (L + 2) ^ rev L t ≠ 0 := pow_ne_zero _ (om_ne M g hg _)
  have hb : ∀ q i, q < 4 → i < p → t * (4 * p) + q * p + i < 2 ^ L * (4 * p) := fun q i hq hi => by
    have : (t + 1) * (4 * p) ≤ 2 ^ L * (4 * p) := Nat.mul_le_mul_right _ (by omega)
    have : q * p + i < 4 * p := by nlinarith
    nlinarith
  have c0 := hO (4 * t + 0) (by rw [pow_add]; omega)
  rw [rev_four L t 0 (by norm_num), show (4 * t + 0) * p = t * (4 * p) by ring,
    show rev L t + 0 % 2 * 2 ^ (L + 1) + 0 / 2 * 2 ^ L = rev L t by simp] at c0
  have c1 := hO (4 * t + 1) (by rw [pow_add]; omega)
  rw [rev_four L t 1 (by norm_num), show (4 * t + 1) * p = t * (4 * p) + p by ring,
    show rev L t + 1 % 2 * 2 ^ (L + 1) + 1 / 2 * 2 ^ L = rev L t + 2 ^ (L + 1) by simp, pow_add, hneg, mul_neg_one] at c1
  have c2 := hO (4 * t + 2) (by rw [pow_add]; omega)
  rw [rev_four L t 2 (by norm_num), show (4 * t + 2) * p = t * (4 * p) + 2 * p by ring,
    show rev L t + 2 % 2 * 2 ^ (L + 1) + 2 / 2 * 2 ^ L = rev L t + 2 ^ L by simp, pow_add, him2] at c2
  have c3 := hO (4 * t + 3) (by rw [pow_add]; omega)
  rw [rev_four L t 3 (by norm_num), show (4 * t + 3) * p = t * (4 * p) + 3 * p by ring,
    show rev L t + 3 % 2 * 2 ^ (L + 1) + 3 / 2 * 2 ^ L = rev L t + 2 ^ (L + 1) + 2 ^ L by simp,
    pow_add, pow_add, hneg, him2,
    show om M g (L + 2) ^ rev L t * -1 * om M g 2 = -(om M g (L + 2) ^ rev L t * om M g 2) by ring] at c3
  have hval : ∀ q i, q < 4 → i < p → A (t * (4 * p) + q * p + i) =
      inew4 O p (fun s => (om M g (L + 2) ^ rev L s)⁻¹) (om M g 2)⁻¹ (t * (4 * p) + q * p + i) :=
    fun q i hq hi => hA _ (hb q i hq hi)
  have h := istep4 (a := O) (a' := A) (base := t * (4 * p)) (q := p) (r := om M g (L + 2) ^ rev L t)
    (im := om M g 2) (f := f) (P := P) hne him c0 c1 c2 c3
    (fun i hi => by
      have := hval 0 i (by norm_num) hi
      rw [inew4_at O p _ _ t 0 i hp (by norm_num) hi] at this; simp at this; rw [this])
    (fun i hi => by
      have := hval 1 i (by norm_num) hi
      rw [inew4_at O p _ _ t 1 i hp (by norm_num) hi] at this; simp at this; rw [this])
    (fun i hi => by
      have := hval 2 i (by norm_num) hi
      rw [inew4_at O p _ _ t 2 i hp (by norm_num) hi] at this; simp at this; rw [this]; ring)
    (fun i hi => by
      have := hval 3 i (by norm_num) hi
      rw [inew4_at O p _ _ t 3 i hp (by norm_num) hi] at this; simp at this; rw [this]; ring)
  rw [hr4] at h
  exact h

end

end Proofs.Cpp.Convolution
