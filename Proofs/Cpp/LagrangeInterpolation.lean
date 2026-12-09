import Proofs.Cpp.Gen.LagrangeInterpolation
import Proofs.Math.LagrangeMath
import Proofs.Cpp.Combination
import Proofs.Cpp.CombinationModInt

open Std.Do Proofs.Cpp Proofs.Cpp.Gen Proofs.LagrangeMath

namespace Proofs.Cpp.LagrangeInterpolation

variable {mint : Type} [Inhabited mint] [Zero mint] [One mint] [IntCast mint] [Add mint] [Sub mint] [Mul mint]
  [Div mint]
variable {F : Type} [_root_.Field F]

/-- `z` maps `mint` into the field `F` (`Combination.Rep`), and `+`, `-` respect `z` on the valid values `V`
(products, `0`, casts and sums of valid values are valid). -/
structure Rep (V : mint → Prop) (z : mint → F) : Prop where
  comb : Combination.Rep z
  vmul : ∀ a b, V (a * b)
  vzero : V 0
  vcast : ∀ i : Int, V (i : mint)
  add : ∀ a b, V a → V b → V (a + b) ∧ z (a + b) = z a + z b
  sub : ∀ a b, V a → V b → V (a - b) ∧ z (a - b) = z a - z b

theorem init_spec' (z : mint → F) (hR : Rep V z) (y : Array mint)
    (hchar : ∀ k : Nat, 1 ≤ k → k ≤ y.size → (k : F) ≠ 0) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.Combination.init (mint := mint) (Cpp.size y)
    ⦃⇓ S c => ⌜Combination.Valid z y.size S ∧ c ≤ t0 + 3 + 4 * y.size⌝⦄ :=
  Combination.init_spec z y.size hR.comb hchar t0

theorem inv_fact_spec' (z : mint → F) (N : Nat) (S : cp.Combination mint) (hV : Combination.Valid z N S) (i : Int)
    (h0 : 0 ≤ i) (h1 : i ≤ N) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ S.inv_fact i ⦃⇓ r c => ⌜z r = ((i.toNat.factorial : F))⁻¹ ∧ c = t0 + 1⌝⦄ := by
  obtain ⟨k, rfl⟩ : ∃ k : Nat, i = k := ⟨i.toNat, by omega⟩
  have := Combination.inv_fact_spec z N S hV k (by omega) t0
  simpa using this

theorem lagrange_interpolation_spec (V : mint → Prop) (z : mint → F) (hR : Rep V z) (y : Array mint) (x : mint)
    (hx : V x) (hn : y.size < 2 ^ 30) (hchar : ∀ k : Nat, 1 ≤ k → k ≤ y.size → (k : F) ≠ 0) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.lagrange_interpolation y x
    ⦃⇓ r c => ⌜z r = lagVal y.size (fun i => z y[i]!) (z x) ∧ c ≤ t0 + 6 + 12 * y.size⌝⦄ := by
  have hI := init_spec' z hR y hchar
  have hF := @inv_fact_spec' mint _ _ _ _ _ _ _ _ F _ z y.size
  mvcgen [cp.lagrange_interpolation, hI, hF]
  case inv1 =>
    exact ⇓⟨xs, pa⟩ c => ⌜pa.size = y.size + 1 ∧ (∀ i ≤ xs.prefix.length, z pa[i]! = preP (z x) i) ∧
      c = t0 + 3 + 2 * y.size + xs.prefix.length⌝
  case inv2 =>
    exact ⇓⟨xs, sa⟩ c => ⌜sa.size = y.size + 1 ∧
      (∀ i : Nat, y.size - xs.prefix.length ≤ i → i ≤ y.size → z sa[i]! = sufP (z x) y.size i) ∧
      c = t0 + 3 + 3 * y.size + xs.prefix.length⌝
  case inv3 =>
    rename_i s0 h0 nI t1 p1 t2 s1 p0 rP sP hP rS sS hS cC sC hC
    exact ⇓⟨xs, r⟩ c => ⌜V r ∧ z r = ∑ i ∈ Finset.range xs.prefix.length, z y[i]! * basis y.size i (z x) ∧
      c = sC + 3 * xs.prefix.length⌝
  case vc2.pre =>
    rename_i s0 h0 nI t1 p1 t2 s1 p0
    simp only [p0, p1, t1, t2, nI, size] at *
    refine ⟨by simp [replicate], fun i hi => ?_, by simp; omega⟩
    have : i = 0 := by simpa using hi
    subst this
    rw [getElemBang_set _ _ _ _ (by simp [replicate]), if_pos (by simp), hR.comb.one]
    simp [preP]
  case vc1.step =>
    rename_i s0 h0 nI t1 p1 t2 s1 p0 pref cur suff hr b s hI pN
    have hc : cur = pref.length := by simpa using range_cursor hr
    have hl := congrArg List.length hr
    simp only [range_length, nI, size, List.length_append, List.length_cons, sub_zero, Int.toNat_natCast] at hl
    simp only [pN] at hI ⊢
    obtain ⟨hsz, hpre, hcost⟩ := hI
    refine ⟨by simp [hsz], fun i hi => ?_, by simp; omega⟩
    simp only [List.length_append, List.length_singleton] at hi
    rw [getElemBang_set _ _ _ _ (by rw [hsz, hc]; omega)]
    by_cases hi' : i = (cur + 1).toNat
    · rw [if_pos hi', get_eq, hR.comb.mul, (hR.sub _ _ hx (hR.vcast _)).2, hR.comb.cast, hc]
      simp only [Int.toNat_natCast] at hpre ⊢
      rw [hpre _ (le_refl _)]
      have : i = pref.length + 1 := by omega
      subst this
      simp [preP, Finset.prod_range_succ]
    · rw [if_neg hi']; exact hpre i (by omega)
  case vc4.post.success.pre =>
    rename_i s0 h0 nI t1 p1 t2 s1 p0 rP sN sP hP
    obtain ⟨-, -, hcost⟩ := hP
    simp only [sN, s1, t2, nI, size, range_length, sub_zero, Int.toNat_natCast] at hcost ⊢
    refine ⟨by simp [replicate], fun i h1 h2 => ?_, by simp only [List.length_nil]; omega⟩
    have : i = y.size := by simp at h1; omega
    subst this
    rw [getElemBang_set _ _ _ _ (by simp [replicate]), if_pos (by simp), hR.comb.one]
    simp [sufP]
  case vc3.step =>
    rename_i s0 h0 nI t1 p1 t2 s1 p0 rP sN sP hP pref cur suff hr b s hI sN2
    obtain ⟨hc, hl⟩ := Combination.rangeDown_cursor hr
    simp only [nI, size] at hc hl
    simp only [sN2] at hI ⊢
    obtain ⟨hsz, hsuf, hcost⟩ := hI
    refine ⟨by simp [hsz], fun i h1 h2 => ?_, by simp; omega⟩
    simp only [List.length_append, List.length_singleton] at h1
    rw [getElemBang_set _ _ _ _ (by rw [hsz]; omega)]
    by_cases hi' : i = (cur - 1).toNat
    · rw [if_pos hi', get_eq, hR.comb.mul, (hR.sub _ _ hx (hR.vcast _)).2, hR.comb.cast]
      have e1 : cur.toNat = i + 1 := by omega
      rw [e1, hsuf (i + 1) (by omega) (by omega), sufP_step _ (show i < y.size by omega)]
      congr 2
      rw [show cur - 1 = (i : Int) by omega]; simp
    · rw [if_neg hi']; exact hsuf i (by omega) h2
  case vc11.step.post.success.post.success.isTrue =>
    rename_i s0 h0 nI t1 p1 t2 s1 p0 rP sN sP hP rS sS hS cC sC hC pref cur suff hr b s hI r1 c1 h1 r2 tT hcond resN c2 h2
    have hc : cur = pref.length := by simpa using range_cursor hr
    have hl := congrArg List.length hr
    simp only [range_length, nI, size, List.length_append, List.length_cons, sub_zero, Int.toNat_natCast] at hl
    obtain ⟨-, hpre, -⟩ := hP
    obtain ⟨-, hsuf, -⟩ := hS
    simp only [range_length, rangeDown, List.length_map, List.length_range, nI, size, sub_zero,
      Int.toNat_natCast] at hpre hsuf
    obtain ⟨hVb, hzb, hcb⟩ := hI
    simp only at hzb hcb
    obtain ⟨hz1, hc1⟩ := h1
    obtain ⟨hz2, hc2⟩ := h2
    have hst := hR.sub b tT hVb (by simp only [tT]; exact hR.vmul _ _)
    simp only [resN, tT, nI, size] at hcond hz2 hst ⊢
    have hm : (((y.size : Int) - 1 - cur).toNat) = y.size - 1 - pref.length := by omega
    refine ⟨hst.1, ?_, ?_⟩
    · rw [hst.2, hzb]
      simp only [List.length_append, List.length_singleton, Finset.sum_range_succ]
      rw [hR.comb.mul, hR.comb.mul, hR.comb.mul, hR.comb.mul, hz1, hz2, hm, get_eq, get_eq, get_eq, hc]
      simp only [Int.toNat_natCast]
      rw [hpre _ (by omega), show ((pref.length : Int) + 1).toNat = pref.length + 1 by omega,
        hsuf _ (by omega) (by omega), step_term _ _ (show pref.length < y.size by omega)]
      have hpar : (y.size - 1 - pref.length) % 2 = 1 := by
        simp only [decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_true] at hcond
        simp only [mod] at hcond
        rw [Int.tmod_eq_emod_of_nonneg (by omega)] at hcond
        omega
      rw [Odd.neg_one_pow (Nat.odd_iff.2 hpar)]
      ring
    · simp only [List.length_append, List.length_singleton]; omega
  case vc12.step.post.success.post.success.isFalse =>
    rename_i s0 h0 nI t1 p1 t2 s1 p0 rP sN sP hP rS sS hS cC sC hC pref cur suff hr b s hI r1 c1 h1 r2 tT hcond resN c2 h2
    have hc : cur = pref.length := by simpa using range_cursor hr
    have hl := congrArg List.length hr
    simp only [range_length, nI, size, List.length_append, List.length_cons, sub_zero, Int.toNat_natCast] at hl
    obtain ⟨-, hpre, -⟩ := hP
    obtain ⟨-, hsuf, -⟩ := hS
    simp only [range_length, rangeDown, List.length_map, List.length_range, nI, size, sub_zero,
      Int.toNat_natCast] at hpre hsuf
    obtain ⟨hVb, hzb, hcb⟩ := hI
    simp only at hzb hcb
    obtain ⟨hz1, hc1⟩ := h1
    obtain ⟨hz2, hc2⟩ := h2
    have hst := hR.add b tT hVb (by simp only [tT]; exact hR.vmul _ _)
    simp only [resN, tT, nI, size] at hcond hz2 hst ⊢
    have hm : (((y.size : Int) - 1 - cur).toNat) = y.size - 1 - pref.length := by omega
    refine ⟨hst.1, ?_, ?_⟩
    · rw [hst.2, hzb]
      simp only [List.length_append, List.length_singleton, Finset.sum_range_succ]
      rw [hR.comb.mul, hR.comb.mul, hR.comb.mul, hR.comb.mul, hz1, hz2, hm, get_eq, get_eq, get_eq, hc]
      simp only [Int.toNat_natCast]
      rw [hpre _ (by omega), show ((pref.length : Int) + 1).toNat = pref.length + 1 by omega,
        hsuf _ (by omega) (by omega), step_term _ _ (show pref.length < y.size by omega)]
      have hpar : (y.size - 1 - pref.length) % 2 = 0 := by
        simp only [decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_true] at hcond
        simp only [mod] at hcond
        rw [Int.tmod_eq_emod_of_nonneg (by omega)] at hcond
        omega
      rw [Even.neg_one_pow (Nat.even_iff.2 hpar)]
      ring
    · simp only [List.length_append, List.length_singleton]; omega
  case vc13.post.success.post.success.post.success.pre =>
    rename_i s0 h0 nI t1 p1 t2 s1 p0 rP sN sP hP rS sS hS cC sC hC
    refine ⟨hR.vzero, by rw [hR.comb.zero]; simp, by simp⟩
  case vc14.post.success.post.success.post.success.post.success =>
    rename_i s0 h0 nI t1 p1 t2 s1 p0 rP sN sP hP rS sS hS cC sC hC rF cF hF
    obtain ⟨-, -, hcP⟩ := hP
    obtain ⟨-, -, hcS⟩ := hS
    obtain ⟨-, hzF, hcF⟩ := hF
    simp only [range_length, rangeDown, List.length_map, List.length_range, nI, size, sub_zero,
      Int.toNat_natCast] at hcP hcS hzF hcF
    refine ⟨by rw [hzF]; rfl, by omega⟩
  all_goals first
    | exact ExceptConds.entails_false
    | exact ‹Combination.Valid z y.size _ ∧ _›.1
    | (have hr := ‹range 0 (size y) = _ ++ _ :: _›
       have hc := range_cursor hr
       have hl := congrArg List.length hr
       simp only [range_length, size, List.length_append, List.length_cons, sub_zero, Int.toNat_natCast] at hc hl
       have : size y = (y.size : Int) := rfl
       omega)

end Proofs.Cpp.LagrangeInterpolation

namespace Proofs.Cpp.LagrangeInterpolation

/-- The result is the value at `x` of every polynomial of degree `< n` through the points `(i, y[i])`. -/
theorem lagrange_interpolation_eval {mint : Type} [Inhabited mint] [Zero mint] [One mint] [IntCast mint] [Add mint]
    [Sub mint] [Mul mint] [Div mint] {F : Type} [_root_.Field F] (V : mint → Prop) (z : mint → F) (hR : Rep V z)
    (y : Array mint) (x : mint) (hx : V x) (hn : y.size < 2 ^ 30)
    (hchar : ∀ k : Nat, 1 ≤ k → k ≤ y.size → (k : F) ≠ 0) (f : Polynomial F) (hf : f.natDegree < y.size)
    (hy : ∀ i < y.size, f.eval (i : F) = z y[i]!) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.lagrange_interpolation y x
    ⦃⇓ r c => ⌜z r = f.eval (z x) ∧ c ≤ t0 + 6 + 12 * y.size⌝⦄ := by
  have hs := lagrange_interpolation_spec V z hR y x hx hn hchar t0
  rw [lagVal_eq_eval (fun k h1 h2 => hchar k h1 (by omega)) _ f hf hy] at hs
  exact hs

end Proofs.Cpp.LagrangeInterpolation

/-! `cp::ModInt<p>` for a prime `p`: the residue map to `ZMod p` satisfies `Rep` on the reduced values. -/

open Proofs.Cpp Proofs.Cpp.Gen Proofs.Cpp.Convolution

namespace Proofs.Cpp.LagrangeInterpolation

variable {m : UInt32} [TemplateConstraint ((2 : UInt32) ≤ m)]

theorem rep_modint [Fact m.toNat.Prime] : Rep (mint := cp.ModInt m) (F := ZMod m.toNat) V z :=
  ⟨Combination.rep_modint, fun a b => (mul_spec a b).1, (intCast_spec 0).1, fun i => (intCast_spec i).1,
    fun a b ha hb => add_spec a b ha hb, fun a b ha hb => sub_spec a b ha hb⟩

end Proofs.Cpp.LagrangeInterpolation
