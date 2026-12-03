import Proofs.Cpp.Gen.Combination
import Proofs.Cpp.Lib.Basic
import Proofs.Math.CombMath
import Mathlib.Tactic.FieldSimp

/-! # `Combination` (library/modint/combination.hpp)

Generic in `mint`: the specs assume a map `z : mint → F` into a field `F` that respects `*`, `1`, `0` and the casts
from integers, and `1 / a` inverts nonzero values (`Rep`); `F` has no
characteristic at most `N` (`hchar`). For `mint = cp::ModInt<p>` with `p` prime, `z` is the residue map to `ZMod p`
(`Proofs.Cpp.Convolution.z`). -/

open Std.Do Proofs.Cpp Proofs.Cpp.Gen Proofs.CombMath

namespace Proofs.Cpp.Combination

variable {mint : Type} [Inhabited mint] [One mint] [Zero mint] [IntCast mint] [Mul mint] [Div mint]
variable {F : Type} [_root_.Field F]

/-- `z` maps `mint` into the field `F`, and `1 / a` inverts nonzero values. -/
structure Rep (z : mint → F) : Prop where
  mul : ∀ a b, z (a * b) = z a * z b
  one : z 1 = 1
  zero : z 0 = 0
  cast : ∀ i : Int, z (i : mint) = (i : F)
  inv : ∀ a : mint, z a ≠ 0 → z (1 / a) = (z a)⁻¹

/-- The tables for `N`. -/
def Valid (z : mint → F) (N : Nat) (S : cp.Combination mint) : Prop :=
  S.n_ = N ∧ S.fact_.size = N + 1 ∧ S.inv_.size = N + 1 ∧
    ∀ i ≤ N, z S.fact_[i]! = (i.factorial : F) ∧ z S.inv_[i]! = ((i.factorial : F))⁻¹

theorem rangeDown_cursor {a b cur : Int} {pref suff : List Int} (h : rangeDown a b = pref ++ cur :: suff) :
    cur = b - pref.length ∧ pref.length < (b - a + 1).toNat := by
  have hl : pref.length < (rangeDown a b).length := by rw [h]; simp
  have e := congrArg (fun l => l[pref.length]?) h
  simp only [List.getElem?_append_right (Nat.le_refl pref.length), Nat.sub_self, List.getElem?_cons_zero] at e
  simp only [rangeDown, List.length_map, List.length_range] at e hl
  rw [List.getElem?_map, List.getElem?_range hl] at e
  simp at e
  exact ⟨by omega, hl⟩

set_option maxHeartbeats 1000000 in
theorem init_spec (z : mint → F) (N : Nat) (hR : Rep z) (hchar : ∀ k : Nat, 1 ≤ k → k ≤ N → (k : F) ≠ 0)
    (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.Combination.init (mint := mint) (N : Int)
    ⦃⇓ S c => ⌜Valid z N S ∧ c ≤ t0 + 3 + 4 * N⌝⦄ := by
  mvcgen [cp.Combination.init]
  case inv1 =>
    exact ⇓⟨xs, fa⟩ c => ⌜fa.size = N + 1 ∧ (∀ i ≤ xs.prefix.length, z fa[i]! = (i.factorial : F)) ∧
      c = t0 + 1 + 2 * (N + 1) + xs.prefix.length⌝
  case inv2 =>
    rename_i s0 h0 n0 t1 f0 t2 i0 f1 r i1 s1 hinv1
    exact ⇓⟨xs, iv⟩ c => ⌜iv.size = N + 1 ∧ (∀ j, N - xs.prefix.length ≤ j → j ≤ N → z iv[j]! = ((j.factorial : F))⁻¹) ∧
      c ≤ s1 + xs.prefix.length⌝
  case vc1.step =>
    rename_i s0 h0 n0 t1 f0 t2 i0 f1 pref cur suff hr b s hinv f2
    have hcur := range_cursor hr
    have hlen := range_prefix_length hr
    simp at hinv hlen
    obtain ⟨hb1, hb2, hb3⟩ := hinv
    have hci : cur = ((pref.length + 1 : Nat) : Int) := by push_cast; omega
    subst hci
    simp only [f2, get, Int.toNat_natCast]
    refine ⟨by simp [hb1], fun i hi => ?_, by simp; omega⟩
    simp only [List.length_append, List.length_singleton] at hi
    rw [getElemBang_set b _ _ i (by simp; omega)]
    simp only [Int.toNat_natCast]
    split
    · rename_i e; subst e
      rw [hR.mul, show ((pref.length + 1 : Nat) : Int) - 1 = (pref.length : Int) by push_cast; ring, Int.toNat_natCast,
        hb2 pref.length (le_refl _), hR.cast, Nat.factorial_succ]
      push_cast; ring
    · exact hb2 i (by omega)
  case vc2.pre =>
    rename_i s0 h0 n0 t1 f0 t2 i0 f1
    simp only [f1, f0, t1, replicate]
    refine ⟨by simp, fun i hi => ?_, by simp; omega⟩
    simp at hi; subst hi
    rw [getElemBang_set _ _ _ 0 (by simp)]; simp [hR.one]
  case vc4.post.success.pre =>
    rename_i s0 h0 n0 t1 f0 t2 i0 f1 r i1 s1 hinv1
    simp [range_length] at hinv1
    obtain ⟨hb1, hb2, hb3⟩ := hinv1
    have hz : z (1 / get r (N : Int)) = (z (get r (N : Int)))⁻¹ := by
      apply hR.inv; simp only [get, Int.toNat_natCast]; rw [hb2 N (le_refl _)]; exact fact_ne_zero N hchar N (le_refl _)
    simp only [i1, i0, t2, replicate]
    refine ⟨by simp, fun j h1 h2 => ?_, by simp⟩
    have : j = N := by simp at h1; omega
    subst this
    rw [getElemBang_set _ _ _ _ (by simp)]
    simp only [Int.toNat_natCast, if_pos rfl, ite_true]
    rw [hz]; simp only [get, Int.toNat_natCast]; rw [hb2 j (le_refl _)]
  case vc3.step =>
    rename_i s0 h0 n0 t1 f0 t2 i0 f1 r i1 s1 hinv1 pref cur suff hr b s hinv i2
    obtain ⟨hcur, hlen⟩ := rangeDown_cursor hr
    simp at hinv hlen
    obtain ⟨hb1, hb2, hb3⟩ := hinv
    obtain ⟨c, hcN⟩ : ∃ c : Nat, cur = (c : Int) := ⟨cur.toNat, by omega⟩
    subst hcN
    have hc1 : 1 ≤ c := by omega
    have hcN : c = N - pref.length := by omega
    simp only [i2, get, Int.toNat_natCast]
    refine ⟨by simp [hb1], fun j h1 h2 => ?_, by simp; omega⟩
    simp only [List.length_append, List.length_singleton] at h1
    rw [getElemBang_set b _ _ j (by simp [hb1]; omega)]
    split
    · rename_i e
      have hj : j = c - 1 := by omega
      subst hj
      rw [hR.mul, hb2 c (by omega) (by omega), hR.cast]
      have hcz : (c : F) ≠ 0 := hchar c hc1 (by omega)
      have e2 : c = (c - 1) + 1 := by omega
      conv_lhs => rw [e2, Nat.factorial_succ]
      push_cast
      rw [show ((c - 1 : Nat) : F) + 1 = (c : F) by rw [e2]; push_cast; ring]
      field_simp
    · exact hb2 j (by omega) h2
  case vc5.post.success.post.success =>
    rename_i s0 h0 n0 t1 f0 t2 i0 f1 r i1 s1 hinv1 rr s3 hinv2
    simp [range_length] at hinv1
    obtain ⟨hb1, hb2, hb3⟩ := hinv1
    simp [rangeDown] at hinv2
    obtain ⟨hc1, hc2, hc3⟩ := hinv2
    refine ⟨⟨rfl, hb1, hc1, fun i hi => ⟨hb2 i hi, by have := hc2 i; first | exact this hi | exact this (by omega) hi⟩⟩, by omega⟩
  all_goals simp

theorem fact_spec (z : mint → F) (N : Nat) (S : cp.Combination mint) (hV : Valid z N S) (n : Nat) (hn : n ≤ N)
    (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ S.fact (n : Int) ⦃⇓ r c => ⌜z r = (n.factorial : F) ∧ c = t0 + 1⌝⦄ := by
  mvcgen [cp.Combination.fact]
  obtain ⟨-, -, -, h⟩ := hV
  simp_all +zetaDelta [get]

theorem inv_fact_spec (z : mint → F) (N : Nat) (S : cp.Combination mint) (hV : Valid z N S) (n : Nat) (hn : n ≤ N)
    (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ S.inv_fact (n : Int) ⦃⇓ r c => ⌜z r = ((n.factorial : F))⁻¹ ∧ c = t0 + 1⌝⦄ := by
  mvcgen [cp.Combination.inv_fact]
  obtain ⟨-, -, -, h⟩ := hV
  simp_all +zetaDelta [get]

/-- `C(n, k)`: the binomial coefficient for `0 ≤ k ≤ n ≤ N`, `0` when out of range. -/
theorem C_spec (z : mint → F) (N : Nat) (hR : Rep z) (hchar : ∀ k : Nat, 1 ≤ k → k ≤ N → (k : F) ≠ 0)
    (S : cp.Combination mint) (hV : Valid z N S) (n k : Int) (hn : n ≤ N) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ S.C n k
    ⦃⇓ r c => ⌜z r = (if 0 ≤ k ∧ k ≤ n then ((n.toNat.choose k.toNat : Nat) : F) else 0) ∧ c = t0 + 1⌝⦄ := by
  mvcgen [cp.Combination.C]
  all_goals obtain ⟨-, -, -, h⟩ := hV
  · rename_i hc
    simp at hc
    simp only [hR.zero]
    rw [if_neg (by omega)]; simp_all
  · rename_i hc
    simp at hc
    obtain ⟨n', rfl⟩ : ∃ n' : Nat, n = n' := ⟨n.toNat, by omega⟩
    obtain ⟨k', rfl⟩ : ∃ k' : Nat, k = k' := ⟨k.toNat, by omega⟩
    simp only [get, Int.toNat_natCast, hR.mul]
    have hkn : k' ≤ n' := by omega
    rw [show ((n' : Int) - k').toNat = n' - k' by omega, (h n' (by omega)).1, (h k' (by omega)).2, (h (n' - k') (by omega)).2,
      choose_eq N hchar hkn (by omega), if_pos (by omega)]
    simp_all

/-- `P(n, k) = n! / (n - k)!` for `0 ≤ k ≤ n ≤ N`, `0` when out of range. -/
theorem P_spec (z : mint → F) (N : Nat) (hR : Rep z) (hchar : ∀ k : Nat, 1 ≤ k → k ≤ N → (k : F) ≠ 0)
    (S : cp.Combination mint) (hV : Valid z N S) (n k : Int) (hn : n ≤ N) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ S.P n k
    ⦃⇓ r c => ⌜z r = (if 0 ≤ k ∧ k ≤ n then ((n.toNat.descFactorial k.toNat : Nat) : F) else 0) ∧ c = t0 + 1⌝⦄ := by
  mvcgen [cp.Combination.P]
  all_goals obtain ⟨-, -, -, h⟩ := hV
  · rename_i hc
    simp at hc
    simp only [hR.zero]
    rw [if_neg (by omega)]; simp_all
  · rename_i hc
    simp at hc
    obtain ⟨n', rfl⟩ : ∃ n' : Nat, n = n' := ⟨n.toNat, by omega⟩
    obtain ⟨k', rfl⟩ : ∃ k' : Nat, k = k' := ⟨k.toNat, by omega⟩
    simp only [get, Int.toNat_natCast, hR.mul]
    have hkn : k' ≤ n' := by omega
    rw [show ((n' : Int) - k').toNat = n' - k' by omega, (h n' (by omega)).1, (h (n' - k') (by omega)).2,
      desc_eq N hchar hkn (by omega), if_pos (by omega)]
    simp_all

/-- `H(n, k)`: `1` for `n = k = 0`, otherwise `C(n + k - 1, k)` (the multisets of size `k` from `n` kinds). -/
theorem H_spec (z : mint → F) (N : Nat) (hR : Rep z) (hchar : ∀ k : Nat, 1 ≤ k → k ≤ N → (k : F) ≠ 0)
    (S : cp.Combination mint) (hV : Valid z N S) (n k : Int) (hn : n + k - 1 ≤ N) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ S.H n k
    ⦃⇓ r c => ⌜z r = (if n = 0 ∧ k = 0 then 1 else if 0 ≤ k ∧ k ≤ n + k - 1
        then (((n + k - 1).toNat.choose k.toNat : Nat) : F) else 0) ∧ c = t0 + 1⌝⦄ := by
  mvcgen [cp.Combination.H]
  all_goals obtain ⟨-, -, -, h⟩ := hV
  · rename_i s0 h0 fa iv hc
    simp at hc
    rw [if_pos hc]; simp_all [hR.one]
  · rename_i s0 h0 fa iv hc a hc2
    simp only [a] at hc2
    simp at hc hc2
    simp only [hR.zero]
    rw [if_neg (by omega), if_neg (by omega)]; simp_all
  · rename_i s0 h0 fa iv hc a hc2
    simp only [a] at hc2 ⊢
    simp at hc hc2
    obtain ⟨a', ha⟩ : ∃ a' : Nat, n + k - 1 = a' := ⟨(n + k - 1).toNat, by omega⟩
    obtain ⟨k', rfl⟩ : ∃ k' : Nat, k = k' := ⟨k.toNat, by omega⟩
    simp only [fa, iv, get, Int.toNat_natCast, hR.mul, ha]
    have hkn : k' ≤ a' := by omega
    rw [show ((a' : Int) - k').toNat = a' - k' by omega, (h a' (by omega)).1, (h k' (by omega)).2,
      (h (a' - k') (by omega)).2, choose_eq N hchar hkn (by omega), if_neg (by omega), if_pos (by omega)]
    simp_all

end Proofs.Cpp.Combination
