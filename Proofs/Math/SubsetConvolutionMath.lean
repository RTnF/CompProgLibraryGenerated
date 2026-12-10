import Proofs.Math.BitwiseMath
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! # The subset convolution

`pc k U` is the number of elements of `U` (bits below `k`), `part k d f` the part of `f` on the subsets of `d` elements,
`disj` the subset convolution. The zeta transform turns the or-convolutions of the parts into products (`subSum_conv`);
among the pairs with `U ||| W = S`, those with `pc U + pc W = pc S` are the disjoint ones (`split_iff`), so the Möbius
transform of `Σ e ≤ d, ζ (part e f) * ζ (part (d - e) g)` is the subset convolution at the subsets of `d` elements
(`ranked_inv`). -/

open Finset

namespace Proofs.SubsetConvolutionMath

open Proofs.BitwiseMath

variable {R : Type} [CommRing R]

/-- The number of one bits below `k`. -/
def pc (k U : Nat) : Nat := ∑ j ∈ range k, (U.testBit j).toNat

theorem pc_half (k U : Nat) (hk : 1 ≤ k) (hU : U < 2 ^ k) : pc k U = pc k (U / 2) + U % 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  unfold pc
  rw [sum_range_succ', sum_range_succ]
  have h1 : (U / 2).testBit m = false := Nat.testBit_eq_false_of_lt (by rw [pow_succ] at hU; omega)
  have h2 : (U.testBit 0).toNat = U % 2 := by
    rw [Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one U with h | h <;> simp [h]
  rw [h1, h2]
  simp [Nat.testBit_succ]

theorem pc_zero (k : Nat) : pc k 0 = 0 := by simp [pc]

theorem pc_full (k : Nat) : pc k (2 ^ k - 1) = k := by
  unfold pc
  rw [sum_congr rfl (g := fun _ => 1) (fun j hj => by
    rw [Nat.testBit_two_pow_sub_one, decide_eq_true (mem_range.mp hj)]; rfl)]
  simp

theorem pc_le (k U : Nat) : pc k U ≤ k := by
  unfold pc
  refine (sum_le_sum (g := fun _ => 1) (fun j _ => ?_)).trans (by simp)
  cases U.testBit j <;> simp

theorem pc_or_and (k U W : Nat) : pc k (U ||| W) + pc k (U &&& W) = pc k U + pc k W := by
  unfold pc
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl (fun j _ => ?_)
  rw [Nat.testBit_or, Nat.testBit_land]
  cases U.testBit j <;> cases W.testBit j <;> rfl

theorem pc_eq_zero {k U : Nat} (hU : U < 2 ^ k) (h : pc k U = 0) : U = 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.zero_testBit]
  by_cases hj : j < k
  · unfold pc at h
    have := (sum_eq_zero_iff.mp h) j (mem_range.mpr hj)
    cases hb : U.testBit j
    · rfl
    · rw [hb] at this; simp at this
  · exact testBit_high hU (by omega)

/-- Disjoint pairs with union `S`. -/
theorem split_iff {k U W S : Nat} (hU : U < 2 ^ k) :
    (U ||| W = S ∧ pc k U + pc k W = pc k S) ↔ (U &&& S = U ∧ W = S ^^^ U) := by
  constructor
  · rintro ⟨rfl, h⟩
    have h0 : U &&& W = 0 := pc_eq_zero (and_lt hU) (by have := pc_or_and k U W; omega)
    have hb := fun j => congrArg (fun x => x.testBit j) h0
    simp only [Nat.testBit_land, Nat.zero_testBit] at hb
    refine ⟨Nat.eq_of_testBit_eq fun j => ?_, Nat.eq_of_testBit_eq fun j => ?_⟩
    · have := hb j; rw [Nat.testBit_land, Nat.testBit_or]
      cases h1 : U.testBit j <;> cases h2 : W.testBit j <;> simp_all
    · have := hb j; rw [Nat.testBit_xor, Nat.testBit_or]
      cases h1 : U.testBit j <;> cases h2 : W.testBit j <;> simp_all
  · rintro ⟨h, rfl⟩
    have hb := fun j => congrArg (fun x => x.testBit j) h
    simp only [Nat.testBit_land] at hb
    have e1 : U ||| (S ^^^ U) = S := Nat.eq_of_testBit_eq fun j => by
      have := hb j; rw [Nat.testBit_or, Nat.testBit_xor]
      cases h1 : U.testBit j <;> cases h2 : S.testBit j <;> simp_all
    have e2 : U &&& (S ^^^ U) = 0 := Nat.eq_of_testBit_eq fun j => by
      have := hb j; rw [Nat.testBit_land, Nat.testBit_xor, Nat.zero_testBit]
      cases h1 : U.testBit j <;> cases h2 : S.testBit j <;> simp_all
    have := pc_or_and k U (S ^^^ U)
    rw [e1, e2, pc_zero] at this
    exact ⟨e1, by omega⟩

/-- The values on the subsets of `d` elements. -/
def part (k d : Nat) (f : Nat → R) (U : Nat) : R := if pc k U = d then f U else 0

/-- The subset convolution: `S ^^^ U` is the complement of `U` in `S`. -/
def disj (k : Nat) (f g : Nat → R) (S : Nat) : R :=
  ∑ U ∈ range (2 ^ k), if U &&& S = U then f U * g (S ^^^ U) else 0

theorem subSum_sum (k : Nat) (h : Nat → Nat → R) (m S : Nat) :
    subSum k 1 (fun T => ∑ e ∈ range m, h e T) S = ∑ e ∈ range m, subSum k 1 (h e) S := by
  unfold subSum
  rw [sum_comm]
  refine sum_congr rfl (fun T _ => ?_)
  split_ifs
  · rw [mul_sum]
  · simp

theorem parts_conv {k d : Nat} (f g : Nat → R) {S : Nat} (hS : S < 2 ^ k) (hd : pc k S = d) :
    ∑ e ∈ range (d + 1), conv (2 ^ k) (· ||| ·) (part k e f) (part k (d - e) g) S = disj k f g S := by
  unfold conv disj
  rw [sum_comm]
  refine sum_congr rfl (fun U hU => ?_)
  have hU := mem_range.mp hU
  rw [sum_comm]
  -- one `e` at most
  have h1 : ∀ W ∈ range (2 ^ k), (∑ e ∈ range (d + 1), if U ||| W = S then part k e f U * part k (d - e) g W else 0) =
      if U &&& S = U ∧ W = S ^^^ U then f U * g W else 0 := by
    intro W _
    rw [if_congr (split_iff hU).symm rfl rfl]
    by_cases hor : U ||| W = S
    · simp only [hor, if_true, true_and]
      have hle := pc_or_and k U W
      rw [hor] at hle
      by_cases hs : pc k U + pc k W = pc k S
      · rw [if_pos hs, sum_eq_single (pc k U)]
        · unfold part; rw [if_pos rfl, if_pos (by omega)]
        · intro e _ he; unfold part; rw [if_neg (Ne.symm he), zero_mul]
        · intro he; exact absurd (mem_range.mpr (by omega)) he
      · rw [if_neg hs]
        refine sum_eq_zero (fun e he => ?_)
        unfold part
        by_cases c : pc k U = e
        · rw [if_neg (show ¬ pc k W = d - e by have := mem_range.mp he; omega), mul_zero]
        · rw [if_neg c, zero_mul]
    · simp [hor]
  rw [sum_congr rfl h1]
  by_cases c : U &&& S = U
  · simp only [c, true_and, if_true]
    rw [sum_ite_eq' , if_pos (mem_range.mpr (xor_lt hS hU))]
  · simp [c]

theorem ranked_inv {k d : Nat} (f g p : Nat → R)
    (hp : ∀ U < 2 ^ k, p U = ∑ e ∈ range (d + 1), subSum k 1 (part k e f) U * subSum k 1 (part k (d - e) g) U)
    {S : Nat} (hS : S < 2 ^ k) (hd : pc k S = d) : subSum k (-1) p S = disj k f g S := by
  rw [subSum_inv (f := fun T => ∑ e ∈ range (d + 1), conv (2 ^ k) (· ||| ·) (part k e f) (part k (d - e) g) T) ?_ hS]
  · exact parts_conv f g hS hd
  · intro U hU
    rw [hp U hU, subSum_sum]
    exact sum_congr rfl (fun e _ => (subSum_conv _ _ _).symm)

end Proofs.SubsetConvolutionMath
