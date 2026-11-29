import Proofs.Cpp.Tree.Init
import Proofs.Cpp.TreeAncestor

/-! # `Tree::ancestor`, `Tree::lowest_common_ancestor`, `Tree::distance` (library/tree/tree.hpp)

The ancestor table `ancestor_` is `doubling(parent_[root_], max(n - 1, 1))`: row `k` maps `x` to `f^(2^k) x` for the
parent function `f`. `ancestor(v, i)` reads the rows of the set bits of `i` and returns `f^i v` (`ancestor_spec`,
for any table of this form). -/

open Std.Do Proofs.Cpp Proofs.Cpp.Gen

namespace Proofs.Cpp.Tree

/-- `i & 2^k` is nonzero exactly when bit `k` of `i` is set. -/
theorem land_pow (I K : Nat) : Cpp.land (I : Int) ((2 ^ K : Nat) : Int) ≠ 0 ↔ I / 2 ^ K % 2 = 1 := by
  have h : I &&& 2 ^ K = if I / 2 ^ K % 2 = 1 then 2 ^ K else 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_two_pow]
    split
    · rename_i hb
      by_cases hik : K = i
      · subst hik; simp [Nat.testBit_eq_decide_div_mod_eq, hb]
      · simp [hik, Nat.testBit_two_pow_of_ne hik]
    · rename_i hb
      by_cases hik : K = i
      · subst hik; simp [Nat.testBit_eq_decide_div_mod_eq, hb]
      · simp [hik]
  show (Int.ofNat (I &&& 2 ^ K)) ≠ 0 ↔ _
  rw [h]; split
  · rename_i hb; simp [hb]
  · rename_i hb; simp [hb]

/-- The bit tests `i & 2^k ≠ 0` and `(i / 2^k) % 2 = 1` agree. -/
theorem land_bit (I K : Nat) :
    decide (Cpp.land (I : Int) ((2 ^ K : Nat) : Int) ≠ 0) = decide (mod (div (I : Int) ((2 ^ K : Nat) : Int)) 2 = 1) := by
  rw [TreeAncestor.bit_eq]
  have := land_pow I K
  by_cases h : I / 2 ^ K % 2 = 1
  · simp [h] at this ⊢; exact this
  · simp [h] at this ⊢; rw [this]; simp; have := Nat.mod_lt (I / 2 ^ K) (by norm_num : 2 > 0); exact_mod_cast (by omega : I / 2 ^ K % 2 = 0)

/-- `ancestor(v, i) = f^i(v)` when the ancestor table is the doubling table of `f` (a map of `[0, n)` into
itself); `bitWidth i + 2` steps. -/
theorem ancestor_spec {Cost E : Type} (g : cp.Tree Cost E) (f : Int → Int) (n v i : Int)
    (hf : ∀ x, 0 ≤ x → x < n → 0 ≤ f x ∧ f x < n) (hv : 0 ≤ v ∧ v < n) (hi : 0 ≤ i) (hi2 : i < 2 ^ 30)
    (htab : TreeAncestor.TabOK g.ancestor_ f n i.toNat) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.Tree.ancestor g v i
    ⦃⇓ r c => ⌜r = f^[i.toNat] v ∧ c = t0 + 2 + bitWidth i.toNat⌝⦄ := by
  obtain ⟨I, rfl⟩ := Int.eq_ofNat_of_zero_le hi
  have hw : bitWidth I ≤ 30 := bitWidth_lt_pow I 30 (by exact_mod_cast hi2)
  clear hi hi2
  simp only [Int.toNat_natCast] at *
  mvcgen [cp.Tree.ancestor]
  case inv =>
    exact ⟨fun ⟨w, k, j⟩ c => ⌜0 ≤ k ∧ j = 2 ^ k.toNat ∧ k.toNat ≤ bitWidth I ∧
             w = f^[I % 2 ^ k.toNat] v ∧ 0 ≤ w ∧ w < n ∧ c = t0 + 1 + k.toNat⌝,
           fun ⟨w, _, _⟩ c => ⌜w = f^[I] v ∧ c = t0 + 2 + bitWidth I⌝,
           fun ⟨_, k, _⟩ => bitWidth I - k.toNat⟩
  all_goals simp +zetaDelta [fuel, shl] at *
  · exact TreeAncestor.brk f v _ _ _ _ _ _ ‹_› ‹_›
  · rename_i b _ _ _ _ _ _ _ _ _ hinv hle hbit
    have hj : b.2.2 = ((2 ^ b.2.1.toNat : Nat) : Int) := by rw [hinv.2.1]; push_cast; rfl
    have hb : true = decide (mod (div (I : Int) ((2 ^ b.2.1.toNat : Nat) : Int)) 2 = 1) := by
      rw [← land_bit, eq_comm, decide_eq_true_eq, ← hj]; exact hbit
    have := TreeAncestor.cont g.ancestor_ f n v _ _ _ _ _ _ hf hv htab hinv hle true (by rw [hb, ← hj])
    simpa using this
  · rename_i b _ _ _ _ _ _ _ _ hinv hle hbit
    have hj : b.2.2 = ((2 ^ b.2.1.toNat : Nat) : Int) := by rw [hinv.2.1]; push_cast; rfl
    have hb : false = decide (mod (div (I : Int) ((2 ^ b.2.1.toNat : Nat) : Int)) 2 = 1) := by
      rw [← land_bit, eq_comm, decide_eq_false_iff_not, ← hj]; simpa using hbit
    have := TreeAncestor.cont g.ancestor_ f n v _ _ _ _ _ _ hf hv htab hinv hle false (by rw [hb, ← hj])
    simpa using this
  · exact ⟨⟨by simp [Nat.mod_one], hv.1, hv.2, ‹_›⟩, by omega⟩
  · exact ‹_ ∧ _›

end Proofs.Cpp.Tree
