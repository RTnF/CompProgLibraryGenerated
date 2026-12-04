import Mathlib.Data.List.Pairwise
import Mathlib.Data.List.Range
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Divisors by trial division (library/number_theory/divisors_trial.hpp)

`small n k`: the divisors `x ≤ k` of `n`; `large n k`: their co-divisors `n / x` with `x ≠ n / x`. When
`k² ≤ n < (k+1)²`, `small ++ reverse large` lists exactly the divisors in increasing order. -/

namespace Proofs.DivisorsMath

/-- The divisors `x ≤ k` of `n` (`x ≥ 1`), increasing. -/
def small (n k : Nat) : List Nat := (List.range' 1 k).filter (fun x => x ∣ n)

/-- The co-divisors `n / x` of the divisors `x ≤ k` with `x ≠ n / x`, in the order of `x`. -/
def large (n k : Nat) : List Nat := ((List.range' 1 k).filter (fun x => x ∣ n ∧ x ≠ n / x)).map (n / ·)

theorem small_succ (n k : Nat) : small n (k + 1) = small n k ++ (if k + 1 ∣ n then [k + 1] else []) := by
  unfold small; rw [List.range'_concat, List.filter_append, show 1 + 1 * k = k + 1 by omega]
  congr 1; by_cases h : k + 1 ∣ n <;> simp [h]

theorem large_succ (n k : Nat) :
    large n (k + 1) = large n k ++ (if k + 1 ∣ n ∧ k + 1 ≠ n / (k + 1) then [n / (k + 1)] else []) := by
  unfold large; rw [List.range'_concat, List.filter_append, List.map_append, show 1 + 1 * k = k + 1 by omega]
  congr 1; by_cases h : k + 1 ∣ n ∧ k + 1 ≠ n / (k + 1) <;> simp [h]

theorem mem_small {n k x : Nat} : x ∈ small n k ↔ 1 ≤ x ∧ x ≤ k ∧ x ∣ n := by
  unfold small; simp only [List.mem_filter, List.mem_range'_1, decide_eq_true_eq]; omega

theorem mem_large {n k y : Nat} : y ∈ large n k ↔ ∃ x, 1 ≤ x ∧ x ≤ k ∧ x ∣ n ∧ x ≠ n / x ∧ y = n / x := by
  unfold large; simp only [List.mem_map, List.mem_filter, List.mem_range'_1, Bool.and_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', decide_eq_false_iff_not]
  constructor
  · rintro ⟨x, ⟨⟨h1, h2⟩, h3, h4⟩, rfl⟩; exact ⟨x, by omega, by omega, h3, h4, rfl⟩
  · rintro ⟨x, h1, h2, h3, h4, rfl⟩; exact ⟨x, ⟨⟨by omega, by omega⟩, h3, h4⟩, rfl⟩

theorem sorted_small (n k : Nat) : (small n k).Pairwise (· < ·) := by
  unfold small; exact (List.pairwise_lt_range' (s := 1) (n := k)).filter _

theorem sorted_large {n k : Nat} (hn : 1 ≤ n) : (large n k).Pairwise (· > ·) := by
  unfold large
  rw [List.pairwise_map]
  refine ((List.pairwise_lt_range' (s := 1) (n := k)).filter _).imp_of_mem (fun {a b} ha hb hab => ?_)
  simp only [List.mem_filter, decide_eq_true_eq] at ha hb
  obtain ⟨-, ⟨qa, hqa⟩, -⟩ := ha
  obtain ⟨-, ⟨qb, hqb⟩, -⟩ := hb
  have ha0 : 0 < a := by
    rcases Nat.eq_zero_or_pos a with h | h
    · subst h; simp at hqa; omega
    · exact h
  have e1 : n / a = qa := by rw [hqa, Nat.mul_div_cancel_left _ ha0]
  have e2 : n / b = qb := by rw [hqb, Nat.mul_div_cancel_left _ (by omega)]
  rw [e1, e2]
  show qb < qa
  by_cases h' : qb < qa
  · exact h'
  have h : qa ≤ qb := by omega
  exfalso
  have hqb0 : 0 < qb := by
    rcases Nat.eq_zero_or_pos qb with h0 | h0
    · rw [h0] at hqb; omega
    · exact h0
  have : a * qa < b * qb := Nat.mul_lt_mul_of_lt_of_le hab h hqb0
  omega

/-- After the loop (`(k + 1)² > n`, every `x ≤ k` has `x² ≤ n`): the small divisors followed by the reversed large
ones are exactly the divisors, increasing. -/
theorem result_mem {n k : Nat} (hn : 1 ≤ n) (hk : k * k ≤ n) (hk1 : n < (k + 1) * (k + 1)) (y : Nat) :
    y ∈ small n k ++ (large n k).reverse ↔ 1 ≤ y ∧ y ∣ n := by
  rw [List.mem_append, List.mem_reverse, mem_small, mem_large]
  constructor
  · rintro (⟨h1, -, h3⟩ | ⟨x, h1, -, ⟨q, hq⟩, -, rfl⟩)
    · exact ⟨h1, h3⟩
    · have hq0 : n / x = q := by rw [hq, Nat.mul_div_cancel_left _ (by omega)]
      rw [hq0]
      refine ⟨?_, ⟨x, by rw [hq, Nat.mul_comm]⟩⟩
      rcases Nat.eq_zero_or_pos q with h0 | h0
      · rw [h0] at hq; omega
      · exact h0
  · rintro ⟨h1, ⟨q, hq⟩⟩
    by_cases hyk : y ≤ k
    · exact Or.inl ⟨h1, hyk, ⟨q, hq⟩⟩
    · right
      have hq0 : 0 < q := by
        rcases Nat.eq_zero_or_pos q with h0 | h0
        · rw [h0] at hq; omega
        · exact h0
      have hqk : q ≤ k := by
        by_cases hc : q ≤ k
        · exact hc
        exfalso
        have : (k + 1) * (k + 1) ≤ y * q := Nat.mul_le_mul (by omega) (by omega)
        omega
      have hnq : n / q = y := by rw [hq, Nat.mul_div_cancel _ hq0]
      refine ⟨q, hq0, hqk, ⟨y, by rw [hq, Nat.mul_comm]⟩, ?_, hnq.symm⟩
      rw [hnq]; intro e; subst e; omega

theorem result_sorted {n k : Nat} (hn : 1 ≤ n) (hk : k * k ≤ n) :
    (small n k ++ (large n k).reverse).Pairwise (· < ·) := by
  rw [List.pairwise_append]
  refine ⟨sorted_small n k, ?_, fun a ha b hb => ?_⟩
  · rw [List.pairwise_reverse]; exact (sorted_large hn).imp (fun h => h)
  · rw [mem_small] at ha
    rw [List.mem_reverse, mem_large] at hb
    obtain ⟨h1, h2, -⟩ := ha
    obtain ⟨x, hx1, hx2, ⟨q, hq⟩, hne, rfl⟩ := hb
    have hq0 : n / x = q := by rw [hq, Nat.mul_div_cancel_left _ (by omega)]
    rw [hq0]; rw [hq0] at hne
    -- `x < q` since `x ≠ q` and `x² ≤ k² ≤ n = x q`; and `a ≤ k`, `a < q`
    have hxk : x * x ≤ n := le_trans (Nat.mul_le_mul hx2 hx2) hk
    have hxq : x < q := by
      rcases Nat.lt_or_ge x q with h | h
      · exact h
      · exfalso
        have : x * q ≤ x * x := Nat.mul_le_mul_left _ h
        have hq' : x * x = x * q := by omega
        exact hne (Nat.eq_of_mul_eq_mul_left (by omega) hq')
    by_cases hc : a < q
    · exact hc
    exfalso
    have hqa : q ≤ a := by omega
    have h1' : x * q < q * q := Nat.mul_lt_mul_of_pos_right hxq (by omega)
    have h2' : q * q ≤ a * a := Nat.mul_le_mul hqa hqa
    have h3' : a * a ≤ k * k := Nat.mul_le_mul h2 h2
    omega

end Proofs.DivisorsMath
