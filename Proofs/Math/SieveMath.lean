import Mathlib.Data.Nat.Prime.Basic

/-! # The linear sieve (library/number_theory/sieve.hpp)

After the outer loop has handled `2 ≤ i < I`, entry `j` of the table is `minFac j` exactly when `Written I j`:
`2 ≤ j` and either `j < I`, or `j` is composite and `j / minFac j < I` (the composite `j` is written by
`i = j / minFac j` with the prime `p = minFac j ≤ minFac i`). Step `i` adds `i` itself when it is prime and the
products `p · i` for the primes `p ≤ minFac i` with `p · i ≤ N` (`written_succ`).
-/

namespace Proofs.SieveMath

/-- Entry `j` has been written after the outer loop handled `2 ≤ i < I`. -/
def Written (I j : Nat) : Prop := 2 ≤ j ∧ (j < I ∨ (¬ j.Prime ∧ j / j.minFac < I))

instance (I j : Nat) : Decidable (Written I j) := by unfold Written; infer_instance

theorem minFac_le_of_dvd' {a b : Nat} (ha : 2 ≤ a) (h : a ∣ b) (_hb : 0 < b) : b.minFac ≤ a.minFac :=
  Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega)).two_le (Nat.dvd_trans (Nat.minFac_dvd a) h)

/-- The product `p · i` with a prime `p ≤ minFac i` has least prime factor `p`. -/
theorem minFac_mul {p i : Nat} (hp : p.Prime) (hi : 2 ≤ i) (hpi : p ≤ i.minFac) : (p * i).minFac = p := by
  have h1 : (p * i).minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le (Nat.dvd_mul_right p i)
  have hq := Nat.minFac_prime (show p * i ≠ 1 by have := Nat.mul_le_mul hp.two_le hi; omega)
  rcases (Nat.Prime.dvd_mul hq).mp (Nat.minFac_dvd (p * i)) with h | h
  · exact (Nat.prime_dvd_prime_iff_eq hq hp).mp h
  · have := Nat.minFac_le_of_dvd hq.two_le h
    omega

/-- The composite `j` is `minFac j · (j / minFac j)` with `minFac j ≤ minFac (j / minFac j)`. -/
theorem composite_split {j : Nat} (hj : 2 ≤ j) (hnp : ¬ j.Prime) :
    2 ≤ j / j.minFac ∧ j.minFac * (j / j.minFac) = j ∧ j.minFac ≤ (j / j.minFac).minFac ∧ j / j.minFac < j := by
  have hp := Nat.minFac_prime (show j ≠ 1 by omega)
  have hmul := Nat.mul_div_cancel' (Nat.minFac_dvd j)
  have hq2 : 2 ≤ j / j.minFac := by
    by_contra h
    have : j / j.minFac ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp this with h0 | h1
    · rw [h0] at hmul; omega
    · rw [h1, Nat.mul_one] at hmul; exact hnp (hmul ▸ hp)
  refine ⟨hq2, hmul, ?_, Nat.div_lt_self (by omega) hp.one_lt⟩
  exact minFac_le_of_dvd' hq2 (Nat.div_dvd_of_dvd (Nat.minFac_dvd j)) (by omega)

theorem written_iff_zero (I : Nat) (hI : 2 ≤ I) : ¬ Written I I ↔ I.Prime := by
  unfold Written
  constructor
  · intro h
    by_contra hnp
    exact h ⟨hI, Or.inr ⟨hnp, (composite_split hI hnp).2.2.2⟩⟩
  · rintro hp ⟨-, h | ⟨hnp, -⟩⟩
    · omega
    · exact hnp hp

/-- Step `i` of the outer loop: the entries written after it are the old ones, `i` (if prime) and the products
`p · i` with a prime `p ≤ minFac i`. -/
theorem written_succ (i j : Nat) (hi : 2 ≤ i) :
    Written (i + 1) j ↔ Written i j ∨ (j = i) ∨ (∃ p, p.Prime ∧ p ≤ i.minFac ∧ j = p * i) := by
  unfold Written
  constructor
  · rintro ⟨hj, h | ⟨hnp, h⟩⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | h
      · exact Or.inl ⟨hj, Or.inl h⟩
      · exact Or.inr (Or.inl h)
    · rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | h
      · exact Or.inl ⟨hj, Or.inr ⟨hnp, h⟩⟩
      · right; right
        obtain ⟨_, hmul, hle, _⟩ := composite_split hj hnp
        refine ⟨j.minFac, Nat.minFac_prime (by omega), h ▸ hle, ?_⟩
        rw [← h, hmul]
  · rintro (⟨hj, h⟩ | rfl | ⟨p, hp, hpi, rfl⟩)
    · refine ⟨hj, ?_⟩
      rcases h with h | ⟨hnp, h⟩
      · exact Or.inl (by omega)
      · exact Or.inr ⟨hnp, by omega⟩
    · exact ⟨hi, Or.inl (by omega)⟩
    · have h2 := hp.two_le
      refine ⟨by have := Nat.mul_le_mul h2 hi; omega, Or.inr ⟨fun hpr => ?_, ?_⟩⟩
      · rcases (Nat.prime_mul_iff).mp hpr with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
      · rw [minFac_mul hp hi hpi, Nat.mul_div_cancel_left i hp.pos]; omega

/-- A prime `p ≤ minFac i` is at most `i`. -/
theorem le_of_le_minFac {p i : Nat} (hi : 2 ≤ i) (h : p ≤ i.minFac) : p ≤ i :=
  le_trans h (Nat.minFac_le (by omega))

/-- After the last step every `2 ≤ j ≤ N` is written. -/
theorem written_all {N j : Nat} (h2 : 2 ≤ j) (hj : j ≤ N) : Written (N + 1) j := ⟨h2, Or.inl (by omega)⟩

theorem minFac_eq_self_iff {x : Nat} (hx : 2 ≤ x) : x.minFac = x ↔ x.Prime :=
  ⟨fun h => h ▸ Nat.minFac_prime (by omega), fun h => h.minFac_eq⟩

end Proofs.SieveMath
