import Proofs.Math.FpsMath

/-! # The number of the subsets with a given sum (the mathematics of `cp::subset_sum`)

The generating function `∏ (1 + X ^ w i)` has the number of the subsets of sum `t` as the coefficient of `X ^ t`
(`coeff_gen`), and its logarithmic derivative is the sum of the series `k X^(k-1) - k X^(2k-1) + ...`
(`gen_deriv`). -/

open Polynomial Proofs.FpsMath

namespace Proofs.Math.SubsetSum

/-- The number of the subsets of the indices `0, ..., N - 1` with the sum `t`. -/
def count (w : Nat → Nat) (N t : Nat) : Nat := ((Finset.range N).powerset.filter (fun T => ∑ i ∈ T, w i = t)).card

variable {F : Type} [Field F]

/-- `∏ (1 + X ^ w i)`. -/
noncomputable def gen (w : Nat → Nat) (N : Nat) : F[X] := ∏ i ∈ Finset.range N, (1 + X ^ w i)

theorem coeff_gen (w : Nat → Nat) (N t : Nat) : (gen w N : F[X]).coeff t = (count w N t : F) := by
  classical
  unfold gen count
  rw [Finset.prod_one_add, finset_sum_coeff]
  simp only [Finset.prod_pow_eq_pow_sum, coeff_X_pow]
  rw [Finset.sum_boole]
  congr 2
  exact Finset.filter_congr (fun T _ => eq_comm)

/-- The coefficient of `X ^ (y - 1)` in the derivative of `log (1 + X ^ k)`. -/
def D (k y : Nat) : F := if k ∣ y then (if y / k % 2 = 1 then (k : F) else -(k : F)) else 0

theorem D_big {k y : Nat} (hy : 0 < y) (h : y < k ∨ k = 0) : (D k y : F) = 0 := by
  unfold D
  rw [if_neg]
  rintro hd
  rcases h with h | h
  · have := Nat.le_of_dvd hy hd; omega
  · subst h; have := Nat.eq_zero_of_zero_dvd hd; omega

theorem factor {k : Nat} (hk : 1 ≤ k) (n : Nat) :
    EqM n (derivative (1 + X ^ k : F[X])) (poly (fun i => D k (i + 1)) n * (1 + X ^ k)) := by
  rw [eqM_iff]
  intro i hi
  have hl : (derivative (1 + X ^ k : F[X])).coeff i = if i + 1 = k then (k : F) else 0 := by
    rw [coeff_derivative, coeff_add, coeff_X_pow, coeff_one, if_neg (by omega), zero_add]
    split
    · rename_i h; rw [one_mul, ← h]; push_cast; rfl
    · rw [zero_mul]
  rw [hl, mul_add, mul_one, coeff_add, coeff_mul_X_pow', coeff_poly, coeff_poly, if_pos hi]
  by_cases h : k ≤ i
  · rw [if_neg (by omega), if_pos h, if_pos (by omega)]
    have e : i + 1 = (i - k + 1) + k := by omega
    unfold D
    rw [e, Nat.add_div_right _ (by omega)]
    by_cases hd : k ∣ i - k + 1
    · rw [if_pos (Nat.dvd_add hd (dvd_refl k)), if_pos hd]
      rcases Nat.mod_two_eq_zero_or_one ((i - k + 1) / k) with c | c
      · rw [if_pos (by omega), if_neg (by omega)]; ring
      · rw [if_neg (by omega), if_pos (by omega)]; ring
    · rw [if_neg (fun hc => hd ((Nat.dvd_add_iff_left (dvd_refl k)).mpr hc)), if_neg hd, add_zero]
  · rw [if_neg h, add_zero]
    unfold D
    by_cases c : i + 1 = k
    · rw [if_pos c, if_pos (by rw [c]), c, Nat.div_self (by omega), if_pos (by omega)]
    · rw [if_neg c, if_neg (fun hd => by have := Nat.le_of_dvd (by omega) hd; omega)]

theorem gen_deriv (w : Nat → Nat) (n N : Nat) (hw : ∀ i < N, 1 ≤ w i) :
    EqM n (derivative (gen w N : F[X])) ((∑ i ∈ Finset.range N, poly (fun x => D (w i) (x + 1)) n) * gen w N) := by
  induction N with
  | zero => unfold gen; simp [EqM]
  | succ N ih =>
    have h1 := ih (fun i hi => hw i (by omega))
    have h2 := factor (F := F) (hw N (by omega)) n
    have e : (gen w (N + 1) : F[X]) = gen w N * (1 + X ^ w N) := by unfold gen; rw [Finset.prod_range_succ]
    rw [e, derivative_mul, Finset.sum_range_succ]
    have g1 := h1.mul (EqM.refl n (1 + X ^ w N : F[X]))
    have g2 := (EqM.refl n (gen w N : F[X])).mul h2
    have h3 := dvd_add g1 g2
    unfold EqM
    convert h3 using 1
    ring

theorem gen_zero (w : Nat → Nat) (N : Nat) (hw : ∀ i < N, 1 ≤ w i) : (gen w N : F[X]).coeff 0 = 1 := by
  unfold gen
  rw [coeff_zero_eq_eval_zero, eval_prod]
  refine Finset.prod_eq_one (fun i hi => ?_)
  have := hw i (Finset.mem_range.mp hi)
  simp [zero_pow (show w i ≠ 0 by omega)]

/-- The exponential of a series with the right derivative. -/
theorem exp_gen {f R : F[X]} (w : Nat → Nat) (n N : Nat) (hw : ∀ i < N, 1 ≤ w i) (hn : ∀ k, 0 < k → k < n → (k : F) ≠ 0)
    (hf : ∀ i, i + 1 < n → (derivative f).coeff i = ∑ j ∈ Finset.range N, D (w j) (i + 1))
    (hR : IsExp n f R) (t : Nat) (ht : t < n) : R.coeff t = (count w N t : F) := by
  have hE : IsExp n f (gen w N) := by
    refine ⟨gen_zero w N hw, (gen_deriv w (n - 1) N hw).trans ?_⟩
    refine EqM.mul (EqM.symm ?_) (EqM.refl _ _)
    rw [eqM_iff]
    intro i hi
    rw [hf i (by omega), finset_sum_coeff]
    exact Finset.sum_congr rfl (fun j _ => by rw [coeff_poly, if_pos hi])
  rw [← coeff_gen]
  exact eqM_iff.mp (exp_unique hn hR hE) t ht

end Proofs.Math.SubsetSum
