import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Formal power series modulo `x^n` (library/fps/formal_power_series.hpp)

A series modulo `x^n` is a polynomial up to multiples of `X^n` (`EqM n P Q`). `IsInv`, `IsLog`, `IsExp` are the
relations computed by `fps_inv`, `fps_log`, `fps_exp`; `inv_step` and `exp_step` are the Newton steps, and
`log_of_exp` says that the logarithm of the exponential of `f` is `f`. -/

open Polynomial

namespace Proofs.FpsMath

variable {F : Type} [Field F]

/-- Equal modulo `x^n`. -/
def EqM (n : Nat) (P Q : F[X]) : Prop := X ^ n ∣ P - Q

theorem EqM.refl (n : Nat) (P : F[X]) : EqM n P P := by simp [EqM]

theorem EqM.symm {n : Nat} {P Q : F[X]} (h : EqM n P Q) : EqM n Q P := by
  have := (dvd_neg (a := (X : F[X]) ^ n)).2 h
  rwa [neg_sub] at this

theorem EqM.trans {n : Nat} {P Q R : F[X]} (h : EqM n P Q) (h' : EqM n Q R) : EqM n P R := by
  have := dvd_add h h'
  rwa [sub_add_sub_cancel] at this

theorem EqM.mul {n : Nat} {P Q P' Q' : F[X]} (h : EqM n P Q) (h' : EqM n P' Q') : EqM n (P * P') (Q * Q') := by
  have h3 := dvd_add (h.mul_right P') (h'.mul_left Q)
  have e : P * P' - Q * Q' = (P - Q) * P' + Q * (P' - Q') := by ring
  unfold EqM; rw [e]; exact h3

theorem EqM.sub {n : Nat} {P Q P' Q' : F[X]} (h : EqM n P Q) (h' : EqM n P' Q') : EqM n (P - P') (Q - Q') := by
  have h3 := dvd_sub h h'
  have e : P - P' - (Q - Q') = P - Q - (P' - Q') := by ring
  unfold EqM; rw [e]; exact h3

theorem EqM.mono {n m : Nat} (hm : m ≤ n) {P Q : F[X]} (h : EqM n P Q) : EqM m P Q := (pow_dvd_pow X hm).trans h

theorem eqM_iff {n : Nat} {P Q : F[X]} : EqM n P Q ↔ ∀ k < n, P.coeff k = Q.coeff k := by
  unfold EqM
  rw [X_pow_dvd_iff]
  simp only [coeff_sub, sub_eq_zero]

theorem EqM.deriv {n : Nat} {P Q : F[X]} (h : EqM n P Q) : EqM (n - 1) (derivative P) (derivative Q) := by
  rw [eqM_iff] at h ⊢
  intro k hk
  rw [coeff_derivative, coeff_derivative, h (k + 1) (by omega)]

/-- A series with constant term 0 is determined by its derivative. -/
theorem EqM.of_deriv {n : Nat} {P Q : F[X]} (hn : ∀ k, 0 < k → k < n → (k : F) ≠ 0) (h0 : P.coeff 0 = Q.coeff 0)
    (h : EqM (n - 1) (derivative P) (derivative Q)) : EqM n P Q := by
  rw [eqM_iff] at h ⊢
  intro k hk
  cases k with
  | zero => exact h0
  | succ k =>
    have h := h k (by omega)
    rw [coeff_derivative, coeff_derivative] at h
    have hk := hn (k + 1) (by omega) hk
    push_cast at hk
    exact mul_right_cancel₀ hk h

/-- A factor with a nonzero constant term can be cancelled. -/
theorem EqM.cancel {n : Nat} {P Q G : F[X]} (hG : G.coeff 0 ≠ 0) (h : EqM n (P * G) (Q * G)) : EqM n P Q := by
  have hc : IsCoprime ((X : F[X]) ^ n) G := by
    refine IsCoprime.pow_left ?_
    refine ⟨-(divX G) * C (G.coeff 0)⁻¹, C (G.coeff 0)⁻¹, ?_⟩
    have e := divX_mul_X_add G
    have e2 : C (G.coeff 0)⁻¹ * C (G.coeff 0) = (1 : F[X]) := by rw [← C_mul, inv_mul_cancel₀ hG, C_1]
    linear_combination (-C (G.coeff 0)⁻¹) * e + e2
  unfold EqM at h ⊢
  rw [← sub_mul] at h
  exact hc.dvd_of_dvd_mul_right h

/-- `R = 1 / f` modulo `x^n`. -/
def IsInv (n : Nat) (f R : F[X]) : Prop := EqM n (f * R) 1

/-- `R = log f` modulo `x^n`: constant term 0 and derivative `f' / f`. -/
def IsLog (n : Nat) (f R : F[X]) : Prop := R.coeff 0 = 0 ∧ EqM (n - 1) (derivative R * f) (derivative f)

/-- `R = exp f` modulo `x^n`: constant term 1 and `R' = f' R`. -/
def IsExp (n : Nat) (f R : F[X]) : Prop := R.coeff 0 = 1 ∧ EqM (n - 1) (derivative R) (derivative f * R)

theorem inv_step {L : Nat} {f g a d h : F[X]} (hg : IsInv L f g) (ha : EqM (2 * L) a f)
    (hd : EqM (2 * L) d (2 - a * g)) (hh : EqM (2 * L) h (g * d)) : IsInv (2 * L) f h := by
  have h1 : EqM (2 * L) d (2 - f * g) := hd.trans ((EqM.refl _ _).sub (ha.mul (EqM.refl _ _)))
  have h2 : EqM (2 * L) (f * h) (f * (g * (2 - f * g))) :=
    (EqM.refl _ _).mul (hh.trans ((EqM.refl _ _).mul h1))
  refine h2.trans ?_
  have h3 := mul_dvd_mul hg hg
  rw [← pow_add, ← two_mul] at h3
  have e : f * (g * (2 - f * g)) - 1 = -((f * g - 1) * (f * g - 1)) := by ring
  unfold EqM; rw [e, dvd_neg]; exact h3

theorem log_of {n : Nat} {f g d R : F[X]} (hg : IsInv n f g) (h0 : R.coeff 0 = 0)
    (hd : EqM (n - 1) d (derivative f)) (hR : EqM (n - 1) (derivative R) (d * g)) : IsLog n f R := by
  refine ⟨h0, ?_⟩
  have h1 : EqM (n - 1) (derivative R * f) (derivative f * g * f) :=
    (hR.trans (hd.mul (EqM.refl _ _))).mul (EqM.refl _ _)
  refine h1.trans ?_
  have h2 := (EqM.refl (n - 1) (derivative f)).mul (EqM.mono (Nat.sub_le n 1) hg)
  rw [mul_one] at h2
  rwa [mul_assoc, mul_comm g f]

theorem coeff_zero_of_eqM {n : Nat} (hn : 0 < n) {P Q : F[X]} (h : EqM n P Q) : P.coeff 0 = Q.coeff 0 :=
  eqM_iff.1 h 0 hn

theorem exp_step {L : Nat} (hL : 0 < L) {f g l h : F[X]} (hn : ∀ k, 0 < k → k < L → (k : F) ≠ 0)
    (hf : f.coeff 0 = 0) (hg : IsExp L f g) (hl : IsLog (2 * L) g l) (hh : EqM (2 * L) h (g * (1 + f - l))) :
    IsExp (2 * L) f h := by
  obtain ⟨g0, g1⟩ := hg
  obtain ⟨l0, l1⟩ := hl
  have hg0 : g.coeff 0 ≠ 0 := by rw [g0]; exact one_ne_zero
  -- f and l agree modulo x^L
  have he : EqM L f l := by
    refine EqM.of_deriv hn (by rw [hf, l0]) ?_
    exact EqM.cancel hg0 (g1.symm.trans (EqM.mono (by omega) l1).symm)
  have he' := he.deriv
  refine ⟨?_, ?_⟩
  · rw [coeff_zero_of_eqM (by omega) hh, mul_coeff_zero, coeff_sub, coeff_add, hf, l0, g0]; simp
  · refine hh.deriv.trans (EqM.trans ?_ ((EqM.refl _ _).mul (EqM.mono (Nat.sub_le _ 1) hh.symm)))
    have h3 := (mul_dvd_mul he he').mul_left g
    rw [← pow_add, show L + (L - 1) = 2 * L - 1 by omega] at h3
    have h4 := l1.mul_right (1 + f - l)
    have h5 := dvd_add (dvd_neg.2 h3) (dvd_neg.2 h4)
    unfold EqM
    refine h5.trans (dvd_of_eq ?_)
    rw [derivative_mul, derivative_sub, derivative_add, derivative_one]
    ring

/-- The logarithm is unique. -/
theorem log_unique {n : Nat} {f R R' : F[X]} (hn : ∀ k, 0 < k → k < n → (k : F) ≠ 0) (hf : f.coeff 0 ≠ 0)
    (h : IsLog n f R) (h' : IsLog n f R') : EqM n R R' :=
  EqM.of_deriv hn (by rw [h.1, h'.1]) (EqM.cancel hf (h.2.trans h'.2.symm))

/-- `log (exp f) = f` modulo `x^n`. -/
theorem log_of_exp {n : Nat} {f g R : F[X]} (hn : ∀ k, 0 < k → k < n → (k : F) ≠ 0) (hf : f.coeff 0 = 0)
    (hg : IsExp n f g) (hR : IsLog n g R) : EqM n R f :=
  log_unique hn (by rw [hg.1]; exact one_ne_zero) hR ⟨hf, hg.2.symm⟩

/-- The exponential is unique. -/
theorem exp_unique {n : Nat} {f R R' : F[X]} (hn : ∀ k, 0 < k → k < n → (k : F) ≠ 0)
    (h : IsExp n f R) (h' : IsExp n f R') : EqM n R R' := by
  have h0 : R.coeff 0 ≠ 0 := by rw [h.1]; exact one_ne_zero
  have h0' : R'.coeff 0 ≠ 0 := by rw [h'.1]; exact one_ne_zero
  rw [eqM_iff]
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    cases k with
    | zero => rw [h.1, h'.1]
    | succ k =>
      have a := eqM_iff.1 h.2 k (by omega)
      have b := eqM_iff.1 h'.2 k (by omega)
      rw [coeff_derivative] at a b
      have c : (derivative f * R).coeff k = (derivative f * R').coeff k := by
        refine (eqM_iff (n := k + 1)).1 ((EqM.refl _ _).mul (eqM_iff.2 (fun j hj => ih j hj (by omega)))) k (by omega)
      have hk0 := hn (k + 1) (by omega) hk
      push_cast at hk0
      exact mul_right_cancel₀ hk0 (by rw [a, b, c])

section Coeffs

/-- The polynomial with the coefficients `a 0 .. a (n - 1)`. -/
noncomputable def poly (a : Nat → F) (n : Nat) : F[X] := ∑ i ∈ Finset.range n, C (a i) * X ^ i

theorem coeff_poly (a : Nat → F) (n k : Nat) : (poly a n).coeff k = if k < n then a k else 0 := by
  unfold poly
  rw [finset_sum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp

/-- The coefficients of a product. -/
theorem coeff_poly_mul (a b : Nat → F) (n m k : Nat) : (poly a n * poly b m).coeff k =
    ∑ i ∈ Finset.range n, if i ≤ k ∧ k - i < m then a i * b (k - i) else 0 := by
  conv_lhs => rw [poly]
  rw [Finset.sum_mul, finset_sum_coeff]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  by_cases h : i ≤ k
  · rw [if_pos h, coeff_poly]
    by_cases h2 : k - i < m
    · rw [if_pos h2, if_pos ⟨h, h2⟩]
    · rw [if_neg h2, if_neg (fun c => h2 c.2), mul_zero]
  · rw [if_neg h, if_neg (fun c => h c.1), mul_zero]

end Coeffs

end Proofs.FpsMath
