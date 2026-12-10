import Proofs.Math.FpsMath

/-! # Linear recurrences (library/fps/linear_recurrence.hpp)

`Series q p s k`: the series `s` is `p / q` up to `x^k`. `series_exists` says that there is one. `half_step` is the step
of Bostan and Mori: `s_{2n+b}` is the series of the even coefficients of `q(x) q(-x)` and the coefficients
`2 n + b` of `p(x) q(-x)`. -/

open Polynomial Proofs.FpsMath

namespace Proofs.LrecMath

variable {F : Type} [Field F]

/-- `q s = p` up to the coefficient of `x^k`. -/
def Series (q p s : Nat → F) (k : Nat) : Prop := ∀ n ≤ k, ∑ i ∈ Finset.range (n + 1), q i * s (n - i) = p n

theorem series_exists (q p : Nat → F) (hq : q 0 ≠ 0) (k : Nat) : ∃ s, Series q p s k := by
  induction k with
  | zero =>
    refine ⟨fun _ => (q 0)⁻¹ * p 0, fun n hn => ?_⟩
    have : n = 0 := by omega
    subst this
    rw [Finset.sum_range_one, mul_inv_cancel_left₀ hq]
  | succ k ih =>
    obtain ⟨s, hs⟩ := ih
    refine ⟨fun x => if x = k + 1 then (q 0)⁻¹ * (p (k + 1) - ∑ i ∈ Finset.range (k + 1), q (i + 1) * s (k - i)) else s x,
      fun n hn => ?_⟩
    by_cases e : n = k + 1
    · subst e
      rw [Finset.sum_range_succ', Nat.sub_zero]
      dsimp only
      rw [if_pos rfl, mul_inv_cancel_left₀ hq]
      rw [Finset.sum_congr rfl (g := fun i => q (i + 1) * s (k - i)) (fun i _ => by
        rw [if_neg (by omega), show k + 1 - (i + 1) = k - i by omega])]
      ring
    · rw [← hs n (by omega)]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      dsimp only
      rw [if_neg (by omega)]

theorem coeff_mul_range (A B : F[X]) (n : Nat) :
    (A * B).coeff n = ∑ i ∈ Finset.range (n + 1), A.coeff i * B.coeff (n - i) := by
  rw [coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => A.coeff i * B.coeff j) n

theorem series_iff (Q R : F[X]) (s : Nat → F) (k : Nat) :
    Series Q.coeff R.coeff s k ↔ EqM (k + 1) (Q * poly s (k + 1)) R := by
  rw [eqM_iff]
  have e : ∀ n ≤ k, (Q * poly s (k + 1)).coeff n = ∑ i ∈ Finset.range (n + 1), Q.coeff i * s (n - i) := by
    intro n hn
    rw [coeff_mul_range]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [coeff_poly, if_pos (by omega)]
  constructor
  · intro h n hn; rw [e n (by omega)]; exact h n (by omega)
  · intro h n hn; rw [← e n hn]; exact h n (by omega)

theorem sum_even (f : Nat → F) (hf : ∀ j, f (2 * j + 1) = 0) (n : Nat) :
    ∑ j ∈ Finset.range (2 * n), f j = ∑ i ∈ Finset.range n, f (2 * i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih, hf,
      Finset.sum_range_succ, add_zero]

theorem sum_even_lt (f : Nat → F) (hf : ∀ j, f (2 * j + 1) = 0) (n b : Nat) (hb : b < 2) :
    ∑ j ∈ Finset.range (2 * n + b + 1), f j = ∑ i ∈ Finset.range (n + 1), f (2 * i) := by
  by_cases e : b = 0
  · subst e
    rw [Nat.add_zero, Finset.sum_range_succ, sum_even f hf, Finset.sum_range_succ]
  · have : b = 1 := by omega
    subst this
    rw [show 2 * n + 1 + 1 = 2 * (n + 1) by ring, sum_even f hf]

/-- `q(x) q(-x)` has only even powers. -/
theorem odd_zero {Q R : F[X]} (h2 : (2 : F) ≠ 0) (hR : ∀ i, R.coeff i = if i % 2 = 0 then Q.coeff i else -Q.coeff i)
    (j : Nat) : (Q * R).coeff (2 * j + 1) = 0 := by
  have e := coeff_mul_range Q R (2 * j + 1)
  have e' := coeff_mul_range R Q (2 * j + 1)
  rw [mul_comm R Q] at e'
  have h : ∑ i ∈ Finset.range (2 * j + 1 + 1), Q.coeff i * R.coeff (2 * j + 1 - i) +
      ∑ i ∈ Finset.range (2 * j + 1 + 1), R.coeff i * Q.coeff (2 * j + 1 - i) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero (fun i hi => ?_)
    have := Finset.mem_range.1 hi
    rw [hR, hR]
    by_cases q : i % 2 = 0
    · rw [if_pos q, if_neg (by omega)]; ring
    · rw [if_neg q, if_pos (by omega)]; ring
  rw [← e, ← e', ← two_mul] at h
  exact (mul_eq_zero.1 h).resolve_left h2

theorem half_step {Q R P S P' Q' : F[X]} {k : Nat} (h2 : (2 : F) ≠ 0)
    (hR : ∀ i, R.coeff i = if i % 2 = 0 then Q.coeff i else -Q.coeff i) (hS : EqM (k + 1) (Q * S) P)
    (hP : ∀ i, P'.coeff i = (P * R).coeff (2 * i + k % 2)) (hQ : ∀ i, Q'.coeff i = (Q * R).coeff (2 * i)) :
    EqM (k / 2 + 1) (Q' * poly (fun i => S.coeff (2 * i + k % 2)) (k / 2 + 1)) P' := by
  rw [← series_iff]
  intro n hn
  have hS' := hS.mul (EqM.refl (k + 1) R)
  have e : Q * S * R = Q * R * S := by ring
  rw [e] at hS'
  rw [hP, ← eqM_iff.1 hS' (2 * n + k % 2) (by omega), coeff_mul_range,
    sum_even_lt _ (fun j => by rw [odd_zero h2 hR, zero_mul]) n (k % 2) (Nat.mod_lt _ (by omega))]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have := Finset.mem_range.1 hi
  rw [hQ, show 2 * n + k % 2 - 2 * i = 2 * (n - i) + k % 2 by omega]

/-- The generating function of a sequence with `s n = ∑ i < d, c i * s (n - 1 - i)` for `n ≥ d`. -/
theorem series_of_rec {Q A R : F[X]} {s c : Nat → F} {d : Nat} (hq0 : Q.coeff 0 = 1)
    (hq : ∀ i, Q.coeff (i + 1) = if i < d then -c i else 0) (hA : ∀ i < d, A.coeff i = s i)
    (hR : ∀ i, R.coeff i = if i < d then (A * Q).coeff i else 0)
    (hs : ∀ n, d ≤ n → s n = ∑ i ∈ Finset.range d, c i * s (n - 1 - i)) (k : Nat) :
    Series Q.coeff R.coeff s k := by
  intro n _
  rw [hR]
  split
  · rw [mul_comm, coeff_mul_range]
    exact Finset.sum_congr rfl (fun i _ => by rw [hA _ (by omega)])
  · next hn =>
    rw [Finset.sum_range_succ', hq0, one_mul, Nat.sub_zero, hs n (by omega)]
    have hsub : Finset.range d ⊆ Finset.range n := fun x hx => by
      have := Finset.mem_range.1 hx
      exact Finset.mem_range.2 (by omega)
    rw [← Finset.sum_subset hsub (fun x _ hx => by
      have := fun h => hx (Finset.mem_range.2 h)
      rw [hq, if_neg this, zero_mul]), ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero (fun i hi => ?_)
    rw [hq, if_pos (Finset.mem_range.1 hi), show n - (i + 1) = n - 1 - i by omega]
    ring

end Proofs.LrecMath
