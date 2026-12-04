import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith

/-! # Euler's totient by trial division (library/number_theory/euler_phi.hpp)

The loop state `PhiInv n m p res`: the processed part `n / m` is coprime to `m`, the prime factors of `m` are at least
`p`, and `res = φ(n / m) · m`. -/

namespace Proofs.PhiMath

/-- Loop state of `euler_phi`: `n0 = A · m` with `A` (the processed part) coprime to `m`, every prime factor of `m`
is at least `p`, and `res = φ(A) · m`. -/
def PhiInv (n0 m p res : Nat) : Prop :=
  1 ≤ m ∧ m ∣ n0 ∧ Nat.Coprime (n0 / m) m ∧ (∀ q, q.Prime → q ∣ m → p ≤ q) ∧ res = Nat.totient (n0 / m) * m

theorem phi_start {n0 : Nat} (h : 1 ≤ n0) : PhiInv n0 n0 2 n0 := by
  refine ⟨h, dvd_refl _, ?_, fun q hq _ => hq.two_le, ?_⟩
  · rw [Nat.div_self (by omega)]; exact Nat.coprime_one_left _
  · rw [Nat.div_self (by omega)]; simp

theorem phi_skip {n0 m p res : Nat} (h : PhiInv n0 m p res) (hp : ¬ p ∣ m) : PhiInv n0 m (p + 1) res := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, h2, h3, fun q hq hqm => ?_, h5⟩
  have := h4 q hq hqm
  rcases Nat.lt_or_ge p q with hlt | hge
  · omega
  · have : q = p := by omega
    subst this; exact absurd hqm hp

theorem phi_prime {n0 m p res : Nat} (h : PhiInv n0 m p res) (hp2 : 2 ≤ p) (hpm : p ∣ m) : p.Prime := by
  have hmin := Nat.minFac_prime (show p ≠ 1 by omega)
  have hle : p.minFac ≤ p := Nat.minFac_le (by omega)
  have hge := h.2.2.2.1 p.minFac hmin (dvd_trans (Nat.minFac_dvd p) hpm)
  have : p.minFac = p := by omega
  rw [← this]; exact hmin

/-- Removing all factors `p` from `m`. -/
theorem phi_div {n0 m p res e m' : Nat} (h : PhiInv n0 m p res) (hp : p.Prime) (he : 1 ≤ e) (hm : m = p ^ e * m')
    (hnd : ¬ p ∣ m') : PhiInv n0 m' (p + 1) (res - res / p) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hm' : 1 ≤ m' := by
    rcases Nat.eq_zero_or_pos m' with h0 | h0
    · rw [h0] at hm; omega
    · exact h0
  set A := n0 / m with hA
  have hn0 : n0 = A * m := (Nat.div_mul_cancel h2).symm
  have hA' : n0 / m' = A * p ^ e := by
    rw [hn0, hm, show A * (p ^ e * m') = (A * p ^ e) * m' by ring, Nat.mul_div_cancel _ (by omega)]
  have hcopA : Nat.Coprime A (p ^ e) := Nat.Coprime.coprime_dvd_right ⟨m', hm⟩ h3
  have hcopAm' : Nat.Coprime A m' := Nat.Coprime.coprime_dvd_right ⟨p ^ e, by rw [hm]; ring⟩ h3
  have hcoppm' : Nat.Coprime (p ^ e) m' := Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).mpr hnd)
  refine ⟨hm', ⟨A * p ^ e, by rw [hn0, hm]; ring⟩, ?_, fun q hq hqm' => ?_, ?_⟩
  · rw [hA']; exact Nat.Coprime.mul_left hcopAm' hcoppm'
  · have := h4 q hq (by rw [hm]; exact dvd_mul_of_dvd_right hqm' _)
    rcases Nat.lt_or_ge p q with hlt | hge
    · omega
    · have : q = p := by omega
      subst this; exact absurd hqm' hnd
  · rw [hA', Nat.totient_mul hcopA, Nat.totient_prime_pow hp (by omega), h5, hm]
    have hp1 : 1 ≤ p := hp.one_lt.le
    obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have hdiv : Nat.totient A * (p ^ (k + 1) * m') / p = Nat.totient A * (p ^ k * m') := by
      rw [show Nat.totient A * (p ^ (k + 1) * m') = Nat.totient A * (p ^ k * m') * p by ring]
      exact Nat.mul_div_cancel _ hp.pos
    rw [hdiv]
    have : Nat.totient A * (p ^ (k + 1) * m') = Nat.totient A * (p ^ k * m') * p := by ring
    rw [this, show Nat.totient A * (p ^ k * (p - 1)) * m' = Nat.totient A * (p ^ k * m') * (p - 1) by ring,
      Nat.mul_sub_one]

/-- After the loop (`m < p * p`): `m` is `1` or a prime, and the last step gives `φ(n0)`. -/
theorem phi_end {n0 m p res : Nat} (h : PhiInv n0 m p res) (hpm : m < p * p) :
    (if 1 < m then res - res / m else res) = Nat.totient n0 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  set A := n0 / m with hA
  have hn0 : n0 = A * m := (Nat.div_mul_cancel h2).symm
  split
  · rename_i hm1
    have hprime : m.Prime := by
      have hmin := Nat.minFac_prime (show m ≠ 1 by omega)
      have hge := h4 m.minFac hmin (Nat.minFac_dvd m)
      by_cases hnp : m.Prime
      · exact hnp
      exfalso
      have := Nat.minFac_sq_le_self (by omega) hnp
      have : p * p ≤ m.minFac * m.minFac := Nat.mul_le_mul hge hge
      nlinarith
    rw [hn0, Nat.totient_mul h3, Nat.totient_prime hprime, h5, Nat.mul_div_cancel _ (by omega), Nat.mul_sub_one]
  · have : m = 1 := by omega
    rw [hn0, h5, this]; simp

end Proofs.PhiMath
