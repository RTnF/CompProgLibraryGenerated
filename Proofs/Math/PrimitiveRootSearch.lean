import Proofs.Math.PrimitiveRoot

/-! # The prime factor collection of `primitive_root_constexpr` (library/fps/convolution.hpp)

The function stores `2` and then the odd primes of `m - 1` found by trial division in a 20-element array; the bound
`prime_list_len` keeps the writes in range for `m < 2^31`. `prime_of_no_small_factor`: what remains after trial
division up to `√x` is `1` or a prime. -/

namespace Proofs.PrimitiveRoot

theorem prod_dvd_of_primes : ∀ (l : List Nat) (n : Nat), l.Nodup → (∀ p ∈ l, p.Prime ∧ p ∣ n) → l.prod ∣ n
  | [], _, _, _ => by simp
  | p :: l, n, hnd, h => by
    rw [List.nodup_cons] at hnd
    rw [List.prod_cons]
    have hp := h p List.mem_cons_self
    have ih := prod_dvd_of_primes l n hnd.2 (fun q hq => h q (List.mem_cons_of_mem _ hq))
    apply Nat.Coprime.mul_dvd_of_dvd_of_dvd _ hp.2 ih
    rw [Nat.coprime_list_prod_right_iff]
    intro q hq
    have hq' := h q (List.mem_cons_of_mem _ hq)
    exact (Nat.coprime_primes hp.1 hq'.1).2 (fun e => hnd.1 (e ▸ hq))

theorem three_pow_le_prod : ∀ (l : List Nat), (∀ p ∈ l, 3 ≤ p) → 3 ^ l.length ≤ l.prod
  | [], _ => by simp
  | p :: l, h => by
    simp only [List.length_cons, List.prod_cons, pow_succ]
    have h1 := three_pow_le_prod l (fun q hq => h q (List.mem_cons_of_mem _ hq))
    have h2 := h p List.mem_cons_self
    calc 3 ^ l.length * 3 ≤ l.prod * p := Nat.mul_le_mul h1 h2
      _ = p * l.prod := Nat.mul_comm _ _

/-- `2` followed by distinct odd primes dividing `n < 2^31`: at most 19 entries. -/
theorem prime_list_len (G : List Nat) (n : Nat) (hn : 0 < n) (hn31 : n < 2 ^ 31) (hnd : G.Nodup)
    (hG : ∀ p ∈ G, p.Prime ∧ p ∣ n ∧ p % 2 = 1) (h2 : 2 ∣ n) : G.length ≤ 18 := by
  have hd := prod_dvd_of_primes (2 :: G) n
    (List.nodup_cons.2 ⟨fun h => by have := (hG 2 h).2.2; omega, hnd⟩)
    (fun p hp => by
      rcases List.mem_cons.1 hp with rfl | hp
      · exact ⟨Nat.prime_two, h2⟩
      · exact ⟨(hG p hp).1, (hG p hp).2.1⟩)
  rw [List.prod_cons] at hd
  have hle := Nat.le_of_dvd hn hd
  have h3 := three_pow_le_prod G (fun p hp => by
    have := (hG p hp).1.two_le; have := (hG p hp).2.2; omega)
  by_contra hlen
  have : 3 ^ 19 ≤ 3 ^ G.length := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

theorem prime_of_no_small_factor (x i : Nat) (hx : 1 < x) (hsmall : ∀ q, q.Prime → q < i → ¬ q ∣ x)
    (hi : x < i * i) : x.Prime := by
  by_contra hnp
  have hmin := Nat.minFac_prime (show x ≠ 1 by omega)
  have hge : i ≤ x.minFac := by
    by_contra h; exact hsmall _ hmin (by omega) (Nat.minFac_dvd x)
  have := Nat.minFac_sq_le_self (by omega) hnp
  nlinarith

end Proofs.PrimitiveRoot
