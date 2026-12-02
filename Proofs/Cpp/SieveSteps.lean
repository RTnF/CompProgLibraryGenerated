import Proofs.Cpp.Lib.Basic
import Proofs.Math.SieveMath

/-! # The loop invariants of `Sieve` (library/number_theory/sieve.hpp)

* `Outer N I spf primes`: after the outer loop handled `2 ≤ i < I`, `spf[j]` is `minFac j` for the written `j`
  (`Proofs.SieveMath.Written`) and `0` for the others, and `primes` lists the primes below `I`.
* `Inner N i t spf`: inside step `i`, after `t` primes `P[u]` of the list, the written entries are those of
  `Written i`, `i` itself and the products `P[u] · i` with `P[u] ≤ minFac i` and `P[u] · i ≤ N` (`u < t`).
* `phi spf`: the number of nonzero entries; every write turns a zero entry nonzero, which bounds the total work.
-/

open Proofs.Cpp Proofs.SieveMath

namespace Proofs.Cpp.Sieve

/-- The primes below `I`, as integers. -/
def primesBelow (I : Nat) : List Int := ((List.range I).filter Nat.Prime).map (fun p : Nat => (p : Int))

/-- The number of nonzero entries among `0..N`. -/
def phi (N : Nat) (spf : Array Int) : Nat := ((List.range (N + 1)).filter (fun j => spf[j]! ≠ 0)).length

theorem phi_le (N : Nat) (spf : Array Int) : phi N spf ≤ N + 1 := by
  unfold phi; exact (List.length_filter_le _ _).trans (by simp)

theorem set_get' (v : Array Int) (i : Nat) (x : Int) (k : Nat) (hi : i < v.size) :
    (set v (i : Int) x)[k]! = if k = i then x else v[k]! := by
  rw [getElemBang_set v i x k (by simpa using hi)]; simp

theorem phi_set (N : Nat) (spf : Array Int) (j : Nat) (x : Int) (hs : spf.size = N + 1) (hj : j ≤ N)
    (h0 : spf[j]! = 0) (hx : x ≠ 0) : phi N (set spf (j : Int) x) = phi N spf + 1 := by
  unfold phi
  have e : List.range (N + 1) = List.range j ++ j :: (List.range (N - j)).map (j + 1 + ·) := by
    rw [show N + 1 = (j + 1) + (N - j) by omega, List.range_add, List.range_succ]
    simp only [List.append_assoc, List.singleton_append]
  rw [e]
  simp only [List.filter_append, List.filter_cons, List.length_append, set_get' _ _ _ _ (by omega : j < spf.size)]
  simp only [ite_true, hx, h0, ne_eq, not_true_eq_false, decide_false, decide_true, not_false_eq_true]
  have h1 : (List.range j).filter (fun k => decide (¬ (if k = j then x else spf[k]!) = 0)) =
      (List.range j).filter (fun k => decide (¬ spf[k]! = 0)) := by
    apply List.filter_congr; intro k hk; simp at hk; simp [show k ≠ j by omega]
  have h2 : ((List.range (N - j)).map (j + 1 + ·)).filter (fun k => decide (¬ (if k = j then x else spf[k]!) = 0)) =
      ((List.range (N - j)).map (j + 1 + ·)).filter (fun k => decide (¬ spf[k]! = 0)) := by
    apply List.filter_congr; intro k hk; simp at hk; obtain ⟨a, _, rfl⟩ := hk; simp [show j + 1 + a ≠ j by omega]
  rw [h1, h2]; simp; omega

/-- The invariant of the outer loop. -/
structure Outer (N I : Nat) (spf primes : Array Int) : Prop where
  size : spf.size = N + 1
  entry : ∀ j ≤ N, spf[j]! = if Written I j then (j.minFac : Int) else 0
  plist : primes.toList = primesBelow I

theorem outer_init (N : Nat) : Outer N 2 (Array.replicate (N + 1) 0) (List.toArray []) := by
  refine ⟨by simp, fun j hj => ?_, by decide⟩
  rw [getElem!_pos _ j (by simp; omega)]
  simp only [Array.getElem_replicate]
  rw [if_neg]
  rintro ⟨h1, h2 | ⟨h3, h4⟩⟩
  · omega
  · have := (composite_split h1 h3).1
    omega

/-- The product written for the prime at position `u` is good when the prime is at most `minFac i` and the product at
most `N`. -/
def Good (N i : Nat) (p : Int) : Prop := p ≤ (i.minFac : Int) ∧ p * i ≤ N

/-- The invariant of the inner loop of step `i` after `t` primes of `P`. -/
def Inner (N i : Nat) (P : List Int) (t : Nat) (spf : Array Int) : Prop :=
  spf.size = N + 1 ∧
  ∀ j ≤ N, ((Written i j ∨ j = i ∨ ∃ u < t, ∃ h : u < P.length, Good N i P[u] ∧ (j : Int) = P[u] * i) →
      spf[j]! = (j.minFac : Int)) ∧
    (¬ (Written i j ∨ j = i ∨ ∃ u < t, ∃ h : u < P.length, Good N i P[u] ∧ (j : Int) = P[u] * i) → spf[j]! = 0)

/-! ## The list of primes -/

theorem primesBelow_get (I u : Nat) (h : u < (primesBelow I).length) :
    ∃ p : Nat, p.Prime ∧ p < I ∧ (primesBelow I)[u] = (p : Int) := by
  have hm := List.getElem_mem h
  simp only [primesBelow, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq] at hm
  obtain ⟨p, ⟨h1, h2⟩, h3⟩ := hm
  exact ⟨p, h2, h1, h3.symm⟩

theorem primesBelow_sorted (I : Nat) : (primesBelow I).Pairwise (· < ·) := by
  unfold primesBelow
  rw [List.pairwise_map]
  exact (List.pairwise_lt_range.filter _).imp (fun h => by exact_mod_cast h)

theorem primesBelow_lt (I : Nat) {u v : Nat} (huv : u < v) (hv : v < (primesBelow I).length) :
    (primesBelow I)[u] < (primesBelow I)[v] :=
  List.pairwise_iff_getElem.mp (primesBelow_sorted I) u v (by omega) hv huv

theorem primesBelow_mem (I p : Nat) (hp : p.Prime) (hpI : p < I) :
    ∃ u, ∃ h : u < (primesBelow I).length, (primesBelow I)[u] = (p : Int) := by
  have : (p : Int) ∈ primesBelow I := by
    simp only [primesBelow, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨p, ⟨hpI, hp⟩, rfl⟩
  obtain ⟨u, hu, e⟩ := List.getElem_of_mem this
  exact ⟨u, hu, e⟩

theorem primesBelow_succ (I : Nat) :
    primesBelow (I + 1) = primesBelow I ++ (if I.Prime then [(I : Int)] else []) := by
  unfold primesBelow
  rw [List.range_succ, List.filter_append, List.map_append]
  by_cases h : I.Prime <;> simp [h]

/-! ## Steps -/

theorem Outer.zero_iff {N i : Nat} {spf primes : Array Int} (h : Outer N i spf primes) (hi : 2 ≤ i) (hiN : i ≤ N) :
    spf[i]! = 0 ↔ i.Prime := by
  rw [h.entry i hiN, ← written_iff_zero i hi]
  split
  · rename_i hw
    have := Nat.minFac_pos i
    simp only [hw, not_true_eq_false, iff_false]; omega
  · rename_i hw; simp [hw]

/-- After the test of step `i`: the prime case writes `spf[i] = i` and appends `i`. -/
theorem inner_init_prime {N i : Nat} {spf primes : Array Int} (h : Outer N i spf primes) (hi : 2 ≤ i) (hiN : i ≤ N)
    (hp : i.Prime) :
    Inner N i (primesBelow (i + 1)) 0 (set spf (i : Int) (i : Int)) ∧
    (primes.push (i : Int)).toList = primesBelow (i + 1) ∧
    (set spf (i : Int) (i : Int))[i]! = (i.minFac : Int) ∧
    phi N (set spf (i : Int) (i : Int)) = phi N spf + 1 := by
  have hsz := h.size
  have hz := (h.zero_iff hi hiN).mpr hp
  refine ⟨⟨by simp [hsz], fun j hj => ⟨fun hc => ?_, fun hc => ?_⟩⟩, ?_, ?_, phi_set N spf i i hsz hiN hz (by omega)⟩
  · rw [set_get' _ _ _ _ (by omega)]
    split
    · rename_i e; subst e; rw [hp.minFac_eq]
    · rcases hc with hw | e | ⟨u, hu, _⟩
      · rw [h.entry j hj, if_pos hw]
      · omega
      · omega
  · rw [set_get' _ _ _ _ (by omega)]
    split
    · rename_i e; exact absurd (Or.inr (Or.inl e)) hc
    · rw [h.entry j hj, if_neg (fun hw => hc (Or.inl hw))]
  · simp [h.plist, primesBelow_succ, hp]
  · rw [set_get' _ _ _ _ (by omega), if_pos rfl, hp.minFac_eq]

theorem inner_init_comp {N i : Nat} {spf primes : Array Int} (h : Outer N i spf primes) (hi : 2 ≤ i) (hiN : i ≤ N)
    (hp : ¬ i.Prime) :
    Inner N i (primesBelow (i + 1)) 0 spf ∧ primes.toList = primesBelow (i + 1) ∧ spf[i]! = (i.minFac : Int) := by
  have hwi : Written i i := by
    by_contra hw; exact hp ((written_iff_zero i hi).mp hw)
  refine ⟨⟨h.size, fun j hj => ⟨fun hc => ?_, fun hc => ?_⟩⟩, ?_, ?_⟩
  · rw [h.entry j hj]
    rcases hc with hw | e | ⟨u, hu, _⟩
    · rw [if_pos hw]
    · subst e; rw [if_pos hwi]
    · omega
  · rw [h.entry j hj, if_neg (fun hw => hc (Or.inl hw))]
  · simp [h.plist, primesBelow_succ, hp]
  · rw [h.entry i hiN, if_pos hwi]

/-- A product with a good prime is not yet written, and its least prime factor is the prime. -/
theorem good_fresh {N i t : Nat} {spf : Array Int} (h : Inner N i (primesBelow (i + 1)) t spf) (hi : 2 ≤ i)
    (ht : t < (primesBelow (i + 1)).length) (hg : Good N i (primesBelow (i + 1))[t]) :
    ∃ p : Nat, p.Prime ∧ (primesBelow (i + 1))[t] = (p : Int) ∧ p * i ≤ N ∧ (p * i).minFac = p ∧
      spf[p * i]! = 0 := by
  obtain ⟨p, hp, hpI, e⟩ := primesBelow_get (i + 1) t ht
  rw [e] at hg
  obtain ⟨hg1, hg2⟩ := hg
  have hpm : p ≤ i.minFac := by exact_mod_cast hg1
  have hpN : p * i ≤ N := by exact_mod_cast hg2
  have hmf := minFac_mul hp hi hpm
  have h2 := hp.two_le
  refine ⟨p, hp, e, hpN, hmf, (h.2 (p * i) hpN).2 ?_⟩
  rintro (⟨-, h1 | ⟨-, h3⟩⟩ | e2 | ⟨u, hu, hu2, hgu, e3⟩)
  · have := Nat.mul_le_mul h2 (le_refl i); omega
  · rw [hmf, Nat.mul_div_cancel_left i hp.pos] at h3; omega
  · have := Nat.mul_le_mul h2 (le_refl i); omega
  · have := primesBelow_lt (i + 1) hu ht
    rw [e] at this
    have : (primesBelow (i + 1))[u] * (i : Int) < (p : Int) * i := by
      apply Int.mul_lt_mul_of_pos_right this; omega
    push_cast at e3; omega

theorem inner_step {N i t : Nat} {spf : Array Int} (h : Inner N i (primesBelow (i + 1)) t spf) (hi : 2 ≤ i)
    (ht : t < (primesBelow (i + 1)).length) (hg : Good N i (primesBelow (i + 1))[t]) :
    Inner N i (primesBelow (i + 1)) (t + 1)
        (set spf ((primesBelow (i + 1))[t] * (i : Int)) (primesBelow (i + 1))[t]) ∧
      phi N (set spf ((primesBelow (i + 1))[t] * (i : Int)) (primesBelow (i + 1))[t]) = phi N spf + 1 := by
  obtain ⟨p, hp, e, hpN, hmf, hz⟩ := good_fresh h hi ht hg
  have hsz := h.1
  rw [e, show (p : Int) * i = ((p * i : Nat) : Int) by push_cast; rfl]
  refine ⟨⟨by simp [hsz], fun j hj => ⟨fun hc => ?_, fun hc => ?_⟩⟩,
    phi_set N spf (p * i) p hsz hpN hz (by have := hp.two_le; omega)⟩
  · rw [set_get' _ _ _ _ (by omega)]
    split
    · rename_i e2; subst e2; rw [hmf]
    · apply (h.2 j hj).1
      rcases hc with hw | e2 | ⟨u, hu, hu2, hgu, e3⟩
      · exact Or.inl hw
      · exact Or.inr (Or.inl e2)
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hu | hu
        · exact Or.inr (Or.inr ⟨u, hu, hu2, hgu, e3⟩)
        · subst hu; rw [e] at e3; exfalso; rename_i hne; apply hne; push_cast at e3; exact_mod_cast e3
  · rw [set_get' _ _ _ _ (by omega)]
    split
    · rename_i e2; subst e2; exfalso; apply hc; right; right
      exact ⟨t, by omega, ht, hg, by rw [e]; push_cast; ring⟩
    · apply (h.2 j hj).2
      rintro (hw | e2 | ⟨u, hu, hu2, hgu, e3⟩)
      · exact hc (Or.inl hw)
      · exact hc (Or.inr (Or.inl e2))
      · exact hc (Or.inr (Or.inr ⟨u, by omega, hu2, hgu, e3⟩))

theorem inner_break {N i t : Nat} {spf : Array Int} (h : Inner N i (primesBelow (i + 1)) t spf)
    (ht : t < (primesBelow (i + 1)).length) (hb : ¬ Good N i (primesBelow (i + 1))[t]) :
    Inner N i (primesBelow (i + 1)) (primesBelow (i + 1)).length spf := by
  have hbad : ∀ u (hu : u < (primesBelow (i + 1)).length), t ≤ u → ¬ Good N i (primesBelow (i + 1))[u] := by
    intro u hu htu hgu
    apply hb
    rcases Nat.lt_or_eq_of_le htu with h1 | h1
    · have := primesBelow_lt (i + 1) h1 hu
      obtain ⟨g1, g2⟩ := hgu
      refine ⟨by omega, ?_⟩
      have : (primesBelow (i + 1))[t] * (i : Int) ≤ (primesBelow (i + 1))[u] * i :=
        Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      omega
    · subst h1; exact hgu
  have key : ∀ j : Nat, (∃ u < (primesBelow (i + 1)).length, ∃ h : u < (primesBelow (i + 1)).length,
      Good N i (primesBelow (i + 1))[u] ∧ (j : Int) = (primesBelow (i + 1))[u] * i) ↔
      (∃ u < t, ∃ h : u < (primesBelow (i + 1)).length,
      Good N i (primesBelow (i + 1))[u] ∧ (j : Int) = (primesBelow (i + 1))[u] * i) := by
    intro j
    constructor
    · rintro ⟨u, -, hu, hg, e⟩
      exact ⟨u, by by_contra hc; exact hbad u hu (by omega) hg, hu, hg, e⟩
    · rintro ⟨u, -, hu, hg, e⟩; exact ⟨u, hu, hu, hg, e⟩
  refine ⟨h.1, fun j hj => ⟨fun hc => (h.2 j hj).1 ?_, fun hc => (h.2 j hj).2 ?_⟩⟩
  · rcases hc with hw | e | hx
    · exact Or.inl hw
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr ((key j).mp hx))
  · rintro (hw | e | hx)
    · exact hc (Or.inl hw)
    · exact hc (Or.inr (Or.inl e))
    · exact hc (Or.inr (Or.inr ((key j).mpr hx)))

theorem outer_step {N i : Nat} {spf : Array Int} (h : Inner N i (primesBelow (i + 1)) (primesBelow (i + 1)).length spf)
    (hi : 2 ≤ i) (primes : Array Int) (hpl : primes.toList = primesBelow (i + 1)) : Outer N (i + 1) spf primes := by
  refine ⟨h.1, fun j hj => ?_, hpl⟩
  have key : (Written i j ∨ j = i ∨ ∃ u < (primesBelow (i + 1)).length, ∃ h : u < (primesBelow (i + 1)).length,
      Good N i (primesBelow (i + 1))[u] ∧ (j : Int) = (primesBelow (i + 1))[u] * i) ↔ Written (i + 1) j := by
    rw [written_succ i j hi]
    constructor
    · rintro (hw | e | ⟨u, -, hu, ⟨g1, g2⟩, e⟩)
      · exact Or.inl hw
      · exact Or.inr (Or.inl e)
      · obtain ⟨p, hp, _, ep⟩ := primesBelow_get (i + 1) u hu
        rw [ep] at g1 e
        exact Or.inr (Or.inr ⟨p, hp, by exact_mod_cast g1, by exact_mod_cast e⟩)
    · rintro (hw | e | ⟨p, hp, hpm, rfl⟩)
      · exact Or.inl hw
      · exact Or.inr (Or.inl e)
      · have hpi := le_of_le_minFac hi hpm
        obtain ⟨u, hu, ep⟩ := primesBelow_mem (i + 1) p hp (by omega)
        refine Or.inr (Or.inr ⟨u, hu, hu, ⟨by rw [ep]; exact_mod_cast hpm, by rw [ep]; exact_mod_cast hj⟩, ?_⟩)
        rw [ep]; push_cast; ring
  by_cases hw : Written (i + 1) j
  · rw [if_pos hw]; exact (h.2 j hj).1 (key.mpr hw)
  · rw [if_neg hw]; exact (h.2 j hj).2 (fun hc => hw (key.mp hc))

/-! ## Factorization -/

/-- `∏ p^e` over the pairs. -/
def prodF : List (Int × Int) → Int
  | [] => 1
  | q :: l => q.1 ^ q.2.toNat * prodF l

theorem prodF_append (l l' : List (Int × Int)) : prodF (l ++ l') = prodF l * prodF l' := by
  induction l with
  | nil => simp [prodF]
  | cons q l ih => simp only [List.cons_append, prodF, ih]; ring

/-- A factorization: primes with positive exponents in increasing order of the prime. -/
def FacOK (l : List (Int × Int)) : Prop :=
  (∀ q ∈ l, 2 ≤ q.1 ∧ q.1.toNat.Prime ∧ 1 ≤ q.2) ∧ l.Pairwise (fun a b => a.1 < b.1)

/-- The invariant of the outer loop of `factorize(x0)`. -/
def FacInv (x0 x : Int) (ret : List (Int × Int)) : Prop :=
  1 ≤ x ∧ x0 = prodF ret * x ∧ FacOK ret ∧ (x = 1 ∨ ∀ q ∈ ret, q.1 < (x.toNat.minFac : Int))

theorem facInv_init (x0 : Int) (h : 1 ≤ x0) : FacInv x0 x0 [] := ⟨h, by simp [prodF], ⟨by simp, by simp⟩, by simp⟩

theorem facInv_done {x0 x : Int} {ret : List (Int × Int)} (h : FacInv x0 x ret) (hx : ¬ 1 < x) :
    FacOK ret ∧ prodF ret = x0 := by
  obtain ⟨h1, h2, h3, -⟩ := h
  have : x = 1 := by omega
  subst this; exact ⟨h3, by rw [h2]; ring⟩

theorem bitWidth_div_le (x p : Nat) (hp : 2 ≤ p) (hx : 0 < x) : bitWidth (x / p) + 1 ≤ bitWidth x := by
  have h1 := bitWidth_div_two x hx
  have h2 := bitWidth_mono (Nat.div_le_div_left hp (by omega) : x / p ≤ x / 2)
  omega

/-- One outer step: dividing `xs` by `p = minFac xs` exactly `e ≥ 1` times. -/
theorem facInv_step {x0 xs xn : Int} {ret : List (Int × Int)} {e : Nat} (h : FacInv x0 xs ret) (hxs : 1 < xs)
    (he : 1 ≤ e) (hdiv : xs = xn * ((xs.toNat.minFac : Nat) : Int) ^ e)
    (hnd : ¬ ((xs.toNat.minFac : Nat) : Int) ∣ xn) :
    FacInv x0 xn (ret ++ [(((xs.toNat.minFac : Nat) : Int), (e : Int))]) := by
  obtain ⟨h1, h2, ⟨h3, h4⟩, h5⟩ := h
  set p := xs.toNat.minFac with hpdef
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hp2 := hp.two_le
  have hpow : 0 < ((p : Int)) ^ e := by positivity
  have hxn : 1 ≤ xn := by
    rcases Int.lt_or_le 0 xn with h | h
    · omega
    · have : xn * (p : Int) ^ e ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg h (by omega)
      omega
  have hlt : ∀ q ∈ ret, q.1 < (p : Int) := by
    rcases h5 with h | h
    · omega
    · exact h
  refine ⟨hxn, ?_, ⟨?_, ?_⟩, ?_⟩
  · rw [h2, prodF_append, hdiv]; simp [prodF]; ring
  · intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · exact h3 q hq
    · simp at hq; subst hq; exact ⟨by omega, by simpa using hp, by omega⟩
  · refine List.pairwise_append.mpr ⟨h4, by simp, fun a ha b hb => ?_⟩
    simp at hb; subst hb; exact hlt a ha
  · by_cases h1x : xn = 1
    · exact Or.inl h1x
    · right
      intro q hq
      -- every prime factor of xn divides xs, is at least p, and is not p
      have hxn2 : xn.toNat ≠ 1 := by omega
      have hr := Nat.minFac_prime hxn2
      have hrd : xn.toNat.minFac ∣ xs.toNat := by
        have : xn.toNat ∣ xs.toNat := ⟨p ^ e, by
          have : xs.toNat = (xn * (p : Int) ^ e).toNat := by rw [← hdiv]
          rw [this, Int.toNat_mul (by omega) (by positivity)]
          congr 1⟩
        exact Nat.dvd_trans (Nat.minFac_dvd _) this
      have hpr : p ≤ xn.toNat.minFac := Nat.minFac_le_of_dvd hr.two_le hrd
      have hne : xn.toNat.minFac ≠ p := by
        intro e2
        apply hnd
        have := Nat.minFac_dvd xn.toNat
        rw [e2] at this
        have : ((p : Nat) : Int) ∣ ((xn.toNat : Nat) : Int) := by exact_mod_cast this
        rwa [Int.toNat_of_nonneg (by omega)] at this
      rcases List.mem_append.mp hq with hq | hq
      · have := hlt q hq; omega
      · simp at hq; subst hq; simp; omega

theorem prodF_pos {l : List (Int × Int)} (h : ∀ q ∈ l, 2 ≤ q.1 ∧ q.1.toNat.Prime ∧ 1 ≤ q.2) : 1 ≤ prodF l := by
  induction l with
  | nil => simp [prodF]
  | cons q l ih =>
    simp only [prodF]
    have h1 := (h q (by simp)).1
    have h2 : 1 ≤ q.1 ^ q.2.toNat := one_le_pow₀ (by omega)
    have h3 := ih (fun r hr => h r (by simp [hr]))
    nlinarith

theorem facInv_le {x0 x : Int} {ret : List (Int × Int)} (h : FacInv x0 x ret) : x ≤ x0 := by
  obtain ⟨h1, h2, ⟨h3, -⟩, -⟩ := h
  have := prodF_pos h3
  rw [h2]; nlinarith

end Proofs.Cpp.Sieve
