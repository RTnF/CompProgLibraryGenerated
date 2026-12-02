import Proofs.Cpp.Gen.Sieve
import Proofs.Cpp.SieveSteps

/-! # `Sieve` (library/number_theory/sieve.hpp)

The linear sieve. `init_spec`: the constructed table is `Valid` (`spf[j] = minFac j` for `2 ≤ j ≤ N`, `0` below, and
the list of the primes `≤ N`) after at most `3 + 5 N` steps. The method specs assume `Valid`. The loop invariants are
in `Proofs.Cpp.SieveSteps`, the number theory in `Proofs.SieveMath`. -/

open Std.Do Proofs.Cpp Proofs.Cpp.Gen Proofs.SieveMath

namespace Proofs.Cpp.Sieve

/-- The table built for `N`. -/
def Valid (N : Nat) (S : cp.Sieve) : Prop :=
  S.n_ = N ∧ S.spf_.size = N + 1 ∧ (∀ j ≤ N, S.spf_[j]! = if 2 ≤ j then (j.minFac : Int) else 0) ∧
    S.primes_.toList = primesBelow (N + 1)

set_option maxHeartbeats 2000000 in
theorem init_spec (N : Nat) (hN : N < 2 ^ 31 - 1) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.Sieve.init (N : Int)
    ⦃⇓ S c => ⌜Valid N S ∧ c ≤ t0 + 3 + 5 * N⌝⦄ := by
  mvcgen [cp.Sieve.init]
  case inv1 =>
    exact ⇓⟨xs, (spf, primes)⟩ c => ⌜Outer N (2 + xs.prefix.length) spf primes ∧
      c ≤ t0 + 1 + (N + 1) + 3 * xs.prefix.length + phi N spf⌝
  case inv2 =>
    rename_i s0 h0 n0 t1 spf0 pr0 pref cur suff hr b spf1 pr1 s1 hinv jp hc spf2 pr2 sv k
    exact ⇓⟨xs, spf⟩ c => ⌜Inner N cur.toNat (primesBelow (cur.toNat + 1)) xs.prefix.length spf ∧
      c ≤ t0 + 1 + (N + 1) + 3 * pref.length + 1 + phi N spf + (if xs.suffix = [] then 1 else 0)⌝
  case inv3 =>
    rename_i s0 h0 n0 t1 spf0 pr0 pref cur suff hr b spf1 pr1 s1 hinv jp hc sv k
    exact ⇓⟨xs, spf⟩ c => ⌜Inner N cur.toNat (primesBelow (cur.toNat + 1)) xs.prefix.length spf ∧
      c ≤ t0 + 1 + (N + 1) + 3 * pref.length + 1 + phi N spf + (if xs.suffix = [] then 1 else 0)⌝
  case vc1.step.isTrue =>
    rename_i s0 h0 n0 t1 spf0 pr0 pref cur suff hr b spf1 pr1 s1 hinv jp hc spf2 pr2 sv k pref2 cur2 suff2 hr2 b2 s2 hinv2 p hbrk
    have hcur := range_cursor hr
    have hlen := range_prefix_length hr
    obtain ⟨i, hi_def⟩ : ∃ i : Nat, i = 2 + pref.length := ⟨_, rfl⟩
    have hci : cur = (i : Int) := by omega
    subst hci
    have hiN : i ≤ N := by omega
    have hi2 : 2 ≤ i := by omega
    simp at hinv
    obtain ⟨hO, htk⟩ := hinv
    rw [show 2 + pref.length = i by omega] at hO
    have hcur2 := range_cursor hr2
    have hlen2 := range_prefix_length hr2
    simp at hinv2
    obtain ⟨hI, hc2⟩ := hinv2
    have hpl : pr2.toList = primesBelow (i + 1) := by
      exact (inner_init_prime hO (by omega) hiN ((hO.zero_iff (by omega) hiN).mp (by simpa [get, spf1] using of_decide_eq_true hc))).2.1
    have hs : sv = (i.minFac : Int) := by
      have := (inner_init_prime hO (by omega) hiN ((hO.zero_iff (by omega) hiN).mp (by simpa [get, spf1] using of_decide_eq_true hc))).2.2.1
      simpa [sv, spf2, spf1, get] using this
    have hsz := congrArg List.length hpl
    simp only [Array.length_toList] at hsz
    have hk : k = ((primesBelow (i + 1)).length : Int) := by
      simp only [k, size]; omega
    have ht : pref2.length < (primesBelow (i + 1)).length := by
      simp only [k, size] at hlen2; omega
    have hpv : p = (primesBelow (i + 1))[pref2.length] := by
      simp only [p, get, show cur2.toNat = pref2.length by omega]
      rw [getElem!_pos pr2 _ (by rw [← Array.length_toList, hpl]; exact ht)]
      simp only [← Array.getElem_toList]; congr 1 <;> simp [hpl]
    try simp only [Int.toNat_natCast] at hI
    have hbad : ¬ Good N i (primesBelow (i + 1))[pref2.length] := by
      rintro ⟨g1, g2⟩
      simp only [Bool.or_eq_true, decide_eq_true_eq, hpv, hs] at hbrk
      push_cast at g2 hbrk; omega
    have := inner_break hI ht hbad
    simp
    refine ⟨by simpa [range_length, hk] using this, ?_⟩
    (try simp [range_length]); omega
  case vc2.step.isFalse =>
    rename_i s0 h0 n0 t1 spf0 pr0 pref cur suff hr b spf1 pr1 s1 hinv jp hc spf2 pr2 sv k pref2 cur2 suff2 hr2 b2 s2 hinv2 p hnb spf3
    have hcur := range_cursor hr
    have hlen := range_prefix_length hr
    obtain ⟨i, hi_def⟩ : ∃ i : Nat, i = 2 + pref.length := ⟨_, rfl⟩
    have hci : cur = (i : Int) := by omega
    subst hci
    have hiN : i ≤ N := by omega
    have hi2 : 2 ≤ i := by omega
    simp at hinv
    obtain ⟨hO, htk⟩ := hinv
    rw [show 2 + pref.length = i by omega] at hO
    have hcur2 := range_cursor hr2
    have hlen2 := range_prefix_length hr2
    simp at hinv2
    obtain ⟨hI, hc2⟩ := hinv2
    have hpl : pr2.toList = primesBelow (i + 1) := by
      exact (inner_init_prime hO (by omega) hiN ((hO.zero_iff (by omega) hiN).mp (by simpa [get, spf1] using of_decide_eq_true hc))).2.1
    have hs : sv = (i.minFac : Int) := by
      have := (inner_init_prime hO (by omega) hiN ((hO.zero_iff (by omega) hiN).mp (by simpa [get, spf1] using of_decide_eq_true hc))).2.2.1
      simpa [sv, spf2, spf1, get] using this
    have hsz := congrArg List.length hpl
    simp only [Array.length_toList] at hsz
    have hk : k = ((primesBelow (i + 1)).length : Int) := by
      simp only [k, size]; omega
    have ht : pref2.length < (primesBelow (i + 1)).length := by
      simp only [k, size] at hlen2; omega
    have hpv : p = (primesBelow (i + 1))[pref2.length] := by
      simp only [p, get, show cur2.toNat = pref2.length by omega]
      rw [getElem!_pos pr2 _ (by rw [← Array.length_toList, hpl]; exact ht)]
      simp only [← Array.getElem_toList]; congr 1 <;> simp [hpl]
    try simp only [Int.toNat_natCast] at hI
    have hgood : Good N i (primesBelow (i + 1))[pref2.length] := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, hpv, hs, not_or, not_lt] at hnb
      refine ⟨hnb.1, ?_⟩; push_cast at hnb ⊢; omega
    have := inner_step hI (by omega) ht hgood
    simp only [spf3, hpv]
    simp
    refine ⟨this.1, ?_⟩
    rw [this.2]
    split <;> omega
  case vc3.step.isTrue.pre =>
    rename_i s0 h0 n0 t1 spf0 pr0 pref cur suff hr b spf1 pr1 s1 hinv jp hc spf2 pr2 sv k
    have hcur := range_cursor hr
    have hlen := range_prefix_length hr
    obtain ⟨i, hi_def⟩ : ∃ i : Nat, i = 2 + pref.length := ⟨_, rfl⟩
    have hci : cur = (i : Int) := by omega
    subst hci
    have hiN : i ≤ N := by omega
    have hi2 : 2 ≤ i := by omega
    simp at hinv
    obtain ⟨hO, htk⟩ := hinv
    rw [show 2 + pref.length = i by omega] at hO
    have hp := (hO.zero_iff (by omega) hiN).mp (by simpa [get, spf1] using of_decide_eq_true hc)
    obtain ⟨hI, -, -, hphi⟩ := inner_init_prime hO (by omega) hiN hp
    simp only [spf2]
    simp
    refine ⟨hI, ?_⟩
    rw [hphi]
    omega
  case vc4.step.isTrue.post.success =>
    rename_i s0 h0 n0 t1 spf0 pr0 pref cur suff hr b spf1 pr1 s1 hinv jp hc spf2 pr2 sv k r s2 hinv2
    have hcur := range_cursor hr
    have hlen := range_prefix_length hr
    obtain ⟨i, hi_def⟩ : ∃ i : Nat, i = 2 + pref.length := ⟨_, rfl⟩
    have hci : cur = (i : Int) := by omega
    subst hci
    have hiN : i ≤ N := by omega
    have hi2 : 2 ≤ i := by omega
    simp at hinv
    obtain ⟨hO, htk⟩ := hinv
    rw [show 2 + pref.length = i by omega] at hO
    simp at hinv2
    obtain ⟨hI, hc2⟩ := hinv2
    have hp := (hO.zero_iff (by omega) hiN).mp (by simpa [get, spf1] using of_decide_eq_true hc)
    have hpl := (inner_init_prime hO (by omega) hiN hp).2.1
    have hsz := congrArg List.length hpl
    simp only [Array.length_toList] at hsz
    have hk : (range 0 k).length = (primesBelow (i + 1)).length := by
      simp only [range_length, k, size, pr2, pr1]; omega
    rw [hk] at hI
    try simp only [Int.toNat_natCast] at hI
    have := outer_step hI (by omega) pr2 hpl
    simp
    refine ⟨by rw [show 2 + (pref.length + 1) = i + 1 by omega]; exact this, ?_⟩
    try simp at hc2
    omega
  case vc6.step.isTrue =>
    rename_i s0 h0 n0 t1 spf0 pr0 pref cur suff hr b spf1 pr1 s1 hinv jp hc sv k pref2 cur2 suff2 hr2 b2 s2 hinv2 p hbrk
    have hcur := range_cursor hr
    have hlen := range_prefix_length hr
    obtain ⟨i, hi_def⟩ : ∃ i : Nat, i = 2 + pref.length := ⟨_, rfl⟩
    have hci : cur = (i : Int) := by omega
    subst hci
    have hiN : i ≤ N := by omega
    have hi2 : 2 ≤ i := by omega
    simp at hinv
    obtain ⟨hO, htk⟩ := hinv
    rw [show 2 + pref.length = i by omega] at hO
    have hcur2 := range_cursor hr2
    have hlen2 := range_prefix_length hr2
    simp at hinv2
    obtain ⟨hI, hc2⟩ := hinv2
    have hpl : pr1.toList = primesBelow (i + 1) := by
      exact (inner_init_comp hO (by omega) hiN (fun hp => hc (decide_eq_true (by simpa [get, spf1] using (hO.zero_iff (by omega) hiN).mpr hp)))).2.1
    have hs : sv = (i.minFac : Int) := by
      have := (inner_init_comp hO (by omega) hiN (fun hp => hc (decide_eq_true (by simpa [get, spf1] using (hO.zero_iff (by omega) hiN).mpr hp)))).2.2
      simpa [sv, spf1, get] using this
    have hsz := congrArg List.length hpl
    simp only [Array.length_toList] at hsz
    have hk : k = ((primesBelow (i + 1)).length : Int) := by
      simp only [k, size]; omega
    have ht : pref2.length < (primesBelow (i + 1)).length := by
      simp only [k, size] at hlen2; omega
    have hpv : p = (primesBelow (i + 1))[pref2.length] := by
      simp only [p, get, show cur2.toNat = pref2.length by omega]
      rw [getElem!_pos pr1 _ (by rw [← Array.length_toList, hpl]; exact ht)]
      simp only [← Array.getElem_toList]; congr 1 <;> simp [hpl]
    try simp only [Int.toNat_natCast] at hI
    have hbad : ¬ Good N i (primesBelow (i + 1))[pref2.length] := by
      rintro ⟨g1, g2⟩
      simp only [Bool.or_eq_true, decide_eq_true_eq, hpv, hs] at hbrk
      push_cast at g2 hbrk; omega
    have := inner_break hI ht hbad
    simp
    refine ⟨by simpa [range_length, hk] using this, ?_⟩
    (try simp [range_length]); omega
  case vc7.step.isFalse =>
    rename_i s0 h0 n0 t1 spf0 pr0 pref cur suff hr b spf1 pr1 s1 hinv jp hc sv k pref2 cur2 suff2 hr2 b2 s2 hinv2 p hnb spf3
    have hcur := range_cursor hr
    have hlen := range_prefix_length hr
    obtain ⟨i, hi_def⟩ : ∃ i : Nat, i = 2 + pref.length := ⟨_, rfl⟩
    have hci : cur = (i : Int) := by omega
    subst hci
    have hiN : i ≤ N := by omega
    have hi2 : 2 ≤ i := by omega
    simp at hinv
    obtain ⟨hO, htk⟩ := hinv
    rw [show 2 + pref.length = i by omega] at hO
    have hcur2 := range_cursor hr2
    have hlen2 := range_prefix_length hr2
    simp at hinv2
    obtain ⟨hI, hc2⟩ := hinv2
    have hpl : pr1.toList = primesBelow (i + 1) := by
      exact (inner_init_comp hO (by omega) hiN (fun hp => hc (decide_eq_true (by simpa [get, spf1] using (hO.zero_iff (by omega) hiN).mpr hp)))).2.1
    have hs : sv = (i.minFac : Int) := by
      have := (inner_init_comp hO (by omega) hiN (fun hp => hc (decide_eq_true (by simpa [get, spf1] using (hO.zero_iff (by omega) hiN).mpr hp)))).2.2
      simpa [sv, spf1, get] using this
    have hsz := congrArg List.length hpl
    simp only [Array.length_toList] at hsz
    have hk : k = ((primesBelow (i + 1)).length : Int) := by
      simp only [k, size]; omega
    have ht : pref2.length < (primesBelow (i + 1)).length := by
      simp only [k, size] at hlen2; omega
    have hpv : p = (primesBelow (i + 1))[pref2.length] := by
      simp only [p, get, show cur2.toNat = pref2.length by omega]
      rw [getElem!_pos pr1 _ (by rw [← Array.length_toList, hpl]; exact ht)]
      simp only [← Array.getElem_toList]; congr 1 <;> simp [hpl]
    try simp only [Int.toNat_natCast] at hI
    have hgood : Good N i (primesBelow (i + 1))[pref2.length] := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, hpv, hs, not_or, not_lt] at hnb
      refine ⟨hnb.1, ?_⟩; push_cast at hnb ⊢; omega
    have := inner_step hI (by omega) ht hgood
    simp only [spf3, hpv]
    simp
    refine ⟨this.1, ?_⟩
    rw [this.2]
    split <;> omega
  case vc8.step.isFalse.pre =>
    rename_i s0 h0 n0 t1 spf0 pr0 pref cur suff hr b spf1 pr1 s1 hinv jp hc sv k
    have hcur := range_cursor hr
    have hlen := range_prefix_length hr
    obtain ⟨i, hi_def⟩ : ∃ i : Nat, i = 2 + pref.length := ⟨_, rfl⟩
    have hci : cur = (i : Int) := by omega
    subst hci
    have hiN : i ≤ N := by omega
    have hi2 : 2 ≤ i := by omega
    simp at hinv
    obtain ⟨hO, htk⟩ := hinv
    rw [show 2 + pref.length = i by omega] at hO
    have hp : ¬ i.Prime := fun hp => hc (decide_eq_true (by simpa [get, spf1] using (hO.zero_iff (by omega) hiN).mpr hp))
    obtain ⟨hI, -, -⟩ := inner_init_comp hO (by omega) hiN hp
    have e : phi N spf1 = phi N b.1 := rfl
    simp
    exact ⟨hI, by omega⟩
  case vc9.step.isFalse.post.success =>
    rename_i s0 h0 n0 t1 spf0 pr0 pref cur suff hr b spf1 pr1 s1 hinv jp hc sv k r s2 hinv2
    have hcur := range_cursor hr
    have hlen := range_prefix_length hr
    obtain ⟨i, hi_def⟩ : ∃ i : Nat, i = 2 + pref.length := ⟨_, rfl⟩
    have hci : cur = (i : Int) := by omega
    subst hci
    have hiN : i ≤ N := by omega
    have hi2 : 2 ≤ i := by omega
    simp at hinv
    obtain ⟨hO, htk⟩ := hinv
    rw [show 2 + pref.length = i by omega] at hO
    simp at hinv2
    obtain ⟨hI, hc2⟩ := hinv2
    have hp : ¬ i.Prime := fun hp => hc (decide_eq_true (by simpa [get, spf1] using (hO.zero_iff (by omega) hiN).mpr hp))
    have hpl := (inner_init_comp hO (by omega) hiN hp).2.1
    have hsz := congrArg List.length hpl
    simp only [Array.length_toList] at hsz
    have hk : (range 0 k).length = (primesBelow (i + 1)).length := by
      simp only [range_length, k, size, pr1]; omega
    rw [hk] at hI
    try simp only [Int.toNat_natCast] at hI
    have := outer_step hI (by omega) pr1 hpl
    simp
    refine ⟨by rw [show 2 + (pref.length + 1) = i + 1 by omega]; exact this, ?_⟩
    try simp at hc2
    omega
  case vc11.pre =>
    rename_i s0 h0 n0 t1 spf0 pr0
    have e : ((N : Int) + 1).toNat = N + 1 := by omega
    refine ⟨?_, ?_⟩
    · simpa [spf0, pr0, t1, replicate] using outer_init N
    · simp only [t1, e]; omega
  case vc12.post.success =>
    rename_i s0 h0 n0 t1 spf0 pr0 r spf pr s hinv
    simp [range_length] at hinv
    obtain ⟨hO, hc⟩ := hinv
    have hphi := phi_le N r.1
    refine ⟨⟨rfl, hO.size, fun j hj => ?_, ?_⟩, ?_⟩
    · rw [hO.entry j hj]
      by_cases h2 : 2 ≤ j
      · rw [if_pos ⟨h2, Or.inl (by omega)⟩, if_pos h2]
      · rw [if_neg (fun h => h2 h.1), if_neg h2]
    · rw [hO.plist]
      rcases Nat.eq_zero_or_pos N with h0 | h0
      · subst h0; decide
      · congr 1; omega
    · omega
  all_goals simp

theorem size_spec (N : Nat) (S : cp.Sieve) (h : Valid N S) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ S.size_ ⦃⇓ r c => ⌜r = N ∧ c = t0 + 1⌝⦄ := by
  mvcgen [cp.Sieve.size_]
  simp_all +zetaDelta [Valid]

theorem spf_spec (N : Nat) (S : cp.Sieve) (h : Valid N S) (x : Nat) (h2 : 2 ≤ x) (hx : x ≤ N) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ S.spf (x : Int) ⦃⇓ r c => ⌜r = (x.minFac : Int) ∧ c = t0 + 1⌝⦄ := by
  mvcgen [cp.Sieve.spf]
  obtain ⟨-, -, he, -⟩ := h
  simp_all +zetaDelta [get]

theorem is_prime_spec (N : Nat) (S : cp.Sieve) (h : Valid N S) (x : Nat) (hx : x ≤ N) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ S.is_prime (x : Int) ⦃⇓ r c => ⌜r = decide x.Prime ∧ c = t0 + 1⌝⦄ := by
  mvcgen [cp.Sieve.is_prime]
  obtain ⟨-, -, he, -⟩ := h
  rename_i spf
  simp only [spf, get, Int.toNat_natCast, he x hx]
  refine ⟨?_, by simp_all⟩
  by_cases h2 : 2 ≤ x
  · simp only [if_pos h2]
    have := minFac_eq_self_iff h2
    by_cases hp : x.Prime <;> simp_all
  · have : ¬ x.Prime := fun hp => h2 hp.two_le
    simp [this]; omega

theorem primes_spec (N : Nat) (S : cp.Sieve) (h : Valid N S) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ S.primes ⦃⇓ r c => ⌜r.toList = primesBelow (N + 1) ∧ c = t0 + 1 + r.size⌝⦄ := by
  mvcgen [cp.Sieve.primes]
  obtain ⟨-, -, -, hp⟩ := h
  simp_all +zetaDelta

theorem spf_val {N : Nat} {S : cp.Sieve} (h : Valid N S) {y : Int} (h2 : 2 ≤ y) (hy : y ≤ N) :
    get S.spf_ y = ((y.toNat.minFac : Nat) : Int) := by
  obtain ⟨-, -, he, -⟩ := h
  simp only [get]; rw [he y.toNat (by omega), if_pos (by omega)]

set_option maxHeartbeats 2000000 in
/-- `factorize(x)` for `1 ≤ x ≤ N`: the prime factorization of `x` (primes in increasing order with positive
exponents, product `x`), in at most `2 + 5 bitWidth x` steps (`O(log x)`). -/
theorem factorize_spec (N : Nat) (hN : N < 2 ^ 31) (S : cp.Sieve) (h : Valid N S) (x : Nat) (h1 : 1 ≤ x) (hx : x ≤ N)
    (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ S.factorize (x : Int)
    ⦃⇓ r c => ⌜FacOK r.toList ∧ prodF r.toList = x ∧ c ≤ t0 + 2 + 5 * bitWidth x⌝⦄ := by
  mvcgen [cp.Sieve.factorize]
  case vc1.inv =>
    exact ⟨fun ⟨y, ret⟩ c => ⌜FacInv x y ret.toList ∧ c + 4 * bitWidth y.toNat ≤ t0 + 1 + 4 * bitWidth x ∧
                               ret.size + bitWidth y.toNat ≤ bitWidth x⌝,
           fun ⟨y, ret⟩ c => ⌜FacOK ret.toList ∧ prodF ret.toList = x ∧ c ≤ t0 + 2 + 4 * bitWidth x ∧
                               ret.size ≤ bitWidth x⌝,
           fun ⟨y, _⟩ => y.toNat⟩
  case vc3.inv =>
    rename_i s0 h0 spf x0 ret0 b y ret s hinv hc p
    simp only [y, ret] at *
    exact ⟨fun ⟨z, e⟩ c => ⌜0 ≤ e ∧ 1 ≤ z ∧ b.1 = z * p ^ e.toNat ∧
                             ((e = 0 ∧ c = s + 1) ∨ (1 ≤ e ∧ c + 4 * bitWidth z.toNat + 3 ≤ s + 1 + 4 * bitWidth b.1.toNat))⌝,
           fun ⟨z, e⟩ c => ⌜1 ≤ e ∧ 1 ≤ z ∧ b.1 = z * p ^ e.toNat ∧ ¬ p ∣ z ∧
                             c + 4 * bitWidth z.toNat + 3 ≤ s + 2 + 4 * bitWidth b.1.toNat⌝,
           fun ⟨z, _⟩ => z.toNat⟩
  case vc2.step.isTrue =>
    rename_i s0 h0 spf x0 ret0 b y ret s hinv hc
    simp only [y, ret] at *
    simp at hinv hc ⊢
    obtain ⟨hf, ht, hsz⟩ := hinv
    obtain ⟨ok, pr⟩ := facInv_done hf (by omega)
    exact ⟨ok, pr, by omega, by omega⟩
  case vc4.step.isTrue =>
    rename_i s0 h0 spf x0 ret0 b y ret s1 hinv1 hc p b2 z e s hinv hm
    simp only [y, ret, z, e] at *
    simp at hinv1 hc
    obtain ⟨hf, -, -⟩ := hinv1
    have hy2 : 2 ≤ b.1 := by omega
    have hyN : b.1 ≤ N := by have := facInv_le hf; omega
    have hp : p = ((b.1.toNat.minFac : Nat) : Int) := spf_val h hy2 hyN
    have hpr := Nat.minFac_prime (show b.1.toNat ≠ 1 by omega)
    simp at hinv hm
    obtain ⟨he0, hz1, hdec, hcase⟩ := hinv
    have hnd : ¬ p ∣ b2.1 := by
      intro hd; apply hm; simp only [z, mod]; exact Int.tmod_eq_zero_of_dvd hd
    simp
    rcases hcase with ⟨e0, hc0⟩ | ⟨he1, hc1⟩
    · exfalso; apply hnd
      rw [e0] at hdec; simp at hdec
      rw [← hdec, hp]
      have := Nat.minFac_dvd b.1.toNat
      have : ((b.1.toNat.minFac : Nat) : Int) ∣ ((b.1.toNat : Nat) : Int) := by exact_mod_cast this
      rwa [Int.toNat_of_nonneg (by omega)] at this
    · exact ⟨he1, hz1, hdec, hnd, by omega⟩
  case vc5.step.isFalse =>
    rename_i s0 h0 spf x0 ret0 b y ret s1 hinv1 hc p b2 z e s hinv hm z' e'
    simp only [y, ret, z, e] at *
    simp at hinv1 hc
    obtain ⟨hf, -, -⟩ := hinv1
    have hy2 : 2 ≤ b.1 := by omega
    have hyN : b.1 ≤ N := by have := facInv_le hf; omega
    have hp : p = ((b.1.toNat.minFac : Nat) : Int) := spf_val h hy2 hyN
    have hpr := Nat.minFac_prime (show b.1.toNat ≠ 1 by omega)
    have hp2 : 2 ≤ p := by rw [hp]; have := hpr.two_le; omega
    simp at hinv hm
    obtain ⟨he0, hz1, hdec, hcase⟩ := hinv
    have hdvd : p ∣ b2.1 := Int.dvd_of_tmod_eq_zero (by simpa [z, mod] using hm)
    obtain ⟨q, hq⟩ := hdvd
    have hz' : z' = q := by
      simp only [z', z, div]; rw [hq, Int.mul_tdiv_cancel_left _ (by omega)]
    have hq1 : 1 ≤ q := by
      rcases Int.lt_or_le 0 q with h | h
      · omega
      · have : p * q ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) h
        omega
    have hbw : bitWidth q.toNat + 1 ≤ bitWidth b2.1.toNat := by
      rw [hq]
      have e1 : (p * q).toNat = p.toNat * q.toNat := Int.toNat_mul (by omega) (by omega)
      have := bitWidth_div_le (p.toNat * q.toNat) p.toNat (by omega) (by have := Nat.mul_le_mul (show 2 ≤ p.toNat by omega) (show 1 ≤ q.toNat by omega); omega)
      rw [Nat.mul_div_cancel_left _ (by omega)] at this
      rw [e1]; exact this
    have hmeas : q * 2 ≤ p * q := by nlinarith
    simp only [hz', e']
    simp
    refine ⟨⟨by omega, hq1, ?_, ?_⟩, by omega⟩
    · rw [hdec, hq, show (e + 1).toNat = e.toNat + 1 by omega, pow_succ]; ring
    · rcases hcase with ⟨e0, hc0⟩ | ⟨he1, hc1⟩
      · rw [e0] at hdec
        simp at hdec
        rw [← hdec] at hbw
        omega
      · omega
  case vc6.step.isFalse.pre =>
    rename_i s0 h0 spf x0 ret0 b y ret s1 hinv1 hc p
    simp only [y, ret] at *
    simp at hinv1 hc
    obtain ⟨hf, -, -⟩ := hinv1
    have := hf.1
    have := facInv_le hf
    simp [fuel]
    omega
  case vc7.step.isFalse.post.success =>
    rename_i s0 h0 spf x0 ret0 b y ret s1 hinv1 hc p r z e s hinv ret'
    simp only [y, ret, z, e] at *
    simp at hinv1 hc hinv
    obtain ⟨hf, ht, hsz⟩ := hinv1
    obtain ⟨he1, hz1, hdec, hnd, hc2⟩ := hinv
    have hy1 : 1 < b.1 := by omega
    have hyN : b.1 ≤ N := by have := facInv_le hf; omega
    have hp : p = ((b.1.toNat.minFac : Nat) : Int) := spf_val h (by omega) hyN
    have hpr := Nat.minFac_prime (show b.1.toNat ≠ 1 by omega)
    have hp2 : 2 ≤ p := by rw [hp]; have := hpr.two_le; omega
    rw [hp] at hdec hnd
    have hstep := facInv_step hf hy1 (e := r.2.toNat) (xn := r.1) (by omega) hdec hnd
    -- one division at least
    have hbw : bitWidth r.1.toNat + 1 ≤ bitWidth b.1.toNat := by
      set P : Int := ((b.1.toNat.minFac : Nat) : Int) with hPdef
      have hP2 : 2 ≤ P := by have := hpr.two_le; omega
      have h2 : (2 : Int) ≤ 2 ^ r.2.toNat := by
        have e2 : r.2.toNat = (r.2.toNat - 1) + 1 := by omega
        rw [e2, pow_succ]
        have : (1 : Int) ≤ 2 ^ (r.2.toNat - 1) := one_le_pow₀ (by norm_num)
        omega
      have hpow : (2 : Int) ≤ P ^ r.2.toNat := le_trans h2 (pow_le_pow_left₀ (by norm_num) hP2 _)
      have hle : r.1 * 2 ≤ b.1 :=
        calc r.1 * 2 ≤ r.1 * P ^ r.2.toNat := Int.mul_le_mul_of_nonneg_left hpow (by omega)
          _ = b.1 := hdec.symm
      have := bitWidth_div_le b.1.toNat 2 (le_refl 2) (by omega)
      have := bitWidth_mono (show r.1.toNat ≤ b.1.toNat / 2 by omega)
      omega
    simp only [ret', ret, p, hp]
    simp
    refine ⟨⟨by simpa [hp, show ((r.2.toNat : Nat) : Int) = r.2 by omega] using hstep, by omega, by omega⟩, ?_⟩
    by_contra hcon
    have := bitWidth_mono (show b.1.toNat ≤ r.1.toNat by omega)
    omega
  case vc8.pre =>
    rename_i s0 h0 spf x0 ret0
    simp only [x0, ret0]
    simp [fuel]
    exact ⟨⟨facInv_init _ (by omega), by omega⟩, by omega⟩
  case vc9.post.success =>
    rename_i s0 h0 spf x0 ret0 r ret s hinv
    simp only [ret] at *
    simp at hinv
    obtain ⟨ok, pr, hc, hsz⟩ := hinv
    exact ⟨ok, pr, by omega⟩
  all_goals simp

end Proofs.Cpp.Sieve
