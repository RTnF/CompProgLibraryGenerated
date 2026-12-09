import Mathlib.FieldTheory.Finite.Basic

/-! Discrete logarithm: the powers `x^a mod m` are periodic from `a = 32` on when `m < 2^31`, and the consequences
used by baby-step giant-step (a solution beyond 32 lies within one period, and equal powers can be cancelled). -/

namespace Proofs.DiscreteLogMath

/-- `gcd(m, x^k)`. -/
def gk (X M k : Nat) : Nat := Nat.gcd M (X ^ k)

theorem gk_succ (X M k : Nat) : gk X M (k + 1) = Nat.gcd M (X * gk X M k) := by
  unfold gk
  rw [← Nat.gcd_mul_left, ← Nat.gcd_assoc, Nat.gcd_eq_left (Dvd.intro_left X rfl), pow_succ, Nat.mul_comm]

theorem gk_dvd_succ (X M k : Nat) : gk X M k ∣ gk X M (k + 1) :=
  Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (Nat.dvd_trans (Nat.gcd_dvd_right _ _) (pow_dvd_pow X (Nat.le_succ k)))

theorem gk_pos (X M k : Nat) (hM : 0 < M) : 0 < gk X M k := Nat.gcd_pos_of_pos_left _ hM

theorem gk_le (X M k : Nat) (hM : 0 < M) : gk X M k ≤ M := Nat.le_of_dvd hM (Nat.gcd_dvd_left _ _)

theorem gk_stable (X M j : Nat) (h : gk X M j = gk X M (j + 1)) : ∀ d, gk X M (j + d) = gk X M j := by
  intro d
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [← Nat.add_assoc, gk_succ, ih, ← gk_succ, h]

theorem gk_double (X M k : Nat) (hM : 0 < M) (h : gk X M k ≠ gk X M (k + 1)) : 2 * gk X M k ≤ gk X M (k + 1) := by
  obtain ⟨c, hc⟩ := gk_dvd_succ X M k
  have hp := gk_pos X M (k + 1) hM
  have hc0 : c ≠ 0 := by rintro rfl; rw [Nat.mul_zero] at hc; omega
  have hc1 : c ≠ 1 := by rintro rfl; rw [Nat.mul_one] at hc; exact h hc.symm
  rw [hc, Nat.mul_comm 2]
  exact Nat.mul_le_mul_left _ (by omega)

theorem gk_grow (X M : Nat) (hM : 0 < M) :
    ∀ k, (∃ j, j < k ∧ gk X M j = gk X M (j + 1)) ∨ 2 ^ k ≤ gk X M k := by
  intro k
  induction k with
  | zero => right; simp [gk]
  | succ k ih =>
    rcases ih with ⟨j, hj, e⟩ | hk
    · exact Or.inl ⟨j, by omega, e⟩
    · by_cases e : gk X M k = gk X M (k + 1)
      · exact Or.inl ⟨k, by omega, e⟩
      · right
        have := gk_double X M k hM e
        rw [pow_succ]; omega

theorem gk_32 (X M : Nat) (hM : 0 < M) (hM2 : M < 2 ^ 31) : gk X M 32 = gk X M 33 := by
  rcases gk_grow X M hM 31 with ⟨j, hj, e⟩ | h
  · have h1 := gk_stable X M j e (32 - j)
    have h2 := gk_stable X M j e (33 - j)
    rw [show j + (32 - j) = 32 by omega] at h1
    rw [show j + (33 - j) = 33 by omega] at h2
    rw [h1, h2]
  · have := gk_le X M 31 hM; omega

/-- From `a = 32` on, `x^a mod m` repeats with a period `P ≤ m`. -/
theorem periodic (X M : Nat) (hM : 0 < M) (hM2 : M < 2 ^ 31) :
    ∃ P, 1 ≤ P ∧ P ≤ M ∧ ∀ a, 32 ≤ a → X ^ (a + P) % M = X ^ a % M := by
  set G := gk X M 32 with hG
  have hGd : G ∣ M := Nat.gcd_dvd_left _ _
  have hGx : G ∣ X ^ 32 := Nat.gcd_dvd_right _ _
  have hGp : 0 < G := gk_pos X M 32 hM
  set M' := M / G with hM'
  have hMe : G * M' = M := Nat.mul_div_cancel' hGd
  have hM'p : 0 < M' := by
    rcases Nat.eq_zero_or_pos M' with h | h
    · rw [h] at hMe; omega
    · exact h
  have hcop : Nat.Coprime X M' := by
    set q := Nat.gcd X M' with hq
    have h1 : G * q ∣ M := by rw [← hMe]; exact Nat.mul_dvd_mul_left G (Nat.gcd_dvd_right _ _)
    have h2 : G * q ∣ X ^ 33 := by rw [pow_succ]; exact Nat.mul_dvd_mul hGx (Nat.gcd_dvd_left _ _)
    have h3 : G * q ∣ G * 1 := by
      rw [Nat.mul_one]; have := Nat.dvd_gcd h1 h2; rwa [← gk, ← gk_32 X M hM hM2] at this
    exact Nat.eq_one_of_dvd_one (Nat.dvd_of_mul_dvd_mul_left hGp h3)
  refine ⟨Nat.totient M', Nat.totient_pos.mpr hM'p, Nat.le_trans (Nat.totient_le M') (Nat.div_le_self M G), ?_⟩
  intro a ha
  have ht : X ^ Nat.totient M' ≡ 1 [MOD M'] := Nat.ModEq.pow_totient hcop
  have h4 : X ^ a * X ^ Nat.totient M' ≡ X ^ a * 1 [MOD X ^ a * M'] := Nat.ModEq.mul_left' _ ht
  have h5 : M ∣ X ^ a * M' := by
    rw [← hMe]; exact Nat.mul_dvd_mul (Nat.dvd_trans hGx (pow_dvd_pow X ha)) (Nat.dvd_refl _)
  have := Nat.ModEq.of_dvd h5 h4
  rw [Nat.mul_one, ← pow_add] at this
  exact this

section
variable {X M C P : Nat}

/-- `x^a mod m` has period `P` from `C` on. -/
def Per (X M C P : Nat) : Prop := ∀ a, C ≤ a → X ^ (a + P) % M = X ^ a % M

theorem per_mul (h : Per X M C P) : ∀ n a, C ≤ a → X ^ (a + n * P) % M = X ^ a % M := by
  intro n
  induction n with
  | zero => intro a _; simp
  | succ n ih =>
    intro a ha
    rw [Nat.succ_mul, ← Nat.add_assoc, h _ (by omega), ih a ha]

theorem mod_mul_pow {a b : Nat} (e : a % M = b % M) (t : Nat) : (a * X ^ t) % M = (b * X ^ t) % M := by
  rw [Nat.mul_mod, e, ← Nat.mul_mod]

/-- Powers beyond `C` cancel: `x^(a+t) ≡ x^(b+t)` implies `x^a ≡ x^b`. -/
theorem per_cancel (h : Per X M C P) (hP : 1 ≤ P) {a b t : Nat} (ha : C ≤ a) (hb : C ≤ b)
    (e : X ^ (a + t) % M = X ^ (b + t) % M) : X ^ a % M = X ^ b % M := by
  have hn : t ≤ t * P := Nat.le_mul_of_pos_right t hP
  rw [← per_mul h t a ha, ← per_mul h t b hb]
  have e' := mod_mul_pow (X := X) e (t * P - t)
  rw [← pow_add, ← pow_add, Nat.add_assoc, Nat.add_assoc, Nat.add_sub_cancel' hn] at e'
  exact e'

/-- The smallest exponent beyond `C` with a given power lies within one period. -/
theorem per_first (h : Per X M C P) (hP : 1 ≤ P) {Y k : Nat} (hk : C < k) (e : X ^ k % M = Y) :
    ∃ k', C < k' ∧ k' ≤ C + P ∧ X ^ k' % M = Y := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases hkP : k ≤ C + P
    · exact ⟨k, hk, hkP, e⟩
    · have := h (k - P) (by omega)
      rw [Nat.sub_add_cancel (by omega), e] at this
      exact ih (k - P) (by omega) (by omega) this.symm
end

/-! Integer powers modulo `m` -/

/-- `x^k mod m`. -/
def pw (x m : Int) (k : Nat) : Int := x ^ k % m

/-- `y x^j mod m`, the baby-step value for `j`. -/
def vj (x y m : Int) (j : Nat) : Int := y * x ^ j % m

theorem emod_mul_emod (a b m : Int) : a % m * b % m = a * b % m := by
  rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]

theorem pw_add (x m : Int) (a t : Nat) : pw x m (a + t) = pw x m a * x ^ t % m := by
  simp only [pw]; rw [emod_mul_emod, pow_add]

theorem pw_add' (x m : Int) (a t : Nat) : pw x m a * (x ^ t % m) % m = pw x m (a + t) := by
  rw [pw_add, Int.mul_emod, Int.emod_emod, ← Int.mul_emod]

theorem vj_of {x y m : Int} {k : Nat} (h : pw x m k = y) (j : Nat) : vj x y m j = pw x m (k + j) := by
  rw [pw_add, h]; rfl

theorem periodic_int (x m : Int) (hx : 0 ≤ x) (hm : 1 ≤ m) (hm2 : m < 2 ^ 31) :
    ∃ P : Nat, 1 ≤ P ∧ (P : Int) ≤ m ∧ ∀ a, 32 ≤ a → pw x m (a + P) = pw x m a := by
  obtain ⟨P, h1, h2, h3⟩ := periodic x.toNat m.toNat (by omega) (by omega)
  have tr : ∀ k, pw x m k = ((x.toNat ^ k % m.toNat : Nat) : Int) := by
    intro k
    rw [Int.natCast_emod, Int.natCast_pow, Int.toNat_of_nonneg hx, Int.toNat_of_nonneg (by omega)]
    rfl
  refine ⟨P, h1, by omega, fun a ha => ?_⟩
  rw [tr, tr, h3 a ha]

section
variable {x m : Int} {P : Nat}

/-- `x^a mod m` has period `P` from `32` on. -/
def PerI (x m : Int) (P : Nat) : Prop := ∀ a, 32 ≤ a → pw x m (a + P) = pw x m a

theorem perI_mul (h : PerI x m P) : ∀ n a, 32 ≤ a → pw x m (a + n * P) = pw x m a := by
  intro n
  induction n with
  | zero => intro a _; simp
  | succ n ih =>
    intro a ha
    rw [Nat.succ_mul, ← Nat.add_assoc, h _ (by omega), ih a ha]

theorem perI_cancel (h : PerI x m P) (hP : 1 ≤ P) {a b t : Nat} (ha : 32 ≤ a) (hb : 32 ≤ b)
    (e : pw x m (a + t) = pw x m (b + t)) : pw x m a = pw x m b := by
  have hn : t ≤ t * P := Nat.le_mul_of_pos_right t hP
  rw [← perI_mul h t a ha, ← perI_mul h t b hb]
  have e' : pw x m (a + t) * x ^ (t * P - t) % m = pw x m (b + t) * x ^ (t * P - t) % m := by rw [e]
  rw [← pw_add, ← pw_add, Nat.add_assoc, Nat.add_assoc, Nat.add_sub_cancel' hn] at e'
  exact e'

theorem perI_first (h : PerI x m P) (hP : 1 ≤ P) {y : Int} {k : Nat} (hk : 32 < k) (e : pw x m k = y) :
    ∃ k', 32 < k' ∧ k' ≤ 32 + P ∧ pw x m k' = y := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases hkP : k ≤ 32 + P
    · exact ⟨k, hk, hkP, e⟩
    · have := h (k - P) (by omega)
      rw [Nat.sub_add_cancel (by omega), e] at this
      exact ih (k - P) (by omega) (by omega) this.symm
end

/-- `d ∈ [1, s^2]` is `i s - j` with `1 ≤ i ≤ s` and `0 ≤ j < s`. -/
theorem decomp (s d : Nat) (hs : 1 ≤ s) (hd : 1 ≤ d) (hd2 : d ≤ s * s) :
    ∃ i j, 1 ≤ i ∧ i ≤ s ∧ j < s ∧ i * s = d + j := by
  have e := Nat.div_add_mod (d - 1) s
  have hr := Nat.mod_lt (d - 1) (by omega : 0 < s)
  have hq : (d - 1) / s < s := by
    apply Nat.lt_of_mul_lt_mul_left (a := s)
    have : s * ((d - 1) / s) ≤ d - 1 := Nat.mul_div_le (d - 1) s
    omega
  refine ⟨(d - 1) / s + 1, s - 1 - (d - 1) % s, Nat.le_add_left 1 _, by omega, by omega, ?_⟩
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
  omega

section
variable {x y m : Int} {s : Nat}

/-- When some `K > 32` solves `x^K = y`, any giant-step match gives a solution. -/
theorem giant_sol {P : Nat} (hper : PerI x m P) (hP : 1 ≤ P) {K : Nat} (hK : 32 < K) (eK : pw x m K = y)
    {i j : Nat} (hi : 1 ≤ i) (hj : j < s) (e : vj x y m j = pw x m (32 + i * s)) :
    pw x m (32 + i * s - j) = y := by
  have his : s ≤ i * s := Nat.le_mul_of_pos_left s hi
  rw [vj_of eK] at e
  have e2 : pw x m ((32 + i * s - j) + j) = pw x m (K + j) := by rw [Nat.sub_add_cancel (by omega)]; exact e.symm
  rw [perI_cancel hper hP (by omega) (by omega) e2, eK]

/-- A solution beyond `32` gives a giant-step match when `m ≤ s^2`. -/
theorem giant_exists {P : Nat} (hper : PerI x m P) (hP : 1 ≤ P) (hPm : (P : Int) ≤ m) (hs : 1 ≤ s)
    (hms : m ≤ (s * s : Nat)) {K : Nat} (hK : 32 < K) (eK : pw x m K = y) :
    ∃ i j, 1 ≤ i ∧ i ≤ s ∧ j < s ∧ vj x y m j = pw x m (32 + i * s) := by
  obtain ⟨K', h1, h2, e⟩ := perI_first hper hP hK eK
  obtain ⟨i, j, hi, his, hj, hij⟩ := decomp s (K' - 32) hs (by omega) (by omega)
  refine ⟨i, j, hi, his, hj, ?_⟩
  rw [vj_of e, show K' + j = 32 + i * s by omega]

/-- The first giant step with a match and the largest matching `j` give the smallest solution. -/
theorem giant_min (hs : 1 ≤ s) {i j' : Nat} (hi : 1 ≤ i) (his : i ≤ s) (hj' : j' < s)
    (hfirst : ∀ i' j, 1 ≤ i' → i' < i → j < s → vj x y m j ≠ pw x m (32 + i' * s))
    (hmax : ∀ j, j < s → vj x y m j = pw x m (32 + i * s) → j ≤ j')
    (hlow : ∀ k, k ≤ 32 → pw x m k ≠ y) : ∀ k, k < 32 + i * s - j' → pw x m k ≠ y := by
  intro k hk e
  by_cases hk32 : k ≤ 32
  · exact hlow k hk32 e
  have hss : i * s ≤ s * s := Nat.mul_le_mul_right s his
  obtain ⟨i2, j2, hi2, hi2s, hj2, hij2⟩ := decomp s (k - 32) hs (by omega) (by omega)
  have hv : vj x y m j2 = pw x m (32 + i2 * s) := by rw [vj_of e, show k + j2 = 32 + i2 * s by omega]
  have hge : i ≤ i2 := by
    apply Classical.byContradiction; intro hc
    exact hfirst i2 j2 hi2 (by omega) hj2 hv
  have hle : i2 ≤ i := by
    have : i2 * s < (i + 1) * s := by rw [Nat.add_mul, Nat.one_mul]; omega
    have := Nat.lt_of_mul_lt_mul_right this
    omega
  have hii : i2 = i := Nat.le_antisymm hle hge
  subst hii
  have := hmax j2 hj2 hv
  omega
end

end Proofs.DiscreteLogMath
