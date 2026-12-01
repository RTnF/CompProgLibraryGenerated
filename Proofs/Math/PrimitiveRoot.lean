import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum.Prime

/-! # Primitive roots modulo a prime (library/fps/convolution.hpp, `primitive_root_constexpr`)

`IsPRoot m g`: the residue of `g` has order `m - 1`. For a prime `m` such a `g` exists in `[1, m)` (`exists_proot`),
and `g` with `g mod m ≠ 0` is one iff `g^((m-1)/q) ≢ 1` for every prime `q ∣ m - 1` (`proot_iff`). `pm` is a binary
modular power that the kernel can evaluate (`pm_eq`). -/

namespace Proofs.PrimitiveRoot

/-- The residue of `g` has order `m - 1`. -/
def IsPRoot (m g : Nat) : Prop := orderOf (g : ZMod m) = m - 1

theorem exists_proot (m : Nat) (hm : m.Prime) : ∃ g, 1 ≤ g ∧ g < m ∧ IsPRoot m g := by
  haveI := Fact.mk hm
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := (ZMod m)ˣ)
  have hord : orderOf (u : ZMod m) = m - 1 := by
    rw [orderOf_units, orderOf_eq_card_of_forall_mem_zpowers hu, Nat.card_eq_fintype_card, ZMod.card_units]
  refine ⟨(u : ZMod m).val, ?_, ZMod.val_lt _, ?_⟩
  · rw [Nat.one_le_iff_ne_zero, ne_eq, ZMod.val_eq_zero]; exact u.ne_zero
  · unfold IsPRoot; rw [ZMod.natCast_zmod_val]; exact hord

/-- The order criterion for a residue `g` that is not `0` modulo the prime `m`. -/
theorem proot_iff (m g : Nat) (hm : m.Prime) (hg : (g : ZMod m) ≠ 0) :
    IsPRoot m g ↔ ∀ q, q.Prime → q ∣ m - 1 → (g : ZMod m) ^ ((m - 1) / q) ≠ 1 := by
  haveI := Fact.mk hm
  have hpow : (g : ZMod m) ^ (m - 1) = 1 := ZMod.pow_card_sub_one_eq_one hg
  constructor
  · intro h q hq hqd he
    have hdvd := orderOf_dvd_of_pow_eq_one he
    unfold IsPRoot at h; rw [h] at hdvd
    have h1 : 0 < m - 1 := by have := hm.two_le; omega
    have hlt : (m - 1) / q < m - 1 := Nat.div_lt_self h1 hq.one_lt
    have hpos : 0 < (m - 1) / q := Nat.div_pos (Nat.le_of_dvd h1 hqd) hq.pos
    exact absurd (Nat.le_of_dvd hpos hdvd) (by omega)
  · intro h
    exact orderOf_eq_of_pow_and_pow_div_prime (by have := hm.two_le; omega) hpow h

/-- Binary modular power with structural recursion on a step bound (the kernel evaluates it). -/
def pmAux : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, m => 1 % m
  | k + 1, b, e, m => if e = 0 then 1 % m else
      (if e % 2 = 1 then b % m else 1) * pmAux k (b * b % m) (e / 2) m % m

def pm (b e m : Nat) : Nat := pmAux 64 b e m

theorem pmAux_eq : ∀ (k b e m : Nat), e < 2 ^ k → pmAux k b e m = b ^ e % m := by
  intro k
  induction k with
  | zero => intro b e m h; simp at h; subst h; simp [pmAux]
  | succ k ih =>
    intro b e m h
    simp only [pmAux]
    split
    · rename_i he; subst he; simp
    · rw [ih _ _ _ (by rw [Nat.pow_succ] at h; omega)]
      have hs : b ^ e = (if e % 2 = 1 then b else 1) * (b * b) ^ (e / 2) := by
        have h2 : e = 2 * (e / 2) + e % 2 := (Nat.div_add_mod e 2).symm
        conv_lhs => rw [h2, pow_add, pow_mul, sq]
        rcases Nat.mod_two_eq_zero_or_one e with h0 | h1
        · rw [h0]; simp
        · rw [h1, pow_one, if_pos rfl, mul_comm]
      rw [hs, Nat.mul_mod, ← Nat.pow_mod]
      split
      · simp [Nat.mul_mod, Nat.mod_mod]
      · simp only [Nat.mod_mod]; rw [← Nat.mul_mod, one_mul]

theorem pm_eq (b e m : Nat) (h : e < 2 ^ 64) : pm b e m = b ^ e % m := pmAux_eq 64 b e m h

/-- A computed power check as a statement about residues. -/
theorem zmod_pow_ne_one (m b e : Nat) (hm : 2 ≤ m) (h : e < 2 ^ 64) (hc : pm b e m ≠ 1) :
    (b : ZMod m) ^ e ≠ 1 := by
  intro he
  apply hc
  rw [pm_eq b e m h]
  have : ((b ^ e : Nat) : ZMod m) = ((1 : Nat) : ZMod m) := by push_cast; exact he
  rw [ZMod.natCast_eq_natCast_iff'] at this
  rw [this, Nat.mod_eq_of_lt (by omega)]

/-- A computed check over a list containing every prime factor of `m - 1`. -/
theorem proot_of_checks (m g : Nat) (fs : List Nat) (hm : m.Prime) (hg : (g : ZMod m) ≠ 0)
    (hfac : ∀ q, q.Prime → q ∣ m - 1 → q ∈ fs) (hm64 : m < 2 ^ 64) (hc : ∀ q ∈ fs, pm g ((m - 1) / q) m ≠ 1) :
    IsPRoot m g := by
  rw [proot_iff m g hm hg]
  intro q hq hqd
  exact zmod_pow_ne_one m g _ hm.two_le (by have := Nat.div_le_self (m - 1) q; omega) (hc q (hfac q hq hqd))

/-- A prime dividing a product of prime powers is one of the primes. -/
theorem prime_dvd_prod {q : Nat} (hq : q.Prime) : ∀ (l : List (Nat × Nat)), (∀ pe ∈ l, pe.1.Prime) →
    q ∣ (l.map fun pe => pe.1 ^ pe.2).prod → q ∈ l.map Prod.fst
  | [], _, h => by
    simp only [List.map_nil, List.prod_nil, Nat.dvd_one] at h
    exact absurd hq (h ▸ Nat.not_prime_one)
  | pe :: l, hp, h => by
    simp only [List.map_cons, List.prod_cons] at h
    rcases (Nat.Prime.dvd_mul hq).1 h with h1 | h1
    · rw [List.map_cons, List.mem_cons]; left
      exact (Nat.prime_dvd_prime_iff_eq hq (hp pe List.mem_cons_self)).1 (hq.dvd_of_dvd_pow h1)
    · rw [List.map_cons]
      exact List.mem_cons_of_mem _ (prime_dvd_prod hq l (fun x hx => hp x (List.mem_cons_of_mem _ hx)) h1)

theorem zmod_ne_zero (m g : Nat) (h1 : 1 ≤ g) (h2 : g < m) : (g : ZMod m) ≠ 0 := by
  rw [ne_eq, ZMod.natCast_eq_zero_iff]; intro h; exact absurd (Nat.le_of_dvd (by omega) h) (by omega)

/-- `g` is a primitive root modulo the prime `m` when `m - 1` is the product of the prime powers `l` and the
checks hold. -/
theorem proot_fact (m g : Nat) (l : List (Nat × Nat)) (hm : m.Prime) (h1 : 1 ≤ g) (h2 : g < m) (hm64 : m < 2 ^ 64)
    (hl : (l.map fun pe => pe.1 ^ pe.2).prod = m - 1) (hp : ∀ pe ∈ l, pe.1.Prime)
    (hc : ∀ q ∈ l.map Prod.fst, pm g ((m - 1) / q) m ≠ 1) : IsPRoot m g :=
  proot_of_checks m g _ hm (zmod_ne_zero m g h1 h2) (fun q hq hd => prime_dvd_prod hq l hp (hl ▸ hd)) hm64 hc

theorem proot_998244353 (hm : (998244353 : Nat).Prime) : IsPRoot 998244353 3 :=
  proot_fact _ _ [(2, 23), (7, 1), (17, 1)] hm (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro pe hpe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe; rcases hpe with rfl | rfl | rfl <;> norm_num)
    (by intro q hq; simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl <;> decide)

theorem proot_167772161 (hm : (167772161 : Nat).Prime) : IsPRoot 167772161 3 :=
  proot_fact _ _ [(2, 25), (5, 1)] hm (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro pe hpe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe; rcases hpe with rfl | rfl <;> norm_num)
    (by intro q hq; simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> decide)

theorem proot_469762049 (hm : (469762049 : Nat).Prime) : IsPRoot 469762049 3 :=
  proot_fact _ _ [(2, 26), (7, 1)] hm (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro pe hpe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe; rcases hpe with rfl | rfl <;> norm_num)
    (by intro q hq; simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> decide)

theorem proot_754974721 (hm : (754974721 : Nat).Prime) : IsPRoot 754974721 11 :=
  proot_fact _ _ [(2, 24), (3, 2), (5, 1)] hm (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro pe hpe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe; rcases hpe with rfl | rfl | rfl <;> norm_num)
    (by intro q hq; simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl <;> decide)

theorem proot_two : IsPRoot 2 1 := by
  unfold IsPRoot; rw [Nat.cast_one, orderOf_one]

/-- A computed check `g^((m-1)/q) ≡ 1` for a prime `q ∣ m - 1` rules `g` out. -/
theorem not_proot_of_check (m g q : Nat) (hm : m.Prime) (hg : (g : ZMod m) ≠ 0) (hq : q.Prime) (hqd : q ∣ m - 1)
    (hm64 : m < 2 ^ 64) (hc : pm g ((m - 1) / q) m = 1) : ¬ IsPRoot m g := by
  rw [proot_iff m g hm hg]
  intro h
  apply h q hq hqd
  rw [pm_eq g _ m (by have := Nat.div_le_self (m - 1) q; omega)] at hc
  have : ((g ^ ((m - 1) / q) : Nat) : ZMod m) = ((1 : Nat) : ZMod m) := by
    rw [ZMod.natCast_eq_natCast_iff', hc, Nat.mod_eq_of_lt hm.one_lt]
  push_cast at this; exact this

theorem not_proot_two (m : Nat) (hm : m.Prime) (hm64 : m < 2 ^ 64) (h3 : 3 ≤ m) (hc : pm 2 ((m - 1) / 2) m = 1) :
    ¬ IsPRoot m 2 :=
  not_proot_of_check m 2 2 hm (zmod_ne_zero m 2 (by norm_num) (by omega)) Nat.prime_two
    (by rcases hm.eq_two_or_odd with h | h <;> omega) hm64 hc

end Proofs.PrimitiveRoot
