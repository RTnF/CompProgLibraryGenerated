import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Sums over divisors and multiples, prime by prime

`dz n f y`: the sum of `f` over the divisors of `y`; `mz n f x`: over the multiples of `x` up to `n`. `Zd S`, `Zm S` are
the same sums when only the primes in `S` may divide the quotient; `zd_step` etc. add one prime to `S`.
`prime_sum_le`: the sum of `n / p` over the primes `p ≤ n` is at most `n (3 + 2 log2 (log2 n))`. -/

open Finset
open scoped Classical

namespace Proofs.DivisorMath

variable {R : Type} [CommRing R]

/-- `y = x q`, and all primes of `q` are in `S`. -/
def Rel (S : Nat → Prop) (x y : Nat) : Prop := ∃ q, y = x * q ∧ 1 ≤ q ∧ ∀ r, r.Prime → r ∣ q → S r

/-- `S` and the prime `p`. -/
abbrev Adj (S : Nat → Prop) (p : Nat) : Nat → Prop := fun r => S r ∨ r = p

theorem rel_split {S : Nat → Prop} {p : Nat} (hp : p.Prime) {x y : Nat} :
    Rel (Adj S p) x y ↔ Rel S x y ∨ Rel (Adj S p) (p * x) y := by
  constructor
  · rintro ⟨q, e, h1, h2⟩
    by_cases c : p ∣ q
    · obtain ⟨s, rfl⟩ := c
      refine Or.inr ⟨s, by rw [e]; ring, Nat.pos_of_ne_zero (by rintro rfl; simp at h1), fun r hr hd => h2 r hr (hd.mul_left p)⟩
    · refine Or.inl ⟨q, e, h1, fun r hr hd => (h2 r hr hd).resolve_right ?_⟩
      rintro rfl; exact c hd
  · rintro (⟨q, e, h1, h2⟩ | ⟨q, e, h1, h2⟩)
    · exact ⟨q, e, h1, fun r hr hd => Or.inl (h2 r hr hd)⟩
    · refine ⟨p * q, by rw [e]; ring, Nat.mul_pos hp.pos h1, fun r hr hd => ?_⟩
      rcases hr.dvd_mul.mp hd with h | h
      · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hr hp).mp h)
      · exact h2 r hr h

theorem rel_excl {S : Nat → Prop} {p : Nat} (hp : p.Prime) (hS : ¬ S p) {x y : Nat} (hx : 1 ≤ x) (h : Rel S x y) :
    ¬ Rel (Adj S p) (p * x) y := by
  rintro ⟨q', e', _, _⟩
  obtain ⟨q, e, _, h2⟩ := h
  have : q = p * q' := by
    apply Nat.eq_of_mul_eq_mul_left hx
    rw [← e, e']; ring
  exact hS (h2 p hp ⟨q', this⟩)

theorem rel_div {S : Nat → Prop} {p : Nat} (hp : p.Prime) {x y : Nat} :
    Rel S (p * x) y ↔ p ∣ y ∧ Rel S x (y / p) := by
  constructor
  · rintro ⟨q, e, h⟩
    have : y = p * (x * q) := by rw [e]; ring
    exact ⟨⟨_, this⟩, q, by rw [this, Nat.mul_div_cancel_left _ hp.pos], h⟩
  · rintro ⟨⟨s, rfl⟩, q, e, h⟩
    rw [Nat.mul_div_cancel_left _ hp.pos] at e
    exact ⟨q, by rw [e]; ring, h⟩

theorem rel_le {S : Nat → Prop} {x y : Nat} (h : Rel S x y) : x ≤ y := by
  obtain ⟨q, e, h1, _⟩ := h
  rw [e]; exact Nat.le_mul_of_pos_right x h1

noncomputable def Zd (S : Nat → Prop) (n : Nat) (f : Nat → R) (y : Nat) : R := ∑ x ∈ Icc 1 n, if Rel S x y then f x else 0
noncomputable def Zm (S : Nat → Prop) (n : Nat) (f : Nat → R) (x : Nat) : R := ∑ y ∈ Icc 1 n, if Rel S x y then f y else 0

/-- The sum over the divisors. -/
noncomputable def dz (n : Nat) (f : Nat → R) (y : Nat) : R := ∑ x ∈ Icc 1 n, if x ∣ y then f x else 0
/-- The sum over the multiples up to `n`. -/
noncomputable def mz (n : Nat) (f : Nat → R) (x : Nat) : R := ∑ y ∈ Icc 1 n, if x ∣ y then f y else 0

/-- Terms at the multiples of `p`. -/
theorem sum_dvd {n p : Nat} (hp : p.Prime) (H : Nat → R) :
    (∑ x ∈ Icc 1 n, if p ∣ x then H x else 0) = ∑ z ∈ Icc 1 n, if p * z ≤ n then H (p * z) else 0 := by
  rw [← sum_filter, ← sum_filter]
  symm
  refine sum_bij (fun z _ => p * z) ?_ ?_ ?_ ?_
  · intro z hz
    simp only [mem_filter, mem_Icc] at hz ⊢
    exact ⟨⟨Nat.mul_pos hp.pos hz.1.1, hz.2⟩, dvd_mul_right _ _⟩
  · intro a _ b _ h
    exact Nat.eq_of_mul_eq_mul_left hp.pos h
  · intro x hx
    simp only [mem_filter, mem_Icc] at hx
    obtain ⟨⟨h1, h2⟩, z, rfl⟩ := hx
    refine ⟨z, ?_, rfl⟩
    simp only [mem_filter, mem_Icc]
    have : z ≤ p * z := Nat.le_mul_of_pos_left z hp.pos
    exact ⟨⟨Nat.pos_of_ne_zero (by rintro rfl; simp at h1), by omega⟩, h2⟩
  · intro z _; rfl

/-- One term for the larger set of primes. -/
theorem term_split {S : Nat → Prop} {p : Nat} (hp : p.Prime) (hS : ¬ S p) {x y : Nat} (hx : 1 ≤ x) (a : R) :
    (if Rel (Adj S p) x y then a else 0) = (if Rel S x y then a else 0) + if Rel (Adj S p) (p * x) y then a else 0 := by
  have h1 := rel_split (S := S) hp (x := x) (y := y)
  by_cases c : Rel S x y
  · simp [h1, c, rel_excl hp hS hx c]
  · simp [h1, c]

theorem zd_step {S : Nat → Prop} {p n : Nat} (hp : p.Prime) (hS : ¬ S p) (f : Nat → R) (y : Nat) :
    Zd (Adj S p) n f y = Zd S n f y + if p ∣ y then Zd (Adj S p) n f (y / p) else 0 := by
  have e : (if p ∣ y then Zd (Adj S p) n f (y / p) else 0) =
      ∑ x ∈ Icc 1 n, if Rel (Adj S p) (p * x) y then f x else 0 := by
    unfold Zd
    by_cases c : p ∣ y
    · rw [if_pos c]
      refine sum_congr rfl (fun x _ => ?_)
      rw [if_congr (rel_div hp) rfl rfl]
      simp [c]
    · rw [if_neg c]
      symm
      refine sum_eq_zero (fun x _ => ?_)
      rw [if_neg (fun h => c ((rel_div hp).mp h).1)]
  rw [e]
  unfold Zd
  rw [← sum_add_distrib]
  exact sum_congr rfl (fun x hx => term_split hp hS (mem_Icc.mp hx).1 (f x))

theorem zm_step {S : Nat → Prop} {p n : Nat} (hp : p.Prime) (hS : ¬ S p) (f : Nat → R) {x : Nat} (hx : 1 ≤ x) :
    Zm (Adj S p) n f x = Zm S n f x + if x * p ≤ n then Zm (Adj S p) n f (x * p) else 0 := by
  have e : (if x * p ≤ n then Zm (Adj S p) n f (x * p) else 0) = Zm (Adj S p) n f (p * x) := by
    rw [mul_comm]
    by_cases c : p * x ≤ n
    · rw [if_pos c]
    · rw [if_neg c]
      unfold Zm
      symm
      refine sum_eq_zero (fun y hy => ?_)
      rw [if_neg (fun h => c ((rel_le h).trans (mem_Icc.mp hy).2))]
  rw [e]
  unfold Zm
  rw [← sum_add_distrib]
  exact sum_congr rfl (fun y _ => term_split hp hS hx (f y))

theorem zd_mob {S : Nat → Prop} {p n : Nat} (hp : p.Prime) (hS : ¬ S p) {F G : Nat → R}
    (hG : ∀ m, 1 ≤ m → m ≤ n → G m = F m - if p ∣ m then F (m / p) else 0) {y : Nat} (hy : y ≤ n) :
    Zd (Adj S p) n G y = Zd S n F y := by
  have h1 : Zd (Adj S p) n G y = (∑ x ∈ Icc 1 n, if Rel (Adj S p) x y then F x else 0) -
      ∑ x ∈ Icc 1 n, if p ∣ x then (if Rel (Adj S p) x y then F (x / p) else 0) else 0 := by
    unfold Zd
    rw [← sum_sub_distrib]
    refine sum_congr rfl (fun x hx => ?_)
    rw [hG x (mem_Icc.mp hx).1 (mem_Icc.mp hx).2]
    split_ifs <;> simp
  have h2 : (∑ x ∈ Icc 1 n, if Rel (Adj S p) x y then F x else 0) =
      Zd S n F y + ∑ x ∈ Icc 1 n, if Rel (Adj S p) (p * x) y then F x else 0 := by
    unfold Zd
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun x hx => term_split hp hS (mem_Icc.mp hx).1 (F x))
  rw [h1, h2, sum_dvd hp, add_sub_assoc, add_eq_left, sub_eq_zero]
  refine sum_congr rfl (fun z _ => ?_)
  rw [Nat.mul_div_cancel_left _ hp.pos]
  by_cases c : p * z ≤ n
  · rw [if_pos c]
  · rw [if_neg c, if_neg (fun h => c ((rel_le h).trans hy))]

theorem zm_mob {S : Nat → Prop} {p n : Nat} (hp : p.Prime) (hS : ¬ S p) {F G : Nat → R}
    (hG : ∀ m, 1 ≤ m → m ≤ n → G m = F m - if m * p ≤ n then F (m * p) else 0) {x : Nat} (hx : 1 ≤ x) :
    Zm (Adj S p) n G x = Zm S n F x := by
  have h1 : Zm (Adj S p) n G x = (∑ y ∈ Icc 1 n, if Rel (Adj S p) x y then F y else 0) -
      ∑ y ∈ Icc 1 n, if p * y ≤ n then (if Rel (Adj S p) x y then F (p * y) else 0) else 0 := by
    unfold Zm
    rw [← sum_sub_distrib]
    refine sum_congr rfl (fun y hy => ?_)
    rw [hG y (mem_Icc.mp hy).1 (mem_Icc.mp hy).2, mul_comm y p]
    split_ifs <;> simp
  have h2 : (∑ y ∈ Icc 1 n, if Rel (Adj S p) x y then F y else 0) =
      Zm S n F x + ∑ y ∈ Icc 1 n, if Rel (Adj S p) (p * x) y then F y else 0 := by
    unfold Zm
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun y _ => term_split hp hS hx (F y))
  have h3 : (∑ y ∈ Icc 1 n, if Rel (Adj S p) (p * x) y then F y else 0) =
      ∑ y ∈ Icc 1 n, if p ∣ y then (if Rel (Adj S p) x (y / p) then F y else 0) else 0 := by
    refine sum_congr rfl (fun y _ => ?_)
    rw [if_congr (rel_div hp) rfl rfl]
    split_ifs <;> simp_all
  rw [h1, h2, h3, sum_dvd hp, add_sub_assoc, add_eq_left, sub_eq_zero]
  refine sum_congr rfl (fun z _ => ?_)
  rw [Nat.mul_div_cancel_left _ hp.pos]

theorem rel_none {S : Nat → Prop} (hS : ∀ r, ¬ S r) {x y : Nat} : Rel S x y ↔ x = y := by
  constructor
  · rintro ⟨q, e, h1, h2⟩
    have : q = 1 := by
      by_contra c
      obtain ⟨r, hr, hd⟩ := Nat.exists_prime_and_dvd c
      exact hS r (h2 r hr hd)
    rw [e, this, mul_one]
  · rintro rfl
    exact ⟨1, by simp, le_refl _, fun r hr hd => absurd (Nat.dvd_one.mp hd) hr.one_lt.ne'⟩

theorem rel_all {S : Nat → Prop} {n : Nat} (hS : ∀ r, r.Prime → r ≤ n → S r) {x y : Nat} (h1 : 1 ≤ y) (h2 : y ≤ n) :
    Rel S x y ↔ x ∣ y := by
  constructor
  · rintro ⟨q, e, _⟩; exact ⟨q, e⟩
  · rintro ⟨q, rfl⟩
    have hq : 1 ≤ q := Nat.pos_of_ne_zero (by rintro rfl; simp at h1)
    have hx : 1 ≤ x := Nat.pos_of_ne_zero (by rintro rfl; simp at h1)
    refine ⟨q, rfl, hq, fun r hr hd => hS r hr ?_⟩
    have := Nat.le_of_dvd hq hd
    have : q ≤ x * q := Nat.le_mul_of_pos_left q hx
    omega

theorem zd_none {S : Nat → Prop} (hS : ∀ r, ¬ S r) {n : Nat} (f : Nat → R) {y : Nat} (h1 : 1 ≤ y) (h2 : y ≤ n) :
    Zd S n f y = f y := by
  unfold Zd
  simp only [rel_none hS]
  rw [sum_ite_eq', if_pos (mem_Icc.mpr ⟨h1, h2⟩)]

theorem zm_none {S : Nat → Prop} (hS : ∀ r, ¬ S r) {n : Nat} (f : Nat → R) {x : Nat} (h1 : 1 ≤ x) (h2 : x ≤ n) :
    Zm S n f x = f x := by
  unfold Zm
  simp only [rel_none hS]
  rw [sum_ite_eq, if_pos (mem_Icc.mpr ⟨h1, h2⟩)]

theorem zd_all {S : Nat → Prop} {n : Nat} (hS : ∀ r, r.Prime → r ≤ n → S r) (f : Nat → R) {y : Nat} (h1 : 1 ≤ y)
    (h2 : y ≤ n) : Zd S n f y = dz n f y := by
  unfold Zd dz
  exact sum_congr rfl (fun x _ => if_congr (rel_all hS h1 h2) rfl rfl)

theorem zm_all {S : Nat → Prop} {n : Nat} (hS : ∀ r, r.Prime → r ≤ n → S r) (f : Nat → R) (x : Nat) :
    Zm S n f x = mz n f x := by
  unfold Zm mz
  exact sum_congr rfl (fun y hy => if_congr (rel_all hS (mem_Icc.mp hy).1 (mem_Icc.mp hy).2) rfl rfl)

/-! ## The transforms are injective -/

theorem dz_inj {n : Nat} {f g : Nat → R} (h : ∀ y, 1 ≤ y → y ≤ n → dz n f y = dz n g y) :
    ∀ y, 1 ≤ y → y ≤ n → f y = g y := by
  intro y
  induction y using Nat.strong_induction_on with
  | _ y ih =>
    intro h1 h2
    have hm : y ∈ Icc 1 n := mem_Icc.mpr ⟨h1, h2⟩
    have := h y h1 h2
    unfold dz at this
    rw [← add_sum_erase _ _ hm, ← add_sum_erase _ _ hm, if_pos (dvd_refl y), if_pos (dvd_refl y)] at this
    rw [sum_congr rfl (g := fun x => if x ∣ y then g x else 0) (fun x hx => ?_)] at this
    · exact add_right_cancel this
    · obtain ⟨hx1, hx2⟩ := mem_erase.mp hx
      by_cases c : x ∣ y
      · rw [if_pos c, if_pos c]
        have := Nat.le_of_dvd h1 c
        exact ih x (by omega) (mem_Icc.mp hx2).1 (mem_Icc.mp hx2).2
      · rw [if_neg c, if_neg c]

theorem mz_inj {n : Nat} {f g : Nat → R} (h : ∀ x, 1 ≤ x → x ≤ n → mz n f x = mz n g x) :
    ∀ x, 1 ≤ x → x ≤ n → f x = g x := by
  have key : ∀ d x, n - x = d → 1 ≤ x → x ≤ n → f x = g x := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro x hd h1 h2
      have hm : x ∈ Icc 1 n := mem_Icc.mpr ⟨h1, h2⟩
      have := h x h1 h2
      unfold mz at this
      rw [← add_sum_erase _ _ hm, ← add_sum_erase _ _ hm, if_pos (dvd_refl x), if_pos (dvd_refl x)] at this
      rw [sum_congr rfl (g := fun y => if x ∣ y then g y else 0) (fun y hy => ?_)] at this
      · exact add_right_cancel this
      · obtain ⟨hy1, hy2⟩ := mem_erase.mp hy
        obtain ⟨hy3, hy4⟩ := mem_Icc.mp hy2
        by_cases c : x ∣ y
        · rw [if_pos c, if_pos c]
          have := Nat.le_of_dvd hy3 c
          exact ih (n - y) (by omega) y rfl hy3 hy4
        · rw [if_neg c, if_neg c]
  exact fun x => key _ x rfl

/-! ## The convolutions -/

/-- The sum of `f u * g v` over the pairs with `P u v`. -/
noncomputable def pairSum (n : Nat) (f g : Nat → R) (P : Nat → Nat → Prop) : R :=
  ∑ u ∈ Icc 1 n, ∑ v ∈ Icc 1 n, if P u v then f u * g v else 0

theorem pairSum_congr {n : Nat} (f g : Nat → R) {P Q : Nat → Nat → Prop} (h : ∀ u v, P u v ↔ Q u v) :
    pairSum n f g P = pairSum n f g Q := by
  have : P = Q := by funext u v; exact propext (h u v)
  rw [this]

theorem pair_mul {n : Nat} (f g : Nat → R) (P Q : Nat → Prop) [DecidablePred P] [DecidablePred Q] :
    (∑ u ∈ Icc 1 n, if P u then f u else 0) * (∑ v ∈ Icc 1 n, if Q v then g v else 0) =
      pairSum n f g (fun u v => P u ∧ Q v) := by
  unfold pairSum
  rw [sum_mul_sum]
  refine sum_congr rfl (fun u _ => sum_congr rfl (fun v _ => ?_))
  by_cases c : P u <;> by_cases d : Q v <;> simp [c, d]

/-- Collecting the pairs by the value of `w`. -/
theorem pair_collect {n : Nat} (f g : Nat → R) (w : Nat → Nat → Nat) (C : Nat → Prop) [DecidablePred C]
    (hw : ∀ u ∈ Icc 1 n, ∀ v ∈ Icc 1 n, C (w u v) → w u v ∈ Icc 1 n) :
    (∑ m ∈ Icc 1 n, if C m then pairSum n f g (fun u v => w u v = m) else 0) =
      pairSum n f g (fun u v => C (w u v)) := by
  have : ∀ m ∈ Icc 1 n, (if C m then pairSum n f g (fun u v => w u v = m) else 0) =
      ∑ u ∈ Icc 1 n, ∑ v ∈ Icc 1 n, if w u v = m then (if C (w u v) then f u * g v else 0) else 0 := by
    intro m _
    by_cases c : C m
    · rw [if_pos c]
      unfold pairSum
      refine sum_congr rfl (fun u _ => sum_congr rfl (fun v _ => ?_))
      by_cases e : w u v = m
      · rw [if_pos e, if_pos e, e, if_pos c]
      · rw [if_neg e, if_neg e]
    · rw [if_neg c]
      symm
      refine sum_eq_zero (fun u _ => sum_eq_zero (fun v _ => ?_))
      by_cases e : w u v = m
      · rw [if_pos e, e, if_neg c]
      · rw [if_neg e]
  refine (sum_congr rfl this).trans ?_
  unfold pairSum
  rw [sum_comm]
  refine sum_congr rfl (fun u hu => ?_)
  rw [sum_comm]
  refine sum_congr rfl (fun v hv => ?_)
  rw [sum_ite_eq]
  by_cases c : C (w u v)
  · rw [if_pos (hw u hu v hv c), if_pos c, if_pos c]
  · rw [if_neg c, if_neg c, ite_self]

theorem gcd_conv {n : Nat} (f g : Nat → R) {x : Nat} :
    mz n (fun m => pairSum n f g (fun u v => Nat.gcd u v = m)) x = mz n f x * mz n g x := by
  unfold mz
  rw [pair_mul, pair_collect f g Nat.gcd (fun m => x ∣ m)]
  · exact pairSum_congr f g (fun u v => Nat.dvd_gcd_iff)
  · intro u hu v _ _
    have h := mem_Icc.mp hu
    have := Nat.gcd_le_left v h.1
    exact mem_Icc.mpr ⟨Nat.gcd_pos_of_pos_left v h.1, by omega⟩

theorem lcm_conv {n : Nat} (f g : Nat → R) {y : Nat} (h1 : 1 ≤ y) (h2 : y ≤ n) :
    dz n (fun m => pairSum n f g (fun u v => Nat.lcm u v = m)) y = dz n f y * dz n g y := by
  unfold dz
  rw [pair_mul, pair_collect f g Nat.lcm (fun m => m ∣ y)]
  · exact pairSum_congr f g (fun u v => Nat.lcm_dvd_iff)
  · intro u hu v hv hd
    have := Nat.le_of_dvd h1 hd
    exact mem_Icc.mpr ⟨Nat.lcm_pos (mem_Icc.mp hu).1 (mem_Icc.mp hv).1, by omega⟩

/-! ## The sum of `n / p` over the primes -/

theorem prime_dvd_factorial {p : Nat} (hp : p.Prime) {m : Nat} (h : p ∣ m.factorial) : p ≤ m := by
  induction m with
  | zero => exact absurd (Nat.dvd_one.mp h) hp.one_lt.ne'
  | succ m ih =>
    rw [Nat.factorial_succ] at h
    rcases hp.dvd_mul.mp h with h | h
    · exact Nat.le_of_dvd (by omega) h
    · have := ih h; omega

/-- The primes in `(m, 2m]`. -/
def blk (m : Nat) : Finset Nat := (Ioc m (2 * m)).filter Nat.Prime

theorem blk_prod (m : Nat) : m ^ (blk m).card ≤ 4 ^ m := by
  have hdvd : ∏ p ∈ blk m, p ∣ m.centralBinom := by
    refine Finset.prod_primes_dvd _ (fun p hp => (Nat.prime_iff.mp (mem_filter.mp hp).2)) (fun p hp => ?_)
    obtain ⟨h1, hp⟩ := mem_filter.mp hp
    obtain ⟨h1, h2⟩ := mem_Ioc.mp h1
    have e := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
    rw [show 2 * m - m = m by omega, ← Nat.centralBinom_eq_two_mul_choose] at e
    have hd : p ∣ m.centralBinom * m.factorial * m.factorial := by
      rw [e]; exact Nat.dvd_factorial hp.pos h2
    rcases hp.dvd_mul.mp hd with h | h
    · rcases hp.dvd_mul.mp h with h | h
      · exact h
      · have := prime_dvd_factorial hp h; omega
    · have := prime_dvd_factorial hp h; omega
  have h1 : m ^ (blk m).card ≤ ∏ p ∈ blk m, p := by
    rw [← prod_const]
    exact Finset.prod_le_prod (fun p hp => (mem_Ioc.mp (mem_filter.mp hp).1).1.le)
  exact h1.trans ((Nat.le_of_dvd (Nat.centralBinom_pos m) hdvd).trans (Nat.centralBinom_le_four_pow m))

theorem blk_card (k : Nat) : k * (blk (2 ^ k)).card ≤ 2 * 2 ^ k := by
  have := blk_prod (2 ^ k)
  rw [← pow_mul, show (4 : Nat) = 2 ^ 2 by norm_num, ← pow_mul] at this
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp this

theorem blk_sum (n k : Nat) (hk : 1 ≤ k) : ∑ p ∈ blk (2 ^ k), n / p ≤ 2 * n / k := by
  rw [Nat.le_div_iff_mul_le hk]
  have h1 : ∑ p ∈ blk (2 ^ k), n / p ≤ (blk (2 ^ k)).card * (n / 2 ^ k) := by
    rw [← smul_eq_mul]
    refine sum_le_card_nsmul _ _ _ (fun p hp => ?_)
    exact Nat.div_le_div_left (mem_Ioc.mp (mem_filter.mp hp).1).1.le (Nat.two_pow_pos k)
  have h2 := blk_card k
  have h3 : 2 ^ k * (n / 2 ^ k) ≤ n := Nat.mul_div_le n _
  calc (∑ p ∈ blk (2 ^ k), n / p) * k ≤ ((blk (2 ^ k)).card * (n / 2 ^ k)) * k := Nat.mul_le_mul_right k h1
    _ = (k * (blk (2 ^ k)).card) * (n / 2 ^ k) := by ring
    _ ≤ (2 * 2 ^ k) * (n / 2 ^ k) := Nat.mul_le_mul_right _ h2
    _ = 2 * (2 ^ k * (n / 2 ^ k)) := by ring
    _ ≤ 2 * n := Nat.mul_le_mul_left 2 h3

theorem primes_dyadic (n j : Nat) :
    ∑ p ∈ (Icc 1 (2 ^ (j + 1))).filter Nat.Prime, n / p ≤ n + ∑ k ∈ Ico 1 (j + 1), 2 * n / k := by
  induction j with
  | zero =>
    have : (Icc 1 (2 ^ (0 + 1))).filter Nat.Prime = {2} := by decide
    rw [this]
    simp
    exact Nat.div_le_self n 2
  | succ j ih =>
    have hs : (Icc 1 (2 ^ (j + 1 + 1))).filter Nat.Prime ⊆ (Icc 1 (2 ^ (j + 1))).filter Nat.Prime ∪ blk (2 ^ (j + 1)) := by
      intro p hp
      obtain ⟨h1, h2⟩ := mem_filter.mp hp
      obtain ⟨h3, h4⟩ := mem_Icc.mp h1
      rw [mem_union]
      by_cases c : p ≤ 2 ^ (j + 1)
      · exact Or.inl (mem_filter.mpr ⟨mem_Icc.mpr ⟨h3, c⟩, h2⟩)
      · refine Or.inr (mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, ?_⟩, h2⟩)
        rw [pow_succ] at h4; omega
    have h1 := sum_le_sum_of_subset (f := fun p => n / p) hs
    have h2 := sum_union_inter (s₁ := (Icc 1 (2 ^ (j + 1))).filter Nat.Prime) (s₂ := blk (2 ^ (j + 1)))
      (f := fun p => n / p)
    have h3 := blk_sum n (j + 1) (by omega)
    rw [sum_Ico_succ_top (by omega)]
    omega

theorem harmonic_dyadic (X j : Nat) : ∑ k ∈ Ico 1 (2 ^ j), X / k ≤ j * X := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hp := Nat.two_pow_pos j
    rw [← sum_Ico_consecutive (fun k => X / k) (show 1 ≤ 2 ^ j from hp) (show 2 ^ j ≤ 2 ^ (j + 1) by rw [pow_succ]; omega)]
    have : ∑ k ∈ Ico (2 ^ j) (2 ^ (j + 1)), X / k ≤ 2 ^ j * (X / 2 ^ j) := by
      have hc : (Ico (2 ^ j) (2 ^ (j + 1))).card = 2 ^ j := by rw [Nat.card_Ico, pow_succ]; omega
      have := sum_le_card_nsmul (Ico (2 ^ j) (2 ^ (j + 1))) (fun k => X / k) (X / 2 ^ j)
        (fun k hk => Nat.div_le_div_left (mem_Ico.mp hk).1 hp)
      rw [hc, smul_eq_mul] at this
      exact this
    have h3 : 2 ^ j * (X / 2 ^ j) ≤ X := Nat.mul_div_le X _
    rw [Nat.succ_mul]
    omega

/-- The sum of `n / p` over the primes up to `n` is `O(n log log n)`. -/
theorem prime_sum_le (n : Nat) :
    ∑ p ∈ (Icc 1 n).filter Nat.Prime, n / p ≤ n * (3 + 2 * Nat.log2 (Nat.log2 n)) := by
  let L := Nat.log2 n
  let J := Nat.log2 L
  have h1 : n < 2 ^ (L + 1) := Nat.lt_log2_self
  have h2 : L < 2 ^ (J + 1) := Nat.lt_log2_self
  have s1 : ∑ p ∈ (Icc 1 n).filter Nat.Prime, n / p ≤ ∑ p ∈ (Icc 1 (2 ^ (L + 1))).filter Nat.Prime, n / p :=
    sum_le_sum_of_subset (filter_subset_filter _ (Icc_subset_Icc (le_refl _) h1.le))
  have s2 := primes_dyadic n L
  have s3 : ∑ k ∈ Ico 1 (L + 1), 2 * n / k ≤ ∑ k ∈ Ico 1 (2 ^ (J + 1)), 2 * n / k :=
    sum_le_sum_of_subset (Ico_subset_Ico (le_refl _) h2)
  have s4 := harmonic_dyadic (2 * n) (J + 1)
  have e : n * (3 + 2 * J) = n + (J + 1) * (2 * n) := by ring
  show _ ≤ n * (3 + 2 * J)
  omega

end Proofs.DivisorMath
