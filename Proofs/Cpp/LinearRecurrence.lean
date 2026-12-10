import Proofs.Cpp.Gen.LinearRecurrence
import Proofs.Math.LrecMath
import Proofs.Cpp.FormalPowerSeries

/-! # `bostan_mori`, `linear_recurrence` (library/fps/linear_recurrence.hpp)

`bostan_mori p q k` is the coefficient of `x^k` in `p / q` and `linear_recurrence a c k` is the term `k` of the sequence.
`h` bounds the lengths by `2^h`; the transform lengths need `2^(h+1) ∣ m - 1`. -/

open Std.Do Proofs.Cpp Proofs.Cpp.Gen Proofs.FpsMath Proofs.LrecMath Proofs.Cpp.Convolution
open Proofs.Cpp.FormalPowerSeries Polynomial

namespace Proofs.Cpp.LinearRecurrence

variable {m : UInt32} [TemplateConstraint ((2 : UInt32) ≤ m)] [Fact m.toNat.Prime]

/-- The state of `bostan_mori`: the wanted coefficient `t` is the coefficient `k` of `p / q`. -/
def Good (t : ZMod m.toNat) (h : Nat) (p q : Array (cp.ModInt m)) (k : Nat) : Prop :=
  Vs p ∧ Vs q ∧ 0 < p.size ∧ 0 < q.size ∧ p.size ≤ 2 ^ h ∧ q.size ≤ 2 ^ h ∧ z q[0]! ≠ 0 ∧
    ∃ S : (ZMod m.toNat)[X], EqM (k + 1) (P q * S) (P p) ∧ S.coeff k = t

/-- The coefficients of `q(-x)`. -/
def rc (q : Array (cp.ModInt m)) (i : Nat) : cp.ModInt m := if i % 2 = 0 then q[i]! else default - q[i]!

theorem rc_spec {q : Array (cp.ModInt m)} (hq : Vs q) (i : Nat) :
    V (rc q i) ∧ z (rc q i) = if i % 2 = 0 then z q[i]! else - z q[i]! := by
  unfold rc
  split
  · exact ⟨vs_all hq i, rfl⟩
  · exact v_neg hq i

theorem two_ne {h : Nat} (hd : 2 ^ (h + 1) ∣ m.toNat - 1) : (2 : ZMod m.toNat) ≠ 0 := by
  have hm1 : 1 < m.toNat := (Fact.out : m.toNat.Prime).one_lt
  have h1 := Nat.le_of_dvd (by omega) hd
  rw [pow_succ] at h1
  have := Nat.one_le_two_pow (n := h)
  have := cast_ne (m := m) (x := 2) (by omega) (by omega)
  exact_mod_cast this

theorem good_step {t : ZMod m.toNat} {h k : Nat} {p q r u v p' q' : Array (cp.ModInt m)} {np : Nat}
    (hG : Good t h p q k) (hd : 2 ^ (h + 1) ∣ m.toNat - 1) (hr : Filled r (rc q) q.size q.size)
    (hus : u.size = p.size + r.size - 1) (hu : Vs u) (hPu : P u = P p * P r)
    (hvs : v.size = q.size + r.size - 1) (hv : Vs v) (hPv : P v = P q * P r) (hnp : np = (u.size + 1) / 2)
    (hp' : Filled p' (fun x => u[2 * x + k % 2]!) np np) (hq' : Filled q' (fun x => v[2 * x]!) q.size q.size) :
    Good t h p' q' (k / 2) := by
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, S, g8, g9⟩ := hG
  have hR : ∀ i, (P r).coeff i = if i % 2 = 0 then (P q).coeff i else -(P q).coeff i := by
    intro i
    rw [coeff_P r, coeff_P q]
    by_cases c : i < q.size
    · rw [filled_done hr i c, (rc_spec g2 i).2]
    · rw [get_oob (by rw [hr.1]; omega), get_oob (by omega), default_spec.2]; simp
  have hP : ∀ i, (P p').coeff i = (P p * P r).coeff (2 * i + k % 2) := by
    intro i
    rw [← hPu, coeff_P, coeff_P]
    by_cases c : i < np
    · rw [filled_done hp' i c]
    · rw [get_oob (by rw [hp'.1]; omega), get_oob (by omega)]
  have hQ : ∀ i, (P q').coeff i = (P q * P r).coeff (2 * i) := by
    intro i
    rw [← hPv, coeff_P, coeff_P]
    by_cases c : i < q.size
    · rw [filled_done hq' i c]
    · rw [get_oob (by rw [hq'.1]; omega), get_oob (by rw [hvs, hr.1]; omega)]
  have hrs := hr.1
  refine ⟨filled_vs hp' (fun x => vs_all hu _), filled_vs hq' (fun x => vs_all hv _), ?_, ?_, ?_, ?_, ?_,
    poly (fun i => S.coeff (2 * i + k % 2)) (k / 2 + 1), half_step (two_ne hd) hR g8 hP hQ, ?_⟩
  · rw [hp'.1]; omega
  · rw [hq'.1]; exact g4
  · rw [hp'.1]; omega
  · rw [hq'.1]; exact g6
  · rw [← coeff_P, hQ 0, Nat.mul_zero, mul_coeff_zero, hR 0, coeff_P]
    simpa using g7
  · rw [coeff_poly, if_pos (by omega), show 2 * (k / 2) + k % 2 = k by omega, g9]

theorem good_done {t : ZMod m.toNat} {h : Nat} {p q : Array (cp.ModInt m)} (hG : Good t h p q 0) {x : cp.ModInt m}
    (hx : x.x.toNat = q[0]!.x.toNat ^ (m.toNat - 2) % m.toNat) : V (p[0]! * x) ∧ z (p[0]! * x) = t := by
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, S, g8, g9⟩ := hG
  have hm := mul_spec p[0]! x
  refine ⟨hm.1, ?_⟩
  have h0 := eqM_iff.1 g8 0 (by omega)
  rw [mul_coeff_zero, coeff_P, coeff_P, g9] at h0
  rw [hm.2, z_inv_word g7 hx, ← h0, mul_comm (z q[0]!), mul_inv_cancel_right₀ g7]

/-- The steps of one round. -/
def cr (M h : Nat) : Nat := 2 * cc M (h + 1) + 9 * 2 ^ h + 1

theorem bostan_mori_spec (hm31 : m.toNat < 2 ^ 31) (p q : Array (cp.ModInt m)) (h k : Nat)
    (hd : 2 ^ (h + 1) ∣ m.toNat - 1) (hp : Vs p) (hq : Vs q) (hp0 : 0 < p.size) (hq0 : 0 < q.size)
    (hps : p.size ≤ 2 ^ h) (hqs : q.size ≤ 2 ^ h) (hqz : z q[0]! ≠ 0) (hk : k < 2 ^ 63) (s : Nat → ZMod m.toNat)
    (hs : Series (fun i => z q[i]!) (fun i => z p[i]!) s k) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.bostan_mori p q k
    ⦃⇓ r c => ⌜V r ∧ z r = s k ∧ c ≤ t0 + 40 + 2 * 2 ^ h + bitWidth k * cr m.toNat h⌝⦄ := by
  have hG : Good (s k) h p q k := by
    refine ⟨hp, hq, hp0, hq0, hps, hqs, hqz, poly s (k + 1), ?_, ?_⟩
    · rw [← series_iff]
      intro n hn
      have := hs n hn
      simp only [← coeff_P] at this
      exact this
    · rw [coeff_poly, if_pos (by omega)]
  have hcv := conv_spec hm31 (h + 1) hd
  have hiv := inv_triple (m := m)
  have hbw := bitWidth_lt31 (m.toNat - 2) (by omega)
  have hpw := Nat.one_le_two_pow (n := h)
  have hp2 : 2 ^ (h + 1) = 2 * 2 ^ h := by rw [pow_succ]; ring
  mvcgen [cp.bostan_mori, hcv, hiv]
  case inv1 =>
    rename_i q s _ _ _ _
    exact ⇓⟨xs, y⟩ c => ⌜Filled y (rc q) q.size xs.prefix.length ∧ c = s + 1 + q.size + xs.prefix.length⌝
  case inv2 =>
    rename_i kk ss p q s hc hl nq r0 r s1 h1 u s2 h2 v nu b np s3 h3 pp
    exact ⇓⟨xs, y⟩ c => ⌜Filled y (fun x => u[2 * x + kk.toNat % 2]!) np.toNat xs.prefix.length ∧
      c = s3 + np.toNat + xs.prefix.length⌝
  case inv3 =>
    rename_i kk ss p q s hc hl nq r0 r s1 h1 u s2 h2 v nu b np s3 h3 pp p1 s4 h4 qq
    exact ⇓⟨xs, y⟩ c => ⌜Filled y (fun x => v[2 * x]!) q.size xs.prefix.length ∧
      c = s4 + q.size + xs.prefix.length⌝
  case vc1.inv =>
    exact ⟨fun y c => ⌜∃ e : Nat, y.1 = e ∧ Good (s k) h y.2.1 y.2.2 e ∧
        c + bitWidth e * cr m.toNat h ≤ t0 + 1 + 2 * 2 ^ h + bitWidth k * cr m.toNat h⌝,
      fun y c => ⌜Good (s k) h y.2.1 y.2.2 0 ∧ c ≤ t0 + 2 + 2 * 2 ^ h + bitWidth k * cr m.toNat h⌝,
      fun y => y.1.toNat⟩
  case vc2.step.isTrue =>
    rename_i kk ss p1 q1 s1 hc hl
    obtain ⟨e, he, hG', hcost⟩ := hc
    have hke : kk = e := he
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hl
    have e0 : e = 0 := by omega
    rw [e0] at hG' hcost
    exact ⟨hG', by omega⟩
  case vc3.step.isTrue =>
    rename_i pref cur suff hr y s1 hI ht r
    simp only [SPred.down_pure, List.length_append, List.length_singleton] at hI ⊢
    obtain ⟨hc, hlen⟩ := range_at hr
    subst hc
    rw [decide_eq_true_eq] at ht
    have ht : ((pref.length % 2 : Nat) : Int) = 0 := ht
    exact ⟨filled_set hI.1 hlen (by unfold rc; rw [if_pos (by omega)]; rfl), by omega⟩
  case vc4.step.isFalse =>
    rename_i pref cur suff hr y s1 hI ht r
    simp only [SPred.down_pure, List.length_append, List.length_singleton] at hI ⊢
    obtain ⟨hc, hlen⟩ := range_at hr
    subst hc
    rw [decide_eq_true_eq] at ht
    have ht : ¬ ((pref.length % 2 : Nat) : Int) = 0 := ht
    exact ⟨filled_set hI.1 hlen (by unfold rc; rw [if_neg (by omega)]; rfl), by omega⟩
  case vc5.step.isFalse.pre => exact ⟨filled_zero _ _, rfl⟩
  case vc6.step.isFalse.post.success.pre =>
    rename_i kk ss p q s1 hc hl nq r0 r s2 h1
    obtain ⟨e, he, ⟨g1, g2, g3, g4, g5, g6, g7, _⟩, hcost⟩ := hc
    have h1 : Filled r (rc q) q.size (range 0 (q.size : Int)).length := h1.1
    rw [range_zero_length] at h1
    have hs1 := h1.1
    refine ⟨trivial, g1, filled_vs h1 (fun x => (rc_spec g2 x).1), g3, by rw [hs1]; exact g4, ?_⟩
    have g5 : p.size ≤ _ := g5
    have g6 : q.size ≤ _ := g6
    omega
  case vc7.step.isFalse.post.success.post.success.pre =>
    rename_i kk ss p q s1 hc hl nq r0 r s2 h1 u s3 h2
    obtain ⟨e, he, ⟨g1, g2, g3, g4, g5, g6, g7, _⟩, hcost⟩ := hc
    have h1 : Filled r (rc q) q.size (range 0 (q.size : Int)).length := h1.1
    rw [range_zero_length] at h1
    have hs1 := h1.1
    refine ⟨trivial, g2, filled_vs h1 (fun x => (rc_spec g2 x).1), g4, by rw [hs1]; exact g4, ?_⟩
    have g6 : q.size ≤ _ := g6
    omega
  case vc8.step.isTrue =>
    rename_i kk ss p q s1 hc hl nq r0 r s2 h1 u s3 h2 v nu b np s4 h3 pp pref cur suff hr y s5 hI ht p'
    obtain ⟨e, he, hG', hcost⟩ := hc
    have hke : kk = e := he
    simp only [SPred.down_pure, List.length_append, List.length_singleton] at hI ⊢
    obtain ⟨hcc, hlen⟩ := range_at hr
    subst hcc
    have hb : b = ((e % 2 : Nat) : Int) := by simp only [b, hke]; rfl
    refine ⟨filled_set hI.1 hlen ?_, by omega⟩
    rw [hb, hke, Int.toNat_natCast, show (2 * (pref.length : Int) + ((e % 2 : Nat) : Int)) =
      ((2 * pref.length + e % 2 : Nat) : Int) by push_cast; ring, get_natCast]
  case vc9.step.isFalse =>
    rename_i kk ss p q s1 hc hl nq r0 r s2 h1 u s3 h2 v nu b np s4 h3 pp pref cur suff hr y s5 hI ht
    obtain ⟨e, he, hG', hcost⟩ := hc
    have hke : kk = e := he
    simp only [SPred.down_pure, List.length_append, List.length_singleton] at hI ⊢
    obtain ⟨hcc, hlen⟩ := range_at hr
    subst hcc
    have hb : b = ((e % 2 : Nat) : Int) := by simp only [b, hke]; rfl
    rw [decide_eq_true_eq, hb] at ht
    have ht : ¬ 2 * (pref.length : Int) + ((e % 2 : Nat) : Int) < (u.size : Int) := ht
    refine ⟨filled_skip hI.1 (get_oob ?_), by omega⟩
    rw [hke, Int.toNat_natCast]
    omega
  case vc10.step.isFalse.post.success.post.success.post.success.pre => exact ⟨filled_zero _ _, rfl⟩
  case vc11.step =>
    rename_i pref cur suff hr y s5 hI q'
    simp only [SPred.down_pure, List.length_append, List.length_singleton] at hI ⊢
    obtain ⟨hcc, hlen⟩ := range_at hr
    subst hcc
    refine ⟨filled_set hI.1 hlen ?_, by omega⟩
    rw [show (2 * (pref.length : Int)) = ((2 * pref.length : Nat) : Int) by push_cast; ring, get_natCast]
  case vc12.step.isFalse.post.success.post.success.post.success.post.success.pre => exact ⟨filled_zero _ _, rfl⟩
  case vc13.step.isFalse.post.success.post.success.post.success.post.success.post.success =>
    rename_i kk ss p q s1 hc hl nq r0 r s2 h1 u s3 h2 v nu b np s4 h3 pp p' s5 h4 qq q' k' s6 h5
    obtain ⟨e, he, hG', hcost⟩ := hc
    have hke : kk = e := he
    simp only [Bool.not_eq_true', Bool.not_eq_false, decide_eq_true_eq] at hl
    have h1 : Filled r (rc q) q.size (range 0 (q.size : Int)).length ∧
      s2 = s1 + 1 + q.size + (range 0 (q.size : Int)).length := h1
    rw [range_zero_length] at h1
    have h4 : Filled p' (fun x => u[2 * x + kk.toNat % 2]!) np.toNat (range 0 np).length ∧
      s5 = s4 + np.toNat + (range 0 np).length := h4
    rw [range_length, Int.sub_zero, hke, Int.toNat_natCast] at h4
    have h5 : Filled q' (fun x => v[2 * x]!) q.size (range 0 (q.size : Int)).length ∧
      s6 = s5 + q.size + (range 0 (q.size : Int)).length := h5
    rw [range_zero_length] at h5
    have hnp : np.toNat = (u.size + 1) / 2 := by
      have : np = (((u.size + 1) / 2 : Nat) : Int) := rfl
      rw [this, Int.toNat_natCast]
    have hk' : k' = ((e / 2 : Nat) : Int) := by simp only [k', hke]; rfl
    have hG2 : Good (s k) h p q e := hG'
    have hst := good_step hG2 hd h1.1 h2.1 h2.2.1 h2.2.2.1 h3.1 h3.2.1 h3.2.2.1 hnp h4.1 h5.1
    have hp5 := hG2.2.2.2.2.1
    have hq5 := hG2.2.2.2.2.2.1
    have hrs := h1.1.1
    have hus := h2.1
    have t1 := h2.2.2.2 (h + 1) (by omega)
    have t2 := h3.2.2.2 (h + 1) (by omega)
    have hbe := bitWidth_div_two e (by omega)
    refine ⟨⟨e / 2, hk', hst, ?_⟩, ?_⟩
    · rw [← hbe, Nat.add_mul, one_mul] at hcost
      have hcr : cr m.toNat h = 2 * cc m.toNat (h + 1) + 9 * 2 ^ h + 1 := rfl
      omega
    · show k'.toNat < kk.toNat
      rw [hk', hke]; omega
  case vc17.pre =>
    refine ⟨⟨k, rfl, hG, by omega⟩, ?_⟩
    show ((k : Nat) : Int).toNat < 2 ^ 64
    omega
  case vc18.hx =>
    rename_i hdn
    refine x_ne_zero_of_z _ ?_
    exact hdn.1.2.2.2.2.2.2.1
  case vc19.post.success.post.success =>
    rename_i y ss p1 q1 s1 hdn r s2 hr
    have hx := good_done hdn.1 hr.2.1
    have hcost := hdn.2
    exact ⟨hx.1, hx.2, by omega⟩
  all_goals simp

/-- The sequence `s` starts with `a` and satisfies `s n = ∑ i < d, c[i] s (n - 1 - i)` for `n ≥ d = |c|`. -/
def IsRec (a c : Array (cp.ModInt m)) (s : Nat → ZMod m.toNat) : Prop :=
  (∀ i < c.size, s i = z a[i]!) ∧ ∀ n, c.size ≤ n → s n = ∑ i ∈ Finset.range c.size, z c[i]! * s (n - 1 - i)

/-- The entries of the denominator `1 - c[0] x - ..`. -/
def den (c : Array (cp.ModInt m)) (i : Nat) : cp.ModInt m := if i = 0 then 1 else default - c[i - 1]!

theorem den_spec {c : Array (cp.ModInt m)} (hc : Vs c) (i : Nat) :
    V (den c i) ∧ z (den c i) = if i = 0 then 1 else - z c[i - 1]! := by
  unfold den
  split
  · exact one_spec
  · exact v_neg hc _

theorem bostan_mori_pre (hm31 : m.toNat < 2 ^ 31) (h k : Nat) (hd : 2 ^ (h + 1) ∣ m.toNat - 1) (hk : k < 2 ^ 63)
    (s : Nat → ZMod m.toNat) (p q : Array (cp.ModInt m)) (kI : Int) (t0 : Nat) :
    ⦃fun c => ⌜c = t0 ∧ (kI = k ∧ Vs p ∧ Vs q ∧ 0 < p.size ∧ 0 < q.size ∧ p.size ≤ 2 ^ h ∧ q.size ≤ 2 ^ h ∧
      z q[0]! ≠ 0 ∧ Series (fun i => z q[i]!) (fun i => z p[i]!) s k)⌝⦄ cp.bostan_mori p q kI
    ⦃⇓ r c => ⌜V r ∧ z r = s k ∧ c ≤ t0 + 40 + 2 * 2 ^ h + bitWidth k * cr m.toNat h⌝⦄ := by
  apply triple_pre
  rintro ⟨rfl, h1, h2, h3, h4, h5, h6, h7, h8⟩
  exact bostan_mori_spec hm31 p q h k hd h1 h2 h3 h4 h5 h6 h7 hk s h8 t0

theorem rec_ready {a c q r : Array (cp.ModInt m)} {s : Nat → ZMod m.toNat} {d : Int} (hdc : d = c.size) (ha : Vs a)
    (hc : Vs c) (hd0 : 0 < c.size) (hs : IsRec a c s) (hq : Filled q (den c) (c.size + 1) (c.size + 1)) (hr : Vs r)
    (hP : P r = P (resize a d default) * P q) (k : Nat) :
    (resize r d default).size = c.size ∧ Vs (resize r d default) ∧ Vs q ∧ z q[0]! = 1 ∧
      Series (fun i => z q[i]!) (fun i => z (resize r d default)[i]!) s k := by
  subst hdc
  obtain ⟨a1, a2, a3⟩ := resize_spec a ha c.size
  obtain ⟨r1, r2, r3⟩ := resize_spec r hr c.size
  have hq0 : z q[0]! = 1 := by rw [filled_done hq 0 (by omega), (den_spec hc 0).2, if_pos rfl]
  refine ⟨r1, r2, filled_vs hq (fun x => (den_spec hc x).1), hq0, ?_⟩
  have hS := series_of_rec (Q := P q) (A := P (resize a (c.size : Int) default)) (R := P (resize r (c.size : Int) default))
    (s := s) (c := fun i => z c[i]!) (d := c.size) (by rw [coeff_P, hq0]) (fun i => ?_) (fun i hi => ?_) (fun i => ?_)
    hs.2 k
  · intro n hn
    have := hS n hn
    simp only [coeff_P] at this
    exact this
  · rw [coeff_P]
    split
    · rw [filled_done hq (i + 1) (by omega), (den_spec hc _).2, if_neg (by omega), Nat.add_sub_cancel]
    · rw [get_oob (by rw [hq.1]; omega), default_spec.2]
  · rw [eqM_iff.1 a3 i hi, coeff_P, hs.1 i hi]
  · split
    · next hi => rw [eqM_iff.1 r3 i hi, hP]
    · rw [coeff_P, get_oob (by omega), default_spec.2]

theorem linear_recurrence_spec (hm31 : m.toNat < 2 ^ 31) (a c : Array (cp.ModInt m)) (h k : Nat)
    (hd : 2 ^ (h + 1) ∣ m.toNat - 1) (ha : Vs a) (hc : Vs c) (hac : c.size ≤ a.size) (hcs : c.size + 1 ≤ 2 ^ h)
    (hk : k < 2 ^ 63) (s : Nat → ZMod m.toNat) (hs : IsRec a c s) (t0 : Nat) :
    ⦃fun t => ⌜t = t0⌝⦄ cp.linear_recurrence a c k
    ⦃⇓ r t => ⌜V r ∧ z r = s k ∧
      t ≤ t0 + 50 + a.size + 8 * 2 ^ h + cc m.toNat (h + 1) + bitWidth k * cr m.toNat h⌝⦄ := by
  have hcv := conv_spec hm31 (h + 1) hd
  have hbm := bostan_mori_pre hm31 h k hd hk s
  have hpw := Nat.one_le_two_pow (n := h)
  have hp2 : 2 ^ (h + 1) = 2 * 2 ^ h := by rw [pow_succ]; ring
  have hc0 : ¬ decide (((c.size : Nat) : Int) = 0) = true → 0 < c.size := by
    intro hne
    rw [decide_eq_true_eq] at hne
    omega
  mvcgen [cp.linear_recurrence, hcv, hbm]
  case inv1 =>
    exact ⇓⟨xs, y⟩ t => ⌜Filled y (den c) (c.size + 1) (xs.prefix.length + 1) ∧
      t = t0 + 1 + (c.size + 1) + xs.prefix.length⌝
  case vc1.isTrue =>
    rename_i s0 h0 k1 d hd0
    have hc0 : c.size = 0 := by
      rw [decide_eq_true_eq] at hd0
      have : (c.size : Int) = 0 := hd0
      omega
    refine ⟨default_spec.1, ?_, by omega⟩
    rw [default_spec.2, hs.2 k (by omega), hc0, Finset.sum_range_zero]
  case vc2.step =>
    rename_i pref cur suff hr y s1 hI y2
    simp only [SPred.down_pure, List.length_append, List.length_singleton] at hI ⊢
    obtain ⟨hcc, hlen⟩ := range_at hr
    subst hcc
    have hlen : pref.length < ((c.size : Nat) : Int).toNat := hlen
    rw [Int.toNat_natCast] at hlen
    refine ⟨?_, by omega⟩
    have := filled_set (v := default - get c (pref.length : Int)) hI.1 (by omega)
      (by unfold den; rw [if_neg (by omega), Nat.add_sub_cancel]; rfl)
    rw [show (((pref.length + 1 : Nat)) : Int) = (pref.length : Int) + 1 by push_cast; rfl] at this
    exact this
  case vc3.isFalse.pre =>
    rename_i s0 h0 k1 d hd0 t1 q0 q1
    have hz := filled_zero (m := m) (den c) t1
    have ht : t1.toNat = c.size + 1 := rfl
    rw [ht] at hz
    exact ⟨filled_set hz (by omega) rfl, by simp only [List.length_nil]; omega⟩
  case vc4.isFalse.post.success.pre =>
    rename_i s0 h0 k1 d hd0 t1 q0 q1 q s1 hq f
    have hq : Filled q (den c) (c.size + 1) ((range 0 (c.size : Int)).length + 1) ∧ s1 = _ := hq
    rw [range_zero_length] at hq
    obtain ⟨a1, a2, _⟩ := resize_spec a ha c.size
    have hcp := hc0 hd0
    have a1 : f.size = c.size := a1
    have hqs := hq.1.1
    exact ⟨trivial, a2, filled_vs hq.1 (fun x => (den_spec hc x).1), by omega, by omega, by omega⟩
  case vc5.isFalse.post.success.post.success.pre =>
    rename_i s0 h0 k1 d hd0 t1 q0 q1 q s1 hq f r s2 hr p
    have hq : Filled q (den c) (c.size + 1) ((range 0 (c.size : Int)).length + 1) ∧ s1 = _ := hq
    rw [range_zero_length] at hq
    obtain ⟨b1, b2, b3, b4, b5⟩ := rec_ready (d := d) rfl ha hc (hc0 hd0) hs hq.1 hr.2.1 hr.2.2.1 k
    have b1 : p.size = c.size := b1
    have hcp := hc0 hd0
    have hqs := hq.1.1
    exact ⟨trivial, rfl, b2, b3, by omega, by omega, by omega, by omega, by rw [b4]; exact one_ne_zero, b5⟩
  case vc6.isFalse.post.success.post.success.post.success =>
    rename_i s0 h0 k1 d hd0 t1 q0 q1 q s1 hq f r s2 hr p x s3
    intro x1 x2 x3
    have hq : Filled q (den c) (c.size + 1) ((range 0 (c.size : Int)).length + 1) ∧
      s1 = t0 + 1 + (c.size + 1) + (range 0 (c.size : Int)).length := hq
    rw [range_zero_length] at hq
    have hqs := hq.1.1
    have a1 : f.size = c.size := (resize_spec a ha c.size).1
    have y1 := hr.2.2.2 (h + 1) (by omega)
    have hdn : d.toNat = c.size := rfl
    exact ⟨x1, x2, by omega⟩
  all_goals simp

end Proofs.Cpp.LinearRecurrence
