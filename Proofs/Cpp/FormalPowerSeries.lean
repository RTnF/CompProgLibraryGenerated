import Proofs.Cpp.Gen.FormalPowerSeries
import Proofs.Math.FpsMath
import Proofs.Cpp.Convolution.Conv

/-! # `fps_inv`, `fps_log`, `fps_exp` (library/fps/formal_power_series.hpp)

`P a` is the polynomial with the coefficients `a`. The results satisfy `IsInv`, `IsLog`, `IsExp`
(`Proofs/Math/FpsMath.lean`) modulo `x^n`. `n ≤ 2^k` and `2^(k+1) ∣ m - 1` (the transform lengths). -/

open Std.Do Proofs.Cpp Proofs.Cpp.Gen Proofs.FpsMath Proofs.Cpp.Convolution Polynomial

namespace Proofs.Cpp.FormalPowerSeries

variable {m : UInt32} [TemplateConstraint ((2 : UInt32) ≤ m)]

/-- Every entry is a reduced residue. -/
def Vs (a : Array (cp.ModInt m)) : Prop := ∀ i < a.size, V a[i]!

/-- The polynomial with the coefficients `a`. -/
noncomputable def P [Fact m.toNat.Prime] (a : Array (cp.ModInt m)) : (ZMod m.toNat)[X] :=
  poly (fun i => z a[i]!) a.size

theorem triple_pre {α : Type} {x : M α} {t0 : Nat} {P : Prop} {Q : α → Nat → Prop}
    (h : P → ⦃fun c => ⌜c = t0⌝⦄ x ⦃⇓ r c => ⌜Q r c⌝⦄) : ⦃fun c => ⌜c = t0 ∧ P⌝⦄ x ⦃⇓ r c => ⌜Q r c⌝⦄ := by
  apply Triple.iff.mpr
  intro st hst
  simp at hst
  obtain ⟨h1, h2⟩ := hst
  exact Triple.iff.mp (h h2) st (by simp [h1])


theorem get_oob {a : Array (cp.ModInt m)} {i : Nat} (h : a.size ≤ i) : a[i]! = default := by
  rw [getElem!_neg _ _ (by omega)]

theorem vs_all {a : Array (cp.ModInt m)} (h : Vs a) (i : Nat) : V a[i]! := by
  by_cases c : i < a.size
  · exact h i c
  · rw [get_oob (by omega)]; exact default_spec.1

section
variable [Fact m.toNat.Prime]

theorem coeff_P (a : Array (cp.ModInt m)) (k : Nat) : (P a).coeff k = z a[k]! := by
  unfold P
  rw [coeff_poly]
  split
  · rfl
  · rw [get_oob (by omega), default_spec.2]

theorem bitCeil_dvd_pow {N h : Nat} (hN : 1 ≤ N) (hh : N ≤ 2 ^ h) :
    Cpp.bitCeil N ∣ 2 ^ h ∧ Cpp.bitCeil N ≤ 2 ^ h ∧ Nat.log2 (Cpp.bitCeil N) ≤ h := by
  obtain ⟨h1, ⟨k, hk⟩, h2⟩ := bitCeil_spec N
  have h2 := h2 hN
  have hkh : k ≤ h := by
    by_contra hc
    have : 2 ^ (h + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    rw [pow_succ] at this
    omega
  rw [hk, Nat.log2_two_pow]
  exact ⟨pow_dvd_pow 2 hkh, Nat.pow_le_pow_right (by omega) hkh, hkh⟩

/-- The steps of a convolution with a transform of length at most `2^h`. -/
def cc (M h : Nat) : Nat := 20000 + 4500 * M + 3 * ((4 * 2 ^ h + 4) * h) + 5 * 2 ^ h + 62 * (2 ^ h + 2)

theorem conv_spec (hm31 : m.toNat < 2 ^ 31) (K : Nat) (hd : 2 ^ K ∣ m.toNat - 1) (a b : Array (cp.ModInt m))
    (t : Nat) :
    ⦃fun c => ⌜c = t ∧ (Vs a ∧ Vs b ∧ 0 < a.size ∧ 0 < b.size ∧ a.size + b.size ≤ 2 ^ K + 1)⌝⦄
      cp.convolution_vec_rvalue_vec_rvalue a b
    ⦃⇓ r c => ⌜r.size = a.size + b.size - 1 ∧ Vs r ∧ P r = P a * P b ∧
      ∀ h, a.size + b.size ≤ 2 ^ h + 1 → c ≤ t + cc m.toNat h⌝⦄ := by
  apply triple_pre
  rintro ⟨hVa, hVb, ha, hb, hs⟩
  obtain ⟨b1, b2, b3⟩ := bitCeil_dvd_pow (N := a.size + b.size - 1) (h := K) (by omega) (by omega)
  have hmain := convolution_rvalue_triple a b hm31 hVa hVb (fun _ _ => b1.trans hd)
  mvcgen [hmain]
  rename_i s0 h0 r s1
  intro r0 r1 r2 r3
  have hsz : (if a.size = 0 ∨ b.size = 0 then 0 else a.size + b.size - 1) = a.size + b.size - 1 := by
    rw [if_neg (by omega)]
  rw [hsz] at r0
  refine ⟨r0, r1, ?_, fun h hs => ?_⟩
  · ext k
    unfold P
    rw [coeff_poly, coeff_poly_mul]
    split
    · next hk => rw [r2 k hk]; rfl
    · next hk =>
      refine (Finset.sum_eq_zero (fun i hi => ?_)).symm
      have := Finset.mem_range.1 hi
      rw [if_neg (by omega)]
  · obtain ⟨b1, b2, b3⟩ := bitCeil_dvd_pow (N := a.size + b.size - 1) (h := h) (by omega) (by omega)
    have h4 : (4 * bitCeil (a.size + b.size - 1) + 4) * (bitCeil (a.size + b.size - 1)).log2 ≤
        (4 * 2 ^ h + 4) * h := Nat.mul_le_mul (by omega) b3
    unfold cc
    omega

/-- The result of `resize(n)`. -/
theorem resize_spec (v : Array (cp.ModInt m)) (hv : Vs v) (n : Nat) :
    (Cpp.resize v (n : Int) default).size = n ∧ Vs (Cpp.resize v (n : Int) default) ∧
      EqM n (P (Cpp.resize v (n : Int) default)) (P v) := by
  have hall : (Cpp.resize v (n : Int) default).size = n ∧ ∀ i < n, (Cpp.resize v (n : Int) default)[i]! = v[i]! := by
    by_cases c : n ≤ v.size
    · exact resize_trunc v n c
    · obtain ⟨h1, h2⟩ := resize_pad v n (by omega)
      refine ⟨h1, fun i _ => ?_⟩
      rw [h2 i]
      split
      · rfl
      · rw [get_oob (by omega)]
  refine ⟨hall.1, fun i hi => ?_, ?_⟩
  · rw [hall.1] at hi
    rw [hall.2 i hi]; exact vs_all hv i
  · rw [eqM_iff]
    intro k hk
    rw [coeff_P, coeff_P, hall.2 k hk]

/-- `l` copies: the array `a` whose first `i` entries are `f`, the others are 0. -/
def Filled (a : Array (cp.ModInt m)) (f : Nat → cp.ModInt m) (n i : Nat) : Prop :=
  a.size = n ∧ ∀ x < n, a[x]! = if x < i then f x else default

theorem filled_zero (f : Nat → cp.ModInt m) (nI : Int) :
    Filled (replicate nI (default : cp.ModInt m)) f nI.toNat 0 := by
  refine ⟨by simp [replicate], fun x hx => ?_⟩
  rw [if_neg (by omega), getElem!_pos _ x (by simpa [replicate] using hx)]
  simp [replicate]

theorem filled_set {a : Array (cp.ModInt m)} {f : Nat → cp.ModInt m} {n i : Nat} (h : Filled a f n i) (hi : i < n)
    {v : cp.ModInt m} (hv : v = f i) : Filled (set a i v) f n (i + 1) := by
  refine ⟨by simp [h.1], fun x hx => ?_⟩
  rw [getElemBang_set _ _ _ _ (by rw [h.1]; simpa using hi), Int.toNat_natCast]
  by_cases e : x = i
  · rw [if_pos e, if_pos (by omega), hv, e]
  · rw [if_neg e, h.2 x hx]
    by_cases c : x < i
    · rw [if_pos c, if_pos (by omega)]
    · rw [if_neg c, if_neg (by omega)]

theorem filled_skip {a : Array (cp.ModInt m)} {f : Nat → cp.ModInt m} {n i : Nat} (h : Filled a f n i)
    (hv : f i = default) : Filled a f n (i + 1) := by
  refine ⟨h.1, fun x hx => ?_⟩
  rw [h.2 x hx]
  by_cases e : x = i
  · rw [if_neg (by omega), if_pos (by omega), e, hv]
  · by_cases c : x < i
    · rw [if_pos c, if_pos (by omega)]
    · rw [if_neg c, if_neg (by omega)]

theorem filled_done {a : Array (cp.ModInt m)} {f : Nat → cp.ModInt m} {n : Nat} (h : Filled a f n n) (x : Nat)
    (hx : x < n) : a[x]! = f x := by rw [h.2 x hx, if_pos hx]

/-- Adding `v` to the constant term. -/
theorem add_const {a : Array (cp.ModInt m)} (ha : Vs a) (h0 : 0 < a.size) {v : cp.ModInt m} (hv : V v) :
    (set a 0 (get a 0 + v)).size = a.size ∧ Vs (set a 0 (get a 0 + v)) ∧
      P (set a 0 (get a 0 + v)) = P a + C (z v) := by
  have hs := add_spec a[0]! v (vs_all ha 0) hv
  have hg : ∀ x, (set a 0 (get a 0 + v))[x]! = if x = 0 then a[0]! + v else a[x]! := by
    intro x
    rw [getElemBang_set _ _ _ _ (by simpa using h0)]; rfl
  refine ⟨by simp, fun x _ => ?_, ?_⟩
  · rw [hg]; split
    · exact hs.1
    · exact vs_all ha x
  · ext k
    rw [coeff_add, coeff_P, coeff_P, coeff_C, hg]
    split
    · next e => rw [hs.2, e]
    · rw [add_zero]

theorem range_at {b cur : Int} {pref suff : List Int} (h : range 0 b = pref ++ cur :: suff) :
    cur = pref.length ∧ pref.length < b.toNat := by
  have hl := congrArg List.length h
  simp only [range_length, List.length_append, List.length_cons] at hl
  exact ⟨by simpa using range_cursor h, by omega⟩

theorem filled_vs {a : Array (cp.ModInt m)} {f : Nat → cp.ModInt m} {n : Nat} (h : Filled a f n n)
    (hf : ∀ x, V (f x)) : Vs a := fun x hx => by
  rw [h.1] at hx; rw [filled_done h x hx]; exact hf x

theorem filled_eqM {a : Array (cp.ModInt m)} {f : Nat → cp.ModInt m} {n : Nat} (h : Filled a f n n)
    {Q : (ZMod m.toNat)[X]} (hQ : ∀ x < n, z (f x) = Q.coeff x) : EqM n (P a) Q := by
  rw [eqM_iff]; intro x hx
  rw [coeff_P, filled_done h x hx, hQ x hx]

theorem z_two : z ((Int.cast 2 : cp.ModInt m)) = 2 := by
  rw [(intCast_spec 2).2]; norm_num

theorem v_neg {e : Array (cp.ModInt m)} (he : Vs e) (x : Nat) : V (default - e[x]!) ∧ z (default - e[x]!) = - z e[x]! := by
  have := sub_spec default e[x]! default_spec.1 (vs_all he x)
  rw [default_spec.2, zero_sub] at this; exact this

/-- The state of `fps_inv`: `g` is the inverse modulo `x^l`, `l = 2^j`. -/
def InvI (f : Array (cp.ModInt m)) (j : Nat) (g : Array (cp.ModInt m)) (l : Int) : Prop :=
  l = ((2 ^ j : Nat) : Int) ∧ g.size = 2 ^ j ∧ Vs g ∧ IsInv (2 ^ j) (P f) (P g)

theorem invI_init {f g : Array (cp.ModInt m)} {r : cp.ModInt m} (hf0 : z f[0]! ≠ 0) (hr : V r)
    (hz : r.x.toNat = (get f 0).x.toNat ^ (m.toNat - 2) % m.toNat)
    (hg : g = set (replicate 1 default) 0 r) : InvI f 0 g 1 := by
  have hs : g.size = 1 := by rw [hg]; simp [replicate]
  have h0 : g[0]! = r := by
    rw [hg, getElemBang_set _ _ _ _ (by simp [replicate])]; rfl
  refine ⟨by simp, by simpa using hs, fun i hi => ?_, ?_⟩
  · have : i = 0 := by omega
    rw [this, h0]; exact hr
  · unfold IsInv
    rw [eqM_iff]
    intro x hx
    have : x = 0 := by simpa using hx
    have hzr : z r = (z f[0]!)⁻¹ := z_inv_word hf0 hz
    rw [this, mul_coeff_zero, coeff_P, coeff_P, h0, hzr, mul_inv_cancel₀ hf0, coeff_one_zero]

theorem invI_step {f g a e d r : Array (cp.ModInt m)} {j : Nat} {l : Int} (hI : InvI f j g l)
    (ha : Filled a (fun x => f[x]!) (2 * l).toNat (2 * l).toNat) (he : Vs e) (hP : P e = P a * P g)
    (hd : Filled d (fun x => default - e[x]!) (2 * l).toNat (2 * l).toNat) (hr : Vs r)
    (hPr : P r = P g * P (set d 0 (get d 0 + (Int.cast 2 : cp.ModInt m)))) :
    InvI f (j + 1) (resize r (l * 2) default) (l * 2) := by
  obtain ⟨rfl, h1, h2, h3⟩ := hI
  have e1 : (2 * ((2 ^ j : Nat) : Int)).toNat = 2 * 2 ^ j := by omega
  have e2 : ((2 ^ j : Nat) : Int) * 2 = ((2 ^ (j + 1) : Nat) : Int) := by rw [pow_succ]; push_cast; ring
  rw [e1] at ha hd
  rw [e2]
  obtain ⟨q1, q2, q3⟩ := resize_spec r hr (2 ^ (j + 1))
  refine ⟨rfl, q1, q2, ?_⟩
  have hdv : Vs d := filled_vs hd (fun x => (v_neg he x).1)
  have hpos : 0 < d.size := by rw [hd.1]; positivity
  obtain ⟨_, _, c3⟩ := add_const hdv hpos (intCast_spec (m := m) 2).1
  have e3 : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ]; ring
  rw [e3] at q3 ⊢
  refine inv_step h3 (a := P a) (d := P d + C 2) (filled_eqM ha (fun x _ => by rw [coeff_P])) ?_ ?_
  · have h4 : EqM (2 * 2 ^ j) (P d) (-(P a * P g)) :=
      filled_eqM hd (fun x _ => by rw [(v_neg he x).2, coeff_neg, ← hP, coeff_P])
    unfold EqM at h4 ⊢
    refine h4.trans (dvd_of_eq ?_)
    rw [show (C 2 : (ZMod m.toNat)[X]) = 2 from rfl]; ring
  · rw [hPr, c3, z_two] at q3; exact q3

theorem lt_pow {j k n : Nat} (h : ((2 ^ j : Nat) : Int) < n) (hk : n ≤ 2 ^ k) : j < k := by
  have h1 : 2 ^ j < 2 ^ k := by omega
  exact (Nat.pow_lt_pow_iff_right (by omega)).1 h1

theorem sizes {j k : Nat} (h : j < k) {l : Int} (hl : l = ((2 ^ j : Nat) : Int)) :
    (2 * l).toNat = 2 * 2 ^ j ∧ 1 ≤ 2 ^ j ∧ 4 * 2 ^ j ≤ 2 ^ (k + 1) := by
  refine ⟨by omega, Nat.one_le_two_pow, ?_⟩
  have : 2 ^ (j + 2) ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  rw [pow_add] at this
  omega

/-- The cost of one Newton step of `fps_inv` at `l = 2^j`. -/
theorem inv_cost {M j k : Nat} (h : j < k) : 2 * cc M (j + 2) + 12 * 2 ^ j + 2 ≤
    40300 + 9000 * M + (120 * k + 800) * 2 ^ j := by
  have h1 : 2 ^ (j + 2) = 4 * 2 ^ j := by rw [pow_add]; ring
  unfold cc
  rw [h1]
  have hp : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  generalize 2 ^ j = p at *
  have h2 : (4 * (4 * p) + 4) * (j + 2) ≤ (20 * p) * (k + 1) := Nat.mul_le_mul (by omega) (by omega)
  have h3 : (20 * p) * (k + 1) = 20 * (p * k) + 20 * p := by ring
  have h4 : (120 * k + 800) * p = 120 * (p * k) + 800 * p := by ring
  omega

/-- The steps of `fps_inv`. -/
def ci (M k : Nat) : Nat := 60 + k * (40300 + 9000 * M) + (120 * k + 801) * 2 ^ k

theorem fps_inv_spec (hm31 : m.toNat < 2 ^ 31) (f : Array (cp.ModInt m)) (n k : Nat) (hk : n ≤ 2 ^ k)
    (hd : 2 ^ (k + 1) ∣ m.toNat - 1) (hf : Vs f) (hf0 : z f[0]! ≠ 0) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.fps_inv f n
    ⦃⇓ r c => ⌜r.size = n ∧ Vs r ∧ IsInv n (P f) (P r) ∧ c ≤ t0 + ci m.toNat k⌝⦄ := by
  have hm1 : 1 < m.toNat := (Fact.out : m.toNat.Prime).one_lt
  have hk30 : k < 31 := by
    by_contra hc
    have := Nat.le_of_dvd (by omega) hd
    have : 2 ^ 31 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hx0 : (get f 0).x ≠ 0 := x_ne_zero_of_z _ (by rw [get_eq]; exact hf0)
  have hiv := inv_triple (get f 0) hx0
  have hcv := conv_spec hm31 (k + 1) hd
  have hbw := bitWidth_lt31 (m.toNat - 2) (by omega)
  mvcgen [cp.fps_inv, hiv, hcv]
  case inv1 =>
    rename_i l s _ _ _ _
    exact ⇓⟨xs, q⟩ c => ⌜Filled q (fun x => f[x]!) (2 * l).toNat xs.prefix.length ∧
      c = s + 1 + (2 * l).toNat + xs.prefix.length⌝
  case inv2 =>
    rename_i l _ _ _ _ _ _ _ _ r t6 s _ _
    exact ⇓⟨xs, q⟩ c => ⌜Filled q (fun x => default - r[x]!) (2 * l).toNat xs.prefix.length ∧
      c = s + (2 * l).toNat + xs.prefix.length⌝
  case vc1.inv =>
    exact ⟨fun q c => ⌜∃ j ≤ k, InvI f j q.1 q.2 ∧
        c ≤ t0 + 40 + j * (40300 + 9000 * m.toNat) + (120 * k + 800) * 2 ^ j⌝,
      fun q c => ⌜∃ j ≤ k, InvI f j q.1 q.2 ∧ (n : Int) ≤ q.2 ∧
        c ≤ t0 + 41 + j * (40300 + 9000 * m.toNat) + (120 * k + 800) * 2 ^ j⌝, fun q => (n - q.2).toNat⟩
  case vc2.step.isTrue =>
    rename_i hc hl
    simp at hc hl ⊢
    obtain ⟨j, hj, hI, hcost⟩ := hc
    exact ⟨j, hj, hI, hl, by omega⟩
  case vc3.step.isTrue =>
    rename_i pref cur suff hr b s hI hlt _
    simp only [SPred.down_pure, List.length_append, List.length_singleton] at hI ⊢
    obtain ⟨hc, hlen⟩ := range_at hr
    subst hc
    exact ⟨filled_set hI.1 hlen rfl, by omega⟩
  case vc4.step.isFalse =>
    rename_i pref cur suff hr b s hI hlt
    simp only [SPred.down_pure, List.length_append, List.length_singleton] at hI ⊢
    obtain ⟨hc, hlen⟩ := range_at hr
    subst hc
    refine ⟨filled_skip hI.1 (get_oob ?_), by omega⟩
    simp +zetaDelta [size] at hlt
    omega
  case vc5.step.isFalse.pre => exact ⟨filled_zero _ _, rfl⟩
  case vc6.step.isFalse.post.success.pre =>
    rename_i b g l s hc hl t3 a r s1 hr
    simp at hc hl
    obtain ⟨j, hj, ⟨hl2, hgs, hgV, _⟩, _⟩ := hc
    simp only [SPred.down_pure, range_length, sub_zero] at hr
    have hjk := lt_pow (by rw [← hl2]; exact hl) hk
    obtain ⟨p1, p2, p3⟩ := sizes hjk (show l = _ from hl2)
    have hgs : g.size = 2 ^ j := hgs
    refine ⟨trivial, filled_vs hr.1 (vs_all hf), hgV, ?_, ?_, ?_⟩
    · rw [hr.1.1]; omega
    · omega
    · rw [hr.1.1]; omega
  case vc7.step =>
    rename_i pref cur suff hr b s hI _
    simp only [SPred.down_pure, List.length_append, List.length_singleton] at hI ⊢
    obtain ⟨hc, hlen⟩ := range_at hr
    subst hc
    exact ⟨filled_set hI.1 hlen rfl, by omega⟩
  case vc8.step.isFalse.post.success.post.success.pre => exact ⟨filled_zero _ _, rfl⟩
  case vc9.step.isFalse.post.success.post.success.post.success.pre =>
    rename_i b g l s hc hl t3 a r s1 hr e t6 s2 he d1 r2 d s3 hr2
    simp at hc hl
    obtain ⟨j, hj, ⟨hl2, hgs, hgV, _⟩, _⟩ := hc
    simp only [SPred.down_pure, range_length, sub_zero] at hr hr2
    have hjk := lt_pow (by rw [← hl2]; exact hl) hk
    obtain ⟨p1, p2, p3⟩ := sizes hjk (show l = _ from hl2)
    have hgs : g.size = 2 ^ j := hgs
    have hdv : Vs r2 := filled_vs hr2.1 (fun x => (v_neg he.2.1 x).1)
    have hds := hr2.1.1
    obtain ⟨c1, c2, _⟩ := add_const hdv (by omega) (intCast_spec (m := m) 2).1
    refine ⟨trivial, hgV, c2, ?_, ?_, ?_⟩
    · omega
    · rw [c1]; omega
    · rw [c1]; omega
  case vc10.step.isFalse.post.success.post.success.post.success.post.success =>
    rename_i b g l s hc hl t3 a r s1 hr e t6 s2 he d1 r2 d s3 hr2 w l2 s4 hw g2
    simp at hc hl
    obtain ⟨j, hj, hI, hcost⟩ := hc
    have hl2 := hI.1
    have hgs := hI.2.1
    simp only [SPred.down_pure, range_length, sub_zero] at hr hr2
    have hjk := lt_pow (by rw [← hl2]; exact hl) hk
    obtain ⟨p1, p2, p3⟩ := sizes hjk (show l = _ from hl2)
    have hgs : g.size = 2 ^ j := hgs
    have hdv : Vs r2 := filled_vs hr2.1 (fun x => (v_neg he.2.1 x).1)
    have hds := hr2.1.1
    have hrs := hr.1.1
    obtain ⟨c1, c2, _⟩ := add_const hdv (by omega) (intCast_spec (m := m) 2).1
    have hst := invI_step hI hr.1 he.2.1 he.2.2.1 hr2.1 hw.2.1 hw.2.2.1
    have t1 := he.2.2.2 (j + 2) (by rw [hrs, hgs, pow_add]; omega)
    have t2 := hw.2.2.2 (j + 2) (by rw [c1, hds, hgs, pow_add]; omega)
    have t3 := inv_cost (M := m.toNat) hjk
    refine ⟨⟨j + 1, hjk, hst, ?_⟩, ?_⟩
    · have hl2' : l2.toNat = 2 * 2 ^ j := by simp only [l2]; omega
      have e1 : (120 * k + 800) * 2 ^ (j + 1) = 2 * ((120 * k + 800) * 2 ^ j) := by rw [pow_succ]; ring
      rw [hl2', e1, Nat.add_mul, one_mul]
      omega
    · simp only [l2]; omega
  case vc13.post.success.pre =>
    rename_i g0 r g s hr
    refine ⟨⟨0, by omega, invI_init hf0 hr.1 hr.2.1 rfl, ?_⟩, ?_⟩
    · have := hr.2.2
      have e : Int.toNat 1 = 1 := rfl
      rw [e] at this
      omega
    · have hb := Nat.pow_lt_pow_right (a := 2) (by omega) hk30
      show ((n : Int) - 1).toNat < 2 ^ 64
      omega
  case vc14.post.success.post.success =>
    rename_i q g1 t10 s hd g2
    obtain ⟨j, hj, hI, hl, hcost⟩ := hd
    obtain ⟨hl2, hgs, hgV, hinv⟩ := hI
    obtain ⟨q1, q2, q3⟩ := resize_spec q.1 hgV n
    have hnj : n ≤ 2 ^ j := by have := hl2 ▸ hl; exact_mod_cast this
    refine ⟨q1, q2, ?_, ?_⟩
    · exact ((EqM.refl _ _).mul q3).trans (EqM.mono hnj hinv)
    · have e1 : j * (40300 + 9000 * m.toNat) ≤ k * (40300 + 9000 * m.toNat) := Nat.mul_le_mul_right _ hj
      have e0 : 2 ^ j ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hj
      have e2 : (120 * k + 800) * 2 ^ j ≤ (120 * k + 800) * 2 ^ k := Nat.mul_le_mul_left _ e0
      have e3 : (120 * k + 801) * 2 ^ k = (120 * k + 800) * 2 ^ k + 2 ^ k := by ring
      have e4 : t10.toNat = n := rfl
      unfold ci
      omega
  all_goals simp

/-- The steps of `fps_log`. -/
def cl (M k : Nat) : Nat := ci M k + cc M (k + 1) + 5 * 2 ^ k + 5

/-- The coefficients of the derivative, as `fps_log` computes them. -/
def dcoef (f : Array (cp.ModInt m)) (x : Nat) : cp.ModInt m :=
  if x + 1 < f.size then f[x + 1]! * (Int.cast ((x + 1 : Nat) : Int) : cp.ModInt m) else default

theorem dcoef_spec (f : Array (cp.ModInt m)) (x : Nat) : V (dcoef f x) ∧
    z (dcoef f x) = z f[x + 1]! * ((x + 1 : Nat) : ZMod m.toNat) := by
  unfold dcoef
  split
  · have := mul_spec f[x + 1]! (Int.cast ((x + 1 : Nat) : Int) : cp.ModInt m)
    refine ⟨this.1, ?_⟩
    rw [this.2, (intCast_spec _).2, Int.cast_natCast]
  · refine ⟨default_spec.1, ?_⟩
    rw [get_oob (by omega), default_spec.2, zero_mul]

theorem dcoef_eqM {d f : Array (cp.ModInt m)} {n : Nat} (h : Filled d (dcoef f) n (n - 1)) :
    Vs d ∧ EqM (n - 1) (P d) (derivative (P f)) := by
  refine ⟨fun x hx => ?_, ?_⟩
  · rw [h.1] at hx
    rw [h.2 x hx]; split
    · exact (dcoef_spec f x).1
    · exact default_spec.1
  · rw [eqM_iff]; intro x hx
    rw [coeff_P, h.2 x (by omega), if_pos hx, (dcoef_spec f x).2, coeff_derivative, coeff_P]
    push_cast; rfl

theorem range_at1 {n : Nat} {cur : Int} {pref suff : List Int} (h : range 1 (n : Int) = pref ++ cur :: suff) :
    cur = ((1 + pref.length : Nat) : Int) ∧ 1 + pref.length < n := by
  have h1 := range_cursor h
  have h2 := range_prefix_length h
  exact ⟨by rw [h1]; push_cast; rfl, by omega⟩

theorem cast_ne {x : Nat} (h0 : 0 < x) (h : x < m.toNat) : (x : ZMod m.toNat) ≠ 0 := by
  intro c
  rw [ZMod.natCast_eq_zero_iff] at c
  exact absurd (Nat.le_of_dvd h0 c) (by omega)

/-- The loop of `fps_log`: the entries `1 .. t` of `iv` are the inverses and those of `res` are the coefficients. -/
def LogI (c iv res : Array (cp.ModInt m)) (n t : Nat) : Prop :=
  iv.size = n ∧ res.size = n ∧ Vs iv ∧ Vs res ∧
    (∀ x < n, 1 ≤ x → x ≤ t → z iv[x]! = (x : ZMod m.toNat)⁻¹) ∧
    (∀ x < n, z res[x]! = if 1 ≤ x ∧ x ≤ t then z c[x - 1]! * (x : ZMod m.toNat)⁻¹ else 0)

theorem vs_set {a : Array (cp.ModInt m)} (ha : Vs a) {i : Nat} (hi : i < a.size) {v : cp.ModInt m} (hv : V v) :
    Vs (set a (i : Int) v) := fun x _ => by
  rw [getElemBang_set _ _ _ _ (by simpa using hi)]
  split
  · exact hv
  · exact vs_all ha x

theorem vs_default (n : Int) : Vs (replicate n (default : cp.ModInt m)) := fun x hx => by
  rw [getElem!_pos _ x hx]; simp [replicate, default_spec.1]

theorem logI_init (c : Array (cp.ModInt m)) (n : Nat) :
    LogI c (replicate (n : Int) default) (replicate (n : Int) default) n 0 := by
  refine ⟨by simp [replicate], by simp [replicate], vs_default _, vs_default _, fun x _ h1 h2 => by omega, ?_⟩
  intro x hx
  rw [if_neg (by omega), getElem!_pos _ x (by simpa [replicate] using hx)]
  simp [replicate, default_spec.2]

theorem logI_step {c iv res : Array (cp.ModInt m)} {n t : Nat} (h : LogI c iv res n t) (hc : Vs c) (ht : 1 + t < n)
    {v : cp.ModInt m} (hv : V v) (hz : z v = ((1 + t : Nat) : ZMod m.toNat)⁻¹) :
    LogI c (set iv ((1 + t : Nat) : Int) v)
      (set res ((1 + t : Nat) : Int) (get c (((1 + t : Nat) : Int) - 1) * get (set iv ((1 + t : Nat) : Int) v)
        ((1 + t : Nat) : Int))) n (t + 1) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have hg : ∀ x, (set iv ((1 + t : Nat) : Int) v)[x]! = if x = 1 + t then v else iv[x]! := by
    intro x
    rw [getElemBang_set _ _ _ _ (by simp only [Int.toNat_natCast]; omega), Int.toNat_natCast]
  have e1 : get c (((1 + t : Nat) : Int) - 1) = c[t]! := by
    rw [show ((1 + t : Nat) : Int) - 1 = (t : Int) by push_cast; ring]; rfl
  have e2 : get (set iv ((1 + t : Nat) : Int) v) ((1 + t : Nat) : Int) = v := by
    rw [get_natCast, hg, if_pos rfl]
  rw [e1, e2]
  have hm := mul_spec c[t]! v
  refine ⟨by simp [h1], by simp [h2], vs_set h3 (by omega) hv, vs_set h4 (by omega) hm.1, ?_, ?_⟩
  · intro x hx x1 x2
    rw [hg]
    by_cases e : x = 1 + t
    · rw [if_pos e, hz, e]
    · rw [if_neg e]; exact h5 x hx x1 (by omega)
  · intro x hx
    rw [getElemBang_set _ _ _ _ (by simp only [Int.toNat_natCast]; omega), Int.toNat_natCast]
    by_cases e : x = 1 + t
    · rw [if_pos e, if_pos (by omega), hm.2, hz, e, show 1 + t - 1 = t by omega]
    · rw [if_neg e, h6 x hx]
      by_cases q : 1 ≤ x ∧ x ≤ t
      · rw [if_pos q, if_pos (by omega)]
      · rw [if_neg q, if_neg (by omega)]

/-- `1 / i = - (m / i) (1 / (m % i))`. -/
theorem inv_next {c iv res : Array (cp.ModInt m)} {n t : Nat} (h : LogI c iv res n t) (hn : n < m.toNat)
    (h0 : 0 < t) (ht : 1 + t < n) :
    let v := (default : cp.ModInt m) - (Int.cast (Cpp.div (m.toNat : Int) ((1 + t : Nat) : Int)) : cp.ModInt m) *
      get iv (Cpp.mod (m.toNat : Int) ((1 + t : Nat) : Int))
    V v ∧ z v = ((1 + t : Nat) : ZMod m.toNat)⁻¹ := by
  intro v
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have ed : Cpp.div (m.toNat : Int) ((1 + t : Nat) : Int) = ((m.toNat / (1 + t) : Nat) : Int) := rfl
  have em : Cpp.mod (m.toNat : Int) ((1 + t : Nat) : Int) = ((m.toNat % (1 + t) : Nat) : Int) := rfl
  have hr0 : m.toNat % (1 + t) ≠ 0 := by
    intro c
    have := (Nat.dvd_prime (Fact.out : m.toNat.Prime)).1 (Nat.dvd_of_mod_eq_zero c)
    omega
  have hr1 : m.toNat % (1 + t) < 1 + t := Nat.mod_lt _ (by omega)
  have hdm := Nat.div_add_mod m.toNat (1 + t)
  have hv : v = default - (Int.cast ((m.toNat / (1 + t) : Nat) : Int) : cp.ModInt m) * iv[m.toNat % (1 + t)]! := by
    simp only [v, ed, em, get_natCast]
  have hiv := h5 (m.toNat % (1 + t)) (by omega) (by omega) (by omega)
  have hne := cast_ne (m := m) (x := m.toNat % (1 + t)) (by omega) (by omega)
  have hnt := cast_ne (m := m) (x := 1 + t) (by omega) (by omega)
  generalize m.toNat % (1 + t) = r at *
  generalize hq : m.toNat / (1 + t) = q at *
  have hm := mul_spec (Int.cast (q : Int) : cp.ModInt m) iv[r]!
  have hs := sub_spec default _ default_spec.1 hm.1
  rw [hv]
  refine ⟨hs.1, ?_⟩
  rw [hs.2, default_spec.2, hm.2, hiv, (intCast_spec _).2, Int.cast_natCast]
  have hz : (((1 + t) * q + r : Nat) : ZMod m.toNat) = 0 := by rw [hdm, ZMod.natCast_self]
  rw [Nat.cast_add, Nat.cast_mul] at hz
  refine eq_inv_of_mul_eq_one_left ?_
  have hrr := inv_mul_cancel₀ hne
  linear_combination (-(r : ZMod m.toNat)⁻¹) * hz + hrr

theorem logI_done {f g c d iv res : Array (cp.ModInt m)} {n : Nat} (hn : n < m.toNat) (h : LogI c iv res n (n - 1))
    (hd : Filled d (dcoef f) n (n - 1)) (hc : P c = P d * P g) (hg : IsInv n (P f) (P g)) :
    IsLog n (P f) (P res) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine log_of hg ?_ (dcoef_eqM hd).2 ?_
  · rw [coeff_P]
    by_cases q : 0 < n
    · rw [h6 0 q, if_neg (by omega)]
    · rw [get_oob (by omega), default_spec.2]
  · rw [eqM_iff]; intro x hx
    rw [coeff_derivative, coeff_P, h6 _ (by omega), if_pos (by omega), ← hc, coeff_P, Nat.add_sub_cancel]
    have hne := cast_ne (m := m) (x := x + 1) (by omega) (by omega)
    push_cast at hne ⊢
    rw [mul_assoc, inv_mul_cancel₀ hne, mul_one]

theorem toSigned_m (hm31 : m.toNat < 2 ^ 31) : Cpp.toSigned 32 m.toNat = (m.toNat : Int) := toSigned_small _ hm31

theorem pow_lt_m {k : Nat} (hd : 2 ^ (k + 1) ∣ m.toNat - 1) : 2 ^ k < m.toNat := by
  have hm1 : 1 < m.toNat := (Fact.out : m.toNat.Prime).one_lt
  have h1 := Nat.le_of_dvd (by omega) hd
  rw [pow_succ] at h1
  have := Nat.one_le_two_pow (n := k)
  omega

theorem fps_log_spec (hm31 : m.toNat < 2 ^ 31) (f : Array (cp.ModInt m)) (n k : Nat) (hn : 0 < n) (hk : n ≤ 2 ^ k)
    (hd : 2 ^ (k + 1) ∣ m.toNat - 1) (hf : Vs f) (hf0 : z f[0]! = 1) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.fps_log f n
    ⦃⇓ r c => ⌜r.size = n ∧ Vs r ∧ IsLog n (P f) (P r) ∧ c ≤ t0 + cl m.toNat k⌝⦄ := by
  have hnm : n < m.toNat := by have := pow_lt_m hd; omega
  have hcv := conv_spec hm31 (k + 1) hd
  have hinv := fps_inv_spec hm31 f n k hk hd hf (by rw [hf0]; exact one_ne_zero)
  have hmt := mod_triple (m := m)
  have hp1 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
  mvcgen [cp.fps_log, hinv, hcv, hmt]
  case inv1 =>
    rename_i r s h d
    exact ⇓⟨xs, q⟩ c => ⌜Filled q (dcoef f) n xs.prefix.length ∧ c = s + n + xs.prefix.length⌝
  case inv2 =>
    rename_i c s1 h1 iv res r m2 s h
    exact ⇓⟨xs, q⟩ t => ⌜LogI c q.1 q.2 n xs.prefix.length ∧ t = s + xs.prefix.length⌝
  case vc1.step.isTrue =>
    rename_i pref cur suff hr b s hI hlt d
    simp only [SPred.down_pure, List.length_append, List.length_singleton] at hI ⊢
    obtain ⟨hc, hlen⟩ := range_at1 hr
    subst hc
    have e : (((1 + pref.length : Nat) : Int) - 1) = (pref.length : Int) := by push_cast; ring
    refine ⟨?_, by omega⟩
    simp only [d, e]
    refine filled_set hI.1 (by omega) ?_
    simp +zetaDelta only [size, decide_eq_true_eq] at hlt
    unfold dcoef
    rw [if_pos (by omega), get_natCast, Nat.add_comm 1]
  case vc2.step.isFalse =>
    rename_i pref cur suff hr b s hI hlt
    simp only [SPred.down_pure, List.length_append, List.length_singleton] at hI ⊢
    obtain ⟨hc, hlen⟩ := range_at1 hr
    subst hc
    refine ⟨filled_skip hI.1 ?_, by omega⟩
    simp +zetaDelta only [size, decide_eq_true_eq] at hlt
    unfold dcoef
    rw [if_neg (by omega)]
  case vc3.post.success.pre => exact ⟨filled_zero _ _, rfl⟩
  case vc4.post.success.post.success.pre =>
    rename_i g s1 hg d0 d s hdd
    simp only [SPred.down_pure, range_length] at hdd
    have hd1 := hdd.1
    rw [show ((n : Int) - 1).toNat = n - 1 by omega] at hd1
    have := hd1.1
    exact ⟨trivial, (dcoef_eqM hd1).1, hg.2.1, by omega, by omega, by omega⟩
  case vc5.step.isTrue =>
    rename_i c s1 hc iv0 res0 r m2 s2 hr2 pref cur suff hr b iv res s hI jp hcur iv2 res2
    simp only [SPred.down_pure, List.length_append, List.length_singleton] at hI ⊢
    obtain ⟨hcc, hlen⟩ := range_at1 hr
    subst hcc
    simp only [decide_eq_true_eq] at hcur
    have h0 : pref.length = 0 := by omega
    refine ⟨logI_step hI.1 hc.2.1 hlen one_spec.1 ?_, by omega⟩
    rw [one_spec.2, h0]; simp
  case vc6.step.isFalse =>
    rename_i c s1 hc iv0 res0 r m2 s2 hr2 pref cur suff hr b iv res s hI jp hcur iv2 res2
    simp only [SPred.down_pure, List.length_append, List.length_singleton] at hI ⊢
    obtain ⟨hcc, hlen⟩ := range_at1 hr
    subst hcc
    simp only [decide_eq_true_eq] at hcur
    have em : m2 = (m.toNat : Int) := by
      simp only [m2]; rw [hr2.1]; exact toSigned_m hm31
    have hv := inv_next hI.1 hnm (by omega) hlen
    simp only [iv2, res2, em]
    exact ⟨logI_step hI.1 hc.2.1 hlen hv.1 hv.2, by omega⟩
  case vc7.post.success.post.success.post.success.post.success.pre => exact ⟨logI_init _ _, rfl⟩
  case vc8.post.success.post.success.post.success.post.success.post.success =>
    rename_i s0 hs0 n2 nf g s1 hg d0 d s2 hdd c s3 hc iv0 res0 r m2 s4 hr2 q res s5 hq
    simp only [SPred.down_pure, range_length] at hdd hq
    have e : (n2 - 1).toNat = n - 1 := by simp only [n2]; omega
    have e2 : n2.toNat = n := rfl
    rw [e] at hdd hq
    have hL := hq.1
    refine ⟨hL.2.1, hL.2.2.2.1, logI_done hnm hL hdd.1 hc.2.2.1 hg.2.2.1, ?_⟩
    have t1 := hc.2.2.2 (k + 1) (by rw [hdd.1.1, hg.1]; omega)
    have t2 := hg.2.2.2
    have t3 := hq.2
    have t4 := hdd.2
    have t5 := hr2.2
    unfold cl
    omega
  all_goals simp

/-- The steps of `fps_exp`. -/
def ce (M k : Nat) : Nat := 60 + k * ((k + 1) * (40300 + 9000 * M) + 100) + (360 * k + 2421) * 2 ^ k

/-- The state of `fps_exp`: `g` is the exponential modulo `x^l`, `l = 2^j`. -/
def ExpI (f : Array (cp.ModInt m)) (j : Nat) (g : Array (cp.ModInt m)) (l : Int) : Prop :=
  l = ((2 ^ j : Nat) : Int) ∧ g.size = 2 ^ j ∧ Vs g ∧ IsExp (2 ^ j) (P f) (P g)

theorem expI_zero {f g : Array (cp.ModInt m)} {j : Nat} {l : Int} (h : ExpI f j g l) : z g[0]! = 1 := by
  rw [← coeff_P]; exact h.2.2.2.1

theorem expI_init (f : Array (cp.ModInt m)) : ExpI f 0 (set (replicate 1 default) 0 1) 1 := by
  have h0 : (set (replicate 1 default) 0 (1 : cp.ModInt m))[0]! = 1 := by
    rw [getElemBang_set _ _ _ _ (by simp [replicate])]; rfl
  refine ⟨by simp, by simp [replicate], fun i hi => ?_, ?_, ?_⟩
  · have : i = 0 := by simpa [replicate] using hi
    rw [this, h0]; exact one_spec.1
  · rw [coeff_P, h0, one_spec.2]
  · simp [EqM]

/-- The loop of `fps_exp`: the first `t` entries of `r` became `f - r`. -/
def SubI (f r d : Array (cp.ModInt m)) (n t : Nat) : Prop :=
  d.size = n ∧ ∀ x < n, d[x]! = if x < t then f[x]! - r[x]! else r[x]!

theorem subI_set {f r d : Array (cp.ModInt m)} {n t : Nat} (h : SubI f r d n t) (ht : t < n) :
    SubI f r (set d t (f[t]! - get d t)) n (t + 1) := by
  refine ⟨by simp [h.1], fun x hx => ?_⟩
  rw [getElemBang_set _ _ _ _ (by rw [h.1]; simpa using ht), Int.toNat_natCast]
  by_cases e : x = t
  · rw [if_pos e, if_pos (by omega), get_natCast, h.2 t ht, if_neg (by omega), e]
  · rw [if_neg e, h.2 x hx]
    by_cases c : x < t
    · rw [if_pos c, if_pos (by omega)]
    · rw [if_neg c, if_neg (by omega)]

theorem subI_done {f r d : Array (cp.ModInt m)} {n : Nat} (hf : Vs f) (hr : Vs r) (h : SubI f r d n n) :
    Vs d ∧ EqM n (P d) (P f - P r) := by
  have hs := fun x => sub_spec f[x]! r[x]! (vs_all hf x) (vs_all hr x)
  refine ⟨fun x hx => ?_, ?_⟩
  · rw [h.1] at hx
    rw [h.2 x hx, if_pos hx]; exact (hs x).1
  · rw [eqM_iff]; intro x hx
    rw [coeff_P, h.2 x hx, if_pos hx, (hs x).2, coeff_sub, coeff_P, coeff_P]

theorem expI_step {f g q d r : Array (cp.ModInt m)} {j k : Nat} {l : Int} (hI : ExpI f j g l) (hf : Vs f)
    (hf0 : z f[0]! = 0) (hjk : j < k) (hd : 2 ^ (k + 1) ∣ m.toNat - 1) (hq : Vs q)
    (hlog : IsLog (2 * 2 ^ j) (P g) (P q)) (hs : SubI f q d (2 * l).toNat (2 * l).toNat) (hr : Vs r)
    (hPr : P r = P g * P (set d 0 (get d 0 + (1 : cp.ModInt m)))) :
    ExpI f (j + 1) (resize r (l * 2) default) (l * 2) := by
  obtain ⟨rfl, h1, h2, h3⟩ := hI
  have e1 : (2 * ((2 ^ j : Nat) : Int)).toNat = 2 * 2 ^ j := by omega
  have e2 : ((2 ^ j : Nat) : Int) * 2 = ((2 ^ (j + 1) : Nat) : Int) := by rw [pow_succ]; push_cast; ring
  rw [e1] at hs
  rw [e2]
  obtain ⟨q1, q2, q3⟩ := resize_spec r hr (2 ^ (j + 1))
  refine ⟨rfl, q1, q2, ?_⟩
  obtain ⟨hdv, hde⟩ := subI_done hf hq hs
  have hpos : 0 < d.size := by rw [hs.1]; positivity
  obtain ⟨_, _, c3⟩ := add_const hdv hpos (one_spec (m := m)).1
  have e3 : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ]; ring
  rw [e3] at q3 ⊢
  have hlt : 2 ^ j < 2 ^ k := Nat.pow_lt_pow_right (by omega) hjk
  have hkm := pow_lt_m hd
  refine exp_step (by positivity) (fun x x0 x1 => cast_ne x0 (by omega)) (by rw [coeff_P, hf0]) h3 hlog
    (q3.trans ?_)
  rw [hPr, c3, one_spec.2]
  refine (EqM.refl _ _).mul ?_
  unfold EqM at hde ⊢
  refine hde.trans (dvd_of_eq ?_)
  rw [C_1]; ring

/-- The cost of one Newton step of `fps_exp` at `l = 2^j`. -/
theorem exp_cost {M j k : Nat} (h : j < k) : cl M (j + 1) + cc M (j + 2) + 12 * 2 ^ j + 10 ≤
    (k + 1) * (40300 + 9000 * M) + 100 + (360 * k + 2420) * 2 ^ j := by
  have h1 := inv_cost (M := M) h
  have h2 : cl M (j + 1) = ci M (j + 1) + cc M (j + 2) + 5 * 2 ^ (j + 1) + 5 := rfl
  have h3 : ci M (j + 1) = 60 + (j + 1) * (40300 + 9000 * M) + (120 * (j + 1) + 801) * 2 ^ (j + 1) := rfl
  have e : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ]; ring
  rw [e] at h2 h3
  have h4 : (j + 1) * (40300 + 9000 * M) ≤ k * (40300 + 9000 * M) := Nat.mul_le_mul_right _ (by omega)
  have h5 : (120 * (j + 1) + 801) * (2 * 2 ^ j) ≤ (120 * k + 801) * (2 * 2 ^ j) :=
    Nat.mul_le_mul_right _ (by omega)
  have h6 : (k + 1) * (40300 + 9000 * M) = k * (40300 + 9000 * M) + (40300 + 9000 * M) := by ring
  have h7 : (360 * k + 2420) * 2 ^ j = (120 * k + 801) * (2 * 2 ^ j) + (120 * k + 800) * 2 ^ j + 18 * 2 ^ j := by ring
  omega

theorem fps_log_pow (hm31 : m.toNat < 2 ^ 31) (k : Nat) (hd : 2 ^ (k + 1) ∣ m.toNat - 1) (g : Array (cp.ModInt m))
    (n : Int) (t0 : Nat) :
    ⦃fun c => ⌜c = t0 ∧ (Vs g ∧ z g[0]! = 1 ∧ ∃ j ≤ k, n = ((2 ^ j : Nat) : Int))⌝⦄ cp.fps_log g n
    ⦃⇓ r c => ⌜r.size = n.toNat ∧ Vs r ∧ IsLog n.toNat (P g) (P r) ∧
      ∀ j ≤ k, n = ((2 ^ j : Nat) : Int) → c ≤ t0 + cl m.toNat j⌝⦄ := by
  apply triple_pre
  rintro ⟨hg, hg0, j, hj, rfl⟩
  have h := fps_log_spec hm31 g (2 ^ j) j (by positivity) (le_refl _) ((pow_dvd_pow 2 (by omega)).trans hd) hg hg0
  mvcgen [h]
  rename_i s0 h0 r s1
  intro r0 r1 r2 r3
  refine ⟨r0, r1, r2, fun i _ hi => ?_⟩
  have : 2 ^ j = 2 ^ i := by exact_mod_cast hi
  have := Nat.pow_right_injective (le_refl 2) this
  subst this
  omega

theorem fps_exp_spec (hm31 : m.toNat < 2 ^ 31) (f : Array (cp.ModInt m)) (n k : Nat) (hn : 0 < n) (hk : n ≤ 2 ^ k)
    (hd : 2 ^ (k + 1) ∣ m.toNat - 1) (hf : Vs f) (hf0 : z f[0]! = 0) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.fps_exp f n
    ⦃⇓ r c => ⌜r.size = n ∧ Vs r ∧ IsExp n (P f) (P r) ∧ c ≤ t0 + ce m.toNat k⌝⦄ := by
  have hm1 : 1 < m.toNat := (Fact.out : m.toNat.Prime).one_lt
  have hk30 : k < 31 := by
    by_contra hc
    have := Nat.le_of_dvd (by omega) hd
    have : 2 ^ 31 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hcv := conv_spec hm31 (k + 1) hd
  have hlg := fps_log_pow hm31 k hd
  mvcgen [cp.fps_exp, hlg, hcv]
  case inv1 =>
    rename_i l s0 h0 hl r s hs
    exact ⇓⟨xs, q⟩ c => ⌜SubI f r q (2 * l).toNat xs.prefix.length ∧ c = s + xs.prefix.length⌝
  case vc1.inv =>
    exact ⟨fun q c => ⌜∃ j ≤ k, ExpI f j q.1 q.2 ∧
        c ≤ t0 + 40 + j * ((k + 1) * (40300 + 9000 * m.toNat) + 100) + (360 * k + 2420) * 2 ^ j⌝,
      fun q c => ⌜∃ j ≤ k, ExpI f j q.1 q.2 ∧ (n : Int) ≤ q.2 ∧
        c ≤ t0 + 41 + j * ((k + 1) * (40300 + 9000 * m.toNat) + 100) + (360 * k + 2420) * 2 ^ j⌝,
      fun q => (n - q.2).toNat⟩
  case vc2.step.isTrue =>
    rename_i hc hl
    simp at hc hl ⊢
    obtain ⟨j, hj, hI, hcost⟩ := hc
    exact ⟨j, hj, hI, hl, by omega⟩
  case vc3.step.isFalse.pre =>
    rename_i b g l s hc hl
    simp at hc hl
    obtain ⟨j, hj, hI, _⟩ := hc
    have hl2 := hI.1
    have hjk := lt_pow (by rw [← hl2]; exact hl) hk
    refine ⟨trivial, hI.2.2.1, expI_zero hI, j + 1, hjk, ?_⟩
    show 2 * b.2 = _
    rw [hl2, pow_succ]; push_cast; ring
  case vc4.step.isTrue =>
    rename_i pref cur suff hr b s hI hlt _
    simp only [SPred.down_pure, List.length_append, List.length_singleton] at hI ⊢
    obtain ⟨hc, hlen⟩ := range_at hr
    subst hc
    exact ⟨subI_set hI.1 hlen, by omega⟩
  case vc5.step.isFalse =>
    rename_i pref cur suff hr b s hI hlt d
    simp only [SPred.down_pure, List.length_append, List.length_singleton] at hI ⊢
    obtain ⟨hc, hlen⟩ := range_at hr
    subst hc
    simp +zetaDelta only [size, decide_eq_true_eq] at hlt
    have e : f[pref.length]! = default := get_oob (by omega)
    refine ⟨?_, by omega⟩
    simp only [d]
    rw [← e]
    exact subI_set hI.1 hlen
  case vc6.step.isFalse.post.success.pre =>
    rename_i hr
    exact ⟨⟨hr.1, fun x _ => by rw [if_neg (by simp)]⟩, rfl⟩
  case vc7.step.isFalse.post.success.post.success.pre =>
    rename_i b g l s0 hc hl q s1 hq r d s2 hr
    simp at hc hl
    obtain ⟨j, hj, ⟨hl2, hgs, hgV, _⟩, _⟩ := hc
    simp only [SPred.down_pure, range_length, sub_zero] at hr
    have hjk := lt_pow (by rw [← hl2]; exact hl) hk
    obtain ⟨p1, p2, p3⟩ := sizes hjk (show l = _ from hl2)
    have hgs : g.size = 2 ^ j := hgs
    have hdv := (subI_done hf hq.2.1 hr.1).1
    have hds := hr.1.1
    obtain ⟨c1, c2, _⟩ := add_const hdv (by omega) (one_spec (m := m)).1
    exact ⟨trivial, hgV, c2, by omega, by rw [c1]; omega, by rw [c1]; omega⟩
  case vc8.step.isFalse.post.success.post.success.post.success =>
    rename_i b g l s0 hc hl q s1 hq r d s2 hr w l2 s4 hw g2
    simp at hc hl
    obtain ⟨j, hj, hI, hcost⟩ := hc
    have hl2 := hI.1
    have hgs := hI.2.1
    simp only [SPred.down_pure, range_length, sub_zero] at hr
    have hjk := lt_pow (by rw [← hl2]; exact hl) hk
    obtain ⟨p1, p2, p3⟩ := sizes hjk (show l = _ from hl2)
    have hgs : g.size = 2 ^ j := hgs
    have hl3 : l = ((2 ^ j : Nat) : Int) := hl2
    have hdv := (subI_done hf hq.2.1 hr.1).1
    have hds := hr.1.1
    obtain ⟨c1, c2, _⟩ := add_const hdv (by omega) (one_spec (m := m)).1
    have hlog := hq.2.2.1
    rw [p1] at hlog
    have hst := expI_step hI hf hf0 hjk hd hq.2.1 hlog hr.1 hw.2.1 hw.2.2.1
    have t1 := hq.2.2.2 (j + 1) hjk (by rw [hl3, pow_succ]; push_cast; ring)
    have t2 := hw.2.2.2 (j + 2) (by rw [c1, hds, hgs, pow_add]; omega)
    have t3 := exp_cost (M := m.toNat) hjk
    have t4 := hr.2
    refine ⟨⟨j + 1, hjk, hst, ?_⟩, ?_⟩
    · have hl2' : l2.toNat = 2 * 2 ^ j := by simp only [l2]; omega
      have e1 : (360 * k + 2420) * 2 ^ (j + 1) = 2 * ((360 * k + 2420) * 2 ^ j) := by rw [pow_succ]; ring
      rw [hl2', e1, Nat.add_mul, one_mul]
      omega
    · simp only [l2]; omega
  case vc10.pre =>
    refine ⟨⟨0, by omega, expI_init f, ?_⟩, ?_⟩
    · have e : Int.toNat 1 = 1 := rfl
      rw [e]
      omega
    · have hb := Nat.pow_lt_pow_right (a := 2) (by omega) hk30
      show ((n : Int) - 1).toNat < 2 ^ 64
      omega
  case vc11.post.success =>
    rename_i q g1 t10 s hd g2
    obtain ⟨j, hj, hI, hl, hcost⟩ := hd
    obtain ⟨hl2, hgs, hgV, hx0, hx1⟩ := hI
    obtain ⟨q1, q2, q3⟩ := resize_spec q.1 hgV n
    have hnj : n ≤ 2 ^ j := by have := hl2 ▸ hl; exact_mod_cast this
    refine ⟨q1, q2, ⟨?_, ?_⟩, ?_⟩
    · rw [coeff_zero_of_eqM hn q3]; exact hx0
    · exact (q3.deriv.trans (EqM.mono (by omega) hx1)).trans
        ((EqM.refl _ _).mul (EqM.mono (Nat.sub_le n 1) q3.symm))
    · have e1 : j * ((k + 1) * (40300 + 9000 * m.toNat) + 100) ≤ k * ((k + 1) * (40300 + 9000 * m.toNat) + 100) :=
        Nat.mul_le_mul_right _ hj
      have e0 : 2 ^ j ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hj
      have e2 : (360 * k + 2420) * 2 ^ j ≤ (360 * k + 2420) * 2 ^ k := Nat.mul_le_mul_left _ e0
      have e3 : (360 * k + 2421) * 2 ^ k = (360 * k + 2420) * 2 ^ k + 2 ^ k := by ring
      have e4 : t10.toNat = n := rfl
      unfold ce
      omega
  all_goals simp

/-- `log (exp f) = f` modulo `x^n`: an exponential `g` of `f` and a logarithm `r` of `g` give `r[i] = f[i]`
(`f[i] = 0` past the end) for `i < n`. -/
theorem log_exp {f g r : Array (cp.ModInt m)} {n : Nat} (hn : n ≤ m.toNat) (hf0 : z f[0]! = 0)
    (hg : IsExp n (P f) (P g)) (hr : IsLog n (P g) (P r)) (i : Nat) (hi : i < n) : z r[i]! = z f[i]! := by
  have h := eqM_iff.1 (log_of_exp (fun x x0 x1 => cast_ne x0 (by omega)) (by rw [coeff_P, hf0]) hg hr) i hi
  rwa [coeff_P, coeff_P] at h

end

end Proofs.Cpp.FormalPowerSeries
