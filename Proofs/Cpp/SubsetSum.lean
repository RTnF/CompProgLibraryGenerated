import Proofs.Cpp.Gen.SubsetSum
import Proofs.Math.SubsetSumMath
import Proofs.Cpp.FormalPowerSeries
import Proofs.Math.DivisorMath

/-! # `subset_sum` (library/fps/subset_sum.hpp)

`subset_sum_spec`: the entry `t` of the result is the number of the subsets with the sum `t` (`Proofs.Math.SubsetSum.count`)
modulo `m`, in `O(|w| + s log s)` steps for a fixed `m`. -/

open Std.Do Proofs.Cpp Proofs.Cpp.Gen Proofs.FpsMath Proofs.Cpp.Convolution Proofs.Cpp.FormalPowerSeries Polynomial
open Proofs.Math.SubsetSum

namespace Proofs.Cpp.SubsetSum

variable {m : UInt32} [TemplateConstraint ((2 : UInt32) ≤ m)] [Fact m.toNat.Prime]

/-- The weights as natural numbers. -/
abbrev wt (w : Array Int) : Nat → Nat := fun i => (w[i]!).toNat

local notation "FF" => ZMod m.toNat

omit [TemplateConstraint ((2 : UInt32) ≤ m)] in
/-- `cnt` counts the weights less than `n` among the first `t` ones. -/
def CntI (m : UInt32) (w : Array Int) (n t : Nat) (cnt : Array Int) : Prop :=
  cnt.size = n ∧ (∀ k < n, 0 ≤ cnt[k]!) ∧ ∀ g : Nat → ZMod m.toNat,
    ∑ k ∈ Finset.range n, ((cnt[k]! : Int) : ZMod m.toNat) * g k =
      ∑ i ∈ Finset.range t, if wt w i < n then g (wt w i) else 0

omit [TemplateConstraint ((2 : UInt32) ≤ m)] [Fact m.toNat.Prime] in
theorem cnt_init (w : Array Int) (n : Nat) : CntI m w n 0 (replicate (n : Int) 0) := by
  have e : ∀ k < n, (replicate (n : Int) (0 : Int))[k]! = 0 := fun k hk => by simp [replicate, hk]
  refine ⟨by simp [replicate], fun k hk => by rw [e k hk], fun g => ?_⟩
  rw [Finset.sum_range_zero]
  exact Finset.sum_eq_zero (fun k hk => by rw [e k (Finset.mem_range.mp hk)]; simp)

omit [TemplateConstraint ((2 : UInt32) ≤ m)] [Fact m.toNat.Prime] in
theorem cnt_add {w cnt : Array Int} {n t : Nat} (h : CntI m w n t cnt) {x : Int} (hx : wt w t = x.toNat) (hlt : x.toNat < n) :
    CntI m w n (t + 1) (set cnt x (get cnt x + 1)) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hset : ∀ k, (set cnt x (get cnt x + 1))[k]! = if k = x.toNat then cnt[x.toNat]! + 1 else cnt[k]! :=
    fun k => getElemBang_set _ _ _ _ (by rw [h1]; exact hlt)
  refine ⟨by simp [h1], fun k hk => ?_, fun g => ?_⟩
  · rw [hset]; split
    · have := h2 _ hlt; omega
    · exact h2 k hk
  · rw [Finset.sum_range_succ, ← h3 g, hx, if_pos hlt]
    have : ∀ k ∈ Finset.range n, (((set cnt x (get cnt x + 1))[k]! : Int) : ZMod m.toNat) * g k =
        ((cnt[k]! : Int) : ZMod m.toNat) * g k + if k = x.toNat then g k else 0 := fun k _ => by
      rw [hset]; split
      · rename_i e; rw [e]; push_cast; ring
      · rw [add_zero]
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_ite_eq' (Finset.range n) x.toNat g,
      if_pos (Finset.mem_range.mpr hlt)]

omit [TemplateConstraint ((2 : UInt32) ≤ m)] [Fact m.toNat.Prime] in
theorem cnt_skip {w cnt : Array Int} {n t : Nat} (h : CntI m w n t cnt) (hx : n ≤ wt w t) : CntI m w n (t + 1) cnt :=
  ⟨h.1, h.2.1, fun g => by rw [Finset.sum_range_succ, if_neg (by omega), add_zero]; exact h.2.2 g⟩

/-- The derivative of the logarithm: the weights less than `k` are done, and of `k` the first `p` terms. -/
def CJ (cnt : Array Int) (n k p : Nat) (c : Array (cp.ModInt m)) : Prop :=
  c.size = n ∧ Vs c ∧ ∀ y, 1 ≤ y → y < n → z c[y - 1]! =
    ∑ k' ∈ Finset.range k, ((cnt[k']! : Int) : FF) * D k' y + if k ∣ y ∧ y / k ≤ p then ((cnt[k]! : Int) : FF) * D k y else 0

theorem cj_init (cnt : Array Int) (n : Nat) : CJ cnt n 1 0 (replicate (n : Int) (default : cp.ModInt m)) := by
  refine ⟨by simp [replicate], vs_default _, fun y h1 hy => ?_⟩
  rw [getElem!_pos _ (y - 1) (by simp [replicate]; omega)]
  rw [if_neg (by rw [Nat.div_one]; omega), Finset.sum_range_one, D_big h1 (Or.inr rfl)]
  simp [replicate, default_spec.2]

theorem cj_next {cnt : Array Int} {n k p : Nat} {c : Array (cp.ModInt m)} (h : CJ cnt n k p c) (hp : (n - 1) / k ≤ p) :
    CJ cnt n (k + 1) 0 c := by
  refine ⟨h.1, h.2.1, fun y h1 hy => ?_⟩
  rw [h.2.2 y h1 hy, Finset.sum_range_succ]
  have e2 : ¬ (k + 1 ∣ y ∧ y / (k + 1) ≤ 0) := fun hc => by
    have := Nat.div_pos (Nat.le_of_dvd h1 hc.1) (by omega); omega
  rw [if_neg e2, add_zero]
  congr 1
  by_cases hd : k ∣ y
  · rw [if_pos ⟨hd, (Nat.div_le_div_right (by omega)).trans hp⟩]
  · rw [if_neg (fun hc => hd hc.1)]
    unfold D; rw [if_neg hd, mul_zero]

theorem cj_zero {cnt : Array Int} {n k : Nat} {c : Array (cp.ModInt m)} (h : CJ cnt n k 0 c) (hc : cnt[k]! = 0) :
    CJ cnt n k ((n - 1) / k) c := by
  refine ⟨h.1, h.2.1, fun y h1 hy => ?_⟩
  rw [h.2.2 y h1 hy, hc]
  simp

theorem cj_step {cnt : Array Int} {n k p : Nat} {c : Array (cp.ModInt m)} (h : CJ cnt n k p c) (hk : 1 ≤ k)
    (hj : (p + 1) * k < n) {v : cp.ModInt m} (hv : V v)
    (hz : z v = z c[(p + 1) * k - 1]! + ((cnt[k]! : Int) : FF) * D k ((p + 1) * k)) {y0 : Int}
    (hy0 : y0 = ((p + 1) * k - 1 : Nat)) : CJ cnt n k (p + 1) (set c y0 v) := by
  have hp : 0 < (p + 1) * k := Nat.mul_pos (by omega) hk
  obtain ⟨h1, h2, h3⟩ := h
  subst hy0
  refine ⟨by simp [h1], vs_set h2 (by omega) hv, fun y hy hyn => ?_⟩
  rw [getElemBang_set _ _ _ _ (by rw [h1, Int.toNat_natCast]; omega), Int.toNat_natCast]
  by_cases e : y = (p + 1) * k
  · subst e
    rw [if_pos rfl, hz, h3 _ hy hyn, Nat.mul_div_cancel _ hk, if_neg (by omega),
      if_pos ⟨Nat.dvd_mul_left _ _, le_refl _⟩, add_zero]
  · rw [if_neg (by omega), h3 y hy hyn]
    congr 1
    refine if_congr ?_ rfl rfl
    constructor
    · rintro ⟨a, b⟩; exact ⟨a, by omega⟩
    · rintro ⟨a, b⟩
      refine ⟨a, ?_⟩
      by_contra hc
      apply e
      rw [← Nat.div_mul_cancel a, show y / k = p + 1 by omega]

omit [TemplateConstraint ((2 : UInt32) ≤ m)] in
theorem d_mul (k j : Nat) (hk : 1 ≤ k) : (D k (j * k) : FF) = if j % 2 = 1 then (k : FF) else -(k : FF) := by
  unfold D
  rw [if_pos (Nat.dvd_mul_left _ _), Nat.mul_div_cancel _ hk]

/-- The sum of the numbers of the terms. -/
def terms (s k : Nat) : Nat := ∑ x ∈ Finset.Ico 1 k, s / x

theorem terms_le (s K : Nat) (h : s + 1 ≤ 2 ^ K) : terms s (s + 1) ≤ K * (s + 1) := by
  have h1 := Proofs.DivisorMath.harmonic_dyadic s K
  have h2 : terms s (s + 1) ≤ ∑ k ∈ Finset.Ico 1 (2 ^ K), s / k :=
    Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico (le_refl _) h)
  have h3 : K * s ≤ K * (s + 1) := Nat.mul_le_mul_left _ (by omega)
  omega

/-- The logarithm: its derivative. -/
theorem log_coeff {w cnt : Array Int} {n : Nat} {c iv f : Array (cp.ModInt m)} (hn : n < m.toNat)
    (hC : CntI m w n w.size cnt) (hc : CJ cnt n n 0 c) (hL : LogI c iv f n (n - 1)) (i : Nat) (hi : i + 1 < n) :
    (derivative (P f)).coeff i = ∑ j ∈ Finset.range w.size, D (wt w j) (i + 1) := by
  rw [coeff_derivative, coeff_P, hL.2.2.2.2.2 (i + 1) hi, if_pos (by omega), Nat.add_sub_cancel]
  have hne := cast_ne (m := m) (x := i + 1) (by omega) (by omega)
  have e : ((i + 1 : Nat) : FF) = (i : FF) + 1 := by push_cast; rfl
  rw [← e, mul_assoc, inv_mul_cancel₀ hne, mul_one]
  have h1 := hc.2.2 (i + 1) (by omega) hi
  rw [Nat.add_sub_cancel, if_neg (fun h => by have := Nat.le_of_dvd (by omega) h.1; omega), add_zero] at h1
  rw [h1, hC.2.2]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  split
  · rfl
  · rw [D_big (by omega) (Or.inl (by omega))]

/-- The numbers of the subsets with the sums `0, ..., s`. -/
theorem subset_sum_spec (hm31 : m.toNat < 2 ^ 31) (w : Array Int) (hw : ∀ i < w.size, 1 ≤ w[i]!) (s K : Nat)
    (hk : s + 1 ≤ 2 ^ K) (hd : 2 ^ (K + 1) ∣ m.toNat - 1) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ (cp.subset_sum w (s : Int) : Cpp.M (Array (cp.ModInt m)))
    ⦃⇓ r c => ⌜r.size = s + 1 ∧ Vs r ∧ (∀ t ≤ s, z r[t]! = (count (fun i => (w[i]!).toNat) w.size t : ZMod m.toNat)) ∧
      c ≤ t0 + w.size + (K + 7) * (s + 1) + ce m.toNat K⌝⦄ := by
  have hmt := mod_triple (m := m)
  have hex := fun (f : Array (cp.ModInt m)) h1 h2 => fps_exp_spec hm31 f (s + 1) K (by omega) hk hd h1 h2
  push_cast at hex
  mvcgen [cp.subset_sum, hmt, hex]
  case inv1 =>
    rename_i s0 h0 nI cnt0
    exact ⇓⟨xs, q⟩ c => ⌜CntI m w (s + 1) xs.prefix.length q ∧ c = t0 + 1 + (s + 1) + xs.prefix.length⌝
  case inv2 =>
    rename_i s0 h0 nI cnt0 cnt s1 hC c0
    exact ⇓⟨xs, q⟩ c => ⌜CJ cnt (s + 1) (1 + xs.prefix.length) 0 q ∧
      c ≤ s1 + (s + 1) + xs.prefix.length + terms s (1 + xs.prefix.length)⌝
  case inv3 =>
    rename_i s0 h0 nI cnt0 cnt s1 hC c0 pref cur suff hr c s2 hI hp a hh
    exact ⇓⟨xs, q⟩ t => ⌜CJ cnt (s + 1) cur.toNat xs.prefix.length q ∧ t = s2 + 1 + xs.prefix.length⌝
  case inv4 =>
    rename_i s0 h0 nI cnt0 cnt s1 hC c0 c s2 hI iv0 f0 r m2 s3 hr2
    exact ⇓⟨xs, q⟩ t => ⌜LogI c q.1 q.2 (s + 1) xs.prefix.length ∧ t = s3 + xs.prefix.length⌝
  case vc1.step.isTrue =>
    rename_i s0 h0 nI cnt0 pref cur suff hr b s1 hI hx cnt
    obtain ⟨hI, hc⟩ := hI
    dsimp only at hI hc
    have hwt : pref.length < w.size ∧ w[pref.length]! = cur := by
      have hl := congrArg List.length hr
      simp only [Array.length_toList, List.length_append, List.length_cons] at hl
      refine ⟨by omega, ?_⟩
      rw [getElem!_pos w _ (by omega), ← Array.getElem_toList]
      simp [hr]
    have hw1 := hw _ hwt.1
    rw [hwt.2] at hw1
    try simp only [List.length_append, List.length_singleton]
    have hx : cur < (s : Int) + 1 := of_decide_eq_true hx
    exact ⟨cnt_add hI (by rw [wt, hwt.2]) (by omega), by omega⟩
  case vc2.step.isFalse =>
    rename_i s0 h0 nI cnt0 pref cur suff hr b s1 hI hx
    obtain ⟨hI, hc⟩ := hI
    dsimp only at hI hc
    have hwt : pref.length < w.size ∧ w[pref.length]! = cur := by
      have hl := congrArg List.length hr
      simp only [Array.length_toList, List.length_append, List.length_cons] at hl
      refine ⟨by omega, ?_⟩
      rw [getElem!_pos w _ (by omega), ← Array.getElem_toList]
      simp [hr]
    have hw1 := hw _ hwt.1
    rw [hwt.2] at hw1
    try simp only [List.length_append, List.length_singleton]
    have hx : ¬ cur < (s : Int) + 1 := fun h => hx (decide_eq_true h)
    exact ⟨cnt_skip hI (by rw [wt, hwt.2]; omega), by omega⟩
  case vc3.pre =>
    rename_i s0 h0 nI cnt0
    refine ⟨cnt_init w (s + 1), ?_⟩
    simp only [List.length_nil]
    show s0 + 1 + ((s : Int) + 1).toNat = _
    omega
  case vc4.step.isTrue =>
    rename_i s0 h0 nI cnt0 cnt s1 hC c0 pref cur suff hr c s2 hI hp a hh pref2 cur2 suff2 hr2 b2 s3 hJ y hodd c2
    obtain ⟨hC, hc1⟩ := hC
    try simp only [Array.length_toList] at hC hc1
    have hC : CntI m w (s + 1) w.size cnt := hC
    obtain ⟨hI, hc2⟩ := hI
    dsimp only at hI hc2
    obtain ⟨hcc, hlen⟩ := range_at1 (n := s + 1) hr
    subst hcc
    try simp only [List.length_append, List.length_singleton]
    obtain ⟨hJ, hc3⟩ := hJ
    dsimp only at hJ hc3
    rw [Int.toNat_natCast] at hJ
    have hhd : hh = ((s / (1 + pref.length) : Nat) : Int) := rfl
    obtain ⟨hcur2, hlen2⟩ := range_at1 (n := s / (1 + pref.length) + 1) hr2
    subst hcur2
    have hjk : (pref2.length + 1) * (1 + pref.length) < s + 1 := by
      have := (Nat.le_div_iff_mul_le (show 0 < 1 + pref.length by omega)).mp (show pref2.length + 1 ≤ s / (1 + pref.length) by omega)
      omega
    have hy : y = (((pref2.length + 1) * (1 + pref.length) - 1 : Nat) : Int) := by
      have : 0 < (pref2.length + 1) * (1 + pref.length) := Nat.mul_pos (by omega) (by omega)
      show ((1 + pref2.length : Nat) : Int) * ((1 + pref.length : Nat) : Int) - 1 = _
      rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.add_comm 1 pref2.length]
      rfl
    have hva : V a ∧ z a = ((cnt[1 + pref.length]! : Int) : ZMod m.toNat) * ((1 + pref.length : Nat) : ZMod m.toNat) := by
      have := mul_spec (Int.cast ((1 + pref.length : Nat) : Int) : cp.ModInt m) (Int.cast (get cnt ((1 + pref.length : Nat) : Int)) : cp.ModInt m)
      refine ⟨this.1, this.2.trans ?_⟩
      rw [(intCast_spec _).2, (intCast_spec _).2, get_eq, Int.toNat_natCast, Int.cast_natCast, mul_comm]
    have hmod : Cpp.mod ((1 + pref2.length : Nat) : Int) 2 = (((1 + pref2.length) % 2 : Nat) : Int) := rfl
    rw [hmod] at hodd
    have hgy : get b2 y = b2[(pref2.length + 1) * (1 + pref.length) - 1]! := by rw [hy, get_eq, Int.toNat_natCast]
    try simp only [List.length_append, List.length_singleton]
    rw [Int.toNat_natCast]
    have hodd : (1 + pref2.length) % 2 = 1 := by have := of_decide_eq_true hodd; omega
    have hv := add_spec (get b2 y) a (by rw [hgy]; exact vs_all hJ.2.1 _) hva.1
    refine ⟨cj_step hJ (by omega) hjk hv.1 ?_ hy, by omega⟩
    rw [hv.2, hva.2, hgy, d_mul _ _ (by omega), if_pos (by omega)]
  case vc5.step.isFalse =>
    rename_i s0 h0 nI cnt0 cnt s1 hC c0 pref cur suff hr c s2 hI hp a hh pref2 cur2 suff2 hr2 b2 s3 hJ y hodd c2
    obtain ⟨hC, hc1⟩ := hC
    try simp only [Array.length_toList] at hC hc1
    have hC : CntI m w (s + 1) w.size cnt := hC
    obtain ⟨hI, hc2⟩ := hI
    dsimp only at hI hc2
    obtain ⟨hcc, hlen⟩ := range_at1 (n := s + 1) hr
    subst hcc
    try simp only [List.length_append, List.length_singleton]
    obtain ⟨hJ, hc3⟩ := hJ
    dsimp only at hJ hc3
    rw [Int.toNat_natCast] at hJ
    have hhd : hh = ((s / (1 + pref.length) : Nat) : Int) := rfl
    obtain ⟨hcur2, hlen2⟩ := range_at1 (n := s / (1 + pref.length) + 1) hr2
    subst hcur2
    have hjk : (pref2.length + 1) * (1 + pref.length) < s + 1 := by
      have := (Nat.le_div_iff_mul_le (show 0 < 1 + pref.length by omega)).mp (show pref2.length + 1 ≤ s / (1 + pref.length) by omega)
      omega
    have hy : y = (((pref2.length + 1) * (1 + pref.length) - 1 : Nat) : Int) := by
      have : 0 < (pref2.length + 1) * (1 + pref.length) := Nat.mul_pos (by omega) (by omega)
      show ((1 + pref2.length : Nat) : Int) * ((1 + pref.length : Nat) : Int) - 1 = _
      rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.add_comm 1 pref2.length]
      rfl
    have hva : V a ∧ z a = ((cnt[1 + pref.length]! : Int) : ZMod m.toNat) * ((1 + pref.length : Nat) : ZMod m.toNat) := by
      have := mul_spec (Int.cast ((1 + pref.length : Nat) : Int) : cp.ModInt m) (Int.cast (get cnt ((1 + pref.length : Nat) : Int)) : cp.ModInt m)
      refine ⟨this.1, this.2.trans ?_⟩
      rw [(intCast_spec _).2, (intCast_spec _).2, get_eq, Int.toNat_natCast, Int.cast_natCast, mul_comm]
    have hmod : Cpp.mod ((1 + pref2.length : Nat) : Int) 2 = (((1 + pref2.length) % 2 : Nat) : Int) := rfl
    rw [hmod] at hodd
    have hgy : get b2 y = b2[(pref2.length + 1) * (1 + pref.length) - 1]! := by rw [hy, get_eq, Int.toNat_natCast]
    try simp only [List.length_append, List.length_singleton]
    rw [Int.toNat_natCast]
    have hodd : ¬ (1 + pref2.length) % 2 = 1 := fun h => hodd (decide_eq_true (by omega))
    have hv := sub_spec (get b2 y) a (by rw [hgy]; exact vs_all hJ.2.1 _) hva.1
    refine ⟨cj_step hJ (by omega) hjk hv.1 ?_ hy, by omega⟩
    rw [hv.2, hva.2, hgy, d_mul _ _ (by omega), if_neg (by omega)]
    ring
  case vc6.step.isTrue.pre =>
    rename_i s0 h0 nI cnt0 cnt s1 hC c0 pref cur suff hr c s2 hI hp a hh
    obtain ⟨hC, hc1⟩ := hC
    try simp only [Array.length_toList] at hC hc1
    have hC : CntI m w (s + 1) w.size cnt := hC
    obtain ⟨hI, hc2⟩ := hI
    dsimp only at hI hc2
    obtain ⟨hcc, hlen⟩ := range_at1 (n := s + 1) hr
    subst hcc
    try simp only [List.length_append, List.length_singleton]
    rw [Int.toNat_natCast]
    exact ⟨hI, by simp⟩
  case vc7.step.isTrue.post.success =>
    rename_i s0 h0 nI cnt0 cnt s1 hC c0 pref cur suff hr c s2 hI hp a hh r s3 hJ
    obtain ⟨hC, hc1⟩ := hC
    try simp only [Array.length_toList] at hC hc1
    have hC : CntI m w (s + 1) w.size cnt := hC
    obtain ⟨hI, hc2⟩ := hI
    dsimp only at hI hc2
    obtain ⟨hcc, hlen⟩ := range_at1 (n := s + 1) hr
    subst hcc
    try simp only [List.length_append, List.length_singleton]
    have hT : terms s (1 + (pref.length + 1)) = terms s (1 + pref.length) + s / (1 + pref.length) := by
      unfold terms
      rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (by omega)]
    have hq0 : terms s (1 + pref.length) ≤ terms s (1 + (pref.length + 1)) := by rw [hT]; exact Nat.le_add_right _ _
    rw [hT] at hq0 ⊢
    obtain ⟨hJ, hc3⟩ := hJ
    have hl : (range 1 (hh + 1)).length = s / (1 + pref.length) := by
      have hhd : hh = ((s / (1 + pref.length) : Nat) : Int) := rfl
      rw [range_length, hhd]; generalize s / (1 + pref.length) = q; omega
    dsimp only at hJ hc3
    rw [hl] at hJ hc3
    rw [Int.toNat_natCast] at hJ
    exact ⟨by rw [← Nat.add_assoc]; exact cj_next hJ (le_refl _), by omega⟩
  case vc9.step.isFalse =>
    rename_i s0 h0 nI cnt0 cnt s1 hC c0 pref cur suff hr c s2 hI hp
    obtain ⟨hC, hc1⟩ := hC
    try simp only [Array.length_toList] at hC hc1
    have hC : CntI m w (s + 1) w.size cnt := hC
    obtain ⟨hI, hc2⟩ := hI
    dsimp only at hI hc2
    obtain ⟨hcc, hlen⟩ := range_at1 (n := s + 1) hr
    subst hcc
    try simp only [List.length_append, List.length_singleton]
    have hT : terms s (1 + (pref.length + 1)) = terms s (1 + pref.length) + s / (1 + pref.length) := by
      unfold terms
      rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (by omega)]
    have hq0 : terms s (1 + pref.length) ≤ terms s (1 + (pref.length + 1)) := by rw [hT]; exact Nat.le_add_right _ _
    rw [hT] at hq0 ⊢
    have hp : ¬ get cnt ((1 + pref.length : Nat) : Int) > 0 := fun h => hp (decide_eq_true h)
    rw [get_eq, Int.toNat_natCast] at hp
    have h0 := hC.2.1 (1 + pref.length) hlen
    refine ⟨?_, by omega⟩
    rw [← Nat.add_assoc]
    exact cj_next (cj_zero hI (by omega)) (le_refl _)
  case vc10.post.success.pre =>
    rename_i s0 h0 nI cnt0 cnt s1 hC c0
    refine ⟨cj_init _ _, ?_⟩
    simp only [List.length_nil]
    show s1 + ((s : Int) + 1).toNat ≤ _
    omega
  case vc11.step.isTrue =>
    rename_i s0 h0 nI cnt0 cnt s1 hC c0 c s2 hI iv0 f0 r m2 s3 hr2 pref cur suff hr b iv f s4 hL jp hcur iv2 f2
    have hnm : s + 1 < m.toNat := by have := pow_lt_m hd; omega
    obtain ⟨hL, hc3⟩ := hL
    dsimp only at hL hc3
    have hVc : Vs c := hI.1.2.1
    obtain ⟨hcc, hlen⟩ := range_at1 (n := s + 1) hr
    subst hcc
    try simp only [List.length_append, List.length_singleton]
    have hcur := of_decide_eq_true hcur
    have h0 : pref.length = 0 := by omega
    refine ⟨logI_step hL hVc hlen one_spec.1 ?_, by omega⟩
    rw [one_spec.2, h0]; simp
  case vc12.step.isFalse =>
    rename_i s0 h0 nI cnt0 cnt s1 hC c0 c s2 hI iv0 f0 r m2 s3 hr2 pref cur suff hr b iv f s4 hL jp hcur iv2 f2
    have hnm : s + 1 < m.toNat := by have := pow_lt_m hd; omega
    obtain ⟨hL, hc3⟩ := hL
    dsimp only at hL hc3
    have hVc : Vs c := hI.1.2.1
    obtain ⟨hcc, hlen⟩ := range_at1 (n := s + 1) hr
    subst hcc
    try simp only [List.length_append, List.length_singleton]
    have hcur : ¬ ((1 + pref.length : Nat) : Int) = 1 := fun h => hcur (decide_eq_true h)
    have em : m2 = (m.toNat : Int) := by
      show Cpp.toSigned 32 r.toNat = _
      rw [hr2.1]; exact toSigned_m hm31
    have hv := inv_next hL hnm (by omega) hlen
    simp only [iv2, f2, em]
    exact ⟨logI_step hL hVc hlen hv.1 hv.2, by omega⟩
  case vc13.post.success.post.success.post.success.pre =>
    rename_i s0 h0 nI cnt0 cnt s1 hC c0 c s2 hI iv0 f0 r m2 s3 hr2
    exact ⟨logI_init _ _, rfl⟩
  case vc14.post.success.post.success.post.success.post.success.post.success =>
    rename_i s0 h0 nI cnt0 cnt s1 hC c0 c s2 hI iv0 f0 r m2 s3 hr2 q f s4 hL rr s5
    have hl : (range 1 nI).length = s := by rw [range_length]; show ((s : Int) + 1 - 1).toNat = s; omega
    obtain ⟨hL, hc3⟩ := hL
    dsimp only at hL hc3
    rw [hl] at hL hc3
    have hL : LogI c q.1 f (s + 1) s := hL
    intro e1 e2 e3 e4
    obtain ⟨hC, hc1⟩ := hC
    try simp only [Array.length_toList] at hC hc1
    obtain ⟨hI, hc2⟩ := hI
    dsimp only at hI hc2
    rw [hl, Nat.add_comm 1 s] at hI hc2
    have hnm : s + 1 < m.toNat := by have := pow_lt_m hd; omega
    refine ⟨e1, e2, fun t ht => ?_, ?_⟩
    · rw [← coeff_P]
      refine exp_gen (wt w) (s + 1) w.size (fun i hi => by have := hw i hi; show 1 ≤ (w[i]!).toNat; omega)
        (fun k h1 h2 => cast_ne h1 (by omega)) (fun i hi => log_coeff hnm hC hI hL i hi) e3 t (by omega)
    · have h3 := hr2.2
      have hT := terms_le s K hk
      have e5 : (K + 7) * (s + 1) = K * (s + 1) + 7 * (s + 1) := by ring
      have hn : nI.toNat = s + 1 := rfl
      rw [hn] at h3
      omega
  case vc15 =>
    rename_i s0 h0 nI cnt0 cnt s1 hC c0 c s2 hI iv0 f0 r m2 s3 hr2 q f
    intro s4 hL
    have hl : (range 1 nI).length = s := by rw [range_length]; show ((s : Int) + 1 - 1).toNat = s; omega
    obtain ⟨hL, hc3⟩ := hL
    dsimp only at hL hc3
    rw [hl] at hL hc3
    have hL : LogI c q.1 f (s + 1) s := hL
    exact hL.2.2.2.1
  case vc16 =>
    rename_i s0 h0 nI cnt0 cnt s1 hC c0 c s2 hI iv0 f0 r m2 s3 hr2 q f
    intro s4 hL
    have hl : (range 1 nI).length = s := by rw [range_length]; show ((s : Int) + 1 - 1).toNat = s; omega
    obtain ⟨hL, hc3⟩ := hL
    dsimp only at hL hc3
    rw [hl] at hL hc3
    have hL : LogI c q.1 f (s + 1) s := hL
    rw [hL.2.2.2.2.2 0 (by omega), if_neg (by omega)]
  all_goals simp

end Proofs.Cpp.SubsetSum
