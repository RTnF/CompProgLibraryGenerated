import Proofs.Cpp.Gen.MinPlusConvolution
import Proofs.Math.MinPlusMath
import Proofs.Cpp.MinimumArborescence
import Proofs.Cpp.WeightedUnionFind

/-! # `min_plus_convolution` (library/array/min_plus_convolution.hpp)

For integers. `Rows` is the state of the columns found so far, and `min_plus_convolution_spec`: the result is the
min-plus convolution (`IsConv`), in `O((n + m) log(n + m))` steps. -/

open Std.Do Proofs.Cpp Proofs.Cpp.Gen Proofs.Math.MinPlus
open Proofs.Cpp.MinimumArborescence (rget rset rrep size_nat)
open Proofs.Cpp.EulerianTrail (range_at)

namespace Proofs.Cpp.MinPlusConvolution

/-- The elements of an array. -/
def fn (a : Array Int) : Nat → Int := fun i => a[i]!

theorem best_spec (a b : Array Int) (hn : 1 ≤ a.size) (k lo hi : Int) (hk : 0 ≤ k) (hlo : 0 ≤ lo) (hhi : lo ≤ hi)
    (hL : Lo a.size b.size (fn a) (fn b) k.toNat lo.toNat) (hH : Hi a.size b.size (fn a) (fn b) k.toNat hi.toNat) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.best_column a b k lo hi
    ⦃⇓ r c => ⌜lo ≤ r ∧ r ≤ hi ∧ Opt a.size b.size (fn a) (fn b) k.toNat r.toNat ∧ c ≤ t0 + 1 + (hi - lo).toNat⌝⦄ := by
  obtain ⟨K, rfl⟩ := Int.eq_ofNat_of_zero_le hk
  obtain ⟨L, rfl⟩ := Int.eq_ofNat_of_zero_le hlo
  obtain ⟨H, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ hi)
  simp only [Int.toNat_natCast] at hL hH ⊢
  have hhi : L ≤ H := by exact_mod_cast hhi
  have hl : max (L : Int) ((K : Int) - size a + 1) = ((max L (K + 1 - a.size) : Nat) : Int) := by
    rw [size_nat (a := a) rfl]; omega
  have hr : min (H : Int) (K : Int) = ((min H K : Nat) : Int) := by omega
  have hLK := hL.1
  have hHK := hH.1
  mvcgen [cp.best_column]
  case inv1 =>
    exact ⇓⟨xs, best⟩ c => ⌜∃ j : Nat, best = (j : Int) ∧ max L (K + 1 - a.size) ≤ j ∧ j ≤ max L (K + 1 - a.size) + xs.prefix.length ∧
      (∀ j', max L (K + 1 - a.size) ≤ j' → j' ≤ max L (K + 1 - a.size) + xs.prefix.length →
        mv (fn a) (fn b) K j ≤ mv (fn a) (fn b) K j') ∧ c = t0 + 1 + xs.prefix.length⌝
  case vc1.step.isTrue =>
    rename_i h0' s0 h0 nn l r pref cur suff hr' best c hI hlt
    obtain ⟨j, h1, h2, h3, h4, h5⟩ := hI
    have hcur := range_cursor hr'
    have hlt := of_decide_eq_true hlt
    dsimp only at h3 h4 h5
    have hcur : cur = ((max L (K + 1 - a.size) + (pref.length + 1) : Nat) : Int) := by rw [hcur]; show max (L : Int) ((K : Int) - size a + 1) + 1 + _ = _; rw [hl]; push_cast; ring
    have hlen : pref.length < (range (l + 1) (r + 1)).length := by rw [hr']; simp
    rw [range_length] at hlen
    have hl' : l = ((max L (K + 1 - a.size) : Nat) : Int) := hl
    have hr2 : r = ((min H K : Nat) : Int) := hr
    have hK : max L (K + 1 - a.size) + (pref.length + 1) ≤ K := by omega
    rw [hcur, h1, rget, rget, show (K : Int) - ((max L (K + 1 - a.size) + (pref.length + 1) : Nat) : Int) = ((K - (max L (K + 1 - a.size) + (pref.length + 1)) : Nat) : Int) by omega,
      show (K : Int) - (j : Int) = ((K - j : Nat) : Int) by omega, rget, rget] at hlt
    have hlt : mv (fn a) (fn b) K (max L (K + 1 - a.size) + (pref.length + 1)) < mv (fn a) (fn b) K j := hlt
    refine ⟨max L (K + 1 - a.size) + (pref.length + 1), hcur, by omega, by simp, fun j' g1 g2 => ?_, by simp; omega⟩
    simp only [List.length_append, List.length_singleton] at g2
    by_cases c1 : j' = max L (K + 1 - a.size) + (pref.length + 1)
    · rw [c1]
    · exact le_trans hlt.le (h4 j' g1 (by omega))
  case vc2.step.isFalse =>
    rename_i h0' s0 h0 nn l r pref cur suff hr' best c hI hlt
    obtain ⟨j, h1, h2, h3, h4, h5⟩ := hI
    have hcur := range_cursor hr'
    have hlt := fun h => hlt (decide_eq_true h)
    dsimp only at h3 h4 h5
    have hcur : cur = ((max L (K + 1 - a.size) + (pref.length + 1) : Nat) : Int) := by rw [hcur]; show max (L : Int) ((K : Int) - size a + 1) + 1 + _ = _; rw [hl]; push_cast; ring
    have hlen : pref.length < (range (l + 1) (r + 1)).length := by rw [hr']; simp
    rw [range_length] at hlen
    have hl' : l = ((max L (K + 1 - a.size) : Nat) : Int) := hl
    have hr2 : r = ((min H K : Nat) : Int) := hr
    have hK : max L (K + 1 - a.size) + (pref.length + 1) ≤ K := by omega
    rw [hcur, h1, rget, rget, show (K : Int) - ((max L (K + 1 - a.size) + (pref.length + 1) : Nat) : Int) = ((K - (max L (K + 1 - a.size) + (pref.length + 1)) : Nat) : Int) by omega,
      show (K : Int) - (j : Int) = ((K - j : Nat) : Int) by omega, rget, rget] at hlt
    have hlt : ¬ mv (fn a) (fn b) K (max L (K + 1 - a.size) + (pref.length + 1)) < mv (fn a) (fn b) K j := hlt
    refine ⟨j, h1, h2, by simp; omega, fun j' g1 g2 => ?_, by simp; omega⟩
    simp only [List.length_append, List.length_singleton] at g2
    by_cases c1 : j' = max L (K + 1 - a.size) + (pref.length + 1)
    · rw [c1]; exact not_lt.mp hlt
    · exact h4 j' g1 (by omega)
  case vc3.pre =>
    rename_i h0' s0 h0 nn l r
    refine ⟨max L (K + 1 - a.size), hl, le_refl _, by simp, fun j' g1 g2 => ?_, by simp; omega⟩
    have : j' = max L (K + 1 - a.size) := by simp at g1 g2; omega
    rw [this]
  case vc4.post.success =>
    rename_i h0' s0 h0 nn l r best c hI
    obtain ⟨j, h1, h2, h3, h4, h5⟩ := hI
    have hl' : l = ((max L (K + 1 - a.size) : Nat) : Int) := hl
    have hr2 : r = ((min H K : Nat) : Int) := hr
    have hlen : (range (l + 1) (r + 1)).length = min H K - max L (K + 1 - a.size) := by rw [range_length]; omega
    dsimp only at h3 h4 h5
    rw [hlen] at h3 h4 h5
    have hLH2 : max L (K + 1 - a.size) ≤ min H K := by omega
    subst h1
    refine ⟨by omega, by omega, ?_, by omega⟩
    rw [Int.toNat_natCast]
    exact opt_between hL hH hhi ⟨h2, by omega⟩ (fun j' g1 g2 => h4 j' g1 (by omega))
  all_goals simp

/-- The rows of `D` have their least columns, which are monotone. -/
structure Rows (n m : Nat) (a b : Nat → Int) (arg : Array Int) (D : Nat → Prop) : Prop where
  sz : arg.size + 1 = n + m
  nn : ∀ k < arg.size, D k → 0 ≤ arg[k]!
  op : ∀ k < arg.size, D k → Opt n m a b k (arg[k]!).toNat
  mo : ∀ k k', k ≤ k' → k' < arg.size → D k → D k' → arg[k]! ≤ arg[k']!

theorem rows_congr {n m : Nat} {a b : Nat → Int} {arg : Array Int} {D D' : Nat → Prop} (h : Rows n m a b arg D)
    (hD : ∀ k < arg.size, D' k → D k) : Rows n m a b arg D' :=
  ⟨h.sz, fun k hk h1 => h.nn k hk (hD k hk h1), fun k hk h1 => h.op k hk (hD k hk h1),
    fun k k' hkk hk h1 h2 => h.mo k k' hkk hk (hD k (by omega) h1) (hD k' hk h2)⟩

/-- The state of `fill_rows` after `i` rows. -/
structure FI (n m N : Nat) (a b : Nat → Int) (s i p : Nat) (arg : Array Int) : Prop where
  sz : arg.size = N
  pm : p < m
  lt : 1 ≤ i → (2 * i - 1) * s - 1 < N
  pa : 1 ≤ i → 2 * i * s - 1 < N → (p : Int) ≤ arg[2 * i * s - 1]!
  p0 : i = 0 → p = 0
  rw : Rows n m a b arg (fun k => 2 * s ∣ k + 1 ∨ (s ∣ k + 1 ∧ k + 1 < (2 * i + 1) * s))

variable {n m N s i p : Nat} {a b : Nat → Int} {arg : Array Int}

theorem fill_args (hm : 1 ≤ m) (hC : Convex n a) (hs : 1 ≤ s) (h : FI n m N a b s i p arg) (hk : (2 * i + 1) * s - 1 < N) :
    ∃ LO HI : Nat, (if (((2 * i + 1) * s - 1 : Nat) : Int) - (s : Int) < 0 then (0 : Int) else get arg ((((2 * i + 1) * s - 1 : Nat) : Int) - (s : Int))) = (LO : Int) ∧
      (if (((2 * i + 1) * s - 1 : Nat) : Int) + (s : Int) < (N : Int) then get arg ((((2 * i + 1) * s - 1 : Nat) : Int) + (s : Int)) else (m : Int) - 1) = (HI : Int) ∧
      LO ≤ HI ∧ Lo n m a b ((2 * i + 1) * s - 1) LO ∧ Hi n m a b ((2 * i + 1) * s - 1) HI ∧ p ≤ LO ∧ HI < m ∧
      (1 ≤ i → arg[2 * i * s - 1]! = (LO : Int)) ∧ ((2 * i + 2) * s - 1 < N → arg[(2 * i + 2) * s - 1]! = (HI : Int)) := by
  have hsz := h.rw.sz
  have hN := h.sz
  have e1 : (2 * i + 1) * s = 2 * i * s + s := by ring
  have e2 : (2 * i + 2) * s = 2 * i * s + s + s := by ring
  have d1 : 1 ≤ i → 1 ≤ 2 * i * s := fun hi => Nat.mul_pos (by omega) hs
  -- the column of the upper row
  have A : ∃ LO : Nat, (if (((2 * i + 1) * s - 1 : Nat) : Int) - (s : Int) < 0 then (0 : Int) else get arg ((((2 * i + 1) * s - 1 : Nat) : Int) - (s : Int))) = (LO : Int) ∧
      Lo n m a b ((2 * i + 1) * s - 1) LO ∧ p ≤ LO ∧ (1 ≤ i → arg[2 * i * s - 1]! = (LO : Int)) ∧ (i = 0 → LO = 0) ∧ LO < m := by
    rcases Nat.eq_zero_or_pos i with c | c
    · refine ⟨0, ?_, lo_zero _ hm, by rw [h.p0 c], fun h => by omega, fun _ => rfl, hm⟩
      rw [ite_eq_left]; · rfl
      subst c; omega
    · have hd1 := d1 c
      have hlt : 2 * i * s - 1 < arg.size := by omega
      have hD : 2 * s ∣ 2 * i * s - 1 + 1 ∨ (s ∣ 2 * i * s - 1 + 1 ∧ 2 * i * s - 1 + 1 < (2 * i + 1) * s) :=
        Or.inl ⟨i, by rw [Nat.sub_add_cancel hd1]; ring⟩
      have h0 := h.rw.nn _ hlt hD
      have hop := h.rw.op _ hlt hD
      have hpa := h.pa c (by omega)
      refine ⟨(arg[2 * i * s - 1]!).toNat, ?_, lo_opt hC hop (by omega), by omega, fun _ => by omega, fun h => by omega, hop.1.2.2⟩
      rw [ite_eq_right (by omega), show (((2 * i + 1) * s - 1 : Nat) : Int) - (s : Int) = ((2 * i * s - 1 : Nat) : Int) by omega, rget]
      omega
  have B : ∃ HI : Nat, (if (((2 * i + 1) * s - 1 : Nat) : Int) + (s : Int) < (N : Int) then get arg ((((2 * i + 1) * s - 1 : Nat) : Int) + (s : Int)) else (m : Int) - 1) = (HI : Int) ∧
      Hi n m a b ((2 * i + 1) * s - 1) HI ∧ HI < m ∧ ((2 * i + 2) * s - 1 < N → arg[(2 * i + 2) * s - 1]! = (HI : Int)) ∧ (¬ (2 * i + 2) * s - 1 < N → HI = m - 1) := by
    by_cases c : (2 * i + 2) * s - 1 < N
    · have hD : 2 * s ∣ (2 * i + 2) * s - 1 + 1 ∨ (s ∣ (2 * i + 2) * s - 1 + 1 ∧ (2 * i + 2) * s - 1 + 1 < (2 * i + 1) * s) :=
        Or.inl ⟨i + 1, by rw [Nat.sub_add_cancel (by omega)]; ring⟩
      have h0 := h.rw.nn _ (by omega) hD
      have hop := h.rw.op _ (by omega) hD
      refine ⟨(arg[(2 * i + 2) * s - 1]!).toNat, ?_, hi_opt hC hop (by omega), hop.1.2.2, fun _ => by omega, fun h => absurd c h⟩
      rw [ite_eq_left (by omega), show (((2 * i + 1) * s - 1 : Nat) : Int) + (s : Int) = (((2 * i + 2) * s - 1 : Nat) : Int) by omega, rget]
      omega
    · refine ⟨m - 1, ?_, hi_last hm (by omega), by omega, fun h => absurd h c, fun _ => rfl⟩
      rw [ite_eq_right (by omega)]; omega
  obtain ⟨LO, a1, a2, a3, a4, a5, a6⟩ := A
  obtain ⟨HI, b1, b2, b3, b4, b5⟩ := B
  refine ⟨LO, HI, a1, b1, ?_, a2, b2, a3, b3, a4, b4⟩
  rcases Nat.eq_zero_or_pos i with c | c
  · rw [a5 c]; omega
  by_cases c2 : (2 * i + 2) * s - 1 < N
  · have hd1 := d1 c
    have := h.rw.mo (2 * i * s - 1) ((2 * i + 2) * s - 1) (by omega) (by omega)
      (Or.inl ⟨i, by rw [Nat.sub_add_cancel hd1]; ring⟩) (Or.inl ⟨i + 1, by rw [Nat.sub_add_cancel (by omega)]; ring⟩)
    rw [a4 c, b4 c2] at this
    exact_mod_cast this
  · rw [b5 c2]; omega

theorem fill_args' (hm : 1 ≤ m) (hC : Convex n a) (hs : 1 ≤ s) (h : FI n m N a b s i p arg) {k : Int}
    (hk' : k = (((2 * i + 1) * s - 1 : Nat) : Int)) (hk : k < N) {lo hi : Int}
    (hlo : lo = if decide (k - (s : Int) < 0) = true then (0 : Int) else get arg (k - (s : Int)))
    (hhi : hi = if decide (k + (s : Int) < (N : Int)) = true then get arg (k + (s : Int)) else (m : Int) - 1) :
    0 ≤ k ∧ k.toNat = (2 * i + 1) * s - 1 ∧ ∃ LO HI : Nat, lo = (LO : Int) ∧ hi = (HI : Int) ∧
      LO ≤ HI ∧ Lo n m a b k.toNat LO ∧ Hi n m a b k.toNat HI ∧ p ≤ LO ∧ HI < m ∧
      (1 ≤ i → arg[2 * i * s - 1]! = (LO : Int)) ∧ ((2 * i + 2) * s - 1 < N → arg[(2 * i + 2) * s - 1]! = (HI : Int)) := by
  obtain ⟨LO, HI, h1, h2, h3⟩ := fill_args hm hC hs h (by omega)
  simp only [decide_eq_true_eq] at hlo hhi
  rw [hk'] at hlo hhi
  exact ⟨by omega, by omega, LO, HI, hlo.trans h1, hhi.trans h2, by rw [hk', Int.toNat_natCast]; exact h3⟩

theorem fill_next (hs : 1 ≤ s) (h : FI n m N a b s i p arg) (hk : (2 * i + 1) * s - 1 < N) {LO HI : Nat}
    (hLH : LO ≤ HI) (hp : p ≤ LO) (hHm : HI < m) (hL : 1 ≤ i → arg[2 * i * s - 1]! = (LO : Int))
    (hH : (2 * i + 2) * s - 1 < N → arg[(2 * i + 2) * s - 1]! = (HI : Int)) {j : Nat} (hj1 : LO ≤ j) (hj2 : j ≤ HI)
    (ho : Opt n m a b ((2 * i + 1) * s - 1) j) :
    FI n m N a b s (i + 1) (p + (HI - LO)) (set arg (((2 * i + 1) * s - 1 : Nat) : Int) (j : Int)) := by
  have hN := h.sz
  have e0 : 2 * (i + 1) * s = 2 * i * s + s + s := by ring
  have e1 : (2 * i + 1) * s = 2 * i * s + s := by ring
  have e2 : (2 * i + 2) * s = 2 * i * s + s + s := by ring
  have e3 : (2 * (i + 1) + 1) * s = 2 * i * s + s + s + s := by ring
  have hg : ∀ q, (set arg (((2 * i + 1) * s - 1 : Nat) : Int) (j : Int))[q]! = if q = (2 * i + 1) * s - 1 then (j : Int) else arg[q]! :=
    fun q => rset (by omega) q
  -- the rows other than the new one
  have old : ∀ q, q ≠ (2 * i + 1) * s - 1 → (2 * s ∣ q + 1 ∨ (s ∣ q + 1 ∧ q + 1 < (2 * (i + 1) + 1) * s)) →
      (2 * s ∣ q + 1 ∨ (s ∣ q + 1 ∧ q + 1 < (2 * i + 1) * s)) ∧ (q + 1 ≤ 2 * i * s ∨ (2 * i + 2) * s ≤ q + 1) := by
    intro q hq hD
    obtain ⟨t, ht⟩ : s ∣ q + 1 := by
      rcases hD with hD | hD
      · exact dvd_trans (Dvd.intro_left 2 rfl) hD
      · exact hD.1
    have ht0 : t ≠ 2 * i + 1 := by
      rintro rfl
      rw [Nat.mul_comm] at ht; omega
    rcases Nat.lt_or_ge t (2 * i + 1) with c | c
    · have : s * t ≤ s * (2 * i) := Nat.mul_le_mul_left _ (by omega)
      have e : s * (2 * i) = 2 * i * s := by ring
      exact ⟨Or.inr ⟨⟨t, ht⟩, by omega⟩, Or.inl (by omega)⟩
    · have : s * (2 * i + 2) ≤ s * t := Nat.mul_le_mul_left _ (by omega)
      have e : s * (2 * i + 2) = (2 * i + 2) * s := by ring
      refine ⟨?_, Or.inr (by omega)⟩
      rcases hD with hD | ⟨-, hD⟩
      · exact Or.inl hD
      · have hlt : t < 2 * (i + 1) + 1 := by
          rw [ht, Nat.mul_comm] at hD
          exact lt_of_mul_lt_mul_right hD (Nat.zero_le _)
        have : t = 2 * (i + 1) := by omega
        refine Or.inl ⟨i + 1, ?_⟩
        rw [ht, this]; ring
  have dk : 2 * s ∣ (2 * i + 1) * s - 1 + 1 → False := by
    rw [Nat.sub_add_cancel (by omega)]
    rintro ⟨t, ht⟩
    have : (2 * i + 1) * s = (2 * t) * s := by rw [ht]; ring
    have := Nat.eq_of_mul_eq_mul_right hs this
    omega
  refine ⟨by simp [hN], by have := h.pm; omega, fun _ => ?_, fun _ hlt => ?_, fun h => by omega, ?_⟩
  · rw [show 2 * (i + 1) - 1 = 2 * i + 1 by omega]; exact hk
  · rw [hg, ite_eq_right (by omega), show 2 * (i + 1) = 2 * i + 2 by ring, hH (by omega)]
    omega
  · refine ⟨by simpa using h.rw.sz, fun q hq hD => ?_, fun q hq hD => ?_, fun q q' hqq hq hD hD' => ?_⟩
    · rw [hg]
      split
      · omega
      · rename_i c
        exact h.rw.nn q (by simpa using hq) (old q c hD).1
    · rw [hg]
      split
      · rename_i c; rw [c, Int.toNat_natCast]; exact ho
      · rename_i c
        exact h.rw.op q (by simpa using hq) (old q c hD).1
    · rw [hg, hg]
      have hq : q' < arg.size := by simpa using hq
      by_cases c : q = (2 * i + 1) * s - 1 <;> by_cases c' : q' = (2 * i + 1) * s - 1
      · rw [ite_eq_left c, ite_eq_left c']
      · rw [ite_eq_left c, ite_eq_right c']
        obtain ⟨o1, o2⟩ := old q' c' hD'
        have o2 : (2 * i + 2) * s ≤ q' + 1 := by omega
        have := h.rw.mo ((2 * i + 2) * s - 1) q' (by omega) hq (Or.inl ⟨i + 1, by rw [Nat.sub_add_cancel (by omega)]; ring⟩) o1
        rw [hH (by omega)] at this
        omega
      · rw [ite_eq_right c, ite_eq_left c']
        obtain ⟨o1, o2⟩ := old q c hD
        have o2 : q + 1 ≤ 2 * i * s := by omega
        have hi : 1 ≤ i := by
          rcases Nat.eq_zero_or_pos i with c | c
          · subst c; omega
          · exact c
        have := h.rw.mo q (2 * i * s - 1) (by omega) (by omega) o1 (Or.inl ⟨i, by rw [Nat.sub_add_cancel (by omega)]; ring⟩)
        rw [hL hi] at this
        omega
      · rw [ite_eq_right c, ite_eq_right c']
        exact h.rw.mo q q' hqq hq (old q c hD).1 (old q' c' hD').1

theorem fill_spec (a b arg : Array Int) (hn : 1 ≤ a.size) (hm : 1 ≤ b.size) (hC : Convex a.size (fn a)) (step : Int)
    (hs : 1 ≤ step) (hR : Rows a.size b.size (fn a) (fn b) arg (fun k => 2 * step.toNat ∣ k + 1)) (hB : arg.size < 2 ^ 40) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.fill_rows a b arg step
    ⦃⇓ r c => ⌜Rows a.size b.size (fn a) (fn b) r (fun k => step.toNat ∣ k + 1) ∧ r.size = arg.size ∧
      c ≤ t0 + 2 + 2 * arg.size + b.size⌝⦄ := by
  obtain ⟨s, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ step)
  simp only [Int.toNat_natCast] at hR ⊢
  mvcgen [cp.fill_rows, best_spec]
  case vc1.inv =>
    exact ⟨fun st c => ⌜∃ i p : Nat, st.2 = (((2 * i + 1) * s - 1 : Nat) : Int) ∧ FI a.size b.size arg.size (fn a) (fn b) s i p st.1 ∧
        c ≤ t0 + 1 + 2 * i + p⌝,
      fun st c => ⌜∃ i p : Nat, st.2 = (((2 * i + 1) * s - 1 : Nat) : Int) ∧ FI a.size b.size arg.size (fn a) (fn b) s i p st.1 ∧
        arg.size ≤ (2 * i + 1) * s - 1 ∧ c ≤ t0 + 2 + 2 * i + p⌝,
      fun st => (arg.size - st.2).toNat⟩
  case vc2.step.isTrue =>
    rename_i s0 h0 rows k0 st arg' k c hI hc
    obtain ⟨i, p, h1, h2, h3⟩ := hI
    have h1 : k = _ := h1
    have hc : ¬ k < (arg.size : Int) := by
      have : ¬ k < rows := by simpa using hc
      exact this
    exact ⟨i, p, h1, h2, by omega, by omega⟩
  case vc4.hk =>
    rename_i s0 h0 rows k0 st arg' k c hI hc lo hi
    obtain ⟨i, p, h1, h2, h3⟩ := hI
    have h1 : k = _ := h1
    have hs' : 1 ≤ s := by omega
    have hc : k < (arg.size : Int) := by
      have : k < rows := by simpa using hc
      exact this
    obtain ⟨f1, f2, LO, HI, f3, f4, f5, f6, f7, f8, f9, f10, f11⟩ := fill_args' (lo := lo) (hi := hi) hm hC hs' h2 h1 hc rfl rfl
    exact f1
  case vc5.hlo =>
    rename_i s0 h0 rows k0 st arg' k c hI hc lo hi
    obtain ⟨i, p, h1, h2, h3⟩ := hI
    have h1 : k = _ := h1
    have hs' : 1 ≤ s := by omega
    have hc : k < (arg.size : Int) := by
      have : k < rows := by simpa using hc
      exact this
    obtain ⟨f1, f2, LO, HI, f3, f4, f5, f6, f7, f8, f9, f10, f11⟩ := fill_args' (lo := lo) (hi := hi) hm hC hs' h2 h1 hc rfl rfl
    omega
  case vc6.hhi =>
    rename_i s0 h0 rows k0 st arg' k c hI hc lo hi
    obtain ⟨i, p, h1, h2, h3⟩ := hI
    have h1 : k = _ := h1
    have hs' : 1 ≤ s := by omega
    have hc : k < (arg.size : Int) := by
      have : k < rows := by simpa using hc
      exact this
    obtain ⟨f1, f2, LO, HI, f3, f4, f5, f6, f7, f8, f9, f10, f11⟩ := fill_args' (lo := lo) (hi := hi) hm hC hs' h2 h1 hc rfl rfl
    omega
  case vc7.hL =>
    rename_i s0 h0 rows k0 st arg' k c hI hc lo hi
    obtain ⟨i, p, h1, h2, h3⟩ := hI
    have h1 : k = _ := h1
    have hs' : 1 ≤ s := by omega
    have hc : k < (arg.size : Int) := by
      have : k < rows := by simpa using hc
      exact this
    obtain ⟨f1, f2, LO, HI, f3, f4, f5, f6, f7, f8, f9, f10, f11⟩ := fill_args' (lo := lo) (hi := hi) hm hC hs' h2 h1 hc rfl rfl
    rw [f3, Int.toNat_natCast]; exact f6
  case vc8.hH =>
    rename_i s0 h0 rows k0 st arg' k c hI hc lo hi
    obtain ⟨i, p, h1, h2, h3⟩ := hI
    have h1 : k = _ := h1
    have hs' : 1 ≤ s := by omega
    have hc : k < (arg.size : Int) := by
      have : k < rows := by simpa using hc
      exact this
    obtain ⟨f1, f2, LO, HI, f3, f4, f5, f6, f7, f8, f9, f10, f11⟩ := fill_args' (lo := lo) (hi := hi) hm hC hs' h2 h1 hc rfl rfl
    rw [f4, Int.toNat_natCast]; exact f7
  case vc9.step.isFalse.post.success =>
    rename_i s0 h0 rows k0 st arg' k c hI hc lo hi r arg2 k2 c2 hr
    obtain ⟨i, p, h1, h2, h3⟩ := hI
    have h1 : k = _ := h1
    have hs' : 1 ≤ s := by omega
    have hc : k < (arg.size : Int) := by
      have : k < rows := by simpa using hc
      exact this
    obtain ⟨f1, f2, LO, HI, f3, f4, f5, f6, f7, f8, f9, f10, f11⟩ := fill_args' (lo := lo) (hi := hi) hm hC hs' h2 h1 hc rfl rfl
    obtain ⟨r1, r2, r3, r4⟩ := hr
    obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ r)
    rw [f2, Int.toNat_natCast] at r3
    have hn' := fill_next hs' h2 (by omega) f5 f8 f9 f10 f11 (by omega) (by omega) r3
    have e : (2 * (i + 1) + 1) * s = (2 * i + 1) * s + 2 * s := by ring
    have e1 : 1 ≤ (2 * i + 1) * s := Nat.mul_pos (by omega) hs'
    have hk2 : k2 = k + 2 * (s : Int) := rfl
    refine ⟨⟨i + 1, p + (HI - LO), by show k2 = _; omega, ?_, by omega⟩, ?_⟩
    · show FI _ _ _ _ _ _ _ _ (set arg' k _)
      rw [h1]; exact hn'
    · show ((arg.size : Int) - k2).toNat < ((arg.size : Int) - k).toNat
      omega
  case vc10.pre =>
    rename_i s0 h0 rows k0
    have hs' : 1 ≤ s := by omega
    refine ⟨⟨0, 0, ?_, ⟨rfl, hm, by omega, by omega, fun _ => rfl, ?_⟩, by omega⟩, ?_⟩
    · show (s : Int) - 1 = _
      rw [show (2 * 0 + 1) * s = s by ring]; omega
    · refine rows_congr hR fun k hk hD => ?_
      rcases hD with hD | ⟨⟨t, ht⟩, hlt⟩
      · exact hD
      · exfalso
        have : t ≠ 0 := by rintro rfl; omega
        have : s * 1 ≤ s * t := Nat.mul_le_mul_left _ (by omega)
        omega
    · show ((arg.size : Int) - k0).toNat < 2 ^ 64
      have : k0 = (s : Int) - 1 := rfl
      omega
  case vc11.post.success =>
    rename_i s0 h0 rows k0 r arg' c hd
    obtain ⟨i, p, h1, h2, h3, h4⟩ := hd
    have hs' : 1 ≤ s := by omega
    have hpm := h2.pm
    refine ⟨rows_congr h2.rw fun k hk hD => Or.inr ⟨hD, ?_⟩, h2.sz, ?_⟩
    · have := h2.sz
      have hk : k < (r.1).size := hk
      omega
    · have hi : i ≤ arg.size := by
        rcases Nat.eq_zero_or_pos i with c | c
        · omega
        · have hl := h2.lt c
          have : (2 * i - 1) * 1 ≤ (2 * i - 1) * s := Nat.mul_le_mul_left _ hs'
          omega
      omega
  all_goals simp

/-- `c` is the min-plus convolution of `a` and `b`. -/
def IsConv (a b c : Array Int) : Prop := c.size + 1 = a.size + b.size ∧ ∀ k < c.size,
  (∃ i < a.size, ∃ j < b.size, i + j = k ∧ c[k]! = a[i]! + b[j]!) ∧
    ∀ i < a.size, ∀ j < b.size, i + j = k → c[k]! ≤ a[i]! + b[j]!

theorem min_plus_convolution_spec (a b : Array Int) (hn : 1 ≤ a.size) (hm : 1 ≤ b.size) (hS : a.size + b.size ≤ 2 ^ 30)
    (hC : ∀ i, i + 2 < a.size → a[i + 1]! - a[i]! ≤ a[i + 2]! - a[i + 1]!) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.min_plus_convolution a b
    ⦃⇓ r c => ⌜IsConv a b r ∧
      c ≤ t0 + 10 + 4 * (a.size + b.size) + (Nat.log2 (a.size + b.size) + 1) * (4 * (a.size + b.size))⌝⦄ := by
  obtain ⟨W, hW⟩ : ∃ W, W = a.size + b.size := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = Nat.log2 W + 1 := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, K = 3 + 2 * (W - 1) + b.size := ⟨_, rfl⟩
  rw [← hW, ← hL]
  have hrows : size a + size b - 1 = ((W - 1 : Nat) : Int) := by rw [size_nat (a := a) rfl, size_nat (a := b) rfl]; omega
  mvcgen [cp.min_plus_convolution, fill_spec]
  case vc1.inv =>
    exact ⟨fun st c => ⌜∃ h, st = ((2 ^ h : Nat) : Int) ∧ (h = 0 ∨ 2 ^ (h - 1) ≤ W - 1) ∧ c ≤ t0 + W + h⌝,
      fun st c => ⌜∃ h, st = ((2 ^ h : Nat) : Int) ∧ (h = 0 ∨ 2 ^ (h - 1) ≤ W - 1) ∧ W - 1 < 2 ^ h ∧ c ≤ t0 + 1 + W + h⌝,
      fun st => (2 * W + 1 - st).toNat⟩
  case vc5.inv =>
    exact ⟨fun st c => ⌜∃ h, st.2 = ((2 ^ h : Nat) : Int) ∧ Rows a.size b.size (fn a) (fn b) st.1 (fun k => 2 ^ h ∣ k + 1) ∧
        c + h * K ≤ t0 + 1 + W + L + L * K⌝,
      fun st c => ⌜Rows a.size b.size (fn a) (fn b) st.1 (fun _ => True) ∧ c ≤ t0 + 2 + W + L + L * K⌝,
      fun st => st.2.toNat⟩
  case inv1 =>
    rename_i s0 h0 n m rows arg0 r s1 h1 r2 arg s2 h2 c0
    exact ⇓⟨xs, c⟩ t => ⌜c.size = W - 1 ∧ (∀ k < xs.prefix.length, c[k]! = mv (fn a) (fn b) k (arg[k]!).toNat) ∧
      t ≤ t0 + 2 + W + L + L * K + (W - 1) + xs.prefix.length⌝
  case vc2.step.isTrue =>
    rename_i s0 h0 n m rows arg0 st c hI hc
    obtain ⟨h, h1, h2, h3⟩ := hI
    have hr : rows = ((W - 1 : Nat) : Int) := hrows
    have hc : ¬ st ≤ rows := by simpa using hc
    exact ⟨h, h1, h2, by omega, by omega⟩
  case vc3.step.isFalse =>
    rename_i s0 h0 n m rows arg0 st c hI hc st'
    obtain ⟨h, h1, h2, h3⟩ := hI
    have hr : rows = ((W - 1 : Nat) : Int) := hrows
    have hc : st ≤ rows := by simpa using hc
    have hb' : st' = st * 2 := rfl
    have hp := Nat.two_pow_pos h
    refine ⟨⟨h + 1, by rw [hb', h1, pow_succ]; push_cast; rfl, Or.inr (by simp only [Nat.add_sub_cancel]; omega), by omega⟩, ?_⟩
    show (2 * (W : Int) + 1 - st').toNat < (2 * (W : Int) + 1 - st).toNat
    omega
  case vc4.pre =>
    rename_i s0 h0 n m rows arg0
    have hr : rows = ((W - 1 : Nat) : Int) := hrows
    refine ⟨⟨0, by simp, Or.inl rfl, by omega⟩, ?_⟩
    show (2 * (W : Int) + 1 - 1).toNat < 2 ^ 64
    omega
  case vc6.step.isTrue =>
    rename_i s0 h0 n m rows arg0 r s1 h1 st arg step c hI hc
    obtain ⟨h, g1, g2, g3⟩ := hI
    have g1 : step = _ := g1
    have hc : ¬ 1 < step := by simpa using hc
    have hh : h = 0 := by
      by_contra hcon
      have : 2 ^ 1 ≤ 2 ^ h := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    subst hh
    exact ⟨rows_congr g2 (fun k _ _ => by simp), by simp at g3; omega⟩
  case vc10.hs =>
    rename_i s0 h0 n m rows arg0 r s1 h1 st arg step c hI hc step'
    have hc : 1 < step := by simpa using hc
    show 1 ≤ Cpp.div step 2
    unfold Cpp.div
    rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; omega
  case vc11.hR =>
    rename_i s0 h0 n m rows arg0 r s1 h1 st arg step c hI hc step'
    obtain ⟨h, g1, g2, g3⟩ := hI
    have g1 : step = _ := g1
    have hc : 1 < step := by simpa using hc
    obtain ⟨h, rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by
      rcases Nat.eq_zero_or_pos h with c | c
      · subst c; simp at g1; omega
      · omega⟩
    have hd : step' = ((2 ^ h : Nat) : Int) := by
      show Cpp.div step 2 = _
      rw [g1]; show ((2 ^ (h + 1) / 2 : Nat) : Int) = _
      rw [pow_succ, Nat.mul_div_cancel _ (by omega)]
    rw [hd, Int.toNat_natCast, ← pow_succ']
    exact g2
  case vc12.hB =>
    rename_i s0 h0 n m rows arg0 r s1 h1 st arg step c hI hc step'
    obtain ⟨h, g1, g2, g3⟩ := hI
    have : arg.size + 1 = _ := g2.sz
    omega
  case vc13.step.isFalse.post.success =>
    rename_i s0 h0 n m rows arg0 r s1 h1 st arg step c hI hc step' arg2 c2 hr
    obtain ⟨h, g1, g2, g3⟩ := hI
    have g1 : step = _ := g1
    have hc : 1 < step := by simpa using hc
    obtain ⟨h, rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by
      rcases Nat.eq_zero_or_pos h with c | c
      · subst c; simp at g1; omega
      · omega⟩
    have hp := Nat.two_pow_pos h
    have hd : step' = ((2 ^ h : Nat) : Int) := by
      show Cpp.div step 2 = _
      rw [g1]; show ((2 ^ (h + 1) / 2 : Nat) : Int) = _
      rw [pow_succ, Nat.mul_div_cancel _ (by omega)]
    obtain ⟨r1, r2, r3⟩ := hr
    rw [hd, Int.toNat_natCast] at r1
    have hsz : arg.size + 1 = _ := g2.sz
    rw [Nat.add_mul, Nat.one_mul] at g3
    refine ⟨⟨h, hd, r1, by omega⟩, ?_⟩
    show step'.toNat < step.toNat
    have : 2 ^ (h + 1) = 2 * 2 ^ h := pow_succ' ..
    omega
  case vc14.post.success.pre =>
    rename_i s0 h0 n m rows arg0 st c hd
    obtain ⟨h, h1, h2, h3, h4⟩ := hd
    have hr : rows = ((W - 1 : Nat) : Int) := hrows
    have hp := Nat.two_pow_pos h
    have hlog : h ≤ L := by
      rcases h2 with e | e
      · omega
      · have : W ≠ 0 := by omega
        have := (Nat.le_log2 this).mpr (by omega : 2 ^ (h - 1) ≤ W)
        omega
    have hb : 2 ^ h ≤ 2 * W := by
      rcases h2 with e | e
      · subst e; omega
      · rcases h with _ | h
        · omega
        · rw [Nat.add_sub_cancel] at e; rw [pow_succ']; omega
    have hsz : arg0.size = W - 1 := by
      show (Cpp.replicate rows 0).size = _
      rw [hr]; simp only [Cpp.replicate, Array.size_replicate, Int.toNat_natCast]
    have hno : ∀ k < arg0.size, 2 ^ h ∣ k + 1 → False := fun k hk hD => by
      have := Nat.le_of_dvd (by omega) hD; omega
    have hm' := Nat.mul_le_mul_right K hlog
    refine ⟨⟨h, h1, ⟨?_, fun k hk hD => (hno k hk hD).elim, fun k hk hD => (hno k hk hD).elim,
      fun k k' _ hk _ hD => (hno k' hk hD).elim⟩, by omega⟩, ?_⟩
    · show arg0.size + 1 = _
      omega
    · show st.toNat < 2 ^ 64
      omega
  case vc15.step =>
    rename_i s0 h0 n m rows arg0 r s1 h1 r2 arg s2 h2 c0 pref cur suff hr c t hI c'
    obtain ⟨h3, h4, h5⟩ := hI
    obtain ⟨g1, g2⟩ := h2
    have g1 : Rows a.size b.size (fn a) (fn b) arg (fun _ => True) := g1
    have hrw : rows = ((W - 1 : Nat) : Int) := hrows
    obtain ⟨rfl, hlt⟩ := range_at hr
    dsimp only at h3 h4 h5
    have hsz := g1.sz
    have hk : pref.length < arg.size := by omega
    have h6 := g1.nn _ hk trivial
    obtain ⟨⟨o1, o2, o3⟩, -⟩ := g1.op _ hk trivial
    have hg : ∀ q, c'[q]! = if q = pref.length then mv (fn a) (fn b) pref.length (arg[pref.length]!).toNat else c[q]! := by
      intro q
      show (set c (pref.length : Int) (get a ((pref.length : Int) - get arg (pref.length : Int)) + get b (get arg (pref.length : Int))))[q]! = _
      rw [rset (by omega), rget]
      have e : (pref.length : Int) - arg[pref.length]! = ((pref.length - (arg[pref.length]!).toNat : Nat) : Int) := by omega
      rw [e, rget, get_eq]; rfl
    refine ⟨?_, fun k hk => ?_, ?_⟩
    · show (set c _ _).size = _
      simp [h3]
    · simp only [List.length_append, List.length_singleton] at hk
      show c'[k]! = _
      rw [hg]
      split
      · rename_i e; rw [e]
      · exact h4 k (by omega)
    · simp only [List.length_append, List.length_singleton]; omega
  case vc16.post.success.post.success.pre =>
    rename_i s0 h0 n m rows arg0 r s1 h1 r2 arg s2 h2 c0
    obtain ⟨g1, g2⟩ := h2
    have hrw : rows = ((W - 1 : Nat) : Int) := hrows
    refine ⟨?_, fun k hk => absurd hk (by simp), by simp only [List.length_nil]; omega⟩
    show (Cpp.replicate rows 0).size = _
    rw [hrw]; simp only [Cpp.replicate, Array.size_replicate, Int.toNat_natCast]
  case vc17.post.success.post.success.post.success =>
    rename_i s0 h0 n m rows arg0 r s1 h1 r2 arg s2 h2 c0 c t hI
    obtain ⟨h3, h4, h5⟩ := hI
    obtain ⟨g1, g2⟩ := h2
    have g1 : Rows a.size b.size (fn a) (fn b) arg (fun _ => True) := g1
    have hrw : rows = ((W - 1 : Nat) : Int) := hrows
    have hl : (range 0 rows).length = W - 1 := by rw [range_length]; omega
    dsimp only at h3 h4 h5
    rw [hl] at h4 h5
    have hsz := g1.sz
    refine ⟨⟨by omega, fun k hk => ?_⟩, ?_⟩
    · obtain ⟨⟨o1, o2, o3⟩, o4⟩ := g1.op k (by omega) trivial
      rw [h4 k (by omega)]
      refine ⟨⟨k - (arg[k]!).toNat, by omega, (arg[k]!).toNat, o3, by omega, rfl⟩, fun i hi j hj hij => ?_⟩
      have := o4 j ⟨by omega, by omega, hj⟩
      refine le_trans this (le_of_eq ?_)
      unfold mv
      rw [show k - j = i by omega]; rfl
    · have hm' : L * (K + 1) ≤ L * (4 * W) := Nat.mul_le_mul_left _ (by omega)
      rw [Nat.mul_add, Nat.mul_one] at hm'
      omega
  all_goals simp

end Proofs.Cpp.MinPlusConvolution
