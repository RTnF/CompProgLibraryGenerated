import Proofs.Cpp.Gen.RectangleUnionArea
import Proofs.Math.RectMath
import Proofs.Cpp.MinimumArborescence
import Proofs.Cpp.SortUtil
import Proofs.Cpp.Kruskal
import Proofs.Cpp.DiscreteLog
import Proofs.Cpp.SegmentTree
import Proofs.Cpp.WeightedUnionFind

/-! # `rectangle_union_area` (library/geometry/rectangle_union_area.hpp)

For integer coordinates. `CV` is the state of the segment tree, and `cn` are the counts of its nodes after some events.
`rectangle_union_area_spec`: the result is the number of the unit cells in the rectangles, in `O(n log n)` steps. -/

open Std.Do Proofs.Cpp Proofs.Cpp.Gen Proofs.Math.Rect
open Proofs.Cpp.MinimumArborescence (rget rset rrep size_nat)
open Proofs.Cpp.EulerianTrail (range_at)
open Proofs.Cpp.WeightedUnionFind (triple_pre)

namespace Proofs.Cpp.RectangleUnionArea

/-- The elements of an array. -/
def fn (a : Array Int) : Nat → Int := fun i => a[i]!

theorem covered_spec (N : Nat) (cnt tot len : Array Int) (hs : cnt.size = 2 * N) (v : Int) (hv : 0 ≤ v) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.covered_length cnt tot len v
    ⦃⇓ r c => ⌜r = val N (fn cnt) (fn tot) (fn len) v.toNat ∧ c = t0 + 1⌝⦄ := by
  obtain ⟨V, rfl⟩ := Int.eq_ofNat_of_zero_le hv
  have h1 : 2 * (V : Int) = ((2 * V : Nat) : Int) := by push_cast; rfl
  have hz : size cnt = ((2 * N : Nat) : Int) := size_nat hs
  mvcgen [cp.covered_length]
  all_goals
    simp +zetaDelta only [h1, hz, rget, Int.toNat_natCast, decide_eq_true_eq, gt_iff_lt, ge_iff_le, Nat.cast_le] at *
    refine ⟨?_, by omega⟩
    unfold val fn
  case vc1.isTrue => rw [ite_eq_left (by assumption)]
  case vc2.isFalse.isTrue => rw [ite_eq_right (by assumption), ite_eq_left (by omega)]
  case vc3.isFalse.isFalse => rw [ite_eq_right (by assumption), ite_eq_right (by omega), show ((2 * V : Nat) : Int) + 1 = ((2 * V + 1 : Nat) : Int) from rfl, rget]

theorem put_spec (N : Nat) (cnt tot len : Array Int) (hs : cnt.size = 2 * N) (v d : Int) (hv : 0 ≤ v) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.put_interval cnt tot len v d
    ⦃⇓ r c => ⌜r = (set cnt v (get cnt v + d), set len v
        (val N (fn (set cnt v (get cnt v + d))) (fn tot) (fn len) v.toNat)) ∧ c = t0 + 2⌝⦄ := by
  have hC := covered_spec N (set cnt v (get cnt v + d)) tot len (by simpa using hs) v hv
  mvcgen [cp.put_interval, hC]
  case vc1.post.success =>
    rename_i s0 h0 c1 r l1 s2 h
    refine ⟨?_, by omega⟩
    show (c1, set len v r) = _
    rw [h.1]

theorem put_if_spec (N : Nat) (cnt tot len : Array Int) (hs : cnt.size = 2 * N) (p : Bool) (v d : Int)
    (hv : p = true → 0 ≤ v) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.put_interval_if cnt tot len p v d
    ⦃⇓ r c => ⌜r = (if p = true then (set cnt v (get cnt v + d), set len v
        (val N (fn (set cnt v (get cnt v + d))) (fn tot) (fn len) v.toNat)) else (cnt, len)) ∧ c ≤ t0 + 3⌝⦄ := by
  have hP := put_spec N cnt tot len hs v d
  mvcgen [cp.put_interval_if, hP]
  case vc1.hv => exact hv (by assumption)
  case vc2.isTrue.post.success =>
    rename_i s h0 jp hp r c1 l1 s2 h
    rw [ite_eq_left hp]
    exact ⟨h.1, by omega⟩
  case vc3.isFalse =>
    rename_i s h0 jp hp
    rw [ite_eq_right hp]
    exact ⟨rfl, by omega⟩

/-- The state of the tree: the counts are `f`, and the lengths are right except at `E`. -/
structure CV (N : Nat) (tot : Nat → Int) (E : Nat → Prop) (f : Nat → Int) (cnt len : Array Int) : Prop where
  sc : cnt.size = 2 * N
  sl : len.size = 2 * N
  cf : ∀ v < 2 * N, cnt[v]! = f v
  gd : Good N tot E (fn cnt) (fn len)

variable {N : Nat} {tot : Nat → Int} {E : Nat → Prop} {f : Nat → Int} {cnt len : Array Int}

theorem cv_fix (h : CV N tot E f cnt len) {v : Nat} (hv : 1 ≤ v) (hvN : v < 2 * N) :
    CV N tot (fun u => (E u ∧ u ≠ v) ∨ u = v / 2) f cnt (set len (v : Int) (val N (fn cnt) tot (fn len) v)) := by
  have hl : v < len.size := by rw [h.sl]; exact hvN
  refine ⟨h.sc, by simp [h.sl], h.cf, good_fix h.gd hv ?_ ?_⟩
  · show (set len (v : Int) _)[v]! = _
    rw [rset hl, ite_eq_left rfl]
  · intro u hu _
    show (set len (v : Int) _)[u]! = len[u]!
    rw [rset hl, ite_eq_right hu]

theorem cv_put (h : CV N tot E f cnt len) {v : Nat} (hv : 1 ≤ v) (hvN : v < 2 * N) (d : Int) :
    CV N tot (fun u => ((E u ∨ u = v) ∧ u ≠ v) ∨ u = v / 2) (fun u => f u + d * if u = v then 1 else 0)
      (set cnt (v : Int) (get cnt v + d)) (set len (v : Int)
        (val N (fn (set cnt (v : Int) (get cnt v + d))) tot (fn len) v)) := by
  have hl : v < cnt.size := by rw [h.sc]; exact hvN
  refine cv_fix ⟨by simp [h.sc], h.sl, ?_, good_put h.gd ?_⟩ hv hvN
  · intro u hu
    rw [rset hl]
    split
    · rename_i c; rw [c, rget, h.cf v hvN]; ring
    · rw [h.cf u hu]; ring
  · intro u hu _
    show (set cnt (v : Int) _)[u]! = cnt[u]!
    rw [rset hl, ite_eq_right hu]

theorem cv_congr {E' : Nat → Prop} {f' : Nat → Int} (h : CV N tot E f cnt len) (hE : ∀ v, E v → E' v)
    (hf : ∀ v, f v = f' v) : CV N tot E' f' cnt len :=
  ⟨h.sc, h.sl, fun v hv => (h.cf v hv).trans (hf v), good_mono h.gd hE⟩

theorem cv_put_if (h : CV N tot E f cnt len) (p : Bool) (v : Nat) (d : Int)
    (hv : p = true → 1 ≤ v ∧ v < 2 * N ∧ E (v / 2)) {r : Array Int × Array Int}
    (hr : r = if p = true then (set cnt (v : Int) (get cnt v + d), set len (v : Int)
        (val N (fn (set cnt (v : Int) (get cnt v + d))) tot (fn len) v)) else (cnt, len)) :
    CV N tot E (fun u => f u + d * if p = true ∧ u = v then 1 else 0) r.1 r.2 := by
  by_cases c : p = true
  · rw [ite_eq_left c] at hr
    subst hr
    obtain ⟨h1, h2, h3⟩ := hv c
    refine cv_congr (cv_put h h1 h2 d) ?_ (fun u => by simp [c])
    rintro u (⟨h4 | h4, h5⟩ | h4)
    · exact h4
    · exact absurd h4 h5
    · rw [h4]; exact h3
  · rw [ite_eq_right c] at hr
    subst hr
    exact cv_congr h (fun _ => id) (fun u => by simp [c])

theorem level_spec (tot : Array Int) (h : CV N (fn tot) E f cnt len) (s t : Nat) (d : Int) (hs : 2 ≤ s ∧ s < 2 * N)
    (ht : 2 ≤ t ∧ t < 2 * N) (hE : E (s / 2) ∧ E (t / 2)) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.cover_level cnt tot len (s : Int) (t : Int) d
    ⦃⇓ r c => ⌜CV N (fn tot) (fun u => (E u ∧ u ≠ s / 2 ∧ u ≠ t / 2) ∨ u = s / 2 / 2 ∨ u = t / 2 / 2)
      (fun u => f u + d * pm s t u) r.1 r.2 ∧ c ≤ t0 + 9⌝⦄ := by
  have e1 : Cpp.div (s : Int) 2 = ((s / 2 : Nat) : Int) := rfl
  have e2 : Cpp.div (t : Int) 2 = ((t / 2 : Nat) : Int) := rfl
  have e3 : Cpp.mod (s : Int) 2 = ((s % 2 : Nat) : Int) := rfl
  have e4 : Cpp.mod (t : Int) 2 = ((t % 2 : Nat) : Int) := rfl
  have e5 : (s : Int) + 1 = ((s + 1 : Nat) : Int) := by push_cast; rfl
  have e6 : (t : Int) - 1 = ((t - 1 : Nat) : Int) := by omega
  have b1 : ∀ b : Nat, (decide (Cpp.div (s : Int) 2 ≠ Cpp.div (t : Int) 2) && decide (Cpp.mod (s : Int) 2 = 0)) = true ↔
      s / 2 ≠ t / 2 ∧ s % 2 = 0 := by
    intro b; rw [e1, e2, e3, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]; omega
  have b2 : ∀ b : Nat, (decide (Cpp.div (s : Int) 2 ≠ Cpp.div (t : Int) 2) && decide (Cpp.mod (t : Int) 2 = 1)) = true ↔
      s / 2 ≠ t / 2 ∧ t % 2 = 1 := by
    intro b; rw [e1, e2, e4, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]; omega
  have b1 := b1 0
  have b2 := b2 0
  -- the two nodes that are put
  have P1 : ∀ r : Array Int × Array Int, (r = if (decide (Cpp.div (s : Int) 2 ≠ Cpp.div (t : Int) 2) && decide (Cpp.mod (s : Int) 2 = 0)) = true then
      (set cnt ((s : Int) + 1) (get cnt ((s : Int) + 1) + d), set len ((s : Int) + 1)
        (val N (fn (set cnt ((s : Int) + 1) (get cnt ((s : Int) + 1) + d))) (fn tot) (fn len) ((s : Int) + 1).toNat)) else (cnt, len)) →
      CV N (fn tot) E (fun u => f u + d * if (s / 2 ≠ t / 2 ∧ s % 2 = 0) ∧ u = s + 1 then 1 else 0) r.1 r.2 := by
    intro r hr
    rw [e5, Int.toNat_natCast] at hr
    have := cv_put_if h _ (s + 1) d (fun c => ⟨by omega, by have := b1.mp c; omega, by
      rw [show (s + 1) / 2 = s / 2 by have := b1.mp c; omega]; exact hE.1⟩) hr
    simpa only [b1] using this
  have P2 : ∀ (q r : Array Int × Array Int), CV N (fn tot) E (fun u => f u + d * if (s / 2 ≠ t / 2 ∧ s % 2 = 0) ∧ u = s + 1 then 1 else 0) q.1 q.2 →
      (r = if (decide (Cpp.div (s : Int) 2 ≠ Cpp.div (t : Int) 2) && decide (Cpp.mod (t : Int) 2 = 1)) = true then
      (set q.1 ((t : Int) - 1) (get q.1 ((t : Int) - 1) + d), set q.2 ((t : Int) - 1)
        (val N (fn (set q.1 ((t : Int) - 1) (get q.1 ((t : Int) - 1) + d))) (fn tot) (fn q.2) ((t : Int) - 1).toNat)) else (q.1, q.2)) →
      CV N (fn tot) E (fun u => f u + d * pm s t u) r.1 r.2 := by
    intro q r hq hr
    rw [e6, Int.toNat_natCast] at hr
    have := cv_put_if hq _ (t - 1) d (fun c => ⟨by omega, by omega, by
      rw [show (t - 1) / 2 = t / 2 by have := b2.mp c; omega]; exact hE.2⟩) hr
    refine cv_congr this (fun _ => id) (fun u => ?_)
    simp only [b2, pm, and_assoc]
    ring
  -- the two last values
  have fin : ∀ {E1 : Nat → Prop} {f1 : Nat → Int} {cnt1 len1 : Array Int}, CV N (fn tot) E1 f1 cnt1 len1 →
      (∀ u, E1 u → E u) → (∀ u, f1 u = f u + d * pm s t u) →
      ∀ l2, l2 = set len1 ((s / 2 : Nat) : Int) (val N (fn cnt1) (fn tot) (fn len1) (s / 2)) →
      CV N (fn tot) (fun u => (E u ∧ u ≠ s / 2 ∧ u ≠ t / 2) ∨ u = s / 2 / 2 ∨ u = t / 2 / 2)
        (fun u => f u + d * pm s t u) cnt1
        (set l2 ((t / 2 : Nat) : Int) (val N (fn cnt1) (fn tot) (fn l2) (t / 2))) := by
    intro E1 f1 cnt1 len1 hC hE1 hf1 l2 hl2
    subst hl2
    refine cv_congr (cv_fix (cv_fix hC (v := s / 2) (by omega) (by omega)) (v := t / 2) (by omega) (by omega)) ?_ hf1
    rintro u (⟨⟨h1, h2⟩ | h1, h3⟩ | h1)
    · exact Or.inl ⟨hE1 u h1, h2, h3⟩
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr h1)
  have hC := fun c l => covered_spec N c tot l
  have hP := fun c l => put_if_spec N c tot l
  mvcgen [cp.cover_level, hC, hP]
  case vc1.hs => exact h.sc
  case vc2.hv => intro _; omega
  case vc3.hs =>
    rename_i s0 h0 q c1 l1 s1 hq
    exact (P1 q hq.1).sc
  case vc4.hv => intro _; omega
  case vc5.hs =>
    rename_i s0 h0 q c1 l1 s1 hq r c2 l2 s2 hr
    exact (P2 q r (P1 q hq.1) hr.1).sc
  case vc6.hv => rw [e1]; omega
  case vc7.hs =>
    rename_i s0 h0 q c1 l1 s1 hq r c2 l2 s2 hr x l3 s3 hx
    exact (P2 q r (P1 q hq.1) hr.1).sc
  case vc8.hv => rw [e2]; omega
  case vc9.post.success.post.success.post.success.post.success =>
    rename_i s0 h0 q c1 l1 s1 hq r c2 l2 s2 hr x l3 s3 hx y l4 s4 hy
    refine ⟨?_, by omega⟩
    have hx1 := hx.1
    have hy1 := hy.1
    rw [e1, Int.toNat_natCast] at hx1
    rw [e2, Int.toNat_natCast] at hy1
    have := fin (P2 q r (P1 q hq.1) hr.1) (fun _ => id) (fun _ => rfl) l3 (by
      show set l2 (Cpp.div (s : Int) 2) x = _
      rw [hx1]; rfl)
    show CV N (fn tot) _ _ r.1 (set l3 (Cpp.div (t : Int) 2) y)
    rw [hy1]
    exact this

/-- The state after the first `k` levels. -/
def LV (N H : Nat) (tot : Nat → Int) (f : Nat → Int) (S T : Nat) (d : Int) (k : Nat) (cnt len : Array Int) (s t : Int) : Prop :=
  k ≤ H ∧ s = ((S / 2 ^ k : Nat) : Int) ∧ t = ((T / 2 ^ k : Nat) : Int) ∧
    CV N tot (fun u => ∃ i, k < i ∧ (u = S / 2 ^ i ∨ u = T / 2 ^ i)) (fun u => f u + d * mult S T k u) cnt len

theorem step_spec (tot : Array Int) {H S T : Nat} (hN : N = 2 ^ H) (hS : N ≤ S ∧ S < 2 * N) (hT : N ≤ T ∧ T < 2 * N)
    (cnt len : Array Int) (s t d : Int) (c0 t0 : Nat) :
    ⦃fun c => ⌜c = t0 ∧ ∃ k, LV N H (fn tot) f S T d k cnt len s t ∧ 1 < s ∧ t0 ≤ c0 + 10 * k⌝⦄ cp.cover_level cnt tot len s t d
    ⦃⇓ r c => ⌜∃ k, LV N H (fn tot) f S T d k r.1 r.2 (Cpp.div s 2) (Cpp.div t 2) ∧ c + 1 ≤ c0 + 10 * k⌝⦄ := by
  apply triple_pre
  rintro ⟨k, ⟨hk, rfl, rfl, hC⟩, hs, hc⟩
  have hp := Nat.two_pow_pos k
  have top : ∀ q, N ≤ q ∧ q < 2 * N → q / 2 ^ H = 1 := fun q hq =>
    Nat.div_eq_of_lt_le (by omega) (by omega)
  have hkH : k < H := by
    by_contra hcon
    have : k = H := by omega
    rw [this, top S hS] at hs
    simp at hs
  have hr : ∀ q, N ≤ q ∧ q < 2 * N → 2 ≤ q / 2 ^ k ∧ q / 2 ^ k < 2 * N := fun q hq =>
    ⟨(Nat.le_div_iff_mul_le hp).mpr (by
      have : 2 ^ (k + 1) ≤ 2 ^ H := Nat.pow_le_pow_right (by omega) hkH
      rw [pow_succ'] at this; omega), lt_of_le_of_lt (Nat.div_le_self _ _) hq.2⟩
  have hd : ∀ q i, q / 2 ^ i / 2 = q / 2 ^ (i + 1) := fun q i => by rw [pow_succ, Nat.div_div_eq_div_mul]
  have hL := level_spec tot hC (S / 2 ^ k) (T / 2 ^ k) d (hr S hS) (hr T hT)
    ⟨⟨k + 1, by omega, Or.inl (hd S k)⟩, ⟨k + 1, by omega, Or.inr (hd T k)⟩⟩ t0
  obtain ⟨r, c, hrun, hC', hc'⟩ := run_of_triple hL
  refine triple_of_run r c hrun ⟨k + 1, ⟨by omega, ?_, ?_, ?_⟩, by omega⟩
  · rw [← hd]; rfl
  · rw [← hd]; rfl
  refine cv_congr hC' ?_ (fun v => ?_)
  · rintro v (⟨⟨i, hi, h1⟩, h2, h3⟩ | h1 | h1)
    · refine ⟨i, ?_, h1⟩
      rcases Nat.lt_or_ge (k + 1) i with c | c
      · exact c
      · exfalso
        have : i = k + 1 := by omega
        subst this
        rw [hd] at h2 h3
        rcases h1 with h1 | h1
        · exact h2 h1
        · exact h3 h1
    · exact ⟨k + 1 + 1, by omega, Or.inl (by rw [h1, hd, hd])⟩
    · exact ⟨k + 1 + 1, by omega, Or.inr (by rw [h1, hd, hd])⟩
  · simp only [mult, Finset.sum_range_succ]; ring

theorem leaves_spec (tot : Array Int) {H : Nat} (hN : N = 2 ^ H) (h : CV N (fn tot) (fun _ => False) f cnt len) (S T : Nat) (d : Int)
    (hS : N ≤ S ∧ S < 2 * N) (hT : N ≤ T ∧ T < 2 * N) (hH : H < 60) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.cover_leaves cnt tot len (S : Int) (T : Int) d
    ⦃⇓ r c => ⌜CV N (fn tot) (fun _ => False) (fun u => f u + d * mult S T H u) r.1 r.2 ∧ c ≤ t0 + 2 + 10 * H⌝⦄ := by
  have hL := fun (c l : Array Int) (s t : Int) => step_spec (f := f) tot hN hS hT c l s t d (t0 + 2)
  mvcgen [cp.cover_leaves, hL]
  case vc1.inv =>
    exact ⟨fun b c => ⌜∃ k, LV N H (fn tot) f S T d k b.1 b.2.1 b.2.2.1 b.2.2.2 ∧ c + 1 ≤ t0 + 2 + 10 * k⌝,
      fun b c => ⌜∃ k, LV N H (fn tot) f S T d k b.1 b.2.1 b.2.2.1 b.2.2.2 ∧ c ≤ t0 + 2 + 10 * k ∧ ¬ 1 < b.2.2.1⌝,
      fun b => b.2.2.1.toNat⟩
  case vc2.step.isTrue =>
    rename_i s0 h0 s1 t1 b c1 p1 l1 p2 s2 t2 c hI hc
    obtain ⟨k, hL, hk⟩ : ∃ k, LV N H (fn tot) f S T d k c1 l1 s2 t2 ∧ c + 1 ≤ t0 + 2 + 10 * k := hI
    exact ⟨k, hL, hk, fun h => by rw [decide_eq_true h] at hc; exact absurd hc (by decide)⟩
  case vc3.step.isFalse.pre =>
    rename_i s0 h0 s1 t1 b c1 p1 l1 p2 s2 t2 c hI hc
    obtain ⟨k, hL, hk⟩ : ∃ k, LV N H (fn tot) f S T d k c1 l1 s2 t2 ∧ c + 1 ≤ t0 + 2 + 10 * k := hI
    exact ⟨trivial, k, hL, by simpa using hc, hk⟩
  case vc4.step.isFalse.post.success =>
    rename_i s0 h0 s1 t1 b c1 p1 l1 p2 s2 t2 c hI hc r c3 l3 s3 t3 c' h
    obtain ⟨k, hL, hk⟩ := h
    refine ⟨⟨k, hL, hk⟩, ?_⟩
    have h1 : 1 < s2 := by simpa using hc
    show (Cpp.div s2 2).toNat < s2.toNat
    unfold Cpp.div
    rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]
    omega
  case vc5.pre =>
    rename_i s0 h0 s1 t1
    refine ⟨⟨0, ⟨by omega, by simp [s1], by simp [t1], cv_congr h (fun _ h => h.elim) (fun v => by simp [mult])⟩, by omega⟩, ?_⟩
    have hq : 2 ^ H ≤ 2 ^ 60 := Nat.pow_le_pow_right (by omega) hH.le
    show (S : Int).toNat < 2 ^ 64
    rw [Int.toNat_natCast]
    omega
  case vc6.post.success =>
    rename_i s0 h0 s1 t1 r c1 p1 l1 c hd
    obtain ⟨k, ⟨hk, hs, ht, hC⟩, hc, h1⟩ : ∃ k, LV N H (fn tot) f S T d k c1 l1 _ _ ∧ c ≤ t0 + 2 + 10 * k ∧ ¬ 1 < _ := hd
    have hkH : k = H := by
      by_contra hcon
      refine h1 ?_
      rw [hs]
      have : 2 ≤ S / 2 ^ k := (Nat.le_div_iff_mul_le (Nat.two_pow_pos k)).mpr (by
        have : 2 ^ (k + 1) ≤ 2 ^ H := Nat.pow_le_pow_right (by omega) (by omega)
        rw [pow_succ'] at this; omega)
      omega
    subst hkH
    refine ⟨⟨hC.sc, hC.sl, hC.cf, fun v h1 h2 _ => hC.gd v h1 h2 ?_⟩, hc⟩
    rintro ⟨i, hi, h3⟩
    have hp : 2 * 2 ^ k ≤ 2 ^ i := by rw [← pow_succ']; exact Nat.pow_le_pow_right (by omega) hi
    have e1 : S / 2 ^ i = 0 := Nat.div_eq_of_lt (by omega)
    have e2 : T / 2 ^ i = 0 := Nat.div_eq_of_lt (by omega)
    omega

/-- The total lengths. -/
theorem lengths_spec (ys : Array Int) (hm : ys.size < 2 ^ 40) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.interval_lengths ys
    ⦃⇓ r c => ⌜∃ H, r.size = 2 * 2 ^ H ∧ ys.size < 2 ^ H ∧ H ≤ Nat.log2 ys.size + 1 ∧ H < 60 ∧
      (∀ v, 1 ≤ v → v < 2 ^ H → fn r v = fn r (2 * v) + fn r (2 * v + 1)) ∧
      (∀ k, k < 2 ^ H → fn r (2 ^ H + k) = if 1 ≤ k ∧ k < ys.size then fn ys k - fn ys (k - 1) else 0) ∧
      c ≤ t0 + 10 * ys.size + 20⌝⦄ := by
  have hz : size ys = (ys.size : Int) := rfl
  mvcgen [cp.interval_lengths]
  case vc1.inv =>
    exact ⟨fun b c => ⌜∃ h, b = ((2 ^ h : Nat) : Int) ∧ (h = 0 ∨ 2 ^ (h - 1) ≤ ys.size) ∧ c ≤ t0 + 1 + h⌝,
      fun b c => ⌜∃ h, b = ((2 ^ h : Nat) : Int) ∧ (h = 0 ∨ 2 ^ (h - 1) ≤ ys.size) ∧ ys.size < 2 ^ h ∧ c ≤ t0 + 2 + h⌝,
      fun b => (2 * ys.size + 1 - b).toNat⟩
  case inv1 =>
    rename_i s0 h0 m sz t1 c h tt
    exact ⇓⟨xs, a⟩ c => ⌜∃ H, sz = ((2 ^ H : Nat) : Int) ∧ (H = 0 ∨ 2 ^ (H - 1) ≤ ys.size) ∧ ys.size < 2 ^ H ∧
      c ≤ t0 + 2 + H + 2 * 2 ^ H + xs.prefix.length ∧ a.size = 2 * 2 ^ H ∧
      ∀ k, k < 2 ^ H → a[2 ^ H + k]! = if 1 ≤ k ∧ k ≤ xs.prefix.length then fn ys k - fn ys (k - 1) else 0⌝
  case inv2 =>
    rename_i s0 h0 m sz t1 c h tt a0 c0 h0'
    exact ⇓⟨xs, a⟩ c => ⌜∃ H, sz = ((2 ^ H : Nat) : Int) ∧ (H = 0 ∨ 2 ^ (H - 1) ≤ ys.size) ∧ ys.size < 2 ^ H ∧
      c ≤ t0 + 2 + H + 2 * 2 ^ H + (ys.size - 1) + xs.prefix.length ∧ a.size = 2 * 2 ^ H ∧
      (∀ k, k < 2 ^ H → a[2 ^ H + k]! = if 1 ≤ k ∧ k < ys.size then fn ys k - fn ys (k - 1) else 0) ∧
      ∀ v, 2 ^ H - xs.prefix.length ≤ v → 1 ≤ v → v < 2 ^ H → a[v]! = a[2 * v]! + a[2 * v + 1]!⌝
  case vc2.step.isTrue =>
    rename_i s0 h0 m b c hI hc
    obtain ⟨h, h1, h2, h3⟩ := hI
    have hc : ¬ b ≤ m := by simpa using hc
    have : m = (ys.size : Int) := rfl
    exact ⟨h, h1, h2, by omega, by omega⟩
  case vc3.step.isFalse =>
    rename_i s0 h0 m b c hI hc b'
    obtain ⟨h, h1, h2, h3⟩ := hI
    have hc : b ≤ m := by simpa using hc
    have hm' : m = (ys.size : Int) := rfl
    have hb' : b' = b * 2 := rfl
    refine ⟨⟨h + 1, by rw [hb', h1, pow_succ]; push_cast; rfl, Or.inr (by simp only [Nat.add_sub_cancel]; omega), by omega⟩, ?_⟩
    have := Nat.two_pow_pos h
    show (2 * ys.size + 1 - b').toNat < (2 * ys.size + 1 - b).toNat
    omega
  case vc4.pre =>
    rename_i s0 h0 m
    refine ⟨⟨0, by simp, Or.inl rfl, by omega⟩, ?_⟩
    show (2 * (ys.size : Int) + 1 - 1).toNat < 2 ^ 64
    omega
  case vc5.step =>
    rename_i s0 h0 m sz t1 c0 h tt pref cur suff hr a c hI a'
    obtain ⟨H, h1, h2, h3, h4, h5, h6⟩ := hI
    obtain ⟨rfl, hlt⟩ := range_at hr
    have hlt : pref.length < ((ys.size : Int) - 1).toNat := hlt
    refine ⟨H, h1, h2, h3, ?_, ?_, ?_⟩
    · simp only [List.length_append, List.length_singleton]; dsimp only at h4; omega
    · show (set a _ _).size = _
      simp [h5]
    · intro k hk
      dsimp only at h6
      simp only [List.length_append, List.length_singleton]
      have e1 : sz + 1 + (pref.length : Int) = ((2 ^ H + (pref.length + 1) : Nat) : Int) := by rw [h1]; push_cast; ring
      have e2 : (pref.length : Int) + 1 = ((pref.length + 1 : Nat) : Int) := rfl
      show (set a (sz + 1 + (pref.length : Int)) (get ys ((pref.length : Int) + 1) - get ys (pref.length : Int)))[2 ^ H + k]! = _
      rw [e1, e2, rget, rget, rset (by rw [h5]; omega), h6 k hk]
      by_cases c1 : k = pref.length + 1
      · subst c1
        rw [ite_eq_left rfl, ite_eq_left ⟨by omega, le_refl _⟩]
        rfl
      · rw [ite_eq_right (by omega)]
        have : (1 ≤ k ∧ k ≤ pref.length) ↔ (1 ≤ k ∧ k ≤ pref.length + 1) := by omega
        simp only [this]
  case vc6.post.success.pre =>
    rename_i s0 h0 m sz t1 c0 h tt
    obtain ⟨H, h1, h2, h3, h4⟩ := h
    have e : t1 = ((2 * 2 ^ H : Nat) : Int) := by show 2 * sz = _; rw [h1]; push_cast; rfl
    refine ⟨H, h1, h2, h3, ?_, ?_, ?_⟩
    · simp only [List.length_nil]; omega
    · show (Cpp.replicate t1 0).size = _
      rw [e]; simp only [Cpp.replicate, Array.size_replicate, Int.toNat_natCast]
    · intro k hk
      show (Cpp.replicate t1 0)[2 ^ H + k]! = _
      rw [e, rrep (by omega), ite_eq_right (by simp only [List.length_nil]; omega)]
  case vc7.step =>
    rename_i s0 h0 m sz t1 c0 h tt a0 c1 hh pref cur suff hr a c hI a'
    obtain ⟨H, h1, h2, h3, h4, h5, h6, h7⟩ := hI
    obtain ⟨hcur, hlt⟩ := Proofs.Cpp.SegmentTree.rangeDown_cursor hr
    have hpp : pref.length + 1 < 2 ^ H := by omega
    obtain ⟨V, hV⟩ : ∃ V : Nat, V + pref.length + 1 = 2 ^ H := ⟨2 ^ H - 1 - pref.length, by omega⟩
    have hcur : cur = (V : Int) := by omega
    have e1 : 2 * cur = ((2 * V : Nat) : Int) := by rw [hcur]; push_cast; rfl
    have e2 : ((2 * V : Nat) : Int) + 1 = ((2 * V + 1 : Nat) : Int) := rfl
    have hg : ∀ u, a'[u]! = if u = V then a[2 * V]! + a[2 * V + 1]! else a[u]! := by
      intro u
      show (set a cur (get a (2 * cur) + get a (2 * cur + 1)))[u]! = _
      rw [e1, e2, rget, rget, hcur, rset (by rw [h5]; omega)]
    refine ⟨H, h1, h2, h3, ?_, ?_, ?_, ?_⟩
    · simp only [List.length_append, List.length_singleton]; dsimp only at h4; omega
    · show (set a _ _).size = _
      simp [h5]
    · intro k hk
      show a'[2 ^ H + k]! = _
      rw [hg, ite_eq_right (by omega)]; exact h6 k hk
    · intro v hv hv1 hv2
      simp only [List.length_append, List.length_singleton] at hv
      show a'[v]! = a'[2 * v]! + a'[2 * v + 1]!
      rw [hg, hg, hg, ite_eq_right (by omega : ¬ 2 * v = V), ite_eq_right (by omega : ¬ 2 * v + 1 = V)]
      split
      · rename_i c; rw [c]
      · exact h7 v (by dsimp only; omega) hv1 hv2
  case vc8.post.success.post.success.pre =>
    rename_i s0 h0 m sz t1 c0 h tt a0 c1 hh
    obtain ⟨H, h1, h2, h3, h4, h5, h6⟩ := hh
    have hl : (range 0 (m - 1)).length = ys.size - 1 := by
      have : m = (ys.size : Int) := rfl
      rw [range_length]; omega
    dsimp only at h4 h6
    rw [hl] at h4 h6
    refine ⟨H, h1, h2, h3, by simpa using h4, h5, fun k hk => ?_, fun v hv => ?_⟩
    · rw [h6 k hk]
      have : (1 ≤ k ∧ k ≤ ys.size - 1) ↔ (1 ≤ k ∧ k < ys.size) := by omega
      simp only [this]
    · simp only [List.length_nil] at hv; omega
  case vc9.post.success.post.success.post.success =>
    rename_i s0 h0 m sz t1 c0 h tt a0 c1 hh a c hI
    obtain ⟨H, h1, h2, h3, h4, h5, h6, h7⟩ := hI
    have hl : (rangeDown 1 (sz - 1)).length = 2 ^ H - 1 := by simp [rangeDown]; omega
    dsimp only at h4 h7
    rw [hl] at h4 h7
    have hlog : H ≤ Nat.log2 ys.size + 1 := by
      rcases h2 with h | h
      · omega
      · have : ys.size ≠ 0 := by have := Nat.two_pow_pos (H - 1); omega
        have := (Nat.le_log2 this).mpr h
        omega
    have hH : H < 42 := by
      rcases h2 with h | h
      · omega
      · by_contra hc
        have : 2 ^ 41 ≤ 2 ^ (H - 1) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
    refine ⟨H, h5, h3, hlog, by omega, fun v hv1 hv2 => h7 v (by omega) hv1 hv2, h6, ?_⟩
    have h8 : H ≤ ys.size + 1 := by
      rcases h2 with h | h
      · omega
      · have := Nat.lt_two_pow_self (n := H - 1); omega
    have h9 : 2 ^ H ≤ 2 * ys.size + 1 := by
      rcases h2 with h | h
      · subst h; omega
      · rcases H with _ | H
        · omega
        · rw [Nat.add_sub_cancel] at h; rw [pow_succ']; omega
    omega
  all_goals simp

/-! ## The sweep -/

theorem triple_all {α ι : Type} {x : M α} {t0 : Nat} {P : ι → Prop} {Q : ι → α → Nat → Prop}
    (h : ∀ i, P i → ⦃fun c => ⌜c = t0⌝⦄ x ⦃⇓ r c => ⌜Q i r c⌝⦄) :
    ⦃fun c => ⌜c = t0 ∧ ∃ i, P i⌝⦄ x ⦃⇓ r c => ⌜∀ i, P i → Q i r c⌝⦄ := by
  apply triple_pre
  rintro ⟨i, hi⟩
  obtain ⟨r, c, hr, -⟩ := run_of_triple (h i hi)
  refine triple_of_run r c hr ?_
  intro j hj
  obtain ⟨r', c', hr', hq⟩ := run_of_triple (h j hj)
  rw [hr] at hr'
  cases hr'
  exact hq

theorem leaves_all (cnt tot len : Array Int) (s t d : Int) (t0 : Nat) :
    ⦃fun c => ⌜c = t0 ∧ ∃ i : Nat × (Nat → Int) × Nat × Nat, s = (i.2.2.1 : Int) ∧ t = (i.2.2.2 : Int) ∧
      CV (2 ^ i.1) (fn tot) (fun _ => False) i.2.1 cnt len ∧ (2 ^ i.1 ≤ i.2.2.1 ∧ i.2.2.1 < 2 * 2 ^ i.1) ∧
      (2 ^ i.1 ≤ i.2.2.2 ∧ i.2.2.2 < 2 * 2 ^ i.1) ∧ i.1 < 60⌝⦄ cp.cover_leaves cnt tot len s t d
    ⦃⇓ r c => ⌜∀ i : Nat × (Nat → Int) × Nat × Nat, (s = (i.2.2.1 : Int) ∧ t = (i.2.2.2 : Int) ∧
      CV (2 ^ i.1) (fn tot) (fun _ => False) i.2.1 cnt len ∧ (2 ^ i.1 ≤ i.2.2.1 ∧ i.2.2.1 < 2 * 2 ^ i.1) ∧
      (2 ^ i.1 ≤ i.2.2.2 ∧ i.2.2.2 < 2 * 2 ^ i.1) ∧ i.1 < 60) →
      CV (2 ^ i.1) (fn tot) (fun _ => False) (fun u => i.2.1 u + d * mult i.2.2.1 i.2.2.2 i.1 u) r.1 r.2 ∧
        c ≤ t0 + 2 + 10 * i.1⌝⦄ := by
  refine triple_all (ι := Nat × (Nat → Int) × Nat × Nat) (fun i hi => ?_)
  obtain ⟨rfl, rfl, h1, h2, h3, h4⟩ := hi
  exact leaves_spec tot rfl h1 _ _ d h2 h3 h4 t0

/-- The coordinate of the code `e`: of the first array at `i` for `2 i`, and of the second for `2 i + 1`. -/
def side (a b : Array Int) (e : Nat) : Int := if e % 2 = 0 then a[e / 2]! else b[e / 2]!

/-- The sorted events. -/
structure EV (n : Nat) (x1 x2 : Array Int) (ev : Array (Int × Int)) : Prop where
  sz : ev.size = 2 * n
  code : ∀ j < 2 * n, ∃ e < 2 * n, ev[j]!.2 = (e : Int) ∧ ev[j]!.1 = side x1 x2 e
  inj : ∀ i < 2 * n, ∀ j < 2 * n, ev[i]!.2 = ev[j]!.2 → i = j
  surj : ∀ e < 2 * n, ∃ j < 2 * n, ev[j]!.2 = (e : Int)
  srt : ∀ i j, i ≤ j → j < 2 * n → ev[i]!.1 ≤ ev[j]!.1

theorem ev_sort {n : Nat} {x1 x2 : Array Int} {ev : Array (Int × Int)}
    (h : ev.toList = (List.range (2 * n)).map fun e => (side x1 x2 e, (e : Int))) : EV n x1 x2 (sortLex ev) := by
  have hp : (sortLex ev).toList.Perm ev.toList := by
    simp only [sortLex, List.toList_toArray]; exact List.mergeSort_perm _ _
  have hs : (sortLex ev).size = 2 * n := by
    have := hp.length_eq
    rw [h] at this
    simpa using this
  have hg : ∀ j, j < 2 * n → (sortLex ev)[j]! ∈ (sortLex ev).toList := fun j hj => by
    rw [getElem!_pos _ j (by omega)]; simp
  have hm : ∀ q, q ∈ (sortLex ev).toList ↔ ∃ e < 2 * n, q = (side x1 x2 e, (e : Int)) := fun q => by
    rw [hp.mem_iff, h, List.mem_map]
    constructor
    · rintro ⟨e, he, rfl⟩; exact ⟨e, List.mem_range.mp he, rfl⟩
    · rintro ⟨e, he, rfl⟩; exact ⟨e, List.mem_range.mpr he, rfl⟩
  have hnd : ((sortLex ev).toList.map Prod.snd).Nodup := by
    rw [(hp.map Prod.snd).nodup_iff, h, List.map_map]
    exact List.Nodup.map (fun a b hab => by simpa using hab) List.nodup_range
  refine ⟨hs, fun j hj => ?_, fun i hi j hj hij => ?_, fun e he => ?_, fun i j hij hj => ?_⟩
  · obtain ⟨e, he, hq⟩ := (hm _).mp (hg j hj)
    exact ⟨e, he, by rw [hq], by rw [hq]⟩
  · rw [getElem!_pos _ i (by omega), getElem!_pos _ j (by omega)] at hij
    exact (hnd.getElem_inj_iff (hi := by simp; omega) (hj := by simp; omega)).mp (by simpa using hij)
  · obtain ⟨j, hj, hq⟩ := List.mem_iff_getElem.mp ((hm (side x1 x2 e, (e : Int))).mpr ⟨e, he, rfl⟩)
    simp only [Array.length_toList, Array.getElem_toList] at hj hq
    exact ⟨j, by omega, by rw [getElem!_pos _ j hj, hq]⟩
  · rcases Nat.lt_or_ge i j with c | c
    · have := List.pairwise_iff_getElem.mp (Proofs.Cpp.Kruskal.sorted_firsts ev) i j (by simp; omega) (by simp; omega) c
      rw [getElem!_pos _ i (by omega), getElem!_pos _ j (by omega)]
      simpa using this
    · have : i = j := by omega
      rw [this]

/-- The sorted coordinates. -/
structure YS (n : Nat) (y1 y2 : Array Int) (ys : Array Int) : Prop where
  sz : ys.size = 2 * n
  srt : ∀ i j, i ≤ j → j < 2 * n → ys[i]! ≤ ys[j]!
  mem : ∀ e < 2 * n, ∃ k < 2 * n, ys[k]! = side y1 y2 e

theorem ys_sort {n : Nat} {y1 y2 ys : Array Int}
    (h : ys.toList = (List.range (2 * n)).map fun e => side y1 y2 e) : YS n y1 y2 (sort ys) := by
  have hp := Proofs.Cpp.SortUtil.sort_perm ys
  have hs : (sort ys).size = 2 * n := by
    have := hp.length_eq
    rw [h] at this
    simpa using this
  refine ⟨hs, fun i j hij hj => ?_, fun e he => ?_⟩
  · rcases Nat.lt_or_ge i j with c | c
    · have := List.pairwise_iff_getElem.mp (Proofs.Cpp.SortUtil.sort_sorted ys) i j (by simp; omega) (by simp; omega) c
      rw [getElem!_pos _ i (by omega), getElem!_pos _ j (by omega)]
      simpa using this
    · have : i = j := by omega
      rw [this]
  · have hm : side y1 y2 e ∈ (sort ys).toList := by
      rw [hp.mem_iff, h]; exact List.mem_map.mpr ⟨e, List.mem_range.mpr he, rfl⟩
    obtain ⟨k, hk, hq⟩ := List.mem_iff_getElem.mp hm
    simp only [Array.length_toList, Array.getElem_toList] at hk hq
    exact ⟨k, by omega, by rw [getElem!_pos _ k hk, hq]⟩

theorem lb_le {ys : Array Int} {k : Nat} (hk : k < ys.size) {y : Int} (hy : y ≤ ys[k]!) :
    0 ≤ lowerBound ys y ∧ (lowerBound ys y).toNat ≤ k ∧ y ≤ ys[(lowerBound ys y).toNat]! := by
  have e : (lowerBound ys y).toNat = ys.toList.findIdx (fun a => !decide (a < y)) := by simp [lowerBound]
  rw [getElem!_pos _ k hk] at hy
  have hle : ys.toList.findIdx (fun a => !decide (a < y)) ≤ k := by
    by_contra hc
    have := List.not_of_lt_findIdx (p := fun a => !decide (a < y)) (xs := ys.toList) (i := k) (by omega)
    simp at this
    omega
  have hlt : ys.toList.findIdx (fun a => !decide (a < y)) < ys.toList.length := by simp; omega
  have hg := List.findIdx_getElem (w := hlt)
  refine ⟨by simp [lowerBound], by omega, ?_⟩
  rw [e, getElem!_pos _ _ (by simpa using hlt)]
  simpa using hg

theorem lb_side {n : Nat} {y1 y2 ys : Array Int} (h : YS n y1 y2 ys) {e : Nat} (he : e < 2 * n) :
    0 ≤ lowerBound ys (side y1 y2 e) ∧ (lowerBound ys (side y1 y2 e)).toNat < 2 * n ∧
      ys[(lowerBound ys (side y1 y2 e)).toNat]! = side y1 y2 e := by
  obtain ⟨k, hk, hq⟩ := h.mem e he
  obtain ⟨h1, h2, h3⟩ := lb_le (by rw [h.sz]; exact hk) hq.ge
  have := h.srt _ _ h2 hk
  exact ⟨h1, by omega, le_antisymm (by omega) h3⟩

/-- The code `e` is in the first `j` events. -/
def Seen (ev : Array (Int × Int)) (j e : Nat) : Prop := ∃ i < j, ev[i]!.2 = (e : Int)

open Classical in
/-- The counts of the nodes after `j` events. -/
noncomputable def cn (n H : Nat) (L R : Nat → Nat) (ev : Array (Int × Int)) (j v : Nat) : Int :=
  ∑ i ∈ Finset.range n, ((if Seen ev j (2 * i) then 1 else 0) - (if Seen ev j (2 * i + 1) then 1 else 0)) *
    mult (2 ^ H + L i) (2 ^ H + 1 + R i) H v

theorem cn_step {n H : Nat} {L R : Nat → Nat} {x1 x2 : Array Int} {ev : Array (Int × Int)} (h : EV n x1 x2 ev) {j e : Nat} (hj : j < 2 * n)
    (he : ev[j]!.2 = (e : Int)) (hen : e < 2 * n) (v : Nat) :
    cn n H L R ev (j + 1) v = cn n H L R ev j v +
      (1 - (e : Int) % 2 * 2) * mult (2 ^ H + L (e / 2)) (2 ^ H + 1 + R (e / 2)) H v := by
  classical
  have key : ∀ q, (if Seen ev (j + 1) q then (1 : Int) else 0) = (if Seen ev j q then 1 else 0) + if q = e then 1 else 0 := by
    intro q
    have h1 : Seen ev (j + 1) q ↔ Seen ev j q ∨ q = e := by
      constructor
      · rintro ⟨i, hi, hq⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
        · exact Or.inl ⟨i, hi, hq⟩
        · right; rw [he] at hq; exact_mod_cast hq.symm
      · rintro (⟨i, hi, hq⟩ | rfl)
        · exact ⟨i, by omega, hq⟩
        · exact ⟨j, by omega, he⟩
    by_cases c : q = e
    · have h2 : ¬ Seen ev j q := by
        rintro ⟨i, hi, hq⟩
        have := h.inj i (by omega) j hj (by rw [hq, he, c])
        omega
      rw [ite_eq_left (h1.mpr (Or.inr c)), ite_eq_right h2, ite_eq_left c]; rfl
    · simp only [h1, c, or_false, if_false, add_zero]
  unfold cn
  have hi : e / 2 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
  rw [← Finset.sum_ite_eq_of_mem (Finset.range n) (e / 2)
    (fun i => (1 - (e : Int) % 2 * 2) * mult (2 ^ H + L i) (2 ^ H + 1 + R i) H v) hi, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [key, key]
  by_cases c : e / 2 = i
  · rw [ite_eq_left c]
    rcases Nat.mod_two_eq_zero_or_one e with c2 | c2
    · rw [ite_eq_left (by omega : 2 * i = e), ite_eq_right (by omega : ¬ 2 * i + 1 = e), show (e : Int) % 2 = 0 by omega]
      ring
    · rw [ite_eq_right (by omega : ¬ 2 * i = e), ite_eq_left (by omega : 2 * i + 1 = e), show (e : Int) % 2 = 1 by omega]
      ring
  · rw [ite_eq_right c, ite_eq_right (by omega : ¬ 2 * i = e), ite_eq_right (by omega : ¬ 2 * i + 1 = e)]
    ring

/-- The input. -/
structure RI (n : Nat) (x1 y1 x2 y2 : Array Int) : Prop where
  s1 : x1.size = n
  s2 : y1.size = n
  s3 : x2.size = n
  s4 : y2.size = n
  hx : ∀ i < n, x1[i]! ≤ x2[i]!
  hy : ∀ i < n, y1[i]! ≤ y2[i]!

theorem side0 (a b : Array Int) (i : Nat) : side a b (2 * i) = a[i]! := by
  unfold side; rw [ite_eq_left (by omega), show 2 * i / 2 = i by omega]

theorem side1 (a b : Array Int) (i : Nat) : side a b (2 * i + 1) = b[i]! := by
  unfold side; rw [ite_eq_right (by omega), show (2 * i + 1) / 2 = i by omega]

/-- The first index of a coordinate. -/
def lb (ys a : Array Int) (i : Nat) : Nat := (lowerBound ys a[i]!).toNat

theorem lb_facts {n : Nat} {x1 y1 x2 y2 ys : Array Int} (hI : RI n x1 y1 x2 y2) (h : YS n y1 y2 ys) {i : Nat} (hi : i < n) :
    lowerBound ys y1[i]! = (lb ys y1 i : Int) ∧ lowerBound ys y2[i]! = (lb ys y2 i : Int) ∧ lb ys y2 i < 2 * n ∧
      lb ys y1 i ≤ lb ys y2 i ∧ ys[lb ys y1 i]! = y1[i]! ∧ ys[lb ys y2 i]! = y2[i]! := by
  have h1 := lb_side h (e := 2 * i) (by omega)
  have h2 := lb_side h (e := 2 * i + 1) (by omega)
  rw [side0] at h1
  rw [side1] at h2
  have h3 := lb_le (k := lb ys y2 i) (by rw [h.sz]; exact h2.2.1) (y := y1[i]!) (by
    show _ ≤ ys[(lowerBound ys y2[i]!).toNat]!
    rw [h2.2.2]; exact hI.hy i hi)
  unfold lb at *
  exact ⟨by omega, by omega, h2.2.1, h3.2.1, h1.2.2, h2.2.2⟩

/-- The length at the root. -/
theorem root_len {n H : Nat} {x1 y1 x2 y2 ys tot cnt len : Array Int} {ev : Array (Int × Int)} (hI : RI n x1 y1 x2 y2) (h : YS n y1 y2 ys)
    (hm : ys.size < 2 ^ H) (ht : ∀ v, 1 ≤ v → v < 2 ^ H → fn tot v = fn tot (2 * v) + fn tot (2 * v + 1))
    (hl : ∀ k, k < 2 ^ H → fn tot (2 ^ H + k) = if 1 ≤ k ∧ k < ys.size then fn ys k - fn ys (k - 1) else 0) {j : Nat}
    (hC : CV (2 ^ H) (fn tot) (fun _ => False) (cn n H (lb ys y1) (lb ys y2) ev j) cnt len)
    (hseen : ∀ i < n, Seen ev j (2 * i + 1) → Seen ev j (2 * i))
    [DecidablePred fun i => Seen ev j (2 * i) ∧ ¬ Seen ev j (2 * i + 1)] :
    len[1]! = (((Finset.range n).filter fun i => Seen ev j (2 * i) ∧ ¬ Seen ev j (2 * i + 1)).biUnion
      fun i => Finset.Ico y1[i]! y2[i]!).card := by
  classical
  have hp := Nat.two_pow_pos H
  have hpw : 2 ^ (H + 1) = 2 * 2 ^ H := pow_succ' ..
  rw [h.sz] at hm hl
  have hcov : ∀ p, 2 ^ H ≤ p → p < 2 * 2 ^ H → ((∃ i ≤ H, 0 < fn cnt (p / 2 ^ i)) ↔
      ∃ i < n, (Seen ev j (2 * i) ∧ ¬ Seen ev j (2 * i + 1)) ∧ 2 ^ H + lb ys y1 i < p ∧ p < 2 ^ H + 1 + lb ys y2 i) := by
    intro p hp1 hp2
    have e1 : ∀ v, 0 < cn n H (lb ys y1) (lb ys y2) ev j v ↔ ∃ i < n, (Seen ev j (2 * i) ∧ ¬ Seen ev j (2 * i + 1)) ∧
        0 < mult (2 ^ H + lb ys y1 i) (2 ^ H + 1 + lb ys y2 i) H v := by
      intro v
      unfold cn
      rw [Finset.sum_pos_iff_of_nonneg]
      · constructor
        · rintro ⟨i, hi, hpos⟩
          have hi := Finset.mem_range.mp hi
          have hs := hseen i hi
          refine ⟨i, hi, ?_⟩
          by_cases c1 : Seen ev j (2 * i) <;> by_cases c2 : Seen ev j (2 * i + 1) <;> simp [c1, c2] at hpos ⊢
          · exact hpos
          · exact absurd (hs c2) c1
        · rintro ⟨i, hi, ⟨c1, c2⟩, hpos⟩
          exact ⟨i, Finset.mem_range.mpr hi, by simpa [c1, c2] using hpos⟩
      · intro i hi
        have hs := hseen i (Finset.mem_range.mp hi)
        refine mul_nonneg ?_ (mult_nonneg _ _ _ _)
        by_cases c1 : Seen ev j (2 * i) <;> by_cases c2 : Seen ev j (2 * i + 1) <;> simp [c1, c2]
        exact absurd (hs c2) c1
    have e2 : ∀ i, 0 < fn cnt (p / 2 ^ i) ↔ 0 < cn n H (lb ys y1) (lb ys y2) ev j (p / 2 ^ i) := fun i => by
      unfold fn; rw [hC.cf _ (lt_of_le_of_lt (Nat.div_le_self _ _) hp2)]
    simp only [e2, e1]
    have e3 : ∀ i < n, ((∃ q ≤ H, 0 < mult (2 ^ H + lb ys y1 i) (2 ^ H + 1 + lb ys y2 i) H (p / 2 ^ q)) ↔
        2 ^ H + lb ys y1 i < p ∧ p < 2 ^ H + 1 + lb ys y2 i) := fun i hi => by
      obtain ⟨-, -, f3, f4, -⟩ := lb_facts hI h hi
      exact covered_iff (by omega) (by omega) (by omega) (by omega)
    constructor
    · rintro ⟨q, hq, i, hi, hA, hpos⟩
      exact ⟨i, hi, hA, (e3 i hi).mp ⟨q, hq, hpos⟩⟩
    · rintro ⟨i, hi, hA, hpos⟩
      obtain ⟨q, hq, h'⟩ := (e3 i hi).mpr hpos
      exact ⟨q, hq, i, hi, hA, h'⟩
  have hroot := len_node ht hC.gd H (le_refl _) 1 (by simp) (by simp)
  have e : len[1]! = fn len 1 := rfl
  rw [e, hroot, Nat.one_mul, show (1 + 1) * 2 ^ H = 2 ^ H + 2 ^ H by ring, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  have hle := length_eq (m := 2 * n) (y := fn ys) (fun a b h1 h2 => h.srt a b h1 h2) n
    (fun i => Seen ev j (2 * i) ∧ ¬ Seen ev j (2 * i + 1)) (lb ys y1) (lb ys y2) (fun i hi => (lb_facts hI h hi).2.2.1)
    (fun i hi => (lb_facts hI h hi).2.2.2.1)
  have hb : (((Finset.range n).filter fun i => Seen ev j (2 * i) ∧ ¬ Seen ev j (2 * i + 1)).biUnion
      fun i => Finset.Ico y1[i]! y2[i]!) = (((Finset.range n).filter fun i => Seen ev j (2 * i) ∧ ¬ Seen ev j (2 * i + 1)).biUnion
      fun i => Finset.Ico (fn ys (lb ys y1 i)) (fn ys (lb ys y2 i))) := by
    refine Finset.biUnion_congr rfl fun i hi => ?_
    obtain ⟨-, -, -, -, f5, f6⟩ := lb_facts hI h (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
    unfold fn; rw [f5, f6]
  rw [hb, ← hle]
  have hsub : Finset.range (2 * n - 1 + 1) ⊆ Finset.range (2 ^ H) := fun k hk => by
    rw [Finset.mem_range] at *; omega
  rw [← Finset.sum_subset hsub, Finset.sum_range_succ']
  · have h0 : (if ∃ i ≤ H, 0 < fn cnt ((2 ^ H + 0) / 2 ^ i) then fn tot (2 ^ H + 0) else 0) = 0 := by
      rw [hl 0 hp, ite_eq_right (by omega : ¬ (1 ≤ 0 ∧ 0 < 2 * n))]; simp
    rw [h0, add_zero]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk := Finset.mem_range.mp hk
    rw [hl (k + 1) (by omega), ite_eq_left (by omega : 1 ≤ k + 1 ∧ k + 1 < 2 * n), Nat.add_sub_cancel]
    have hc := hcov (2 ^ H + (k + 1)) (by omega) (by omega)
    have : (∃ i ≤ H, 0 < fn cnt ((2 ^ H + (k + 1)) / 2 ^ i)) ↔
        ∃ i < n, (Seen ev j (2 * i) ∧ ¬ Seen ev j (2 * i + 1)) ∧ lb ys y1 i ≤ k ∧ k < lb ys y2 i := by
      rw [hc]
      constructor
      · rintro ⟨i, hi, hA, a, b⟩; exact ⟨i, hi, hA, by omega, by omega⟩
      · rintro ⟨i, hi, hA, a, b⟩; exact ⟨i, hi, hA, by omega, by omega⟩
    simp only [this]
  · intro k hk hk2
    rw [Finset.mem_range] at hk hk2
    rw [hl k hk, ite_eq_right (by omega : ¬ (1 ≤ k ∧ k < 2 * n))]; simp

/-- The unit cells of the rectangles. -/
def cellsA (n : Nat) (x1 y1 x2 y2 : Array Int) : Finset (Int × Int) := cells n (fn x1) (fn y1) (fn x2) (fn y2)

/-- The area of the first `j` events. -/
def ar (n : Nat) (x1 y1 x2 y2 : Array Int) (ev : Array (Int × Int)) (j : Nat) : Int :=
  ((cellsA n x1 y1 x2 y2).filter fun p => p.1 < ev[j - 1]!.1).card

theorem ar_step {n H : Nat} {x1 y1 x2 y2 ys tot cnt len : Array Int} {ev : Array (Int × Int)} (hI : RI n x1 y1 x2 y2) (h : YS n y1 y2 ys)
    (hE : EV n x1 x2 ev)
    (hm : ys.size < 2 ^ H) (ht : ∀ v, 1 ≤ v → v < 2 ^ H → fn tot v = fn tot (2 * v) + fn tot (2 * v + 1))
    (hl : ∀ k, k < 2 ^ H → fn tot (2 ^ H + k) = if 1 ≤ k ∧ k < ys.size then fn ys k - fn ys (k - 1) else 0) {j : Nat}
    (hC : CV (2 ^ H) (fn tot) (fun _ => False) (cn n H (lb ys y1) (lb ys y2) ev j) cnt len) (hj : j < 2 * n) :
    ar n x1 y1 x2 y2 ev (j + 1) = ar n x1 y1 x2 y2 ev j + (ev[j]!.1 - ev[j - 1]!.1) * len[1]! := by
  classical
  have hb := hE.srt (j - 1) j (by omega) hj
  rcases eq_or_lt_of_le hb with c | c
  · unfold ar
    rw [Nat.add_sub_cancel, c, sub_self, zero_mul, add_zero]
  have hseen : ∀ X, ev[j - 1]!.1 ≤ X → X < ev[j]!.1 → ∀ e < 2 * n, (Seen ev j e ↔ side x1 x2 e ≤ X) := by
    intro X h1 h2 e he
    have hsd : ∀ i < 2 * n, ev[i]!.2 = (e : Int) → ev[i]!.1 = side x1 x2 e := fun i hi hq => by
      obtain ⟨e', -, h3, h4⟩ := hE.code i hi
      have : e' = e := by rw [h3] at hq; exact_mod_cast hq
      rw [h4, this]
    constructor
    · rintro ⟨i, hi, hq⟩
      rw [← hsd i (by omega) hq]
      exact le_trans (hE.srt i (j - 1) (by omega) (by omega)) h1
    · intro hle
      obtain ⟨i, hi, hq⟩ := hE.surj e he
      refine ⟨i, ?_, hq⟩
      by_contra hc
      have := hE.srt j i (by omega) hi
      rw [hsd i hi hq] at this
      omega
  have hs2 : ∀ i < n, Seen ev j (2 * i + 1) → Seen ev j (2 * i) := fun i hi hs => by
    rw [hseen _ (le_refl _) c _ (by omega), side1] at hs
    rw [hseen _ (le_refl _) c _ (by omega), side0]
    exact le_trans (hI.hx i hi) hs
  have hA := area_step (n := n) (x1 := fn x1) (y1 := fn y1) (x2 := fn x2) (y2 := fn y2) hb
    (fun i => Seen ev j (2 * i) ∧ ¬ Seen ev j (2 * i + 1)) (fun X h1 h2 i hi => by
      rw [hseen X h1 h2 _ (by omega), hseen X h1 h2 _ (by omega), side0, side1, not_le]; rfl)
  unfold ar
  rw [Nat.add_sub_cancel, root_len hI h hm ht hl hC hs2]
  exact hA

theorem ar_end {n : Nat} {x1 y1 x2 y2 : Array Int} {ev : Array (Int × Int)} (hE : EV n x1 x2 ev) :
    ar n x1 y1 x2 y2 ev (2 * n) = (cellsA n x1 y1 x2 y2).card := by
  unfold ar
  congr 2
  rw [Finset.filter_eq_self]
  rintro ⟨X, Y⟩ hp
  simp only [cellsA, cells, Finset.mem_biUnion, Finset.mem_range, Finset.mem_product, Finset.mem_Ico] at hp
  obtain ⟨i, hi, ⟨-, hX⟩, -⟩ := hp
  obtain ⟨k, hk, hq⟩ := hE.surj (2 * i + 1) (by omega)
  obtain ⟨e', -, h3, h4⟩ := hE.code k hk
  have : e' = 2 * i + 1 := by rw [h3] at hq; exact_mod_cast hq
  rw [this, side1] at h4
  have := hE.srt k (2 * n - 1) (by omega) (by omega)
  show X < _
  have hX : X < x2[i]! := hX
  omega

theorem ar_zero {n : Nat} {x1 y1 x2 y2 : Array Int} {ev : Array (Int × Int)} (hE : EV n x1 x2 ev) :
    ar n x1 y1 x2 y2 ev 0 = 0 := by
  unfold ar
  rw [Finset.filter_eq_empty_iff.mpr]
  · rfl
  rintro ⟨X, Y⟩ hp
  simp only [cellsA, cells, Finset.mem_biUnion, Finset.mem_range, Finset.mem_product, Finset.mem_Ico] at hp
  obtain ⟨i, hi, ⟨hX, -⟩, -⟩ := hp
  obtain ⟨k, hk, hq⟩ := hE.surj (2 * i) (by omega)
  obtain ⟨e', -, h3, h4⟩ := hE.code k hk
  have : e' = 2 * i := by rw [h3] at hq; exact_mod_cast hq
  rw [this, side0] at h4
  have := hE.srt 0 k (by omega) hk
  show ¬ X < ev[0]!.1
  have hX : x1[i]! ≤ X := hX
  omega

theorem cn_zero {n H : Nat} {L R : Nat → Nat} {ev : Array (Int × Int)} (v : Nat) : cn n H L R ev 0 v = 0 := by
  classical
  unfold cn
  refine Finset.sum_eq_zero fun i _ => ?_
  have : ∀ e, ¬ Seen ev 0 e := fun e ⟨i, hi, _⟩ => absurd hi (by omega)
  simp [this]

theorem range2 {α : Type} (g : Nat → α) (k : Nat) : (List.range (2 * (k + 1))).map g =
    (List.range (2 * k)).map g ++ [g (2 * k), g (2 * k + 1)] := by
  rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, List.range_succ, List.range_succ]; simp

/-- The total lengths of `ys`. -/
structure TT (ys tot : Array Int) (H : Nat) : Prop where
  sz : tot.size = 2 * 2 ^ H
  hm : ys.size < 2 ^ H
  hl : H ≤ Nat.log2 ys.size + 1
  hH : H < 60
  ht : ∀ v, 1 ≤ v → v < 2 ^ H → fn tot v = fn tot (2 * v) + fn tot (2 * v + 1)
  lf : ∀ k, k < 2 ^ H → fn tot (2 ^ H + k) = if 1 ≤ k ∧ k < ys.size then fn ys k - fn ys (k - 1) else 0

theorem args {n H : Nat} {x1 y1 x2 y2 ys tot cnt len : Array Int} {ev : Array (Int × Int)} (hI : RI n x1 y1 x2 y2) (h : YS n y1 y2 ys)
    (hE : EV n x1 x2 ev) (hT : TT ys tot H) {j : Nat} (hj : j < 2 * n)
    (hC : CV (2 ^ H) (fn tot) (fun _ => False) (cn n H (lb ys y1) (lb ys y2) ev j) cnt len) :
    ∃ e : Nat, ev[j]!.2 = (e : Int) ∧ e < 2 * n ∧ (
      Cpp.div (size tot) 2 + lowerBound ys (get y1 (Cpp.div ev[j]!.2 2)) = ((2 ^ H + lb ys y1 (e / 2) : Nat) : Int) ∧
      Cpp.div (size tot) 2 + 1 + lowerBound ys (get y2 (Cpp.div ev[j]!.2 2)) = ((2 ^ H + 1 + lb ys y2 (e / 2) : Nat) : Int) ∧
      CV (2 ^ H) (fn tot) (fun _ => False) (cn n H (lb ys y1) (lb ys y2) ev j) cnt len ∧
      (2 ^ H ≤ 2 ^ H + lb ys y1 (e / 2) ∧ 2 ^ H + lb ys y1 (e / 2) < 2 * 2 ^ H) ∧
      (2 ^ H ≤ 2 ^ H + 1 + lb ys y2 (e / 2) ∧ 2 ^ H + 1 + lb ys y2 (e / 2) < 2 * 2 ^ H) ∧ H < 60) ∧
      (1 - Cpp.mod ev[j]!.2 2 * 2) = 1 - (e : Int) % 2 * 2 := by
  obtain ⟨e, he, h1, -⟩ := hE.code j hj
  obtain ⟨f1, f2, f3, f4, -⟩ := lb_facts hI h (i := e / 2) (by omega)
  have e1 : Cpp.div (e : Int) 2 = ((e / 2 : Nat) : Int) := rfl
  have e2 : Cpp.div (size tot) 2 = ((2 ^ H : Nat) : Int) := by
    rw [size_nat hT.sz]
    show ((2 * 2 ^ H / 2 : Nat) : Int) = _
    rw [Nat.mul_div_cancel_left _ (by omega)]
  have hm := hT.hm
  rw [h.sz] at hm
  refine ⟨e, h1, he, ⟨?_, ?_, hC, by omega, by omega, hT.hH⟩, by rw [h1]; rfl⟩
  · rw [h1, e1, rget, f1, e2]; push_cast; rfl
  · rw [h1, e1, rget, f2, e2]; push_cast; rfl

theorem start {n s1 t0 : Nat} {x1 y1 x2 y2 : Array Int} {r : Array (Int × Int) × Array Int}
    (h : r.1.toList = (List.range (2 * (range 0 (n : Int)).length)).map (fun e => (side x1 x2 e, (e : Int))) ∧
      r.2.toList = (List.range (2 * (range 0 (n : Int)).length)).map (fun e => side y1 y2 e) ∧ s1 ≤ t0 + 1 + 5 * (range 0 (n : Int)).length) :
    EV n x1 x2 (sortLex r.1) ∧ YS n y1 y2 (sort r.2) ∧ r.1.size = 2 * n ∧ r.2.size = 2 * n ∧ s1 ≤ t0 + 1 + 5 * n := by
  have hl : (range 0 (n : Int)).length = n := by rw [range_length]; omega
  rw [hl] at h
  refine ⟨ev_sort h.1, ys_sort h.2.1, ?_, ?_, h.2.2⟩
  · have := congrArg List.length h.1; simpa using this
  · have := congrArg List.length h.2.1; simpa using this

theorem pow_log {m H : Nat} (h : H ≤ Nat.log2 m + 1) : 2 ^ H ≤ 2 * m + 2 := by
  by_cases c : m = 0
  · subst c
    have : H ≤ 1 := by simpa using h
    calc 2 ^ H ≤ 2 ^ 1 := Nat.pow_le_pow_right (by omega) this
      _ ≤ _ := by omega
  · calc 2 ^ H ≤ 2 ^ (Nat.log2 m + 1) := Nat.pow_le_pow_right (by omega) h
      _ = 2 * 2 ^ Nat.log2 m := pow_succ' ..
      _ ≤ _ := by have := Nat.log2_self_le c; omega

theorem rectangle_union_area_spec (n : Nat) (hn : n < 2 ^ 30) (x1 y1 x2 y2 : Array Int) (hI : RI n x1 y1 x2 y2) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.rectangle_union_area x1 y1 x2 y2
    ⦃⇓ r c => ⌜r = (cellsA n x1 y1 x2 y2).card ∧
      c ≤ t0 + 30 + 60 * n + 40 * n * (Nat.log2 (2 * n) + 1)⌝⦄ := by
  have hz : size x1 = (n : Int) := size_nat hI.s1
  mvcgen [cp.rectangle_union_area, lengths_spec, leaves_all]
  case inv1 =>
    exact ⇓⟨xs, ev, ys⟩ c => ⌜ev.toList = (List.range (2 * xs.prefix.length)).map (fun e => (side x1 x2 e, (e : Int))) ∧
      ys.toList = (List.range (2 * xs.prefix.length)).map (fun e => side y1 y2 e) ∧ c ≤ t0 + 1 + 5 * xs.prefix.length⌝
  case inv2 =>
    rename_i s0 h0 nn ev0 ys0 r ev1 ys1 s1 h1 ev ys tot sz s2 h2 cnt0 len0
    exact ⇓⟨xs, cnt, len, area⟩ c => ⌜∃ H, TT ys tot H ∧
      CV (2 ^ H) (fn tot) (fun _ => False) (cn n H (lb ys y1) (lb ys y2) ev xs.prefix.length) cnt len ∧
      area = ar n x1 y1 x2 y2 ev xs.prefix.length ∧
      c ≤ s2 + 4 * 2 ^ H + xs.prefix.length * (2 * (Nat.log2 ys.size + 1) + 3 + 10 * H)⌝
  case vc1.step =>
    rename_i s0 h0 nn ev0 ys0 pref cur suff hr b ev ys s h ev1 ev2 ys1 ys2
    obtain ⟨h1, h2, h3⟩ := h
    obtain ⟨rfl, hlt⟩ := range_at hr
    dsimp only at h1 h2 h3
    refine ⟨?_, ?_, ?_⟩
    · simp only [List.length_append, List.length_singleton]
      rw [range2, side0, side1, ← h1]
      simp [ev2, ev1, ev, get_eq]
    · simp only [List.length_append, List.length_singleton]
      rw [range2, side0, side1, ← h2]
      simp [ys2, ys1, ys, get_eq]
    · simp only [List.length_append, List.length_singleton]; omega
  case vc2.pre =>
    rename_i s0 h0 nn ev0 ys0
    exact ⟨by simp [ev0], by simp [ys0], by simp; omega⟩
  case vc3.hm =>
    rename_i s0 h0 nn ev0 ys0 r ev1 ys1 s1 h1 ev ys
    obtain ⟨-, h2, -⟩ := start (n := n) (by rw [← hz]; exact h1)
    show (sort r.2).size < 2 ^ 40
    rw [h2.sz]; omega
  case vc4.step.pre =>
    rename_i s0 h0 nn ev0 ys0 r ev1 ys1 s1 h1 ev ys tot sz s2 h2 cnt0 len0 pref cur suff hr b cnt p len area s hI' x e before area' l q
    obtain ⟨hE, hY, -⟩ := start (n := n) (by rw [← hz]; exact h1)
    obtain ⟨H, hT, hC, -, -⟩ := hI'
    obtain ⟨rfl, hlt⟩ := range_at hr
    have hlt : pref.length < 2 * n := by
      have : pref.length < (2 * size x1).toNat := hlt
      omega
    obtain ⟨e', -, -, hA, -⟩ := args hI hY hE hT hlt hC
    exact ⟨trivial, (H, _, _, _), hA⟩
  case vc5.step.post.success =>
    rename_i s0 h0 nn ev0 ys0 r ev1 ys1 s1 h1 ev ys tot sz s2 h2 cnt0 len0 pref cur suff hr b cnt p len area s hI' x e before area' l q r' cnt' len' s' h'
    obtain ⟨hE, hY, -⟩ := start (n := n) (by rw [← hz]; exact h1)
    obtain ⟨H, hT, hC, hA, hc⟩ := hI'
    obtain ⟨rfl, hlt⟩ := range_at hr
    have hlt : pref.length < 2 * n := by
      have : pref.length < (2 * size x1).toNat := hlt
      omega
    obtain ⟨e', he1, he2, hB, hd⟩ := args hI hY hE hT hlt hC
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hB
    obtain ⟨hR, hc'⟩ := h' (H, cn n H (lb ys y1) (lb ys y2) ev pref.length, 2 ^ H + lb ys y1 (e' / 2), 2 ^ H + 1 + lb ys y2 (e' / 2))
      b1 b2 b3 b4.1 b4.2 b5.1 b5.2 b6
    dsimp only at hR hc' hc hA
    have hcn : ∀ v, cn n H (lb ys y1) (lb ys y2) ev pref.length v + (1 - Cpp.mod e 2 * 2) *
        mult (2 ^ H + lb ys y1 (e' / 2)) (2 ^ H + 1 + lb ys y2 (e' / 2)) H v = cn n H (lb ys y1) (lb ys y2) ev (pref.length + 1) v := fun v => by
      rw [cn_step hE hlt he1 he2, ← hd]; rfl
    refine ⟨H, hT, ?_, ?_, ?_⟩
    · simp only [List.length_append, List.length_singleton]
      exact cv_congr hR (fun _ => id) hcn
    · simp only [List.length_append, List.length_singleton]
      rw [ar_step hI hY hE hT.hm hT.ht hT.lf hC hlt, ← hA]
      have hbe : before = ev[pref.length - 1]!.1 := by
        show (if decide ((pref.length : Int) = 0) = true then x else (get ev ((pref.length : Int) - 1)).1) = _
        rcases Nat.eq_zero_or_pos pref.length with c | c
        · rw [ite_eq_left (by rw [c]; rfl)]
          show (get ev (pref.length : Int)).1 = _
          rw [get_eq, Int.toNat_natCast, c]
        · rw [ite_eq_right (by rw [decide_eq_true_eq]; omega), get_eq, show ((pref.length : Int) - 1).toNat = pref.length - 1 by omega]
      show area + (x - before) * get len 1 = _
      rw [hbe]; rfl
    · simp only [List.length_append, List.length_singleton]
      clear h2
      have hk : s' ≤ s + (2 * (Nat.log2 ys.size + 1) + 3 + 10 * H) := by omega
      rw [Nat.add_mul, Nat.one_mul]
      generalize 2 * (Nat.log2 ys.size + 1) + 3 + 10 * H = K at hc hk ⊢
      omega
  case vc6.post.success.post.success.pre =>
    rename_i s0 h0 nn ev0 ys0 r ev1 ys1 s1 h1 ev ys tot sz s2 h2 cnt0 len0
    obtain ⟨hE, hY, -⟩ := start (n := n) (by rw [← hz]; exact h1)
    obtain ⟨H, g1, g2, g3, g4, g5, g6, g7⟩ := h2
    have hsz : sz = ((2 * 2 ^ H : Nat) : Int) := size_nat g1
    have hrs : ∀ d : Int, (Cpp.replicate sz d).size = 2 * 2 ^ H := fun d => by
      rw [hsz]; simp only [Cpp.replicate, Array.size_replicate, Int.toNat_natCast]
    have hre : ∀ d : Int, ∀ v, v < 2 * 2 ^ H → (Cpp.replicate sz d)[v]! = d := fun d v hv => by
      rw [hsz, rrep hv]
    refine ⟨H, ⟨g1, g2, g3, g4, g5, g6⟩, ⟨hrs 0, hrs 0, fun v hv => ?_, fun v h1 h2 _ => ?_⟩, ?_, ?_⟩
    · exact (hre 0 v hv).trans (cn_zero v).symm
    · unfold val fn
      rw [hre 0 v h2, ite_eq_right (by omega)]
      split
      · rfl
      · rw [show len0[2 * v]! = 0 from hre 0 _ (by omega), show len0[2 * v + 1]! = 0 from hre 0 _ (by omega)]; rfl
    · exact (ar_zero hE).symm
    · simp only [List.length_nil]; omega
  case vc7.post.success.post.success.post.success =>
    rename_i s0 h0 nn ev0 ys0 r ev1 ys1 s1 h1 ev ys tot sz s2 h2 cnt0 len0 r' p area s hI'
    obtain ⟨hE, hY, k1, k2, k3⟩ := start (n := n) (by rw [← hz]; exact h1)
    obtain ⟨H, hT, hC, hA, hc⟩ := hI'
    obtain ⟨-, g1, g2, g3, g4, g5, g6, g7⟩ := h2
    have hl : (range 0 (2 * nn)).length = 2 * n := by rw [range_length]; show (2 * size x1 - 0).toNat = _; omega
    dsimp only at hA hc
    rw [hl] at hA hc
    refine ⟨hA.trans (ar_end hE), ?_⟩
    have e1 : ev1.size = 2 * n := k1
    have e2 : ys1.size = 2 * n := k2
    have e3 : ys.size = 2 * n := hY.sz
    have hp := pow_log hT.hl
    have hH := hT.hl
    rw [e3] at hp hH hc g7
    rw [e1, e2] at g7
    unfold sortCost at g7
    generalize Nat.log2 (2 * n) + 1 = L at *
    have hm : 2 * n * (2 * L + 3 + 10 * H) ≤ 2 * n * (2 * L + 3 + 10 * L) := Nat.mul_le_mul_left _ (by omega)
    nlinarith
  all_goals simp
end Proofs.Cpp.RectangleUnionArea
