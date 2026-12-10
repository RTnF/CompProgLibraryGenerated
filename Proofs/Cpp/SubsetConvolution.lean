import Proofs.Cpp.Gen.SubsetConvolution
import Proofs.Math.SubsetConvolutionMath
import Proofs.Cpp.BitwiseConvolution
import Proofs.Cpp.EulerianTrail
import Proofs.Cpp.CombinationOps

/-! # The subset convolution (library/fps/subset_convolution.hpp)

`z` maps `T` into a commutative ring (`Rep`, with the valid values `V`). `Vec V z N b F`: the vector `b` holds the
values of `F` on `0 .. N - 1`. The mathematics is in `Proofs.SubsetConvolutionMath`. -/

open Std.Do Proofs.Cpp Proofs.Cpp.Gen Proofs.BitwiseMath Proofs.SubsetConvolutionMath Proofs.Cpp.BitwiseConvolution

namespace Proofs.Cpp.SubsetConvolution

variable {T : Type} [Inhabited T] [Zero T] [Add T] [Sub T] [Mul T]
variable {R : Type} [CommRing R]

def Vec (V : T → Prop) (z : T → R) (N : Nat) (b : Array T) (F : Nat → R) : Prop :=
  b.size = N ∧ ∀ U < N, V b[U]! ∧ z b[U]! = F U

theorem vec_congr {V : T → Prop} {z : T → R} {N : Nat} {b : Array T} {F G : Nat → R} (h : Vec V z N b F)
    (e : ∀ U < N, F U = G U) : Vec V z N b G :=
  ⟨h.1, fun U hU => ⟨(h.2 U hU).1, (h.2 U hU).2.trans (e U hU)⟩⟩

theorem vec_set {V : T → Prop} {z : T → R} {N m : Nat} {b : Array T} {F G : Nat → R} (h : Vec V z N b F) (hm : m < N)
    {v : T} (hv : V v ∧ z v = G m) (e : ∀ U < N, U ≠ m → F U = G U) : Vec V z N (set b (m : Int) v) G := by
  refine ⟨by simp [h.1], fun U hU => ?_⟩
  rw [getElemBang_set _ _ _ _ (by simpa [h.1] using hm)]
  simp only [Int.toNat_natCast]
  by_cases c : U = m
  · rw [if_pos c, c]; exact hv
  · rw [if_neg c]; exact ⟨(h.2 U hU).1, (h.2 U hU).2.trans (e U hU c)⟩

theorem vec_zero {V : T → Prop} {z : T → R} {N : Nat} (h0 : V 0 ∧ z 0 = 0) {nI : Int} (hn : nI = N) :
    Vec V z N (replicate nI (0 : T)) (fun _ => 0) := by
  subst hn
  refine ⟨by simp [replicate], fun U hU => ?_⟩
  have : (replicate (N : Int) (0 : T))[U]! = 0 := by simp [replicate, getElem!_pos, hU]
  rw [this]; exact h0

/-- `subset_sizes`: the numbers of one bits. -/
theorem subset_sizes_spec (k : Nat) (hk : k < 30) (n : Int) (hn : n = ((2 ^ k : Nat) : Int)) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.subset_sizes n
    ⦃⇓ r c => ⌜r.size = 2 ^ k ∧ (∀ s < 2 ^ k, r[s]! = (pc k s : Int)) ∧ c ≤ t0 + 1 + 3 * 2 ^ k⌝⦄ := by
  have hN : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  mvcgen [cp.subset_sizes]
  case inv1 =>
    rename_i s0 h0 q0
    exact ⇓⟨xs, q⟩ c => ⌜q.size = 2 ^ k ∧ (∀ s < 1 + xs.prefix.length, q[s]! = (pc k s : Int)) ∧
      c = t0 + 1 + 2 ^ k + xs.prefix.length⌝
  case vc1.step =>
    rename_i s0 h0 q0 pref cur suff hr q s1 hI q2
    obtain ⟨h1, h2, h3⟩ := hI
    try dsimp only at h1 h2 h3
    have hcur : cur = 1 + (pref.length : Int) := by simpa using range_cursor hr
    have hl := congrArg List.length hr
    simp only [range_length, List.length_append, List.length_cons] at hl
    have hlt : 1 + pref.length < 2 ^ k := by omega
    have hk1 : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with e | e
      · subst e; simp at hlt
      · exact e
    simp only [List.length_append, List.length_singleton]
    obtain rfl : cur = ((1 + pref.length : Nat) : Int) := by rw [hcur]; push_cast; ring
    refine ⟨by simp +zetaDelta [h1], fun s hs => ?_, by omega⟩
    simp only [q2]
    rw [getElemBang_set _ _ _ _ (by rw [h1, Int.toNat_natCast]; exact hlt)]
    simp only [Int.toNat_natCast]
    by_cases e : s = 1 + pref.length
    · rw [if_pos e, e, pc_half k _ hk1 hlt]
      have e1 : div ((1 + pref.length : Nat) : Int) 2 = (((1 + pref.length) / 2 : Nat) : Int) := rfl
      have e2 : mod ((1 + pref.length : Nat) : Int) 2 = (((1 + pref.length) % 2 : Nat) : Int) := rfl
      rw [e1, e2, get_eq, Int.toNat_natCast, h2 _ (by omega)]
      push_cast; rfl
    · rw [if_neg e]; exact h2 s (by omega)
  case vc2.pre =>
    rename_i s0 h0 q0
    refine ⟨by simp +zetaDelta only [replicate, hn, Int.toNat_natCast, Array.size_replicate], fun s hs => ?_, by simp; omega⟩
    obtain rfl : s = 0 := by simpa using hs
    rw [pc_zero]
    simp +zetaDelta [replicate, hn]
  case vc3.post.success =>
    rename_i s0 h0 q0 r s1 hI
    obtain ⟨h1, h2, h3⟩ := hI
    have hl : (range 1 n).length = 2 ^ k - 1 := by rw [range_length, hn]; omega
    try dsimp only at h1 h2 h3
    rw [hl] at h2 h3
    exact ⟨h1, fun s hs => h2 s (by omega), by omega⟩
  all_goals simp

/-- `ranked_zeta`: the zeta transforms of the parts. -/
theorem ranked_zeta_spec (V : T → Prop) (z : T → R) (hR : Rep V z) (hz0 : V 0 ∧ z 0 = 0) (a : Array T) (k : Nat)
    (hk : k < 30) (hn : a.size = 2 ^ k) (hV : ∀ i < a.size, V a[i]!) (sz : Array Int)
    (hsz : ∀ s < 2 ^ k, sz[s]! = (pc k s : Int)) (kI : Int) (hkI : kI = k) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.ranked_zeta a sz kI
    ⦃⇓ r c => ⌜r.size = k + 1 ∧ (∀ d ≤ k, Vec V z (2 ^ k) r[d]! (subSum k 1 (part k d (fun U => z a[U]!)))) ∧
      c ≤ t0 + 1 + (k + 1) * ((k + 5) * (2 ^ k + 1))⌝⦄ := by
  have hz := fun x h1 h2 => subset_zeta_spec V z hR x k hk h1 h2
  mvcgen [cp.ranked_zeta, hz]
  case inv1 =>
    rename_i s0 h0 nI res
    exact ⇓⟨xs, q⟩ c => ⌜q.size = xs.prefix.length ∧
      (∀ d < xs.prefix.length, Vec V z (2 ^ k) q[d]! (subSum k 1 (part k d (fun U => z a[U]!)))) ∧
      c ≤ t0 + 1 + xs.prefix.length * ((k + 5) * (2 ^ k + 1))⌝
  case inv2 =>
    rename_i s0 h0 nI res pref cur suff hr rs s1 hI x
    exact ⇓⟨xs, q⟩ c => ⌜Vec V z (2 ^ k) q (fun U => if U < xs.prefix.length then part k cur.toNat (fun U => z a[U]!) U else 0) ∧
      c = s1 + 1 + 2 ^ k + xs.prefix.length⌝
  case vc1.step.isTrue =>
    rename_i s0 h0 nI res pref cur suff hr rs s1 hI x pref2 cur2 suff2 hr2 x2 s2 hJ hc x3
    have hnI : nI = ((2 ^ k : Nat) : Int) := by show size a = _; simp only [size, hn]
    have hN : (2 : Nat) ^ k = nI.toNat := by rw [hnI, Int.toNat_natCast]
    obtain ⟨hcur, hlt⟩ := Proofs.Cpp.EulerianTrail.range_at hr
    subst hcur
    simp only [Int.toNat_natCast] at *
    obtain ⟨hJ, hc2⟩ := hJ
    obtain ⟨hcur2, hlt2⟩ := Proofs.Cpp.EulerianTrail.range_at hr2
    subst hcur2
    try dsimp only at hJ hc2
    have hlt2 : pref2.length < 2 ^ k := by omega
    simp only [List.length_append, List.length_singleton]
    have hgs : get sz (pref2.length : Int) = (pc k pref2.length : Int) := by
      rw [get_eq, Int.toNat_natCast]; exact hsz _ hlt2
    refine ⟨vec_set hJ hlt2 ⟨hV _ (by rw [hn]; exact hlt2), ?_⟩ ?_, by omega⟩
    · have hc := of_decide_eq_true hc
      rw [hgs] at hc
      rw [if_pos (by omega)]
      unfold part
      rw [if_pos (by exact_mod_cast hc), get_eq, Int.toNat_natCast]
    · intro U hU hne
      rw [if_congr (show U < pref2.length + 1 ↔ U < pref2.length by omega) rfl rfl]
  case vc2.step.isFalse =>
    rename_i s0 h0 nI res pref cur suff hr rs s1 hI x pref2 cur2 suff2 hr2 x2 s2 hJ hc
    have hnI : nI = ((2 ^ k : Nat) : Int) := by show size a = _; simp only [size, hn]
    have hN : (2 : Nat) ^ k = nI.toNat := by rw [hnI, Int.toNat_natCast]
    obtain ⟨hcur, hlt⟩ := Proofs.Cpp.EulerianTrail.range_at hr
    subst hcur
    simp only [Int.toNat_natCast] at *
    obtain ⟨hJ, hc2⟩ := hJ
    obtain ⟨hcur2, hlt2⟩ := Proofs.Cpp.EulerianTrail.range_at hr2
    subst hcur2
    try dsimp only at hJ hc2
    have hlt2 : pref2.length < 2 ^ k := by omega
    simp only [List.length_append, List.length_singleton]
    have hgs : get sz (pref2.length : Int) = (pc k pref2.length : Int) := by
      rw [get_eq, Int.toNat_natCast]; exact hsz _ hlt2
    refine ⟨vec_congr hJ ?_, by omega⟩
    intro U hU
    by_cases e : U = pref2.length
    · rw [e, if_neg (by omega), if_pos (by omega)]
      unfold part
      rw [if_neg]
      intro h
      apply hc
      apply decide_eq_true
      rw [hgs, h]
    · rw [if_congr (show U < pref2.length + 1 ↔ U < pref2.length by omega) rfl rfl]
  case vc3.step.pre =>
    rename_i s0 h0 nI res pref cur suff hr rs s1 hI x
    have hnI : nI = ((2 ^ k : Nat) : Int) := by show size a = _; simp only [size, hn]
    have hN : (2 : Nat) ^ k = nI.toNat := by rw [hnI, Int.toNat_natCast]
    obtain ⟨hcur, hlt⟩ := Proofs.Cpp.EulerianTrail.range_at hr
    subst hcur
    simp only [Int.toNat_natCast] at *
    refine ⟨vec_congr (vec_zero hz0 hnI) (fun U _ => by simp), by simp; omega⟩
  case vc4.h1 =>
    rename_i s0 h0 nI res pref cur suff hr rs s1 hI x x2 s2 hJ
    exact hJ.1.1
  case vc5.h2 =>
    rename_i s0 h0 nI res pref cur suff hr rs s1 hI x x2 s2 hJ
    intro i hi
    exact (hJ.1.2 i (by rw [← hJ.1.1]; exact hi)).1
  case vc6.step.post.success.post.success =>
    rename_i s0 h0 nI res pref cur suff hr rs s1 hI x x2 s2 hJ y s3 hY rs2
    have hnI : nI = ((2 ^ k : Nat) : Int) := by show size a = _; simp only [size, hn]
    have hN : (2 : Nat) ^ k = nI.toNat := by rw [hnI, Int.toNat_natCast]
    obtain ⟨hcur, hlt⟩ := Proofs.Cpp.EulerianTrail.range_at hr
    subst hcur
    simp only [Int.toNat_natCast] at *
    obtain ⟨hJ, hc2⟩ := hJ
    obtain ⟨hI1, hI2, hc⟩ := hI
    obtain ⟨y1, y2, hc3⟩ := hY
    have hl : (range 0 nI).length = 2 ^ k := by rw [range_length, hnI]; omega
    try dsimp only at hJ hc2 hI1 hI2 hc
    rw [hl] at hJ hc2
    have hx := hJ.1
    rw [hx] at y1 y2 hc3
    simp only [List.length_append, List.length_singleton]
    refine ⟨by simp +zetaDelta [hI1], fun d hd => ?_, ?_⟩
    · simp only [rs2]
      rw [getElemBang_push]
      by_cases c : d < pref.length
      · rw [if_pos (by omega)]; exact hI2 d c
      · obtain rfl : d = pref.length := by omega
        rw [if_neg (by omega), if_pos (by omega)]
        refine ⟨y1, fun U hU => ⟨(y2 U hU).1, (y2 U hU).2.trans ?_⟩⟩
        unfold subSum
        refine Finset.sum_congr rfl (fun W hW => ?_)
        show (if W &&& U = W then 1 ^ dcount k U W * z x2[W]! else 0) = _
        have e := (hJ.2 W (Finset.mem_range.mp hW)).2
        dsimp only at e
        rw [e, if_pos (Finset.mem_range.mp hW)]
    · rw [Nat.add_mul pref.length 1, Nat.one_mul]
      have : (k + 5) * (2 ^ k + 1) = (k + 1) * (2 ^ k + 1) + 4 * (2 ^ k + 1) := by ring
      omega
  case vc8.pre =>
    rename_i s0 h0 nI res
    exact ⟨rfl, fun d hd => by simp at hd, by simp; omega⟩
  case vc9.post.success =>
    rename_i s0 h0 nI res r s1 hI
    obtain ⟨h1, h2, h3⟩ := hI
    have hl : (range 0 (kI + 1)).length = k + 1 := by rw [range_length, hkI]; omega
    try dsimp only at h1 h2 h3
    rw [hl] at h1 h2 h3
    exact ⟨h1, fun d hd => h2 d (by omega), h3⟩
  all_goals simp

theorem subset_convolution_spec (V : T → Prop) (z : T → R) (hR : Rep V z) (hz0 : V 0 ∧ z 0 = 0) (a b : Array T) (k : Nat)
    (hk : k < 30) (hn : a.size = 2 ^ k) (hn2 : b.size = 2 ^ k) (hV : ∀ i < a.size, V a[i]!)
    (hV2 : ∀ i < b.size, V b[i]!) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.subset_convolution a b
    ⦃⇓ r c => ⌜Vec V z (2 ^ k) r (disj k (fun U => z a[U]!) (fun U => z b[U]!)) ∧
      c ≤ t0 + 4 * (k + 3) * (k + 3) * (2 ^ k + 1)⌝⦄ := by
  have hs := fun n h => subset_sizes_spec k hk n h
  have hra := fun sz h kI h2 => ranked_zeta_spec V z hR hz0 a k hk hn hV sz h kI h2
  have hrb := fun sz h kI h2 => ranked_zeta_spec V z hR hz0 b k hk hn2 hV2 sz h kI h2
  have hm := fun x h1 h2 => subset_mobius_spec V z hR x k hk h1 h2
  mvcgen [cp.subset_convolution, hs, hra, hrb, hm]
  case inv1 =>
    rename_i s0 h0 nI sz kk s1 hS za s2 hA zb s3 hB res
    exact ⇓⟨xs, q⟩ c => ⌜Vec V z (2 ^ k) q (fun U => if pc k U < xs.prefix.length then disj k (fun U => z a[U]!) (fun U => z b[U]!) U else 0) ∧
      c ≤ s3 + 2 ^ k + xs.prefix.length * ((2 * k + 5) * (2 ^ k + 1))⌝
  case inv2 =>
    rename_i s0 h0 nI sz kk s1 hS za s2 hA zb s3 hB res pref cur suff hr rs s4 hI x
    exact ⇓⟨xs, q⟩ c => ⌜Vec V z (2 ^ k) q (fun U => ∑ e ∈ Finset.range xs.prefix.length,
        subSum k 1 (part k e (fun U => z a[U]!)) U * subSum k 1 (part k (cur.toNat - e) (fun U => z b[U]!)) U) ∧
      c ≤ s4 + 1 + 2 ^ k + xs.prefix.length * (2 ^ k + 1)⌝
  case inv3 =>
    rename_i s0 h0 nI sz kk s1 hS za s2 hA zb s3 hB res pref cur suff hr rs s4 hI x pref2 cur2 suff2 hr2 x2 s5 hJ
    exact ⇓⟨xs, q⟩ c => ⌜Vec V z (2 ^ k) q (fun U => (∑ e ∈ Finset.range pref2.length,
        subSum k 1 (part k e (fun U => z a[U]!)) U * subSum k 1 (part k (cur.toNat - e) (fun U => z b[U]!)) U) +
        if U < xs.prefix.length then subSum k 1 (part k pref2.length (fun U => z a[U]!)) U *
          subSum k 1 (part k (cur.toNat - pref2.length) (fun U => z b[U]!)) U else 0) ∧
      c = s5 + 1 + xs.prefix.length⌝
  case inv4 =>
    rename_i s0 h0 nI sz kk s1 hS za s2 hA zb s3 hB res pref cur suff hr rs s4 hI x x5 s5 hJ y s6 hY
    exact ⇓⟨xs, q⟩ c => ⌜Vec V z (2 ^ k) q (fun U =>
        if pc k U < cur.toNat ∨ (pc k U = cur.toNat ∧ U < xs.prefix.length) then disj k (fun U => z a[U]!) (fun U => z b[U]!) U else 0) ∧
      c = s6 + xs.prefix.length⌝
  case vc1.h =>
    show size a = _
    simp only [size, hn]
  case vc2.h =>
    rename_i s0 h0 nI sz kk s1 hS
    exact hS.2.1
  case vc3.h2 =>
    rename_i s0 h0 nI sz kk s1 hS
    have hnI : nI = ((2 ^ k : Nat) : Int) := by show size a = _; simp only [size, hn]
    have hN : (2 : Nat) ^ k = nI.toNat := by rw [hnI, Int.toNat_natCast]
    have h1N : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hkk : kk = (k : Int) := by
      show get sz (nI - 1) = _
      rw [get_eq, show (nI - 1).toNat = 2 ^ k - 1 by omega, hS.2.1 _ (by omega), pc_full]
    exact hkk
  case vc4.h =>
    rename_i s0 h0 nI sz kk s1 hS za s2 hA
    exact hS.2.1
  case vc5.h2 =>
    rename_i s0 h0 nI sz kk s1 hS za s2 hA
    have hnI : nI = ((2 ^ k : Nat) : Int) := by show size a = _; simp only [size, hn]
    have hN : (2 : Nat) ^ k = nI.toNat := by rw [hnI, Int.toNat_natCast]
    have h1N : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hkk : kk = (k : Int) := by
      show get sz (nI - 1) = _
      rw [get_eq, show (nI - 1).toNat = 2 ^ k - 1 by omega, hS.2.1 _ (by omega), pc_full]
    exact hkk
  case vc6.step =>
    rename_i s0 h0 nI sz kk s1 hS za s2 hA zb s3 hB res pref cur suff hr rs s4 hI x pref2 cur2 suff2 hr2 x2 s5 hJ pref3 cur3 suff3 hr3 x3 s6 hK x4
    have hnI : nI = ((2 ^ k : Nat) : Int) := by show size a = _; simp only [size, hn]
    have hN : (2 : Nat) ^ k = nI.toNat := by rw [hnI, Int.toNat_natCast]
    have h1N : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hkk : kk = (k : Int) := by
      show get sz (nI - 1) = _
      rw [get_eq, show (nI - 1).toNat = 2 ^ k - 1 by omega, hS.2.1 _ (by omega), pc_full]
    obtain ⟨hcur, hlt⟩ := Proofs.Cpp.EulerianTrail.range_at hr
    have hlt : pref.length ≤ k := by omega
    subst hcur
    simp only [Int.toNat_natCast] at *
    obtain ⟨hcur2, hlt2⟩ := Proofs.Cpp.EulerianTrail.range_at hr2
    have hlt2 : pref2.length ≤ pref.length := by omega
    obtain ⟨hcur3, hlt3⟩ := Proofs.Cpp.EulerianTrail.range_at hr3
    have hlt3 : pref3.length < 2 ^ k := by omega
    subst hcur2 hcur3
    obtain ⟨hK, hc⟩ := hK
    try dsimp only at hK hc
    simp only [List.length_append, List.length_singleton]
    refine ⟨vec_set hK hlt3 ?_ ?_, by omega⟩
    · simp only [get_eq, Int.toNat_natCast, show ((pref.length : Int) - (pref2.length : Int)).toNat =
        pref.length - pref2.length by omega]
      obtain ⟨x1, x2'⟩ := hK.2 _ hlt3
      have y1 := ((hA.2.1 pref2.length (by omega)).2 _ hlt3).2
      have y2 := ((hB.2.1 (pref.length - pref2.length) (by omega)).2 _ hlt3).2
      obtain ⟨m1, m2⟩ := hR.mul ((za[pref2.length]!)[pref3.length]!) ((zb[pref.length - pref2.length]!)[pref3.length]!)
      obtain ⟨c1, c2⟩ := hR.add _ _ x1 m1
      refine ⟨c1, ?_⟩
      dsimp only at x2'
      rw [c2, m2, x2', y1, y2, if_neg (lt_irrefl _), if_pos (Nat.lt_succ_self _), add_zero]
    · intro U hU hne
      rw [if_congr (show U < pref3.length + 1 ↔ U < pref3.length by omega) rfl rfl]
  case vc7.step.pre =>
    rename_i s0 h0 nI sz kk s1 hS za s2 hA zb s3 hB res pref cur suff hr rs s4 hI x pref2 cur2 suff2 hr2 x2 s5 hJ
    obtain ⟨hJ, hc⟩ := hJ
    exact ⟨vec_congr hJ (fun U _ => by simp), by simp⟩
  case vc8.step.post.success =>
    rename_i s0 h0 nI sz kk s1 hS za s2 hA zb s3 hB res pref cur suff hr rs s4 hI x pref2 cur2 suff2 hr2 x2 s5 hJ x3 s6 hK
    have hnI : nI = ((2 ^ k : Nat) : Int) := by show size a = _; simp only [size, hn]
    have hN : (2 : Nat) ^ k = nI.toNat := by rw [hnI, Int.toNat_natCast]
    have h1N : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hkk : kk = (k : Int) := by
      show get sz (nI - 1) = _
      rw [get_eq, show (nI - 1).toNat = 2 ^ k - 1 by omega, hS.2.1 _ (by omega), pc_full]
    obtain ⟨hJ, hc⟩ := hJ
    obtain ⟨hK, hc2⟩ := hK
    have hl : (range 0 nI).length = 2 ^ k := by rw [range_length, hnI]; omega
    try dsimp only at hJ hc hK hc2
    rw [hl] at hK hc2
    simp only [List.length_append, List.length_singleton]
    refine ⟨vec_congr hK (fun U hU => ?_), by rw [Nat.add_mul]; omega⟩
    rw [if_pos hU, Finset.sum_range_succ]
  case vc10.step.pre =>
    rename_i s0 h0 nI sz kk s1 hS za s2 hA zb s3 hB res pref cur suff hr rs s4 hI x
    have hnI : nI = ((2 ^ k : Nat) : Int) := by show size a = _; simp only [size, hn]
    have hN : (2 : Nat) ^ k = nI.toNat := by rw [hnI, Int.toNat_natCast]
    have h1N : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hkk : kk = (k : Int) := by
      show get sz (nI - 1) = _
      rw [get_eq, show (nI - 1).toNat = 2 ^ k - 1 by omega, hS.2.1 _ (by omega), pc_full]
    exact ⟨vec_congr (vec_zero hz0 hnI) (fun U _ => by simp), by rw [← hN]; simp⟩
  case vc11.h1 =>
    rename_i s0 h0 nI sz kk s1 hS za s2 hA zb s3 hB res pref cur suff hr rs s4 hI x x5 s5 hJ
    exact hJ.1.1
  case vc12.h2 =>
    rename_i s0 h0 nI sz kk s1 hS za s2 hA zb s3 hB res pref cur suff hr rs s4 hI x x5 s5 hJ
    intro i hi
    exact (hJ.1.2 i (by rw [← hJ.1.1]; exact hi)).1
  case vc13.step.isTrue =>
    rename_i s0 h0 nI sz kk s1 hS za s2 hA zb s3 hB res pref cur suff hr rs s4 hI x x5 s5 hJ y s6 hY pref3 cur3 suff3 hr3 rs2 s7 hK hb rs3
    have hnI : nI = ((2 ^ k : Nat) : Int) := by show size a = _; simp only [size, hn]
    have hN : (2 : Nat) ^ k = nI.toNat := by rw [hnI, Int.toNat_natCast]
    have h1N : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hkk : kk = (k : Int) := by
      show get sz (nI - 1) = _
      rw [get_eq, show (nI - 1).toNat = 2 ^ k - 1 by omega, hS.2.1 _ (by omega), pc_full]
    obtain ⟨hcur, hlt⟩ := Proofs.Cpp.EulerianTrail.range_at hr
    have hlt : pref.length ≤ k := by omega
    subst hcur
    simp only [Int.toNat_natCast] at *
    obtain ⟨hcur3, hlt3⟩ := Proofs.Cpp.EulerianTrail.range_at hr3
    have hlt3 : pref3.length < 2 ^ k := by omega
    subst hcur3
    obtain ⟨hK, hc⟩ := hK
    try dsimp only at hK hc
    simp only [List.length_append, List.length_singleton]
    have hgs : get sz (pref3.length : Int) = (pc k pref3.length : Int) := by
      rw [get_eq, Int.toNat_natCast]; exact hS.2.1 _ hlt3
    have hb := of_decide_eq_true hb
    rw [hgs] at hb
    have hb : pc k pref3.length = pref.length := by exact_mod_cast hb
    obtain ⟨hJ, hc2⟩ := hJ
    have hl2 : (range 0 ((pref.length : Int) + 1)).length = pref.length + 1 := by rw [range_length]; omega
    try dsimp only at hJ hc2
    rw [hl2] at hJ
    refine ⟨vec_set hK hlt3 ?_ ?_, by omega⟩
    · rw [get_eq, Int.toNat_natCast]
      obtain ⟨y1, y2⟩ := hY.2.1 pref3.length (by rw [hJ.1]; exact hlt3)
      refine ⟨y1, ?_⟩
      rw [y2, if_pos (Or.inr ⟨hb, Nat.lt_succ_self _⟩)]
      exact ranked_inv _ _ _ (fun U hU => (hJ.2 U hU).2) hlt3 hb
    · intro U hU hne
      rw [if_congr (show (pc k U < pref.length ∨ pc k U = pref.length ∧ U < pref3.length) ↔
        (pc k U < pref.length ∨ pc k U = pref.length ∧ U < pref3.length + 1) by omega) rfl rfl]
  case vc14.step.isFalse =>
    rename_i s0 h0 nI sz kk s1 hS za s2 hA zb s3 hB res pref cur suff hr rs s4 hI x x5 s5 hJ y s6 hY pref3 cur3 suff3 hr3 rs2 s7 hK hb
    have hnI : nI = ((2 ^ k : Nat) : Int) := by show size a = _; simp only [size, hn]
    have hN : (2 : Nat) ^ k = nI.toNat := by rw [hnI, Int.toNat_natCast]
    have h1N : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hkk : kk = (k : Int) := by
      show get sz (nI - 1) = _
      rw [get_eq, show (nI - 1).toNat = 2 ^ k - 1 by omega, hS.2.1 _ (by omega), pc_full]
    obtain ⟨hcur, hlt⟩ := Proofs.Cpp.EulerianTrail.range_at hr
    have hlt : pref.length ≤ k := by omega
    subst hcur
    simp only [Int.toNat_natCast] at *
    obtain ⟨hcur3, hlt3⟩ := Proofs.Cpp.EulerianTrail.range_at hr3
    have hlt3 : pref3.length < 2 ^ k := by omega
    subst hcur3
    obtain ⟨hK, hc⟩ := hK
    try dsimp only at hK hc
    simp only [List.length_append, List.length_singleton]
    have hgs : get sz (pref3.length : Int) = (pc k pref3.length : Int) := by
      rw [get_eq, Int.toNat_natCast]; exact hS.2.1 _ hlt3
    have hb : pc k pref3.length ≠ pref.length := fun h => hb (decide_eq_true (by rw [hgs, h]))
    refine ⟨vec_congr hK (fun U hU => ?_), by omega⟩
    by_cases e : U = pref3.length
    · rw [e, if_congr (show (pc k pref3.length < pref.length ∨ pc k pref3.length = pref.length ∧ pref3.length < pref3.length) ↔
        (pc k pref3.length < pref.length ∨ pc k pref3.length = pref.length ∧ pref3.length < pref3.length + 1) by omega) rfl rfl]
    · rw [if_congr (show (pc k U < pref.length ∨ pc k U = pref.length ∧ U < pref3.length) ↔
        (pc k U < pref.length ∨ pc k U = pref.length ∧ U < pref3.length + 1) by omega) rfl rfl]
  case vc15.step.post.success.post.success.pre =>
    rename_i s0 h0 nI sz kk s1 hS za s2 hA zb s3 hB res pref cur suff hr rs s4 hI x x5 s5 hJ y s6 hY
    have hnI : nI = ((2 ^ k : Nat) : Int) := by show size a = _; simp only [size, hn]
    have hN : (2 : Nat) ^ k = nI.toNat := by rw [hnI, Int.toNat_natCast]
    have h1N : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hkk : kk = (k : Int) := by
      show get sz (nI - 1) = _
      rw [get_eq, show (nI - 1).toNat = 2 ^ k - 1 by omega, hS.2.1 _ (by omega), pc_full]
    obtain ⟨hcur, hlt⟩ := Proofs.Cpp.EulerianTrail.range_at hr
    have hlt : pref.length ≤ k := by omega
    subst hcur
    simp only [Int.toNat_natCast] at *
    exact ⟨vec_congr hI.1 (fun U _ => by simp), by simp⟩
  case vc16.step.post.success.post.success.post.success =>
    rename_i s0 h0 nI sz kk s1 hS za s2 hA zb s3 hB res pref cur suff hr rs s4 hI x x5 s5 hJ y s6 hY rs2 s7 hK
    have hnI : nI = ((2 ^ k : Nat) : Int) := by show size a = _; simp only [size, hn]
    have hN : (2 : Nat) ^ k = nI.toNat := by rw [hnI, Int.toNat_natCast]
    have h1N : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hkk : kk = (k : Int) := by
      show get sz (nI - 1) = _
      rw [get_eq, show (nI - 1).toNat = 2 ^ k - 1 by omega, hS.2.1 _ (by omega), pc_full]
    obtain ⟨hcur, hlt⟩ := Proofs.Cpp.EulerianTrail.range_at hr
    have hlt : pref.length ≤ k := by omega
    subst hcur
    simp only [Int.toNat_natCast] at *
    obtain ⟨hI, hc⟩ := hI
    obtain ⟨hJ, hc2⟩ := hJ
    obtain ⟨hK, hc3⟩ := hK
    obtain ⟨-, -, hc4⟩ := hY
    have hl : (range 0 nI).length = 2 ^ k := by rw [range_length, hnI]; omega
    have hl2 : (range 0 ((pref.length : Int) + 1)).length = pref.length + 1 := by rw [range_length]; omega
    try dsimp only at hI hc hJ hc2 hK hc3
    rw [hl] at hK hc3
    rw [hl2] at hJ hc2
    rw [hJ.1] at hc4
    simp only [List.length_append, List.length_singleton]
    refine ⟨vec_congr hK (fun U hU => ?_), ?_⟩
    · rw [if_congr (show pc k U < pref.length + 1 ↔ pc k U < pref.length ∨ pc k U = pref.length ∧ U < 2 ^ k by omega)
        rfl rfl]
    · have g : (pref.length + 1) * (2 ^ k + 1) ≤ (k + 1) * (2 ^ k + 1) := Nat.mul_le_mul_right _ (by omega)
      have e : (2 * k + 5) * (2 ^ k + 1) = 2 * ((k + 1) * (2 ^ k + 1)) + 3 * (2 ^ k + 1) := by ring
      rw [Nat.add_mul pref.length 1 ((2 * k + 5) * (2 ^ k + 1)), Nat.one_mul]
      omega
  case vc19.post.success.post.success.post.success.pre =>
    rename_i s0 h0 nI sz kk s1 hS za s2 hA zb s3 hB res
    have hnI : nI = ((2 ^ k : Nat) : Int) := by show size a = _; simp only [size, hn]
    have hN : (2 : Nat) ^ k = nI.toNat := by rw [hnI, Int.toNat_natCast]
    have h1N : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hkk : kk = (k : Int) := by
      show get sz (nI - 1) = _
      rw [get_eq, show (nI - 1).toNat = 2 ^ k - 1 by omega, hS.2.1 _ (by omega), pc_full]
    exact ⟨vec_congr (vec_zero hz0 hnI) (fun U _ => by simp), by rw [← hN]; simp⟩
  case vc20.post.success.post.success.post.success.post.success =>
    rename_i s0 h0 nI sz kk s1 hS za s2 hA zb s3 hB res r s4 hI
    have hnI : nI = ((2 ^ k : Nat) : Int) := by show size a = _; simp only [size, hn]
    have hN : (2 : Nat) ^ k = nI.toNat := by rw [hnI, Int.toNat_natCast]
    have h1N : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hkk : kk = (k : Int) := by
      show get sz (nI - 1) = _
      rw [get_eq, show (nI - 1).toNat = 2 ^ k - 1 by omega, hS.2.1 _ (by omega), pc_full]
    obtain ⟨hI, hc⟩ := hI
    have hl : (range 0 (kk + 1)).length = k + 1 := by rw [range_length, hkk]; omega
    try dsimp only at hI hc
    rw [hl] at hI hc
    refine ⟨vec_congr hI (fun U _ => by rw [if_pos (by have := pc_le k U; omega)]), ?_⟩
    have c1 := hS.2.2
    have c2 := hA.2.2
    have c3 := hB.2.2
    have e1 : (k + 1) * ((2 * k + 5) * (2 ^ k + 1)) = (2 * (k * k) + 7 * k + 5) * (2 ^ k + 1) := by ring
    have e2 : (k + 1) * ((k + 5) * (2 ^ k + 1)) = (k * k + 6 * k + 5) * (2 ^ k + 1) := by ring
    have e3 : (4 * (k * k) + 19 * k + 19) * (2 ^ k + 1) ≤ 4 * (k + 3) * (k + 3) * (2 ^ k + 1) :=
      Nat.mul_le_mul_right _ (by nlinarith)
    have e4 : (4 * (k * k) + 19 * k + 19) * (2 ^ k + 1) = 2 * ((k * k + 6 * k + 5) * (2 ^ k + 1)) +
      (2 * (k * k) + 7 * k + 5) * (2 ^ k + 1) + 4 * (2 ^ k + 1) := by ring
    omega
  all_goals simp

/-! ## Instances -/

/-- `T = Int`. -/
theorem subset_convolution_int (a b : Array Int) (k : Nat) (hk : k < 30) (hn : a.size = 2 ^ k) (hn2 : b.size = 2 ^ k)
    (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.subset_convolution a b
    ⦃⇓ r c => ⌜r.size = 2 ^ k ∧ (∀ S < 2 ^ k, r[S]! = disj k (fun U => a[U]!) (fun U => b[U]!) S) ∧
      c ≤ t0 + 4 * (k + 3) * (k + 3) * (2 ^ k + 1)⌝⦄ := by
  have h := subset_convolution_spec (fun _ => True) id rep_int ⟨trivial, rfl⟩ a b k hk hn hn2 (fun _ _ => trivial)
    (fun _ _ => trivial) t0
  mvcgen [h]
  exact fun h1 h2 => ⟨h1.1, fun S hS => (h1.2 S hS).2, h2⟩

/-- The zero of `cp::ModInt`, as `subset_convolution_spec` needs it. -/
theorem zero_modint {m : UInt32} [TemplateConstraint ((2 : UInt32) ≤ m)] :
    Proofs.Cpp.Convolution.V (0 : cp.ModInt m) ∧ Proofs.Cpp.Convolution.z (0 : cp.ModInt m) = 0 := by
  have h := Proofs.Cpp.Convolution.intCast_spec (m := m) 0
  exact ⟨h.1, h.2.trans (by simp)⟩

end Proofs.Cpp.SubsetConvolution
