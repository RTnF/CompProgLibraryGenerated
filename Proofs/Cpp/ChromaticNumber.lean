import Proofs.Cpp.Gen.ChromaticNumber
import Proofs.Math.ChromaticMath
import Proofs.Cpp.MinimumArborescence
import Proofs.Cpp.BitwiseConvolution
import Proofs.Cpp.NearestSmaller

/-! # `chromatic_number` (library/graph/chromatic_number.hpp)

A table of sets is an array of zeros and ones (`Enc`). `Tab` is the state of the doublings, and
`chromatic_number_spec`: the result is the chromatic number, in `O(2^n n log n + m)` steps. -/

open Std.Do Proofs.Cpp Proofs.Cpp.Gen Proofs.Math.Chromatic
open Proofs.Cpp.MinimumArborescence (rget rset rrep size_nat)
open Proofs.Cpp.EulerianTrail (range_at)

namespace Proofs.Cpp.ChromaticNumber

theorem shl_one (p : Nat) : shl 1 (p : Int) = ((2 ^ p : Nat) : Int) := by simp [shl]

/-- `E u v`: one of the first `k` edges is from `u` to `v`. -/
def EE (fr to_ : Array Int) (k u v : Nat) : Prop := ∃ e < k, fr[e]! = (u : Int) ∧ to_[e]! = (v : Int)

/-- The elements of `adj` are the bitmasks of the relation `R`. -/
def Msk (n : Nat) (R : Nat → Nat → Prop) (adj : Array Int) : Prop :=
  adj.size = n ∧ ∀ v < n, ∃ A : Nat, adj[v]! = (A : Int) ∧ ∀ u, A.testBit u = true ↔ R v u

theorem msk_set {n a b : Nat} {R R' : Nat → Nat → Prop} {adj : Array Int} (h : Msk n R adj) (ha : a < n)
    (hR : ∀ v u, R' v u ↔ R v u ∨ (v = a ∧ u = b)) :
    Msk n R' (set adj (a : Int) (lor (get adj (a : Int)) (shl 1 (b : Int)))) := by
  refine ⟨by simp [h.1], fun v hv => ?_⟩
  rw [rset (by rw [h.1]; exact ha)]
  obtain ⟨A, h1, h2⟩ := h.2 v hv
  by_cases c : v = a
  · subst c
    refine ⟨A ||| 2 ^ b, ?_, fun u => ?_⟩
    · rw [ite_eq_left rfl, rget, h1, shl_one]; rfl
    · rw [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq, h2, hR, @eq_comm _ b u]
      simp
  · refine ⟨A, by rw [ite_eq_right c, h1], fun u => ?_⟩
    rw [h2, hR]; simp [c]

/-- `f` is the table of the sets with `P`. -/
def Enc (N : Nat) (P : Nat → Prop) (f : Array Int) : Prop :=
  f.size = N ∧ ∀ S < N, (P S → f[S]! = 1) ∧ (¬ P S → f[S]! = 0)

theorem Enc.congr {N : Nat} {P Q : Nat → Prop} {f : Array Int} (h : Enc N P f) (e : ∀ S < N, (P S ↔ Q S)) : Enc N Q f :=
  ⟨h.1, fun S hS => ⟨fun q => (h.2 S hS).1 ((e S hS).mpr q), fun q => (h.2 S hS).2 fun p => q ((e S hS).mp p)⟩⟩

theorem Enc.zero_iff {N S : Nat} {P : Nat → Prop} {f : Array Int} (h : Enc N P f) (hS : S < N) : f[S]! = 0 ↔ ¬ P S := by
  constructor
  · intro c p; rw [(h.2 S hS).1 p] at c; omega
  · exact (h.2 S hS).2

/-- The edges join vertices less than `n`, and not a vertex and itself. -/
structure Graph (n m : Nat) (fr to_ : Array Int) : Prop where
  fs : fr.size = m
  ts : to_.size = m
  f0 : ∀ e < m, 0 ≤ fr[e]! ∧ fr[e]! < n
  t0 : ∀ e < m, 0 ≤ to_[e]! ∧ to_[e]! < n
  ne : ∀ e < m, fr[e]! ≠ to_[e]!

variable {n m : Nat} {fr to_ : Array Int}

theorem Graph.irr (hG : Graph n m fr to_) (v : Nat) : ¬ EE fr to_ m v v := fun ⟨e, he, h1, h2⟩ =>
  hG.ne e he (h1.trans h2.symm)

theorem adjacency_spec (hG : Graph n m fr to_) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.adjacency_masks (n : Int) fr to_
    ⦃⇓ r c => ⌜Msk n (fun v u => EE fr to_ m u v ∨ EE fr to_ m v u) r ∧ c = t0 + 1 + 2 * n + m⌝⦄ := by
  have hz : size fr = (m : Int) := size_nat hG.fs
  mvcgen [cp.adjacency_masks]
  case inv1 =>
    exact ⇓⟨xs, adj⟩ c => ⌜Msk n (fun v u => EE fr to_ xs.prefix.length u v ∨ EE fr to_ xs.prefix.length v u) adj ∧
      c = t0 + 1 + n + xs.prefix.length⌝
  case vc1.step =>
    rename_i s0 h0 mm t1 adj0 pref cur suff hr adj s hI adj1 adj2
    obtain ⟨h1, h2⟩ := hI
    obtain ⟨rfl, hl⟩ := range_at hr
    have hl : pref.length < (size fr).toNat := hl
    rw [hz, Int.toNat_natCast] at hl
    dsimp only at h1 h2
    obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (hG.f0 _ hl).1
    obtain ⟨b, hb⟩ := Int.eq_ofNat_of_zero_le (hG.t0 _ hl).1
    have ha2 := (hG.f0 _ hl).2
    have hb2 := (hG.t0 _ hl).2
    have e1 : adj2 = set adj1 (b : Int) (lor (get adj1 (b : Int)) (shl 1 (a : Int))) := by
      show set adj1 (get to_ _) (lor (get adj1 (get to_ _)) (shl 1 (get fr _))) = _
      rw [rget, rget, ha, hb]
    have e2 : adj1 = set adj (a : Int) (lor (get adj (a : Int)) (shl 1 (b : Int))) := by
      show set adj (get fr _) (lor (get adj (get fr _)) (shl 1 (get to_ _))) = _
      rw [rget, rget, ha, hb]
    refine ⟨?_, by simp only [List.length_append, List.length_singleton]; omega⟩
    simp only [List.length_append, List.length_singleton]
    show Msk n _ adj2
    rw [e1, e2]
    have key : ∀ u v, EE fr to_ (pref.length + 1) u v ↔ EE fr to_ pref.length u v ∨ (u = a ∧ v = b) := fun u v => by
      constructor
      · rintro ⟨e, he, p, q⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp he with he | rfl
        · exact Or.inl ⟨e, he, p, q⟩
        · exact Or.inr ⟨by omega, by omega⟩
      · rintro (⟨e, he, p, q⟩ | ⟨rfl, rfl⟩)
        · exact ⟨e, by omega, p, q⟩
        · exact ⟨pref.length, by omega, ha, hb⟩
    refine msk_set (msk_set h1 (by omega) fun v u => Iff.rfl) (by omega) fun v u => ?_
    rw [key, key]
    constructor
    · rintro ((h | h) | (h | h))
      · exact Or.inl (Or.inl (Or.inl h))
      · exact Or.inr ⟨h.2, h.1⟩
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inl (Or.inr h)
    · rintro (((h | h) | h) | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · exact Or.inl (Or.inr ⟨h.2, h.1⟩)
  case vc2.pre =>
    rename_i s0 h0 mm t1 adj0
    refine ⟨⟨?_, fun v hv => ⟨0, ?_, fun u => ?_⟩⟩, ?_⟩
    · show (Cpp.replicate (n : Int) 0).size = n
      simp [Cpp.replicate]
    · show (Cpp.replicate (n : Int) (0 : Int))[v]! = _
      rw [rrep hv]; rfl
    · simp [EE]
    · show s0 + 1 + (n : Int).toNat = _
      simp [h0]
  case vc3.post.success =>
    rename_i s0 h0 mm t1 adj0 r s hI
    obtain ⟨h1, h2⟩ := hI
    have hl : (range 0 mm).length = m := by rw [range_length]; show (size fr - 0).toNat = m; omega
    dsimp only at h1 h2
    rw [hl] at h1 h2
    exact ⟨h1, by rw [h1.1]; omega⟩
  all_goals first | exact ExceptConds.entails_false | simp

theorem independent_spec {adj : Array Int} {E : Nat → Nat → Prop} (hE : ∀ v, ¬ E v v)
    (hA : Msk n (fun v u => E u v ∨ E v u) adj) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.independent_sets (n : Int) adj
    ⦃⇓ r c => ⌜Enc (2 ^ n) (Colr E 1) r ∧ c ≤ t0 + n + 3 * 2 ^ n⌝⦄ := by
  mvcgen [cp.independent_sets]
  case inv1 =>
    exact ⇓⟨xs, ind⟩ c => ⌜ind.size = 2 ^ n ∧ (∀ S < 2 ^ xs.prefix.length, (Colr E 1 S → ind[S]! = 1) ∧
      (¬ Colr E 1 S → ind[S]! = 0)) ∧ c + 1 = t0 + 1 + 2 ^ n + xs.prefix.length + 2 ^ xs.prefix.length⌝
  case inv2 =>
    rename_i pref cur suff hr ind s hI
    exact ⇓⟨xs, ind⟩ c => ⌜ind.size = 2 ^ n ∧ (∀ S < 2 ^ pref.length + xs.prefix.length, (Colr E 1 S → ind[S]! = 1) ∧
      (¬ Colr E 1 S → ind[S]! = 0)) ∧ c = s + 1 + xs.prefix.length⌝
  case vc1.step =>
    rename_i s0 h0 t1 ind0 ind1 pref cur suff hr ind s hI pref2 cur2 suff2 hr2 ind2 s2 hI2 ind3
    obtain ⟨h1, h2, h3⟩ := hI2
    obtain ⟨rfl, hl⟩ := range_at hr
    rw [Int.toNat_natCast] at hl
    obtain ⟨rfl, hl2⟩ := range_at hr2
    rw [shl_one, Int.toNat_natCast] at hl2
    dsimp only at h1 h2 h3
    have hp : 2 ^ (pref.length + 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hl
    rw [pow_succ] at hp
    have e : ind3 = set ind2 ((2 ^ pref.length + pref2.length : Nat) : Int)
        (if (decide ((land (get adj (pref.length : Int)) (pref2.length : Int)) = 0)) then (get ind2 (pref2.length : Int)) else 0) := by
      show set ind2 (shl 1 (pref.length : Int) + (pref2.length : Int)) _ = _
      rw [shl_one]; push_cast; rfl
    obtain ⟨A, hA1, hA2⟩ := hA.2 _ hl
    have hst := ind_step hl2 (hE pref.length) hA2
    have hland : land (get adj (pref.length : Int)) (pref2.length : Int) = ((A &&& pref2.length : Nat) : Int) := by
      rw [rget, hA1]; rfl
    refine ⟨by show ind3.size = _; rw [e]; simp [h1], ?_, by simp only [List.length_append, List.length_singleton]; omega⟩
    simp only [List.length_append, List.length_singleton]
    intro S hS
    show (_ → ind3[S]! = 1) ∧ (_ → ind3[S]! = 0)
    rw [e, rset (by omega), hland, rget]
    by_cases c : S = 2 ^ pref.length + pref2.length
    · rw [ite_eq_left c, c, hst]
      have := h2 pref2.length (by omega)
      by_cases d : A &&& pref2.length = 0
      · simp only [d, Nat.cast_zero, decide_true, if_true, true_and]; exact this
      · have d' : ¬ ((A &&& pref2.length : Nat) : Int) = 0 := by omega
        rw [decide_eq_false d']
        exact ⟨fun h => absurd h.1 d, fun _ => rfl⟩
    · rw [ite_eq_right c]; exact h2 S (by omega)
  case vc2.step.pre =>
    rename_i s0 h0 t1 ind0 ind1 pref cur suff hr ind s hI
    obtain ⟨h1, h2, h3⟩ := hI
    exact ⟨h1, h2, rfl⟩
  case vc3.step.post.success =>
    rename_i s0 h0 t1 ind0 ind1 pref cur suff hr ind s hI r s2 hI2
    obtain ⟨h1, h2, h3⟩ := hI
    obtain ⟨g1, g2, g3⟩ := hI2
    obtain ⟨rfl, hl⟩ := range_at hr
    have hl2 : (range 0 (shl 1 (pref.length : Int))).length = 2 ^ pref.length := by
      rw [range_length, shl_one, Int.sub_zero, Int.toNat_natCast]
    dsimp only at h1 h2 h3 g1 g2 g3
    rw [hl2] at g2 g3
    refine ⟨g1, ?_, ?_⟩
    · simp only [List.length_append, List.length_singleton, pow_succ]
      intro S hS; exact g2 S (by omega)
    · simp only [List.length_append, List.length_singleton, pow_succ]
      have g3 : s2 = s + 1 + 2 ^ pref.length := g3
      have h3 : s + 1 = t0 + 1 + 2 ^ n + pref.length + 2 ^ pref.length := h3
      show s2 + 1 = _
      omega
  case vc5.pre =>
    rename_i s0 h0 t1 ind0 ind1
    have hp := Nat.two_pow_pos n
    have e : ind1 = set (Cpp.replicate ((2 ^ n : Nat) : Int) (0 : Int)) ((0 : Nat) : Int) 1 := by
      show set (Cpp.replicate (shl 1 (n : Int)) (0 : Int)) 0 1 = _
      rw [shl_one]; rfl
    refine ⟨by show ind1.size = _; rw [e]; simp [Cpp.replicate]; exact_mod_cast Int.toNat_natCast (2 ^ n), fun S hS => ?_, ?_⟩
    · have hS : S = 0 := by simpa using hS
      subst hS
      refine ⟨fun _ => ?_, fun h => absurd (colr_empty 1) h⟩
      show ind1[0]! = 1
      rw [e, rset (by simp [Cpp.replicate]), ite_eq_left rfl]
    · show s0 + 1 + (shl 1 (n : Int)).toNat + 1 = t0 + 1 + 2 ^ n + 0 + 2 ^ 0
      rw [shl_one, Int.toNat_natCast, h0]; omega
  case vc6.post.success =>
    rename_i s0 h0 t1 ind0 ind1 r s hI
    obtain ⟨h1, h2, h3⟩ := hI
    have hl : (range 0 (n : Int)).length = n := by rw [range_length]; omega
    dsimp only at h1 h2 h3
    rw [hl] at h2 h3
    exact ⟨⟨h1, h2⟩, by rw [h1]; omega⟩
  all_goals first | exact ExceptConds.entails_false | simp

/-- The steps of `union_sets`. -/
def W (n : Nat) : Nat := 8 + 4 * (n + 2) * (2 ^ n + 1) + 2 * 2 ^ n

theorem union_spec {f g : Array Int} {P Q : Nat → Prop} (hn : n < 30) (hf : Enc (2 ^ n) P f) (hg : Enc (2 ^ n) Q g)
    (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.union_sets f g
    ⦃⇓ r c => ⌜Enc (2 ^ n) (fun S => ∃ U V, P U ∧ Q V ∧ U ||| V = S) r ∧ c ≤ t0 + W n⌝⦄ := by
  have hO := Proofs.Cpp.BitwiseConvolution.or_convolution_spec (T := Int) (R := Int) (fun _ => True) id
    Proofs.Cpp.BitwiseConvolution.rep_int f g n hn hf.1 hg.1 (fun _ _ => trivial) (fun _ _ => trivial)
  mvcgen [cp.union_sets, hO]
  case inv1 =>
    rename_i s0 h0 r sz c hr
    exact ⇓⟨xs, h⟩ c' => ⌜h.size = 2 ^ n ∧ (∀ S < 2 ^ n, h[S]! = if S < xs.prefix.length then
      (if r[S]! = 0 then 0 else 1) else r[S]!) ∧ c' = c + xs.prefix.length⌝
  case vc1.step =>
    rename_i s0 h0 r sz c hr pref cur suff hr' h s hI h'
    obtain ⟨h1, h2, h3⟩ := hI
    obtain ⟨rfl, hl⟩ := range_at hr'
    have hl : pref.length < (size r).toNat := hl
    rw [size_nat (hr.1.trans hf.1), Int.toNat_natCast] at hl
    dsimp only at h1 h2 h3
    refine ⟨?_, fun S hS => ?_, by simp only [List.length_append, List.length_singleton]; omega⟩
    · show (set h _ _).size = _
      simp [h1]
    · show (set h (pref.length : Int) (if decide (get h (pref.length : Int) = 0) then 0 else 1))[S]! = _
      simp only [List.length_append, List.length_singleton]
      rw [rset (by omega), rget]
      by_cases c : S = pref.length
      · subst c
        have h2 := h2 _ hl
        simp only [lt_irrefl, ite_false] at h2
        rw [h2]
        simp
      · rw [ite_eq_right c, h2 S hS]
        by_cases d : S < pref.length
        · rw [ite_eq_left d, ite_eq_left (show S < pref.length + 1 by omega)]
        · rw [ite_eq_right d, ite_eq_right (show ¬ S < pref.length + 1 by omega)]
  case vc2.post.success.pre =>
    rename_i s0 h0 r sz c hr
    exact ⟨hr.1.trans hf.1, fun S hS => by simp, by simp⟩
  case vc3.post.success.post.success =>
    rename_i s0 h0 r sz c hr r' s hI
    obtain ⟨h1, h2, h3⟩ := hI
    obtain ⟨g1, g2, g3⟩ := hr
    have hl : (range 0 sz).length = 2 ^ n := by
      rw [range_length]; show (size r - 0).toNat = _
      rw [size_nat (g1.trans hf.1)]; omega
    dsimp only at h1 h2 h3
    rw [hl] at h2 h3
    rw [hf.1] at g1 g2 g3
    refine ⟨⟨h1, fun S hS => ?_⟩, by
      have g3 : c ≤ t0 + 1 + 7 + 4 * (n + 2) * (2 ^ n + 1) := by rw [← h0]; exact g3
      have h3 : s = c + 2 ^ n := h3
      rw [h1]; unfold W
      generalize 4 * (n + 2) * (2 ^ n + 1) = X at *
      generalize 2 ^ n = Y at *
      omega⟩
    have hv : r[S]! = Proofs.BitwiseMath.conv (2 ^ n) (· ||| ·) (fun U => f[U]!) (fun U => g[U]!) S := (g2 S hS).2
    have hc := conv_pos (f := fun U => f[U]!) (g := fun U => g[U]!) hf.2 hg.2 S
    rw [← hv] at hc
    rw [h2 S hS, ite_eq_left hS]
    have hi : (∃ U V, U < 2 ^ n ∧ V < 2 ^ n ∧ P U ∧ Q V ∧ U ||| V = S) ↔ ∃ U V, P U ∧ Q V ∧ U ||| V = S :=
      ⟨fun ⟨U, V, _, _, a, b, c⟩ => ⟨U, V, a, b, c⟩, fun ⟨U, V, a, b, c⟩ =>
        ⟨U, V, (or_sub_lt hS c).1, (or_sub_lt hS c).2, a, b, c⟩⟩
    rw [hi] at hc
    exact ⟨fun p => ite_eq_right (hc.mpr p), fun p => ite_eq_left (by by_contra q; exact p (hc.mp q))⟩
  all_goals first | exact ExceptConds.entails_false | simp

theorem get_push {T : Type} [Inhabited T] (a : Array T) (x : T) (i : Nat) :
    (a.push x)[i]! = if i = a.size then x else a[i]! := by
  by_cases c : i = a.size
  · subst c; simp
  · rw [ite_eq_right c]
    simp only [getElem!_def, Array.getElem?_push, ite_eq_right c]

/-- The sets of a table. -/
def In (f : Array Int) (S : Nat) : Prop := f[S]! ≠ 0

theorem Enc.tab {N : Nat} {P : Nat → Prop} {f : Array Int} (h : Enc N P f) : Enc N (In f) f :=
  h.congr fun S hS => by unfold In; rw [Ne, h.zero_iff hS, not_not]

theorem Enc.colr {E : Nat → Nat → Prop} {a b : Nat} {f g r : Array Int} (hf : Enc (2 ^ n) (Colr E a) f)
    (hg : Enc (2 ^ n) (Colr E b) g) (hr : Enc (2 ^ n) (fun S => ∃ U V, In f U ∧ In g V ∧ U ||| V = S) r) :
    Enc (2 ^ n) (Colr E (a + b)) r := by
  refine hr.congr fun S hS => ?_
  rw [colr_add]
  refine exists_congr fun U => exists_congr fun V => ?_
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> obtain ⟨hU, hV⟩ := or_sub_lt hS h3
  · unfold In at h1 h2
    rw [Ne, hf.zero_iff hU, not_not] at h1
    rw [Ne, hg.zero_iff hV, not_not] at h2
    exact ⟨h1, h2, h3⟩
  · unfold In
    rw [Ne, hf.zero_iff hU, not_not, Ne, hg.zero_iff hV, not_not]
    exact ⟨h1, h2, h3⟩

/-- The state of the doublings: the tables of `2 ^ i` colors, `i <= t`; `2 ^ (t - 1)` colors are not enough. -/
def Tab (n : Nat) (E : Nat → Nat → Prop) (t : Nat) (power : Array (Array Int)) : Prop :=
  power.size = t + 1 ∧ (∀ i ≤ t, Enc (2 ^ n) (Colr E (2 ^ i)) power[i]!) ∧ (t = 0 ∨ ¬ Colr E (2 ^ (t - 1)) (2 ^ n - 1))

theorem full_lt (n : Nat) : 2 ^ n - 1 < 2 ^ n := by have := Nat.two_pow_pos n; omega

theorem full_cast (n : Nat) : shl 1 (n : Int) - 1 = ((2 ^ n - 1 : Nat) : Int) := by
  rw [shl_one]; have := Nat.two_pow_pos n; omega

theorem Tab.log {E : Nat → Nat → Prop} {t : Nat} {power : Array (Array Int)} (h : Tab n E t power)
    (hE : ∀ v, ¬ E v v) : t ≤ Nat.log2 n + 1 := by
  refine le_log (h.2.2.imp id fun c => ?_)
  by_contra hc
  exact c (colr_big (by omega) hE)

theorem cost_le {n N L t c t0 m : Nat} (hn : 1 ≤ n) (hN : 2 ≤ N) (ht : t ≤ L + 1)
    (h : c ≤ t0 + 4 + 3 * n + m + 4 * N + t * (2 * (8 + 4 * (n + 2) * (N + 1) + 2 * N) + 3 + N)) :
    c ≤ t0 + m + 24 * (n + 2) * N * (L + 2) := by
  have e1 : 24 * (n + 2) * N = 24 * ((n + 2) * N) := Nat.mul_assoc _ _ _
  have e2 : 4 * (n + 2) * (N + 1) = 4 * ((n + 2) * N) + 4 * (n + 2) := by rw [Nat.mul_add, Nat.mul_one, Nat.mul_assoc]
  have x1 : 3 * N ≤ (n + 2) * N := Nat.mul_le_mul_right _ (by omega)
  have x2 : (n + 2) * 2 ≤ (n + 2) * N := Nat.mul_le_mul_left _ hN
  rw [e2] at h
  rw [e1]
  generalize (n + 2) * N = X at *
  have h1 : t * (2 * (8 + (4 * X + 4 * (n + 2)) + 2 * N) + 3 + N) ≤ (L + 1) * (18 * X) :=
    Nat.mul_le_mul ht (by omega)
  have h2 : 24 * X * (L + 2) = 24 * ((L + 1) * X) + 24 * X := by ring
  have h3 : (L + 1) * (18 * X) = 18 * ((L + 1) * X) := by ring
  rw [h3] at h1
  rw [h2]
  omega

/-- The vertices can be colored by `k` colors such that the ends of every edge have different ones. -/
def Colorable (n m : Nat) (fr to_ : Array Int) (k : Nat) : Prop :=
  ∃ f : Nat → Nat, (∀ v < n, f v < k) ∧ ∀ e < m, f (fr[e]!).toNat ≠ f (to_[e]!).toNat

theorem colorable_iff (hG : Graph n m fr to_) (k : Nat) :
    Colorable n m fr to_ k ↔ Colr (EE fr to_ m) k (2 ^ n - 1) := by
  rw [colr_full]
  refine exists_congr fun f => and_congr_right fun _ => ⟨?_, fun h e he => ?_⟩
  · rintro h u v ⟨e, he, h1, h2⟩ - -
    have := h e he
    rwa [h1, h2, Int.toNat_natCast, Int.toNat_natCast] at this
  · have a := hG.f0 e he
    have b := hG.t0 e he
    exact h _ _ ⟨e, he, by omega, by omega⟩ (by omega) (by omega)

/-- The result is the chromatic number: that number of colors is enough, and less is not. -/
theorem chromatic_number_spec (hn : n < 30) (hG : Graph n m fr to_) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.chromatic_number (n : Int) fr to_
    ⦃⇓ r c => ⌜(∃ k : Nat, r = (k : Int) ∧ Colorable n m fr to_ k ∧ ∀ j < k, ¬ Colorable n m fr to_ j) ∧
      c ≤ t0 + m + 24 * (n + 2) * 2 ^ n * (Nat.log2 n + 2)⌝⦄ := by
  simp only [colorable_iff hG]
  have hU := fun (f g : Array Int) (hf : Enc (2 ^ n) (In f) f) (hg : Enc (2 ^ n) (In g) g) => union_spec hn hf hg
  have hI := fun (a : Array Int) (h : Msk n (fun v u => EE fr to_ m u v ∨ EE fr to_ m v u) a) => independent_spec hG.irr h
  have hAd := adjacency_spec hG
  mvcgen [cp.chromatic_number, hAd, hI, hU]
  case vc3.inv =>
    rename_i s0 h0 nn hn0 fl p0 r1 s1 h1 r2 s2 h2 p1
    exact ⟨fun st c => ⌜∃ t : Nat, st.2 = (t : Int) ∧ Tab n (EE fr to_ m) t st.1 ∧ c ≤ s2 + 1 + t * (W n + 2)⌝,
      fun st c => ⌜∃ t : Nat, st.2 = (t : Int) ∧ Tab n (EE fr to_ m) t st.1 ∧ Colr (EE fr to_ m) (2 ^ t) (2 ^ n - 1) ∧
        c ≤ s2 + 2 + t * (W n + 2)⌝,
      fun st => ((n : Int) + 2 - st.2).toNat⟩
  case inv1 =>
    rename_i s0 h0 nn hn0 fl p0 r1 s1 h1 r2 s2 h2 p1 pt pw tp t4 s3 h3 cu0 cu1
    exact ⇓⟨xs, cu, tot⟩ c => ⌜∃ a : Nat, tot = (a : Int) ∧ Enc (2 ^ n) (Colr (EE fr to_ m) a) cu ∧
      ¬ Colr (EE fr to_ m) a (2 ^ n - 1) ∧ Colr (EE fr to_ m) (a + 2 ^ (tp.toNat - xs.prefix.length)) (2 ^ n - 1) ∧
      c ≤ s3 + 2 ^ n + xs.prefix.length * (1 + W n + 2 ^ n)⌝
  case vc1.isTrue =>
    rename_i s0 h0 nn hn0
    have hn0 : nn = 0 := by simpa using hn0
    have hn0 : n = 0 := by have : nn = (n : Int) := rfl; omega
    subst hn0
    exact ⟨⟨0, rfl, colr_empty 0, fun j hj => absurd hj (Nat.not_lt_zero _)⟩, by omega⟩
  case vc2.h =>
    rename_i s0 h0 nn hn0 fl p0 r1 s1 h1
    exact h1.1
  case vc4.step.isTrue =>
    rename_i s0 h0 nn hn0 fl p0 r1 s1 h1 r2 s2 h2 p1 b pw tp s hI hc
    obtain ⟨t, g1, g2, g3⟩ := hI
    have hc : get (get pw tp) fl ≠ 0 := by simpa using hc
    rw [show fl = _ from full_cast n, show tp = (t : Int) from g1, get_eq, get_eq, Int.toNat_natCast, Int.toNat_natCast] at hc
    refine ⟨t, g1, g2, ?_, by omega⟩
    by_contra hh
    exact hc (((g2.2.1 t le_rfl).zero_iff (full_lt n)).mpr hh)
  case vc5.hf =>
    rename_i s0 h0 nn hn0 fl p0 r1 s1 h1 r2 s2 h2 p1 b pw tp s hI hc
    obtain ⟨t, g1, g2, g3⟩ := hI
    rw [show tp = (t : Int) from g1, get_eq, Int.toNat_natCast]
    exact (g2.2.1 t le_rfl).tab
  case vc6.hg =>
    rename_i s0 h0 nn hn0 fl p0 r1 s1 h1 r2 s2 h2 p1 b pw tp s hI hc
    obtain ⟨t, g1, g2, g3⟩ := hI
    rw [show tp = (t : Int) from g1, get_eq, Int.toNat_natCast]
    exact (g2.2.1 t le_rfl).tab
  case vc7.step.isFalse.post.success =>
    rename_i s0 h0 nn hn0 fl p0 r1 s1 h1 r2 s2 h2 p1 b pw tp s hI hc r s' hr pw2 tp2
    obtain ⟨t, g1, g2, g3⟩ := hI
    have g1 : tp = (t : Int) := g1
    have hc : get (get pw tp) fl = 0 := by simpa using hc
    rw [show fl = _ from full_cast n, g1, get_eq, get_eq, Int.toNat_natCast, Int.toNat_natCast] at hc
    have hno := ((g2.2.1 t le_rfl).zero_iff (full_lt n)).mp hc
    have hlt : 2 ^ t < n := by
      by_contra hh
      exact hno (colr_big (by omega) hG.irr)
    have htn : t < n := lt_trans Nat.lt_two_pow_self hlt
    obtain ⟨q1, q2⟩ := hr
    rw [g1, get_eq, Int.toNat_natCast] at q1
    have q3 := (g2.2.1 t le_rfl).colr (g2.2.1 t le_rfl) q1
    have hp2 : pw2 = pw.push r := rfl
    have ht2 : tp2 = tp + 1 := rfl
    have hsz : pw.size = t + 1 := g2.1
    refine ⟨⟨t + 1, ?_, ⟨?_, fun i hi => ?_, Or.inr hno⟩, ?_⟩, ?_⟩
    · show tp2 = _
      rw [ht2, g1]; rfl
    · show pw2.size = _
      rw [hp2, Array.size_push, hsz]
    · show Enc _ _ pw2[i]!
      rw [hp2, get_push, hsz]
      by_cases c : i = t + 1
      · rw [ite_eq_left c, c, pow_succ, Nat.mul_two]; exact q3
      · rw [ite_eq_right c]; exact g2.2.1 i (by omega)
    · rw [Nat.add_mul, Nat.one_mul]; omega
    · show ((n : Int) + 2 - tp2).toNat < ((n : Int) + 2 - tp).toNat
      omega
  case vc8.isFalse.post.success.post.success.pre =>
    rename_i s0 h0 nn hn0 fl p0 r1 s1 h1 r2 s2 h2 p1
    refine ⟨⟨0, rfl, ⟨rfl, fun i hi => ?_, Or.inl rfl⟩, by omega⟩, ?_⟩
    · have : i = 0 := by omega
      subst this
      exact h2.1
    · show ((n : Int) + 2 - 0).toNat < fuel
      simp only [fuel]; omega
  case vc9.hf =>
    rename_i s0 h0 nn hn0 fl p0 r1 s1 h1 r2 s2 h2 p1 pt pw tp t4 s3 h3 cu0 cu1 pref i suff hr b cu tot s hI
    obtain ⟨a, g1, g2, g3⟩ := hI
    exact g2.tab
  case vc10.hg =>
    rename_i s0 h0 nn hn0 fl p0 r1 s1 h1 r2 s2 h2 p1 pt pw tp t4 s3 h3 cu0 cu1 pref i suff hr b cu tot s hI
    obtain ⟨t, f1, f2, f3, f4⟩ := h3
    obtain ⟨hi, hl⟩ := Proofs.Cpp.NearestSmaller.rangeDown_cursor hr
    have f1 : tp = (t : Int) := f1
    rw [show i = ((t - 1 - pref.length : Nat) : Int) by omega, get_eq, Int.toNat_natCast]
    exact (f2.2.1 _ (by omega)).tab
  case vc11.step.post.success.isTrue =>
    rename_i s0 h0 nn hn0 fl p0 r1 s1 h1 r2 s2 h2 p1 pt pw tp t4 s3 h3 cu0 cu1 pref i suff hr b cu tot s hI r hc s' hq tot2
    obtain ⟨t, f1, f2, f3, f4⟩ := h3
    obtain ⟨a, g1, g2, g3, g4, g5⟩ := hI
    obtain ⟨hi, hl⟩ := Proofs.Cpp.NearestSmaller.rangeDown_cursor hr
    have f1 : tp = (t : Int) := f1
    have g1 : tot = (a : Int) := g1
    have hi : i = ((t - 1 - pref.length : Nat) : Int) := by omega
    obtain ⟨q1, q2⟩ := hq
    rw [hi, get_eq, Int.toNat_natCast] at q1
    have q3 := g2.colr (f2.2.1 (t - 1 - pref.length) (by omega)) q1
    have hc : get r fl = 0 := by simpa using hc
    rw [show fl = _ from full_cast n, rget, q3.zero_iff (full_lt n)] at hc
    have e1 : tp.toNat - pref.length = t - 1 - pref.length + 1 := by omega
    have g4 : Colr (EE fr to_ m) (a + 2 ^ (tp.toNat - pref.length)) (2 ^ n - 1) := g4
    rw [e1, pow_succ, Nat.mul_two, ← Nat.add_assoc] at g4
    have g5 : s ≤ s3 + 2 ^ n + pref.length * (1 + W n + 2 ^ n) := g5
    refine ⟨a + 2 ^ (t - 1 - pref.length), ?_, q3, hc, ?_, ?_⟩
    · show tot + shl 1 i = _
      rw [g1, hi, shl_one]; push_cast; rfl
    · simp only [List.length_append, List.length_singleton]
      rw [show tp.toNat - (pref.length + 1) = t - 1 - pref.length by omega]
      exact g4
    · simp only [List.length_append, List.length_singleton]
      rw [q3.1, Nat.add_mul, Nat.one_mul]
      omega
  case vc12.step.post.success.isFalse =>
    rename_i s0 h0 nn hn0 fl p0 r1 s1 h1 r2 s2 h2 p1 pt pw tp t4 s3 h3 cu0 cu1 pref i suff hr b cu tot s hI r hc s' hq
    obtain ⟨t, f1, f2, f3, f4⟩ := h3
    obtain ⟨a, g1, g2, g3, g4, g5⟩ := hI
    obtain ⟨hi, hl⟩ := Proofs.Cpp.NearestSmaller.rangeDown_cursor hr
    have f1 : tp = (t : Int) := f1
    have hi : i = ((t - 1 - pref.length : Nat) : Int) := by omega
    obtain ⟨q1, q2⟩ := hq
    rw [hi, get_eq, Int.toNat_natCast] at q1
    have q3 := g2.colr (f2.2.1 (t - 1 - pref.length) (by omega)) q1
    have hc : ¬ get r fl = 0 := by simpa using hc
    rw [show fl = _ from full_cast n, rget, q3.zero_iff (full_lt n), not_not] at hc
    have g5 : s ≤ s3 + 2 ^ n + pref.length * (1 + W n + 2 ^ n) := g5
    refine ⟨a, g1, g2, g3, ?_, ?_⟩
    · simp only [List.length_append, List.length_singleton]
      rw [show tp.toNat - (pref.length + 1) = t - 1 - pref.length by omega]
      exact hc
    · simp only [List.length_append, List.length_singleton]
      rw [Nat.add_mul, Nat.one_mul]
      omega
  case vc13.isFalse.post.success.post.success.post.success.pre =>
    rename_i s0 h0 nn hn0 fl p0 r1 s1 h1 r2 s2 h2 p1 pt pw tp t4 s3 h3 cu0 cu1
    obtain ⟨t, f1, f2, f3, f4⟩ := h3
    have f1 : tp = (t : Int) := f1
    have hn0 : ¬ nn = 0 := by simpa using hn0
    have hn1 : n ≠ 0 := by have : nn = (n : Int) := rfl; omega
    have hp : 2 ≤ 2 ^ n := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
    have e : cu1 = set (Cpp.replicate ((2 ^ n : Nat) : Int) (0 : Int)) ((0 : Nat) : Int) 1 := by
      show set (Cpp.replicate (shl 1 (n : Int)) (0 : Int)) 0 1 = _
      rw [shl_one]; rfl
    have hsz : (Cpp.replicate ((2 ^ n : Nat) : Int) (0 : Int)).size = 2 ^ n := by
      rw [Cpp.replicate, Array.size_replicate, Int.toNat_natCast]
    have hz : Enc (2 ^ n) (Colr (EE fr to_ m) 0) cu1 := by
      refine ⟨by rw [e]; simp only [Cpp.set, Array.size_setIfInBounds, Array.size_set!, hsz], fun S hS => ?_⟩
      rw [e, rset (by omega), colr_zero]
      by_cases c : S = 0
      · rw [ite_eq_left c]; exact ⟨fun _ => rfl, fun h => absurd c h⟩
      · rw [ite_eq_right c, rrep hS]; exact ⟨fun h => absurd h c, fun _ => rfl⟩
    refine ⟨0, rfl, hz, ?_, ?_, ?_⟩
    · rw [colr_zero]; omega
    · show Colr _ (0 + 2 ^ (tp.toNat - 0)) _
      rw [f1, Int.toNat_natCast, Nat.zero_add]; exact f3
    · have : t4 = ((2 ^ n : Nat) : Int) := shl_one n
      rw [this, Int.toNat_natCast]; omega
  case vc14.isFalse.post.success.post.success.post.success.post.success =>
    rename_i s0 h0 nn hn0 fl p0 r1 s1 h1 r2 s2 h2 p1 pt pw tp t4 s3 h3 cu0 cu1 r tot s hI
    obtain ⟨t, f1, f2, f3, f4⟩ := h3
    obtain ⟨a, g1, g2, g3, g4, g5⟩ := hI
    have f1 : tp = (t : Int) := f1
    have hl : (rangeDown 0 (tp - 1)).length = t := by
      simp only [rangeDown, List.length_map, List.length_range]; omega
    dsimp only at g4 g5
    rw [hl] at g4 g5
    rw [f1, Int.toNat_natCast, Nat.sub_self, pow_zero] at g4
    have hn0 : ¬ nn = 0 := by simpa using hn0
    have hn1 : n ≠ 0 := by have : nn = (n : Int) := rfl; omega
    have hp : 2 ≤ 2 ^ n := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
    refine ⟨⟨a + 1, ?_, g4, fun j hj hh => g3 (colr_mono (by omega) hh)⟩, ?_⟩
    · show tot + 1 = _
      rw [show tot = (a : Int) from g1]; rfl
    · refine cost_le (t := t) (by omega) hp (f2.log hG.irr) ?_
      have e : t * (2 * (8 + 4 * (n + 2) * (2 ^ n + 1) + 2 * 2 ^ n) + 3 + 2 ^ n) =
          t * (W n + 2) + t * (1 + W n + 2 ^ n) := by unfold W; ring
      rw [e]
      have q1 := h1.2
      have q2 := h2.2
      generalize t * (W n + 2) = X at *
      generalize t * (1 + W n + 2 ^ n) = Y at *
      generalize 2 ^ n = Z at *
      omega
  all_goals first | exact ExceptConds.entails_false | simp

end Proofs.Cpp.ChromaticNumber
