import Proofs.Cpp.Gen.PrefixFunction
import Proofs.Cpp.Lib.Basic
import Proofs.Math.KmpMath

/-! # Prefix function and pattern search (library/string/prefix_function.hpp)

`T` is compared with `==`, modelled as decidable equality; `sf s` reads `s` as a sequence `Nat → T`.

* `pf_spec`: `prefix_function(s)[i]` is the longest proper border of `s[0..i]` (`KmpMath.IsPi`); at most `1 + 5n`
  steps (the inner `while` is paid by the decrease of `k`, potential `c + k`).
* `find_all_spec`: `find_all(text, pat)` lists exactly the occurrences of `pat` in `text`, increasing
  (`occurrences`; every position `0..n` for an empty pattern); at most `4 + 5 (n + m)` steps.
* `pf_string_spec`, `find_all_string_spec`: the `std::string` overloads (characters as their `char` values).
-/

open Std.Do Proofs.Cpp Proofs.Cpp.Gen Proofs.KmpMath

namespace Proofs.Cpp.PrefixFunction

variable {T : Type} [Inhabited T] [DecidableEq T]

def sf (s : Array T) : Nat → T := fun j => s[j]!

theorem pf_spec (s : Array T) (hn : s.size < 2 ^ 30) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.prefix_function_vec s
    ⦃⇓ r c => ⌜r.size = s.size ∧ (∀ i < s.size, 0 ≤ r[i]! ∧ IsPi (sf s) i (r[i]!).toNat) ∧
      c ≤ t0 + 1 + 5 * s.size⌝⦄ := by
  mvcgen [cp.prefix_function_vec]
  case inv1 =>
    exact ⇓⟨xs, b⟩ c => ⌜b.size = s.size ∧
      (∀ j, j ≤ xs.prefix.length → j < s.size → 0 ≤ b[j]! ∧ IsPi (sf s) j (b[j]!).toNat) ∧
      c + (b[xs.prefix.length]!).toNat ≤ t0 + 1 + s.size + 3 * xs.prefix.length⌝
  case vc1.inv =>
    rename_i s0 h0 n0 pi0 pref cur suff hr b s1 hinv k0
    exact ⟨fun k c => ⌜0 ≤ k ∧ StepInv (sf s) cur.toNat k.toNat ∧ c + k.toNat ≤ s1 + 1 + (get b (cur - 1)).toNat⌝,
      fun k c => ⌜0 ≤ k ∧ StepInv (sf s) cur.toNat k.toNat ∧ (k = 0 ∨ get s k = get s cur) ∧
        c + k.toNat ≤ s1 + 2 + (get b (cur - 1)).toNat⌝,
      fun k => k.toNat⟩
  case vc2.step.isTrue =>
    rename_i s0 h0 n0 pi0 pref cur suff hr b1 s1 hinv1 k0 b s2 hc hcond
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, Bool.not_eq_false',
      decide_eq_true_eq] at hcond
    simp at hc ⊢
    obtain ⟨h1, h2, h3⟩ := hc
    refine ⟨h1, h2, ?_, by omega⟩
    rcases hcond with h | h
    · left; omega
    · right; simpa using h
  case vc3.step.isFalse =>
    rename_i s0 h0 n0 pi0 pref cur suff hr b1 s1 hinv1 k0 b s2 hc hcond k1
    have hcur := range_cursor hr
    have hlen := range_prefix_length hr
    simp only [n0, size] at hlen hcur
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, Bool.not_eq_false',
      decide_eq_true_eq, not_or, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hcond
    simp at hc hinv1 hcond ⊢
    obtain ⟨h1, h2, h3⟩ := hc
    obtain ⟨hb1, hb2, hb3⟩ := hinv1
    obtain ⟨hpos, hne⟩ := hcond
    have hci : cur.toNat - 1 = pref.length := by omega
    have hbp : b.toNat ≤ pref.length := by have := h2.1.1; omega
    obtain ⟨hk0, hpi⟩ := hb2 (b.toNat - 1) (by omega) (by omega)
    have hk1 : k1 = b1[b.toNat - 1]! := by simp only [k1, get]; congr 1; omega
    rw [hk1]
    have hlt := pi_lt (by omega) hpi
    refine ⟨⟨hk0, stepInv_next h2 (by omega) (by simpa [sf, get] using hne) hpi, by omega⟩, by omega⟩
  case vc4.step.pre =>
    rename_i s0 h0 n0 pi0 pref cur suff hr b1 s1 hinv1 k0
    have hcur := range_cursor hr
    have hlen := range_prefix_length hr
    simp only [n0, size] at hlen hcur
    simp at hinv1 ⊢
    obtain ⟨hb1, hb2, hb3⟩ := hinv1
    have hci : (cur - 1).toNat = pref.length := by omega
    simp only [k0, get, hci]
    obtain ⟨hk0, hpi⟩ := hb2 pref.length (le_refl _) (by omega)
    have hbd := hpi.1.1
    refine ⟨⟨hk0, stepInv_init (by rw [show cur.toNat - 1 = pref.length by omega]; exact hpi), by omega⟩, ?_⟩
    simp only [fuel]; omega
  case vc5.step.post.success.isTrue =>
    rename_i s0 h0 n0 pi0 pref cur suff hr b1 s1 hinv1 k0 r jp heq k pi s2 hdone
    have hcur := range_cursor hr
    have hlen := range_prefix_length hr
    simp only [n0, size] at hlen hcur
    simp at hinv1 hdone ⊢
    obtain ⟨hb1, hb2, hb3⟩ := hinv1
    obtain ⟨hr0, hst, hex, hc⟩ := hdone
    have hci : (cur - 1).toNat = pref.length := by omega
    have hcn : cur.toNat = pref.length + 1 := by omega
    simp only [get, hci] at hc hex
    have hdn := stepInv_done (s := sf s) (by omega) hst (by
      rcases hex with h | h
      · left; omega
      · right; simpa [sf, get] using h)
    rw [hcn] at hdn
    simp only [pi, k]
    have hsz : (set b1 cur (r + 1)).size = s.size := by simp [set, hb1]
    have he : sf s r.toNat = sf s (pref.length + 1) := by
      simp only [get, decide_eq_true_eq] at heq; simpa [sf, hcn] using heq
    rw [if_pos he] at hdn
    refine ⟨hsz, fun j hj hjn => ?_, ?_⟩
    · rw [getElemBang_set _ _ _ _ (by omega)]
      split
      · rename_i hj'
        rw [hcn] at hj'; subst hj'
        exact ⟨by omega, by simpa [show (r + 1).toNat = r.toNat + 1 by omega] using hdn⟩
      · rw [hcn] at *; exact hb2 j (by omega) hjn
    · rw [getElemBang_set _ _ _ _ (by omega)]
      simp only [List.length_append, List.length_singleton, hcn, if_pos rfl]
      simp only [ite_true]
      omega
  case vc6.step.post.success.isFalse =>
    rename_i s0 h0 n0 pi0 pref cur suff hr b1 s1 hinv1 k0 r jp hne pi s2 hdone
    have hcur := range_cursor hr
    have hlen := range_prefix_length hr
    simp only [n0, size] at hlen hcur
    simp at hinv1 hdone ⊢
    obtain ⟨hb1, hb2, hb3⟩ := hinv1
    obtain ⟨hr0, hst, hex, hc⟩ := hdone
    have hci : (cur - 1).toNat = pref.length := by omega
    have hcn : cur.toNat = pref.length + 1 := by omega
    simp only [get, hci] at hc hex
    have hdn := stepInv_done (s := sf s) (by omega) hst (by
      rcases hex with h | h
      · left; omega
      · right; simpa [sf, get] using h)
    rw [hcn] at hdn
    simp only [pi]
    have hsz : (set b1 cur r).size = s.size := by simp [set, hb1]
    have he : ¬ sf s r.toNat = sf s (pref.length + 1) := by
      simp only [get, decide_eq_true_eq] at hne; simpa [sf, hcn] using hne
    rw [if_neg he] at hdn
    have hr0' : r = 0 := by
      rcases hex with h | h
      · exact h
      · exact absurd (by simpa [sf, hcn] using h) he
    subst hr0'
    refine ⟨hsz, fun j hj hjn => ?_, ?_⟩
    · rw [getElemBang_set _ _ _ _ (by omega)]
      split
      · rename_i hj'
        rw [hcn] at hj'; subst hj'
        exact ⟨le_refl _, by simpa using hdn⟩
      · rw [hcn] at *; exact hb2 j (by omega) hjn
    · rw [getElemBang_set _ _ _ _ (by omega)]
      simp only [List.length_append, List.length_singleton, hcn, if_pos rfl, ite_true]
      omega
  case vc7.pre =>
    rename_i s0 h0 n0 pi0
    simp only [pi0, n0, replicate, size]
    simp
    have h00 : ∀ n : Nat, 0 < n → (Array.replicate n (0 : Int))[0]! = 0 := by
      intro n hn; rw [getElem!_pos _ 0 (by simpa using hn)]; simp
    refine ⟨fun hs => ?_, ?_⟩
    · rw [h00 _ hs]; exact ⟨le_refl _, isPi_zero (sf s)⟩
    · rcases Nat.eq_zero_or_pos s.size with h | h
      · rw [h]; simp; omega
      · rw [h00 _ h]; simp; omega
  case vc8.post.success =>
    rename_i s0 h0 n0 pi0 r s1 hinv
    simp [range_length, n0, size] at hinv
    obtain ⟨hb1, hb2, hb3⟩ := hinv
    refine ⟨hb1, fun i hi => hb2 i (by omega) hi, by rw [hb1]; omega⟩
  all_goals simp

instance (q t : Nat → T) (i l : Nat) : Decidable (Match q t i l) := by unfold Match; infer_instance

/-- The occurrences of `pat` in `text`: the starting positions `p` with `text[p .. p + |pat|) = pat`. -/
def occurrences (text pat : Array T) : List Int :=
  ((List.range (text.size + 1)).filter
    (fun p => decide (p + pat.size ≤ text.size ∧ ∀ u < pat.size, text[p + u]! = pat[u]!))).map (fun p : Nat => (p : Int))

theorem filter_range_succ (P : Nat → Bool) (f : Nat → Int) (i : Nat) :
    ((List.range (i + 1)).filter P).map f = ((List.range i).filter P).map f ++ (if P i then [f i] else []) := by
  rw [List.range_succ, List.filter_append, List.map_append]
  by_cases h : P i <;> simp [h]

theorem range_filter_lt (k j : Nat) (Q : Nat → Bool) :
    (List.range k).filter (fun p => decide (p < j) && Q p) = (List.range (min k j)).filter Q := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.filter_append, ih]
    by_cases h : k < j
    · rw [show min (k + 1) j = min k j + 1 by omega, List.range_succ, List.filter_append,
        show min k j = k by omega]
      by_cases hq : Q k <;> simp [h, hq]
    · rw [show min (k + 1) j = min k j by omega]; simp [h]

theorem scan_list (text pat : Array T) (hm : 1 ≤ pat.size) (N : Nat) :
    ((List.range N).filter
      (fun e => decide (pat.size ≤ e + 1) && decide (Match (sf pat) (sf text) (e + 1) pat.size))).map
        (fun e => ((e + 1 - pat.size : Nat) : Int)) =
    ((List.range (N + 1 - pat.size)).filter (fun p => decide (∀ u < pat.size, text[p + u]! = pat[u]!))).map
        (fun p : Nat => (p : Int)) := by
  induction N with
  | zero => rw [show 0 + 1 - pat.size = 0 by omega]; simp
  | succ N ih =>
    rw [filter_range_succ, ih]
    by_cases h : pat.size ≤ N + 1
    · rw [show N + 1 + 1 - pat.size = (N + 1 - pat.size) + 1 by omega, filter_range_succ]
      have e := occ_iff (sf pat) (sf text) pat.size (N + 1 - pat.size)
      rw [show N + 1 - pat.size + pat.size = N + 1 by omega] at e
      congr 1
      simp only [h, decide_true, Bool.true_and]
      by_cases hm' : Match (sf pat) (sf text) (N + 1) pat.size
      · have := e.mp hm'
        rw [if_pos (by simpa using hm'), if_pos (by simpa [sf] using this)]
      · have : ¬ ∀ u < pat.size, text[N + 1 - pat.size + u]! = pat[u]! := fun h' => hm' (e.mpr (by simpa [sf] using h'))
        rw [if_neg (by simpa using hm'), if_neg (by simpa using this)]
    · rw [show N + 1 + 1 - pat.size = N + 1 - pat.size by omega]
      simp [h]

theorem occurrences_eq (text pat : Array T) (hm : 1 ≤ pat.size) :
    occurrences text pat = ((List.range (text.size + 1 - pat.size)).filter
      (fun p => decide (∀ u < pat.size, text[p + u]! = pat[u]!))).map (fun p : Nat => (p : Int)) := by
  unfold occurrences
  have := range_filter_lt (text.size + 1) (text.size + 1 - pat.size)
    (fun p => decide (∀ u < pat.size, text[p + u]! = pat[u]!))
  rw [show min (text.size + 1) (text.size + 1 - pat.size) = text.size + 1 - pat.size by omega] at this
  rw [← this]
  congr 1
  apply List.filter_congr
  intro p _
  by_cases h : p + pat.size ≤ text.size
  · simp [h, show p < text.size + 1 - pat.size by omega]
  · simp [h, show ¬ p < text.size + 1 - pat.size by omega]

theorem find_all_spec (text pat : Array T) (hn : text.size < 2 ^ 30) (hm : pat.size < 2 ^ 30) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.find_all_vec_vec text pat
    ⦃⇓ r c => ⌜r.toList = occurrences text pat ∧ c ≤ t0 + 4 + 5 * (text.size + pat.size)⌝⦄ := by
  have hpf := pf_spec pat hm
  mvcgen [cp.find_all_vec_vec, hpf]
  case inv1 =>
    rename_i s0 h0 n0 m0 res0 hm0
    exact ⇓⟨xs, res⟩ c => ⌜res.toList = (List.range xs.prefix.length).map (fun p : Nat => (p : Int)) ∧
      c = s0 + 1 + 2 * xs.prefix.length⌝
  case inv2 =>
    rename_i s0 h0 n0 m0 res0 hm0 r s1 hr
    exact ⇓⟨xs, (res, k)⟩ c => ⌜0 ≤ k ∧ IsState (sf pat) (sf text) pat.size xs.prefix.length k.toNat ∧
      res.toList = ((List.range xs.prefix.length).filter
        (fun e => decide (pat.size ≤ e + 1 ∧ Match (sf pat) (sf text) (e + 1) pat.size))).map
          (fun e => ((e + 1 - pat.size : Nat) : Int)) ∧
      c + k.toNat ≤ s1 + 3 * xs.prefix.length⌝
  case vc5.inv =>
    rename_i s0 h0 n0 m0 res0 hm0 r s1 hr pref cur suff hrng b res k s2 hinv
    exact ⟨fun kk c => ⌜0 ≤ kk ∧ ScanInv (sf pat) (sf text) pat.size cur.toNat kk.toNat ∧
        c + kk.toNat ≤ s2 + 1 + b.2.toNat⌝,
      fun kk c => ⌜0 ≤ kk ∧ ScanInv (sf pat) (sf text) pat.size cur.toNat kk.toNat ∧
        (kk = 0 ∨ get pat kk = get text cur) ∧ c + kk.toNat ≤ s2 + 2 + b.2.toNat⌝,
      fun kk => kk.toNat⟩
  case vc1.step =>
    rename_i s0 h0 n0 m0 res0 hm0 pref cur suff hr b s1 hinv res
    have hcur := range_cursor hr
    simp at hinv ⊢
    obtain ⟨h1, h2⟩ := hinv
    simp only [res, Array.toList_push, h1, hcur, List.range_succ, List.map_append]
    refine ⟨by simp, by omega⟩
  case vc2.isTrue.pre =>
    rename_i s0 h0 n0 m0 res0 hm0
    simp [res0]
  case vc3.isTrue.post.success =>
    rename_i s0 h0 n0 m0 res0 hm0 r s1 hinv
    have hp : pat.size = 0 := by simpa [m0, size] using hm0
    simp [range_length, n0, size] at hinv
    obtain ⟨h1, h2⟩ := hinv
    have hrs : r.size = text.size + 1 := by
      have := congrArg List.length h1; simp at this; omega
    refine ⟨?_, by omega⟩
    rw [h1, occurrences, hp]
    congr 1
    symm; rw [List.filter_eq_self]; intro a ha; simp at ha ⊢; omega
  case vc6.step.isTrue =>
    rename_i s0 h0 n0 m0 res0 hm0 r s1 hr pref cur suff hrng b1 res1 k1 s2 hinv1 b s3 hc hcond
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, Bool.not_eq_false',
      decide_eq_true_eq] at hcond
    simp at hc ⊢
    obtain ⟨h1, h2, h3⟩ := hc
    refine ⟨h1, h2, ?_, by omega⟩
    rcases hcond with h | h
    · left; omega
    · right; simpa using h
  case vc7.step.isFalse =>
    rename_i s0 h0 n0 m0 res0 hm0 r s1 hr pref cur suff hrng b1 res1 k1 s2 hinv1 b s3 hc hcond k2
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, Bool.not_eq_false',
      decide_eq_true_eq, not_or, Bool.not_eq_true'] at hcond
    simp at hc hcond hr ⊢
    obtain ⟨h1, h2, h3⟩ := hc
    obtain ⟨hr1, hr2, hr3⟩ := hr
    obtain ⟨hpos, hne⟩ := hcond
    have hbm : b.toNat < pat.size := h2.1
    obtain ⟨hk0, hpi⟩ := hr2 (b.toNat - 1) (by omega)
    have hk2 : k2 = r[b.toNat - 1]! := by simp only [k2, get]; congr 1; omega
    rw [hk2]
    have hlt := pi_lt (by omega) hpi
    refine ⟨⟨hk0, scanInv_next h2 (by omega) (by simpa [sf, get] using hne) hpi, by omega⟩, by omega⟩
  case vc8.step.pre =>
    rename_i s0 h0 n0 m0 res0 hm0 r s1 hr pref cur suff hrng b1 res1 k1 s2 hinv1
    have hcur := range_cursor hrng
    simp at hinv1 ⊢
    obtain ⟨hb0, hst, hres, hc⟩ := hinv1
    have hcn : cur.toNat = pref.length := by omega
    rw [hcn]
    refine ⟨⟨hb0, scanInv_init hst, by omega⟩, ?_⟩
    have := hst.1
    simp only [fuel]; omega
  case vc9.step.post.success.isTrue.isTrue =>
    rename_i s0 h0 n0 m0 res0 hm0 r s1 hr pref cur suff hrng b1 res1 k1 s2 hinv1 kk jp heq k hfull s3 hdone res2 k2
    have hcur := range_cursor hrng
    have hmpos : 1 ≤ pat.size := by
      simp only [m0, size, decide_eq_true_eq] at hm0; omega
    simp at hinv1 hdone hr ⊢
    obtain ⟨hb0, hst, hres, hc⟩ := hinv1
    obtain ⟨hr0, hsc, hex, hc2⟩ := hdone
    obtain ⟨hr1, hr2, hr3⟩ := hr
    have hcn : cur.toNat = pref.length := by omega
    rw [hcn] at hsc
    have hdn := scanInv_done hsc (by
      rcases hex with h | h
      · left; omega
      · right; rw [← hcn]; simpa [sf, get] using h)
    simp only at hdn
    have he : sf pat kk.toNat = sf text pref.length := by
      simp only [get, decide_eq_true_eq, hcn] at heq; simpa [sf] using heq
    rw [if_pos he] at hdn
    obtain ⟨hd1, hd2, hd3⟩ := hdn
    have hkm : kk.toNat + 1 = pat.size := by simp [k, m0, size] at hfull; omega
    obtain ⟨hp0, hpi⟩ := hr2 (pat.size - 1) (by omega)
    have hk2 : get r (k - 1) = r[pat.size - 1]! := by
      simp only [get, k]; congr 1; omega
    have hfull' : Match (sf pat) (sf text) (pref.length + 1) pat.size := by rw [← hkm]; exact hd2
    have hlt := pi_lt hmpos hpi
    simp only [res2, k2, hk2]
    refine ⟨hp0, state_after_full hmpos hfull' hpi, ?_, by omega⟩
    rw [Array.toList_push, hres, filter_range_succ, if_pos (by simp; exact ⟨by have := hfull'.1; omega, hfull'⟩)]
    congr 2
    have := hfull'.1
    simp only [m0, size]; omega
  case vc10.step.post.success.isTrue.isFalse =>
    rename_i s0 h0 n0 m0 res0 hm0 r s1 hr pref cur suff hrng b1 res1 k1 s2 hinv1 kk jp heq k hfull s3 hdone
    have hcur := range_cursor hrng
    have hmpos : 1 ≤ pat.size := by
      simp only [m0, size, decide_eq_true_eq] at hm0; omega
    simp at hinv1 hdone hr ⊢
    obtain ⟨hb0, hst, hres, hc⟩ := hinv1
    obtain ⟨hr0, hsc, hex, hc2⟩ := hdone
    obtain ⟨hr1, hr2, hr3⟩ := hr
    have hcn : cur.toNat = pref.length := by omega
    rw [hcn] at hsc
    have hdn := scanInv_done hsc (by
      rcases hex with h | h
      · left; omega
      · right; rw [← hcn]; simpa [sf, get] using h)
    simp only at hdn
    have he : sf pat kk.toNat = sf text pref.length := by
      simp only [get, decide_eq_true_eq, hcn] at heq; simpa [sf] using heq
    rw [if_pos he] at hdn
    obtain ⟨hd1, hd2, hd3⟩ := hdn
    have hkm : kk.toNat + 1 ≠ pat.size := by simp [k, m0, size] at hfull; omega
    simp only [k]
    refine ⟨by omega, ?_, ?_, by omega⟩
    · rw [show (kk + 1).toNat = kk.toNat + 1 by omega]
      exact state_of_short (by omega) hd2 hd3
    · rw [hres, filter_range_succ, if_neg (fun h => by simp at h; have := hd3 _ (le_refl _) h.2; omega), List.append_nil]
  case vc11.step.post.success.isFalse.isTrue =>
    rename_i s0 h0 n0 m0 res0 hm0 r s1 hr pref cur suff hrng b1 res1 k1 s2 hinv1 kk jp hne hfull s3 hdone res2 k2
    have hcur := range_cursor hrng
    have hmpos : 1 ≤ pat.size := by
      simp only [m0, size, decide_eq_true_eq] at hm0; omega
    simp at hinv1 hdone hr ⊢
    obtain ⟨hb0, hst, hres, hc⟩ := hinv1
    obtain ⟨hr0, hsc, hex, hc2⟩ := hdone
    obtain ⟨hr1, hr2, hr3⟩ := hr
    have hcn : cur.toNat = pref.length := by omega
    rw [hcn] at hsc
    have hdn := scanInv_done hsc (by
      rcases hex with h | h
      · left; omega
      · right; rw [← hcn]; simpa [sf, get] using h)
    simp only at hdn
    exfalso
    have he : ¬ sf pat kk.toNat = sf text pref.length := by
      simp only [get, decide_eq_true_eq, hcn] at hne; simpa [sf] using hne
    have : kk = 0 := by
      rcases hex with h | h
      · exact h
      · exact absurd (by rw [← hcn]; simpa [sf, get] using h) he
    simp [m0, size] at hfull; omega
  case vc12.step.post.success.isFalse.isFalse =>
    rename_i s0 h0 n0 m0 res0 hm0 r s1 hr pref cur suff hrng b1 res1 k1 s2 hinv1 kk jp hne hfull s3 hdone
    have hcur := range_cursor hrng
    have hmpos : 1 ≤ pat.size := by
      simp only [m0, size, decide_eq_true_eq] at hm0; omega
    simp at hinv1 hdone hr ⊢
    obtain ⟨hb0, hst, hres, hc⟩ := hinv1
    obtain ⟨hr0, hsc, hex, hc2⟩ := hdone
    obtain ⟨hr1, hr2, hr3⟩ := hr
    have hcn : cur.toNat = pref.length := by omega
    rw [hcn] at hsc
    have hdn := scanInv_done hsc (by
      rcases hex with h | h
      · left; omega
      · right; rw [← hcn]; simpa [sf, get] using h)
    simp only at hdn
    have he : ¬ sf pat kk.toNat = sf text pref.length := by
      simp only [get, decide_eq_true_eq, hcn] at hne; simpa [sf] using hne
    rw [if_neg he] at hdn
    obtain ⟨hd1, hd2, hd3⟩ := hdn
    have hk0 : kk = 0 := by
      rcases hex with h | h
      · exact h
      · exact absurd (by rw [← hcn]; simpa [sf, get] using h) he
    subst hk0
    refine ⟨le_refl _, state_of_short (by omega) hd2 hd3, ?_, by omega⟩
    rw [hres, filter_range_succ, if_neg (fun h => by simp at h; have := hd3 _ (le_refl _) h.2; omega), List.append_nil]
  case vc13.isFalse.post.success.pre =>
    rename_i s0 h0 n0 m0 res0 hm0 r s1 hr
    have hmpos : 1 ≤ pat.size := by
      simp only [m0, size, decide_eq_true_eq] at hm0; omega
    simp [res0]
    exact state_zero (sf pat) (sf text) hmpos
  case vc14.isFalse.post.success.post.success =>
    rename_i s0 h0 n0 m0 res0 hm0 r s1 hr b res s2 hinv
    have hmpos : 1 ≤ pat.size := by
      simp only [m0, size, decide_eq_true_eq] at hm0; omega
    simp [range_length, n0, size] at hinv hr
    obtain ⟨hb0, hst, hres, hc⟩ := hinv
    obtain ⟨hr1, hr2, hr3⟩ := hr
    have hl : res.toList = occurrences text pat := by
      simp only [res]; rw [hres, scan_list text pat hmpos, occurrences_eq text pat hmpos]
    refine ⟨hl, ?_⟩
    have hsz : res.size ≤ text.size := by
      rw [← Array.length_toList, hres, List.length_map]
      exact le_trans (List.length_filter_le _ _) (by simp)
    omega
  all_goals simp

theorem signed_size (s : Array Int) (h : s.size < 2 ^ 31) :
    toSigned 32 (UInt64.ofInt (size s)).toNat = s.size := by
  rw [size, UInt64.ofInt, Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]
  have h64 : s.size < UInt64.size := by
    change s.size < 2 ^ 64
    omega
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt h64]
  rw [toSigned, Nat.mod_eq_of_lt (by omega : s.size < 2 ^ 32)]
  simp only [show s.size < 2 ^ (32 - 1) from h, ↓reduceIte]

/-- The copy loop `v[i] = s[i]` of the string overloads. -/
theorem copy_spec (s : Array Int) (hn : s.size < 2 ^ 30) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄
    (do
      let mut v : Array Int := replicate (toSigned 32 (UInt64.ofInt (size s)).toNat) 0
      for i in range 0 (toSigned 32 (UInt64.ofInt (size s)).toNat) do
        tick
        v := set v i (get s i)
      return v : M (Array Int))
    ⦃⇓ v c => ⌜v = s ∧ c = t0 + s.size⌝⦄ := by
  have hsz := signed_size s (by omega)
  simp only [hsz]
  mvcgen
  case inv1 =>
    exact ⇓⟨xs, v⟩ c => ⌜v.size = s.size ∧ (∀ j < xs.prefix.length, v[j]! = s[j]!) ∧ c = t0 + xs.prefix.length⌝
  case vc1.step =>
    rename_i pref cur suff hr b st hinv
    have hcur := range_cursor hr
    have hlen := range_prefix_length hr
    simp at hinv hlen ⊢
    obtain ⟨h1, h2, h3⟩ := hinv
    refine ⟨by simp [set, h1], fun j hj => ?_, by omega⟩
    rw [getElemBang_set _ _ _ _ (by omega)]
    split
    · simp [get]; congr 1; omega
    · exact h2 j (by omega)
  case vc2.pre =>
    simp [replicate]; omega
  case vc3.post.success =>
    rename_i r st hinv
    simp [range_length] at hinv
    obtain ⟨h1, h2, h3⟩ := hinv
    refine ⟨Array.ext h1 (fun j hj _ => ?_), h3⟩
    have := h2 j (by omega)
    rwa [getElem!_pos r j hj, getElem!_pos s j (by omega)] at this
  all_goals simp

theorem copy_eq {r s : Array Int} (h1 : r.size = s.size) (h2 : ∀ j < s.size, r[j]! = s[j]!) : r = s := by
  refine Array.ext h1 (fun j hj _ => ?_)
  have := h2 j (by omega)
  rwa [getElem!_pos r j hj, getElem!_pos s j (by omega)] at this

theorem pf_spec' (s : Array T) (t0 : Nat) :
    ⦃fun c => ⌜c = t0 ∧ s.size < 2 ^ 30⌝⦄ cp.prefix_function_vec s
    ⦃⇓ r c => ⌜r.size = s.size ∧ (∀ i < s.size, 0 ≤ r[i]! ∧ IsPi (sf s) i (r[i]!).toNat) ∧
      c ≤ t0 + 1 + 5 * s.size⌝⦄ := by
  apply Triple.iff.mpr
  intro st hst
  simp at hst
  obtain ⟨h1, h2⟩ := hst
  exact Triple.iff.mp (pf_spec s h2 t0) st (by simp [h1])

theorem pf_string_spec (s : Array Int) (hn : s.size < 2 ^ 30) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.prefix_function_string s
    ⦃⇓ r c => ⌜r.size = s.size ∧ (∀ i < s.size, 0 ≤ r[i]! ∧ IsPi (sf s) i (r[i]!).toNat) ∧
      c ≤ t0 + 2 + 7 * s.size⌝⦄ := by
  have hsz := signed_size s (by omega)
  simp only [cp.prefix_function_string, hsz]
  mvcgen [pf_spec']
  case inv1 =>
    exact ⇓⟨xs, v⟩ c => ⌜v.size = s.size ∧ (∀ j < xs.prefix.length, v[j]! = s[j]!) ∧
      c = t0 + 1 + s.size + xs.prefix.length⌝
  case vc1.step =>
    rename_i pref cur suff hr b st hinv
    have hcur := range_cursor hr
    have hlen := range_prefix_length hr
    simp at hinv hlen ⊢
    obtain ⟨h1, h2, h3⟩ := hinv
    refine ⟨by simp [h1], fun j hj => ?_, by omega⟩
    rw [getElemBang_set _ _ _ _ (by omega)]
    split
    · simp [get]; congr 1; omega
    · exact h2 j (by omega)
  case vc2.pre =>
    simp [replicate]; omega
  case vc3.post.success.pre =>
    rename_i s0 h0 r s1 hinv
    simp [range_length] at hinv
    rw [copy_eq hinv.1 (fun j hj => hinv.2.1 j hj)]
    simp; omega
  case vc4.post.success.post.success =>
    rename_i s0 h0 r1 s1 hinv r s2
    simp [range_length] at hinv
    obtain ⟨h1, h2, h3⟩ := hinv
    rw [copy_eq h1 (fun j hj => h2 j hj)]
    intro e1 e2 e3
    exact ⟨e1, e2, by omega⟩
  all_goals simp

theorem find_all_spec' (text pat : Array T) (t0 : Nat) :
    ⦃fun c => ⌜c = t0 ∧ text.size < 2 ^ 30 ∧ pat.size < 2 ^ 30⌝⦄ cp.find_all_vec_vec text pat
    ⦃⇓ r c => ⌜r.toList = occurrences text pat ∧ c ≤ t0 + 4 + 5 * (text.size + pat.size)⌝⦄ := by
  apply Triple.iff.mpr
  intro st hst
  simp at hst
  obtain ⟨h1, h2, h3⟩ := hst
  exact Triple.iff.mp (find_all_spec text pat h2 h3 t0) st (by simp [h1])

theorem find_all_string_spec (text pat : Array Int) (hn : text.size < 2 ^ 30) (hm : pat.size < 2 ^ 30) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.find_all_string_string text pat
    ⦃⇓ r c => ⌜r.toList = occurrences text pat ∧ c ≤ t0 + 5 + 7 * (text.size + pat.size)⌝⦄ := by
  have hsz := signed_size text (by omega)
  have hsz2 := signed_size pat (by omega)
  simp only [cp.find_all_string_string, hsz, hsz2]
  mvcgen [find_all_spec']
  case inv1 =>
    exact ⇓⟨xs, v⟩ c => ⌜v.size = text.size ∧ (∀ j < xs.prefix.length, v[j]! = text[j]!) ∧
      c = t0 + 1 + text.size + pat.size + xs.prefix.length⌝
  case inv2 =>
    rename_i s0 h0 r s1 hinv
    exact ⇓⟨xs, v⟩ c => ⌜r = text ∧ v.size = pat.size ∧ (∀ j < xs.prefix.length, v[j]! = pat[j]!) ∧
      c = t0 + 1 + 2 * text.size + pat.size + xs.prefix.length⌝
  case vc1.step =>
    rename_i pref cur suff hr b st hinv
    have hcur := range_cursor hr
    have hlen := range_prefix_length hr
    simp at hinv hlen ⊢
    obtain ⟨h1, h2, h3⟩ := hinv
    refine ⟨by simp [h1], fun j hj => ?_, by omega⟩
    rw [getElemBang_set _ _ _ _ (by omega)]
    split
    · simp [get]; congr 1; omega
    · exact h2 j (by omega)
  case vc2.pre =>
    simp [replicate]; omega
  case vc3.step =>
    rename_i s0 h0 r s1 hinv1 pref cur suff hr b st hinv
    have hcur := range_cursor hr
    have hlen := range_prefix_length hr
    simp at hinv hlen ⊢
    obtain ⟨he, h1, h2, h3⟩ := hinv
    refine ⟨he, by simp [h1], fun j hj => ?_, by omega⟩
    rw [getElemBang_set _ _ _ _ (by omega)]
    split
    · simp [get]; congr 1; omega
    · exact h2 j (by omega)
  case vc4.post.success.pre =>
    rename_i s0 h0 r s1 hinv
    simp [range_length] at hinv
    obtain ⟨h1, h2, h3⟩ := hinv
    have hr := copy_eq h1 (fun j hj => h2 j hj)
    subst hr
    simp [replicate]; omega
  case vc5.post.success.post.success.pre =>
    rename_i s0 h0 r1 s1 hinv1 r s2 hinv
    simp [range_length] at hinv
    obtain ⟨he, h1, h2, h3⟩ := hinv
    rw [he, copy_eq h1 (fun j hj => h2 j hj)]
    simp; omega
  case vc6.post.success.post.success.post.success =>
    rename_i s0 h0 r1 s1 hinv1 r2 s2 hinv r s3
    simp [range_length] at hinv
    obtain ⟨he, h1, h2, h3⟩ := hinv
    rw [he, copy_eq h1 (fun j hj => h2 j hj)]
    intro e1 e2
    exact ⟨e1, by omega⟩
  all_goals simp

end Proofs.Cpp.PrefixFunction
