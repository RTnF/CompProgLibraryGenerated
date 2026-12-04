import Mathlib.Data.Nat.Sqrt
import Proofs.Cpp.Gen.DivisorsTrial
import Proofs.Cpp.Lib.Basic
import Proofs.Math.DivisorsMath

/-! # `divisors_trial` (library/number_theory/divisors_trial.hpp)

The loop builds `DivisorsMath.small` and `DivisorsMath.large` up to `⌊√n⌋`; the result is their concatenation, the
divisors of `n` in increasing order (`divisors_result`), in `O(√n)` steps. -/

open Std.Do Proofs.Cpp Proofs.Cpp.Gen Proofs.DivisorsMath

namespace Proofs.Cpp.DivisorsTrial

theorem mod_zero_iff {m p : Int} (hm : 0 ≤ m) (hp : 0 < p) : mod m p = 0 ↔ p.toNat ∣ m.toNat := by
  simp only [mod]; rw [Int.tmod_eq_emod_of_nonneg hm]
  rw [← Int.natCast_dvd_natCast, Int.toNat_of_nonneg hm, Int.toNat_of_nonneg hp.le]
  exact Int.dvd_iff_emod_eq_zero.symm

theorem div_nat (n d : Nat) : div (n : Int) (d : Int) = ((n / d : Nat) : Int) := by
  simp only [div]; rw [Int.tdiv_eq_ediv_of_nonneg (by omega), Int.natCast_ediv]

theorem length_small (n k : Nat) : (small n k).length ≤ k := by
  unfold small; exact (List.length_filter_le _ _).trans (by simp)

theorem length_large (n k : Nat) : (large n k).length ≤ k := by
  unfold large; rw [List.length_map]; exact (List.length_filter_le _ _).trans (by simp)

theorem rangeDown_cursor {a b cur : Int} {pref suff : List Int} (h : rangeDown a b = pref ++ cur :: suff) :
    cur = b - pref.length ∧ pref.length < (b - a + 1).toNat := by
  have hl : pref.length < (rangeDown a b).length := by rw [h]; simp
  have e := congrArg (fun l => l[pref.length]?) h
  simp only [List.getElem?_append_right (Nat.le_refl pref.length), Nat.sub_self, List.getElem?_cons_zero] at e
  simp only [rangeDown, List.length_map, List.length_range] at e hl
  rw [List.getElem?_map, List.getElem?_range hl] at e
  simp at e
  exact ⟨by omega, hl⟩

theorem divisors_trial_spec (n : Nat) (h1 : 1 ≤ n) (hn : n < 2 ^ 62) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.divisors_trial n
    ⦃⇓ r c => ⌜r.toList = (small n (Nat.sqrt n) ++ (large n (Nat.sqrt n)).reverse).map (fun x : Nat => (x : Int)) ∧
      c ≤ t0 + 9 + 7 * Nat.sqrt n⌝⦄ := by
  mvcgen [cp.divisors_trial]
  case vc1.inv =>
    rename_i s0 h0 S0 L0
    exact ⟨fun W c => ⌜1 ≤ W.2.2 ∧ (W.2.2 - 1) * (W.2.2 - 1) ≤ n ∧
        W.1.toList = (small n (W.2.2.toNat - 1)).map (fun x : Nat => (x : Int)) ∧
        W.2.1.toList = (large n (W.2.2.toNat - 1)).map (fun x : Nat => (x : Int)) ∧ c ≤ t0 + 1 + 3 * (W.2.2.toNat - 1)⌝,
      fun W c => ⌜1 ≤ W.2.2 ∧ (W.2.2 - 1) * (W.2.2 - 1) ≤ n ∧ n < W.2.2 * W.2.2 ∧
        W.1.toList = (small n (W.2.2.toNat - 1)).map (fun x : Nat => (x : Int)) ∧
        W.2.1.toList = (large n (W.2.2.toNat - 1)).map (fun x : Nat => (x : Int)) ∧ c ≤ t0 + 2 + 3 * (W.2.2.toNat - 1)⌝,
      fun W => ((n : Int) + 1 - W.2.2).toNat⟩
  case inv1 =>
    rename_i s0 h0 S0 L0 R S1 SS L1 s1 hdone
    exact ⇓⟨xs, w⟩ c => ⌜w.toList = S1.toList ++ L1.toList.reverse.take xs.prefix.length ∧ c ≤ s1 + 2 * xs.prefix.length⌝
  case vc6.pre =>
    rename_i s0 h0 S0 L0
    refine ⟨⟨le_refl _, by simp, by simp [S0, small], by simp [L0, large], by simp; omega⟩, ?_⟩
    simp only [fuel]; have : (2:Nat) ^ 62 < 2 ^ 64 := by decide
    omega
  case vc2.step.isTrue =>
    rename_i s0 h0 S0 L0 W S1 SS L1 D s hinv hcond
    obtain ⟨i1, i2, i3, i4, i5⟩ := hinv
    have hc : ¬ (D * D ≤ n) := by simpa using hcond
    dsimp only [S1, SS, L1, D] at *
    exact ⟨i1, i2, by omega, i3, i4, by omega⟩
  case vc3.step.isFalse.isTrue.isTrue =>
    rename_i s0 h0 S0 L0 W S1 SS L1 D s hinv hcond jp hdiv S2 hne L2 D2
    obtain ⟨i1, i2, i3, i4, i5⟩ := hinv
    dsimp only [S1, SS, L1, D, S2, L2, D2] at *
    have hc : W.2.2 * W.2.2 ≤ n := by simpa using hcond
    have hd : W.2.2.toNat ∣ n := by
      have := (mod_zero_iff (m := (n : Int)) (p := W.2.2) (by omega) (by omega)).mp (by simpa using hdiv)
      simpa using this
    have hne' : W.2.2 ≠ div n W.2.2 := by simpa using hne
    have eD : W.2.2 = ((W.2.2.toNat - 1 + 1 : Nat) : Int) := by omega
    have hdiv' : div (n : Int) W.2.2 = ((n / (W.2.2.toNat - 1 + 1) : Nat) : Int) := by
      rw [eD, div_nat]; simp
    have hne2 : W.2.2.toNat - 1 + 1 ≠ n / (W.2.2.toNat - 1 + 1) := by
      intro e; apply hne'; rw [hdiv', ← e]; omega
    have hd2 : W.2.2.toNat - 1 + 1 ∣ n := by rw [show W.2.2.toNat - 1 + 1 = W.2.2.toNat by omega]; exact hd
    have hT : (W.2.2 + 1).toNat - 1 = W.2.2.toNat - 1 + 1 := by omega
    refine ⟨⟨by omega, by nlinarith, ?_, ?_, ?_⟩, ?_⟩
    · rw [Array.toList_push, i3, hT, small_succ, if_pos hd2]; simp; omega
    · rw [Array.toList_push, i4, hT, large_succ, if_pos ⟨hd2, hne2⟩, hdiv']; simp
    · rw [hT]; omega
    · have : W.2.2 ≤ n := by nlinarith
      omega
  case vc4.step.isFalse.isTrue.isFalse =>
    rename_i s0 h0 S0 L0 W S1 SS L1 D s hinv hcond jp hdiv S2 hne D2
    obtain ⟨i1, i2, i3, i4, i5⟩ := hinv
    dsimp only [S1, SS, L1, D, S2, D2] at *
    have hc : W.2.2 * W.2.2 ≤ n := by simpa using hcond
    have hd : W.2.2.toNat ∣ n := by
      have := (mod_zero_iff (m := (n : Int)) (p := W.2.2) (by omega) (by omega)).mp (by simpa using hdiv)
      simpa using this
    have hne' : W.2.2 = div n W.2.2 := by simpa using hne
    have eD : W.2.2 = ((W.2.2.toNat - 1 + 1 : Nat) : Int) := by omega
    have hdiv' : div (n : Int) W.2.2 = ((n / (W.2.2.toNat - 1 + 1) : Nat) : Int) := by
      rw [eD, div_nat]; simp
    have hne2 : ¬ (W.2.2.toNat - 1 + 1 ∣ n ∧ W.2.2.toNat - 1 + 1 ≠ n / (W.2.2.toNat - 1 + 1)) := by
      rintro ⟨-, e⟩; apply e; rw [hdiv'] at hne'; omega
    have hd2 : W.2.2.toNat - 1 + 1 ∣ n := by rw [show W.2.2.toNat - 1 + 1 = W.2.2.toNat by omega]; exact hd
    have hT : (W.2.2 + 1).toNat - 1 = W.2.2.toNat - 1 + 1 := by omega
    refine ⟨⟨by omega, by nlinarith, ?_, ?_, ?_⟩, ?_⟩
    · rw [Array.toList_push, i3, hT, small_succ, if_pos hd2]; simp; omega
    · rw [i4, hT, large_succ, if_neg hne2]; simp
    · rw [hT]; omega
    · have : W.2.2 ≤ n := by nlinarith
      omega
  case vc5.step.isFalse.isFalse =>
    rename_i s0 h0 S0 L0 W S1 SS L1 D s hinv hcond jp hdiv D2
    obtain ⟨i1, i2, i3, i4, i5⟩ := hinv
    dsimp only [S1, SS, L1, D, D2] at *
    have hc : W.2.2 * W.2.2 ≤ n := by simpa using hcond
    have hnd : ¬ W.2.2.toNat ∣ n := by
      intro h; apply hdiv; simp only [decide_eq_true_eq]
      exact (mod_zero_iff (m := (n : Int)) (p := W.2.2) (by omega) (by omega)).mpr (by simpa using h)
    have hd2 : ¬ W.2.2.toNat - 1 + 1 ∣ n := by rw [show W.2.2.toNat - 1 + 1 = W.2.2.toNat by omega]; exact hnd
    have hT : (W.2.2 + 1).toNat - 1 = W.2.2.toNat - 1 + 1 := by omega
    refine ⟨⟨by omega, by nlinarith, ?_, ?_, ?_⟩, ?_⟩
    · rw [i3, hT, small_succ, if_neg hd2]; simp
    · rw [i4, hT, large_succ, if_neg (fun h => hd2 h.1)]; simp
    · rw [hT]; omega
    · have : W.2.2 ≤ n := by nlinarith
      omega
  case vc8.post.success.pre =>
    rename_i s0 h0 S0 L0 R S1 SS L1 s hdone
    exact ⟨by simp, by simp⟩
  case vc7.step =>
    rename_i s0 h0 S0 L0 R S1 SS L1 s1 hdone pref cur suff hr w s hinv w'
    obtain ⟨j1, j2⟩ := hinv
    obtain ⟨hc, hl⟩ := rangeDown_cursor hr
    have hsz : (size L1) = (L1.size : Int) := by simp [size]
    rw [hsz] at hc hl
    refine ⟨?_, by simp at j2 ⊢; omega⟩
    simp only [w', Array.toList_push, List.length_append, List.length_singleton]
    rw [j1, List.append_assoc]
    congr 1
    have hlt : pref.length < L1.toList.reverse.length := by simp; omega
    rw [List.take_succ, List.getElem?_eq_getElem hlt]
    simp only [Option.toList_some]
    congr 2
    rw [List.getElem_reverse]
    simp only [get, Array.getElem_toList]
    rw [getElem!_pos L1 cur.toNat (by omega)]
    congr 1; simp; omega
  case vc9.post.success.post.success =>
    rename_i s0 h0 S0 L0 R S1 SS L1 s1 hdone r2 s hfin
    obtain ⟨i1, i2, i3, i4, i5, i6⟩ := hdone
    obtain ⟨j1, j2⟩ := hfin
    dsimp only [S1, SS, L1] at *
    have hlen : (rangeDown 0 (size R.2.1 - 1)).length = R.2.1.size := by simp [rangeDown, size]
    rw [hlen] at j1 j2
    have hK : R.2.2.toNat - 1 = Nat.sqrt n := by
      apply Nat.eq_sqrt.mpr; constructor
      · have : (((R.2.2.toNat - 1 : Nat) : Int)) * ((R.2.2.toNat - 1 : Nat) : Int) ≤ (n : Int) := by
          rw [show ((R.2.2.toNat - 1 : Nat) : Int) = R.2.2 - 1 by omega]; exact i2
        exact_mod_cast this
      · have : (n : Int) < (((R.2.2.toNat - 1 + 1 : Nat) : Int)) * ((R.2.2.toNat - 1 + 1 : Nat) : Int) := by
          rw [show ((R.2.2.toNat - 1 + 1 : Nat) : Int) = R.2.2 by omega]; exact i3
        exact_mod_cast this
    rw [hK] at i4 i5
    have hrev : R.2.1.toList.reverse.take R.2.1.size = R.2.1.toList.reverse := by
      rw [List.take_of_length_le]; simp
    rw [hrev] at j1
    have hLs : R.2.1.size ≤ Nat.sqrt n := by
      have := congrArg List.length i5; simp at this; rw [this]; exact length_large n _
    have hSs : R.1.size ≤ Nat.sqrt n := by
      have := congrArg List.length i4; simp at this; rw [this]; exact length_small n _
    refine ⟨?_, ?_⟩
    · rw [j1, i4, i5, List.map_append, List.map_reverse]
    · have hr2 : r2.size = R.1.size + R.2.1.size := by
        have := congrArg List.length j1; simp at this; omega
      rw [hK] at i6
      omega
  all_goals simp

/-- The returned list consists exactly of the divisors of `n`, in strictly increasing order. -/
theorem divisors_trial_result {n : Nat} (h1 : 1 ≤ n) :
    (∀ y : Nat, y ∈ small n (Nat.sqrt n) ++ (large n (Nat.sqrt n)).reverse ↔ 1 ≤ y ∧ y ∣ n) ∧
      (small n (Nat.sqrt n) ++ (large n (Nat.sqrt n)).reverse).Pairwise (· < ·) :=
  ⟨result_mem h1 (Nat.sqrt_le n) (Nat.lt_succ_sqrt n), result_sorted h1 (Nat.sqrt_le n)⟩

end Proofs.Cpp.DivisorsTrial
