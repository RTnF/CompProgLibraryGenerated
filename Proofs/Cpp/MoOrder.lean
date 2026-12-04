import Mathlib.Data.Nat.Sqrt
import Proofs.Cpp.Gen.MoOrder
import Proofs.Cpp.Lib.Basic
import Proofs.Math.MoMath

/-! # `mo_order` (library/array/mo_order.hpp)

The square-root loop computes `⌊√q⌋`, the keys are `MoMath.key` with the width `MoMath.width`, `std::sort` of the
`(key, index)` pairs gives a permutation sorted by key, and `MoMath.mo_bound` bounds the total movement. -/

open Std.Do Proofs.Cpp Proofs.Cpp.Gen Proofs.MoMath

namespace Proofs.Cpp.MoOrder

/-- `!(b < a)` for the lexicographic order on pairs is the lexicographic `≤`. -/
theorem not_lexLt (a b : Int × Int) : ¬ Prod.lexLt b a ↔ (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2)) := by
  simp only [Prod.lexLt, not_or, not_and, not_lt]
  constructor
  · rintro ⟨h1, h2⟩
    rcases lt_or_eq_of_le h1 with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, h2 h.symm⟩
  · rintro (h | ⟨h, h'⟩)
    · exact ⟨le_of_lt h, fun e => absurd e (ne_of_gt h)⟩
    · exact ⟨le_of_eq h, fun _ => h'⟩

theorem sorted_firsts (v : Array (Int × Int)) :
    List.Pairwise (fun a b => a.1 ≤ b.1) (sortLex v).toList := by
  have hp := List.pairwise_mergeSort (le := fun a b => !decide (Prod.lexLt b a)) ?_ ?_ v.toList
  · simp only [sortLex, List.toList_toArray]
    refine hp.imp fun {a b} h => ?_
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h
    rcases (not_lexLt a b).mp h with h | ⟨h, _⟩
    · exact le_of_lt h
    · exact le_of_eq h
  · intro a b c hab hbc
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at *
    rw [not_lexLt] at *
    rcases hab with h | ⟨h, h'⟩ <;> rcases hbc with g | ⟨g, g'⟩
    · exact Or.inl (lt_trans h g)
    · exact Or.inl (g ▸ h)
    · exact Or.inl (h ▸ g)
    · exact Or.inr ⟨h.trans g, le_trans h' g'⟩
  · intro a b
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lexLt]
    rcases lt_trichotomy a.1 b.1 with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases le_total a.2 b.2 with g | g
      · exact Or.inl (Or.inr ⟨h, g⟩)
      · exact Or.inr (Or.inr ⟨h.symm, g⟩)
    · exact Or.inr (Or.inl h)

theorem mem_sortLex (v : Array (Int × Int)) (q : Int × Int) : q ∈ (sortLex v).toList ↔ q ∈ v.toList := by
  simp only [sortLex, List.toList_toArray]
  exact (List.mergeSort_perm _ _).mem_iff

theorem length_sortLex (v : Array (Int × Int)) : (sortLex v).toList.length = v.size := by
  simp only [sortLex, List.toList_toArray]
  rw [(List.mergeSort_perm _ _).length_eq]; simp


theorem code_key {n W : Int} (hW : 1 ≤ W) {x : Int × Int} (hx : 0 ≤ x.1) :
    div x.1 W * (n + 1) + (if decide (mod (div x.1 W) 2 = 0) = true then x.2 else n - x.2) = key n W x := by
  have h1 : div x.1 W = x.1 / W := by simp only [div]; rw [Int.tdiv_eq_ediv_of_nonneg hx]
  have h0 : 0 ≤ x.1 / W := Int.ediv_nonneg hx (by omega)
  have h2 : mod (x.1 / W) 2 = x.1 / W % 2 := by simp only [mod]; rw [Int.tmod_eq_emod_of_nonneg h0]
  unfold key blk; rw [h1, h2]; simp

theorem code_width {n S : Int} (hn : 0 ≤ n) (hS : 0 ≤ S) :
    (if decide (S = 0) = true then 1 else if decide (div n S = 0) = true then 1 else div n S) = width n S := by
  have h1 : div n S = n / S := by simp only [div]; rw [Int.tdiv_eq_ediv_of_nonneg hn]
  unfold width; rw [h1]; simp

theorem mo_order_spec (n : Nat) (qs : Array (Int × Int)) (hv : ∀ x ∈ qs.toList, Valid n x) (hn : n < 2 ^ 30)
    (hq : qs.size < 2 ^ 30) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.mo_order n qs
    ⦃⇓ r c => ⌜r.size = qs.size ∧ r.toList.Perm ((List.range qs.size).map (fun i : Nat => (i : Int))) ∧
      cost (r.toList.map (fun i => qs[i.toNat]!)) ≤ qs.size + 8 * (n + 1) * (Nat.sqrt qs.size + 1) ∧
      c ≤ t0 + 2 + Nat.sqrt qs.size + 5 * qs.size + sortCost qs.size⌝⦄ := by
  mvcgen [cp.mo_order]
  case vc1.inv =>
    rename_i s0 h0 q0
    exact ⟨fun s c => ⌜0 ≤ s ∧ s * s ≤ q0 ∧ c = t0 + 1 + s.toNat⌝,
      fun s c => ⌜0 ≤ s ∧ s * s ≤ q0 ∧ q0 < (s + 1) * (s + 1) ∧ c = t0 + 2 + s.toNat⌝,
      fun s => (q0 + 1 - s).toNat⟩
  case inv1 =>
    rename_i s0 h0 q0 S W K0 s1 hS
    exact ⇓⟨xs, K⟩ c => ⌜K.size = xs.prefix.length ∧
      (∀ i < xs.prefix.length, K[i]! = (key n W (qs[i]!), (i : Int))) ∧ c = s1 + 2 * xs.prefix.length⌝
  case inv2 =>
    rename_i s0 h0 q0 S W K0 s1 hS R1 s2 hK K2 O0
    exact ⇓⟨xs, O⟩ c => ⌜O.size = qs.size ∧ (∀ i < xs.prefix.length, O[i]! = (K2[i]!).2) ∧
      c = s2 + sortCost R1.size + q0.toNat + xs.prefix.length⌝
  case vc2.step.isTrue =>
    rename_i s0 h0 q0 b s hinv hcond
    obtain ⟨h1, h2, h3⟩ := hinv
    have : ¬ ((b + 1) * (b + 1) ≤ q0) := by simpa using hcond
    exact ⟨h1, h2, by omega, by omega⟩
  case vc3.step.isFalse =>
    rename_i s0 h0 q0 b s hinv hcond b'
    obtain ⟨h1, h2, h3⟩ := hinv
    have hc : (b + 1) * (b + 1) ≤ q0 := by simpa using hcond
    have hq0 : q0 = qs.size := by simp [q0, size]
    refine ⟨⟨by omega, hc, by omega⟩, ?_⟩
    simp only [b']
    have : b + 1 ≤ q0 := by nlinarith
    omega
  case vc4.pre =>
    rename_i s0 h0 q0
    have hq0 : q0 = qs.size := by simp [q0, size]
    refine ⟨⟨le_refl _, by simp [hq0], by simp; omega⟩, ?_⟩
    simp [fuel, hq0]; have : (2:Nat) ^ 30 < 2 ^ 64 := by decide
    omega
  case vc6.post.success.pre =>
    rename_i s0 h0 q0 S W K0 s1 hS
    exact ⟨by simp [K0], fun i hi => by simp at hi, by simp⟩
  case vc5.step =>
    rename_i s0 h0 q0 S W K0 s1 hS pref cur suff hr b s hinv blk r k K'
    have hq0 : q0 = qs.size := by simp [q0, size]
    have hc := range_cursor hr
    have hl := range_prefix_length hr
    obtain ⟨d1, d2, d3, d4⟩ := hS
    have hW : 1 ≤ W := by
      have e := code_width (n := n) (S := S) (by omega) d1
      have : W = width n S := e
      rw [this]; unfold width; split_ifs with h1 h2 <;> try omega
      have := Int.ediv_nonneg (show (0 : Int) ≤ n by omega) d1; omega
    obtain ⟨k1, k2, k3⟩ := hinv
    dsimp only at k1 k2 k3
    have hcur : cur.toNat < qs.size := by omega
    have hvx := hv (qs[cur.toNat]!) (by
      rw [getElem!_pos qs cur.toNat hcur]; exact Array.getElem_mem_toList hcur)
    have hk : k = key n W (qs[cur.toNat]!) := by
      simp only [k, r, blk, get]; exact code_key hW hvx.1
    refine ⟨by simp [K', k1], fun i hi => ?_, by simp at k3 ⊢; omega⟩
    simp only [List.length_append, List.length_singleton] at hi
    simp only [K', getElemBang_push, k1]
    by_cases e : i < pref.length
    · simp only [e, if_true]; exact k2 i e
    · have : i = pref.length := by omega
      subst this
      simp only [lt_irrefl, if_false, if_true, hk]
      have e1 : cur.toNat = pref.length := by omega
      have e2 : cur = (pref.length : Int) := by omega
      rw [e1, e2]
  case vc7.step =>
    rename_i s0 h0 q0 S W K0 s1 hS R1 s2 hK K2 O0 pref cur suff hr b s hinv O'
    have hq0 : q0 = qs.size := by simp [q0, size]
    have hc := range_cursor hr
    have hl := range_prefix_length hr
    obtain ⟨o1, o2, o3⟩ := hinv
    dsimp only at o1 o2 o3
    refine ⟨by simp [O', set, o1], fun i hi => ?_, by simp at o3 ⊢; omega⟩
    simp only [List.length_append, List.length_singleton] at hi
    simp only [O', get]
    rw [getElemBang_set _ _ _ _ (by rw [o1]; omega)]
    by_cases e : i = cur.toNat
    · rw [if_pos e, e]
    · rw [if_neg e]; exact o2 i (by omega)
  case vc8.post.success.post.success.pre =>
    rename_i s0 h0 q0 S W K0 s1 hS R1 s2 hK K2 O0
    have hq0 : q0 = qs.size := by simp [q0, size]
    exact ⟨by simp [O0, replicate, hq0], fun i hi => by simp at hi, by simp⟩
  case vc9.post.success.post.success.post.success =>
    rename_i s0 h0 q0 S W K0 s1 hS R1 s2 hK K2 O0 R s3 hO
    have hq0 : q0 = qs.size := by simp [q0, size]
    obtain ⟨d1, d2, d3, d4⟩ := hS
    have hlenq : (range 0 q0).length = qs.size := by rw [range_length]; omega
    obtain ⟨k1, k2, k3⟩ := hK
    obtain ⟨o1, o2, o3⟩ := hO
    dsimp only at k1 k2 k3 o1 o2 o3
    rw [hlenq] at k1 k2 k3 o2 o3
    -- the square root
    have hSN : S.toNat = Nat.sqrt qs.size := by
      apply Nat.eq_sqrt.mpr; constructor
      · have : (S.toNat : Int) * S.toNat ≤ qs.size := by rw [Int.toNat_of_nonneg d1]; omega
        exact_mod_cast this
      · have : (qs.size : Int) < (S.toNat + 1) * (S.toNat + 1) := by rw [Int.toNat_of_nonneg d1]; omega
        exact_mod_cast this
    have hSI : S = (Nat.sqrt qs.size : Int) := by rw [← hSN]; omega
    have hWw : W = width n S := code_width (by omega) d1
    have hW : 1 ≤ W := by
      rw [hWw]; unfold width; split_ifs with h1 h2 <;> try omega
      have := Int.ediv_nonneg (show (0 : Int) ≤ n by omega) d1; omega
    -- the lists
    have hK2len : K2.toList.length = qs.size := by
      have := length_sortLex R1; simp only [K2] at this ⊢; omega
    have hR1list : R1.toList = (List.range qs.size).map (fun (i : Nat) => (key n W (qs[i]!), (i : Int))) := by
      apply List.ext_getElem
      · simp [k1]
      · intro i h1 h2
        simp only [Array.getElem_toList, List.getElem_map, List.getElem_range]
        have := k2 i (by simpa [k1] using h1)
        rw [getElem!_pos R1 i (by simpa using h1)] at this; exact this
    have hRlist : R.toList = K2.toList.map Prod.snd := by
      apply List.ext_getElem
      · simp [o1, hK2len]
      · intro i h1 h2
        simp only [Array.getElem_toList, List.getElem_map]
        have := o2 i (by simpa [o1] using h1)
        rw [getElem!_pos R i (by simpa using h1)] at this
        have hk2 : i < K2.size := by
          have e : K2.toList.length = K2.size := Array.length_toList
          simp at h2; omega
        rw [this, getElem!_pos K2 i hk2]
    have hperm : K2.toList.Perm R1.toList := by simp only [K2, sortLex, List.toList_toArray]; exact List.mergeSort_perm _ _
    have hmem : ∀ p ∈ K2.toList, p.1 = key n W (qs[p.2.toNat]!) ∧ 0 ≤ p.2 ∧ p.2.toNat < qs.size := by
      intro p hp
      rw [hperm.mem_iff, hR1list] at hp
      simp only [List.mem_map, List.mem_range] at hp
      obtain ⟨i, hi, rfl⟩ := hp
      simp [hi]
    refine ⟨by rw [o1], ?_, ?_, ?_⟩
    · rw [hRlist]
      have := hperm.map Prod.snd
      rw [hR1list, List.map_map] at this
      exact this
    · rw [hRlist, List.map_map]
      have hvalid : ∀ x ∈ K2.toList.map ((fun i => qs[i.toNat]!) ∘ Prod.snd), Valid n x := by
        intro x hx
        simp only [List.mem_map, Function.comp_apply] at hx
        obtain ⟨p, hp, rfl⟩ := hx
        obtain ⟨-, -, hlt⟩ := hmem p hp
        apply hv
        rw [getElem!_pos qs _ hlt]; exact Array.getElem_mem_toList hlt
      have hchain : List.IsChain (fun x y => key n (width n S) x ≤ key n (width n S) y)
          (K2.toList.map ((fun i => qs[i.toNat]!) ∘ Prod.snd)) := by
        apply List.Pairwise.isChain
        rw [List.pairwise_map]
        refine (sorted_firsts R1).imp_of_mem (fun {a b} ha hb hab => ?_)
        simp only [Function.comp_apply]
        rw [← hWw, ← (hmem a ha).1, ← (hmem b hb).1]; exact hab
      have hb := mo_bound (n := (n : Int)) (s := S) (q := q0) (by omega) d1 d2 d3
        (K2.toList.map ((fun i => qs[i.toNat]!) ∘ Prod.snd)) (by simp [hK2len, hq0]) hvalid hchain
      rw [hq0, hSI] at hb; exact hb
    · simp only [K2, o1] at o3 ⊢
      have hR1s : R1.size = qs.size := k1
      rw [hR1s] at o3
      have hst : S.toNat ≤ Nat.sqrt qs.size := by omega
      simp only [List.length_append, List.length_singleton, hq0] at o3 k3 d4 ⊢
      omega
  all_goals simp

end Proofs.Cpp.MoOrder
