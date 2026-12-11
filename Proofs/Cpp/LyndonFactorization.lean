import Proofs.Cpp.Gen.LyndonFactorization
import Proofs.Math.LyndonMath
import Proofs.Cpp.Lib.Basic
import Proofs.Cpp.CharCount
import Proofs.Cpp.MinimumArborescence

/-! # `lyndon_factorization`, `minimal_rotation` (library/string/lyndon_factorization.hpp)

`lyndon_vec_spec`: the result are the start positions of the words of the Lyndon factorization, in `O(n)` steps.
`rotation_vec_spec`: the result is the first start of the least rotation, in `O(n)` steps
(`Proofs/Math/LyndonMath.lean`). -/

open Std.Do Proofs.Cpp Proofs.Cpp.Gen Proofs.Math.Lyndon
open Proofs.Cpp.EulerianTrail (range_at)

namespace Proofs.Cpp.LyndonFactorization

variable {T : Type} [LinearOrder T] [Inhabited T]

theorem lget (s : Array T) (x : Nat) : get s (x : Int) = s.toList[x]! := by
  rw [get_eq, Int.toNat_natCast]; exact (Array.getElem!_toList ..).symm

theorem lyndon_vec_spec (s : Array T) (hs : s.size < 2 ^ 31) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.lyndon_factorization_vec s
    ⦃⇓ r c => ⌜(∃ ws, Fact s.toList ws ∧ r.toList = starts 0 ws) ∧ c ≤ t0 + 2 + 7 * s.size⌝⦄ := by
  have hL : s.toList.length = s.size := by simp
  have hsz : size s = ((s.size : Nat) : Int) := rfl
  mvcgen [cp.lyndon_factorization_vec]
  case vc1.inv =>
    exact ⟨fun q c => ⌜∃ (i : Nat) (ws : List (List T)), q.2 = (i : Int) ∧ i ≤ s.size ∧ Part s.toList i ws ∧
        q.1.toList = starts 0 ws ∧ q.1.size ≤ i ∧ c ≤ t0 + 1 + 6 * i⌝,
      fun q c => ⌜∃ (ws : List (List T)), Fact s.toList ws ∧ q.1.toList = starts 0 ws ∧ q.1.size ≤ s.size ∧
        c ≤ t0 + 2 + 6 * s.size⌝,
      fun q => ((s.size : Int) - q.2).toNat⟩
  case vc2.step.isTrue =>
    rename_i s0 h0 n res0 b res i s1 hI hc
    obtain ⟨i', ws, e1, e2, e3, e4, e5, e6⟩ := hI
    have e1 : i = (i' : Int) := e1
    have hc : ¬ i < (s.size : Int) := by simpa [n, hsz] using hc
    have : i' = s.size := by omega
    subst this
    refine ⟨ws, ?_, e4, e5, by omega⟩
    have := e3.ft
    rwa [List.take_of_length_le (by omega)] at this
  case vc3.inv =>
    rename_i s0 h0 n res0 b res i s1 hI hc jj
    exact ⟨fun q c => ⌜∃ i' k d : Nat, i = (i' : Int) ∧ q.2 = (k : Int) ∧ q.1 = ((k + d : Nat) : Int) ∧ k + d ≤ s.size ∧
        Duval (fun x => s.toList[x]!) i' k d ∧ c + i' ≤ s1 + (k + d)⌝,
      fun q c => ⌜∃ i' k d : Nat, i = (i' : Int) ∧ q.2 = (k : Int) ∧ q.1 = ((k + d : Nat) : Int) ∧ k + d ≤ s.size ∧
        Duval (fun x => s.toList[x]!) i' k d ∧ c + i' ≤ s1 + (k + d) + 1 ∧
        (k + d = s.toList.length ∨ s.toList[k + d]! < s.toList[k]!)⌝,
      fun q => ((s.size : Int) - q.1).toNat⟩
  case vc4.step.isTrue =>
    rename_i s0 h0 n res0 b res i s1 hI hc jj b2 j k s2 hJ hc2
    obtain ⟨i', k', d, e1, e2, e3, e4, e5, e6⟩ := hJ
    have e2 : k = (k' : Int) := e2
    have e3 : j = ((k' + d : Nat) : Int) := e3
    refine ⟨i', k', d, e1, e2, e3, e4, e5, by omega, ?_⟩
    rw [e2, e3, lget, lget] at hc2
    by_cases c : k' + d = s.size
    · left; omega
    · right
      have h1 : ((k' + d : Nat) : Int) < n := by show _ < (s.size : Int); omega
      by_contra h
      rw [decide_eq_true h1, decide_eq_false h] at hc2
      simp at hc2
  case vc5.step.isFalse.isTrue =>
    rename_i s0 h0 n res0 b res i s1 hI hc jj b2 j k s2 hJ hc2 jp hc3 j2
    obtain ⟨i', k', d, e1, e2, e3, e4, e5, e6⟩ := hJ
    have e2 : k = (k' : Int) := e2
    have e3 : j = ((k' + d : Nat) : Int) := e3
    have hc3 := of_decide_eq_true hc3
    rw [e2, e3, lget, lget] at hc3
    have h1 : j < (s.size : Int) := by
      by_contra h
      exact hc2 (by simp [n, hsz, h])
    have hik := e5.ik
    refine ⟨⟨i', i', k' + d + 1 - i', e1, e1, ?_, by omega, e5.grow hc3, by omega⟩, ?_⟩
    · show j + 1 = _; omega
    · show ((s.size : Int) - (j + 1)).toNat < ((s.size : Int) - j).toNat; omega
  case vc6.step.isFalse.isFalse =>
    rename_i s0 h0 n res0 b res i s1 hI hc jj b2 j k s2 hJ hc2 jp hc3 k2 j2
    obtain ⟨i', k', d, e1, e2, e3, e4, e5, e6⟩ := hJ
    have e2 : k = (k' : Int) := e2
    have e3 : j = ((k' + d : Nat) : Int) := e3
    have hc3 : ¬ get s k < get s j := fun h => hc3 (decide_eq_true h)
    have h1 : j < (s.size : Int) := by
      by_contra h
      exact hc2 (by simp [n, hsz, h])
    have h2 : ¬ get s j < get s k := by
      intro h
      exact hc2 (by simp [h])
    rw [e2, e3, lget, lget] at hc3 h2
    refine ⟨⟨i', k' + 1, d, e1, ?_, ?_, by omega, e5.eq (le_antisymm (not_lt.mp h2) (not_lt.mp hc3)), by omega⟩, ?_⟩
    · show k + 1 = _; omega
    · show j + 1 = _; omega
    · show ((s.size : Int) - (j + 1)).toNat < ((s.size : Int) - j).toNat; omega
  case vc7.step.isFalse.pre =>
    rename_i s0 h0 n res0 b res i s1 hI hc jj
    obtain ⟨i', ws, e1, e2, e3, e4, e5, e6⟩ := hI
    have e1 : i = (i' : Int) := e1
    have hc : i < (s.size : Int) := by simpa [n, hsz] using hc
    refine ⟨⟨i', i', 1, e1, e1, ?_, by omega, Duval.init _ _, by omega⟩, ?_⟩
    · show i + 1 = _; omega
    · show ((s.size : Int) - (i + 1)).toNat < 2 ^ 64; omega
  case vc8.inv =>
    rename_i s0 h0 n res0 b res i s1 hI hc jj q j k s2 hJ
    exact ⟨fun q c => ⌜∃ (i' k' d a : Nat) (ws : List (List T)), i = (i' : Int) ∧ k = (k' : Int) ∧ j = ((k' + d : Nat) : Int) ∧
        k' + d ≤ s.size ∧ Duval (fun x => s.toList[x]!) i' k' d ∧ Part s.toList i' ws ∧ q.2 = ((i' + a * d : Nat) : Int) ∧ i' + a * d ≤ k' + d ∧
        (k' + d = s.toList.length ∨ s.toList[k' + d]! < s.toList[k']!) ∧
        q.1.toList = starts 0 (ws ++ List.replicate a (word s.toList i' d)) ∧ q.1.size ≤ i' + a ∧ c ≤ s2 + 2 * a⌝,
      fun q c => ⌜∃ (i' k' d a : Nat) (ws : List (List T)), i = (i' : Int) ∧ k = (k' : Int) ∧ j = ((k' + d : Nat) : Int) ∧
        k' + d ≤ s.size ∧ Duval (fun x => s.toList[x]!) i' k' d ∧ Part s.toList i' ws ∧ q.2 = ((i' + a * d : Nat) : Int) ∧ i' + a * d ≤ k' + d ∧
        (k' + d = s.toList.length ∨ s.toList[k' + d]! < s.toList[k']!) ∧
        q.1.toList = starts 0 (ws ++ List.replicate a (word s.toList i' d)) ∧ q.1.size ≤ i' + a ∧ c ≤ s2 + 2 * a + 1 ∧
        k' < i' + a * d⌝,
      fun q => (k + 1 - q.2).toNat⟩
  case vc9.step.isTrue =>
    rename_i s0 h0 n res0 b res i s1 hI hc jj q j k s2 hJ b3 res3 i3 s3 hK hc3
    obtain ⟨i', k', d, a, ws, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12⟩ := hK
    have e7 : i3 = _ := e7
    have hc3 : ¬ i3 ≤ k := by simpa using hc3
    exact ⟨i', k', d, a, ws, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, by omega, by omega⟩
  case vc10.step.isFalse =>
    rename_i s0 h0 n res0 b res i s1 hI hc jj q j k s2 hJ b3 res3 i3 s3 hK hc3 res4 i4
    obtain ⟨i', k', d, a, ws, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12⟩ := hK
    have e7 : i3 = ((i' + a * d : Nat) : Int) := e7
    have hc3 : i3 ≤ k := by simpa using hc3
    have hd := e5.d0
    have e10 : res3.toList = _ := e10
    have e11 : res3.size ≤ i' + a := e11
    have hm : (a + 1) * d = a * d + d := by rw [Nat.add_mul, Nat.one_mul]
    refine ⟨⟨i', k', d, a + 1, ws, e1, e2, e3, e4, e5, e6, ?_, by omega, e9, ?_, ?_, by omega⟩, ?_⟩
    · show i3 + (j - k) = _; omega
    · show (res3.push i3).toList = _
      rw [Array.toList_push, e10, List.replicate_succ', ← List.append_assoc, starts_snoc, List.flatten_append, List.length_append,
        flatten_replicate_length, e6.ft.eq, word_length _ _ _ (by rw [hL]; have := e5.ik; omega), List.length_take, hL, e7]
      have := e5.ik
      rw [Nat.min_eq_left (by omega), Nat.zero_add]
    · show (res3.push i3).size ≤ _; rw [Array.size_push]; omega
    · show (k + 1 - (i3 + (j - k))).toNat < (k + 1 - i3).toNat; omega
  case vc11.step.isFalse.post.success.pre =>
    rename_i s0 h0 n res0 b res i s1 hI hc jj q j k s2 hJ
    obtain ⟨i1, ws, e1, e2, e3, e4, e5, e6⟩ := hI
    obtain ⟨i', k', d, f1, f2, f3, f4, f5, f6, f7⟩ := hJ
    have e1 : i = (i1 : Int) := e1
    have f2 : k = (k' : Int) := f2
    have f3 : j = ((k' + d : Nat) : Int) := f3
    have : i1 = i' := by omega
    subst this
    have := f5.ik
    refine ⟨⟨i1, k', d, 0, ws, e1, f2, f3, f4, f5, e3, by simpa using e1, by omega, f7, by simpa using e4, by simpa using e5, by omega⟩, ?_⟩
    show (k + 1 - i).toNat < 2 ^ 64; omega
  case vc12.step.isFalse.post.success.post.success =>
    rename_i s0 h0 n res0 b res i s1 hI hc jj q j k s2 hJ q2 res3 i3 s3 hK
    obtain ⟨i1, ws1, g1, g2, g3, g4, g5, g6⟩ := hI
    obtain ⟨i2, k2, d2, f1, f2, f3, f4, f5, f6, f7⟩ := hJ
    obtain ⟨i', k', d, a, ws, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13⟩ := hK
    have g1 : i = (i1 : Int) := g1
    have f2 : k = (k2 : Int) := f2
    have f3 : j = ((k2 + d2 : Nat) : Int) := f3
    have e7 : i3 = ((i' + a * d : Nat) : Int) := e7
    have e11 : res3.size ≤ i' + a := e11
    have hik := e5.ik
    have hd := e5.d0
    have ha : 0 < a := by
      rcases Nat.eq_zero_or_pos a with rfl | h
      · omega
      · exact h
    have m1 : a ≤ a * d := Nat.le_mul_of_pos_right _ hd
    have m2 : d ≤ a * d := Nat.le_mul_of_pos_left _ ha
    refine ⟨⟨i' + a * d, _, e7, by omega, e6.step e5 (by rw [hL]; exact e4) e9 a e13 e8, e10, e11.trans (by omega), ?_⟩, ?_⟩
    · omega
    · show ((s.size : Int) - i3).toNat < ((s.size : Int) - i).toNat; omega
  case vc13.pre =>
    rename_i s0 h0 n res0
    refine ⟨⟨0, [], rfl, by omega, Part.init _, rfl, by simp [res0], by omega⟩, ?_⟩
    show ((s.size : Int) - 0).toNat < 2 ^ 64; omega
  case vc14.post.success =>
    rename_i s0 h0 n res0 r res s1 hI
    obtain ⟨ws, e1, e2, e3, e4⟩ := hI
    have e3 : res.size ≤ s.size := e3
    exact ⟨⟨ws, e1, e2⟩, by omega⟩

theorem rotation_vec_spec (s : Array T) (hs : s.size < 2 ^ 30) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.minimal_rotation_vec s
    ⦃⇓ r c => ⌜((s.size = 0 ∧ r = 0) ∨ (0 ≤ r ∧ IsMinRot s.toList r.toNat)) ∧ c ≤ t0 + 2 + 3 * s.size⌝⦄ := by
  have hL : s.toList.length = s.size := by simp
  have hsz : size s = ((s.size : Nat) : Int) := rfl
  have hmod : ∀ x : Nat, Cpp.mod (x : Int) (s.size : Int) = ((x % s.size : Nat) : Int) := fun x => by
    show Int.tmod _ _ = _
    rw [Int.tmod_eq_emod_of_nonneg (by omega)]; exact (Int.natCast_emod _ _).symm
  mvcgen [cp.minimal_rotation_vec]
  case vc1.inv =>
    exact ⟨fun q c => ⌜∃ i j k : Nat, q.1 = (i : Int) ∧ q.2.1 = (j : Int) ∧ q.2.2 = (k : Int) ∧ (s.size = 0 ∧ i = 0 ∨ RInv s.toList i j k) ∧
        c + 1 ≤ t0 + 1 + (i + j + k) ∧ c ≤ t0 + 1 + 3 * s.size⌝,
      fun q c => ⌜∃ i j k : Nat, q.1 = (i : Int) ∧ q.2.1 = (j : Int) ∧ q.2.2 = (k : Int) ∧ (s.size = 0 ∧ i = 0 ∨ RInv s.toList i j k) ∧
        c ≤ t0 + 2 + 3 * s.size ∧ (s.size ≤ i ∨ s.size ≤ j ∨ s.size ≤ k)⌝,
      fun q => (3 * (s.size : Int) - (q.1 + q.2.1 + q.2.2)).toNat⟩
  case vc2.step.isTrue =>
    rename_i s0 h0 n b i b1 j k s1 hI hc
    obtain ⟨i', j', k', e1, e2, e3, e4, e5, e6⟩ := hI
    have e1 : i = (i' : Int) := e1
    have e2 : j = (j' : Int) := e2
    have e3 : k = (k' : Int) := e3
    refine ⟨i', j', k', e1, e2, e3, e4, by omega, ?_⟩
    have hc : (n ≤ i ∨ n ≤ j) ∨ n ≤ k := by simpa using hc
    have hn : n = (s.size : Int) := hsz
    omega
  case vc9.pre =>
    rename_i s0 h0 n
    refine ⟨⟨0, 1, 0, rfl, rfl, rfl, ?_, by omega, by omega⟩, ?_⟩
    · by_cases c : s.size = 0
      · exact Or.inl ⟨c, rfl⟩
      · exact Or.inr ⟨by omega, by rw [hL]; omega, fun p h1 h2 => by omega, fun x hx => by omega⟩
    · show (3 * (s.size : Int) - (0 + 1 + 0)).toNat < 2 ^ 64; omega
  case vc10.post.success =>
    rename_i s0 h0 n q i b1 j s1 hI
    obtain ⟨i', j', k', e1, e2, e3, e4, e5, e6⟩ := hI
    have e1 : i = (i' : Int) := e1
    have e2 : j = (j' : Int) := e2
    refine ⟨?_, by omega⟩
    have em : min i j = ((min i' j' : Nat) : Int) := by omega
    rw [em, Int.toNat_natCast]
    rcases e4 with ⟨c1, c2⟩ | e4
    · left; exact ⟨c1, by omega⟩
    · right; exact ⟨by omega, e4.end (by rw [hL]; exact e6)⟩
  case vc3.step.isFalse.isTrue.isTrue =>
    rename_i s0 h0 n b i b1 j k s1 hI hc p q jp hl j2 he j3
    obtain ⟨i', j', k', e1, e2, e3, e4, e5, e6⟩ := hI
    have e1 : i = (i' : Int) := e1
    have e2 : j = (j' : Int) := e2
    have e3 : k = (k' : Int) := e3
    have hn : n = (s.size : Int) := hsz
    have hc : i < n ∧ j < n ∧ k < n := by
      refine ⟨?_, ?_, ?_⟩ <;> (by_contra h; exact hc (by simp [h]))
    have hR : RInv s.toList i' j' k' := e4.resolve_left (by omega)
    have hp : get s p = s.toList[(i' + k') % s.toList.length]! := by
      rw [← lget, hL, ← hmod, ← hn]; show get s (mod (i + k) n) = _; rw [e1, e3]; push_cast; rfl
    have hq : get s q = s.toList[(j' + k') % s.toList.length]! := by
      rw [← lget, hL, ← hmod, ← hn]; show get s (mod (j + k) n) = _; rw [e2, e3]; push_cast; rfl
    have hl := of_decide_eq_true hl
    have he : i = j + (k + 1) := of_decide_eq_true he
    rw [hp, hq] at hl
    refine ⟨⟨i', (i' + 1), 0, ?_, ?_, ?_, Or.inr (hR.skip (by omega) (by omega) hl (Or.inr ⟨by omega, rfl⟩)), by omega, by omega⟩, ?_⟩
    · show i = _; push_cast; omega
    · show (j + (k + 1) + 1) = _; push_cast; omega
    · rfl
    · show (3 * (s.size : Int) - (i + (j + (k + 1) + 1) + 0)).toNat < (3 * (s.size : Int) - (i + j + k)).toNat; omega
  case vc4.step.isFalse.isTrue.isFalse =>
    rename_i s0 h0 n b i b1 j k s1 hI hc p q jp hl j2 he
    obtain ⟨i', j', k', e1, e2, e3, e4, e5, e6⟩ := hI
    have e1 : i = (i' : Int) := e1
    have e2 : j = (j' : Int) := e2
    have e3 : k = (k' : Int) := e3
    have hn : n = (s.size : Int) := hsz
    have hc : i < n ∧ j < n ∧ k < n := by
      refine ⟨?_, ?_, ?_⟩ <;> (by_contra h; exact hc (by simp [h]))
    have hR : RInv s.toList i' j' k' := e4.resolve_left (by omega)
    have hp : get s p = s.toList[(i' + k') % s.toList.length]! := by
      rw [← lget, hL, ← hmod, ← hn]; show get s (mod (i + k) n) = _; rw [e1, e3]; push_cast; rfl
    have hq : get s q = s.toList[(j' + k') % s.toList.length]! := by
      rw [← lget, hL, ← hmod, ← hn]; show get s (mod (j + k) n) = _; rw [e2, e3]; push_cast; rfl
    have hl := of_decide_eq_true hl
    have he : ¬ i = j + (k + 1) := fun h => he (decide_eq_true h)
    rw [hp, hq] at hl
    refine ⟨⟨i', (j' + k' + 1), 0, ?_, ?_, ?_, Or.inr (hR.skip (by omega) (by omega) hl (Or.inl ⟨rfl, by omega⟩)), by omega, by omega⟩, ?_⟩
    · show i = _; push_cast; omega
    · show (j + (k + 1)) = _; push_cast; omega
    · rfl
    · show (3 * (s.size : Int) - (i + (j + (k + 1)) + 0)).toNat < (3 * (s.size : Int) - (i + j + k)).toNat; omega
  case vc5.step.isFalse.isFalse.isTrue.isTrue =>
    rename_i s0 h0 n b i b1 j k s1 hI hc p q jp hl0 hl i2 he j3
    obtain ⟨i', j', k', e1, e2, e3, e4, e5, e6⟩ := hI
    have e1 : i = (i' : Int) := e1
    have e2 : j = (j' : Int) := e2
    have e3 : k = (k' : Int) := e3
    have hn : n = (s.size : Int) := hsz
    have hc : i < n ∧ j < n ∧ k < n := by
      refine ⟨?_, ?_, ?_⟩ <;> (by_contra h; exact hc (by simp [h]))
    have hR : RInv s.toList i' j' k' := e4.resolve_left (by omega)
    have hp : get s p = s.toList[(i' + k') % s.toList.length]! := by
      rw [← lget, hL, ← hmod, ← hn]; show get s (mod (i + k) n) = _; rw [e1, e3]; push_cast; rfl
    have hq : get s q = s.toList[(j' + k') % s.toList.length]! := by
      rw [← lget, hL, ← hmod, ← hn]; show get s (mod (j + k) n) = _; rw [e2, e3]; push_cast; rfl
    have hl := of_decide_eq_true hl
    have he : i + (k + 1) = j := of_decide_eq_true he
    rw [hp, hq] at hl
    refine ⟨⟨j', (j' + 1), 0, ?_, ?_, ?_, Or.inr (hR.symm.skip (by omega) (by omega) hl (Or.inr ⟨by omega, rfl⟩)), by omega, by omega⟩, ?_⟩
    · show (i + (k + 1)) = _; push_cast; omega
    · show (j + 1) = _; push_cast; omega
    · rfl
    · show (3 * (s.size : Int) - ((i + (k + 1)) + (j + 1) + 0)).toNat < (3 * (s.size : Int) - (i + j + k)).toNat; omega
  case vc6.step.isFalse.isFalse.isTrue.isFalse =>
    rename_i s0 h0 n b i b1 j k s1 hI hc p q jp hl0 hl i2 he
    obtain ⟨i', j', k', e1, e2, e3, e4, e5, e6⟩ := hI
    have e1 : i = (i' : Int) := e1
    have e2 : j = (j' : Int) := e2
    have e3 : k = (k' : Int) := e3
    have hn : n = (s.size : Int) := hsz
    have hc : i < n ∧ j < n ∧ k < n := by
      refine ⟨?_, ?_, ?_⟩ <;> (by_contra h; exact hc (by simp [h]))
    have hR : RInv s.toList i' j' k' := e4.resolve_left (by omega)
    have hp : get s p = s.toList[(i' + k') % s.toList.length]! := by
      rw [← lget, hL, ← hmod, ← hn]; show get s (mod (i + k) n) = _; rw [e1, e3]; push_cast; rfl
    have hq : get s q = s.toList[(j' + k') % s.toList.length]! := by
      rw [← lget, hL, ← hmod, ← hn]; show get s (mod (j + k) n) = _; rw [e2, e3]; push_cast; rfl
    have hl := of_decide_eq_true hl
    have he : ¬ i + (k + 1) = j := fun h => he (decide_eq_true h)
    rw [hp, hq] at hl
    refine ⟨⟨(i' + k' + 1), j', 0, ?_, ?_, ?_, Or.inr (hR.symm.skip (by omega) (by omega) hl (Or.inl ⟨rfl, by omega⟩)).symm, by omega, by omega⟩, ?_⟩
    · show (i + (k + 1)) = _; push_cast; omega
    · show j = _; push_cast; omega
    · rfl
    · show (3 * (s.size : Int) - ((i + (k + 1)) + j + 0)).toNat < (3 * (s.size : Int) - (i + j + k)).toNat; omega
  case vc7.step.isFalse.isFalse.isFalse.isTrue =>
    rename_i s0 h0 n b i b1 j k s1 hI hc p q jp hl0 hl k2 he j3
    obtain ⟨i', j', k', e1, e2, e3, e4, e5, e6⟩ := hI
    have e1 : i = (i' : Int) := e1
    have e2 : j = (j' : Int) := e2
    have e3 : k = (k' : Int) := e3
    have hn : n = (s.size : Int) := hsz
    have hc : i < n ∧ j < n ∧ k < n := by
      refine ⟨?_, ?_, ?_⟩ <;> (by_contra h; exact hc (by simp [h]))
    have hR : RInv s.toList i' j' k' := e4.resolve_left (by omega)
    have hp : get s p = s.toList[(i' + k') % s.toList.length]! := by
      rw [← lget, hL, ← hmod, ← hn]; show get s (mod (i + k) n) = _; rw [e1, e3]; push_cast; rfl
    have hq : get s q = s.toList[(j' + k') % s.toList.length]! := by
      rw [← lget, hL, ← hmod, ← hn]; show get s (mod (j + k) n) = _; rw [e2, e3]; push_cast; rfl
    have he : i = j := of_decide_eq_true he
    exact absurd (by omega) hR.ne
  case vc8.step.isFalse.isFalse.isFalse.isFalse =>
    rename_i s0 h0 n b i b1 j k s1 hI hc p q jp hl0 hl k2 he
    obtain ⟨i', j', k', e1, e2, e3, e4, e5, e6⟩ := hI
    have e1 : i = (i' : Int) := e1
    have e2 : j = (j' : Int) := e2
    have e3 : k = (k' : Int) := e3
    have hn : n = (s.size : Int) := hsz
    have hc : i < n ∧ j < n ∧ k < n := by
      refine ⟨?_, ?_, ?_⟩ <;> (by_contra h; exact hc (by simp [h]))
    have hR : RInv s.toList i' j' k' := e4.resolve_left (by omega)
    have hp : get s p = s.toList[(i' + k') % s.toList.length]! := by
      rw [← lget, hL, ← hmod, ← hn]; show get s (mod (i + k) n) = _; rw [e1, e3]; push_cast; rfl
    have hq : get s q = s.toList[(j' + k') % s.toList.length]! := by
      rw [← lget, hL, ← hmod, ← hn]; show get s (mod (j + k) n) = _; rw [e2, e3]; push_cast; rfl
    have hl0 : ¬ get s p < get s q := fun h => hl0 (decide_eq_true h)
    have hl : ¬ get s q < get s p := fun h => hl (decide_eq_true h)
    rw [hp, hq] at hl hl0
    have hR' : RInv s.toList i' j' (k' + 1) := ⟨hR.ne, hR.mn, hR.dd, fun x hx => by
      by_cases c : x = k'
      · rw [c]; exact le_antisymm (not_lt.mp hl) (not_lt.mp hl0)
      · exact hR.eq x (by omega)⟩
    refine ⟨⟨i', j', (k' + 1), ?_, ?_, ?_, Or.inr hR', by omega, by omega⟩, ?_⟩
    · show i = _; push_cast; omega
    · show j = _; push_cast; omega
    · show (k + 1) = _; push_cast; omega
    · show (3 * (s.size : Int) - (i + j + (k + 1))).toNat < (3 * (s.size : Int) - (i + j + k)).toNat; omega
  all_goals exact ExceptConds.entails_false

theorem lyndon_string_spec (s : Array Int) (hs : s.size < 2 ^ 30) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.lyndon_factorization_string s ⦃⇓ r c => ⌜(∃ ws, Fact s.toList ws ∧ r.toList = starts 0 ws) ∧ c ≤ t0 + 3 + 9 * s.size⌝⦄ := by
  have hcast := CharCount.signed_size s (by omega)
  have call_spec (symbols : Array Int) :
      ⦃fun c => ⌜symbols = s ∧ c ≤ t0 + 1 + 2 * s.size⌝⦄ cp.lyndon_factorization_vec symbols ⦃⇓ r c => ⌜(∃ ws, Fact s.toList ws ∧ r.toList = starts 0 ws) ∧ c ≤ t0 + 3 + 9 * s.size⌝⦄ := by
    apply Triple.iff.mpr
    intro c hc
    change symbols = s ∧ c ≤ t0 + 1 + 2 * s.size at hc
    obtain ⟨rfl, hc⟩ := hc
    obtain ⟨z, out, he, hz, htime⟩ := run_of_triple (lyndon_vec_spec symbols (by omega) c)
    simp [wp, he]
    exact ⟨by simpa using hz, by omega⟩
  mvcgen [cp.lyndon_factorization_string, call_spec]
  case inv1 =>
    exact ⇓⟨xs, a⟩ c => ⌜a.size = s.size ∧ (∀ x < xs.prefix.length, a[x]! = s[x]!) ∧ c ≤ t0 + 1 + s.size + xs.prefix.length⌝
  case vc1.step =>
    rename_i s0 h0 n a0 pref cur suff hr b s1 hI a1
    obtain ⟨x1, x2, x3⟩ := hI
    have hr : range 0 (toSigned 32 (UInt64.ofInt (size s)).toNat) = _ := hr
    rw [hcast] at hr
    obtain ⟨rfl, hk⟩ := range_at hr
    have x3 : s1 ≤ t0 + 1 + s.size + pref.length := x3
    have hk : pref.length < s.size := by simpa using hk
    refine ⟨by simpa [a1] using x1, fun x hx => ?_, by simp only [List.length_append, List.length_singleton]; omega⟩
    simp only [List.length_append, List.length_singleton] at hx
    show (set b (pref.length : Int) (get s (pref.length : Int)))[x]! = _
    rw [Proofs.Cpp.MinimumArborescence.rset (by rw [x1]; exact hk), Proofs.Cpp.MinimumArborescence.rget]
    split
    · rename_i e; rw [e]
    · exact x2 x (by simp only; omega)
  case vc2.pre =>
    rename_i s0 h0 n a0
    have e : n = (s.size : Int) := hcast
    refine ⟨by simp [a0, e, replicate], fun x hx => by simp at hx, ?_⟩
    rw [e]; simp; omega
  case vc3.post.success =>
    rename_i s0 h0 n a0 r s1 hI
    obtain ⟨x1, x2, x3⟩ := hI
    have hl : (range 0 n).length = s.size := by rw [range_length, show n = (s.size : Int) from hcast]; simp
    simp only [hl] at x2 x3
    refine ⟨Array.ext x1 fun x h1 h2 => ?_, by omega⟩
    have := x2 x h2
    rwa [getElem!_pos _ x h1, getElem!_pos _ x h2] at this
  all_goals exact ExceptConds.entails_false

theorem rotation_string_spec (s : Array Int) (hs : s.size < 2 ^ 30) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.minimal_rotation_string s ⦃⇓ r c => ⌜((s.size = 0 ∧ r = 0) ∨ (0 ≤ r ∧ IsMinRot s.toList r.toNat)) ∧ c ≤ t0 + 3 + 5 * s.size⌝⦄ := by
  have hcast := CharCount.signed_size s (by omega)
  have call_spec (symbols : Array Int) :
      ⦃fun c => ⌜symbols = s ∧ c ≤ t0 + 1 + 2 * s.size⌝⦄ cp.minimal_rotation_vec symbols ⦃⇓ r c => ⌜((s.size = 0 ∧ r = 0) ∨ (0 ≤ r ∧ IsMinRot s.toList r.toNat)) ∧ c ≤ t0 + 3 + 5 * s.size⌝⦄ := by
    apply Triple.iff.mpr
    intro c hc
    change symbols = s ∧ c ≤ t0 + 1 + 2 * s.size at hc
    obtain ⟨rfl, hc⟩ := hc
    obtain ⟨z, out, he, hz, htime⟩ := run_of_triple (rotation_vec_spec symbols (by omega) c)
    simp [wp, he]
    exact ⟨by simpa using hz, by omega⟩
  mvcgen [cp.minimal_rotation_string, call_spec]
  case inv1 =>
    exact ⇓⟨xs, a⟩ c => ⌜a.size = s.size ∧ (∀ x < xs.prefix.length, a[x]! = s[x]!) ∧ c ≤ t0 + 1 + s.size + xs.prefix.length⌝
  case vc1.step =>
    rename_i s0 h0 n a0 pref cur suff hr b s1 hI a1
    obtain ⟨x1, x2, x3⟩ := hI
    have hr : range 0 (toSigned 32 (UInt64.ofInt (size s)).toNat) = _ := hr
    rw [hcast] at hr
    obtain ⟨rfl, hk⟩ := range_at hr
    have x3 : s1 ≤ t0 + 1 + s.size + pref.length := x3
    have hk : pref.length < s.size := by simpa using hk
    refine ⟨by simpa [a1] using x1, fun x hx => ?_, by simp only [List.length_append, List.length_singleton]; omega⟩
    simp only [List.length_append, List.length_singleton] at hx
    show (set b (pref.length : Int) (get s (pref.length : Int)))[x]! = _
    rw [Proofs.Cpp.MinimumArborescence.rset (by rw [x1]; exact hk), Proofs.Cpp.MinimumArborescence.rget]
    split
    · rename_i e; rw [e]
    · exact x2 x (by simp only; omega)
  case vc2.pre =>
    rename_i s0 h0 n a0
    have e : n = (s.size : Int) := hcast
    refine ⟨by simp [a0, e, replicate], fun x hx => by simp at hx, ?_⟩
    rw [e]; simp; omega
  case vc3.post.success =>
    rename_i s0 h0 n a0 r s1 hI
    obtain ⟨x1, x2, x3⟩ := hI
    have hl : (range 0 n).length = s.size := by rw [range_length, show n = (s.size : Int) from hcast]; simp
    simp only [hl] at x2 x3
    refine ⟨Array.ext x1 fun x h1 h2 => ?_, by omega⟩
    have := x2 x h2
    rwa [getElem!_pos _ x h1, getElem!_pos _ x h2] at this
  all_goals exact ExceptConds.entails_false

end Proofs.Cpp.LyndonFactorization
