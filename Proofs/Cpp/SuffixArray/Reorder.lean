import Proofs.Cpp.SuffixArray.Endpoint
import Proofs.Cpp.SuffixArray.FinalSeeds
import Proofs.Cpp.SuffixArray.Reduction

open Proofs.Cpp Proofs.Cpp.Gen Proofs.Cpp.CommonPrefix Proofs.Cpp.SuffixOrder Std.Do

namespace Proofs.Cpp.SuffixArray

theorem reorder_lms_spec (lms sa : Array Int) (t : Nat) :
    ⦃fun c => ⌜c = t⌝⦄ cp.suffix_array_detail.reorder_lms lms sa
    ⦃⇓ order c => ⌜order.size = lms.size ∧
      (∀ q : Nat, q < lms.size → get order (q : Int) = get lms (get sa (q : Int))) ∧
      c = t + 1 + 3 * lms.size⌝⦄ := by
  have hlen : (range 0 (size lms)).length = lms.size := by simp [size]
  mvcgen [cp.suffix_array_detail.reorder_lms]
  case inv1 =>
    exact ⇓⟨xs, order⟩ c => ⌜order.size = lms.size ∧
      (∀ q : Nat, q < xs.prefix.length → get order (q : Int) = get lms (get sa (q : Int))) ∧
      c = t + 1 + lms.size + xs.prefix.length⌝
  all_goals simp +zetaDelta [hlen] at *
  case vc1.step =>
    rename_i pref cur suff cursor order c hinv _
    have hcur := range_cursor cursor
    have hp := range_prefix_length cursor
    change pref.length < (size lms - 0).toNat at hp
    have hb : pref.length < order.size := by simpa [size, hinv.1] using hp
    refine ⟨hinv.1, ?_, by have := hinv.2.2; omega⟩
    intro q hq
    have hc : cur = (pref.length : Int) := by simpa using hcur
    rw [hc, getElemBang_set _ _ _ _ (by simpa using hb)]
    by_cases he : q = pref.length
    · subst q
      simp
    · have he' : q < pref.length := by omega
      simpa [he] using hinv.2.1 q he'
  case vc2.pre => simp_all [replicate, size]
  case vc3.post.success =>
    rename_i order c hinv
    exact ⟨hinv.1, hinv.2.1, by have := hinv.2.2; omega⟩

theorem reordered_seeds {text lms ids names sa order : Array Int} {type : Array Bool}
    (ht : Types text type 0) (hl : LmsPositions type lms ids (range 1 (size type)))
    (red : Reduction text names (get lms)) (hs : names.size = lms.size)
    (hv : Valid names sa) (ho : order.size = lms.size)
    (hr : ∀ q : Nat, q < lms.size → get order (q : Int) = get lms (get sa (q : Int))) :
    OrderedSeeds text order := by
  have hlen : size names = size lms := by simp [size, hs]
  have atInt (q : Int) (h0 : 0 ≤ q) (hn : q < size lms) :
      get order q = get lms (get sa q) := by
    have hc : (q.toNat : Int) = q := by omega
    rw [← hc]
    exact hr q.toNat (by unfold size at hn; omega)
  have lmsAt (i : Int) (hi : 0 ≤ i) (hin : i < size lms) :
      LMS text (get lms i) := by
    have hc : (i.toNat : Int) = i := by omega
    rw [← hc]
    exact (lms_position_id ht hl (by unfold size at hin; omega)).1
  have he : size order = size lms := by simp [size, ho]
  refine ⟨?_, ?_, ?_⟩
  · intro q hq
    let r : Int := size order - 1 - (q : Int)
    have hq' : (q : Int) < size order := by unfold size; omega
    have h0 : 0 ≤ r := by dsimp [r]; omega
    have hn : r < size lms := by dsimp [r]; omega
    have hb := hv.in_bounds r h0 (hlen.symm ▸ hn)
    unfold seedAt
    rw [atInt r h0 hn]
    exact lmsAt _ hb.1 (hlen ▸ hb.2)
  · intro i hi
    obtain ⟨h0, hn, e⟩ := get_lms_id ht hl hi
    obtain ⟨r, hr0, hrn, hre⟩ := hv.surjective _ h0 (hlen.symm ▸ hn)
    have hn' : r < size order := by omega
    let q := (size order - 1 - r).toNat
    have hqc : (q : Int) = size order - 1 - r := by dsimp [q]; omega
    refine ⟨q, by change q < order.size; unfold size at hqc; omega, ?_⟩
    unfold seedAt
    rw [hqc, show size order - 1 - (size order - 1 - r) = r by omega,
      atInt r hr0 (by omega), hre, e]
  · intro q r hqr hr
    let a : Int := size order - 1 - (r : Int)
    let b : Int := size order - 1 - (q : Int)
    have hr' : (r : Int) < size order := by unfold size; omega
    have ha : 0 ≤ a := by dsimp [a]; omega
    have hab : a < b := by dsimp [a, b]; omega
    have hb : b < size names := by dsimp [b]; omega
    have haa := hv.in_bounds a ha (by omega)
    have hbb := hv.in_bounds b (by omega) hb
    have hlt := red.lift_order haa.1 haa.2 hbb.1 hbb.2 (hv.sorted a b ha hab hb)
    unfold seedAt
    rwa [atInt a ha (by omega), atInt b (by omega) (by omega)]

end Proofs.Cpp.SuffixArray
