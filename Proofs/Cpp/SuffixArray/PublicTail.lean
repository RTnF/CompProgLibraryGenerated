import Proofs.Cpp.SuffixArray.Sentinel

open Proofs.Cpp Proofs.Cpp.Gen Proofs.Cpp.CommonPrefix Proofs.Cpp.SuffixOrder Std.Do

namespace Proofs.Cpp.SuffixArray

structure Encoding {T : Type} [Inhabited T] [LinearOrder T]
    (s : Array T) (text : Array Int) (upper : Int) : Prop where
  length : size text = size s + 1
  positive : ∀ i, 0 ≤ i → i < size s → 0 < get text i
  sentinel : get text (size s) = 0
  bounded : Bounded text upper
  order : ∀ a b, 0 ≤ a → a < size s → 0 ≤ b → b < size s →
      (get text a < get text b ↔ get s a < get s b)

theorem drop_sentinel_spec (full : Array Int) (n t : Nat) (hlen : full.size = n+1) :
    ⦃fun c => ⌜c = t⌝⦄ cp.suffix_array_detail.drop_sentinel full
    ⦃⇓ sa c => ⌜sa.size = n ∧
      (∀ q : Nat, q < n → get sa (q : Int) = get full ((q : Int)+1)) ∧
      c = t + 1 + 3 * n⌝⦄ := by
  have he : size full-1 = (n : Int) := by simp [size, hlen]
  mvcgen [cp.suffix_array_detail.drop_sentinel]
  case inv1 =>
    exact ⇓⟨xs, output⟩ c => ⌜output.size = n ∧
      (∀ i : Nat, i < xs.prefix.length → get output (i : Int) = get full ((i : Int)+1)) ∧
      c = t + 1 + n + xs.prefix.length⌝
  all_goals simp +zetaDelta [he] at *
  case vc1.step =>
    rename_i pref cur suff cursor answer c hinv _
    have hcur : cur = (pref.length : Int) := by simpa using range_cursor cursor
    have hp := range_prefix_length cursor
    change pref.length < (size full - 1 - 0).toNat at hp
    have hb : pref.length < answer.size := by simpa [size, hlen, hinv.1] using hp
    refine ⟨hinv.1, ?_, by have := hinv.2.2; omega⟩
    intro q hq
    rw [hcur, getElemBang_set _ _ _ _ (by simpa using hb)]
    by_cases he : q = pref.length
    · subst q
      simp
    · have hf : q < pref.length := by omega
      simpa [he] using hinv.2.1 q hf
  case vc2.pre => simp_all [replicate]
  case vc3.post.success =>
    rename_i answer c hinv
    exact ⟨hinv.1, hinv.2.1, by have := hinv.2.2; omega⟩

theorem without_sentinel_spec {T : Type} [Inhabited T] [LinearOrder T]
    {s : Array T} {text : Array Int} {upper : Int}
    (enc : Encoding s text upper) (hf : text.size ≤ Cpp.fuel) (hu : 0 ≤ upper) (t : Nat) :
    ⦃fun c => ⌜c = t⌝⦄ cp.suffix_array_detail.without_sentinel text upper
    ⦃⇓ sa c => ⌜Valid s sa ∧ (c : Int) ≤ (t : Int) + 116 * (s.size + 1 : Nat) + 12 * (upper+1)⌝⦄ := by
  have hlen : text.size = s.size + 1 := by have := enc.length; unfold size at this; omega
  have hn : 0 < text.size := by omega
  have hlast : size text-1 = size s := by have := enc.length; omega
  obtain ⟨full, c, hrun, hv, hc⟩ := run_of_triple
    (sort_suffixes_spec text upper hn hf hu enc.bounded
      (fun i hi hin => enc.positive i hi (by omega)) (hlast.symm ▸ enc.sentinel) (t+1))
  have hfull : full.size = s.size+1 := by have := hv.length; unfold size at this; omega
  obtain ⟨sa, clock, hdrop, hsz, hcopy, hclock⟩ :=
    run_of_triple (drop_sentinel_spec full s.size c hfull)
  apply triple_of_run sa clock
  · simp [cp.suffix_array_detail.without_sentinel, tick, StateT.run_bind, hrun, hdrop]
  · refine ⟨drop_sentinel_valid hv enc.length enc.positive enc.sentinel enc.order
      (by simp [size, hsz]) ?_, by omega⟩
    intro q hq hqn
    have he : (q.toNat : Int) = q := by omega
    rw [← he]
    exact hcopy q.toNat (by unfold size at hqn; omega)

end Proofs.Cpp.SuffixArray
