import Proofs.Cpp.Gen.SuffixArray
import Proofs.Cpp.SuffixArray.PublicTail
import Proofs.Cpp.LcpArray
import Proofs.Cpp.SortUtil

open Proofs.Cpp Proofs.Cpp.Gen Proofs.Cpp.CommonPrefix Proofs.Cpp.SuffixOrder Std.Do

namespace Proofs.Cpp.SuffixArray

structure EncodedPrefix (n : Nat) (value : Int → Int) (p : Nat) (text : Array Int) : Prop where
  length : text.size = n + 1
  sentinel : get text (n : Int) = 0
  contents : ∀ i, 0 ≤ i → i < (p : Int) → get text i = value i

theorem EncodedPrefix.start (n : Nat) (value : Int → Int) :
    EncodedPrefix n value 0 (replicate ((n : Int)+1) 0) := by
  refine ⟨by simp [replicate], ?_, fun _ _ _ => by omega⟩
  simp [get, replicate]

theorem EncodedPrefix.step {n p : Nat} {value : Int → Int} {text : Array Int}
    (h : EncodedPrefix n value p text) (hp : p < n) :
    EncodedPrefix n value (p+1) (set text (p : Int) (value (p : Int))) := by
  have hsize : (p : Int) < size text := by have := h.length; unfold size; omega
  refine ⟨by simp [h.length], ?_, ?_⟩
  · rw [get_set_other (by omega) hsize (by omega) (by omega), h.sentinel]
  · intro i hi hin
    by_cases e : i = (p : Int)
    · subst i
      exact get_set_at (by omega) hsize
    · rw [get_set_other (by omega) hsize hi e]
      exact h.contents i hi (by omega)

theorem EncodedPrefix.encoding {T : Type} [Inhabited T] [LinearOrder T]
    {s : Array T} {text : Array Int} {value : Int → Int} {upper : Int}
    (h : EncodedPrefix s.size value s.size text) (hu : 0 ≤ upper)
    (hv : ∀ i, 0 ≤ i → i < size s → 0 < value i ∧ value i ≤ upper)
    (hc : ∀ a b, 0 ≤ a → a < size s → 0 ≤ b → b < size s →
      (value a < value b ↔ get s a < get s b)) : Encoding s text upper := by
  refine ⟨by simp [size, h.length], ?_, h.sentinel, ?_, ?_⟩
  · intro i hi hin
    rw [h.contents i hi hin]
    exact (hv i hi hin).1
  · intro i hi
    have hl := h.length
    by_cases e : i = s.size
    · subst i
      rw [h.sentinel]
      exact ⟨le_rfl, hu⟩
    · have hi' : (i : Int) < size s := by unfold size; omega
      rw [h.contents _ (by omega) hi']
      exact ⟨(hv _ (by omega) hi').1.le, (hv _ (by omega) hi').2⟩
  · intro a b ha han hb hbn
    rw [h.contents a ha han, h.contents b hb hbn]
    exact hc a b ha han hb hbn

theorem encoded_sort {T : Type} [Inhabited T] [LinearOrder T]
    {s : Array T} {text : Array Int} {value : Int → Int} {upper : Int}
    (hn : s.size ≤ 100000000) (h : EncodedPrefix s.size value s.size text) (hu : 0 ≤ upper)
    (hv : ∀ i, 0 ≤ i → i < size s → 0 < value i ∧ value i ≤ upper)
    (hc : ∀ a b, 0 ≤ a → a < size s → 0 ≤ b → b < size s →
      (value a < value b ↔ get s a < get s b)) (t : Nat) :
    ⦃fun c => ⌜c = t⌝⦄ cp.suffix_array_detail.without_sentinel text upper
    ⦃⇓ sa c => ⌜Valid s sa ∧ (c : Int) ≤ (t : Int) + 116 * (s.size + 1 : Nat) + 12 * (upper+1)⌝⦄ :=
  without_sentinel_spec (h.encoding hu hv hc)
    (by have := h.length; unfold Cpp.fuel; omega) hu t

theorem empty_suffix {T : Type} [Inhabited T] [LinearOrder T] {s : Array T}
    (h : s.size = 0) : Valid s ([] : List Int).toArray := by
  refine ⟨by simp [size, h], ?_, ?_, ?_, ?_⟩ <;> simp [size, h] <;> omega

theorem suffix_array_bounded_spec (s : Array Int) (upper : Int) (hs : Bounded s upper)
    (hu : 0 ≤ upper) (hup : upper ≤ 100000000) (hn : s.size ≤ 100000000) (t : Nat) :
    ⦃fun c => ⌜c = t⌝⦄ cp.suffix_array_vec_int s upper
    ⦃⇓ sa c => ⌜Valid s sa ∧ (c : Int) ≤ (t : Int) + 120 * (s.size+1 : Nat) + 12 * (upper+2)⌝⦄ := by
  have call_spec (text : Array Int) :
      ⦃fun c => ⌜EncodedPrefix s.size (fun i => get s i + 1) s.size text ∧ c ≤ t+2+2*s.size⌝⦄
      cp.suffix_array_detail.without_sentinel text (upper+1)
      ⦃⇓ sa c => ⌜Valid s sa ∧ (c : Int) ≤ (t : Int) + 120 * (s.size+1 : Nat) + 12 * (upper+2)⌝⦄ := by
    apply Triple.iff.mpr
    intro c hc
    change EncodedPrefix s.size (fun i => get s i + 1) s.size text ∧ c ≤ t+2+2*s.size at hc
    have hval (i : Int) (hi : 0 ≤ i) (hin : i < size s) : 0 < get s i+1 ∧ get s i+1 ≤ upper+1 := by
      have e : (i.toNat : Int) = i := by omega
      have h := hs i.toNat (by unfold size at hin; omega)
      rw [e] at h
      exact ⟨by have := h.1; omega, by have := h.2; omega⟩
    obtain ⟨sa, clock, he, hv, ht⟩ := run_of_triple
      (encoded_sort hn hc.1 (by omega : 0 ≤ upper+1) hval (by intros; omega) c)
    simp [wp, he]
    exact ⟨hv, by omega⟩
  mvcgen [cp.suffix_array_vec_int, call_spec]
  case inv1 =>
    exact ⇓⟨xs, text⟩ c => ⌜EncodedPrefix s.size (fun i => get s i+1) xs.prefix.length text ∧
      c ≤ t + 2 + s.size + xs.prefix.length⌝
  all_goals simp +zetaDelta [size] at *
  case vc1.isTrue =>
    exact ⟨empty_suffix (by simp_all), by omega⟩
  case vc2.step =>
    rename_i pref cur suff cursor text c hinv _ _
    have hc : cur = (pref.length : Int) := by simpa using range_cursor cursor
    have hp := range_prefix_length cursor
    change pref.length < (size s - 0).toNat at hp
    rw [hc]
    exact ⟨hinv.1.step (by simpa [size] using hp), by have := hinv.2; omega⟩
  case vc3.isFalse.pre =>
    exact ⟨EncodedPrefix.start s.size _, by omega⟩
  case vc4.isFalse.post.success =>
    exact ⟨‹_ ∧ _›.1, by have : _ ≤ _ := ‹_ ∧ _›.2; omega⟩


open Proofs.Cpp.LcpArray (byteValue ByteEncoding get_byte size_bytes)

theorem suffix_array_string_spec (s : Array Int) (hbytes : ByteEncoding s)
    (hn : s.size ≤ 100000000) (t : Nat) :
    ⦃fun c => ⌜c = t⌝⦄ cp.suffix_array_string s
    ⦃⇓ sa c => ⌜Valid (s.map byteValue) sa ∧ (c : Int) ≤ (t : Int) + 120 * (s.size+1 : Nat) + 3084⌝⦄ := by
  have hcast := CharCount.signed_size s (by omega)
  let value := fun i => byteValue (get s i) + 1
  have call_spec (text : Array Int) :
      ⦃fun c => ⌜EncodedPrefix s.size value s.size text ∧ c ≤ t+2+2*s.size⌝⦄
      cp.suffix_array_detail.without_sentinel text 256
      ⦃⇓ sa c => ⌜Valid (s.map byteValue) sa ∧ (c : Int) ≤ (t : Int) + 120 * (s.size+1 : Nat) + 3084⌝⦄ := by
    apply Triple.iff.mpr
    intro c hc
    change EncodedPrefix s.size value s.size text ∧ c ≤ t+2+2*s.size at hc
    have hval (i : Int) (hi : 0 ≤ i) (hin : i < size (s.map byteValue)) : 0 < value i ∧ value i ≤ 256 := by
      rw [size_bytes] at hin
      rcases hbytes with hs | hu
      · have h := hs i hi hin
        unfold value byteValue
        split <;> omega
      · have h := hu i hi hin
        unfold value byteValue
        split <;> omega
    have hcmp (a b : Int) (ha : 0 ≤ a) (han : a < size (s.map byteValue))
        (hb : 0 ≤ b) (hbn : b < size (s.map byteValue)) :
        value a < value b ↔ get (s.map byteValue) a < get (s.map byteValue) b := by
      rw [size_bytes] at han hbn
      rw [get_byte ha han, get_byte hb hbn]
      unfold value
      omega
    have hprefix : EncodedPrefix (s.map byteValue).size value (s.map byteValue).size text := by simpa using hc.1
    obtain ⟨sa, clock, he, hv, ht⟩ := run_of_triple
      (encoded_sort (s := s.map byteValue) (by simpa using hn) hprefix (by omega) hval hcmp c)
    simp [wp, he]
    exact ⟨hv, by simp at ht; omega⟩
  mvcgen [cp.suffix_array_string, call_spec]
  case inv1 =>
    exact ⇓⟨xs, text⟩ c => ⌜EncodedPrefix s.size value xs.prefix.length text ∧
      c ≤ t + 2 + s.size + xs.prefix.length⌝
  all_goals simp +zetaDelta [hcast, size] at *
  case vc1.step.isTrue =>
    rename_i pref cur suff cursor text c hinv _ _ _ _ htest
    change range 0 (toSigned 32 (UInt64.ofInt (s.size : Int)).toNat) = _ at cursor
    rw [hcast] at cursor
    have hc : cur = (pref.length : Int) := by simpa using range_cursor cursor
    have hp : pref.length < s.size := by simpa using range_prefix_length cursor
    have hv : byteValue (get s (pref.length : Int)) = get s (pref.length : Int) + 256 := by
      rw [← hc]
      simp [byteValue, htest]
    simp only [get, Int.toNat_natCast] at hv
    rw [hc]
    simpa [hv] using And.intro (hinv.1.step hp) (show c+1 ≤ t+2+s.size+(pref.length+1) by have := hinv.2; omega)
  case vc2.step.isFalse =>
    rename_i pref cur suff cursor text c hinv _ _ _ htest
    change range 0 (toSigned 32 (UInt64.ofInt (s.size : Int)).toNat) = _ at cursor
    rw [hcast] at cursor
    have hc : cur = (pref.length : Int) := by simpa using range_cursor cursor
    have hp : pref.length < s.size := by simpa using range_prefix_length cursor
    have hv : byteValue (get s (pref.length : Int)) = get s (pref.length : Int) := by
      rw [← hc]
      simp [byteValue, not_lt_of_ge htest]
    simp only [get, Int.toNat_natCast] at hv
    rw [hc]
    simpa [hv] using And.intro (hinv.1.step hp) (show c+1 ≤ t+2+s.size+(pref.length+1) by have := hinv.2; omega)
  case vc3.pre => exact ⟨EncodedPrefix.start s.size _, by omega⟩
  case vc4.post.success => exact ⟨‹_ ∧ _›.1, by have : _ ≤ _ := ‹_ ∧ _›.2; omega⟩

open Proofs.Cpp.SortUtil

theorem lowerBound_order_on_members {T : Type} [Inhabited T] [LinearOrder T]
    {alphabet : Array T} (h : alphabet.toList.Pairwise (· < ·)) {a b : T}
    (ha : a ∈ alphabet.toList) (hb : b ∈ alphabet.toList) :
    lowerBound alphabet a < lowerBound alphabet b ↔ a < b := by
  obtain ⟨ha0, hba, hea⟩ := lowerBound_found alphabet h a ha
  obtain ⟨hb0, hbb, heb⟩ := lowerBound_found alphabet h b hb
  constructor
  · intro hlt
    exact hea ▸ heb ▸ strict_idx alphabet h _ _ (by omega) hbb
  · intro hlt
    by_contra! hge
    rcases eq_or_lt_of_le hge with he | hgt
    · have he' : (lowerBound alphabet a).toNat = (lowerBound alphabet b).toNat := by omega
      rw [he', heb] at hea
      exact (lt_irrefl _) (hea ▸ hlt)
    · have hrev := strict_idx alphabet h _ _ (by omega : (lowerBound alphabet b).toNat < (lowerBound alphabet a).toNat) hba
      rw [hea, heb] at hrev
      exact lt_asymm hlt hrev

theorem suffix_array_vector_spec {T : Type} [Inhabited T] [LinearOrder T]
    (s : Array T) (hn : s.size ≤ 100000000) (t : Nat) :
    ⦃fun c => ⌜c = t⌝⦄ cp.suffix_array_vec s
    ⦃⇓ sa c => ⌜Valid s sa ∧
      (c : Int) ≤ (t : Int) + 136 * (s.size+1 : Nat) + sortCost s.size + s.size*(Nat.log2 s.size+2)⌝⦄ := by
  let alphabet := Cpp.unique (Cpp.sort s)
  let value := fun i => lowerBound alphabet (get s i) + 1
  let loopCost := Nat.log2 s.size + 2
  let initCost := t + 2 + 3*s.size + sortCost s.size
  have halphabet : alphabet.size ≤ s.size := by
    have hu := unique_size (Cpp.sort s)
    simpa [alphabet, sort_size] using hu
  have hlogs : Nat.log2 alphabet.size ≤ Nat.log2 s.size := log2_mono2 _ _ halphabet
  have hsorted := (unique_sorted (Cpp.sort s) (sort_sorted s)).1
  have has (i : Int) (hi : 0 ≤ i) (hin : i < size s) : get s i ∈ alphabet.toList := by
    have hb : i.toNat < s.size := by unfold size at hin; omega
    exact mem_unique_sort s i.toNat hb
  have call_spec (text : Array Int) :
      ⦃fun c => ⌜EncodedPrefix s.size value s.size text ∧ c ≤ initCost + s.size*loopCost⌝⦄
      cp.suffix_array_detail.without_sentinel text (size alphabet)
      ⦃⇓ sa c => ⌜Valid s sa ∧
        (c : Int) ≤ (t : Int) + 136 * (s.size+1 : Nat) + sortCost s.size + s.size*(Nat.log2 s.size+2)⌝⦄ := by
    apply Triple.iff.mpr
    intro c hc
    change EncodedPrefix s.size value s.size text ∧ c ≤ initCost+s.size*loopCost at hc
    have hval (i : Int) (hi : 0 ≤ i) (hin : i < size s) : 0 < value i ∧ value i ≤ size alphabet := by
      obtain ⟨h0, h1, _⟩ := lowerBound_found alphabet hsorted _ (has i hi hin)
      unfold value size
      omega
    have hcmp (a b : Int) (ha : 0 ≤ a) (han : a < size s) (hb : 0 ≤ b) (hbn : b < size s) :
        value a < value b ↔ get s a < get s b := by
      simpa [value] using lowerBound_order_on_members hsorted (has a ha han) (has b hb hbn)
    obtain ⟨sa, clock, he, hv, ht⟩ := run_of_triple
      (encoded_sort hn hc.1 (by unfold size; omega) hval hcmp c)
    simp [wp, he]
    refine ⟨hv, ?_⟩
    have hb := hc.2
    unfold initCost loopCost at hb
    unfold size at ht
    have hb' : (c : Int) ≤ (t : Int) + 2 + 3*s.size + sortCost s.size +
        (s.size : Int)*((Nat.log2 s.size : Int)+2) := by exact_mod_cast hb
    push_cast
    omega
  mvcgen [cp.suffix_array_vec, call_spec]
  case inv1 =>
    exact ⇓⟨xs, text⟩ c => ⌜EncodedPrefix s.size value xs.prefix.length text ∧
      c ≤ initCost + xs.prefix.length*loopCost⌝
  all_goals simp +zetaDelta [size, sort_size] at *
  case vc1.step =>
    rename_i pref cur suff cursor text c hinv _ _
    have hc : cur = (pref.length : Int) := by simpa using range_cursor cursor
    have hp := range_prefix_length cursor
    change pref.length < (size s - 0).toNat at hp
    rw [hc]
    refine ⟨hinv.1.step (by simpa [size] using hp), ?_⟩
    rw [Nat.add_mul, Nat.one_mul]
    have ht := hinv.2
    omega
  case vc2.pre => exact ⟨EncodedPrefix.start s.size _, by omega⟩
  case vc3.post.success => assumption

end Proofs.Cpp.SuffixArray
