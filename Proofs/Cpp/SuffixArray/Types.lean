import Proofs.Cpp.Gen.SuffixArray
import Proofs.Cpp.Lib.SuffixOrder
import Proofs.Cpp.SegmentTree

open Std.Do Proofs.Cpp Proofs.Cpp.CommonPrefix Proofs.Cpp.Gen Proofs.Cpp.SuffixOrder

namespace Proofs.Cpp.SuffixArray

def IsS (s : Array Int) (i : Int) : Prop :=
  i = size s - 1 ∨ SuffixLT s i (i + 1)

theorem suffix_symbol {s : Array Int} {i j : Int}
    (hi : 0 ≤ i) (hi' : i < size s) (hj : 0 ≤ j) (hj' : j < size s)
    (e : get s i < get s j) : SuffixLT s i j := by
  exact ⟨0, Matches.zero s hi hj (by omega) (by omega),
    Or.inr ⟨by omega, by omega, by simpa using e⟩⟩

theorem suffix_prepend {s : Array Int} {i j : Int} (hi : 0 ≤ i) (hj : 0 ≤ j)
    (he : get s i = get s j) (h : SuffixLT s (i + 1) (j + 1)) :
    SuffixLT s i j := by
  obtain ⟨k, ⟨_, _, hk, hbi, hbj, hmatches⟩, hcmp⟩ := h
  refine ⟨k + 1, ⟨hi, hj, by omega, by omega, by omega, ?_⟩, ?_⟩
  · intro d hd hd'
    by_cases he' : d = 0
    · simpa [he'] using he
    · have hm := hmatches (d - 1) (by omega) (by omega)
      rwa [show i + 1 + (d - 1) = i + d by omega,
        show j + 1 + (d - 1) = j + d by omega] at hm
  · rwa [show i + (k + 1) = i + 1 + k by omega, show j + (k + 1) = j + 1 + k by omega]

theorem IsS.next {s : Array Int} {i : Int} (hi : 0 ≤ i) (hin : i + 1 < size s)
    (hpositive : ∀ j, 0 ≤ j → j < size s - 1 → 0 < get s j)
    (hzero : get s (size s - 1) = 0) :
    IsS s i ↔ get s i < get s (i + 1) ∨ (get s i = get s (i + 1) ∧ IsS s (i + 1)) := by
  have hiend : i ≠ size s - 1 := by omega
  constructor
  · rintro (he | hcmp)
    · omega
    · rcases lt_trichotomy (get s i) (get s (i + 1)) with hlt | he | hgt
      · exact Or.inl hlt
      · exact Or.inr ⟨he, Or.inr (hcmp.shift (by omega) he)⟩
      · exact (hcmp.asymm (suffix_symbol (by omega) hin hi (by omega) hgt)).elim
  · rintro (hlt | ⟨he, he' | htail⟩)
    · exact Or.inr (suffix_symbol hi (by omega) (by omega) hin hlt)
    · have hp := hpositive i hi (by omega)
      rw [he', hzero] at he
      omega
    · exact Or.inr (by
        have h := suffix_prepend hi (by omega : 0 ≤ i + 1) he htail
        convert h using 1)

theorem bool_set_here {a : Array Bool} {i : Int} {x : Bool} (hi : 0 ≤ i) (hin : i < size a) :
    get (set a i x) i = x := by
  have hnat : i.toNat < a.size := by unfold size at hin; omega
  simpa [get] using getElemBang_set a i x i.toNat hnat

theorem bool_set_else {a : Array Bool} {i j : Int} {x : Bool}
    (hi : 0 ≤ i) (hin : i < size a) (hj : 0 ≤ j) (hne : j ≠ i) :
    get (set a i x) j = get a j := by
  have hnat : i.toNat < a.size := by unfold size at hin; omega
  have hne' : j.toNat ≠ i.toNat := by omega
  simpa [get, hne'] using getElemBang_set a i x j.toNat hnat

def Types (s : Array Int) (type : Array Bool) (low : Int) : Prop :=
  size type = size s ∧ ∀ i, 0 ≤ i → low ≤ i → i < size s → (get type i = true ↔ IsS s i)

theorem s_types_spec (s : Array Int) (hn : 0 < s.size)
    (hp : ∀ i, 0 ≤ i → i < size s - 1 → 0 < get s i)
    (hz : get s (size s - 1) = 0) (t : Nat) :
    ⦃fun c => ⌜c = t⌝⦄ cp.suffix_array_detail.s_types s
    ⦃⇓ type c => ⌜Types s type 0 ∧ c ≤ t + 3 * s.size⌝⦄ := by
  mvcgen [cp.suffix_array_detail.s_types]
  case inv1 =>
    exact ⇓⟨xs, type⟩ c =>
      ⌜Types s type (size s - 1 - (xs.prefix.length : Int)) ∧
        c ≤ t + 1 + s.size + xs.prefix.length⌝
  all_goals simp +zetaDelta at *
  case vc1.step =>
    rename_i pref i suff hc type c hinv _
    obtain ⟨he, hl⟩ := SegmentTree.rangeDown_cursor hc
    have hi : 0 ≤ i := by omega
    have hin : i < size s := by omega
    have hn' : i + 1 < size s := by omega
    have hs := hinv.1.1
    have hw : i < size type := by omega
    have hh := hinv.1.2 (i + 1) (by omega) (by omega) hn'
    refine ⟨⟨by simpa [size] using hs, ?_⟩, by have ht := hinv.2; omega⟩
    intro j hj0 hj1 hj2
    by_cases e : j = i
    · subst j
      rw [bool_set_here hi hw]
      simpa [hh] using (IsS.next hi hn' hp hz).symm
    · rw [bool_set_else hi hw hj0 e]
      exact hinv.1.2 j hj0 (by omega) hj2
  case vc2.pre =>
    have hn' : 0 < size s := by unfold size; omega
    have hs : size (replicate (size s) false) = size s := by simp [size, replicate]
    refine ⟨⟨by simp [size, replicate], ?_⟩, by simp [size]; omega⟩
    intro i hi hlow hin
    have he : i = size s - 1 := by omega
    rw [he, bool_set_here (by omega) (by omega)]
    simp [IsS]
  case vc3.post.success =>
    rename_i type c hinv
    have he : (rangeDown 0 (size s - 2)).length = s.size - 1 := by
      simp [rangeDown, size]
      omega
    obtain ⟨h, ht⟩ := hinv
    rw [he] at h ht
    have hc : size s - 1 - ((s.size - 1 : Nat) : Int) = 0 := by unfold size; omega
    rw [hc] at h
    refine ⟨h, ?_⟩
    have hsize := h.1
    unfold size at hsize
    omega

end Proofs.Cpp.SuffixArray
