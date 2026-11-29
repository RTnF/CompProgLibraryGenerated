import Proofs.Cpp.SuffixArray.Types

open Std.Do Proofs.Cpp Proofs.Cpp.CommonPrefix Proofs.Cpp.Gen

namespace Proofs.Cpp.SuffixArray

def LMS (s : Array Int) (i : Int) : Prop :=
  0 < i ∧ i < size s ∧ ¬IsS s (i - 1) ∧ IsS s i

theorem lms_separated {s : Array Int} {i j : Int}
    (hi : LMS s i) (hj : LMS s j) (hne : i < j) : i + 2 ≤ j := by
  by_contra! hc
  have he : j - 1 = i := by omega
  exact hj.2.2.1 (he.symm ▸ hi.2.2.2)

theorem last_lms (s : Array Int) (hn : 1 < size s)
    (hp : ∀ i, 0 ≤ i → i < size s - 1 → 0 < get s i)
    (hz : get s (size s - 1) = 0) : LMS s (size s - 1) := by
  refine ⟨by omega, by omega, ?_, Or.inl rfl⟩
  rw [show size s - 1 - 1 = size s - 2 by omega, IsS.next (by omega) (by omega) hp hz]
  rw [show size s - 2 + 1 = size s - 1 by omega, hz]
  have hp' := hp (size s - 2) (by omega) (by omega)
  omega

theorem lms_count {s lms : Array Int}
    (hl : ∀ r : Nat, r < lms.size → LMS s (get lms r))
    (horder : ∀ r : Nat, r + 1 < lms.size → get lms r < get lms (r + 1 : Nat)) :
    2 * lms.size ≤ s.size := by
  have lower (r : Nat) (hr : r < lms.size) : 2 * (r : Int) + 1 ≤ get lms r := by
    induction r with
    | zero =>
      have h := (hl 0 hr).1
      change 0 < get lms 0 at h
      change 2 * (0 : Int) + 1 ≤ get lms 0
      omega
    | succ r ih =>
      have h := lms_separated (hl r (by omega)) (hl (r + 1) hr) (horder r hr)
      have hb := ih (by omega)
      omega
  by_cases he : lms.size = 0
  · simp [he]
  · have hl' := (hl (lms.size - 1) (by omega)).2.1
    have h := lower (lms.size - 1) (by omega)
    unfold size at hl'
    omega

def SameLMS (s : Array Int) (a ae b be : Int) : Prop :=
  ae - a = be - b ∧ ∀ d, 0 ≤ d → d ≤ ae - a → get s (a + d) = get s (b + d)

theorem same_lms_spec (s : Array Int) {a ae b be : Int}
    (ha : 0 ≤ a) (hae : a ≤ ae) (hae' : ae < size s)
    (hb : 0 ≤ b) (hbe : b ≤ be) (hbe' : be < size s) (t : Nat) :
    ⦃fun c => ⌜c = t⌝⦄ cp.suffix_array_detail.same_lms s a ae b be
    ⦃⇓ eq c => ⌜(eq = true ↔ SameLMS s a ae b be) ∧ c ≤ t + 2 + (ae - a).toNat⌝⦄ := by
  have hlen : (range 0 (ae - a + 1)).length = (ae - a).toNat + 1 := by
    rw [range_length]
    omega
  mvcgen [cp.suffix_array_detail.same_lms]
  case inv1 =>
    exact ⇓⟨xs, status, _⟩ c =>
      ⌜(match status with
        | none => ∀ d, 0 ≤ d → d < (xs.prefix.length : Int) → get s (a + d) = get s (b + d)
        | some value => xs.suffix = [] ∧ value = false ∧ ¬ SameLMS s a ae b be) ∧
        c ≤ t + 1 + xs.prefix.length⌝
  all_goals simp +zetaDelta [hlen] at *
  case vc1.isTrue =>
    refine ⟨fun h => ?_, by omega⟩
    exact ‹¬ ae - a = be - b› h.1
  case vc2.step.isTrue =>
    rename_i pref cur suff hc _ c _ hinv he
    have hh := range_cursor hc
    have hl := range_prefix_length hc
    refine ⟨fun h => ?_, by have := hinv.2; omega⟩
    exact he (h.2 cur (by omega) (by omega))
  case vc3.step.isFalse =>
    rename_i pref cur suff hc state c _ hinv he
    have hh := range_cursor hc
    refine ⟨?_, by have := hinv.2; omega⟩
    have hprefix := hinv.1
    cases e : state.1 with
    | some value => simp [e] at hprefix
    | none =>
      simp only [e] at hprefix
      intro d hd hbound
      by_cases he' : d = cur
      · rwa [he']
      · exact hprefix d hd (by omega)
  case vc4.isFalse.pre => exact ⟨fun _ _ _ => by omega, by omega⟩
  case vc5.isFalse.post.success.h_1 =>
    rename_i state result hsome c _ hinv
    simp [hsome] at hinv
    obtain ⟨⟨rfl, hnone⟩, ht⟩ := hinv
    exact ⟨by simpa using hnone, by omega⟩
  case vc6.isFalse.post.success.h_2 =>
    rename_i state hnone c he hinv
    rw [hnone] at hinv
    refine ⟨⟨he, fun d hd hle => hinv.1 d hd (by have := le_max_left (ae - a) 0; omega)⟩, ?_⟩
    have := hinv.2
    omega

end Proofs.Cpp.SuffixArray
