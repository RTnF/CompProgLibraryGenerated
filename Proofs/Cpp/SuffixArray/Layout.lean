import Proofs.Cpp.SuffixArray.Lms
import Mathlib.Data.List.Pairwise

open Std.Do Proofs.Cpp Proofs.Cpp.CommonPrefix Proofs.Cpp.Gen

namespace Proofs.Cpp.SuffixArray

def isCandidate (type : Array Bool) (i : Int) : Bool :=
  !get type (i - 1) && get type i

theorem candidate_lms {s : Array Int} {type : Array Bool} {i : Int}
    (ht : Types s type 0) (hi : 0 < i) (hin : i < size s) :
    isCandidate type i = true ↔ LMS s i := by
  have h0 := ht.2 (i - 1) (by omega) (by omega) (by omega)
  have h1 := ht.2 i (by omega) (by omega) hin
  have h0' : get type (i - 1) = false ↔ ¬ IsS s (i - 1) := by
    rw [← h0]
    cases get type (i - 1) <;> simp
  simp [isCandidate, h0', h1, LMS, hi, hin]

theorem prefix_values {p r : List Int} {a b i j : Int}
    (hc : range a b = p ++ i :: r) (hj : j ∈ p) : a ≤ j ∧ j < i := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hj
  have hkr : k < (range a b).length := by rw [hc]; simp; omega
  have e : (range a b)[k] = p[k] := by
    have same := congrArg (fun l : List Int => l[k]?) hc
    rw [List.getElem?_eq_getElem hkr, List.getElem?_append_left hk, List.getElem?_eq_getElem hk] at same
    exact Option.some.inj same
  have he := range_cursor hc
  rw [← e]
  simp [range]
  omega

theorem mem_range_int {a b i : Int} : i ∈ range a b ↔ a ≤ i ∧ i < b := by
  simp only [range, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩
    omega
  · rintro ⟨h0, h1⟩
    exact ⟨(i - a).toNat, by omega, by omega⟩

def LmsPositions (type : Array Bool) (lms ids : Array Int) (pref : List Int) : Prop :=
  size ids = size type ∧ lms.toList = pref.filter (isCandidate type) ∧
  ∀ j, 0 ≤ j → j < size type →
    get ids j = if j ∈ lms.toList then (lms.toList.idxOf j : Int) else -1

theorem append_candidate {type : Array Bool} {lms ids : Array Int} {p r : List Int} {i : Int}
    (hc : range 1 (size type) = p ++ i :: r) (ht : isCandidate type i = true)
    (h : LmsPositions type lms ids p) :
    LmsPositions type (lms.push i) (set ids i (size lms)) (p ++ [i]) := by
  have hmem : i ∈ range 1 (size type) := by rw [hc]; simp
  obtain ⟨hi, hin⟩ := mem_range_int.mp hmem
  have hwrite : i < size ids := by rw [h.1]; omega
  have hnot : i ∉ lms.toList := by
    intro hnew
    rw [h.2.1] at hnew
    have hprior := (prefix_values hc (List.mem_of_mem_filter hnew)).2
    omega
  refine ⟨by simpa [size] using h.1, by simp [h.2.1, ht], ?_⟩
  intro j hj hjn
  simp only [Array.toList_push]
  by_cases e : j = i
  · subst j
    rw [get_set_at (by omega) hwrite]
    simp [List.idxOf_append_of_notMem hnot, size]
  · rw [get_set_other (by omega) hwrite hj e, h.2.2 j hj hjn]
    by_cases hp : j ∈ lms.toList
    · simp [hp, List.idxOf_append_of_mem hp]
    · simp [hp, e]

theorem skip_candidate {type : Array Bool} {lms ids : Array Int} {p : List Int} {i : Int}
    (ht : isCandidate type i = false) (h : LmsPositions type lms ids p) :
    LmsPositions type lms ids (p ++ [i]) := by
  simpa [LmsPositions, ht] using h

theorem lms_positions_spec (type : Array Bool) (ids : Array Int)
    (hsize : size ids = size type)
    (hinit : ∀ j, 0 ≤ j → j < size type → get ids j = -1) (t : Nat) :
    ⦃fun c => ⌜c = t⌝⦄ cp.suffix_array_detail.lms_positions type ids
    ⦃⇓ r c => ⌜LmsPositions type r.1 r.2 (range 1 (size type)) ∧
      c ≤ t + 1 + type.size + 2 * r.1.size⌝⦄ := by
  mvcgen [cp.suffix_array_detail.lms_positions]
  case inv1 =>
    exact ⇓⟨xs, ids, lms⟩ c =>
      ⌜LmsPositions type lms ids xs.prefix ∧
        c ≤ t + 1 + xs.prefix.length + lms.size⌝
  all_goals simp +zetaDelta at *
  case vc1.step.isTrue =>
    rename_i pref i suff hc state _ _ c hinv _ _ ht
    have he : isCandidate type i = true := by simp [isCandidate, ht.1, ht.2]
    exact ⟨append_candidate hc he hinv.1, by have ht := hinv.2; omega⟩
  case vc2.step.isFalse =>
    rename_i pref i suff hc state _ _ c hinv ht
    have hf : isCandidate type i = false := by
      unfold isCandidate
      cases e : get type (i - 1)
      · simp [ht e]
      · simp
    exact ⟨skip_candidate hf hinv.1, by have ht := hinv.2; omega⟩
  case vc3.pre =>
    exact ⟨⟨hsize, rfl, by simpa using hinit⟩, by omega⟩
  case vc4.post.success =>
    rename_i state _ _ c hinv
    refine ⟨hinv.1, ?_⟩
    have ht := hinv.2
    rw [range_length] at ht
    unfold size at ht
    omega

theorem ordered_range (start stop : Int) : (range start stop).Pairwise (· < ·) := by
  rw [range, List.pairwise_map]
  exact List.pairwise_lt_range.imp (fun h => by omega)

theorem lms_membership {s lms ids : Array Int} {type : Array Bool}
    (ht : Types s type 0) (hl : LmsPositions type lms ids (range 1 (size type))) (i : Int) :
    i ∈ lms.toList ↔ LMS s i := by
  rw [hl.2.1, List.mem_filter, mem_range_int, ht.1]
  constructor
  · rintro ⟨⟨hi, hn⟩, hx⟩
    exact (candidate_lms ht (by omega) hn).mp hx
  · intro hi
    exact ⟨⟨by have := hi.1; omega, hi.2.1⟩, (candidate_lms ht hi.1 hi.2.1).mpr hi⟩

theorem lms_strict {lms ids : Array Int} {type : Array Bool}
    (hl : LmsPositions type lms ids (range 1 (size type))) :
    ∀ a b : Nat, a < b → b < lms.size → get lms (a : Int) < get lms (b : Int) := by
  have hsort := (ordered_range 1 (size type)).filter (isCandidate type)
  rw [← hl.2.1] at hsort
  intro a b hab hb
  have ba : a < lms.size := by omega
  have hf : a < lms.toList.length := by simpa using ba
  have hf' : b < lms.toList.length := by simpa using hb
  have hf'' : (⟨a, hf⟩ : Fin lms.toList.length) < ⟨b, hf'⟩ := hab
  have hget := hsort.rel_get_of_lt hf''
  simpa [get, getElem!_pos, ba, hb] using hget

theorem layout_shrinks {s lms ids : Array Int} {type : Array Bool}
    (ht : Types s type 0) (hl : LmsPositions type lms ids (range 1 (size type))) :
    2 * lms.size ≤ s.size := by
  apply lms_count
  · intro i hi
    apply (lms_membership ht hl _).mp
    have hin : i < lms.toList.length := by simpa using hi
    have hmem := List.getElem_mem (l := lms.toList) hin
    simpa [get, getElem!_pos, hi] using hmem
  · intro i hi
    exact lms_strict hl i (i + 1) (by omega) hi

end Proofs.Cpp.SuffixArray
