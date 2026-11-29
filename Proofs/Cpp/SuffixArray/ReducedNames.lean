import Proofs.Cpp.SuffixArray.Naming
import Proofs.Cpp.SuffixArray.Reduction

open Proofs.Cpp Proofs.Cpp.Gen Proofs.Cpp.CommonPrefix Proofs.Cpp.SuffixOrder

namespace Proofs.Cpp.SuffixArray

theorem sorted_nameKeys {s lms order ids : Array Int} {type : Array Bool}
    (input : HasSentinel s) (h : LmsOrder s lms order) (ht : Types s type 0)
    (hl : LmsPositions type lms ids (range 1 (size type))) :
    ∀ i j : Nat, i ≤ j → j < (nameKeys s order).size →
      (nameKeys s order)[i]! ≤ (nameKeys s order)[j]! := by
  intro i j hle hj
  have hj' : j < order.size := by simpa [nameKeys] using hj
  have hi' : i < order.size := by omega
  by_cases e : i = j
  · simp [e]
  · have hkey := List.pairwise_iff_getElem.mp h.sorted i j (by simpa using hi') (by simpa using hj') (by omega)
    have he : KeyLT s true (get order (i : Int)) (get order (j : Int)) := by
      simpa [get, getElem!_pos, hi', hj'] using hkey
    have hm (q : Nat) (hq : q < order.size) : LMS s (get order (q : Int)) := by
      rw [h.length] at hq
      exact h.mem ht hl (by omega) (by unfold size; omega)
    rw [nameKeys_get s order hi', nameKeys_get s order hj']
    exact lms_chunk_order input (hm i hi') (hm j hj') he

theorem sentinel_chunk_lt {s : Array Int} (input : HasSentinel s) {i : Int}
    (hi : LMS s i) (hin : i < size s - 1) :
    lmsChunk s (size s-1) < lmsChunk s i := by
  have hs := last_lms s input.length input.positive input.last
  have hpos := input.positive i (le_of_lt hi.1) hin
  let e := blockEnd s true (size s-1)
  let f := blockEnd s true i
  have he : size s-1 ≤ e := (lms_block_end input hs).1
  have hf : i ≤ f := (lms_block_end input hi).1
  change typedBlock s (size s-1) e < typedBlock s i f
  have h0 : 0 < (typedBlock s (size s-1) e).length := by rw [typedBlock_size]; omega
  have h1 : 0 < (typedBlock s i f).length := by rw [typedBlock_size]; omega
  apply lex_from_difference 0 h0 h1 (fun _ h => by omega)
  rw [typedBlock_read h0, typedBlock_read h1]
  apply typedSymbol_lt.mpr
  left
  simp [input.last, hpos]

theorem find_lms_rank {s lms order ids : Array Int} {type : Array Bool}
    (h : LmsOrder s lms order) (ht : Types s type 0)
    (hl : LmsPositions type lms ids (range 1 (size type))) {i : Int} (hi : LMS s i) :
    ∃ q : Nat, q < lms.size ∧ get order (q : Int) = i := by
  obtain ⟨q, hq, e⟩ := List.getElem_of_mem (h.perm.mem_iff.mpr ((lms_membership ht hl i).mpr hi))
  have hb : q < order.size := by simpa using hq
  exact ⟨q, h.length ▸ hb, by simpa [get, getElem!_pos, hb] using e⟩

theorem lms_at_last {s lms ids : Array Int} {type : Array Bool}
    (input : HasSentinel s) (ht : Types s type 0) (hl : LmsPositions type lms ids (range 1 (size type))) :
    0 < size lms ∧ get lms (size lms - 1) = size s - 1 := by
  have hs := last_lms s input.length input.positive input.last
  obtain ⟨h0, hn, he⟩ := get_lms_id ht hl hs
  refine ⟨by omega, ?_⟩
  suffices get ids (size s - 1) = size lms - 1 by rwa [← this]
  by_contra! hne
  have hlt : get ids (size s-1) < size lms-1 := by omega
  have h := lms_index_lt hl h0 (by omega : size lms-1 < size lms) hlt
  rw [he] at h
  let k := (size lms-1).toNat
  have hk : (k : Int) = size lms-1 := by dsimp [k]; omega
  have hb : k < lms.size := by unfold size at hk; omega
  have hin := (lms_position_id ht hl hb).1.2.1
  rw [hk] at hin
  omega

theorem name_reduction {s lms order ids names : Array Int} {type : Array Bool} {upper : Int}
    (input : HasSentinel s) (h : LmsOrder s lms order) (ht : Types s type 0)
    (hl : LmsPositions type lms ids (range 1 (size type))) (hs : names.size = lms.size)
    (hnames : ∀ q : Nat, q < lms.size →
      get names (get ids (get order (q : Int))) = (labelAt (nameKeys s order) q : Int))
    (hupper : upper = (labelAt (nameKeys s order) (lms.size-1) : Int)) :
    Reduction s names (get lms) ∧ Bounded names upper ∧
      0 < size names ∧ 2 * names.size ≤ s.size ∧ 0 ≤ upper ∧ upper < size names := by
  let K := nameKeys s order
  have hsorted := sorted_nameKeys input h ht hl
  have hsize : size names = size lms := by simp [size, hs]
  obtain ⟨hn, hlast⟩ := lms_at_last input ht hl
  have hkeysize : K.size = lms.size := by simp [K, nameKeys, h.length]
  have hm (i : Int) (hi : 0 ≤ i) (hin : i < size names) :
      LMS s (get lms i) ∧ get ids (get lms i) = i := by
    have he : (i.toNat : Int) = i := by omega
    rw [← he]
    exact lms_position_id ht hl (by unfold size at hsize hin; omega)
  have locate (i : Int) (hi : 0 ≤ i) (hin : i < size names) :
      ∃ q : Nat, q < lms.size ∧ get order (q : Int) = get lms i ∧ K[q]! = lmsChunk s (get lms i) ∧
        get names i = (labelAt K q : Int) := by
    obtain ⟨hil, hid⟩ := hm i hi hin
    obtain ⟨q, hq, he⟩ := find_lms_rank h ht hl hil
    have hq' : q < order.size := by rwa [h.length]
    have hd := hnames q hq
    rw [he, hid] at hd
    exact ⟨q, hq, he, by rw [nameKeys_get s order hq', he], hd⟩
  obtain ⟨qz, hqz, hoz, hkz, hnz⟩ := locate (size names-1) (by omega) (by omega)
  rw [hsize, hlast] at hkz hoz
  have hz : qz = 0 := by
    by_contra! he
    have hb : 0 < order.size := by rw [h.length]; omega
    have hlex := hsorted 0 qz (by omega) (by change qz < K.size; omega)
    change K[0]! ≤ K[qz]! at hlex
    rw [nameKeys_get s order hb, hkz] at hlex
    have h0 := h.mem ht hl (q := 0) (by omega) (by omega)
    have hqz' : qz < order.size := by rwa [h.length]
    have hne : get order (0 : Int) ≠ size s-1 := by
      intro e
      have eq : get ids (get order ((0 : Nat) : Int)) = get ids (get order (qz : Int)) := by
        rw [hoz]
        exact congrArg (get ids) e
      exact naming_distinct_id h ht hl (by omega : 0 < qz) hqz eq
    exact (not_le_of_gt (sentinel_chunk_lt input h0 (by have := h0.2.1; omega))) hlex
  have hzero : get names (size names-1) = 0 := by rw [hnz, hz]; rfl
  have hpos : ∀ i, 0 ≤ i → i < size names - 1 → 0 < get names i := by
    intro i hi hin
    obtain ⟨q, hq, _, hk, hv⟩ := locate i hi (by omega)
    have hlt := lms_index_lt hl hi (by omega : size lms-1 < size lms) (by omega : i < size lms-1)
    rw [hlast] at hlt
    have hchunk := sentinel_chunk_lt input (hm i hi (by omega)).1 hlt
    have hcompare := sorted_labels_lt K hsorted (i := 0) (j := q) (by omega) (by omega)
    rw [← hz, hkz, hk] at hcompare
    rw [hv]
    have hb := hcompare.mpr hchunk
    omega
  have hchunks (i j : Int) (hi : 0 ≤ i) (hin : i < size names) (hj : 0 ≤ j) (hjn : j < size names) :
      (get names i < get names j ↔ lmsChunk s (get lms i) < lmsChunk s (get lms j)) ∧
      (get names i = get names j ↔ lmsChunk s (get lms i) = lmsChunk s (get lms j)) := by
    obtain ⟨p, hp, _, hkp, hvp⟩ := locate i hi hin
    obtain ⟨q, hq, _, hkq, hvq⟩ := locate j hj hjn
    rw [hvp, hvq, ← hkp, ← hkq]
    by_cases hle : p ≤ q
    · simpa using And.intro (sorted_labels_lt K hsorted hle (by omega))
        (sorted_labels K hsorted hle (by omega))
    · have hle' : q ≤ p := by omega
      have hEq := sorted_labels K hsorted hle' (by omega)
      have hmon := label_mono K hle'
      have hkey := hsorted q p hle' (show p < K.size by omega)
      exact ⟨iff_of_false (by omega) (not_lt_of_ge hkey),
        by simpa [eq_comm] using hEq⟩
  refine ⟨⟨hzero, hpos, ?_, ?_, ?_⟩, ?_, by omega, ?_, ?_, ?_⟩
  · intro i j hi hin hj hjn he
    have h := (hm i hi hin).2
    rw [he, (hm j hj hjn).2] at h
    exact h.symm
  · intro i j hi hin hj hjn hlt
    exact lms_chunk_order_lifts input (hm i hi hin).1 (hm j hj hjn).1
      ((hchunks i j hi hin hj hjn).1.mp hlt)
  · intro i j hi hin hj hjn hne he
    have hi' : i < size names-1 := by
      by_contra! h
      have e : i = size names-1 := by omega
      have he' : get names j = 0 := by rw [← he, e, hzero]
      have := hpos j hj (by omega)
      omega
    have hj' : j < size names-1 := by
      by_contra! h
      have e : j = size names-1 := by omega
      have he' : get names i = 0 := by rw [he, e, hzero]
      have := hpos i hi (by omega)
      omega
    have hiL := (hm i hi hin).1
    have hjL := (hm j hj hjn).1
    have hei := endOf_eq_blockEnd input ht hl hi (by omega : i < size lms)
    have hej := endOf_eq_blockEnd input ht hl hj (by omega : j < size lms)
    have hni : get lms (i+1) = blockEnd s true (get lms i) := by simpa [endOf, show i+1 < size lms by omega] using hei
    have hnj : get lms (j+1) = blockEnd s true (get lms j) := by simpa [endOf, show j+1 < size lms by omega] using hej
    have hcmp := (lms_chunk_eq input hiL hjL).mpr ((hchunks i j hi hin hj hjn).2.mp he)
    rw [← hni, ← hnj] at hcmp
    exact same_lms_to_successor hcmp (le_of_lt hiL.1) (le_of_lt hjL.1)
      (lms_index_lt hl hi (by omega) (by omega)) (lms_index_lt hl hj (by omega) (by omega))
      (hm (i+1) (by omega) (by omega)).1.2.1 (hm (j+1) (by omega) (by omega)).1.2.1
  · intro i hin
    obtain ⟨q, hq, _, _, hv⟩ := locate (i : Int) (by omega) (by unfold size; omega)
    have hb := label_mono K (show q ≤ lms.size-1 by omega)
    change upper = (labelAt K (lms.size-1) : Int) at hupper
    omega
  · simpa [hs] using layout_shrinks ht hl
  · omega
  · have hb := label_le_index K (lms.size-1)
    change upper = (labelAt K (lms.size-1) : Int) at hupper
    unfold size at hn hsize ⊢
    omega

end Proofs.Cpp.SuffixArray
