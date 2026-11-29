import Proofs.Cpp.SuffixArray.InitialSeeds
import Proofs.Cpp.SuffixArray.Names

open Proofs.Cpp Proofs.Cpp.CommonPrefix Proofs.Cpp.SuffixOrder

namespace Proofs.Cpp.SuffixArray

theorem lex_view {a b : List Int} (h : a < b) :
    (a <+: b ∧ a.length < b.length) ∨
    ∃ (k : Nat) (ha : k < a.length) (hb : k < b.length),
      (∀ (j : Nat) (_hj : j < k), a[j]'(by omega) = b[j]'(by omega)) ∧ a[k] < b[k] := by
  change List.Lex (· < ·) a b at h
  induction h with
  | nil => exact Or.inl ⟨List.nil_prefix, by simp⟩
  | @rel x xs y ys h =>
    exact Or.inr ⟨0, by simp, by simp, fun j hj => by omega, h⟩
  | @cons x xs ys _ ih =>
    rcases ih with ⟨hp, hlt⟩ | ⟨k, hxs, hys, he, hlt⟩
    · obtain ⟨r, hr⟩ := hp
      exact Or.inl ⟨⟨r, by simp [hr]⟩, by simpa using hlt⟩
    · refine Or.inr ⟨k+1, by simpa using hxs, by simpa using hys, ?_, hlt⟩
      intro j hj
      cases j with
      | zero => rfl
      | succ j => exact he j (by omega)

theorem lms_block_end {s : Array Int} (input : HasSentinel s) {i : Int} (hi : LMS s i) :
    let e := blockEnd s true i
    i ≤ e ∧ LMS s e ∧ (e = i → i = size s - 1) ∧
      (∀ j, i < j → j < e → ¬ LMS s j) := by
  let e := blockEnd s true i
  have h := blockEnd_spec (strict := true) input.length hi.2.1 input.positive input.last
  by_cases hn : i < size s - 1
  · simp only [blockStart, Bool.true_and, decide_eq_true_eq, ite_eq_left hn] at h
    have hlo : i + 1 ≤ e := h.lower
    exact ⟨by omega, h.member, by omega, fun j hj hj' => h.first j (by omega) hj'⟩
  · have he : i = size s - 1 := by have := hi.2.1; omega
    simp only [blockStart, Bool.true_and, decide_eq_true_eq, ite_eq_right hn] at h
    have hi' := h.unique (NextLms.at_lms hi)
    exact ⟨by omega, h.member, fun _ => he, fun j hj hj' => by omega⟩

noncomputable def lmsChunk (s : Array Int) (i : Int) : List Int :=
  typedBlock s i (blockEnd s true i)

theorem lms_chunk_eq {s : Array Int} (input : HasSentinel s) {i j : Int}
    (hi : LMS s i) (hj : LMS s j) :
    SameLMS s i (blockEnd s true i) j (blockEnd s true j) ↔ lmsChunk s i = lmsChunk s j := by
  let e := blockEnd s true i
  let f := blockEnd s true j
  have ⟨hie, hem, _, _⟩ := lms_block_end input hi
  have ⟨hjf, hfm, _, _⟩ := lms_block_end input hj
  change i ≤ e at hie
  change j ≤ f at hjf
  change LMS s e at hem
  change LMS s f at hfm
  change SameLMS s i e j f ↔ typedBlock s i e = typedBlock s j f
  constructor
  · intro he
    have hEqType := same_lms_types he (le_of_lt hi.1) (le_of_lt hj.1) hem.2.1 hfm.2.1
      hem.2.2.2 hfm.2.2.2 input.positive input.last
    apply List.ext_getElem
    · rw [typedBlock_size, typedBlock_size]
      have := he.1
      omega
    · intro k hb hc
      rw [typedBlock_read hb, typedBlock_read hc]
      have hbound := hb
      rw [typedBlock_size] at hbound
      exact typedSymbol_eq.mpr ⟨he.2 _ (by omega) (by omega), hEqType _ (by omega) (by omega)⟩
  · intro he
    have hlen := congrArg List.length he
    rw [typedBlock_size, typedBlock_size] at hlen
    refine ⟨by omega, ?_⟩
    intro d hd hdl
    have ha : d.toNat < (typedBlock s i e).length := by rw [typedBlock_size]; omega
    have hb : d.toNat < (typedBlock s j f).length := by rw [typedBlock_size]; omega
    have hv : (typedBlock s i e)[d.toNat] = (typedBlock s j f)[d.toNat] := by
      simpa using List.getElem_of_eq he ha
    rw [typedBlock_read ha, typedBlock_read hb, show (d.toNat : Int) = d by omega] at hv
    exact (typedSymbol_eq.mp hv).1

private theorem lms_chunk_not_prefix {s : Array Int} (input : HasSentinel s) {i j : Int}
    (hi : LMS s i) (hj : LMS s j)
    (hPrefix : lmsChunk s i <+: lmsChunk s j) (hlen : (lmsChunk s i).length < (lmsChunk s j).length) : False := by
  obtain ⟨hie, hem, hlast, _⟩ := lms_block_end input hi
  obtain ⟨hjf, hfm, _, hbetween⟩ := lms_block_end input hj
  let e := blockEnd s true i
  let f := blockEnd s true j
  change i ≤ e at hie
  change j ≤ f at hjf
  have hb : e - i < f - j := by
    unfold lmsChunk at hlen
    rw [typedBlock_size, typedBlock_size] at hlen
    change (e + 1 - i).toNat < (f + 1 - j).toNat at hlen
    omega
  have diff (d : Int) (hd : 0 ≤ d) (hd' : d ≤ e - i) :
      get s (i + d) = get s (j + d) ∧ (IsS s (i+d) ↔ IsS s (j+d)) := by
    have ha : d.toNat < (typedBlock s i e).length := by rw [typedBlock_size]; omega
    have hf : d.toNat < (typedBlock s j f).length := by rw [typedBlock_size]; omega
    obtain ⟨r, hr⟩ := hPrefix
    change typedBlock s i e ++ r = typedBlock s j f at hr
    have hget := (List.getElem_of_eq hr.symm hf).trans (List.getElem_append_left ha)
    rw [typedBlock_read hf, typedBlock_read ha, show (d.toNat : Int) = d by omega] at hget
    exact typedSymbol_eq.mp hget.symm
  exact no_typed_lms_prefix hi hj hem hie hfm.2.1 hlast hbetween input.positive input.last hb
    (fun d hd h => (diff d hd h).1) (fun d hd h => (diff d hd h).2)

theorem lms_chunk_order {s : Array Int} (input : HasSentinel s) {i j : Int}
    (hi : LMS s i) (hj : LMS s j) (hkey : KeyLT s true i j) :
    lmsChunk s i ≤ lmsChunk s j := by
  by_contra! hrev
  rcases lex_view hrev with ⟨hp, hl⟩ | ⟨k, hjk, hik, hsame, hlt⟩
  · exact lms_chunk_not_prefix input hj hi hp hl
  · have getKey (a : Int) (r : Nat) (hr : r < (lmsChunk s a).length) :
        (inductionKey s true a)[r]'(by unfold inductionKey lmsChunk at *; simp; omega) =
          (lmsChunk s a)[r] :=
      List.getElem_append_left hr
    have hn0 : k < (inductionKey s true j).length := by unfold inductionKey lmsChunk at *; simp; omega
    have hn1 : k < (inductionKey s true i).length := by unfold inductionKey lmsChunk at *; simp; omega
    apply hkey.asymm
    apply lex_from_difference k hn0 hn1
    · intro r hr
      rw [getKey j r (by omega), getKey i r (by omega), hsame r hr]
    · rwa [getKey j k hjk, getKey i k hik]

theorem lms_chunk_order_lifts {s : Array Int} (input : HasSentinel s) {i j : Int}
    (hi : LMS s i) (hj : LMS s j) (hlt : lmsChunk s i < lmsChunk s j) :
    SuffixLT s i j := by
  rcases lex_view hlt with ⟨hp, hl⟩ | ⟨k, hik, hjk, he, hdiff⟩
  · exact (lms_chunk_not_prefix input hi hj hp hl).elim
  · let e := blockEnd s true i
    let f := blockEnd s true j
    have hE : e < size s := (lms_block_end input hi).2.1.2.1
    have hF : f < size s := (lms_block_end input hj).2.1.2.1
    change k < (typedBlock s i e).length at hik
    change k < (typedBlock s j f).length at hjk
    have hik' := hik
    have hjk' := hjk
    rw [typedBlock_size] at hik' hjk'
    have hm : Matches s i j (k : Int) := by
      refine ⟨le_of_lt hi.1, le_of_lt hj.1, by omega, by omega, by omega, ?_⟩
      intro d hd hd'
      have he' := he d.toNat (by omega)
      change (typedBlock s i e)[d.toNat]'(by omega) = (typedBlock s j f)[d.toNat]'(by omega) at he'
      rw [typedBlock_read, typedBlock_read, show (d.toNat : Int) = d by omega] at he'
      exact (typedSymbol_eq.mp he').1
    change (typedBlock s i e)[k] < (typedBlock s j f)[k] at hdiff
    rw [typedBlock_read hik, typedBlock_read hjk] at hdiff
    exact typed_difference hm (by omega) (by omega) input.positive input.last (typedSymbol_lt.mp hdiff)

end Proofs.Cpp.SuffixArray
