import Proofs.Cpp.SuffixArray.Collect

open Proofs.Cpp Proofs.Cpp.Gen Std.Do

namespace Proofs.Cpp.SuffixArray

theorem lms_index_lt {seeds ids : Array Int} {type : Array Bool}
    (h : LmsPositions type seeds ids (range 1 (size type))) {i j : Int}
    (hi : 0 ≤ i) (hj : j < size seeds) (hij : i < j) :
    get seeds i < get seeds j := by
  have he : (i.toNat : Int) = i := by omega
  have hf : (j.toNat : Int) = j := by omega
  rw [← he, ← hf]
  exact lms_strict h i.toNat j.toNat (by omega) (by unfold size at hj; omega)

theorem lms_index_lt_of_value {seeds ids : Array Int} {type : Array Bool}
    (h : LmsPositions type seeds ids (range 1 (size type))) {i j : Int}
    (hi : 0 ≤ i) (hin : i < size seeds) (hj : 0 ≤ j) (hjn : j < size seeds)
    (hlt : get seeds i < get seeds j) : i < j := by
  rcases lt_trichotomy i j with hlt' | rfl | hgt
  · exact hlt'
  · omega
  · have := lms_index_lt h hj hin hgt
    omega

def endOf (seeds : Array Int) (id : Int) : Int :=
  if id + 1 < size seeds then get seeds (id + 1) else get seeds id

theorem lms_end_run (seeds : Array Int) (id : Int) (t : Nat) :
    (cp.suffix_array_detail.lms_end seeds id).run t = some (endOf seeds id, t + 1) := by
  simp [cp.suffix_array_detail.lms_end, endOf, StateT.run_bind, tick]
  split <;> rfl

theorem endOf_eq_blockEnd {text seeds ids : Array Int} {type : Array Bool}
    (input : HasSentinel text) (ht : Types text type 0)
    (hl : LmsPositions type seeds ids (range 1 (size type))) {id : Int}
    (hi : 0 ≤ id) (hin : id < size seeds) :
    endOf seeds id = blockEnd text true (get seeds id) := by
  have mem (k : Int) (hk : 0 ≤ k) (hkn : k < size seeds) : LMS text (get seeds k) := by
    have hc : (k.toNat : Int) = k := by omega
    rw [← hc]
    exact (lms_position_id ht hl (by unfold size at hkn; omega)).1
  let i := get seeds id
  have him : LMS text i := mem id hi hin
  have hblock := blockEnd_spec (strict := true) input.length him.2.1 input.positive input.last
  unfold endOf
  split
  · rename_i hnext
    let j := get seeds (id + 1)
    have hlt : i < j := lms_index_lt hl hi hnext (by omega)
    have hjm : LMS text j := mem _ (by omega) hnext
    have hjn := hjm.2.1
    have hie : i < size text - 1 := by omega
    simp only [blockStart, Bool.true_and, decide_eq_true_eq, ite_eq_left hie] at hblock
    refine (NextLms.unique (i := i + 1) ⟨by omega, hjm, ?_⟩ hblock)
    intro x hx hxn hm
    obtain ⟨hix, hixn, hr⟩ := get_lms_id ht hl hm
    have h1 : id < get ids x := lms_index_lt_of_value hl hi hin hix hixn (by rw [hr]; change i < x; omega)
    have h2 : get ids x < id + 1 := lms_index_lt_of_value hl hix hixn (by omega) hnext
      (by rw [hr]; exact hxn)
    omega
  · rename_i hnext
    have hlast : i = size text - 1 := by
      by_contra! h
      have hiend : i < size text - 1 := by have := him.2.1; omega
      have hsent := last_lms text input.length input.positive input.last
      obtain ⟨hp, hpn, hr⟩ := get_lms_id ht hl hsent
      have hlt := lms_index_lt_of_value hl hi hin hp hpn (by rw [hr]; exact hiend)
      omega
    have hs : ¬i < size text - 1 := by omega
    simp only [blockStart, Bool.true_and, decide_eq_true_eq, ite_eq_right hs] at hblock
    exact (NextLms.at_lms him).unique hblock

end Proofs.Cpp.SuffixArray
