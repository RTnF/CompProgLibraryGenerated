import Proofs.Cpp.SuffixArray.Chunks

open Proofs.Cpp Proofs.Cpp.Gen Std.Do

namespace Proofs.Cpp.SuffixArray

def pickedLms (ids : Array Int) (i : Int) : Bool :=
  decide (0 ≤ i) && decide (0 ≤ get ids i)

theorem collect_lms_spec (sa ids : Array Int) (t : Nat) :
    ⦃fun c => ⌜c = t⌝⦄ cp.suffix_array_detail.collect_lms sa ids
    ⦃⇓ order c => ⌜order.toList = sa.toList.filter (pickedLms ids) ∧
      c = t + 1 + sa.size + 2 * order.size⌝⦄ := by
  have hlen : (range 0 (size sa)).length = sa.size := by simp [size]
  mvcgen [cp.suffix_array_detail.collect_lms]
  case inv1 =>
    exact ⇓⟨xs, order⟩ c =>
      ⌜order.toList = (xs.prefix.map (get sa)).filter (pickedLms ids) ∧
        c = t + 1 + xs.prefix.length + order.size⌝
  all_goals simp +zetaDelta [hlen] at *
  case vc1.step.isTrue =>
    rename_i pref q suff cursor order c hinv _ _ ht
    have he : pickedLms ids (get sa q) = true := by simp [pickedLms, ht.1, ht.2]
    simp [he, hinv.1, hinv.2]
    omega
  case vc2.step.isFalse =>
    rename_i pref q suff cursor order c hinv _ ht
    have he : pickedLms ids (get sa q) = false := by
      simp only [pickedLms, Bool.and_eq_false_iff, decide_eq_false_iff_not]
      by_cases h : 0 ≤ get sa q
      · exact Or.inr (fun h' => by omega)
      · exact Or.inl h
    simp [he, hinv.1, hinv.2]
    omega
  case vc3.pre => assumption
  case vc4.post.success =>
    rw [range_map_get] at *
    constructor
    · exact ‹_ ∧ _›.1
    · have ht : _ = _ := ‹_ ∧ _›.2
      omega

theorem lms_positions_pairwise {seeds ids : Array Int} {type : Array Bool}
    (h : LmsPositions type seeds ids (range 1 (size type))) :
    seeds.toList.Pairwise (· < ·) := by
  rw [h.2.1]
  exact (ordered_range 1 (size type)).filter (isCandidate type)

theorem lms_positions_nodup {seeds ids : Array Int} {type : Array Bool}
    (h : LmsPositions type seeds ids (range 1 (size type))) :
    seeds.toList.Nodup :=
  (lms_positions_pairwise h).imp (fun h => ne_of_lt h)

theorem picked_iff_lms {s seeds ids : Array Int} {type : Array Bool}
    (ht : Types s type 0) (hl : LmsPositions type seeds ids (range 1 (size type)))
    {i : Int} (hi : 0 ≤ i) (hin : i < size s) :
    pickedLms ids i = true ↔ LMS s i := by
  have hid := hl.2.2 i hi (by rwa [ht.1])
  unfold pickedLms
  rw [hid]
  by_cases h : i ∈ seeds.toList
  · simp [h, hi, (lms_membership ht hl i).mp h]
  · have hL : ¬ LMS s i := fun hlms => h ((lms_membership ht hl i).mpr hlms)
    simp [h, hL]

theorem get_lms_id {s seeds ids : Array Int} {type : Array Bool}
    (ht : Types s type 0) (hl : LmsPositions type seeds ids (range 1 (size type)))
    {i : Int} (h : LMS s i) :
    0 ≤ get ids i ∧ get ids i < size seeds ∧ get seeds (get ids i) = i := by
  have hmem := (lms_membership ht hl i).mpr h
  have he := hl.2.2 i (by have := h.1; omega) (by rw [ht.1]; exact h.2.1)
  simp only [hmem, ite_true] at he
  have hb := List.idxOf_lt_length_iff.mpr hmem
  have hg := List.getElem_idxOf hb
  have hb' : seeds.toList.idxOf i < seeds.size := by simpa using hb
  rw [he]
  refine ⟨by omega, by unfold size; omega, ?_⟩
  unfold get
  rw [Int.toNat_natCast, getElem!_pos seeds _ hb']
  exact hg

theorem lms_position_id {s seeds ids : Array Int} {type : Array Bool}
    (ht : Types s type 0) (hl : LmsPositions type seeds ids (range 1 (size type)))
    {i : Nat} (hi : i < seeds.size) :
    LMS s (get seeds (i : Int)) ∧ get ids (get seeds (i : Int)) = (i : Int) := by
  have hi' : i < seeds.toList.length := by simpa using hi
  have hmem : get seeds (i : Int) ∈ seeds.toList := by
    simpa [get, getElem!_pos, hi] using (List.getElem_mem (l := seeds.toList) hi')
  have hm := (lms_membership ht hl _).mp hmem
  have hid := hl.2.2 (get seeds (i : Int)) (le_of_lt hm.1) (by rw [ht.1]; exact hm.2.1)
  simp only [hmem, ite_true] at hid
  have he := (lms_positions_nodup hl).idxOf_getElem i hi'
  refine ⟨hm, ?_⟩
  rw [hid]
  have e : get seeds (i : Int) = seeds.toList[i] := by simp [get, getElem!_pos, hi]
  rw [e, he]

theorem keyOrder_nodup {s : Array Int} {input : HasSentinel s} :
    (initialOracle s).toList.Pairwise (KeyLT s true) := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hlt
  have hv := initialOracle_valid input
  have hsize : (initialOracle s).size = s.size := by have he := hv.length; simpa [size] using he
  have hi' : i < (initialOracle s).size := by simpa using hi
  have hj' : j < (initialOracle s).size := by simpa using hj
  have he := hv.sorted (i : Int) (j : Int) (by omega) (by omega) (by unfold size; omega)
  change KeyLT s true (get (initialOracle s) (i : Int)) (get (initialOracle s) (j : Int)) at he
  simpa [get, getElem!_pos, hi', hj'] using he

structure LmsOrder (text seeds order : Array Int) : Prop where
  perm : order.toList.Perm seeds.toList
  sorted : order.toList.Pairwise (KeyLT text true)

theorem collected_order {s seeds order ids : Array Int} {type : Array Bool}
    (input : HasSentinel s) (ht : Types s type 0)
    (hl : LmsPositions type seeds ids (range 1 (size type)))
    (he : order.toList = (initialOracle s).toList.filter (pickedLms ids)) :
    LmsOrder s seeds order := by
  have hk := keyOrder_nodup (input := input)
  have hsort : order.toList.Pairwise (KeyLT s true) := by
    rw [he]
    exact hk.filter _
  have hnodup : order.toList.Nodup := hsort.imp (fun h e => by
    subst e
    exact h.asymm h)
  have hv := initialOracle_valid input
  have hsize : (initialOracle s).size = s.size := by have e := hv.length; simpa [size] using e
  refine ⟨(List.perm_ext_iff_of_nodup hnodup (lms_positions_nodup hl)).mpr ?_, hsort⟩
  intro i
  rw [he, List.mem_filter, lms_membership ht hl]
  constructor
  · rintro ⟨hm, hp⟩
    obtain ⟨q, hq, he⟩ := List.getElem_of_mem hm
    have hq' : q < (initialOracle s).size := by simpa using hq
    have hqi : (q : Int) < size s := by unfold size; omega
    have hget : get (initialOracle s) (q : Int) = i := by simpa [get, getElem!_pos, hq'] using he
    have hi := hv.in_bounds (q : Int) (by omega) hqi
    rw [hget] at hi
    exact (picked_iff_lms ht hl hi.1 hi.2).mp hp
  · intro h
    have hi : 0 ≤ i := le_of_lt h.1
    obtain ⟨q, hq, hqn, e⟩ := hv.surjective i hi h.2.1
    have hq' : q.toNat < (initialOracle s).size := by unfold size at hqn; omega
    have hq'' : q.toNat < (initialOracle s).toList.length := by simpa using hq'
    have hmem := List.getElem_mem (l := (initialOracle s).toList) hq''
    have eq : (initialOracle s).toList[q.toNat] = i := by simpa [get, getElem!_pos, hq'] using e
    exact ⟨eq ▸ hmem, (picked_iff_lms ht hl hi h.2.1).mpr h⟩

end Proofs.Cpp.SuffixArray
