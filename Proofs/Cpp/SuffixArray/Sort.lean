import Proofs.Cpp.SuffixArray.ReducedNames
import Proofs.Cpp.SuffixArray.Reorder

open Proofs.Cpp Proofs.Cpp.Gen Proofs.Cpp.SuffixOrder Std.Do

namespace Proofs.Cpp.SuffixArray

theorem one_suffix {text : Array Int} (h : size text = 1) :
    Valid text (replicate 1 (0 : Int)) := by
  have he (r : Int) (hr : 0 ≤ r) (hn : r < size text) : r = 0 := by omega
  refine ⟨by simp [size, replicate, h.symm], ?_, ?_, ?_, ?_⟩
  · intro r hr hn
    rw [he r hr hn]
    simp [get, replicate, h]
  · intro r q hr hrn hq hqn _
    rw [he r hr hrn, he q hq hqn]
  · intro i hi hin
    exact ⟨0, by omega, by omega, by simp [he i hi hin, get, replicate]⟩
  · intro r q hr hrq hqn
    omega

theorem sort_suffixes_rec_spec (fuel : Nat) (text : Array Int) (upper : Int)
    (hn : 0 < text.size) (hf : text.size ≤ fuel) (hu : 0 ≤ upper) (hb : Bounded text upper)
    (hp : ∀ i, 0 ≤ i → i < size text - 1 → 0 < get text i)
    (hz : get text (size text - 1) = 0) (t : Nat) :
    ⦃fun c => ⌜c = t⌝⦄ cp.suffix_array_detail.sort_suffixes_rec fuel text upper
    ⦃⇓ sa c => ⌜Valid text sa ∧ (c : Int) ≤ (t : Int) + 112 * text.size + 12 * (upper+1) ∧
      ∃ rest, Schedule ((text.size, upper.toNat) :: rest)⌝⦄ := by
  induction fuel generalizing text upper t with
  | zero => omega
  | succ fuel ih =>
    by_cases hsmall : size text = 1
    · apply triple_of_run (replicate 1 0) (t+2)
      · simp [cp.suffix_array_detail.sort_suffixes_rec, hsmall, tick, tickN, StateT.run_bind]
      · exact ⟨one_suffix hsmall, by omega, [], Schedule.final _ _⟩
    · have hlarge : 1 < size text := by unfold size at hsmall ⊢; omega
      let input : HasSentinel text := ⟨hlarge, hp, hz⟩
      obtain ⟨type, t1, hrun1, htype, ht1⟩ := run_of_triple (s_types_spec text hn hp hz (t+1))
      obtain ⟨bounds, t2, hrun2, hbounds, ht2⟩ := run_of_triple (bucket_boundaries_spec text upper hu hb t1)
      let ids := replicate (size text) (-1 : Int)
      have hids : size ids = size type := by rw [htype.1]; simp [ids, size, replicate]
      have hinit : ∀ j, 0 ≤ j → j < size type → get ids j = -1 := by
        intro j h0 hj
        have hj' : j.toNat < text.size := by rw [htype.1] at hj; unfold size at hj; omega
        simp [ids, get, replicate, size, hj']
      obtain ⟨position, t3, hrun3, hposition, ht3⟩ :=
        run_of_triple (lms_positions_spec type ids hids hinit (t2+text.size))
      let lms := position.1
      let lmsId := position.2
      have hseeds := initial_seeds_from_layout input htype hposition
      obtain ⟨first, t4, hrun4, hfirst, ht4⟩ :=
        run_of_triple (initial_induction_spec text bounds lms type upper hseeds htype hb hbounds input t3)
      obtain ⟨order, t5, hrun5, hcollected, ht5⟩ := run_of_triple (collect_lms_spec first lmsId t4)
      have horder := collected_order input htype hposition (hfirst ▸ hcollected)
      obtain ⟨named, t6, hrun6, hsizes, hnames, hupper, ht6⟩ :=
        run_of_triple (name_lms_spec input horder htype hposition 0 t5)
      let names := named.1
      let name := named.2
      obtain ⟨hred, hbounded, hn', hhalf, hu', hsmallUpper⟩ :=
        name_reduction input horder htype hposition hsizes hnames hupper
      have hmore : 0 < names.size := by unfold size at hn'; exact_mod_cast hn'
      have hhalf' : 2 * names.size ≤ text.size := hhalf
      have hchild : names.size ≤ fuel := by omega
      obtain ⟨reducedSa, t7, hrun7, hsorted, ht7, rest, hschedule⟩ :=
        run_of_triple (ih names name hmore hchild hu' hbounded hred.positive hred.sentinel t6)
      obtain ⟨arranged, t8, hrun8, harranged, hcontents, ht8⟩ :=
        run_of_triple (reorder_lms_spec lms reducedSa t7)
      have hfinal := reordered_seeds htype hposition hred hsizes hsorted harranged hcontents
      obtain ⟨sa, t9, hrun9, hvalid, ht9⟩ := run_of_triple
        (final_induction_spec text bounds arranged type upper hfinal htype hb hbounds hp hz hlarge t8)
      apply triple_of_run sa t9
      · have hsmall' : text.size ≠ 1 := by simpa [size] using hsmall
        dsimp only [ids, lms, lmsId, names, name] at hrun3 hrun4 hrun5 hrun7 hrun8
        simp only [size] at hrun3
        simp [cp.suffix_array_detail.sort_suffixes_rec, size, hsmall', tick, tickN, StateT.run_bind,
          hrun1, hrun2, hrun3, hrun4, hrun5, hrun6, hrun7, hrun8, hrun9]
      · refine ⟨hvalid, ?_, ?_⟩
        · have htypeSize : type.size = text.size := by simpa [size] using htype.1
          have hboundsSize := hbounds.1
          have hfirstSize := (initialOracle_valid input).length
          rw [← hfirst] at hfirstSize
          have horderSize := horder.length
          unfold size at hboundsSize hfirstSize hsmallUpper ht6
          change names.size = lms.size at hsizes
          change name < (names.size : Int) at hsmallUpper
          change 2 * names.size ≤ text.size at hhalf
          change name ≥ 0 at hu'
          dsimp only [lms, names, name] at *
          omega

        · refine ⟨(names.size, name.toNat) :: rest, Schedule.step _ _ _ _ _ hhalf' ?_ hschedule⟩
          have hsmallUpper' : name < (names.size : Int) := hsmallUpper
          have hnonneg : 0 ≤ name := hu'
          omega

theorem sort_suffixes_spec (text : Array Int) (upper : Int)
    (hn : 0 < text.size) (hf : text.size ≤ Cpp.fuel) (hu : 0 ≤ upper) (hb : Bounded text upper)
    (hp : ∀ i, 0 ≤ i → i < size text - 1 → 0 < get text i)
    (hz : get text (size text - 1) = 0) (t : Nat) :
    ⦃fun c => ⌜c = t⌝⦄ cp.suffix_array_detail.sort_suffixes text upper
    ⦃⇓ sa c => ⌜Valid text sa ∧ (c : Int) ≤ (t : Int) + 112 * text.size + 12 * (upper+1)⌝⦄ :=
  by
    obtain ⟨sa, clock, he, hv, ht, _, _⟩ := run_of_triple
      (sort_suffixes_rec_spec Cpp.fuel text upper hn hf hu hb hp hz t)
    exact triple_of_run sa clock he ⟨hv, ht⟩

theorem sort_suffixes_workspace_spec (text : Array Int) (upper : Int)
    (hn : 0 < text.size) (hf : text.size ≤ Cpp.fuel) (hu : 0 ≤ upper) (hb : Bounded text upper)
    (hp : ∀ i, 0 ≤ i → i < size text - 1 → 0 < get text i)
    (hz : get text (size text - 1) = 0) (t : Nat) :
    ⦃fun c => ⌜c = t⌝⦄ cp.suffix_array_detail.sort_suffixes text upper
    ⦃⇓ sa _ => ⌜Valid text sa ∧ ∃ rest,
      Schedule ((text.size, upper.toNat) :: rest) ∧
      (((text.size, upper.toNat) :: rest).map frameCells).sum ≤ 112 * text.size + 12 * (upper.toNat+1)⌝⦄ := by
  obtain ⟨sa, clock, he, hv, _, rest, hs⟩ := run_of_triple
    (sort_suffixes_rec_spec Cpp.fuel text upper hn hf hu hb hp hz t)
  exact triple_of_run sa clock he ⟨hv, rest, hs, workspace_bound hs⟩

end Proofs.Cpp.SuffixArray
