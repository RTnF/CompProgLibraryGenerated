import Proofs.Cpp.SuffixArray.RightScan
import Proofs.Cpp.SuffixArray.InitialBuckets
import Proofs.Cpp.SuffixArray.BucketRanks

open Proofs.Cpp Proofs.Cpp.Gen Std.Do

namespace Proofs.Cpp.SuffixArray

private theorem scan_bounds (text : Array Int) (input : HasSentinel text) {q : Nat} (hq : q < text.size) :
    0 ≤ scanIndex (initialOracle text) q ∧ scanIndex (initialOracle text) q < size text := by
  rw [scanIndex, (initialOracle_valid input).length]
  unfold size
  omega

private theorem predecessor_bounds (text : Array Int) (type : Array Bool) (input : HasSentinel text) {q : Nat}
    (hq : q < text.size) (ha : rightActive type (initialOracle text) q) :
    0 ≤ rightPredAt (initialOracle text) q ∧ rightPredAt (initialOracle text) q + 1 < size text := by
  have hs := scan_bounds text input hq
  have hv := (initialOracle_valid input).in_bounds _ hs.1 hs.2
  exact ⟨ha.1, by dsimp [rightPredAt]; omega⟩

private theorem right_count_as_countP (text : Array Int) (type : Array Bool) (q : Nat) (c : Int) :
    rightCount text type (initialOracle text) q c =
      ((List.range q).countP (fun r =>
        decide (rightActive type (initialOracle text) r ∧ rightColor text (initialOracle text) r = c)) : Int) := by
  unfold rightCount
  congr 2
  funext r
  apply Bool.eq_iff_iff.mpr
  simp [rightActive, Bool.and_assoc, and_assoc]

theorem initial_right_destination {text boundaries : Array Int} {type : Array Bool} {upper : Int}
    {rank : Int → Int} (ranks : KeyRanks text (initialOracle text) rank) (ht : Types text type 0)
    (hb : Bounded text upper) (hbound : Boundaries text boundaries upper (upper + 1))
    (input : HasSentinel text)
    {q : Nat} (hq : q < text.size) (ha : rightActive type (initialOracle text) q) :
    rightDest text type boundaries (initialOracle text) q = rank (rightPredAt (initialOracle text) q) := by
  let sa := initialOracle text
  let c := rightColor text sa q
  let x := rightPredAt sa q
  obtain ⟨hx, hxn⟩ := predecessor_bounds text type input hq ha
  change 0 ≤ x at hx
  change x + 1 < size text at hxn
  have hcx : get text x = c - 1 := by dsimp [c, rightColor, x]; omega
  have hct := hb x.toNat (by unfold size at hxn; omega)
  have hcast : (x.toNat : Int) = x := by omega
  rw [hcast, hcx] at hct
  have hcap : get boundaries c = below text text.size c := by
    rw [hbound.2 c (by omega) (by omega), ite_eq_left (by omega)]
  let slot (r : Nat) : Int := get boundaries c - 1 - rank (rightPredAt sa r)
  have eligible (r : Nat) (hr : r < text.size)
      (h : rightActive type sa r ∧ rightColor text sa r = c) :
      0 ≤ rightPredAt sa r ∧ rightPredAt sa r + 1 < size text ∧ get text (rightPredAt sa r) = c - 1 := by
    obtain ⟨h0, hn⟩ := predecessor_bounds text type input hr h.1
    exact ⟨h0, hn, by have he := h.2; unfold rightColor at he; omega⟩
  have hslots (r : Nat) (hr : r < text.size)
      (h : rightActive type sa r ∧ rightColor text sa r = c) :
      below text text.size (c - 1) ≤ rank (rightPredAt sa r) ∧
        rank (rightPredAt sa r) < get boundaries c := by
    obtain ⟨h0, hn, hcol⟩ := eligible r hr h
    obtain ⟨hlo, hhi⟩ := ranks.bounds _ h0 (by omega)
    have hkey := ranks.read _ h0 (by omega : rightPredAt sa r < size text)
    have hbucket := (initialOracle_character_bucket input (c := c - 1) hlo hhi).mpr (by rw [hkey]; exact hcol)
    rw [show c - 1 + 1 = c by omega] at hbucket
    exact ⟨hbucket.1, hcap ▸ hbucket.2⟩
  have hsource (r : Nat) (hr : r < text.size)
      (h : rightActive type sa r ∧ rightColor text sa r = c) :
      rank (rightPredAt sa r + 1) = scanIndex sa r := by
    have hs := scan_bounds text input hr
    simpa only [rightPredAt, sub_add_cancel] using KeyRanks.inverse (initialOracle_valid input) ranks hs.1 hs.2
  have hcount : rightCount text type sa q c = slot q - 0 := by
    rw [right_count_as_countP]
    apply bucket_rank_from_scan_int
    · exact hq
    · exact ⟨ha, rfl⟩
    · intro r hr he
      have hh := (hslots r hr he).2
      dsimp [slot]
      omega
    · intro r t hrt htn he hf
      have hr : r < text.size := by omega
      obtain ⟨hr0, hrn, hrc⟩ := eligible r hr he
      obtain ⟨ht0, htn', htc⟩ := eligible t htn hf
      have hsr := hsource r hr he
      have hst := hsource t htn hf
      have hlt : rank (rightPredAt sa t + 1) < rank (rightPredAt sa r + 1) := by
        rw [hsr, hst]
        unfold scanIndex
        omega
      have htail := (KeyRanks.order (initialOracle_valid input) ranks (by omega) htn' (by omega) hrn).mp hlt
      have htS := (ht.2 (rightPredAt sa t) ht0 ht0 (by omega)).mp hf.1.2
      have hrS := (ht.2 (rightPredAt sa r) hr0 hr0 (by omega)).mp he.1.2
      have hbefore := key_prepend_S input htn' hrn htS hrS (htc.trans hrc.symm) htail
      have hh := (KeyRanks.order (initialOracle_valid input) ranks ht0 (by omega) hr0 (by omega)).mpr hbefore
      dsimp [slot]
      omega
    · intro d hd0 hd
      let j := get boundaries c - 1 - d
      have hrx := ranks.bounds x hx (by omega)
      change d < get boundaries c - 1 - rank x at hd
      have hj0 : 0 ≤ j := by dsimp [j]; omega
      have hxr : rank x < j := by dsimp [j]; omega
      have hu : get boundaries c ≤ size text := by
        rw [hcap]; exact below_le_count text text.size c
      have hjn : j < size text := by dsimp [j]; omega
      let i := get sa j
      have hib : 0 ≤ i ∧ i < size text := (initialOracle_valid input).in_bounds j hj0 hjn
      have hqslot := hslots q hq ⟨ha, rfl⟩
      have hic : get text i = c - 1 := by
        apply (initialOracle_character_bucket input hj0 hjn).mp
        rw [show c-1+1=c by omega, ← hcap]
        have hlo : below text text.size (c - 1) ≤ rank x := hqslot.1
        exact ⟨by omega, by dsimp [j]; omega⟩
      have hxS := (ht.2 x hx (by omega) (by omega)).mp ha.2
      have hord := (initialOracle_valid input).sorted _ _ hrx.1 hxr hjn
      rw [ranks.read x hx (by omega)] at hord
      have hiS := (key_head_mono input.length (by omega) hib.2 input.positive input.last hord).2 (hcx.trans hic.symm) hxS
      have hin : i + 1 < size text := by
        by_contra! hn
        have hiLast : i = size text - 1 := by omega
        have hpos := input.positive x hx (by omega)
        rw [hiLast, input.last] at hic
        omega
      have hrank := ranks.bounds (i + 1) (by omega) hin
      let r := (size text - 1 - rank (i + 1)).toNat
      have hr : r < text.size := by dsimp [r]; unfold size at hrank ⊢; omega
      have hridx : scanIndex sa r = rank (i + 1) := by
        unfold scanIndex
        rw [(initialOracle_valid input).length]
        dsimp [r]
        omega
      have hpred : rightPredAt sa r = i := by
        dsimp only [rightPredAt]
        rw [hridx, ranks.read (i + 1) (by omega) hin]
        omega
      have hrA : rightActive type sa r := by
        unfold rightActive
        rw [hpred]
        exact ⟨hib.1, (ht.2 i hib.1 hib.1 hib.2).mpr hiS⟩
      have hrC : rightColor text sa r = c := by unfold rightColor; rw [hpred, hic]; omega
      refine ⟨r, hr, ⟨hrA, hrC⟩, ?_⟩
      dsimp only [slot]
      rw [hpred, show rank i = j from KeyRanks.inverse (initialOracle_valid input) ranks hj0 hjn]
      dsimp [j]
      omega
  change get boundaries c - 1 - rightCount text type sa q c = rank x
  rw [hcount]
  dsimp [slot, x]
  omega

/-- The L slots and the sentinel are the only slots the reverse scan
requires to be in their final positions initially. -/
def InitialLeft (text initial : Array Int) : Prop :=
  size initial = size text ∧
    ∀ j, 0 ≤ j → j < size text →
      (¬ IsS text (get (initialOracle text) j) ∨ get (initialOracle text) j = size text - 1) →
      get initial j = get (initialOracle text) j

theorem initial_right_plan {text boundaries initial : Array Int} {type : Array Bool} {upper : Int}
    (ht : Types text type 0) (hb : Bounded text upper)
    (hbound : Boundaries text boundaries upper (upper + 1))
    (input : HasSentinel text) (hleft : InitialLeft text initial) :
    RightPlan text type boundaries initial (initialOracle text) := by
  obtain ⟨rank, ranks⟩ := (initialOracle_valid input).ranks_exists
  have hv := initialOracle_valid input
  have dest (q : Nat) (hq : q < text.size) (ha : rightActive type (initialOracle text) q) :=
    initial_right_destination ranks ht hb hbound input hq ha
  refine ⟨hleft.1, hv.length, ht.1, ?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨h0, hn⟩ := scan_bounds text input hq
    obtain ⟨hl, hu⟩ := hv.in_bounds _ h0 hn
    exact ⟨by omega, hu⟩
  · intro q hq ha
    let x := rightPredAt (initialOracle text) q
    obtain ⟨h0, hn⟩ := predecessor_bounds text type input hq ha
    change 0 ≤ x at h0
    change x + 1 < size text at hn
    have hxn : x < size text := by omega
    have hc := hb x.toNat (by unfold size at hn; omega)
    rw [show (x.toNat : Int) = x by omega] at hc
    have hr := ranks.bounds x h0 hxn
    have hs := scan_bounds text input hq
    have hs' : rank (x + 1) = scanIndex (initialOracle text) q := by
      simpa only [x, rightPredAt, sub_add_cancel] using KeyRanks.inverse (initialOracle_valid input) ranks hs.1 hs.2
    have hord := key_S_direction input h0 hn ((ht.2 x h0 h0 hxn).mp ha.2)
    have hlt := (KeyRanks.order (initialOracle_valid input) ranks h0 hxn (by omega) hn).mpr hord
    rw [hs'] at hlt
    rw [dest q hq ha, hbound.1]
    change 0 ≤ get text x + 1 ∧ get text x + 1 < upper + 2 ∧
      0 ≤ rank x ∧ rank x < scanIndex (initialOracle text) q ∧ get (initialOracle text) (rank x) = x
    exact ⟨by omega, by omega, hr.1, hlt, ranks.read x h0 hxn⟩
  · intro j hj hjn hne
    let x := get (initialOracle text) j
    have hxb : 0 ≤ x ∧ x < size text := hv.in_bounds j hj hjn
    have hxS : IsS text x := by
      by_contra h
      exact hne (hleft.2 j hj hjn (Or.inl h))
    have hxlast : x ≠ size text - 1 := fun he => hne (hleft.2 j hj hjn (Or.inr he))
    have hxn : x + 1 < size text := by omega
    have hr := ranks.bounds (x + 1) (by omega) hxn
    let q := (size text - 1 - rank (x + 1)).toNat
    have hq : q < text.size := by dsimp [q]; unfold size at hr ⊢; omega
    have hs : scanIndex (initialOracle text) q = rank (x + 1) := by
      rw [scanIndex, hv.length]
      dsimp [q]
      omega
    have he : rightPredAt (initialOracle text) q = x := by
      rw [rightPredAt, hs, ranks.read (x + 1) (by omega) hxn]
      omega
    have ha : rightActive type (initialOracle text) q := by
      unfold rightActive
      rw [he]
      exact ⟨hxb.1, (ht.2 x hxb.1 hxb.1 hxb.2).mpr hxS⟩
    exact ⟨q, hq, ha, by rw [dest q hq ha, he]; exact KeyRanks.inverse (initialOracle_valid input) ranks hj hjn⟩

theorem initial_induce_s_spec (text boundaries initial : Array Int) (type : Array Bool) (upper : Int)
    (ht : Types text type 0) (hb : Bounded text upper)
    (hbound : Boundaries text boundaries upper (upper + 1))
    (input : HasSentinel text) (hleft : InitialLeft text initial) (t : Nat) :
    ⦃fun c => ⌜c = t⌝⦄ cp.suffix_array_detail.induce_s text type boundaries initial
    ⦃⇓ sa c => ⌜sa = initialOracle text ∧ c = t + 1 + boundaries.size + text.size⌝⦄ :=
  induce_s_spec text type boundaries initial (initialOracle text) (initial_right_plan ht hb hbound input hleft) t

end Proofs.Cpp.SuffixArray
