import Proofs.Cpp.SuffixArray.FinalRight
import Proofs.Cpp.SuffixArray.LeftScan

open Proofs.Cpp Proofs.Cpp.Gen Proofs.Cpp.SuffixOrder Std.Do

namespace Proofs.Cpp.SuffixArray

structure FinalLeftLayout (text initial expected : Array Int) : Prop where
  initialSize : size initial = size text
  result : FinalLeft text expected
  bounds : ∀ j, 0 ≤ j → j < size text → -1 ≤ get expected j ∧ get expected j < size text
  successor : ∀ x, 0 ≤ x → x < size text - 1 → ¬IsS text x →
    ∃ j, 0 ≤ j ∧ j < size text ∧ get expected j = x + 1
  ordered : ∀ j k, 0 ≤ j → j < k → k < size text → 0 ≤ get expected j → 0 ≤ get expected k →
    SuffixLT text (get expected j) (get expected k)
  placement : ∀ j, 0 ≤ j → j < size text → get initial j ≠ get expected j →
    ¬IsS text (get (oracle text) j) ∧ get expected j = get (oracle text) j

private theorem expected_order {text initial expected : Array Int} (lay : FinalLeftLayout text initial expected)
    {j k : Int} (hj : 0 ≤ j) (hjn : j < size text) (hk : 0 ≤ k) (hkn : k < size text)
    (hx : 0 ≤ get expected j) (hy : 0 ≤ get expected k) :
    j < k ↔ SuffixLT text (get expected j) (get expected k) := by
  refine ⟨fun h => lay.ordered j k hj h hkn hx hy, ?_⟩
  intro h
  rcases lt_trichotomy j k with hlt | rfl | hgt
  · exact hlt
  · exact (h.asymm h).elim
  · exact (h.asymm (lay.ordered k j hk hgt hjn hy hx)).elim

private theorem left_count_as_countP (text expected : Array Int) (type : Array Bool) (q : Nat) (c : Int) :
    leftCount text type expected q c =
      ((List.range q).countP (fun r =>
        decide (leftActive type expected r ∧ leftColor text expected r = c)) : Int) := by
  unfold leftCount
  congr 2
  funext r
  apply Bool.eq_iff_iff.mpr
  simp [leftActive, Bool.and_assoc, and_assoc]

private theorem left_pred_bounds {text initial expected : Array Int} {type : Array Bool}
    (lay : FinalLeftLayout text initial expected) {q : Nat}
    (hq : q < text.size) (ha : leftActive type expected q) :
    0 ≤ predAt expected q ∧ predAt expected q + 1 < size text := by
  have hb := lay.bounds q (by omega) (by unfold size; omega)
  exact ⟨ha.1, by unfold predAt; omega⟩

theorem final_left_destination {text initial expected boundaries : Array Int} {type : Array Bool} {upper : Int}
    {rank : Int → Int} (ranks : OracleRanks text rank) (ht : Types text type 0)
    (hb : Bounded text upper) (hbound : Boundaries text boundaries upper (upper + 1))
    (hp : ∀ i, 0 ≤ i → i < size text - 1 → 0 < get text i)
    (hz : get text (size text - 1) = 0) (lay : FinalLeftLayout text initial expected)
    {q : Nat} (hq : q < text.size) (ha : leftActive type expected q) :
    leftDest text type boundaries expected q = rank (predAt expected q) := by
  let c := leftColor text expected q
  let x := predAt expected q
  obtain ⟨hx, hxn⟩ := left_pred_bounds lay hq ha
  change 0 ≤ x at hx
  change x + 1 < size text at hxn
  have hcx : get text x = c := rfl
  have hct := hb x.toNat (by unfold size at hxn; omega)
  rw [show (x.toNat : Int) = x by omega, hcx] at hct
  have hbase : get boundaries c = below text text.size c := by
    rw [hbound.2 c (by omega) (by omega), ite_eq_left (by omega)]
  have eligible (r : Nat) (hr : r < text.size)
      (h : leftActive type expected r ∧ leftColor text expected r = c) :
      0 ≤ predAt expected r ∧ predAt expected r + 1 < size text ∧ get text (predAt expected r) = c := by
    obtain ⟨h0, hn⟩ := left_pred_bounds lay hr h.1
    exact ⟨h0, hn, h.2⟩
  have hslots (r : Nat) (hr : r < text.size)
      (h : leftActive type expected r ∧ leftColor text expected r = c) :
      get boundaries c ≤ rank (predAt expected r) ∧
        rank (predAt expected r) < below text text.size (c + 1) := by
    obtain ⟨h0, hn, hcol⟩ := eligible r hr h
    obtain ⟨hlo, hhi⟩ := ranks.bounds _ h0 (by omega)
    have hkey := ranks.read _ h0 (by omega : predAt expected r < size text)
    rw [hbase]
    exact (oracle_character_bucket (c := c) hlo hhi).mpr (by rw [hkey]; exact hcol)
  have hcount : leftCount text type expected q c = rank x - get boundaries c := by
    rw [left_count_as_countP]
    apply bucket_rank_from_scan_int (dest := fun r => rank (predAt expected r))
    · exact hq
    · exact ⟨ha, rfl⟩
    · intro r hr he
      exact (hslots r hr he).1
    · intro r t hrt htn he hf
      have hr : r < text.size := by omega
      obtain ⟨hr0, hrn, hrc⟩ := eligible r hr he
      obtain ⟨ht0, htn', htc⟩ := eligible t htn hf
      have hlt := lay.ordered (r : Int) (t : Int) (by omega) (by omega)
        (by unfold size; omega) (by unfold predAt at hr0; omega) (by unfold predAt at ht0; omega)
      have htail : SuffixLT text (predAt expected r + 1) (predAt expected t + 1) := by
        simpa only [predAt, sub_add_cancel] using hlt
      have hbefore := suffix_prepend hr0 ht0 (hrc.trans htc.symm) htail
      exact (ranks.order hr0 (by omega) ht0 (by omega)).mpr hbefore
    · intro j hj0 hj
      change j < rank x at hj
      have hrx := ranks.bounds x hx (by omega)
      have h0 : 0 ≤ j := by
        rw [hbase] at hj0
        have h : 0 ≤ below text text.size c := by unfold below; omega
        omega
      have hjn : j < size text := by omega
      let i := get (oracle text) j
      have hib : 0 ≤ i ∧ i < size text := (oracle_valid text).in_bounds j h0 hjn
      have hqslot := hslots q hq ⟨ha, rfl⟩
      have hic : get text i = c := by
        apply (oracle_character_bucket h0 hjn).mp
        rw [hbase] at hj0
        exact ⟨hj0, by have hh : rank x < below text text.size (c + 1) := hqslot.2; omega⟩
      have hxL : ¬ IsS text x := by
        intro h
        have he := (ht.2 x hx hx (by omega)).mpr h
        have hh := ha.2
        change get type x = false at hh
        rw [he] at hh
        contradiction
      have hord := (oracle_valid text).sorted _ _ h0 hj hrx.2
      rw [ranks.read x hx (by omega)] at hord
      have hiL : ¬ IsS text i :=
        fun h => hxL (first_type_mono hib.1 hib.2 hx (by omega) hp hz (hic.trans hcx.symm) hord h)
      have hin : i < size text - 1 := by
        by_contra! h
        exact hiL (Or.inl (by omega))
      obtain ⟨r, hr0, hrn, hread⟩ := lay.successor i hib.1 hin hiL
      let k := r.toNat
      have hk : k < text.size := by dsimp [k]; unfold size at hrn; omega
      have hki : (k : Int) = r := by dsimp [k]; omega
      have hpred : predAt expected k = i := by unfold predAt; rw [hki, hread]; omega
      have hkA : leftActive type expected k := by
        unfold leftActive
        rw [hpred]
        refine ⟨hib.1, ?_⟩
        cases he : get type i with
        | false => rfl
        | true => exact (hiL ((ht.2 i hib.1 hib.1 hib.2).mp he)).elim
      have hkC : leftColor text expected k = c := by unfold leftColor; rw [hpred, hic]
      exact ⟨k, hk, ⟨hkA, hkC⟩, by rw [hpred]; exact ranks.inverse h0 hjn⟩
  change get boundaries c + leftCount text type expected q c = rank x
  rw [hcount]
  omega

theorem final_left_plan {text initial expected boundaries : Array Int} {type : Array Bool} {upper : Int}
    (ht : Types text type 0) (hb : Bounded text upper)
    (hbound : Boundaries text boundaries upper (upper + 1))
    (hp : ∀ i, 0 ≤ i → i < size text - 1 → 0 < get text i)
    (hz : get text (size text - 1) = 0) (lay : FinalLeftLayout text initial expected) :
    LeftPlan text type boundaries initial expected := by
  obtain ⟨rank, ranks⟩ := oracleRanks_exists text
  have dest (q : Nat) (hq : q < text.size) (ha : leftActive type expected q) :=
    final_left_destination ranks ht hb hbound hp hz lay hq ha
  refine ⟨lay.initialSize, lay.result.1, ht.1,
    fun q hq => lay.bounds q (by omega) (by unfold size; omega), ?_, ?_⟩
  · intro q hq ha
    let x := predAt expected q
    obtain ⟨h0, hn⟩ := left_pred_bounds lay hq ha
    change 0 ≤ x at h0
    change x + 1 < size text at hn
    have hxn : x < size text := by omega
    have hc := hb x.toNat (by unfold size at hn; omega)
    rw [show (x.toNat : Int) = x by omega] at hc
    have hr := ranks.bounds x h0 hxn
    have hxL : ¬ IsS text x := by
      intro h
      have he := (ht.2 x h0 h0 hxn).mpr h
      have hh := ha.2
      change get type x = false at hh
      rw [he] at hh
      contradiction
    have hq0 : 0 ≤ (q : Int) := by omega
    have hqn : (q : Int) < size text := by unfold size; omega
    have hread := ranks.read x h0 hxn
    have hfinal : get expected (rank x) = x := by
      rw [lay.result.2 _ hr.1 hr.2 (by rw [hread]; exact Or.inl hxL), hread]
    have hsrc : get expected (q : Int) = x + 1 := by dsimp [x, predAt]; omega
    have hmove : (q : Int) < rank x := by
      apply (expected_order lay hq0 hqn hr.1 hr.2 (by omega) (by omega)).mpr
      rw [hsrc, hfinal]
      exact L_decreases h0 hn hxL
    rw [dest q hq ha, hbound.1]
    change 0 ≤ get text x ∧ get text x < upper + 2 ∧
      (q : Int) < rank x ∧ rank x < size text ∧ get expected (rank x) = x
    exact ⟨hc.1, by omega, hmove, hr.2, hfinal⟩
  · intro j hj hjn hne
    let x := get (oracle text) j
    have hxb : 0 ≤ x ∧ x < size text := (oracle_valid text).in_bounds j hj hjn
    have hxL : ¬ IsS text x := (lay.placement j hj hjn hne).1
    have hxn : x < size text - 1 := by
      by_contra! h
      exact hxL (Or.inl (by omega))
    obtain ⟨p, hp0, hpn, hread⟩ := lay.successor x hxb.1 hxn hxL
    let q := p.toNat
    have hq : q < text.size := by dsimp [q]; unfold size at hpn; omega
    have he : predAt expected q = x := by
      unfold predAt
      rw [show (q : Int) = p by dsimp [q]; omega, hread]
      omega
    have ha : leftActive type expected q := by
      unfold leftActive
      rw [he]
      refine ⟨hxb.1, ?_⟩
      cases h : get type x with
      | false => rfl
      | true => exact (hxL ((ht.2 x hxb.1 hxb.1 hxb.2).mp h)).elim
    exact ⟨q, hq, ha, by rw [dest q hq ha, he]; exact ranks.inverse hj hjn⟩

theorem final_induce_l_spec (text boundaries initial expected : Array Int) (type : Array Bool) (upper : Int)
    (ht : Types text type 0) (hb : Bounded text upper)
    (hbound : Boundaries text boundaries upper (upper + 1))
    (hp : ∀ i, 0 ≤ i → i < size text - 1 → 0 < get text i)
    (hz : get text (size text - 1) = 0) (lay : FinalLeftLayout text initial expected) (t : Nat) :
    ⦃fun c => ⌜c = t⌝⦄ cp.suffix_array_detail.induce_l text type boundaries initial
    ⦃⇓ sa c => ⌜sa = expected ∧ c = t + 1 + boundaries.size + text.size⌝⦄ :=
  induce_l_spec text type boundaries initial expected (final_left_plan ht hb hbound hp hz lay) t

end Proofs.Cpp.SuffixArray
