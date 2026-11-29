import Proofs.Cpp.Gen.SuffixArray
import Proofs.Cpp.Lib.CommonPrefix
import Proofs.Cpp.SegmentTree

open Std.Do Proofs.Cpp Proofs.Cpp.CommonPrefix Proofs.Cpp.Gen

namespace Proofs.Cpp.SuffixArray

def scanIndex (expected : Array Int) (q : Nat) : Int := size expected - 1 - (q : Int)

def rightPredAt (expected : Array Int) (q : Nat) : Int := get expected (scanIndex expected q) - 1

def rightActive (type : Array Bool) (expected : Array Int) (q : Nat) : Prop :=
  0 ≤ rightPredAt expected q ∧ get type (rightPredAt expected q) = true

instance (type : Array Bool) (expected : Array Int) (q : Nat) :
    Decidable (rightActive type expected q) := by
  unfold rightActive
  infer_instance

def rightColor (text expected : Array Int) (q : Nat) : Int := get text (rightPredAt expected q) + 1

def rightCount (text : Array Int) (type : Array Bool) (expected : Array Int) (p : Nat) (c : Int) : Int :=
  (List.range p).countP fun q =>
    decide (0 ≤ rightPredAt expected q) && get type (rightPredAt expected q) && decide (rightColor text expected q = c)

def rightDest (text : Array Int) (type : Array Bool) (boundaries expected : Array Int) (q : Nat) : Int :=
  let c := rightColor text expected q
  get boundaries c - 1 - rightCount text type expected q c

def rightWrote (text : Array Int) (type : Array Bool) (boundaries expected : Array Int) (p : Nat) (j : Int) : Prop :=
  ∃ q < p, rightActive type expected q ∧ rightDest text type boundaries expected q = j

theorem rightWrote_succ {text : Array Int} {type : Array Bool} {boundaries expected : Array Int}
    {p : Nat} {j : Int} :
    rightWrote text type boundaries expected (p + 1) j ↔
      rightWrote text type boundaries expected p j ∨
        (rightActive type expected p ∧ rightDest text type boundaries expected p = j) := by
  constructor
  · rintro ⟨q, hq, ha, hdest⟩
    by_cases h : q < p
    · exact Or.inl ⟨q, h, ha, hdest⟩
    · have h' : q = p := by omega
      subst q
      exact Or.inr ⟨ha, hdest⟩
  · rintro (⟨q, hq, ha, hdest⟩ | ⟨ha, hdest⟩)
    · exact ⟨q, by omega, ha, hdest⟩
    · exact ⟨p, by omega, ha, hdest⟩

theorem rightCount_succ {text : Array Int} {type : Array Bool} {expected : Array Int}
    (p : Nat) (c : Int) :
    rightCount text type expected (p + 1) c = rightCount text type expected p c +
      if rightActive type expected p ∧ rightColor text expected p = c then 1 else 0 := by
  unfold rightCount
  rw [List.range_succ, List.countP_append]
  simp only [List.countP_cons, List.countP_nil, Nat.add_zero, Int.natCast_add]
  congr 1
  simp [rightActive, Bool.and_assoc, and_assoc]

/-- A proposed right-pass result. The scan proceeds from the end and
places a predecessor strictly to the left of the current position. -/
structure RightPlan (text : Array Int) (type : Array Bool) (boundaries initial expected : Array Int) : Prop where
  initialSize : size initial = size text
  expectedSize : size expected = size text
  typeSize : size type = size text
  sourceBounds : ∀ q : Nat, q < text.size → -1 ≤ get expected (scanIndex expected q) ∧ get expected (scanIndex expected q) < size text
  write : ∀ q : Nat, q < text.size → rightActive type expected q →
    0 ≤ rightColor text expected q ∧ rightColor text expected q < size boundaries ∧
    0 ≤ rightDest text type boundaries expected q ∧
    rightDest text type boundaries expected q < scanIndex expected q ∧
    get expected (rightDest text type boundaries expected q) = rightPredAt expected q
  coverage : ∀ j, 0 ≤ j → j < size text → get initial j ≠ get expected j →
    rightWrote text type boundaries expected text.size j

structure RightState (text : Array Int) (type : Array Bool) (boundaries initial expected sa tail : Array Int)
    (p : Nat) : Prop where
  saSize : size sa = size text
  tailSize : size tail = size boundaries
  tailAt : ∀ c, 0 ≤ c → c < size boundaries →
    get tail c = get boundaries c - rightCount text type expected p c
  written : ∀ j, 0 ≤ j → j < size text → rightWrote text type boundaries expected p j →
    get sa j = get expected j
  unwritten : ∀ j, 0 ≤ j → j < size text → ¬rightWrote text type boundaries expected p j →
    get sa j = get initial j

theorem read_right_current
    {text : Array Int} {type : Array Bool} {boundaries initial expected sa tail : Array Int}
    (plan : RightPlan text type boundaries initial expected) {p : Nat}
    (inv : RightState text type boundaries initial expected sa tail p) (hp : p < text.size) :
    get sa (scanIndex expected p) = get expected (scanIndex expected p) := by
  have h0 : 0 ≤ scanIndex expected p := by
    unfold scanIndex
    rw [plan.expectedSize]
    unfold size
    omega
  have hpn : scanIndex expected p < size text := by unfold scanIndex; rw [plan.expectedSize]; omega
  by_cases hw : rightWrote text type boundaries expected p (scanIndex expected p)
  · exact inv.written _ h0 hpn hw
  · rw [inv.unwritten _ h0 hpn hw]
    by_contra! hne
    obtain ⟨q, hq, hAct, hdest⟩ := plan.coverage _ h0 hpn hne
    have hbefore := (plan.write q hq hAct).2.2.2.1
    rw [hdest] at hbefore
    have hq' : q < p := by unfold scanIndex at hbefore; omega
    exact hw ⟨q, hq', hAct, hdest⟩

theorem rightState_skip {text : Array Int} {type : Array Bool} {boundaries initial expected sa tail : Array Int}
    {p : Nat} (inv : RightState text type boundaries initial expected sa tail p)
    (hAct : ¬rightActive type expected p) :
    RightState text type boundaries initial expected sa tail (p + 1) := by
  have he : ∀ j, rightWrote text type boundaries expected (p + 1) j ↔
      rightWrote text type boundaries expected p j := by
    intro j
    simp only [rightWrote_succ (p := p), hAct, false_and, or_false]
  refine ⟨inv.saSize, inv.tailSize, ?_, ?_, ?_⟩
  · intro c h0 hn
    rw [rightCount_succ, inv.tailAt _ h0 hn]
    simp [hAct]
  · intro j h0 hn h
    exact inv.written j h0 hn ((he j).mp h)
  · intro j h0 hn h
    exact inv.unwritten j h0 hn (fun h' => h ((he j).mpr h'))

theorem rightState_write {text : Array Int} {type : Array Bool} {boundaries initial expected sa tail : Array Int}
    (plan : RightPlan text type boundaries initial expected) {p : Nat} (hp : p < text.size)
    (inv : RightState text type boundaries initial expected sa tail p)
    (hAct : rightActive type expected p) :
    let c := rightColor text expected p
    RightState text type boundaries initial expected
      (set sa (get tail c - 1) (rightPredAt expected p)) (set tail c (get tail c - 1)) (p + 1) := by
  obtain ⟨h0c, hbc, h0d, horder, hcorrect⟩ := plan.write p hp hAct
  dsimp only
  let c := rightColor text expected p
  let d := rightDest text type boundaries expected p
  have htail : get tail c - 1 = d := by
    rw [inv.tailAt c h0c hbc]
    dsimp [d, rightDest, c]
    omega
  have hhc : c < size tail := by rw [inv.tailSize]; exact hbc
  have hd : d < size sa := by
    rw [inv.saSize]
    unfold scanIndex at horder
    rw [plan.expectedSize] at horder
    change d < size text - 1 - (p : Int) at horder
    omega
  change RightState text type boundaries initial expected
    (set sa (get tail c - 1) (rightPredAt expected p)) (set tail c (get tail c - 1)) (p + 1)
  rw [show get tail c - 1 = d from htail]
  refine ⟨by simpa [size] using inv.saSize, by simpa [size] using inv.tailSize, ?_, ?_, ?_⟩
  · intro k hk hkn
    rw [rightCount_succ]
    by_cases he : k = c
    · subst k
      rw [get_set_at h0c hhc]
      simp only [hAct, c, and_true, ite_true]
      dsimp [d, rightDest]
      omega
    · rw [get_set_other h0c hhc hk he, inv.tailAt k hk hkn]
      have hcne : rightColor text expected p ≠ k := fun e => he e.symm
      simp [hcne]
  · intro j hj hjn hw
    by_cases he : j = d
    · subst j
      rw [get_set_at h0d hd]
      exact hcorrect.symm
    · rw [get_set_other h0d hd hj he]
      have hw' := rightWrote_succ.mp hw
      exact inv.written j hj hjn (hw'.resolve_right (fun hx => he hx.2.symm))
  · intro j hj hjn hw
    have he : j ≠ d := by
      intro hp
      exact hw (rightWrote_succ.mpr (Or.inr ⟨hAct, hp.symm⟩))
    rw [get_set_other h0d hd hj he]
    exact inv.unwritten j hj hjn (fun h => hw (rightWrote_succ.mpr (Or.inl h)))

theorem right_done {text : Array Int} {type : Array Bool} {boundaries initial expected sa tail : Array Int}
    (plan : RightPlan text type boundaries initial expected)
    (inv : RightState text type boundaries initial expected sa tail text.size) :
    sa = expected := by
  apply array_ext_int (inv.saSize.trans plan.expectedSize.symm)
  intro j h0 hn
  rw [plan.expectedSize] at hn
  by_cases h : rightWrote text type boundaries expected text.size j
  · exact inv.written j h0 hn h
  · rw [inv.unwritten j h0 hn h]
    by_contra! hne
    exact h (plan.coverage j h0 hn hne)

private theorem reverse_cursor {text expected : Array Int} {p rest : List Int} {i : Int}
    (he : size expected = size text)
    (hc : rangeDown 0 (size text - 1) = p ++ i :: rest) :
    i = scanIndex expected p.length ∧ p.length < text.size := by
  obtain ⟨h, hp⟩ := SegmentTree.rangeDown_cursor hc
  rw [scanIndex, he]
  exact ⟨h, by simpa [size] using hp⟩

theorem induce_s_spec (text : Array Int) (type : Array Bool)
    (boundaries initial expected : Array Int)
    (plan : RightPlan text type boundaries initial expected) (t : Nat) :
    ⦃fun c => ⌜c = t⌝⦄ cp.suffix_array_detail.induce_s text type boundaries initial
    ⦃⇓ sa c => ⌜sa = expected ∧ c = t + 1 + boundaries.size + text.size⌝⦄ := by
  have hlen : (rangeDown 0 (size text - 1)).length = text.size := by simp [rangeDown, size]
  mvcgen [cp.suffix_array_detail.induce_s]
  case inv1 =>
    exact ⇓⟨xs, sa, tail⟩ c =>
      ⌜RightState text type boundaries initial expected sa tail xs.prefix.length ∧
        c = t + 1 + boundaries.size + xs.prefix.length⌝
  all_goals simp +zetaDelta [hlen] at *
  case vc1.step.isTrue =>
    rename_i pref i suff hc state _ _ c hinv _ _ _ _ ht
    obtain ⟨he, hp⟩ := reverse_cursor plan.expectedSize hc
    have hread := read_right_current plan hinv.1 hp
    rw [he, hread] at ht ⊢
    have hAct : rightActive type expected pref.length := ⟨by
      unfold rightPredAt
      have h0 := ht.1
      omega, ht.2⟩
    have hb := plan.write _ hp hAct
    have h0c := hb.1
    have hnc : rightColor text expected pref.length < size state.2 := by
      rw [hinv.1.tailSize]
      exact hb.2.1
    change RightState text type boundaries initial expected
      (set state.1
        (get (set state.2 (rightColor text expected pref.length)
          (get state.2 (rightColor text expected pref.length) - 1))
          (rightColor text expected pref.length))
        (rightPredAt expected pref.length))
      (set state.2 (rightColor text expected pref.length)
        (get state.2 (rightColor text expected pref.length) - 1)) (pref.length + 1) ∧ _
    rw [get_set_at h0c hnc]
    exact ⟨rightState_write plan hp hinv.1 hAct, by have htick := hinv.2; omega⟩
  case vc2.step.isFalse =>
    rename_i pref i suff hc state _ _ c hinv _ ht
    obtain ⟨he, hp⟩ := reverse_cursor plan.expectedSize hc
    have hread := read_right_current plan hinv.1 hp
    rw [he, hread] at ht
    have hAct : ¬rightActive type expected pref.length := by
      rintro ⟨h0, hno⟩
      have hy := ht (by unfold rightPredAt at h0; omega)
      unfold rightPredAt at hno
      rw [hno] at hy
      contradiction
    exact ⟨rightState_skip hinv.1 hAct, by have htick := hinv.2; omega⟩
  case vc3.pre =>
    refine ⟨⟨plan.initialSize, rfl, ?_, ?_, ?_⟩, by omega⟩
    · simp [rightCount]
    · intro j h0 hn h
      obtain ⟨q, hq, _⟩ := h
      omega
    · intros
      rfl
  case vc4.post.success =>
    rename_i state _ c hs
    exact ⟨right_done plan hs.1, hs.2⟩

end Proofs.Cpp.SuffixArray
