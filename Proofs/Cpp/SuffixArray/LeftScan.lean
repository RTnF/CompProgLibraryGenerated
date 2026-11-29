import Proofs.Cpp.Gen.SuffixArray
import Proofs.Cpp.Lib.CommonPrefix

open Std.Do Proofs.Cpp Proofs.Cpp.CommonPrefix Proofs.Cpp.Gen

namespace Proofs.Cpp.SuffixArray

def predAt (expected : Array Int) (q : Nat) : Int := get expected (q : Int) - 1

def leftActive (type : Array Bool) (expected : Array Int) (q : Nat) : Prop :=
  0 ≤ predAt expected q ∧ get type (predAt expected q) = false

instance (type : Array Bool) (expected : Array Int) (q : Nat) :
    Decidable (leftActive type expected q) := by
  unfold leftActive
  infer_instance

def leftColor (text expected : Array Int) (q : Nat) : Int := get text (predAt expected q)

def leftCount (text : Array Int) (type : Array Bool) (expected : Array Int) (p : Nat) (c : Int) : Int :=
  (List.range p).countP fun q =>
    decide (0 ≤ predAt expected q) && !get type (predAt expected q) && decide (leftColor text expected q = c)

def leftDest (text : Array Int) (type : Array Bool) (boundaries expected : Array Int) (q : Nat) : Int :=
  let c := leftColor text expected q
  get boundaries c + leftCount text type expected q c

def leftWrote (text : Array Int) (type : Array Bool) (boundaries expected : Array Int) (p : Nat) (j : Int) : Prop :=
  ∃ q < p, leftActive type expected q ∧ leftDest text type boundaries expected q = j

theorem leftWrote_succ {text : Array Int} {type : Array Bool} {boundaries expected : Array Int}
    {p : Nat} {j : Int} :
    leftWrote text type boundaries expected (p + 1) j ↔
      leftWrote text type boundaries expected p j ∨
        (leftActive type expected p ∧ leftDest text type boundaries expected p = j) := by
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

theorem leftCount_succ {text : Array Int} {type : Array Bool} {expected : Array Int}
    (p : Nat) (c : Int) :
    leftCount text type expected (p + 1) c = leftCount text type expected p c +
      if leftActive type expected p ∧ leftColor text expected p = c then 1 else 0 := by
  unfold leftCount
  rw [List.range_succ, List.countP_append]
  simp only [List.countP_cons, List.countP_nil, Nat.add_zero, Int.natCast_add]
  congr 1
  simp [leftActive, Bool.and_assoc, and_assoc]

/-- A proposed left-pass result. The predecessor of each scanned suffix is
placed strictly after the scan cursor. Bucket positions are derived from
the counts of preceding writes to that bucket. -/
structure LeftPlan (text : Array Int) (type : Array Bool) (boundaries initial expected : Array Int) : Prop where
  initialSize : size initial = size text
  expectedSize : size expected = size text
  typeSize : size type = size text
  sourceBounds : ∀ q : Nat, q < text.size → -1 ≤ get expected (q : Int) ∧ get expected (q : Int) < size text
  write : ∀ q : Nat, q < text.size → leftActive type expected q →
    0 ≤ leftColor text expected q ∧ leftColor text expected q < size boundaries ∧
    (q : Int) < leftDest text type boundaries expected q ∧
    leftDest text type boundaries expected q < size text ∧
    get expected (leftDest text type boundaries expected q) = predAt expected q
  coverage : ∀ j, 0 ≤ j → j < size text → get initial j ≠ get expected j →
    leftWrote text type boundaries expected text.size j

structure LeftState (text : Array Int) (type : Array Bool) (boundaries initial expected sa head : Array Int)
    (p : Nat) : Prop where
  saSize : size sa = size text
  headSize : size head = size boundaries
  headAt : ∀ c, 0 ≤ c → c < size boundaries →
    get head c = get boundaries c + leftCount text type expected p c
  written : ∀ j, 0 ≤ j → j < size text → leftWrote text type boundaries expected p j →
    get sa j = get expected j
  unwritten : ∀ j, 0 ≤ j → j < size text → ¬leftWrote text type boundaries expected p j →
    get sa j = get initial j

theorem read_left_current {text : Array Int} {type : Array Bool} {boundaries initial expected sa head : Array Int}
    (plan : LeftPlan text type boundaries initial expected) {p : Nat}
    (inv : LeftState text type boundaries initial expected sa head p) (hp : p < text.size) :
    get sa (p : Int) = get expected (p : Int) := by
  have h0 : 0 ≤ (p : Int) := by omega
  have hpn : (p : Int) < size text := by unfold size; omega
  by_cases hw : leftWrote text type boundaries expected p (p : Int)
  · exact inv.written _ h0 hpn hw
  · rw [inv.unwritten _ h0 hpn hw]
    by_contra! hne
    obtain ⟨q, hq, hAct, hdest⟩ := plan.coverage _ h0 hpn hne
    have hbefore := (plan.write q hq hAct).2.2.1
    have hq' : q < p := by omega
    exact hw ⟨q, hq', hAct, hdest⟩

theorem leftState_skip {text : Array Int} {type : Array Bool} {boundaries initial expected sa head : Array Int}
    {p : Nat} (inv : LeftState text type boundaries initial expected sa head p)
    (hAct : ¬leftActive type expected p) :
    LeftState text type boundaries initial expected sa head (p + 1) := by
  have he : ∀ j, leftWrote text type boundaries expected (p + 1) j ↔
      leftWrote text type boundaries expected p j := by
    intro j
    simp only [leftWrote_succ (p := p), hAct, false_and, or_false]
  refine ⟨inv.saSize, inv.headSize, ?_, ?_, ?_⟩
  · intro c h0 hn
    rw [leftCount_succ, inv.headAt _ h0 hn]
    simp [hAct]
  · intro j h0 hn h
    exact inv.written j h0 hn ((he j).mp h)
  · intro j h0 hn h
    exact inv.unwritten j h0 hn (fun h' => h ((he j).mpr h'))

theorem leftState_write {text : Array Int} {type : Array Bool} {boundaries initial expected sa head : Array Int}
    (plan : LeftPlan text type boundaries initial expected) {p : Nat} (hp : p < text.size)
    (inv : LeftState text type boundaries initial expected sa head p)
    (hAct : leftActive type expected p) :
    let c := leftColor text expected p
    LeftState text type boundaries initial expected
      (set sa (get head c) (predAt expected p)) (set head c (get head c + 1)) (p + 1) := by
  obtain ⟨h0c, hbc, horder, hbn, hcorrect⟩ := plan.write p hp hAct
  dsimp only
  let c := leftColor text expected p
  let d := leftDest text type boundaries expected p
  have hhead : get head c = d := inv.headAt c h0c hbc
  have hhc : c < size head := by rw [inv.headSize]; exact hbc
  have h0d : 0 ≤ d := by change (p : Int) < d at horder; omega
  have hd : d < size sa := by rw [inv.saSize]; exact hbn
  change LeftState text type boundaries initial expected
    (set sa (get head c) (predAt expected p)) (set head c (get head c + 1)) (p + 1)
  rw [show get head c = d from hhead]
  refine ⟨by simpa [size] using inv.saSize, by simpa [size] using inv.headSize, ?_, ?_, ?_⟩
  · intro k hk hkn
    rw [leftCount_succ]
    by_cases he : k = c
    · subst k
      rw [get_set_at h0c hhc]
      simp only [hAct, c, and_true, ite_true]
      dsimp [d, leftDest]
      omega
    · rw [get_set_other h0c hhc hk he, inv.headAt k hk hkn]
      have hcne : leftColor text expected p ≠ k := fun e => he e.symm
      simp [hcne]
  · intro j hj hjn hw
    by_cases he : j = d
    · subst j
      rw [get_set_at h0d hd]
      exact hcorrect.symm
    · rw [get_set_other h0d hd hj he]
      have hw' := leftWrote_succ.mp hw
      exact inv.written j hj hjn (hw'.resolve_right (fun hx => he hx.2.symm))
  · intro j hj hjn hw
    have he : j ≠ d := by
      intro hp
      exact hw (leftWrote_succ.mpr (Or.inr ⟨hAct, hp.symm⟩))
    rw [get_set_other h0d hd hj he]
    exact inv.unwritten j hj hjn (fun h => hw (leftWrote_succ.mpr (Or.inl h)))

theorem left_done {text : Array Int} {type : Array Bool} {boundaries initial expected sa head : Array Int}
    (plan : LeftPlan text type boundaries initial expected)
    (inv : LeftState text type boundaries initial expected sa head text.size) :
    sa = expected := by
  apply array_ext_int (inv.saSize.trans plan.expectedSize.symm)
  intro j h0 hn
  rw [plan.expectedSize] at hn
  by_cases h : leftWrote text type boundaries expected text.size j
  · exact inv.written j h0 hn h
  · rw [inv.unwritten j h0 hn h]
    by_contra! hne
    exact h (plan.coverage j h0 hn hne)

private theorem scan_cursor (text : Array Int) {p rest : List Int} {i : Int}
    (hc : range 0 (size text) = p ++ i :: rest) : i = p.length ∧ p.length < text.size := by
  have e := range_cursor hc
  have hp := range_prefix_length hc
  exact ⟨by omega, by simpa [size] using hp⟩

theorem induce_l_spec (text : Array Int) (type : Array Bool)
    (boundaries initial expected : Array Int)
    (plan : LeftPlan text type boundaries initial expected) (t : Nat) :
    ⦃fun c => ⌜c = t⌝⦄ cp.suffix_array_detail.induce_l text type boundaries initial
    ⦃⇓ sa c => ⌜sa = expected ∧ c = t + 1 + boundaries.size + text.size⌝⦄ := by
  have hlen : (range 0 (size text)).length = text.size := by simp [size]
  mvcgen [cp.suffix_array_detail.induce_l]
  case inv1 =>
    exact ⇓⟨xs, sa, head⟩ c =>
      ⌜LeftState text type boundaries initial expected sa head xs.prefix.length ∧
        c = t + 1 + boundaries.size + xs.prefix.length⌝
  all_goals simp +zetaDelta [hlen] at *
  case vc1.step.isTrue =>
    rename_i pref i suff hc state _ _ c hinv _ _ _ _ ht
    obtain ⟨he, hp⟩ := scan_cursor text hc
    have hread := read_left_current plan hinv.1 hp
    rw [he, hread] at ht ⊢
    have hAct : leftActive type expected pref.length := ⟨by
      unfold predAt
      have h0 := ht.1
      omega, ht.2⟩
    exact ⟨leftState_write plan hp hinv.1 hAct, by have htick := hinv.2; omega⟩
  case vc2.step.isFalse =>
    rename_i pref i suff hc state _ _ c hinv _ ht
    obtain ⟨he, hp⟩ := scan_cursor text hc
    have hread := read_left_current plan hinv.1 hp
    rw [he, hread] at ht
    have hAct : ¬leftActive type expected pref.length := by
      rintro ⟨h0, hno⟩
      have hy := ht (by unfold predAt at h0; omega)
      change get type (get expected (pref.length : Int) - 1) = false at hno
      rw [hno] at hy
      contradiction
    exact ⟨leftState_skip hinv.1 hAct, by have htick := hinv.2; omega⟩
  case vc3.pre =>
    refine ⟨⟨plan.initialSize, rfl, ?_, ?_, ?_⟩, by omega⟩
    · simp [leftCount]
    · intro j h0 hn h
      obtain ⟨q, hq, _⟩ := h
      omega
    · intros
      rfl
  case vc4.post.success =>
    rename_i state _ c hs
    exact ⟨left_done plan hs.1, hs.2⟩

end Proofs.Cpp.SuffixArray
