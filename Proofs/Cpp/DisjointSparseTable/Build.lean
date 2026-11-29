import Proofs.Cpp.DisjointSparseTable.Layout

open Std.Do Proofs.Cpp Proofs.Cpp.Gen Proofs.Cpp.SegmentTreeMath DisjointSparseTableMath

namespace Proofs.Cpp.DisjointSparseTable

variable {M : Type} [Inhabited M]

/-- Completed suffixes start at `rightCut`; completed prefixes end before
`leftCut`. All other cells still contain their original value. -/
def PartialRow (m : Mon M) (v row : Array M) (half rightCut leftCut : Nat) : Prop :=
  row.size = v.size ∧ ∀ j, j < v.size →
    row[j]! = if (if j / half % 2 = 0 then rightCut ≤ j else j < leftCut)
      then rowValue m (atIndex v) v.size half j else atIndex v j

theorem suffix_noop (m : Mon M) (v row : Array M) (half i : Nat)
    (good : AllV m (atIndex v) v.size) (positive : 0 < half) (inside : i < v.size)
    (old : PartialRow m v row half (i + 1) 0)
    (skip : ¬(i / half % 2 = 0 ∧ i + 1 < v.size ∧ i / half = (i + 1) / half)) :
    PartialRow m v row half i 0 := by
  refine ⟨old.1, fun j hj => ?_⟩
  by_cases same : j = i
  · subst j
    have orig := old.2 i inside
    by_cases even : i / half % 2 = 0
    · have base := suffix_base m (atIndex v) good inside positive even (fun extend => skip ⟨even, extend⟩)
      simpa [even, base] using orig
    · simpa [even] using orig
  · have unchanged : i ≤ j ↔ i + 1 ≤ j := by omega
    simpa only [unchanged] using old.2 j hj

theorem suffix_change (m : Mon M) (v row : Array M) (half i : Nat)
    (positive : 0 < half) (inside : i + 1 < v.size) (even : i / half % 2 = 0)
    (sameHalf : i / half = (i + 1) / half)
    (old : PartialRow m v row half (i + 1) 0) :
    PartialRow m v (set row (i : Int) (m.op (atIndex v i) row[i + 1]!)) half i 0 := by
  have alternate : (i + 1) / half % 2 = 0 := by rwa [← sameHalf]
  have next := old.2 (i + 1) inside
  simp only [alternate, ite_true, le_refl] at next
  refine ⟨by simpa using old.1, fun j hj => ?_⟩
  rw [getElemBang_set _ _ _ _ (by simpa [old.1] using (show i < v.size by omega))]
  simp only [Int.toNat_natCast]
  by_cases same : j = i
  · subst j
    simp only [even, ite_true, le_refl, next, suffix_step m (atIndex v) inside positive even sameHalf]
  · rw [ite_eq_right same]
    have unchanged : i ≤ j ↔ i + 1 ≤ j := by omega
    simpa only [unchanged] using old.2 j hj

theorem prefix_noop (m : Mon M) (v row : Array M) (half i : Nat)
    (good : AllV m (atIndex v) v.size) (positive : 0 < half) (inside : i < v.size)
    (old : PartialRow m v row half 0 i)
    (skip : ¬(i / half % 2 ≠ 0 ∧ 0 < i ∧ i / half = (i - 1) / half)) :
    PartialRow m v row half 0 (i + 1) := by
  refine ⟨old.1, fun j hj => ?_⟩
  by_cases same : j = i
  · subst j
    have orig := old.2 i inside
    by_cases even : i / half % 2 = 0
    · simpa [even] using orig
    · have base := prefix_base m (atIndex v) good inside positive even (fun extend => skip ⟨even, extend⟩)
      simpa [even, base] using orig
  · have unchanged : j < i + 1 ↔ j < i := by omega
    simpa only [unchanged] using old.2 j hj

theorem prefix_change (m : Mon M) (v row : Array M) (half i : Nat)
    (good : AllV m (atIndex v) v.size) (nonzero : 0 < i) (inside : i < v.size) (odd : i / half % 2 ≠ 0)
    (sameHalf : i / half = (i - 1) / half)
    (old : PartialRow m v row half 0 i) :
    PartialRow m v (set row (i : Int) (m.op row[i - 1]! (atIndex v i))) half 0 (i + 1) := by
  have previousOdd : (i - 1) / half % 2 ≠ 0 := by rwa [← sameHalf]
  have previous := old.2 (i - 1) (by omega)
  simp only [previousOdd, ite_false, show i - 1 < i by omega, ite_true] at previous
  refine ⟨by simpa using old.1, fun j hj => ?_⟩
  rw [getElemBang_set _ _ _ _ (by simpa [old.1] using (show i < v.size by omega))]
  simp only [Int.toNat_natCast]
  by_cases same : j = i
  · subst j
    simp only [odd, ite_false, Nat.lt_succ_self, ite_true, previous,
      prefix_step m (atIndex v) good inside nonzero odd sameHalf]
  · rw [ite_eq_right same]
    have unchanged : j < i + 1 ↔ j < i := by omega
    simpa only [unchanged] using old.2 j hj

theorem begin_suffix (m : Mon M) (v : Array M) (half : Nat)
    (good : AllV m (atIndex v) v.size) (positive : 0 < half) :
    PartialRow m v v half (v.size - 1) 0 := by
  refine ⟨rfl, fun i inside => ?_⟩
  by_cases even : i / half % 2 = 0
  · by_cases last : v.size - 1 ≤ i
    · have base := suffix_base m (atIndex v) good inside positive even (by omega)
      simp [even, last, base, atIndex]
    · simp [even, last, atIndex]
  · simp [even, atIndex]

theorem begin_prefix (m : Mon M) (v row : Array M) (half : Nat)
    (old : PartialRow m v row half 0 0) : PartialRow m v row half 0 1 := by
  refine ⟨old.1, fun i inside => ?_⟩
  by_cases zero : i = 0
  · subst i
    simpa using old.2 0 inside
  · simpa [show ¬i < 1 by omega] using old.2 i inside

theorem finish_row (m : Mon M) (v row : Array M) (half cut : Nat)
    (covered : v.size ≤ cut) (last : PartialRow m v row half 0 cut) : CorrectRow m v row half := by
  refine ⟨last.1, fun i inside => ?_⟩
  simpa [show i < cut by omega] using last.2 i inside

private theorem div_nat (i h : Int) (lo : 0 ≤ i) (positive : 0 ≤ h) :
    Cpp.div i h = (i.toNat / h.toNat : Nat) := by
  obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le lo
  obtain ⟨h, rfl⟩ := Int.eq_ofNat_of_zero_le positive
  rw [Cpp.div, Int.tdiv_eq_ediv_of_nonneg (by simp)]
  rfl

private theorem div_even (i h : Int) (lo : 0 ≤ i) (positive : 0 ≤ h) :
    Cpp.mod (Cpp.div i h) 2 = 0 ↔ i.toNat / h.toNat % 2 = 0 := by
  rw [div_nat i h lo positive, Cpp.mod, Int.tmod_eq_emod_of_nonneg (Int.natCast_nonneg _)]
  change ((i.toNat / h.toNat % 2 : Nat) : Int) = 0 ↔ _
  exact Int.natCast_eq_zero

variable [Cpp.AdlCall2 "op" M M M] [Cpp.StaticCall "e" M M]

theorem build_row_spec (m : Mon M) (ce co : Nat) (ops : SegmentTree.Ops m ce co)
    (v : Array M) (good : AllV m (atIndex v) v.size)
    (half : Int) (positive : 0 < half) (start : Nat) :
    ⦃fun t => ⌜t = start⌝⦄ cp.DisjointSparseTable.build_row v half
    ⦃⇓ row stop => ⌜CorrectRow m v row half.toNat ∧
      stop ≤ start + 1 + v.size + (v.size + v.size) * (1 + co)⌝⦄ := by
  have hOp : ∀ a b, ∀ {Q : PostCond M PS}, ⦃fun t => Q.1 (m.op a b) (t + co)⦄
      (Cpp.AdlCall2.call (name := "op") (A := M) (B := M) (R := M) a b) ⦃Q⦄ := ops.op
  have positiveNat : 0 < half.toNat := by omega
  mvcgen [cp.DisjointSparseTable.build_row, hOp]
  case inv1 =>
    exact ⇓⟨xs, row⟩ t =>
      ⌜PartialRow m v row half.toNat (v.size - 1 - xs.prefix.length) 0 ∧
          t ≤ start + 1 + v.size + xs.prefix.length * (1 + co)⌝
  case inv2 =>
    exact ⇓⟨xs, row⟩ t =>
      ⌜PartialRow m v row half.toNat 0 (xs.prefix.length + 1) ∧
          t ≤ start + 1 + v.size + (v.size + xs.prefix.length) * (1 + co)⌝
  all_goals simp +zetaDelta [Cpp.size] at *
  case vc1.step.isTrue =>
    rename_i pre cur rest cursor row t ih newRow cond
    obtain ⟨location, span⟩ := SegmentTree.rangeDown_cursor
      (show rangeDown 0 ((v.size : Int) - 2) = pre ++ cur :: rest from cursor)
    have nonneg : 0 ≤ cur := by omega
    have nextIn : cur.toNat + 1 < v.size := by omega
    have nextNat : (cur + 1).toNat = cur.toNat + 1 := by omega
    have startCut : v.size - 1 - pre.length = cur.toNat + 1 := by omega
    have finishCut : v.size - 1 - (pre.length + 1) = cur.toNat := by omega
    have equal := cond.2
    rw [div_nat cur half nonneg positive.le, div_nat (cur + 1) half (by omega) positive.le, nextNat] at equal
    have new := suffix_change m v row half.toNat cur.toNat (by omega) nextIn
      ((div_even cur half nonneg positive.le).mp cond.1) (Int.ofNat_inj.mp equal) (startCut ▸ ih.1)
    refine ⟨?_, ?_⟩
    · rw [finishCut]
      simpa only [get, nextNat, Int.toNat_of_nonneg nonneg, atIndex] using new
    · have bound := ih.2
      simp only [Nat.add_mul, Nat.one_mul] at bound ⊢
      omega
  case vc2.step.isFalse =>
    rename_i pre cur rest cursor row t ih cond
    obtain ⟨location, span⟩ := SegmentTree.rangeDown_cursor
      (show rangeDown 0 ((v.size : Int) - 2) = pre ++ cur :: rest from cursor)
    have nonneg : 0 ≤ cur := by omega
    have nextNat : (cur + 1).toNat = cur.toNat + 1 := by omega
    have startCut : v.size - 1 - pre.length = cur.toNat + 1 := by omega
    have finishCut : v.size - 1 - (pre.length + 1) = cur.toNat := by omega
    refine ⟨?_, ?_⟩
    · rw [finishCut]
      apply suffix_noop m v row half.toNat cur.toNat good (by omega) (by omega) (startCut ▸ ih.1)
      rintro ⟨even, _, same⟩
      apply cond ((div_even cur half nonneg positive.le).mpr even)
      rw [div_nat cur half nonneg positive.le, div_nat (cur + 1) half (by omega) positive.le, nextNat, same]
    · have bound := ih.2
      simp only [Nat.add_mul, Nat.one_mul] at bound ⊢
      omega
  case vc3.pre =>
    exact ⟨begin_suffix m v half.toNat good (by omega), by omega⟩
  case vc4.step.isTrue =>
    rename_i pre cur rest cursor row t ih newRow done cond
    have exactCursor : range 1 (v.size : Int) = pre ++ cur :: rest := cursor
    have location := range_cursor exactCursor
    have span := congrArg List.length exactCursor
    simp only [range, List.length_map, List.length_range, List.length_append, List.length_cons] at span
    have nonneg : 0 ≤ cur := by omega
    have prevNat : (cur - 1).toNat = cur.toNat - 1 := by omega
    have startCut : pre.length + 1 = cur.toNat := by omega
    have equal := cond.2
    rw [div_nat cur half nonneg positive.le, div_nat (cur - 1) half (by omega) positive.le, prevNat] at equal
    have new := prefix_change m v row half.toNat cur.toNat good (by omega) (by omega)
      (fun even => cond.1 ((div_even cur half nonneg positive.le).mpr even))
      (Int.ofNat_inj.mp equal) (startCut ▸ ih.1)
    refine ⟨?_, ?_⟩
    · rw [startCut]
      simpa only [get, prevNat, Int.toNat_of_nonneg nonneg, atIndex] using new
    · have bound := ih.2
      simp only [Nat.add_mul, Nat.one_mul] at bound ⊢
      omega
  case vc5.step.isFalse =>
    rename_i pre cur rest cursor row t ih done cond
    have exactCursor : range 1 (v.size : Int) = pre ++ cur :: rest := cursor
    have location := range_cursor exactCursor
    have span := congrArg List.length exactCursor
    simp only [range, List.length_map, List.length_range, List.length_append, List.length_cons] at span
    have nonneg : 0 ≤ cur := by omega
    have prevNat : (cur - 1).toNat = cur.toNat - 1 := by omega
    have startCut : pre.length + 1 = cur.toNat := by omega
    refine ⟨?_, ?_⟩
    · rw [startCut]
      apply prefix_noop m v row half.toNat cur.toNat good (by omega) (by omega) (startCut ▸ ih.1)
      rintro ⟨odd, _, same⟩
      apply cond (fun even => odd ((div_even cur half nonneg positive.le).mp even))
      rw [div_nat cur half nonneg positive.le, div_nat (cur - 1) half (by omega) positive.le, prevNat, same]
    · have bound := ih.2
      simp only [Nat.add_mul, Nat.one_mul] at bound ⊢
      omega
  case vc6.post.success.pre =>
    rename_i row t ih
    have length : (rangeDown 0 ((v.size : Int) - 2)).length = v.size - 1 := by
      simp [rangeDown]
      omega
    have bounded := Nat.mul_le_mul_right (1 + co) (Nat.sub_le v.size 1)
    rw [length, Nat.sub_self] at ih
    exact ⟨begin_prefix m v row half.toNat ih.1, by have := ih.2; omega⟩
  case vc7.post.success.post.success =>
    rename_i row t suffixDone ih
    have length : (range 1 (v.size : Int)).length = v.size - 1 := by
      simp [range]
    have bounded := Nat.mul_le_mul_right (1 + co) (show v.size + (v.size - 1) ≤ v.size + v.size by omega)
    rw [length] at ih
    exact ⟨finish_row m v row half.toNat _ (by omega) ih.1, by have := ih.2; omega⟩

end Proofs.Cpp.DisjointSparseTable
