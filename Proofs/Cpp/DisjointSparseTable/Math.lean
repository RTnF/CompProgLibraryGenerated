import Proofs.Cpp.Lib.SegmentTreeMath

open Proofs.Cpp.SegmentTreeMath

namespace DisjointSparseTableMath

theorem xor_eq_zero {a b : Nat} (zero : a ^^^ b = 0) : a = b := by
  calc
    a = (a ^^^ b) ^^^ b := by rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    _ = b := by rw [zero, Nat.zero_xor]

/-- The highest differing bit places the endpoints in adjacent halves of the same block. -/
theorem block_split (l r : Nat) (inOrder : l < r) :
    let k := (l ^^^ r).log2
    let h := 2 ^ k
    l / h % 2 = 0 ∧ r / h = l / h + 1 := by
  dsimp
  let k := (l ^^^ r).log2
  let h : Nat := 2 ^ k
  change l / h % 2 = 0 ∧ r / h = l / h + 1
  have nonzero : l ^^^ r ≠ 0 := fun zero => Nat.ne_of_lt inOrder (xor_eq_zero zero)
  have bounds := (Nat.log2_eq_iff nonzero).mp (rfl : (l ^^^ r).log2 = k)
  have same : (l / h) / 2 = (r / h) / 2 := by
    apply xor_eq_zero
    rw [← Nat.xor_div_two, ← Nat.xor_div_two_pow, Nat.div_div_eq_div_mul, ← pow_succ]
    exact Nat.div_eq_of_lt bounds.2
  have different : l / h ≠ r / h := by
    intro equal
    have positive : 0 < (l ^^^ r) / h := Nat.div_pos bounds.1 (by exact pow_pos (by decide) _)
    rw [Nat.xor_div_two_pow, equal, Nat.xor_self] at positive
    exact (Nat.lt_irrefl 0) positive
  have ordered : l / h ≤ r / h := Nat.div_le_div_right inOrder.le
  have left := Nat.mod_add_div (l / h) 2
  have right := Nat.mod_add_div (r / h) 2
  have leftBound := Nat.mod_lt (l / h) (by decide : 0 < 2)
  have rightBound := Nat.mod_lt (r / h) (by decide : 0 < 2)
  omega

def startOfHalf (h i : Nat) : Nat := i / h * h

def endOfHalf (n h i : Nat) : Nat := min n ((i / h + 1) * h)

def rowValue {M : Type} (m : Mon M) (a : Nat → M) (n h i : Nat) : M :=
  if i / h % 2 = 0 then rf m a i (endOfHalf n h i - i)
  else rf m a (startOfHalf h i) (i + 1 - startOfHalf h i)

theorem meet {n l r : Nat} (ordered : l < r) (inside : r < n) :
    let h := 2 ^ (l ^^^ r).log2
    endOfHalf n h l = startOfHalf h r ∧
      l < startOfHalf h r ∧ startOfHalf h r ≤ r ∧ r / h % 2 ≠ 0 := by
  let h : Nat := 2 ^ (l ^^^ r).log2
  change endOfHalf n h l = startOfHalf h r ∧
    l < startOfHalf h r ∧ startOfHalf h r ≤ r ∧ r / h % 2 ≠ 0
  obtain ⟨evenLeft, next⟩ := block_split l r ordered
  change l / h % 2 = 0 at evenLeft
  change r / h = l / h + 1 at next
  have hpos : 0 < h := by exact pow_pos (by decide) _
  have rbound := Nat.div_mul_le_self r h
  have lbound := (Nat.div_lt_iff_lt_mul hpos).mp (Nat.lt_succ_self (l / h))
  simp only [startOfHalf, endOfHalf]
  refine ⟨?_, ?_, rbound, ?_⟩
  · rw [← next, min_eq_right (by omega)]
  · rwa [next]
  · rw [next, Nat.add_mod, evenLeft]
    decide

theorem product_of_rows {M : Type} (m : Mon M) (a : Nat → M) (n l r : Nat)
    (valid : AllV m a n) (ordered : l < r) (inside : r < n) :
    let h := 2 ^ (l ^^^ r).log2
    m.op (rowValue m a n h l) (rowValue m a n h r) = rf m a l (r + 1 - l) := by
  let h : Nat := 2 ^ (l ^^^ r).log2
  change m.op (rowValue m a n h l) (rowValue m a n h r) = rf m a l (r + 1 - l)
  obtain ⟨same, low, high, oddRight⟩ := meet ordered inside
  have evenLeft := (block_split l r ordered).1
  change l / h % 2 = 0 at evenLeft
  change endOfHalf n h l = startOfHalf h r at same
  change r / h % 2 ≠ 0 at oddRight
  change l < startOfHalf h r at low
  change startOfHalf h r ≤ r at high
  simp only [rowValue, evenLeft, oddRight, ite_true, ite_false, same]
  let mid := startOfHalf h r
  change m.op (rf m a l (mid - l)) (rf m a mid (r + 1 - mid)) = rf m a l (r + 1 - l)
  have beginRight : l + (mid - l) = mid := by omega
  have total : mid - l + (r + 1 - mid) = r + 1 - l := by omega
  have combined := rf_add m a n valid (mid - l) (r + 1 - mid) l (by omega)
  rw [total, beginRight] at combined
  exact combined.symm

variable {M : Type} (m : Mon M) (a : Nat → M) {n h i : Nat}

theorem suffix_step (inside : i + 1 < n) (positive : 0 < h) (even : i / h % 2 = 0)
    (same : i / h = (i + 1) / h) :
    rowValue m a n h i = m.op (a i) (rowValue m a n h (i + 1)) := by
  have nextEven : (i + 1) / h % 2 = 0 := by rwa [← same]
  have endSame : endOfHalf n h i = endOfHalf n h (i + 1) := by simp only [endOfHalf, same]
  have rightBound := (Nat.div_lt_iff_lt_mul positive).mp (Nat.lt_succ_self ((i + 1) / h))
  have endBound : i + 1 < endOfHalf n h (i + 1) := Nat.lt_min.mpr ⟨inside, rightBound⟩
  have len : endOfHalf n h (i + 1) - i = (endOfHalf n h (i + 1) - (i + 1)) + 1 := by omega
  simp only [rowValue, even, nextEven, ite_true, endSame, len, rf]

theorem suffix_base (valid : AllV m a n) (inside : i < n) (positive : 0 < h)
    (even : i / h % 2 = 0) (last : ¬(i + 1 < n ∧ i / h = (i + 1) / h)) :
    rowValue m a n h i = a i := by
  have right := (Nat.div_lt_iff_lt_mul positive).mp (Nat.lt_succ_self (i / h))
  have lower : i < endOfHalf n h i := Nat.lt_min.mpr ⟨inside, right⟩
  have upper : endOfHalf n h i ≤ i + 1 := by
    by_cases notLast : i + 1 < n
    · have unequal : i / h ≠ (i + 1) / h := fun equal => last ⟨notLast, equal⟩
      have mono : i / h ≤ (i + 1) / h := Nat.div_le_div_right (by omega)
      have endBound := (Nat.le_div_iff_mul_le positive).mp (show i / h + 1 ≤ (i + 1) / h by omega)
      exact (min_le_right n _).trans endBound
    · exact (min_le_left n _).trans (by omega)
  have length : endOfHalf n h i - i = 1 := by omega
  simp only [rowValue, even, ite_true, length]
  exact rf_one m a i (valid i inside)

theorem prefix_step (valid : AllV m a n) (inside : i < n) (nonzero : 0 < i)
    (odd : i / h % 2 ≠ 0) (same : i / h = (i - 1) / h) :
    rowValue m a n h i = m.op (rowValue m a n h (i - 1)) (a i) := by
  let start := startOfHalf h i
  have startSame : startOfHalf h (i - 1) = start := by simp only [start, startOfHalf, ← same]
  have oddPrev : (i - 1) / h % 2 ≠ 0 := by rwa [← same]
  have low : start ≤ i - 1 := by rw [← startSame]; exact Nat.div_mul_le_self _ _
  simp only [rowValue, odd, oddPrev, ite_false, startSame]
  change rf m a start (i + 1 - start) =
    m.op (rf m a start (i - 1 + 1 - start)) (a i)
  have extent : i - 1 + 1 = i := by omega
  have len : i + 1 - start = (i - start) + 1 := by omega
  have mid : start + (i - start) = i := by omega
  rw [extent, len, rf_add m a n valid (i - start) 1 start (by omega), mid, rf_one _ _ _ (valid i inside)]

theorem prefix_base (valid : AllV m a n) (inside : i < n) (positive : 0 < h)
    (odd : i / h % 2 ≠ 0) (first : ¬(0 < i ∧ i / h = (i - 1) / h)) :
    rowValue m a n h i = a i := by
  have nonzero : 0 < i := by
    by_contra! zero
    have e : i = 0 := by omega
    simp [e] at odd
  have unequal : i / h ≠ (i - 1) / h := fun equal => first ⟨nonzero, equal⟩
  have mono : (i - 1) / h ≤ i / h := Nat.div_le_div_right (by omega)
  have earlier : i - 1 < startOfHalf h i :=
    (Nat.div_lt_iff_lt_mul positive).mp (by omega : (i - 1) / h < i / h)
  have lower : startOfHalf h i ≤ i := Nat.div_mul_le_self _ _
  have start : startOfHalf h i = i := by omega
  simp only [rowValue, odd, ite_false, start]
  rw [show i + 1 - i = 1 by omega, rf_one _ _ _ (valid i inside)]

end DisjointSparseTableMath
