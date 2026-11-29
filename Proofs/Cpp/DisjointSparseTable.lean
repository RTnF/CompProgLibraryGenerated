import Proofs.Cpp.Gen.DisjointSparseTable
import Proofs.Cpp.DisjointSparseTable.Build
import Mathlib.Data.Prod.Lex
import Mathlib.Order.WithBot

open Std.Do Proofs.Cpp Proofs.Cpp.Gen Proofs.Cpp.SegmentTreeMath DisjointSparseTableMath

namespace Proofs.Cpp.DisjointSparseTable

variable {M : Type} [Inhabited M] [Cpp.AdlCall2 "op" M M M] [Cpp.StaticCall "e" M M]

theorem index_to_word (i : Int) (lo : 0 ≤ i) (hi : i < 2 ^ 64) :
    (UInt64.ofInt i).toNat = i.toNat := by
  simp only [UInt64.ofInt, UInt64.toNat_ofNat']
  rw [Int.emod_eq_of_lt lo hi, Nat.mod_eq_of_lt (by omega)]

theorem row_index {n l r : Nat} (order : l < r) (inside : r < n) :
    (l ^^^ r).log2 < bitWidth (n - 1) := by
  have neq : l ^^^ r ≠ 0 := fun zero => Nat.ne_of_lt order (xor_eq_zero zero)
  have npos : n - 1 ≠ 0 := by omega
  have width : bitWidth (n - 1) = (n - 1).log2 + 1 := by simp [bitWidth, npos]
  have power := ((Nat.log2_eq_iff npos).mp (rfl : (n - 1).log2 = (n - 1).log2)).2
  rw [width]
  exact (Nat.log2_lt neq).mpr (Nat.xor_lt_two_pow (by omega) (by omega))

theorem product_spec (m : Mon M) (ce co : Nat) (ops : SegmentTree.Ops m ce co)
    (v : Array M) (good : AllV m (atIndex v) v.size) (table : cp.DisjointSparseTable M)
    (valid : Valid m v table) (l r : Int) (lo : 0 ≤ l) (order : l ≤ r)
    (hi : r ≤ table.n) (start : Nat) :
    ⦃fun t => ⌜t = start⌝⦄ cp.DisjointSparseTable.product table l r
    ⦃⇓ value stop => ⌜value = rf m (atIndex v) l.toNat (r - l).toNat ∧
      stop ≤ start + 2 + ce + co⌝⦄ := by
  have hs := valid.size
  have hv := valid.values
  have hfit := valid.fits
  have hE : ∀ {Q : PostCond M PS}, ⦃fun t => Q.1 m.e (t + ce)⦄
      (Cpp.StaticCall.call (name := "e") (T := M) (R := M)) ⦃Q⦄ := ops.e
  have hOp : ∀ a b, ∀ {Q : PostCond M PS}, ⦃fun t => Q.1 (m.op a b) (t + co)⦄
      (Cpp.AdlCall2.call (name := "op") (A := M) (B := M) (R := M) a b) ⦃Q⦄ := ops.op
  mvcgen [cp.DisjointSparseTable.product, hE, hOp]
  all_goals simp +zetaDelta [hs, hv] at *
  · refine ⟨?_, by omega⟩
    rw [show r - l = 0 by omega]
    rfl
  · refine ⟨?_, by omega⟩
    rw [show (r - l).toNat = 1 by omega]
    exact (rf_one m (atIndex v) l.toNat (good _ (by omega))).symm
  · refine ⟨?_, by omega⟩
    rw [index_to_word l lo (by omega), index_to_word (r - 1) (by omega) (by omega)]
    let a := l.toNat
    let b := (r - 1).toNat
    have orderNat : a < b := by dsimp [a, b]; omega
    have bIn : b < v.size := by dsimp [b]; omega
    have aIn : a < v.size := orderNat.trans bIn
    have different : a ^^^ b ≠ 0 := fun zero => Nat.ne_of_lt orderNat (xor_eq_zero zero)
    let k := (a ^^^ b).log2
    have layer : k < table.table.size := by rw [valid.levels]; exact row_index orderNat bIn
    have selected : (Int.ofNat (bitWidth (a ^^^ b)) - 1).toNat = k := by
      simp [bitWidth, different, k]
    have length : (r - l).toNat = b + 1 - a := by dsimp [a, b]; omega
    simp only [get, length]
    change m.op table.table[(Int.ofNat (bitWidth (a ^^^ b)) - 1).toNat]![a]!
      table.table[(Int.ofNat (bitWidth (a ^^^ b)) - 1).toNat]![b]! =
      rf m (atIndex v) a (b + 1 - a)
    rw [selected]
    rw [(valid.rows k layer).contents a aIn, (valid.rows k layer).contents b bIn]
    exact product_of_rows m (atIndex v) v.size a b good orderNat bIn
  · omega

theorem construction_spec (m : Mon M) (ce co : Nat) (ops : SegmentTree.Ops m ce co)
    (v : Array M) (good : AllV m (atIndex v) v.size) (fits : v.size ≤ 2147483647) (start : Nat) :
    ⦃fun t => ⌜t = start⌝⦄ cp.DisjointSparseTable.init v
    ⦃⇓ result stop => ⌜Valid m v result ∧
      stop ≤ start + 2 + v.size + bitWidth (v.size - 1) * (3 + v.size + (v.size + v.size) * (1 + co))⌝⦄ := by
  let rowCost := 1 + v.size + (v.size + v.size) * (1 + co)
  have hRow (half : Int) {Q : PostCond (Array M) PS} :
      ⦃fun t => ⌜0 < half ∧ ∀ row c, (CorrectRow m v row half.toNat ∧ c ≤ t + rowCost) → (Q.1 row c).down⌝⦄
        cp.DisjointSparseTable.build_row v half ⦃Q⦄ := by
    apply Triple.iff.mpr
    intro t hv
    apply (Triple.iff.mp (wp_of_triple (fun start => build_row_spec m ce co ops v good half hv.1 start))) t
    intro row clock valid
    apply hv.2 row clock
    refine ⟨valid.1, ?_⟩
    have bound := valid.2
    dsimp [rowCost]
    omega
  have castWidth : 1 < v.size →
      (UInt64.ofInt ((v.size : Int) - 1)).toNat = v.size - 1 := by
    intro size
    rw [index_to_word _ (by omega) (by omega)]
    omega
  mvcgen [cp.DisjointSparseTable.init, hRow]
  case inv1 =>
    exact ⇓⟨xs, table⟩ c => ⌜table.size = xs.prefix.length ∧
      (∀ k, k < table.size → CorrectRow m v table[k]! (2 ^ k)) ∧
      c ≤ start + 2 + v.size + xs.prefix.length * (2 + rowCost)⌝
  all_goals simp +zetaDelta [Cpp.size] at *
  case vc1.isTrue.isTrue =>
    have tiny : v.size ≤ 1 := ‹v.size ≤ 1›
    have levels : bitWidth (v.size - 1) = 0 := by rw [show v.size - 1 = 0 by omega]; rfl
    refine ⟨⟨rfl, rfl, levels.symm, ?_, fits⟩, by omega⟩
    intro k hk
    simp at hk
  case vc2.step =>
    rename_i pre cur rest cursor built tickBefore invariant fitInput big
    have pos : 0 < Cpp.shl 1 cur := by simp [Cpp.shl]
    refine ⟨pos, ?_⟩
    intro row clock correct elapsed
    have atCur := range_cursor cursor
    have half : (Cpp.shl 1 cur).toNat = 2 ^ pre.length := by
      simp only [Cpp.shl, atCur, zero_add, Int.toNat_natCast, one_mul]
      exact Int.toNat_natCast (2 ^ pre.length)
    rw [half] at correct
    simp only [wp, tick, StateT.run, modify, modifyGet]
    change built.size = pre.length ∧ (∀ k < built.size + 1,
      CorrectRow m v (built.push row)[k]! (2 ^ k)) ∧ _
    refine ⟨invariant.1, ?_, ?_⟩
    · intro k hk
      by_cases old : k < built.size
      · have same : (built.push row)[k]! = built[k]! := by
          rw [getElem!_pos (built.push row) k (by simp; omega), getElem!_pos built k old]
          exact Array.getElem_push_lt old
        rw [same]
        exact invariant.2.1 k old
      · have last : k = built.size := by omega
        subst k
        rw [getElem!_pos _ _ (by simp), Array.getElem_push_eq, invariant.1]
        exact correct
    · have before := invariant.2.2
      simp only [Nat.add_mul, Nat.one_mul] at *
      omega
  case vc3.isTrue.isFalse.pre => omega
  case vc4.isTrue.isFalse.post.success =>
    rename_i table clock fitInput big ih
    have width := castWidth big
    rw [width] at ih
    refine ⟨⟨rfl, rfl, ih.1, ih.2.1, fits⟩, ?_⟩
    have unitCost : 2 + (1 + v.size + (v.size + v.size) * (1 + co)) =
        3 + v.size + (v.size + v.size) * (1 + co) := by omega
    simpa only [unitCost] using ih.2.2
  case vc6.isFalse => omega

/-- Number of logically stored monoid values, including the copy of the input. -/
theorem stored_values (m : Mon M) (v : Array M) (table : cp.DisjointSparseTable M)
    (valid : Valid m v table) :
    table.values.size + (table.table.toList.map Array.size).sum =
      v.size + bitWidth (v.size - 1) * v.size := by
  have length (row : Array M) (member : row ∈ table.table.toList) : row.size = v.size := by
    obtain ⟨i, inList, found⟩ := List.getElem_of_mem member
    have inside : i < table.table.size := by simpa using inList
    have same : table.table[i]! = row := by
      rw [getElem!_pos table.table i inside]
      simpa using found
    exact same ▸ (valid.rows i inside).length
  have uniform (rows : List (Array M)) (size : ∀ row ∈ rows, row.size = v.size) :
      (rows.map Array.size).sum = rows.length * v.size := by
    induction rows with
    | nil => simp
    | cons row rest ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      rw [size row List.mem_cons_self, ih (fun value hv => size value (List.mem_cons_of_mem _ hv)),
        Nat.add_mul, Nat.one_mul, Nat.add_comm]
  rw [valid.values, uniform _ length, Array.length_toList, valid.levels]

variable {T : Type} [LinearOrder T] [Inhabited T]

def emptyMin : cp.LeftmostArgMin T := ⟨default, -1⟩

def key (a : cp.LeftmostArgMin T) : WithTop (T ×ₗ Int) :=
  if a.index = -1 then ⊤ else (toLex (a.value, a.index) : T ×ₗ Int)

def pick (a b : cp.LeftmostArgMin T) : cp.LeftmostArgMin T :=
  if a.index = -1 then b
  else if b.index = -1 then a
  else if b.value < a.value then b
  else if a.value < b.value then a
  else if b.index < a.index then b
  else a

omit [LinearOrder T] [Inhabited T] in
theorem make_min (value : T) (index : Int) (start : Nat) :
    (cp.LeftmostArgMin.init_T_int value index).run start = some (⟨value, index⟩, start + 1) := rfl

omit [LinearOrder T] in
theorem default_min (start : Nat) :
    (cp.LeftmostArgMin.init_0 (T := T)).run start = some (emptyMin, start + 1) := rfl

omit [LinearOrder T] in
theorem empty_min (start : Nat) :
    (cp.LeftmostArgMin.e (T := T)).run start = some (emptyMin, start + 2) := rfl

omit [Inhabited T] in
theorem pick_run (a b : cp.LeftmostArgMin T) (start : Nat) :
    (cp.op a b).run start = some (pick a b, start + 1) := by
  by_cases aEmpty : a.index = -1
  · simp [cp.op, pick, aEmpty]
    exact ⟨(), rfl⟩
  by_cases bEmpty : b.index = -1
  · simp [cp.op, pick, aEmpty, bEmpty]
    exact ⟨(), rfl⟩
  by_cases less : b.value < a.value
  · simp [cp.op, pick, aEmpty, bEmpty, less]
    exact ⟨(), rfl⟩
  by_cases greater : a.value < b.value
  · simp [cp.op, pick, aEmpty, bEmpty, less, greater]
    exact ⟨(), rfl⟩
  by_cases left : b.index < a.index <;> simp [cp.op, pick, aEmpty, bEmpty, less, greater, left] <;> exact ⟨(), rfl⟩

omit [Inhabited T] in
theorem key_pick (a b : cp.LeftmostArgMin T) :
    key (pick a b) = min (key a) (key b) := by
  by_cases aEmpty : a.index = -1
  · simp [pick, key, aEmpty]
  by_cases bEmpty : b.index = -1
  · simp [pick, key, aEmpty, bEmpty]
  have first (h : a.value < b.value ∨ a.value = b.value ∧ a.index ≤ b.index) : key a ≤ key b := by
    simp only [key, aEmpty, bEmpty, ite_false, WithTop.coe_le_coe, Prod.Lex.toLex_le_toLex]
    exact h
  have second (h : b.value < a.value ∨ b.value = a.value ∧ b.index ≤ a.index) : key b ≤ key a := by
    simp only [key, aEmpty, bEmpty, ite_false, WithTop.coe_le_coe, Prod.Lex.toLex_le_toLex]
    exact h
  rcases lt_trichotomy a.value b.value with low | equal | high
  · rw [min_eq_left (first (Or.inl low))]
    simp [pick, aEmpty, bEmpty, low, asymm low]
  · by_cases index : b.index < a.index
    · rw [min_eq_right (second (Or.inr ⟨equal.symm, index.le⟩))]
      simp [pick, aEmpty, bEmpty, equal, index]
    · rw [min_eq_left (first (Or.inr ⟨equal, le_of_not_gt index⟩))]
      simp [pick, aEmpty, bEmpty, equal, index]
  · rw [min_eq_right (second (Or.inl high))]
    simp [pick, aEmpty, bEmpty, high]

def Canonical (a : cp.LeftmostArgMin T) : Prop := a.index ≠ -1 ∨ a = emptyMin

omit [Inhabited T] in
theorem pick_choice (a b : cp.LeftmostArgMin T) : pick a b = a ∨ pick a b = b := by
  unfold pick
  split <;> (first | exact Or.inr rfl | skip)
  split <;> (first | exact Or.inl rfl | skip)
  split <;> (first | exact Or.inr rfl | skip)
  split <;> (first | exact Or.inl rfl | skip)
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

omit [LinearOrder T] in
theorem key_inj {a b : cp.LeftmostArgMin T} (ca : Canonical a) (cb : Canonical b)
    (equal : key a = key b) : a = b := by
  rcases ca with aliveA | rfl <;> rcases cb with aliveB | rfl
  · have pairs := congrArg (fun pair => Option.map ofLex pair) equal
    simp only [key, aliveA, aliveB, ite_false] at pairs
    change some (a.value, a.index) = some (b.value, b.index) at pairs
    cases a
    cases b
    simpa using pairs
  · simp [key, emptyMin, aliveA] at equal
  · simp [key, emptyMin, aliveB] at equal
  · rfl

def minMonoid : Mon (cp.LeftmostArgMin T) where
  V := Canonical
  e := emptyMin
  op := pick
  closed a b ha hb := by
    rcases pick_choice a b with chosen | chosen
    · simpa only [chosen] using ha
    · simpa only [chosen] using hb
  he := Or.inr rfl
  assoc a b c ha hb hc := by
    have closed (x y : cp.LeftmostArgMin T) (hx : Canonical x) (hy : Canonical y) : Canonical (pick x y) := by
      rcases pick_choice x y with chosen | chosen
      · rw [chosen]; exact hx
      · rw [chosen]; exact hy
    apply key_inj (closed _ _ (closed _ _ ha hb) hc) (closed _ _ ha (closed _ _ hb hc))
    simp only [key_pick, min_assoc]
  lid a _ := by simp [pick, emptyMin]
  rid a ha := by
    rcases ha with alive | rfl
    · simp [pick, emptyMin, alive]
    · simp [pick, emptyMin]

def indexed (v : Array T) (i : Nat) : cp.LeftmostArgMin T := ⟨v[i]!, i⟩

omit [LinearOrder T] in
theorem indexed_canonical (v : Array T) (i : Nat) : Canonical (indexed v i) := by
  left
  simp [indexed]

theorem rf_selects (v : Array T) (i k : Nat) (nonempty : 0 < k) :
    ∃ j, i ≤ j ∧ j < i + k ∧ rf minMonoid (indexed v) i k = indexed v j := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    by_cases empty : k = 0
    · subst k
      exact ⟨i, by omega, by omega, rf_one minMonoid _ _ (indexed_canonical v i)⟩
    · obtain ⟨j, low, high, selected⟩ := ih (i + 1) (by omega)
      rw [rf, selected]
      change ∃ q, i ≤ q ∧ q < i + (k + 1) ∧
        pick (indexed v i) (indexed v j) = indexed v q
      rcases pick_choice (indexed v i) (indexed v j) with first | second
      · exact ⟨i, by omega, by omega, first⟩
      · exact ⟨j, by omega, by omega, second⟩

theorem rf_key_le (v : Array T) (i k j : Nat) (low : i ≤ j) (high : j < i + k) :
    key (rf minMonoid (indexed v) i k) ≤ key (indexed v j) := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    rw [rf]
    change key (pick (indexed v i) (rf minMonoid (indexed v) (i + 1) k)) ≤ _
    rw [key_pick]
    by_cases first : j = i
    · subst j
      exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih (i + 1) (by omega) (by omega))

theorem rf_leftmost (v : Array T) (l k : Nat) (nonempty : 0 < k) :
    ∃ i, l ≤ i ∧ i < l + k ∧ rf minMonoid (indexed v) l k = indexed v i ∧
      ∀ j, l ≤ j → j < l + k → v[i]! ≤ v[j]! ∧ (v[i]! = v[j]! → i ≤ j) := by
  obtain ⟨i, low, high, selected⟩ := rf_selects v l k nonempty
  refine ⟨i, low, high, selected, fun j lo hi => ?_⟩
  have bound := rf_key_le v l k j lo hi
  rw [selected] at bound
  simpa [key, indexed, Prod.Lex.toLex_le_toLex'] using bound

local instance : Cpp.AdlCall2 "op" (cp.LeftmostArgMin T) (cp.LeftmostArgMin T) (cp.LeftmostArgMin T) :=
  ⟨cp.op⟩

local instance : Cpp.StaticCall "e" (cp.LeftmostArgMin T) (cp.LeftmostArgMin T) :=
  ⟨cp.LeftmostArgMin.e⟩

theorem argmin_ops : SegmentTree.Ops (minMonoid (T := T)) 2 1 := by
  constructor
  · intro Q
    apply Triple.iff.mpr
    intro t pre
    change (wp⟦cp.LeftmostArgMin.e (T := T)⟧ Q t).down
    simp only [wp, empty_min]
    exact pre
  · intro a b Q
    apply Triple.iff.mpr
    intro t pre
    change (wp⟦cp.op a b⟧ Q t).down
    simp only [wp, pick_run]
    exact pre

theorem leftmost_product (v : Array T) (entries : Array (cp.LeftmostArgMin T))
    (size : entries.size = v.size)
    (indexedEntries : ∀ i, i < v.size → atIndex entries i = indexed v i)
    (table : cp.DisjointSparseTable (cp.LeftmostArgMin T)) (valid : Valid minMonoid entries table)
    (l r : Int) (lo : 0 ≤ l) (nonempty : l < r) (hi : r ≤ table.n) (start : Nat) :
    ∃ i result stop, (cp.DisjointSparseTable.product table l r).run start = some (result, stop) ∧
      result = indexed v i ∧ l.toNat ≤ i ∧ i < r.toNat ∧ stop ≤ start + 5 ∧
        ∀ j, l.toNat ≤ j → j < r.toNat → v[i]! ≤ v[j]! ∧ (v[i]! = v[j]! → i ≤ j) := by
  have good : AllV minMonoid (atIndex entries) entries.size := by
    intro i inside
    rw [indexedEntries i (by omega)]
    exact indexed_canonical v i
  have count : l.toNat + (r - l).toNat = r.toNat := by omega
  have allInside : l.toNat + (r - l).toNat ≤ entries.size := by
    have := valid.size
    omega
  obtain ⟨i, low, high, selected, best⟩ := rf_leftmost v l.toNat (r - l).toNat (by omega)
  obtain ⟨result, stop, ran, eq, work⟩ := run_of_triple
    (product_spec minMonoid 2 1 argmin_ops entries good table valid l r lo nonempty.le hi start)
  have same := rf_congr minMonoid (atIndex entries) (indexed v) (r - l).toNat l.toNat
    (fun j _ hj => indexedEntries j (by omega))
  rw [same, selected] at eq
  rw [count] at high best
  exact ⟨i, result, stop, ran, eq, low, high, work, best⟩

end Proofs.Cpp.DisjointSparseTable
