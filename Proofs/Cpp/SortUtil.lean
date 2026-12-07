import Proofs.Cpp.Gen.SortUtil
import Proofs.Cpp.Lib.Basic

/-! # `sort_util` (library/array/sort_util.hpp): `inv_perm`, `arg_sort`, `inv_arg_sort`, both `compress`, `sort_vector`,
`dedup_vector` -/

open Std.Do Proofs.Cpp Proofs.Cpp.Gen

namespace Proofs.Cpp.SortUtil

theorem sort_sorted {T : Type} [LinearOrder T] (x : Array T) : (Cpp.sort x).toList.Pairwise (· ≤ ·) := by
  unfold Cpp.sort
  simp only [List.toList_toArray]
  have h := List.pairwise_mergeSort (le := fun a b => !decide (b < a))
    (fun a b c h1 h2 => by simp at h1 h2 ⊢; exact le_trans h1 h2)
    (fun a b => by simp; exact le_total a b) x.toList
  exact h.imp (fun h => by simpa using h)

theorem sort_perm {T : Type} [LinearOrder T] (x : Array T) : (Cpp.sort x).toList.Perm x.toList := by
  unfold Cpp.sort
  simp only [List.toList_toArray]
  exact List.mergeSort_perm _ _

theorem mem_uniqueList {T : Type} [DecidableEq T] : ∀ (l : List T) (y : T), y ∈ uniqueList l ↔ y ∈ l
  | [], y => by simp [uniqueList]
  | [a], y => by simp [uniqueList]
  | a :: b :: t, y => by
    rw [uniqueList]
    split
    · rename_i h; rw [mem_uniqueList (a :: t)]; subst h; simp
    · rw [List.mem_cons, mem_uniqueList (b :: t)]; simp
termination_by l => l.length

theorem uniqueList_sorted {T : Type} [LinearOrder T] : ∀ (l : List T), l.Pairwise (· ≤ ·) →
    (uniqueList l).Pairwise (· < ·)
  | [], _ => by simp [uniqueList]
  | [a], _ => by simp [uniqueList]
  | a :: b :: t, hs => by
    rw [uniqueList]
    split
    · rename_i h
      apply uniqueList_sorted (a :: t)
      exact List.Pairwise.sublist (List.Sublist.cons₂ a (List.sublist_cons_self b t)) hs
    · rename_i h
      have hs' := List.pairwise_cons.mp hs
      refine List.pairwise_cons.mpr ⟨fun y hy => ?_, uniqueList_sorted (b :: t) hs'.2⟩
      rw [mem_uniqueList] at hy
      have hab : a < b := lt_of_le_of_ne (hs'.1 b (by simp)) h
      rcases List.mem_cons.mp hy with e | e
      · subst e; exact hab
      · exact lt_of_lt_of_le hab ((List.pairwise_cons.mp hs'.2).1 y e)
termination_by l => l.length

theorem sort_vector_spec {T : Type} [LinearOrder T] (x : Array T) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.sort_vector x
    ⦃⇓ r c => ⌜r = Cpp.sort x ∧ r.toList.Pairwise (· ≤ ·) ∧ r.toList.Perm x.toList ∧
      c = t0 + 1 + sortCost x.size⌝⦄ := by
  mvcgen [cp.sort_vector]
  simp_all +zetaDelta [sort_sorted, sort_perm]

theorem dedup_vector_spec {T : Type} [DecidableEq T] (x : Array T) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.dedup_vector x ⦃⇓ r c => ⌜r = Cpp.unique x ∧ c = t0 + 1 + x.size⌝⦄ := by
  mvcgen [cp.dedup_vector]
  simp_all +zetaDelta

/-- On a sorted vector, `dedup_vector` keeps exactly the values, in strictly increasing order. -/
theorem unique_sorted {T : Type} [LinearOrder T] (x : Array T) (hs : x.toList.Pairwise (· ≤ ·)) :
    (Cpp.unique x).toList.Pairwise (· < ·) ∧ ∀ y, y ∈ (Cpp.unique x).toList ↔ y ∈ x.toList := by
  unfold Cpp.unique
  simp only [List.toList_toArray]
  exact ⟨uniqueList_sorted _ hs, fun y => mem_uniqueList _ y⟩

theorem conv_id (x : Int) : (Conv.conv x : Int) = x := rfl

/-- The loop invariant of `inv_perm` after the first `k` positions. -/
def IP (v : Array Int) (k : Nat) (b : Array Int) : Prop :=
  b.size = v.size ∧ (∀ j, j < k → b[v[j]!.toNat]! = j) ∧
    (∀ y, y < v.size → (∀ j, j < k → v[j]!.toNat ≠ y) → b[y]! = -1)

theorem ip_step (v : Array Int) (hv : ∀ j, j < v.size → 0 ≤ v[j]! ∧ v[j]! < v.size)
    (hd : ∀ j k, j < v.size → k < v.size → v[j]! = v[k]! → j = k) (pref suff : List Int) (cur : Int)
    (hr : range 0 (size v) = pref ++ cur :: suff) (b : Array Int) (H : IP v pref.length b) :
    0 ≤ v[cur.toNat]! ∧ v[cur.toNat]! < v.size ∧ b[v[cur.toNat]!.toNat]! = -1 ∧
      IP v (pref.length + 1) (set b v[cur.toNat]! cur) ∧ cur = pref.length := by
  have e := range_cursor hr
  have hl := congrArg List.length hr
  simp [range_length, size] at hl e
  subst e
  obtain ⟨h1, h2, h3⟩ := H
  set k := pref.length
  have hvk := hv k (by omega)
  simp only [Int.toNat_natCast]
  have hfree : b[v[k]!.toNat]! = -1 := h3 _ (by omega) (fun j hj he => by
    have := hv j (by omega)
    have := hd j k (by omega) (by omega) (by omega); omega)
  have hg : ∀ y, (set b v[k]! (k : Int))[y]! = if y = v[k]!.toNat then (k : Int) else b[y]! := by
    intro y; rw [getElemBang_set _ _ _ _ (by omega)]
  refine ⟨hvk.1, hvk.2, hfree, ⟨by simp [h1], fun j hj => ?_, fun y hy hne => ?_⟩, by simp⟩
  · rw [hg]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h
    · have hne : v[j]!.toNat ≠ v[k]!.toNat := fun he => by
        have := hd j k (by omega) (by omega) (by have := hv j (by omega); omega); omega
      rw [if_neg hne]; exact h2 j h
    · subst h; rw [if_pos rfl]
  · rw [hg, if_neg (fun he => hne k (by omega) he.symm)]
    exact h3 y hy (fun j hj => hne j (by omega))

theorem inv_perm_generic {T : Type} [Inhabited T] [Zero T] [IntCast T]
    [LT T] [LE T] [DecidableLT T] [DecidableLE T] [Conv T Int]
    (v : Array T) (hn : v.size < 2 ^ 31)
    (hcompare : ∀ j, j < v.size → 0 ≤ v[j]! ∧ v[j]! < Int.cast (v.size : Int))
    (hidx : ∀ j, j < v.size → 0 ≤ (Conv.conv v[j]! : Int) ∧ (Conv.conv v[j]! : Int) < v.size)
    (hdist : ∀ j k, j < v.size → k < v.size →
      (Conv.conv v[j]! : Int) = Conv.conv v[k]! → j = k)
    (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.inv_perm v
    ⦃⇓ r c => ⌜r.size = v.size ∧ (∀ j, j < v.size → r[(Conv.conv v[j]! : Int).toNat]! = j) ∧
      c = t0 + 1 + 3 * v.size⌝⦄ := by
  let idx : Array Int := v.map fun x => Conv.conv x
  have hs : idx.size = v.size := Array.size_map
  have hi (j : Nat) (hj : j < v.size) : idx[j]! = Conv.conv v[j]! := by
    simp [idx, getElem!_pos, hj]
  have hv : ∀ j, j < idx.size → 0 ≤ idx[j]! ∧ idx[j]! < idx.size := by
    intro j hj
    rw [hs] at hj
    rw [hi _ hj, hs]
    exact hidx _ hj
  have hd : ∀ j k, j < idx.size → k < idx.size → idx[j]! = idx[k]! → j = k := by
    intro j k hj hk
    rw [hs] at hj hk
    rw [hi _ hj, hi _ hk]
    exact hdist _ _ hj hk
  have step (pref suff : List Int) (cur : Int) (b : Array Int)
      (hr : range 0 (size v) = pref ++ cur :: suff) (hb : IP idx pref.length b) :
      (0 ≤ v[cur.toNat]! ∧ v[cur.toNat]! < Int.cast (v.size : Int)) ∧
      b[(Conv.conv v[cur.toNat]! : Int).toNat]! = -1 ∧
      IP idx (pref.length + 1) (set b (Conv.conv v[cur.toNat]!) cur) := by
    have hr' : range 0 (size idx) = pref ++ cur :: suff := by simpa [size, hs] using hr
    obtain ⟨_, _, hfree, hnext, hcur⟩ := ip_step idx hv hd pref suff cur hr' b hb
    have hlength := congrArg List.length hr
    simp [range_length, size] at hlength
    have hbound : cur.toNat < v.size := by omega
    rw [hi _ hbound] at hfree hnext
    exact ⟨hcompare _ hbound, hfree, hnext⟩
  mvcgen [cp.inv_perm]
  case inv1 =>
    exact ⇓⟨xs, inv⟩ c => ⌜IP idx xs.prefix.length inv ∧ c = t0 + 1 + v.size + xs.prefix.length⌝
  all_goals simp +zetaDelta [size, get] at *
  case vc1.step.isTrue.isTrue =>
    obtain ⟨_, _, hnext⟩ := step _ _ _ _ (by simpa [size] using ‹range 0 _ = _ ++ _ :: _›) ‹IP _ _ _ ∧ _›.1
    exact ⟨hnext, by have := ‹IP _ _ _ ∧ _›.2; omega⟩
  case vc2.step.isTrue.isFalse =>
    rename_i hfail
    obtain ⟨_, hfree, _⟩ := step _ _ _ _ (by simpa [size] using ‹range 0 _ = _ ++ _ :: _›) ‹IP _ _ _ ∧ _›.1
    exact False.elim (Bool.false_ne_true (hfail.symm.trans (decide_eq_true hfree)))
  case vc3.step.isFalse =>
    rename_i hfail
    obtain ⟨hcmp, _, _⟩ := step _ _ _ _ (by simpa [size] using ‹range 0 _ = _ ++ _ :: _›) ‹IP _ _ _ ∧ _›.1
    exact False.elim (hfail (decide_eq_true hcmp.1) hcmp.2)
  case vc4.pre =>
    refine ⟨⟨by simp [replicate], fun j hj => absurd hj (Nat.not_lt_zero _), fun y hy _ => ?_⟩, ‹_›⟩
    simp [replicate]; rw [getElem!_pos _ _ (by simp at hy ⊢; omega)]; simp
  case vc5.post.success =>
    obtain ⟨⟨h1, h2, -⟩, hc⟩ := ‹IP _ _ _ ∧ _›
    simp [Array.size_map] at h1 h2 hc
    refine ⟨h1, ?_, by omega⟩
    intro j hj
    rw [← hi _ hj]
    exact h2 _ hj

theorem inv_perm_spec (v : Array Int) (hn : v.size < 2 ^ 31) (hv : ∀ j, j < v.size → 0 ≤ v[j]! ∧ v[j]! < v.size)
    (hd : ∀ j k, j < v.size → k < v.size → v[j]! = v[k]! → j = k) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.inv_perm v
    ⦃⇓ r c => ⌜r.size = v.size ∧ (∀ j, j < v.size → r[v[j]!.toNat]! = j) ∧ c = t0 + 1 + 3 * v.size⌝⦄ := by
  simpa [conv_id] using inv_perm_generic v hn (by simpa using hv) (by simpa [conv_id] using hv)
    (by simpa [conv_id] using hd) t0

theorem strict_idx {T : Type} [LinearOrder T] [Inhabited T] (u : Array T) (h : u.toList.Pairwise (· < ·))
    (i j : Nat) (hij : i < j) (hj : j < u.size) : u[i]! < u[j]! := by
  rw [getElem!_pos u i (by omega), getElem!_pos u j hj]
  have := List.pairwise_iff_getElem.mp h i j (by simp; omega) (by simpa using hj) hij
  simpa using this

theorem arr_eq {T : Type} [Inhabited T] (r x : Array T) (h1 : r.size = x.size) (h2 : ∀ i, i < x.size → r[i]! = x[i]!) :
    r = x := by
  apply Array.ext h1
  intro i hi hi'
  have := h2 i hi'
  rwa [getElem!_pos r i hi, getElem!_pos x i hi'] at this

theorem sort_size {T : Type} [LT T] [DecidableLT T] (x : Array T) : (Cpp.sort x).size = x.size := by
  unfold Cpp.sort
  have h := (List.mergeSort_perm x.toList (fun a b => !decide (b < a))).length_eq
  simpa using h

theorem uniqueList_length {T : Type} [DecidableEq T] : ∀ (l : List T), (uniqueList l).length ≤ l.length
  | [] => by simp [uniqueList]
  | [a] => by simp [uniqueList]
  | a :: b :: t => by
    rw [uniqueList]
    split
    · have := uniqueList_length (a :: t); simp at this ⊢; omega
    · have := uniqueList_length (b :: t); simp at this ⊢; omega
termination_by l => l.length

theorem unique_size {T : Type} [DecidableEq T] (x : Array T) : (Cpp.unique x).size ≤ x.size := by
  unfold Cpp.unique; simpa using uniqueList_length x.toList

theorem mem_unique_sort {T : Type} [LinearOrder T] [Inhabited T] (x : Array T) (j : Nat) (hj : j < x.size) :
    x[j]! ∈ (Cpp.unique (Cpp.sort x)).toList := by
  unfold Cpp.unique
  simp only [List.toList_toArray, mem_uniqueList]
  rw [(sort_perm x).mem_iff, getElem!_pos x j hj]
  exact Array.getElem_mem_toList hj


/-- On a strictly increasing vector containing `t`, `std::lower_bound` finds `t`. -/
theorem lowerBound_found {T : Type} [LinearOrder T] [Inhabited T] (u : Array T) (hs : u.toList.Pairwise (· < ·))
    (t : T) (ht : t ∈ u.toList) :
    0 ≤ lowerBound u t ∧ (lowerBound u t).toNat < u.size ∧ u[(lowerBound u t).toNat]! = t := by
  obtain ⟨m, hm, e⟩ := List.getElem_of_mem ht
  simp only [Array.length_toList] at hm
  have hlt : u.toList.findIdx (fun a => !decide (a < t)) < u.toList.length :=
    List.findIdx_lt_length.mpr ⟨t, ht, by simp⟩
  have hk := List.findIdx_getElem (w := hlt)
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not, not_lt] at hk
  set k := u.toList.findIdx (fun a => !decide (a < t)) with hkdef
  have hkm : k = m := by
    rcases Nat.lt_trichotomy k m with h | h | h
    · have := strict_idx u hs k m h hm
      rw [getElem!_pos u k (by simpa using hlt), getElem!_pos u m hm] at this
      simp only [Array.getElem_toList] at e hk
      rw [e] at this
      exact absurd hk (not_le.mpr this)
    · exact h
    · have := List.not_of_lt_findIdx (p := fun a => !decide (a < t)) (xs := u.toList) (i := m) (by omega)
      simp only [e, lt_self_iff_false, decide_false, Bool.not_false, Bool.true_eq_false] at this
  simp only [Array.length_toList] at hlt
  refine ⟨by simp [lowerBound], by simp [lowerBound, ← hkdef]; omega, ?_⟩
  simp only [lowerBound, ← hkdef, Int.toNat_natCast]
  rw [hkm, getElem!_pos u m hm]
  simpa using e
/-- `compress(x, unzip, offset)`: `unzip` becomes the sorted distinct values of `x`, and the result holds the index of
`x[j]` in it plus `offset` (converted to `T`). -/
theorem compress_values_spec {T : Type} [LT T] [DecidableLT T] [DecidableEq T] [Inhabited T] [IntCast T] (x unzip : Array T) (offset : Int)
    (hn : x.size < 2 ^ 31) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.compress_vec_vec_int x unzip offset
    ⦃⇓ r c => ⌜r.2 = Cpp.unique (Cpp.sort x) ∧ r.1.size = x.size ∧
      (∀ j, j < x.size → r.1[j]! = ((lowerBound r.2 x[j]! + offset : Int) : T)) ∧
      c ≤ t0 + 1 + 3 * x.size + sortCost x.size + x.size * (Nat.log2 x.size + 2)⌝⦄ := by
  have hu := unique_size (Cpp.sort x)
  rw [sort_size] at hu
  have hlog : Nat.log2 (Cpp.unique (Cpp.sort x)).size ≤ Nat.log2 x.size := log2_mono2 _ _ hu
  mvcgen [cp.compress_vec_vec_int]
  case inv1 =>
    exact ⇓⟨xs, cm⟩ c => ⌜cm.size = x.size ∧ (∀ j, j < xs.prefix.length →
      cm[j]! = ((lowerBound (Cpp.unique (Cpp.sort x)) x[j]! + offset : Int) : T)) ∧
      c ≤ t0 + 1 + 3 * x.size + sortCost x.size + xs.prefix.length * (Nat.log2 x.size + 2)⌝
  all_goals simp +zetaDelta [size, sort_size] at *
  case vc1.step =>
    have hr := ‹range _ _ = _ ++ _ :: _›
    obtain ⟨hs, hj, hc⟩ := ‹_ ∧ (∀ j, j < _ → _) ∧ _›
    have e := range_cursor hr
    have hl := congrArg List.length hr
    simp +zetaDelta [range_length, size] at hl e
    subst e
    refine ⟨by simp [hs], fun j hj' => ?_, ?_⟩
    · rw [getElemBang_set _ _ _ _ (by simp; omega)]
      split
      · rename_i h; simp at h; subst h; simp [get]
      · rename_i h; simp at h; exact hj j (by omega)
    · simp +zetaDelta only at *
      rw [Nat.add_mul, Nat.one_mul]
      omega
  case vc2.pre => exact ⟨by simp [replicate], by omega⟩
  case vc3.post.success =>
    obtain ⟨hs, hj, hc⟩ := ‹_ ∧ (∀ j, j < _ → _) ∧ _›
    exact ⟨hs, hj, hc⟩

theorem compress_spec {T : Type} [LinearOrder T] [Inhabited T] [IntCast T] (x unzip : Array T) (offset : Int)
    (hn : x.size < 2 ^ 31) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.compress_vec_vec_int x unzip offset
    ⦃⇓ r c => ⌜r.2 = Cpp.unique (Cpp.sort x) ∧ r.1.size = x.size ∧
      (∀ j, j < x.size → 0 ≤ lowerBound r.2 x[j]! ∧ (lowerBound r.2 x[j]!).toNat < r.2.size ∧
        r.2[(lowerBound r.2 x[j]!).toNat]! = x[j]! ∧ r.1[j]! = ((lowerBound r.2 x[j]! + offset : Int) : T)) ∧
      c ≤ t0 + 1 + 3 * x.size + sortCost x.size + x.size * (Nat.log2 x.size + 2)⌝⦄ := by
  obtain ⟨out, c, run, hunzip, hsize, values, cost⟩ :=
    run_of_triple (compress_values_spec x unzip offset hn t0)
  refine triple_of_run out c run ⟨hunzip, hsize, ?_, cost⟩
  intro j hj
  have sorted : out.2.toList.Pairwise (· < ·) := by
    rw [hunzip]
    exact (unique_sorted (Cpp.sort x) (sort_sorted x)).1
  have member : x[j]! ∈ out.2.toList := hunzip.symm ▸ mem_unique_sort x j hj
  obtain ⟨h0, h1, h2⟩ := lowerBound_found _ sorted _ member
  exact ⟨h0, h1, h2, values j hj⟩

/-- `compress(x, offset)`: the indices of the values of `x` among its sorted distinct values, plus `offset`. -/
theorem compress_offset_spec {T : Type} [LinearOrder T] [Inhabited T] [IntCast T] (x : Array T) (offset : Int)
    (hn : x.size < 2 ^ 31) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.compress_vec_int x offset
    ⦃⇓ r c => ⌜r.size = x.size ∧
      (∀ j, j < x.size → 0 ≤ lowerBound (Cpp.unique (Cpp.sort x)) x[j]! ∧
        (lowerBound (Cpp.unique (Cpp.sort x)) x[j]!).toNat < (Cpp.unique (Cpp.sort x)).size ∧
        (Cpp.unique (Cpp.sort x))[(lowerBound (Cpp.unique (Cpp.sort x)) x[j]!).toNat]! = x[j]! ∧
        r[j]! = ((lowerBound (Cpp.unique (Cpp.sort x)) x[j]! + offset : Int) : T)) ∧
      c ≤ t0 + 2 + 3 * x.size + sortCost x.size + x.size * (Nat.log2 x.size + 2)⌝⦄ := by
  have W := fun (Q : PostCond ((Array T) × (Array T)) PS) =>
    wp_of_triple (Q := Q) (fun t => compress_spec x ([] : List T).toArray offset hn t)
  mvcgen [cp.compress_vec_int, W]
  all_goals simp +zetaDelta at *
  intro r1 r2 c h1 h2 h3 hc
  subst h1
  exact ⟨h2, h3, by omega⟩

theorem range_pair_sublist (n a b : Nat) (hba : b < a) (ha : a < n) : [b, a].Sublist (List.range n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ]
    by_cases h : a = n
    · subst h
      exact List.Sublist.append (List.singleton_sublist.mpr (List.mem_range.mpr hba)) (List.Sublist.refl _)
    · exact (ih (by omega)).trans (List.sublist_append_left _ _)

theorem nodup_pair_sublist {α : Type} (l : List α) (hl : l.Nodup) (a b : α) (h1 : [a, b].Sublist l)
    (h2 : [b, a].Sublist l) : a = b := by
  induction l with
  | nil => simp at h1
  | cons x t ih =>
    have hx := (List.nodup_cons.mp hl).1
    have ht := (List.nodup_cons.mp hl).2
    rcases List.sublist_cons_iff.mp h1 with g1 | ⟨r1, e1, s1⟩ <;>
      rcases List.sublist_cons_iff.mp h2 with g2 | ⟨r2, e2, s2⟩
    · exact ih ht g1 g2
    · simp at e2; obtain ⟨rfl, rfl⟩ := e2
      exact absurd (g1.subset (by simp : b ∈ [a, b])) hx
    · simp at e1; obtain ⟨rfl, rfl⟩ := e1
      exact absurd (g2.subset (by simp : a ∈ [b, a])) hx
    · simp at e1 e2; obtain ⟨rfl, rfl⟩ := e1; exact e2.1.symm

/-- The stable sort of the indices `0 .. n-1` by `v`: ascending values, equal values in index order. -/
theorem stable_index_sort_weak {T : Type} [LT T] [DecidableLT T] [Inhabited T]
    (asymmetric : ∀ a b : T, a < b → ¬ b < a)
    (geTrans : ∀ a b c : T, ¬ b < a → ¬ c < b → ¬ c < a)
    (v : Array T) (n : Nat) :
    (((List.range n).map (fun i : Nat => (i : Int))).mergeSort
      (fun a b => !decide (v[b.toNat]! < v[a.toNat]!))).Pairwise
      (fun a b => v[a.toNat]! < v[b.toNat]! ∨
        (¬ v[a.toNat]! < v[b.toNat]! ∧ ¬ v[b.toNat]! < v[a.toNat]! ∧ a < b)) := by
  set l := (List.range n).map (fun i : Nat => (i : Int))
  set le : Int → Int → Bool := fun a b => !decide (v[b.toNat]! < v[a.toNat]!)
  have trans : ∀ a b c, le a b = true → le b c = true → le a c = true := fun a b c h1 h2 => by
    simp [le] at h1 h2 ⊢; exact geTrans _ _ _ h1 h2
  have total : ∀ a b, (le a b || le b a) = true := fun a b => by
    simp [le]
    by_cases h : v[b.toNat]! < v[a.toNat]!
    · exact Or.inr (asymmetric _ _ h)
    · exact Or.inl h
  have hs := List.pairwise_mergeSort trans total l
  have hnd : (l.mergeSort le).Nodup := (List.mergeSort_perm l le).nodup_iff.mpr
    (List.Pairwise.map _ (fun a b h e => h (by simpa using e)) List.nodup_range)
  rw [List.pairwise_iff_forall_sublist] at hs ⊢
  intro a b hab
  have hle := hs hab
  simp only [le, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not] at hle
  by_cases h : v[a.toNat]! < v[b.toNat]!
  · exact Or.inl h
  · refine Or.inr ⟨h, hle, ?_⟩
    have hma : a ∈ l := (List.mergeSort_perm l le).subset (hab.subset (by simp))
    have hmb : b ∈ l := (List.mergeSort_perm l le).subset (hab.subset (by simp))
    simp only [l, List.mem_map, List.mem_range] at hma hmb
    obtain ⟨a', ha', rfl⟩ := hma
    obtain ⟨b', hb', rfl⟩ := hmb
    by_contra hlt
    rcases Nat.lt_or_ge b' a' with hba | hba
    · have hsub : [(b' : Int), (a' : Int)].Sublist l := (range_pair_sublist n a' b' hba ha').map _
      have hle' : le (b' : Int) (a' : Int) = true := by
        simp only [le, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not]
        exact h
      have h2 := List.pair_sublist_mergeSort trans total hle' hsub
      have e : (a' : Int) = (b' : Int) := nodup_pair_sublist _ hnd _ _ hab h2
      omega
    · have e : a' = b' := by omega
      subst e
      have := List.Nodup.sublist hab hnd
      simp at this

theorem stable_index_sort {T : Type} [LinearOrder T] [Inhabited T] (v : Array T) (n : Nat) :
    (((List.range n).map (fun i : Nat => (i : Int))).mergeSort
      (fun a b => !decide (v[b.toNat]! < v[a.toNat]!))).Pairwise
      (fun a b => v[a.toNat]! < v[b.toNat]! ∨ (v[a.toNat]! = v[b.toNat]! ∧ a < b)) := by
  have h := stable_index_sort_weak (T := T) (fun _ _ e => lt_asymm e)
    (fun _ _ _ hab hbc => not_lt.mpr (le_trans (not_lt.mp hab) (not_lt.mp hbc))) v n
  apply h.imp
  rintro a b (lt | ⟨hab, hba, idx⟩)
  · exact Or.inl lt
  · exact Or.inr ⟨le_antisymm (not_lt.mp hba) (not_lt.mp hab), idx⟩

theorem stableSortBy_size {α : Type} (f : α → α → Bool) (l : Array α) : (Cpp.stableSortBy f l).size = l.size := by
  unfold Cpp.stableSortBy
  have := (List.mergeSort_perm l.toList (fun a b => !f b a)).length_eq
  simpa using this

/-- The result of `arg_sort(v)`. -/
def argSort {T : Type} [LT T] [DecidableLT T] [Inhabited T] (v : Array T) : Array Int :=
  Cpp.stableSortBy (fun a b => decide (v[a.toNat]! < v[b.toNat]!)) (Cpp.iota v.size 0)

theorem iota_toList (n : Nat) : (Cpp.iota n 0).toList = (List.range n).map (fun i : Nat => (i : Int)) := by
  apply List.ext_getElem
  · simp [Cpp.iota]
  · intro i h1 h2
    simp [Cpp.iota]

theorem argSort_perm {T : Type} [LT T] [DecidableLT T] [Inhabited T] (v : Array T) :
    (argSort v).toList.Perm ((List.range v.size).map (fun i : Nat => (i : Int))) := by
  unfold argSort Cpp.stableSortBy
  simp only [List.toList_toArray]
  rw [← iota_toList]
  exact List.mergeSort_perm _ _

theorem argSort_size {T : Type} [LT T] [DecidableLT T] [Inhabited T] (v : Array T) :
    (argSort v).size = v.size := by
  simpa using (argSort_perm v).length_eq

/-- `argSort v` lists `0 .. n-1`, by ascending value and, for equal values, by index. -/
theorem argSort_spec {T : Type} [LinearOrder T] [Inhabited T] (v : Array T) :
    (argSort v).toList.Perm ((List.range v.size).map (fun i : Nat => (i : Int))) ∧
    (argSort v).toList.Pairwise
      (fun a b => v[a.toNat]! < v[b.toNat]! ∨ (v[a.toNat]! = v[b.toNat]! ∧ a < b)) ∧
    (argSort v).size = v.size := by
  refine ⟨argSort_perm v, ?_, argSort_size v⟩
  unfold argSort Cpp.stableSortBy
  simp only [List.toList_toArray]
  rw [iota_toList]
  exact stable_index_sort v v.size

theorem arg_sort_spec {T : Type} [LT T] [DecidableLT T] [Inhabited T] (v : Array T) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.arg_sort v
    ⦃⇓ r c => ⌜r = argSort v ∧ c = t0 + 1 + 3 * v.size + sortCost v.size * (Nat.log2 v.size + 1)⌝⦄ := by
  mvcgen [cp.arg_sort]
  all_goals simp +zetaDelta [size, replicate, argSort, get] at *
  have h1 : (Cpp.iota v.size 0).size = v.size := by simp [Cpp.iota]
  refine ⟨rfl, ?_⟩
  rw [stableSortBy_size, h1]
  omega

theorem argSort_perm_facts {T : Type} [LT T] [DecidableLT T] [Inhabited T] (v : Array T) :
    (∀ j, j < (argSort v).size → 0 ≤ (argSort v)[j]! ∧ (argSort v)[j]! < (argSort v).size) ∧
    (∀ j k, j < (argSort v).size → k < (argSort v).size → (argSort v)[j]! = (argSort v)[k]! → j = k) := by
  have hp := argSort_perm v
  have hs := argSort_size v
  have hnd : (argSort v).toList.Nodup := hp.nodup_iff.mpr
    (List.Pairwise.map _ (fun a b h e => h (by simpa using e)) List.nodup_range)
  refine ⟨fun j hj => ?_, fun j k hj hk e => ?_⟩
  · have hm : (argSort v)[j]! ∈ (argSort v).toList := by
      rw [getElem!_pos _ j hj]; exact Array.getElem_mem_toList hj
    rw [hp.mem_iff] at hm
    simp only [List.mem_map, List.mem_range] at hm
    obtain ⟨i, hi, e⟩ := hm
    rw [← e, hs]; omega
  · rw [getElem!_pos _ j hj, getElem!_pos _ k hk] at e
    exact (List.Nodup.getElem_inj (xs := (argSort v).toList) (i := j) (j := k) (hi := by simpa using hj)
      (hj := by simpa using hk) hnd).mp (by simpa using e)

theorem inv_arg_sort_spec {T : Type} [LT T] [DecidableLT T] [Inhabited T] (v : Array T) (hn : v.size < 2 ^ 31) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.inv_arg_sort v
    ⦃⇓ r c => ⌜r.size = v.size ∧ (∀ j, j < v.size → r[((argSort v)[j]!).toNat]! = j) ∧
      c = t0 + 3 + 6 * v.size + sortCost v.size * (Nat.log2 v.size + 1)⌝⦄ := by
  have hs := argSort_size v
  obtain ⟨hv, hd⟩ := argSort_perm_facts v
  have W1 := fun (Q : PostCond (Array Int) PS) => wp_of_triple (Q := Q) (fun t => arg_sort_spec v t)
  have W2 := fun (Q : PostCond (Array Int) PS) =>
    wp_of_triple (Q := Q) (fun t => inv_perm_spec (argSort v) (by omega) hv hd t)
  mvcgen [cp.inv_arg_sort, W1]
  all_goals simp +zetaDelta at *
  apply (Triple.iff.mp (W2 _ _)) _
  intro r' c' h1 h2 h3
  exact ⟨by omega, fun j hj => h2 j (by omega), by omega⟩

/-- The inverse-permutation loop keeps one index array of the same size as its input. -/
theorem inv_perm_workspace {T : Type} [Cpp.Conv T Int] [Inhabited T]
    (v : Array T) (indices : List Int) :
    (indices.foldl (fun inv i => Cpp.set inv (Cpp.Conv.conv (Cpp.get v i) : Int) i)
      (Cpp.replicate (Cpp.size v) (-1))).size = v.size := by
  have foldSize (indices : List Int) (inv : Array Int) :
      (indices.foldl (fun a i => Cpp.set a (Cpp.Conv.conv (Cpp.get v i) : Int) i) inv).size = inv.size := by
    induction indices generalizing inv with
    | nil => rfl
    | cons i tail ih => simp only [List.foldl_cons, ih, Cpp.size_set]
  rw [foldSize]
  simp [Cpp.replicate, Cpp.size]

/-- An inverse argument sort holds the sorted index array and the inverse under construction. -/
theorem inv_arg_sort_workspace {T : Type} [LT T] [DecidableLT T] [Inhabited T]
    (v : Array T) (indices : List Int) :
    let arg := argSort v
    arg.size + (indices.foldl (fun inv i => Cpp.set inv (Cpp.get arg i) i)
      (Cpp.replicate (Cpp.size arg) (-1))).size = 2 * v.size := by
  intro arg
  have size := inv_perm_workspace arg indices
  simp only [conv_id] at size
  rw [size, show arg.size = v.size from argSort_size v]
  omega

/-- The compression loop keeps at most two input-sized vectors, including its result. -/
theorem compress_workspace {T : Type} [LT T] [DecidableLT T] [DecidableEq T] [Inhabited T] [IntCast T]
    (x : Array T) (offset : Int) (indices : List Int) :
    let unzip := Cpp.unique (Cpp.sort x)
    let upto := indices.foldl
      (fun cmp i => Cpp.set cmp i (Int.cast (Cpp.lowerBound unzip (Cpp.get x i) + offset) : T))
      (Cpp.replicate (Cpp.size x) (default : T))
    unzip.size + upto.size ≤ 2 * x.size := by
  intro unzip upto
  have hs : unzip.size ≤ x.size := (unique_size (Cpp.sort x)).trans (sort_size x).le
  have hfold (xs : List Int) (a : Array T) :
      (xs.foldl
        (fun cmp i => Cpp.set cmp i (Int.cast (Cpp.lowerBound unzip (Cpp.get x i) + offset) : T)) a).size =
        a.size := by
    induction xs generalizing a with
    | nil => rfl
    | cons i tail ih => simp only [List.foldl_cons, ih, Cpp.size_set]
  have hu : upto.size = x.size := by
    dsimp [upto]
    rw [hfold]
    simp [Cpp.replicate, Cpp.size]
  omega

end Proofs.Cpp.SortUtil
