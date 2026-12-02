import Proofs.Math.GraphMatrixMath
import Mathlib.Data.List.Nodup

/-! # Reachability and the `UNREACHABLE` entries of Warshall–Floyd

An edge `p → q` is *real* when its weight is below `U` (the `UNREACHABLE` value); the other entries are at least `U`.
With real edge weights in `[-C, C]`, no negative closed walk, and `C n < U / 2`:

* `reach_le`: if `j` is reachable from `i ≠ j` by real edges, the entry is at most `C (n - 1)`;
* `unreach_ge`: otherwise the entry is at least `U - C (n - 2)`.

So the replacement of the entries above `U / 2` by `U` marks exactly the unreachable pairs. The key step removes the
closed sub-walks of a walk (`shorten`): the weight does not grow (no negative closed walk) and the edges of the result
are edges of the walk. -/

namespace Proofs.GraphMatrixMath

/-- Every edge of the walk `i → l₀ → … → j` satisfies `R`. -/
def allE (R : Nat → Nat → Prop) : Nat → List Nat → Nat → Prop
  | i, [], j => R i j
  | i, v :: l, j => R i v ∧ allE R v l j

theorem allE_append (R : Nat → Nat → Prop) (i k j : Nat) (l1 l2 : List Nat) :
    allE R i (l1 ++ k :: l2) j ↔ allE R i l1 k ∧ allE R k l2 j := by
  induction l1 generalizing i with
  | nil => simp [allE]
  | cons v l ih => simp only [List.cons_append, allE, ih, and_assoc]

/-- Removing closed sub-walks: a walk with distinct intermediate vertices, different from both ends, whose weight is
at most the original one and whose edges are among the original edges (for every edge property `R`). -/
theorem shorten (W : Nat → Nat → Int) (n : Nat) (hN : NoNeg W n) (R : Nat → Nat → Prop) :
    ∀ (m : Nat) (i j : Nat) (l : List Nat), l.length ≤ m → i < n → j < n → Below n l →
      ∃ l', Below n l' ∧ l'.Nodup ∧ i ∉ l' ∧ j ∉ l' ∧ wt W i l' j ≤ wt W i l j ∧
        (allE R i l j → allE R i l' j)
  | 0, i, j, l, hm, hi, hj, hl => by
    have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    exact ⟨[], hl, List.nodup_nil, by simp, by simp, le_refl _, id⟩
  | m + 1, i, j, l, hm, hi, hj, hl => by
    by_cases hil : i ∈ l
    · obtain ⟨l1, l2, e, -⟩ := split_last hil
      subst e
      rw [below_append] at hl
      obtain ⟨l', h1, h2, h3, h4, h5, h6⟩ := shorten W n hN R m i j l2 (by simp at hm; omega) hi hj hl.2.2
      refine ⟨l', h1, h2, h3, h4, ?_, fun hR => h6 ((allE_append R i i j l1 l2).1 hR).2⟩
      rw [wt_append]
      have := hN i l1 hi hl.1
      linarith
    by_cases hjl : j ∈ l
    · obtain ⟨l1, l2, e, -⟩ := split_first hjl
      subst e
      rw [below_append] at hl
      obtain ⟨l', h1, h2, h3, h4, h5, h6⟩ := shorten W n hN R m i j l1 (by simp at hm; omega) hi hj hl.1
      refine ⟨l', h1, h2, h3, h4, ?_, fun hR => h6 ((allE_append R i j j l1 l2).1 hR).1⟩
      rw [wt_append]
      have := hN j l2 hj hl.2.2
      linarith
    by_cases hnd : l.Nodup
    · exact ⟨l, hl, hnd, hil, hjl, le_refl _, id⟩
    · obtain ⟨a, x, b, c, e⟩ := split_dup hnd
      subst e
      have hl' : Below n (a ++ x :: c) := by
        rw [below_append] at hl ⊢
        obtain ⟨h1, hx, h2⟩ := hl
        rw [below_append] at h2
        exact ⟨h1, hx, h2.2.2⟩
      have hxn : x < n := ((below_append).1 hl).2.1
      have hb : Below n b := ((below_append).1 ((below_append).1 hl).2.2).1
      obtain ⟨l', h1, h2, h3, h4, h5, h6⟩ :=
        shorten W n hN R m i j (a ++ x :: c) (by simp at hm ⊢; omega) hi hj hl'
      refine ⟨l', h1, h2, h3, h4, ?_, fun hR => h6 ?_⟩
      · rw [wt_append] at h5 ⊢
        rw [show b ++ x :: c = b ++ x :: c from rfl, wt_append]
        have := hN x b hxn hb
        linarith
      · rw [allE_append] at hR ⊢
        rw [allE_append] at hR
        exact ⟨hR.1, hR.2.2⟩

/-- A walk with distinct intermediate vertices `< n`, different from its two different ends, has at most `n - 2`
intermediate vertices. -/
theorem simple_length (n i j : Nat) (l : List Nat) (hi : i < n) (hj : j < n) (hij : i ≠ j) (hl : Below n l)
    (hnd : l.Nodup) (hil : i ∉ l) (hjl : j ∉ l) : l.length + 2 ≤ n := by
  have hnd' : (i :: j :: l).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, not_or]; exact ⟨⟨hij, hil⟩, hjl, hnd⟩
  have hsub : i :: j :: l ⊆ List.range n := by
    intro x hx
    simp only [List.mem_cons] at hx
    rw [List.mem_range]
    rcases hx with rfl | rfl | hx
    · exact hi
    · exact hj
    · exact hl x hx
  have := List.Nodup.length_le_of_subset hnd' hsub
  simpa using this

theorem wt_le_of_allE (W : Nat → Nat → Int) (C : Int) (U : Int) (hC : ∀ p q, W p q < U → W p q ≤ C) :
    ∀ (i : Nat) (l : List Nat) (j : Nat), allE (fun p q => W p q < U) i l j → wt W i l j ≤ C * (l.length + 1)
  | i, [], j, h => by simp only [wt, List.length_nil]; have := hC i j h; norm_num; linarith
  | i, v :: l, j, h => by
    simp only [wt, List.length_cons]
    have := hC i v h.1
    have := wt_le_of_allE W C U hC v l j h.2
    push_cast; linarith

theorem wt_ge_all (W : Nat → Nat → Int) (C : Int) (hC : ∀ p q, -C ≤ W p q) :
    ∀ (i : Nat) (l : List Nat) (j : Nat), -(C * (l.length + 1)) ≤ wt W i l j
  | i, [], j => by simp only [wt, List.length_nil]; have := hC i j; norm_num; linarith
  | i, v :: l, j => by
    simp only [wt, List.length_cons]
    have := hC i v
    have := wt_ge_all W C hC v l j
    push_cast; linarith

theorem wt_ge_of_not_allE (W : Nat → Nat → Int) (C : Int) (U : Int) (hC : ∀ p q, -C ≤ W p q)
    (hU : ∀ p q, ¬ W p q < U → U ≤ W p q) :
    ∀ (i : Nat) (l : List Nat) (j : Nat), ¬ allE (fun p q => W p q < U) i l j → U - C * l.length ≤ wt W i l j
  | i, [], j, h => by simp only [wt, List.length_nil, allE] at h ⊢; have := hU i j h; push_cast; linarith
  | i, v :: l, j, h => by
    simp only [wt, List.length_cons, allE, not_and_or] at h ⊢
    push_cast
    rcases h with h | h
    · have := hU i v h
      have := wt_ge_all W C hC v l j
      linarith
    · have := hC i v
      have := wt_ge_of_not_allE W C U hC hU v l j h
      linarith

/-- Reachable by real edges: the Warshall–Floyd entry is at most `C (n - 1)`. -/
theorem reach_le (W : Nat → Nat → Int) (n : Nat) (P : Nat → Nat → Int) (hN : NoNeg W n) (C U : Int)
    (hC : ∀ p q, W p q < U → W p q ≤ C) (hC0 : 0 ≤ C) (i j : Nat) (hi : i < n) (hj : j < n) (hij : i ≠ j)
    (hr : ∃ l, Below n l ∧ allE (fun p q => W p q < U) i l j) :
    (fwK n n ⟨W, P⟩).D i j ≤ C * (n - 1) := by
  obtain ⟨l, hl, hR⟩ := hr
  obtain ⟨l', h1, h2, h3, h4, h5, h6⟩ := shorten W n hN (fun p q => W p q < U) l.length i j l le_rfl hi hj hl
  have hlen := simple_length n i j l' hi hj hij h1 h2 h3 h4
  have hw := wt_le_of_allE W C U hC i l' j (h6 hR)
  have hfw := fw_le_simple W n P i j hi hj l' h1 h2 h3 h4
  have : C * ((l'.length : Int) + 1) ≤ C * ((n : Int) - 1) := by
    apply mul_le_mul_of_nonneg_left _ hC0; push_cast; omega
  linarith

/-- Not reachable by real edges: the Warshall–Floyd entry is at least `U - C (n - 2)`. -/
theorem unreach_ge (W : Nat → Nat → Int) (n : Nat) (P : Nat → Nat → Int) (hN : NoNeg W n) (C U : Int)
    (hC : ∀ p q, -C ≤ W p q) (hU : ∀ p q, ¬ W p q < U → U ≤ W p q) (hC0 : 0 ≤ C) (i j : Nat) (hi : i < n)
    (hj : j < n) (hij : i ≠ j) (hnr : ¬ ∃ l, Below n l ∧ allE (fun p q => W p q < U) i l j) :
    U - C * (n - 2) ≤ (fwK n n ⟨W, P⟩).D i j := by
  obtain ⟨l, hl, hD⟩ := fw_walk W n P i j hi hj
  obtain ⟨l', h1, h2, h3, h4, h5, h6⟩ := shorten W n hN (fun p q => W p q < U) l.length i j l le_rfl hi hj hl
  have hlen := simple_length n i j l' hi hj hij h1 h2 h3 h4
  have hnot : ¬ allE (fun p q => W p q < U) i l' j := fun h => hnr ⟨l', h1, h⟩
  have hw := wt_ge_of_not_allE W C U hC hU i l' j hnot
  have : C * (l'.length : Int) ≤ C * ((n : Int) - 2) := by
    apply mul_le_mul_of_nonneg_left _ hC0; omega
  rw [hD]; linarith

end Proofs.GraphMatrixMath
