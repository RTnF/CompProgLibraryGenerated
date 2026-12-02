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
theorem shorten (W : Nat → Nat → Int) (n : Nat) (hN : NoNeg W n) (R : Nat → Nat → Prop) (b : Nat) (hb : b ≤ n) :
    ∀ (m : Nat) (i j : Nat) (l : List Nat), l.length ≤ m → i < n → j < n → Below b l →
      ∃ l', Below b l' ∧ l'.Nodup ∧ i ∉ l' ∧ j ∉ l' ∧ wt W i l' j ≤ wt W i l j ∧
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
      obtain ⟨l', h1, h2, h3, h4, h5, h6⟩ := shorten W n hN R b hb m i j l2 (by simp at hm; omega) hi hj hl.2.2
      refine ⟨l', h1, h2, h3, h4, ?_, fun hR => h6 ((allE_append R i i j l1 l2).1 hR).2⟩
      rw [wt_append]
      have := hN i l1 hi (below_mono hl.1 hb)
      linarith
    by_cases hjl : j ∈ l
    · obtain ⟨l1, l2, e, -⟩ := split_first hjl
      subst e
      rw [below_append] at hl
      obtain ⟨l', h1, h2, h3, h4, h5, h6⟩ := shorten W n hN R b hb m i j l1 (by simp at hm; omega) hi hj hl.1
      refine ⟨l', h1, h2, h3, h4, ?_, fun hR => h6 ((allE_append R i j j l1 l2).1 hR).1⟩
      rw [wt_append]
      have := hN j l2 hj (below_mono hl.2.2 hb)
      linarith
    by_cases hnd : l.Nodup
    · exact ⟨l, hl, hnd, hil, hjl, le_refl _, id⟩
    · obtain ⟨a, x, b', c, e⟩ := split_dup hnd
      subst e
      have hl' : Below b (a ++ x :: c) := by
        rw [below_append] at hl ⊢
        obtain ⟨h1, hx, h2⟩ := hl
        rw [below_append] at h2
        exact ⟨h1, hx, h2.2.2⟩
      have hxn : x < n := Nat.lt_of_lt_of_le ((below_append).1 hl).2.1 hb
      have hb' : Below n b' := below_mono ((below_append).1 ((below_append).1 hl).2.2).1 hb
      obtain ⟨l', h1, h2, h3, h4, h5, h6⟩ :=
        shorten W n hN R b hb m i j (a ++ x :: c) (by simp at hm ⊢; omega) hi hj hl'
      refine ⟨l', h1, h2, h3, h4, ?_, fun hR => h6 ?_⟩
      · rw [wt_append] at h5 ⊢
        rw [wt_append]
        have := hN x b' hxn hb'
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
  obtain ⟨l', h1, h2, h3, h4, h5, h6⟩ := shorten W n hN (fun p q => W p q < U) n le_rfl l.length i j l le_rfl hi hj hl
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
  obtain ⟨l', h1, h2, h3, h4, h5, h6⟩ := shorten W n hN (fun p q => W p q < U) n le_rfl l.length i j l le_rfl hi hj hl
  have hlen := simple_length n i j l' hi hj hij h1 h2 h3 h4
  have hnot : ¬ allE (fun p q => W p q < U) i l' j := fun h => hnr ⟨l', h1, h⟩
  have hw := wt_ge_of_not_allE W C U hC hU i l' j hnot
  have : C * (l'.length : Int) ≤ C * ((n : Int) - 2) := by
    apply mul_le_mul_of_nonneg_left _ hC0; omega
  rw [hD]; linarith

/-! ## Parents `-1` mark unreachable pairs

`Reach W U b p q`: `q` is reachable from `p` by real edges through intermediate vertices `< b`. During the in-place
loop a parent `-1` at `(p, q)` (`p ≠ q`) means `¬ Reach (lev …) p q` (`MInv`), provided `3 C n < U`. -/

def Reach (W : Nat → Nat → Int) (U : Int) (b p q : Nat) : Prop :=
  ∃ l, Below b l ∧ allE (fun p q => W p q < U) p l q

/-- The assumptions on the weights. -/
structure Bounds (W : Nat → Nat → Int) (n : Nat) (C U : Int) : Prop where
  noNeg : NoNeg W n
  c0 : 0 ≤ C
  le : ∀ p q, W p q < U → W p q ≤ C
  ge : ∀ p q, -C ≤ W p q
  fake : ∀ p q, ¬ W p q < U → U ≤ W p q
  small : 3 * C * n < U

section
variable {W : Nat → Nat → Int} {n : Nat} {C U : Int}

theorem entry_le (hB : Bounds W n C U) {k i j : Nat} (hk : k < n) {D : Nat → Nat → Int} (hV : VInv W n k i j D)
    (p q : Nat) (hp : p < n) (hq : q < n) (hpq : p ≠ q) (b : Nat) (hb : b ≤ lev k i j p q) (hr : Reach W U b p q) :
    D p q ≤ C * (n - 1) := by
  obtain ⟨l, hl, hR⟩ := hr
  have hbl : b ≤ n := le_trans hb (le_trans (lev_le k i j p q) hk)
  obtain ⟨l', h1, h2, h3, h4, h5, h6⟩ := shorten W n hB.noNeg (fun p q => W p q < U) b hbl l.length p q l le_rfl hp hq hl
  have hlen := simple_length n p q l' hp hq hpq (below_mono h1 hbl) h2 h3 h4
  have hw := wt_le_of_allE W C U hB.le p l' q (h6 hR)
  have hD := hV.simple p q hp hq l' (below_mono h1 hb) h2 h3 h4
  have : C * ((l'.length : Int) + 1) ≤ C * ((n : Int) - 1) := by
    apply mul_le_mul_of_nonneg_left _ hB.c0; push_cast; omega
  linarith

theorem entry_ge (hB : Bounds W n C U) {k i j : Nat} (hk : k < n) {D : Nat → Nat → Int} (hV : VInv W n k i j D)
    (p q : Nat) (hp : p < n) (hq : q < n) (hpq : p ≠ q) : -(C * (n - 1)) ≤ D p q := by
  obtain ⟨l, hl, hD⟩ := hV.walk p q hp hq
  have hbl : lev k i j p q ≤ n := le_trans (lev_le k i j p q) hk
  obtain ⟨l', h1, h2, h3, h4, h5, -⟩ := shorten W n hB.noNeg (fun _ _ => True) _ hbl l.length p q l le_rfl hp hq hl
  have hlen := simple_length n p q l' hp hq hpq (below_mono h1 hbl) h2 h3 h4
  have hw := wt_ge_all W C hB.ge p l' q
  have : C * ((l'.length : Int) + 1) ≤ C * ((n : Int) - 1) := by
    apply mul_le_mul_of_nonneg_left _ hB.c0; push_cast; omega
  rw [hD]; linarith

theorem entry_ge_unreach (hB : Bounds W n C U) {k i j : Nat} (hk : k < n) {D : Nat → Nat → Int}
    (hV : VInv W n k i j D) (p q : Nat) (hp : p < n) (hq : q < n) (hpq : p ≠ q)
    (hnr : ¬ Reach W U (lev k i j p q) p q) : U - C * (n - 2) ≤ D p q := by
  obtain ⟨l, hl, hD⟩ := hV.walk p q hp hq
  have hbl : lev k i j p q ≤ n := le_trans (lev_le k i j p q) hk
  obtain ⟨l', h1, h2, h3, h4, h5, h6⟩ :=
    shorten W n hB.noNeg (fun p q => W p q < U) _ hbl l.length p q l le_rfl hp hq hl
  have hlen := simple_length n p q l' hp hq hpq (below_mono h1 hbl) h2 h3 h4
  have hnot : ¬ allE (fun p q => W p q < U) p l' q := fun h => hnr ⟨l', h1, h⟩
  have hw := wt_ge_of_not_allE W C U hB.ge hB.fake p l' q hnot
  have : C * (l'.length : Int) ≤ C * ((n : Int) - 2) := by
    apply mul_le_mul_of_nonneg_left _ hB.c0; omega
  rw [hD]; linarith

theorem diag_nonneg (hB : Bounds W n C U) {k i j : Nat} (hk : k < n) {D : Nat → Nat → Int}
    (hV : VInv W n k i j D) (p : Nat) (hp : p < n) : 0 ≤ D p p := by
  obtain ⟨l, hl, hD⟩ := hV.walk p p hp hp
  rw [hD]; exact hB.noNeg p l hp (below_mono hl (le_trans (lev_le k i j p p) hk))

/-- Splitting a real walk through `< k + 1` at `k`. -/
theorem reach_split (k p q : Nat) (hr : Reach W U (k + 1) p q) :
    Reach W U k p q ∨ (Reach W U k p k ∧ Reach W U k k q) := by
  obtain ⟨l, hl, hR⟩ := hr
  by_cases hkl : k ∈ l
  · right
    obtain ⟨l1, l2, e1, h1⟩ := split_first hkl
    obtain ⟨m1, m2, e2, h2⟩ := split_last hkl
    have hl1 := hl; rw [e1, below_append] at hl1
    have hl2 := hl; rw [e2, below_append] at hl2
    have hR1 := hR; rw [e1, allE_append] at hR1
    have hR2 := hR; rw [e2, allE_append] at hR2
    exact ⟨⟨l1, below_succ hl1.1 h1, hR1.1⟩, ⟨m2, below_succ hl2.2.2 h2, hR2.2⟩⟩
  · left; exact ⟨l, below_succ hl hkl, hR⟩

theorem reach_mono {b c p q : Nat} (h : b ≤ c) (hr : Reach W U b p q) : Reach W U c p q := by
  obtain ⟨l, hl, hR⟩ := hr; exact ⟨l, below_mono hl h, hR⟩

def MInv (W : Nat → Nat → Int) (U : Int) (n k i j : Nat) (P : Nat → Nat → Int) : Prop :=
  ∀ p q, p < n → q < n → p ≠ q → P p q = -1 → ¬ Reach W U (lev k i j p q) p q

theorem mstep (hB : Bounds W n C U) (k i j : Nat) (hk : k < n) (hi : i < n) (hj : j < n) (s : St)
    (hV : VInv W n k i j s.D) (hM : MInv W U n k i j s.P) : MInv W U n k i (j + 1) (step k i j s).P := by
  intro p q hp hq hpq hP
  by_cases e : p = i ∧ q = j
  · obtain ⟨rfl, rfl⟩ := e
    rw [lev_here]
    have hlev : lev k p q p q = k := by unfold lev done; rw [if_neg (by omega)]
    unfold step at hP
    split at hP
    · -- updated: the new parent is the parent of (k, q)
      rename_i hlt
      simp only [upd, and_self, if_true] at hP
      have hkp : k ≠ p := by
        intro e; subst e; have := diag_nonneg hB hk hV k hk; linarith
      have hkq : k ≠ q := by
        intro e; subst e; have := diag_nonneg hB hk hV k hk; linarith
      have hnk := hM k q hk hq hkq hP
      intro hr
      rcases reach_split k p q hr with h | ⟨_, h2⟩
      · have hu := entry_le hB hk hV p q hp hq hpq k (by rw [hlev]) h
        have hl1 := entry_ge hB hk hV p k hp hk (Ne.symm hkp)
        have hl2 := entry_ge_unreach hB hk hV k q hk hq hkq hnk
        have := hB.small; have := hB.c0
        nlinarith
      · exact hnk (reach_mono (k_le_lev k p q k q) h2)
    · -- not updated: the parent stays -1
      rename_i hge
      have hnr := hM p q hp hq hpq hP
      rw [hlev] at hnr
      intro hr
      rcases reach_split k p q hr with h | ⟨h1, h2⟩
      · exact hnr h
      · by_cases hkp : k = p
        · subst hkp; exact hnr h2
        by_cases hkq : k = q
        · subst hkq; exact hnr h1
        have hu1 := entry_le hB hk hV p k hp hk (Ne.symm hkp) k (k_le_lev k p q p k) h1
        have hu2 := entry_le hB hk hV k q hk hq hkq k (k_le_lev k p q k q) h2
        have hl := entry_ge_unreach hB hk hV p q hp hq hpq (by rw [hlev]; exact hnr)
        have := hB.small; have := hB.c0
        push Not at hge
        nlinarith
  · have hP' : s.P p q = -1 := by
      unfold step at hP; split at hP
      · simp only [upd] at hP; rw [if_neg e] at hP; exact hP
      · exact hP
    rw [lev_step k i j p q e]
    exact hM p q hp hq hpq hP'

theorem step_P (k i j : Nat) (s : St) : (rowJ k i (j + 1) s) = step k i j (rowJ k i j s) := rfl

theorem mrow (hB : Bounds W n C U) (k i : Nat) (hk : k < n) (hi : i < n) (s : St) (hV : VInv W n k i 0 s.D)
    (hM : MInv W U n k i 0 s.P) : ∀ j, j ≤ n → MInv W U n k i j (rowJ k i j s).P := by
  intro j
  induction j with
  | zero => intro _; exact hM
  | succ j ih =>
    intro hj
    exact mstep hB k i j hk hi (by omega) _ (vrow W n k i hk hi s hV j (by omega)) (ih (by omega))

theorem mround (hB : Bounds W n C U) (k : Nat) (hk : k < n) (s : St) (hV : VInv W n k 0 0 s.D)
    (hM : MInv W U n k 0 0 s.P) : ∀ i, i ≤ n → MInv W U n k i 0 (roundI n k i s).P := by
  intro i
  induction i with
  | zero => intro _; exact hM
  | succ i ih =>
    intro hi
    simp only [roundI]
    have hm := mrow hB k i hk (by omega) _ (vround W n k hk s hV i (by omega)) (ih (by omega)) n le_rfl
    intro p q hp hq hpq hP
    rw [← lev_row_end k i n p q hq]
    exact hm p q hp hq hpq hP

/-- After all rounds: a parent `-1` at `(p, q)`, `p ≠ q`, means `q` is not reachable from `p` by real edges. -/
theorem parent_unreach (hB : Bounds W n C U) (P : Nat → Nat → Int)
    (hP0 : ∀ p q, p ≠ q → P p q = -1 → ¬ W p q < U) :
    ∀ k, k ≤ n → MInv W U n k 0 0 (fwK n k ⟨W, P⟩).P := by
  intro k
  induction k with
  | zero =>
    intro _ p q _ _ hpq hP hr
    rw [lev_start] at hr
    obtain ⟨l, hl, hR⟩ := hr
    rw [below_zero hl] at hR
    exact hP0 p q hpq hP hR
  | succ k ih =>
    intro hk
    simp only [fwK]
    have hm := mround hB k (by omega) _ (vfw W n P k (by omega)) (ih (by omega)) n le_rfl
    intro p q hp hq hpq hP
    rw [← lev_round_end k n p q hp]
    exact hm p q hp hq hpq hP

end

end Proofs.GraphMatrixMath
