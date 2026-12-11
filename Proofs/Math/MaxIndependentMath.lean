import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Maximum independent sets by branching (the mathematics of `cp::max_independent_set`)

`Opt R X T`: `T` is a maximum independent set of the graph `R` induced by `X`. `opt_low`: if a vertex `v` has at most
one neighbor, then `v` and a maximum independent set of the rest without its neighbors. `opt_branch`: the greater one of
those with `v` and without `v`. `calls k` bounds the number of the calls for `k` vertices (`calls_low`, `calls_two`,
`calls_three`), and `calls_le`: it is at most `3 * 1.381 ^ k`. -/

namespace Proofs.Math.MaxIndependent

/-! ## The number of the calls -/

def calls : Nat → Nat
  | 0 => 1
  | k + 1 => 1 + calls k + if 3 ≤ k then calls (k - 3) else 0

theorem calls_succ (k : Nat) : calls (k + 4) = 1 + calls (k + 3) + calls k := by
  rw [calls, ite_eq_left (by omega), Nat.add_sub_cancel]

theorem calls_le_succ (k : Nat) : calls k + 1 ≤ calls (k + 1) := by rw [calls]; omega

theorem calls_mono {a b : Nat} (h : a ≤ b) : calls a ≤ calls b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact ih.trans (Nat.le_of_succ_le (calls_le_succ _))

theorem calls_pos (k : Nat) : 1 ≤ calls k := by
  have := calls_mono (Nat.zero_le k)
  rwa [calls] at this

theorem calls_three {k : Nat} (h : 4 ≤ k) : 1 + calls (k - 1) + calls (k - 4) ≤ calls k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 4 := ⟨k - 4, by omega⟩
  rw [calls_succ]; simp

theorem calls_two {k : Nat} (h : 3 ≤ k) : 2 + 2 * calls (k - 3) ≤ calls k := by
  rcases Nat.lt_or_ge k 7 with c | c
  · have : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> simp [calls]
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 7 := ⟨k - 7, by omega⟩
    have h1 := calls_succ (j + 3)
    have h2 := calls_succ (j + 2)
    have h3 := calls_succ (j + 1)
    have h4 := calls_succ j
    have h5 := calls_mono (show j ≤ j + 1 by omega)
    rw [show j + 7 - 3 = j + 4 by omega]
    simp only [Nat.add_assoc, Nat.reduceAdd] at h1 h2 h3 h4
    omega

/-- At most `3 * 1.381 ^ k` calls. -/
theorem calls_le (k : Nat) : (calls k + 1) * 1000 ^ k ≤ 3 * 1381 ^ k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.lt_or_ge k 4 with c | c
    · have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> simp [calls]
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 4 := ⟨k - 4, by omega⟩
      have h1 := ih (j + 3) (by omega)
      have h2 := ih j (by omega)
      rw [calls_succ]
      simp only [pow_add] at *
      generalize (1000 : Nat) ^ j = x at *
      generalize (1381 : Nat) ^ j = y at *
      generalize calls (j + 3) = a at *
      generalize calls j = b at *
      norm_num at *
      nlinarith

/-! ## Maximum independent sets -/

open Classical Finset

variable {R : Nat → Nat → Prop}

/-- The neighbors of `v` in `X`. -/
noncomputable def nb (R : Nat → Nat → Prop) (X : Finset Nat) (v : Nat) : Finset Nat := X.filter fun u => R v u

def Ind (R : Nat → Nat → Prop) (T : Finset Nat) : Prop := ∀ u ∈ T, ∀ v ∈ T, ¬ R u v

/-- `T` is a maximum independent set in `X`. -/
def Opt (R : Nat → Nat → Prop) (X T : Finset Nat) : Prop :=
  T ⊆ X ∧ Ind R T ∧ ∀ T' ⊆ X, Ind R T' → T'.card ≤ T.card

theorem Ind.mono {S T : Finset Nat} (h : Ind R T) (hs : S ⊆ T) : Ind R S := fun u hu v hv => h u (hs hu) v (hs hv)

theorem mem_nb {X : Finset Nat} {u v : Nat} : u ∈ nb R X v ↔ u ∈ X ∧ R v u := by simp [nb]

theorem opt_empty : Opt R ∅ ∅ := ⟨Finset.Subset.refl _, fun u hu => by simp at hu, fun T' h _ => Finset.card_le_card h⟩

theorem notMem {X T : Finset Nat} {v : Nat} (h : T ⊆ X.erase v \ nb R X v) : v ∉ T := fun hv => by
  have := h hv; simp at this

/-- `v` can be added to an independent set of the rest without its neighbors. -/
theorem ind_insert (hi : ∀ u, ¬ R u u) (hs : ∀ u w, R u w → R w u) {X T : Finset Nat} {v : Nat}
    (h : T ⊆ X.erase v \ nb R X v) (hT : Ind R T) : Ind R (insert v T) := by
  have hn : ∀ u ∈ T, ¬ R v u := fun u hu hr => by
    have := h hu
    rw [mem_sdiff, mem_erase, mem_nb] at this
    exact this.2 ⟨this.1.2, hr⟩
  intro u hu w hw
  rcases mem_insert.mp hu with e | hu <;> rcases mem_insert.mp hw with d | hw
  · rw [e, d]; exact hi _
  · rw [e]; exact hn w hw
  · rw [d]; exact fun hr => hn u hu (hs _ _ hr)
  · exact hT u hu w hw

theorem ins_sub {X T : Finset Nat} {v : Nat} (hv : v ∈ X) (h : T ⊆ X.erase v \ nb R X v) : insert v T ⊆ X := by
  intro u hu
  rcases mem_insert.mp hu with rfl | hu
  · exact hv
  · exact (mem_erase.mp (mem_sdiff.mp (h hu)).1).2

/-- The independent sets with `v`. -/
theorem card_with {X T T' : Finset Nat} {v : Nat} (h : Opt R (X.erase v \ nb R X v) T) (h' : T' ⊆ X) (hT : Ind R T')
    (hv : v ∈ T') : T'.card ≤ (insert v T).card := by
  rw [card_insert_of_notMem (notMem h.1)]
  have := h.2.2 (T'.erase v) (fun u hu => by
    obtain ⟨h1, h2⟩ := mem_erase.mp hu
    rw [mem_sdiff, mem_erase, mem_nb]
    exact ⟨⟨h1, h' h2⟩, fun c => hT v hv u h2 c.2⟩) (hT.mono (erase_subset _ _))
  have := card_erase_add_one hv
  omega

theorem opt_low (hi : ∀ u, ¬ R u u) (hs : ∀ u w, R u w → R w u) {X T : Finset Nat} {v : Nat} (hv : v ∈ X)
    (h : Opt R (X.erase v \ nb R X v) T) (hd : (nb R X v).card ≤ 1) : Opt R X (insert v T) := by
  refine ⟨ins_sub hv h.1, ind_insert hi hs h.1 h.2.1, fun T' h' hT => ?_⟩
  by_cases c : v ∈ T'
  · exact card_with h h' hT c
  · rw [card_insert_of_notMem (notMem h.1)]
    have h1 := h.2.2 (T' \ nb R X v) (fun u hu => by
      obtain ⟨h1, h2⟩ := mem_sdiff.mp hu
      rw [mem_sdiff, mem_erase]
      exact ⟨⟨fun e => c (e ▸ h1), h' h1⟩, h2⟩) (hT.mono sdiff_subset)
    have h2 : T'.card ≤ (T' \ nb R X v).card + (nb R X v).card :=
      (card_le_card (fun u hu => by
        rw [mem_union, mem_sdiff]
        by_cases d : u ∈ nb R X v
        · exact Or.inr d
        · exact Or.inl ⟨hu, d⟩)).trans (card_union_le _ _)
    omega

theorem opt_branch (hi : ∀ u, ¬ R u u) (hs : ∀ u w, R u w → R w u) {X T U : Finset Nat} {v : Nat} (hv : v ∈ X)
    (h : Opt R (X.erase v \ nb R X v) T) (hU : Opt R (X.erase v) U) :
    (U.card ≤ (insert v T).card → Opt R X (insert v T)) ∧ ((insert v T).card ≤ U.card → Opt R X U) := by
  have key : ∀ T' ⊆ X, Ind R T' → T'.card ≤ (insert v T).card ∨ T'.card ≤ U.card := fun T' h' hT => by
    by_cases c : v ∈ T'
    · exact Or.inl (card_with h h' hT c)
    · exact Or.inr (hU.2.2 T' (fun u hu => mem_erase.mpr ⟨fun e => c (e ▸ hu), h' hu⟩) hT)
  refine ⟨fun hc => ⟨ins_sub hv h.1, ind_insert hi hs h.1 h.2.1, fun T' h' hT => ?_⟩,
    fun hc => ⟨hU.1.trans (erase_subset _ _), hU.2.1, fun T' h' hT => ?_⟩⟩ <;>
  · have := key T' h' hT; omega

theorem card_rest (hi : ∀ u, ¬ R u u) {X : Finset Nat} {v : Nat} (hv : v ∈ X) :
    (X.erase v \ nb R X v).card + (nb R X v).card + 1 = X.card := by
  have hsub : nb R X v ⊆ X.erase v := fun u hu => by
    rw [mem_nb] at hu
    exact mem_erase.mpr ⟨fun e => hi v (e ▸ hu.2), hu.1⟩
  have h1 := card_sdiff_add_card_eq_card hsub
  have h2 := card_erase_add_one hv
  omega

/-- Every vertex has a neighbor, and some vertex has only one. -/
def Low (R : Nat → Nat → Prop) (X : Finset Nat) : Prop :=
  (∀ u ∈ X, 1 ≤ (nb R X u).card) ∧ ∃ u ∈ X, (nb R X u).card ≤ 1

/-- Without one vertex of disjoint cycles. -/
theorem low_erase (hi : ∀ u, ¬ R u u) (hs : ∀ u w, R u w → R w u) {X : Finset Nat} {v : Nat} (hv : v ∈ X)
    (h : ∀ u ∈ X, (nb R X u).card = 2) : Low R (X.erase v) := by
  have he : ∀ u, nb R (X.erase v) u = (nb R X u).erase v := fun u => by
    ext w
    rw [mem_nb, mem_erase, mem_erase, mem_nb, and_assoc]
  constructor
  · intro u hu
    rw [he]
    have h1 := h u (mem_erase.mp hu).2
    have h2 := pred_card_le_card_erase (s := nb R X u) (a := v)
    omega
  · have h1 := h v hv
    obtain ⟨u, hu⟩ : (nb R X v).Nonempty := card_pos.mp (by omega)
    rw [mem_nb] at hu
    refine ⟨u, mem_erase.mpr ⟨fun e => hi v (e ▸ hu.2), hu.1⟩, ?_⟩
    rw [he, card_erase_of_mem (mem_nb.mpr ⟨hv, hs _ _ hu.2⟩), h u hu.1]

end Proofs.Math.MaxIndependent
