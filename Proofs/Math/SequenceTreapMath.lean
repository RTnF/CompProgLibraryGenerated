import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The expected time of a treap (the mathematics of `cp::SequenceTreap`)

`recs 0 l` is the number of the elements of `l` that are at least all the elements before. A split or a merge of a treap at
a position visits at most as many nodes as there are such records on the two sides, so `work` bounds an operation.
`expected_work`: for the random order of the priorities (all `N!` permutations are equally likely) the expectation of
`work` is at most `4 (log2 n + 1)`. -/

open scoped BigOperators

namespace Proofs.Math.SequenceTreap

/-! ## The records of a list -/

/-- The number of the elements that are at least `m` and all the elements before. -/
def recs : Nat → List Nat → Nat
  | _, [] => 0
  | m, x :: l => if m ≤ x then 1 + recs x l else recs m l

theorem recs_mono (l : List Nat) : ∀ {m m' : Nat}, m ≤ m' → recs m' l ≤ recs m l := by
  induction l with
  | nil => intro m m' _; exact le_refl _
  | cons x l ih =>
    intro m m' h
    simp only [recs]
    split
    · rw [ite_eq_left (by omega)]
    · split
      · have := ih (show x ≤ m' by omega); omega
      · exact ih h

theorem recs_append (X Y : List Nat) : ∀ m : Nat, recs m (X ++ Y) ≤ recs m X + recs 0 Y := by
  induction X with
  | nil => intro m; simp only [List.nil_append, recs, Nat.zero_add]; exact recs_mono Y (Nat.zero_le m)
  | cons x X ih =>
    intro m
    simp only [List.cons_append, recs]
    split
    · have := ih x; omega
    · exact ih m

theorem recs_max (X Y : List Nat) (p : Nat) (hX : ∀ x ∈ X, x ≤ p) : ∀ m ≤ p, recs m X + 1 ≤ recs m (X ++ p :: Y) := by
  induction X with
  | nil => intro m hm; simp only [List.nil_append, recs, ite_eq_left hm]; omega
  | cons x X ih =>
    intro m hm
    have h1 := hX x List.mem_cons_self
    have h2 := ih (fun y hy => hX y (List.mem_cons_of_mem _ hy))
    simp only [List.cons_append, recs]
    split
    · have := h2 x h1; omega
    · exact h2 m hm

theorem recs_cons (x : Nat) (l : List Nat) : recs 0 (x :: l) ≤ 1 + recs 0 l := by
  simp only [recs, Nat.zero_le, ite_true]
  have := recs_mono l (Nat.zero_le x); omega

/-! ## The expected number of records -/

theorem recs_snoc (l : List Nat) (x : Nat) : ∀ m : Nat, recs m (l ++ [x]) =
    recs m l + if m ≤ x ∧ ∀ y ∈ l, y ≤ x then 1 else 0 := by
  induction l with
  | nil => intro m; simp [recs]
  | cons z l ih =>
    intro m
    simp only [List.cons_append, recs]
    split
    · rename_i h
      rw [ih z, Nat.add_assoc]
      have e : (z ≤ x ∧ ∀ y ∈ l, y ≤ x) ↔ (m ≤ x ∧ ∀ y ∈ z :: l, y ≤ x) := by
        simp only [List.mem_cons, forall_eq_or_imp]
        constructor
        · rintro ⟨a, b⟩; exact ⟨by omega, a, b⟩
        · rintro ⟨_, a, b⟩; exact ⟨a, b⟩
      simp only [e]
    · rename_i h
      rw [ih m]
      have e : (m ≤ x ∧ ∀ y ∈ l, y ≤ x) ↔ (m ≤ x ∧ ∀ y ∈ z :: l, y ≤ x) := by
        simp only [List.mem_cons, forall_eq_or_imp]
        constructor
        · rintro ⟨a, b⟩; exact ⟨a, by omega, b⟩
        · rintro ⟨a, _, b⟩; exact ⟨a, b⟩
      simp only [e]

variable {N : Nat}

/-- The permutations with the greatest priority of `S` at `x`. -/
def tops (S : Finset (Fin N)) (x : Fin N) : Finset (Equiv.Perm (Fin N)) :=
  Finset.univ.filter fun σ => ∀ y ∈ S, σ y ≤ σ x

theorem tops_card (S : Finset (Fin N)) (x y : Fin N) (hx : x ∈ S) (hy : y ∈ S) : (tops S x).card = (tops S y).card := by
  have key : ∀ x y : Fin N, x ∈ S → y ∈ S → (tops S x).card ≤ (tops S y).card := fun x y hx hy => by
    refine Finset.card_le_card_of_injOn (fun σ => (Equiv.swap x y).trans σ) (fun σ hσ => ?_) (fun σ _ τ _ e => ?_)
    · have hσ := (Finset.mem_filter.mp hσ).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun z hz => ?_⟩
      simp only [Equiv.trans_apply, Equiv.swap_apply_right]
      refine hσ _ ?_
      rw [Equiv.swap_apply_def]
      split
      · exact hy
      · split
        · exact hx
        · exact hz
    · ext z
      have := congrArg (fun f : Equiv.Perm (Fin N) => f (Equiv.swap x y z)) e
      exact congrArg Fin.val (by simpa using this)
  exact Nat.le_antisymm (key x y hx hy) (key y x hy hx)

theorem tops_mul (S : Finset (Fin N)) (x : Fin N) (hx : x ∈ S) : S.card * (tops S x).card = Nat.factorial N := by
  have h1 : ∑ y ∈ S, (tops S y).card = Nat.factorial N := by
    rw [← Finset.card_biUnion]
    · have : S.biUnion (tops S) = Finset.univ := by
        refine Finset.eq_univ_iff_forall.mpr fun σ => ?_
        obtain ⟨y, hy, h⟩ := Finset.exists_max_image S (fun z => σ z) ⟨x, hx⟩
        exact Finset.mem_biUnion.mpr ⟨y, hy, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
      rw [this, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    · intro y hy z hz hne
      refine Finset.disjoint_left.mpr fun σ h1 h2 => hne ?_
      have h1 := (Finset.mem_filter.mp h1).2 z hz
      have h2 := (Finset.mem_filter.mp h2).2 y hy
      exact σ.injective (le_antisymm h2 h1)
  rw [← h1, Finset.sum_const_nat fun y hy => tops_card S y x hy hx]

/-- The harmonic number, times `N!`. -/
def harm (N : Nat) : Nat → ℚ
  | 0 => 0
  | m + 1 => harm N m + (Nat.factorial N : ℚ) / (m + 1)

theorem sum_recs (l : List (Fin N)) (h : l.Nodup) :
    ((∑ σ : Equiv.Perm (Fin N), recs 0 (l.map fun x => (σ x).val) : Nat) : ℚ) = harm N l.length := by
  induction l using List.reverseRecOn with
  | nil => simp [recs, harm]
  | append_singleton l x ih =>
    have hl : l.Nodup := h.sublist (List.sublist_append_left l [x])
    have e : ∀ σ : Equiv.Perm (Fin N), recs 0 ((l ++ [x]).map fun x => (σ x).val) =
        recs 0 (l.map fun x => (σ x).val) + if σ ∈ tops (l ++ [x]).toFinset x then 1 else 0 := fun σ => by
      rw [List.map_append, List.map_singleton, recs_snoc]
      congr 2
      simp [tops]
    have hm := tops_mul (l ++ [x]).toFinset x (by simp)
    rw [List.toFinset_card_of_nodup h, List.length_append, List.length_singleton] at hm
    simp only [e]
    rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.card_eq_sum_ones, Nat.cast_add, ih hl,
      List.length_append, List.length_singleton]
    show _ = harm N l.length + (Nat.factorial N : ℚ) / (l.length + 1)
    congr 1
    have hp : ((l.length : ℚ) + 1) ≠ 0 := by positivity
    rw [eq_div_iff hp, ← hm]
    push_cast; ring

theorem harm_mono {a b : Nat} (h : a ≤ b) : harm N a ≤ harm N b := by
  induction h with
  | refl => exact le_refl _
  | @step m _ ih =>
    have : (0 : ℚ) ≤ (Nat.factorial N : ℚ) / ((m : ℚ) + 1) := div_nonneg (Nat.cast_nonneg _) (by have := (Nat.cast_nonneg m : (0 : ℚ) ≤ m); linarith)
    exact ih.trans (le_add_of_nonneg_right this)

theorem harm_double (m k : Nat) (hm : k ≤ m + 1) : harm N (m + k) ≤ harm N m + (Nat.factorial N : ℚ) * k / (m + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := ih (by omega)
    show harm N (m + k) + (Nat.factorial N : ℚ) / ((m + k : Nat) + 1) ≤ _
    have h2 : (Nat.factorial N : ℚ) / ((m + k : Nat) + 1) ≤ (Nat.factorial N : ℚ) / (m + 1) := by
      apply div_le_div_of_nonneg_left
      · positivity
      · positivity
      · push_cast; linarith [(Nat.cast_nonneg k : (0 : ℚ) ≤ k)]
    have h3 : (Nat.factorial N : ℚ) * ((k + 1 : Nat) : ℚ) / (m + 1) = Nat.factorial N * k / (m + 1) + Nat.factorial N / (m + 1) := by
      push_cast; ring
    rw [h3]; linarith

theorem harm_le (m : Nat) : harm N m ≤ Nat.factorial N * (Nat.log2 m + 1) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases h : m < 2
    · have : m = 0 ∨ m = 1 := by omega
      rcases this with rfl | rfl
      · simp [harm]
      · simp [harm, show Nat.log2 1 = 0 from rfl]
    · have h1 := ih (m / 2) (by omega)
      have h2 := harm_double (N := N) (m / 2) (m - m / 2) (by omega)
      rw [Nat.add_sub_cancel' (Nat.div_le_self m 2)] at h2
      have h3 : Nat.log2 m = Nat.log2 (m / 2) + 1 := by rw [Nat.log2_def, ite_eq_left (by omega)]
      rw [h3]
      have h4 : (Nat.factorial N : ℚ) * ((m - m / 2 : Nat) : ℚ) / (((m / 2 : Nat) : ℚ) + 1) ≤ Nat.factorial N := by
        rw [div_le_iff₀ (by positivity)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have : m - m / 2 ≤ m / 2 + 1 := by omega
        exact_mod_cast this
      push_cast
      linarith

/-- The average over the orders of the priorities. -/
theorem expected_recs (l : List (Fin N)) (h : l.Nodup) :
    ((∑ σ : Equiv.Perm (Fin N), recs 0 (l.map fun x => (σ x).val) : Nat) : ℚ) ≤ Nat.factorial N * (Nat.log2 l.length + 1) := by
  rw [sum_recs l h]; exact harm_le _

/-- The cost of an operation at a partition `A ++ M ++ B` of the sequence, for the priorities `p`. -/
def work (p : Nat → Nat) (A M B : List Nat) : Nat :=
  recs 0 (A.reverse.map p) + recs 0 (M.map p) + recs 0 (M.reverse.map p) + recs 0 (B.map p)

/-- The average of the costs over the orders of the priorities (`N!` permutations) is at most `4 (log n + 1)`. -/
theorem expected_work {N : Nat} (A M B : List (Fin N)) (h : (A ++ M ++ B).Nodup) :
    ((∑ σ : Equiv.Perm (Fin N), work (fun j => if h : j < N then (σ ⟨j, h⟩).val else 0)
      (A.map Fin.val) (M.map Fin.val) (B.map Fin.val) : Nat) : ℚ) ≤
      Nat.factorial N * (4 * (Nat.log2 (A ++ M ++ B).length + 1)) := by
  have hm : ∀ (l : List (Fin N)) (σ : Equiv.Perm (Fin N)),
      (l.map Fin.val).map (fun j => if h : j < N then (σ ⟨j, h⟩).val else 0) = l.map fun x => (σ x).val := fun l σ => by
    rw [List.map_map]
    exact List.map_congr_left fun x _ => by simp
  have hAM := List.nodup_append.mp h
  have hA := List.nodup_append.mp hAM.1
  have hb : ∀ l : List (Fin N), l.Nodup → l.length ≤ (A ++ M ++ B).length →
      ((∑ σ : Equiv.Perm (Fin N), recs 0 (l.map fun x => (σ x).val) : Nat) : ℚ) ≤
        Nat.factorial N * (Nat.log2 (A ++ M ++ B).length + 1) := fun l h1 h2 => by
    rw [sum_recs l h1]; exact (harm_mono h2).trans (harm_le _)
  have g1 := hb A.reverse ((List.reverse_perm _).nodup_iff.mpr hA.1) (by simp)
  have g2 := hb M hA.2.1 (by simp; omega)
  have g3 := hb M.reverse ((List.reverse_perm _).nodup_iff.mpr hA.2.1) (by simp; omega)
  have g4 := hb B hAM.2.1 (by simp; omega)
  simp only [work, ← List.map_reverse, hm, Finset.sum_add_distrib, Nat.cast_add]
  linarith

/-- The cost depends only on the order of the priorities. -/
theorem recs_order (p q : Nat → Nat) (l : List Nat) (h : ∀ x ∈ l, ∀ y ∈ l, (p x ≤ p y ↔ q x ≤ q y)) :
    recs 0 (l.map p) = recs 0 (l.map q) := by
  have key : ∀ (l : List Nat) (z : Nat), (∀ x ∈ z :: l, ∀ y ∈ z :: l, (p x ≤ p y ↔ q x ≤ q y)) →
      recs (p z) (l.map p) = recs (q z) (l.map q) := fun l => by
    induction l with
    | nil => intro z _; rfl
    | cons x l ih =>
      intro z hz
      simp only [List.map_cons, recs]
      rw [ih x fun a ha b hb => hz a (by simp at ha ⊢; tauto) b (by simp at hb ⊢; tauto),
        ih z fun a ha b hb => hz a (by simp at ha ⊢; tauto) b (by simp at hb ⊢; tauto)]
      simp only [hz z (by simp) x (by simp)]
  cases l with
  | nil => rfl
  | cons x l => simp only [List.map_cons, recs, Nat.zero_le, ite_true]; rw [key l x h]

theorem work_order (p q : Nat → Nat) (A M B : List Nat)
    (h : ∀ x ∈ A ++ M ++ B, ∀ y ∈ A ++ M ++ B, (p x ≤ p y ↔ q x ≤ q y)) : work p A M B = work q A M B := by
  have g : ∀ l : List Nat, (∀ x ∈ l, x ∈ A ++ M ++ B) → recs 0 (l.map p) = recs 0 (l.map q) := fun l hl =>
    recs_order p q l fun x hx y hy => h x (hl x hx) y (hl y hy)
  unfold work
  rw [g A.reverse (by simp +contextual), g M (by simp +contextual), g M.reverse (by simp +contextual), g B (by simp +contextual)]

end Proofs.Math.SequenceTreap
