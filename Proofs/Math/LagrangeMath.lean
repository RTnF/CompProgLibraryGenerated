import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FieldSimp

open Finset Polynomial

namespace Proofs.LagrangeMath

variable {F : Type} [Field F]

/-- The Lagrange basis value `prod_{j < n, j != i} (x - j) / (i - j)`. -/
def basis (n i : Nat) (x : F) : F := ∏ j ∈ (range n).erase i, (x - j) / ((i : F) - j)

/-- The Lagrange interpolation value `sum_{i < n} y i * basis n i x`. -/
def lagVal (n : Nat) (y : Nat → F) (x : F) : F := ∑ i ∈ range n, y i * basis n i x

theorem prod_erase_split {M : Type} [CommMonoid M] (g : Nat → M) {n i : Nat} (hi : i < n) :
    ∏ j ∈ (range n).erase i, g j = (∏ j ∈ range i, g j) * ∏ j ∈ range (n - 1 - i), g (i + 1 + j) := by
  classical
  let g' : Nat → M := fun j => if j = i then 1 else g j
  have h1 : ∏ j ∈ (range n).erase i, g j = ∏ j ∈ range n, g' j := by
    rw [← Finset.mul_prod_erase (range n) g' (mem_range.2 hi)]
    simp only [g', if_pos rfl, one_mul]
    exact Finset.prod_congr rfl fun j hj => by rw [if_neg (Finset.ne_of_mem_erase hj)]
  have hn : n = (i + 1) + (n - 1 - i) := by omega
  rw [h1, hn, Finset.prod_range_add, Finset.prod_range_succ]
  have e : n - 1 - i = (i + 1 + (n - 1 - i)) - 1 - i := by omega
  rw [← e]
  simp only [g', if_pos rfl, mul_one]
  congr 1
  · exact Finset.prod_congr rfl fun j hj => by rw [if_neg (by have := mem_range.1 hj; omega)]
  · exact Finset.prod_congr rfl fun j _ => by rw [if_neg (by omega)]

theorem prod_succ_factorial (m : Nat) : ∏ j ∈ range m, ((j : F) + 1) = (m.factorial : F) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.prod_range_succ, ih, Nat.factorial_succ]; push_cast; ring

theorem prod_sub_eq_factorial (i : Nat) : ∏ j ∈ range i, ((i : F) - j) = (i.factorial : F) := by
  rw [← Finset.prod_range_reflect, ← prod_succ_factorial]
  exact Finset.prod_congr rfl fun j hj => by
    have := mem_range.1 hj
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring

theorem prod_neg_succ (m : Nat) : ∏ j ∈ range m, (-((j : F) + 1)) = (-1) ^ m * (m.factorial : F) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.prod_range_succ, ih, Nat.factorial_succ, pow_succ]; push_cast; ring

/-- Prefix products `prod_{j < i} (x - j)`. -/
def preP (x : F) (i : Nat) : F := ∏ j ∈ range i, (x - j)

/-- Suffix products `prod_{i <= j < n} (x - j)`. -/
def sufP (x : F) (n i : Nat) : F := ∏ j ∈ range (n - i), (x - ((i + j : Nat) : F))

theorem sufP_step (x : F) {n i : Nat} (hi : i < n) : sufP x n i = sufP x n (i + 1) * (x - i) := by
  unfold sufP
  have e : n - i = (n - (i + 1)) + 1 := by omega
  rw [e, Finset.prod_range_succ']
  congr 1
  · exact Finset.prod_congr rfl fun j _ => by push_cast; ring

/-- The basis value by the prefix and suffix products and the factorials. -/
theorem basis_eq (x : F) {n i : Nat} (hi : i < n) :
    basis n i x = preP x i * sufP x n (i + 1) * ((i.factorial : F))⁻¹ * (((n - 1 - i).factorial : F))⁻¹ *
      (-1) ^ (n - 1 - i) := by
  unfold basis preP sufP
  rw [prod_erase_split _ hi, Finset.prod_div_distrib, Finset.prod_div_distrib, prod_sub_eq_factorial]
  have e2 : ∏ j ∈ range (n - 1 - i), ((i : F) - ((i + 1 + j : Nat) : F)) = (-1) ^ (n - 1 - i) * ((n - 1 - i).factorial : F) := by
    rw [← prod_neg_succ]; exact Finset.prod_congr rfl fun j _ => by push_cast; ring
  rw [e2, show n - (i + 1) = n - 1 - i by omega]
  have hs : ((-1 : F) ^ (n - 1 - i))⁻¹ = (-1) ^ (n - 1 - i) := by
    rw [← inv_pow, inv_neg, inv_one]
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, hs]; ring

/-- The term added in step `i`, with its sign. -/
theorem step_term (x yi : F) {n i : Nat} (hi : i < n) :
    yi * preP x i * sufP x n (i + 1) * ((i.factorial : F))⁻¹ * (((n - 1 - i).factorial : F))⁻¹ =
      (-1) ^ (n - 1 - i) * (yi * basis n i x) := by
  rw [basis_eq x hi]
  have h2 : ((-1 : F) ^ (n - 1 - i)) * (-1) ^ (n - 1 - i) = 1 := by rw [← pow_add, ← two_mul, pow_mul]; simp
  calc yi * preP x i * sufP x n (i + 1) * ((i.factorial : F))⁻¹ * (((n - 1 - i).factorial : F))⁻¹
      = yi * preP x i * sufP x n (i + 1) * ((i.factorial : F))⁻¹ * (((n - 1 - i).factorial : F))⁻¹ *
          (((-1 : F) ^ (n - 1 - i)) * (-1) ^ (n - 1 - i)) := by rw [h2, mul_one]
    _ = _ := by ring

/-- Distinct nodes: `(k : F) ≠ 0` for `1 ≤ k < n`. -/
def NodesOk (F : Type) [Field F] (n : Nat) : Prop := ∀ k : Nat, 1 ≤ k → k < n → (k : F) ≠ 0

theorem cast_inj_of_nodes {n : Nat} (h : NodesOk F n) {a b : Nat} (ha : a < n) (hb : b < n) (e : (a : F) = b) :
    a = b := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hab | hab
  · exact h (b - a) (by omega) (by omega) (by rw [Nat.cast_sub hab.le, e, sub_self])
  · exact h (a - b) (by omega) (by omega) (by rw [Nat.cast_sub hab.le, e, sub_self])

/-- The Lagrange polynomial. -/
noncomputable def lagPoly (n : Nat) (y : Nat → F) : F[X] :=
  ∑ i ∈ range n, C (y i) * ∏ j ∈ (range n).erase i, (C ((i : F) - j)⁻¹ * (X - C (j : F)))

theorem lagPoly_eval (n : Nat) (y : Nat → F) (x : F) : (lagPoly n y).eval x = lagVal n y x := by
  unfold lagPoly lagVal basis
  simp only [eval_finsetSum, eval_mul, eval_C, eval_prod, eval_sub, eval_X]
  exact Finset.sum_congr rfl fun i _ => by
    congr 1; exact Finset.prod_congr rfl fun j _ => by rw [div_eq_mul_inv, mul_comm]

theorem basis_self {n : Nat} (h : NodesOk F n) {i : Nat} (hi : i < n) : basis n i (i : F) = 1 := by
  unfold basis
  refine Finset.prod_eq_one fun j hj => ?_
  have hj' := mem_range.1 (Finset.mem_of_mem_erase hj)
  have hne : (i : F) - j ≠ 0 := by
    intro e; exact Finset.ne_of_mem_erase hj (cast_inj_of_nodes h hj' hi (sub_eq_zero.1 e).symm)
  exact div_self hne

theorem basis_other {n i k : Nat} (hk : k < n) (hik : i ≠ k) : basis n i (k : F) = 0 := by
  unfold basis
  exact Finset.prod_eq_zero (i := k) (Finset.mem_erase.2 ⟨Ne.symm hik, mem_range.2 hk⟩) (by simp)

theorem lagVal_node {n : Nat} (h : NodesOk F n) (y : Nat → F) {k : Nat} (hk : k < n) :
    lagVal n y (k : F) = y k := by
  unfold lagVal
  rw [Finset.sum_eq_single k (fun i _ hik => by rw [basis_other hk hik, mul_zero])
    (fun hk' => absurd (mem_range.2 hk) hk'), basis_self h hk, mul_one]

theorem lagPoly_natDegree (n : Nat) (y : Nat → F) : (lagPoly n y).natDegree < max n 1 := by
  unfold lagPoly
  refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := n - 1) fun i hi => ?_) (by omega)
  refine (natDegree_C_mul_le _ _).trans ?_
  refine (natDegree_prod_le _ _).trans ?_
  calc ∑ j ∈ (range n).erase i, (C ((i : F) - j)⁻¹ * (X - C (j : F))).natDegree
      ≤ ∑ j ∈ (range n).erase i, (1 : Nat) := Finset.sum_le_sum
        (f := fun j : Nat => (C ((i : F) - j)⁻¹ * (X - C (j : F))).natDegree) (fun j _ =>
        (natDegree_C_mul_le ((i : F) - j)⁻¹ (X - C (j : F))).trans (natDegree_X_sub_C_le (j : F)))
    _ = n - 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hi, card_range]

/-- The Lagrange value is the value of every polynomial of degree `< n` through the points `(i, y i)`. -/
theorem lagVal_eq_eval {n : Nat} (h : NodesOk F n) (y : Nat → F) (f : F[X]) (hf : f.natDegree < n)
    (hy : ∀ i < n, f.eval (i : F) = y i) (x : F) : lagVal n y x = f.eval x := by
  have hn : 0 < n := by omega
  have e : lagPoly n y = f := by
    refine eq_of_natDegree_lt_card_of_eval_eq (ι := Fin n) (f := fun i => ((i : Nat) : F)) _ _
      (fun a b e => Fin.ext (cast_inj_of_nodes h a.2 b.2 e)) (fun i => ?_) ?_
    · rw [lagPoly_eval, lagVal_node h y i.2, hy i i.2]
    · simp only [Fintype.card_fin]
      have := lagPoly_natDegree n y
      omega
  rw [← e, lagPoly_eval]

end Proofs.LagrangeMath
