import Mathlib.LinearAlgebra.Matrix.Block

/-! # Row operations on matrices over a field (library/number/gauss.hpp)

Block-triangular determinants (`det_zero_col`, `det_triangular`), the sign of a row swap and the invariance under adding
a multiple of another row; and the solutions of `M x = v` under row swaps, scaling by a nonzero factor and adding a
multiple of another row (`sol_swap`, `sol_scale`, `sol_rowop`). -/

namespace Proofs.GaussMath

open Matrix

variable {F : Type} [Field F] {n : Nat}

/-- Zero below the diagonal in the first `c` columns. -/
def BT (c : Nat) (M : Matrix (Fin n) (Fin n) F) : Prop := ∀ i j : Fin n, j.val < c → j.val < i.val → M i j = 0

/-- The block index: rows/columns below `c` are singletons, the rest one block. -/
def blk (c : Nat) (i : Fin n) : Nat := if i.val < c then i.val else c

theorem bt_block {c : Nat} {M : Matrix (Fin n) (Fin n) F} (h : BT c M) : M.BlockTriangular (blk c) := by
  intro i j hij
  simp only [blk] at hij
  apply h i j <;> split_ifs at hij <;> omega

theorem det_zero_col {c : Nat} (hc : c < n) {M : Matrix (Fin n) (Fin n) F} (h : BT c M)
    (hz : ∀ i : Fin n, c ≤ i.val → M i ⟨c, hc⟩ = 0) : M.det = 0 := by
  rw [(bt_block h).det]
  apply Finset.prod_eq_zero (i := c)
  · exact Finset.mem_image.mpr ⟨⟨c, hc⟩, Finset.mem_univ _, by simp [blk]⟩
  · apply det_eq_zero_of_column_eq_zero ⟨⟨c, hc⟩, by simp [blk]⟩
    intro ⟨i, hi⟩
    simp only [toSquareBlock, submatrix_apply]
    apply hz
    by_cases h' : i.val < c
    · simp only [blk, h', if_true] at hi; show c ≤ i.val; omega
    · show c ≤ i.val; omega

theorem det_triangular {M : Matrix (Fin n) (Fin n) F} (h : BT n M) : M.det = ∏ i, M i i := by
  apply det_of_isUpperTriangular
  intro i j hij
  exact h i j j.isLt hij

theorem det_swap {M : Matrix (Fin n) (Fin n) F} {p c : Fin n} (h : p ≠ c) :
    (M.submatrix (Equiv.swap p c) id).det = -M.det := by
  rw [det_permute, Equiv.Perm.sign_swap h]; simp

theorem det_rowop (M : Matrix (Fin n) (Fin n) F) {r c : Fin n} (h : r ≠ c) (f : F) :
    (M.updateRow r (M r + f • M c)).det = M.det := det_updateRow_add_smul_self M h f

variable {m : Nat}

theorem sol_rowop (M : Matrix (Fin n) (Fin m) F) (v : Fin n → F) {r q : Fin n} (h : r ≠ q) (f : F) (x : Fin m → F) :
    M *ᵥ x = v ↔ (M.updateRow r (M r + f • M q)) *ᵥ x = Function.update v r (v r + f * v q) := by
  constructor
  · intro hx; funext i
    by_cases e : i = r
    · subst e
      simp only [mulVec, updateRow_self, Function.update_self]
      rw [add_dotProduct, smul_dotProduct, smul_eq_mul]
      have h1 := congrFun hx i; have h2 := congrFun hx q
      simp only [mulVec] at h1 h2; rw [h1, h2]
    · simp only [mulVec, updateRow_ne e, Function.update_of_ne e]
      exact congrFun hx i
  · intro hx; funext i
    have hq := congrFun hx q
    simp only [mulVec, updateRow_ne (Ne.symm h), Function.update_of_ne (Ne.symm h)] at hq
    by_cases e : i = r
    · subst e
      have hr := congrFun hx i
      simp only [mulVec, updateRow_self, Function.update_self] at hr
      rw [add_dotProduct, smul_dotProduct, smul_eq_mul, hq] at hr
      simp only [mulVec]; exact add_right_cancel hr
    · have := congrFun hx i
      simp only [mulVec, updateRow_ne e, Function.update_of_ne e] at this
      exact this

theorem sol_scale (M : Matrix (Fin n) (Fin m) F) (v : Fin n → F) (r : Fin n) {s : F} (hs : s ≠ 0) (x : Fin m → F) :
    M *ᵥ x = v ↔ (M.updateRow r (s • M r)) *ᵥ x = Function.update v r (s * v r) := by
  constructor
  · intro hx; funext i
    by_cases e : i = r
    · subst e
      simp only [mulVec, updateRow_self, Function.update_self, smul_dotProduct, smul_eq_mul]
      have := congrFun hx i; simp only [mulVec] at this; rw [this]
    · simp only [mulVec, updateRow_ne e, Function.update_of_ne e]; exact congrFun hx i
  · intro hx; funext i
    have := congrFun hx i
    by_cases e : i = r
    · subst e
      simp only [mulVec, updateRow_self, Function.update_self, smul_dotProduct, smul_eq_mul] at this
      simp only [mulVec]; exact mul_left_cancel₀ hs this
    · simp only [mulVec, updateRow_ne e, Function.update_of_ne e] at this; exact this

theorem sol_swap (M : Matrix (Fin n) (Fin m) F) (v : Fin n → F) (p q : Fin n) (x : Fin m → F) :
    M *ᵥ x = v ↔ (M.submatrix (Equiv.swap p q) id) *ᵥ x = v ∘ (Equiv.swap p q) := by
  constructor
  · intro hx; funext i; simp only [mulVec, submatrix_apply, Function.comp_apply]
    have := congrFun hx (Equiv.swap p q i); simp only [mulVec] at this; rw [← this]; rfl
  · intro hx; funext i
    have := congrFun hx (Equiv.swap p q i)
    simp only [mulVec, submatrix_apply, Function.comp_apply, Equiv.swap_apply_self] at this
    simp only [mulVec]; rw [← this]; rfl

end Proofs.GaussMath
