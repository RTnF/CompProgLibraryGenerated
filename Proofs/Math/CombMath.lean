import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp

/-! # Factorials in a field of characteristic above `N` (library/modint/combination.hpp) -/

namespace Proofs.CombMath

variable {F : Type} [Field F]

theorem fact_ne_zero (N : Nat) (hchar : ∀ k : Nat, 1 ≤ k → k ≤ N → (k : F) ≠ 0) :
    ∀ n ≤ N, ((n.factorial : Nat) : F) ≠ 0 := by
  intro n hn
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, Nat.cast_mul]
    exact mul_ne_zero (hchar (n + 1) (by omega) hn) (ih (by omega))

theorem choose_eq (N : Nat) (hchar : ∀ k : Nat, 1 ≤ k → k ≤ N → (k : F) ≠ 0) {n k : Nat} (hk : k ≤ n) (hn : n ≤ N) :
    ((n.factorial : Nat) : F) * ((k.factorial : Nat) : F)⁻¹ * (((n - k).factorial : Nat) : F)⁻¹ = ((n.choose k : Nat) : F) := by
  have h1 := fact_ne_zero N hchar k (by omega)
  have h2 := fact_ne_zero N hchar (n - k) (by omega)
  have e := Nat.choose_mul_factorial_mul_factorial hk
  have e' : ((n.choose k : Nat) : F) * (k.factorial : F) * ((n - k).factorial : F) = (n.factorial : F) := by
    rw [← Nat.cast_mul, ← Nat.cast_mul, e]
  rw [← e']; field_simp

theorem desc_eq (N : Nat) (hchar : ∀ k : Nat, 1 ≤ k → k ≤ N → (k : F) ≠ 0) {n k : Nat} (hk : k ≤ n) (hn : n ≤ N) :
    ((n.factorial : Nat) : F) * (((n - k).factorial : Nat) : F)⁻¹ = ((n.descFactorial k : Nat) : F) := by
  have h2 := fact_ne_zero N hchar (n - k) (by omega)
  have e := Nat.factorial_mul_descFactorial hk
  have e' : (((n - k).factorial : Nat) : F) * (n.descFactorial k : F) = (n.factorial : F) := by
    rw [← Nat.cast_mul, e]
  rw [← e']; field_simp

end Proofs.CombMath
