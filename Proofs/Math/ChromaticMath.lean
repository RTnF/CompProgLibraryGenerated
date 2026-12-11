import Proofs.Math.BitwiseMath
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Colorings of graphs by sets of vertices (the mathematics of `cp::chromatic_number`)

The vertices are natural numbers, `E u v` says that `u` and `v` are the ends of an edge, and a set of vertices is a
bitmask. `Colr E c S`: the vertices of `S` can be colored by `c` colors. `colr_add`: `S` can be colored by `a + b`
colors exactly when it is the union of a set colored by `a` colors and a set colored by `b` colors. `ind_step`: the
independent sets (one color), by the greatest vertex. -/

namespace Proofs.Math.Chromatic

/-- The vertices of the set `S` can be colored by `c` colors, adjacent ones differently. -/
def Colr (E : Nat → Nat → Prop) (c S : Nat) : Prop :=
  ∃ f : Nat → Nat, (∀ v, S.testBit v = true → f v < c) ∧
    ∀ u v, E u v → S.testBit u = true → S.testBit v = true → f u ≠ f v

variable {E : Nat → Nat → Prop}

theorem exists_bits (p : Nat → Bool) (k : Nat) : ∃ U : Nat, ∀ j, U.testBit j = (decide (j < k) && p j) := by
  induction k with
  | zero => exact ⟨0, fun j => by simp [Nat.zero_testBit]⟩
  | succ k ih =>
    obtain ⟨U, h⟩ := ih
    cases hp : p k with
    | false =>
      refine ⟨U, fun j => ?_⟩
      rw [h]
      by_cases e : j = k
      · subst e; simp [hp]
      · rw [show decide (j < k + 1) = decide (j < k) from decide_eq_decide.mpr (by omega)]
    | true =>
      refine ⟨U ||| 2 ^ k, fun j => ?_⟩
      rw [Nat.testBit_or, h, Nat.testBit_two_pow]
      by_cases e : j = k
      · subst e; simp [hp]
      · rw [show decide (j < k + 1) = decide (j < k) from decide_eq_decide.mpr (by omega)]
        simp [show ¬ k = j by omega]

theorem lt_pow_self (S : Nat) : S < 2 ^ S := Nat.lt_two_pow_self

theorem bit_lt {S v : Nat} (h : S.testBit v = true) : v < S := by
  by_contra hc
  have := BitwiseMath.testBit_high (lt_pow_self S) (by omega : S ≤ v)
  rw [this] at h; cases h

theorem exists_sub (p : Nat → Bool) (S : Nat) : ∃ U : Nat, ∀ j, U.testBit j = (S.testBit j && p j) := by
  obtain ⟨U, h⟩ := exists_bits (fun j => S.testBit j && p j) S
  refine ⟨U, fun j => ?_⟩
  rw [h]
  cases hS : S.testBit j with
  | false => simp
  | true => simp [bit_lt hS]

theorem colr_add (a b S : Nat) :
    Colr E (a + b) S ↔ ∃ U V, Colr E a U ∧ Colr E b V ∧ U ||| V = S := by
  constructor
  · rintro ⟨f, h1, h2⟩
    obtain ⟨U, hU⟩ := exists_sub (fun j => decide (f j < a)) S
    obtain ⟨V, hV⟩ := exists_sub (fun j => decide (a ≤ f j)) S
    have hU : ∀ j, U.testBit j = true ↔ S.testBit j = true ∧ f j < a := fun j => by rw [hU j]; simp
    have hV : ∀ j, V.testBit j = true ↔ S.testBit j = true ∧ a ≤ f j := fun j => by rw [hV j]; simp
    refine ⟨U, V, ⟨f, fun v hv => ((hU v).mp hv).2, fun u v e hu hv =>
      h2 u v e ((hU u).mp hu).1 ((hU v).mp hv).1⟩, ⟨fun v => f v - a, fun v hv => ?_, fun u v e hu hv => ?_⟩, ?_⟩
    · have := h1 v ((hV v).mp hv).1
      have := ((hV v).mp hv).2
      show f v - a < b
      omega
    · have := h2 u v e ((hV u).mp hu).1 ((hV v).mp hv).1
      have := ((hV u).mp hu).2
      have := ((hV v).mp hv).2
      show f u - a ≠ f v - a
      omega
    · apply Nat.eq_of_testBit_eq
      intro j
      rw [Nat.testBit_or, Bool.eq_iff_iff, Bool.or_eq_true, hU, hV]
      constructor
      · rintro (h | h) <;> exact h.1
      · intro h
        rcases Nat.lt_or_ge (f j) a with c | c
        · exact Or.inl ⟨h, c⟩
        · exact Or.inr ⟨h, c⟩
  · rintro ⟨U, V, ⟨f, f1, f2⟩, ⟨g, g1, g2⟩, rfl⟩
    simp only [Colr, Nat.testBit_or, Bool.or_eq_true]
    refine ⟨fun v => if U.testBit v = true then f v else a + g v, fun v hv => ?_, fun u v e hu hv => ?_⟩
    · show (if U.testBit v = true then f v else a + g v) < a + b
      split
      · rename_i h; have := f1 v h; omega
      · rename_i h; have := g1 v (hv.resolve_left h); omega
    · show (if U.testBit u = true then f u else a + g u) ≠ if U.testBit v = true then f v else a + g v
      split <;> split
      · rename_i hx hy; exact f2 u v e hx hy
      · rename_i hx hy; have := f1 u hx; omega
      · rename_i hx hy; have := f1 v hy; omega
      · rename_i hx hy
        have := g2 u v e (hu.resolve_left hx) (hv.resolve_left hy)
        omega

theorem colr_zero (S : Nat) : Colr E 0 S ↔ S = 0 := by
  constructor
  · rintro ⟨f, h, -⟩
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.zero_testBit]
    by_contra hc
    exact absurd (h j (by simpa using hc)) (Nat.not_lt_zero _)
  · rintro rfl
    exact ⟨id, fun v h => by simp at h, fun u v _ h => by simp at h⟩

theorem colr_empty (c : Nat) : Colr E c 0 := ⟨id, fun v h => by simp at h, fun u v _ h => by simp at h⟩

theorem colr_mono {a b S : Nat} (h : a ≤ b) : Colr E a S → Colr E b S := fun ⟨f, f1, f2⟩ =>
  ⟨f, fun v hv => lt_of_lt_of_le (f1 v hv) h, f2⟩

theorem colr_full (n c : Nat) : Colr E c (2 ^ n - 1) ↔
    ∃ f : Nat → Nat, (∀ v < n, f v < c) ∧ ∀ u v, E u v → u < n → v < n → f u ≠ f v := by
  simp only [Colr, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]

/-- The independent sets with the greatest vertex `v`. -/
theorem ind_step {v s A : Nat} (hs : s < 2 ^ v) (hE : ¬ E v v)
    (hA : ∀ u, A.testBit u = true ↔ E u v ∨ E v u) :
    Colr E 1 (2 ^ v + s) ↔ A &&& s = 0 ∧ Colr E 1 s := by
  have hb : ∀ u, (2 ^ v + s).testBit u = true ↔ u = v ∨ s.testBit u = true := fun u => by
    rw [show 2 ^ v + s = 2 ^ v ||| s by have := Nat.two_pow_add_eq_or_of_lt hs 1; rwa [Nat.mul_one] at this, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq, @eq_comm _ v u]
  have hz : A &&& s = 0 ↔ ∀ u, s.testBit u = true → ¬ (E u v ∨ E v u) := by
    constructor
    · intro h u hu hc
      have := congrArg (fun x => Nat.testBit x u) h
      simp [hu, (hA u).mpr hc] at this
    · intro h
      apply Nat.eq_of_testBit_eq
      intro u
      rw [Nat.testBit_and, Nat.zero_testBit]
      cases hu : s.testBit u with
      | false => simp
      | true =>
        cases c : A.testBit u with
        | false => rfl
        | true => exact absurd ((hA u).mp c) (h u hu)
  rw [hz]
  constructor
  · rintro ⟨f, f1, f2⟩
    refine ⟨fun u hu hc => ?_, f, fun u hu => f1 u ((hb u).mpr (Or.inr hu)), fun u w e hu hw =>
      f2 u w e ((hb u).mpr (Or.inr hu)) ((hb w).mpr (Or.inr hw))⟩
    have h1 := f1 u ((hb u).mpr (Or.inr hu))
    have h2 := f1 v ((hb v).mpr (Or.inl rfl))
    rcases hc with c | c
    · exact f2 u v c ((hb u).mpr (Or.inr hu)) ((hb v).mpr (Or.inl rfl)) (by omega)
    · exact f2 v u c ((hb v).mpr (Or.inl rfl)) ((hb u).mpr (Or.inr hu)) (by omega)
  · rintro ⟨h, f, f1, f2⟩
    refine ⟨fun _ => 0, fun _ _ => Nat.one_pos, fun u w e hu hw => ?_⟩
    exfalso
    rcases (hb u).mp hu with c | c <;> rcases (hb w).mp hw with d | d
    · subst c; subst d; exact hE e
    · subst c; exact h w d (Or.inr e)
    · subst d; exact h u c (Or.inl e)
    · have := f1 u c; have := f1 w d
      exact f2 u w e c d (by omega)

theorem colr_big {n c : Nat} (h : n ≤ c) (hE : ∀ v, ¬ E v v) : Colr E c (2 ^ n - 1) := by
  rw [colr_full]
  refine ⟨id, fun v hv => lt_of_lt_of_le hv h, fun u v e _ _ c => ?_⟩
  simp only [id] at c
  subst c; exact hE _ e

/-- The sum of the convolution is positive exactly when there is a pair. -/
theorem conv_pos {N : Nat} {f g : Nat → Int} {P Q : Nat → Prop} (hf : ∀ U < N, (P U → f U = 1) ∧ (¬ P U → f U = 0))
    (hg : ∀ U < N, (Q U → g U = 1) ∧ (¬ Q U → g U = 0)) (S : Nat) :
    BitwiseMath.conv N (· ||| ·) f g S ≠ 0 ↔ ∃ U V, U < N ∧ V < N ∧ P U ∧ Q V ∧ U ||| V = S := by
  have f0 : ∀ U < N, 0 ≤ f U := fun U hU => by
    by_cases c : P U
    · rw [(hf U hU).1 c]; omega
    · rw [(hf U hU).2 c]
  have g0 : ∀ U < N, 0 ≤ g U := fun U hU => by
    by_cases c : Q U
    · rw [(hg U hU).1 c]; omega
    · rw [(hg U hU).2 c]
  have t0 : ∀ U < N, ∀ V < N, 0 ≤ (if U ||| V = S then f U * g V else 0) := fun U hU V hV => by
    split
    · exact Int.mul_nonneg (f0 U hU) (g0 V hV)
    · exact le_refl _
  unfold BitwiseMath.conv
  rw [Ne, Finset.sum_eq_zero_iff_of_nonneg fun U hU => Finset.sum_nonneg fun V hV =>
    t0 U (Finset.mem_range.mp hU) V (Finset.mem_range.mp hV)]
  constructor
  · intro h
    by_contra hc
    refine h fun U hU => Finset.sum_eq_zero fun V hV => ?_
    have hU := Finset.mem_range.mp hU
    have hV := Finset.mem_range.mp hV
    split
    · rename_i e
      by_cases p : P U
      · by_cases q : Q V
        · exact absurd ⟨U, V, hU, hV, p, q, e⟩ hc
        · rw [(hg V hV).2 q, mul_zero]
      · rw [(hf U hU).2 p, zero_mul]
    · rfl
  · rintro ⟨U, V, hU, hV, p, q, e⟩ h
    have h1 := h U (Finset.mem_range.mpr hU)
    rw [Finset.sum_eq_zero_iff_of_nonneg fun V hV => t0 U hU V (Finset.mem_range.mp hV)] at h1
    have h2 := h1 V (Finset.mem_range.mpr hV)
    simp [e, (hf U hU).1 p, (hg V hV).1 q] at h2

theorem or_sub_lt {k U V S : Nat} (hS : S < 2 ^ k) (h : U ||| V = S) : U < 2 ^ k ∧ V < 2 ^ k := by
  constructor
  · have : U ≤ U ||| V := Nat.left_le_or
    omega
  · have : V ≤ U ||| V := Nat.right_le_or
    omega

/-- The number of the doublings. -/
theorem le_log {n t : Nat} (h : t = 0 ∨ 2 ^ (t - 1) < n) : t ≤ Nat.log2 n + 1 := by
  rcases h with h | h
  · omega
  · have : t - 1 ≤ Nat.log2 n := by
      have hp := Nat.two_pow_pos (t - 1)
      exact (Nat.le_log2 (by omega)).mpr (by omega)
    omega

end Proofs.Math.Chromatic
