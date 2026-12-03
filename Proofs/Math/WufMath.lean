import Mathlib.Algebra.Group.Basic

/-! # Potentials under difference constraints (library/union_find/weighted_union_find.hpp)

A constraint `(a, b, w)` asks `pot b - pot a = w`. `Sat f C`: `f` meets every constraint of `C`. `Conn C x y`: `x` and
`y` are joined by constraints. Within a component the differences are determined (`determined`): every two
solutions differ by a constant there.
-/

namespace Proofs.WufMath

variable {T : Type} [AddCommGroup T]

def Sat (f : Nat → T) (C : List (Nat × Nat × T)) : Prop := ∀ c ∈ C, f c.2.1 - f c.1 = c.2.2

inductive Conn (C : List (Nat × Nat × T)) : Nat → Nat → Prop
  | refl (x : Nat) : Conn C x x
  | step {x y z : Nat} : Conn C x y → (∃ w, (y, z, w) ∈ C ∨ (z, y, w) ∈ C) → Conn C x z

theorem Conn.trans {C : List (Nat × Nat × T)} {x y z : Nat} (h1 : Conn C x y) (h2 : Conn C y z) : Conn C x z := by
  induction h2 with
  | refl => exact h1
  | step _ he ih => exact Conn.step ih he

theorem Conn.symm {C : List (Nat × Nat × T)} {x y : Nat} (h : Conn C x y) : Conn C y x := by
  induction h with
  | refl => exact Conn.refl _
  | step _ he ih =>
    obtain ⟨w, hw⟩ := he
    exact Conn.trans (Conn.step (Conn.refl _) ⟨w, hw.symm⟩) ih

/-- Two solutions differ by the same amount at connected vertices. -/
theorem determined {C : List (Nat × Nat × T)} {f g : Nat → T} (hf : Sat f C) (hg : Sat g C) {x y : Nat}
    (h : Conn C x y) : f y - f x = g y - g x := by
  induction h with
  | refl => simp
  | @step y' z _ he ih =>
    obtain ⟨w, hw | hw⟩ := he
    · have a := hf _ hw; have b := hg _ hw
      simp only at a b
      rw [← sub_add_sub_cancel (f z) (f y') (f x), a, ih, ← b, sub_add_sub_cancel]
    · have a := hf _ hw; have b := hg _ hw
      simp only at a b
      rw [← sub_sub_sub_cancel_left (f x) (f z) (f y'), a, ih, ← b, sub_sub_sub_cancel_left]

theorem Conn.mono {C D : List (Nat × Nat × T)} (hCD : ∀ c ∈ C, c ∈ D) {x y : Nat} (h : Conn C x y) : Conn D x y := by
  induction h with
  | refl => exact Conn.refl _
  | step _ he ih =>
    obtain ⟨w, hw⟩ := he
    exact Conn.step ih ⟨w, hw.imp (hCD _) (hCD _)⟩

/-- Adding a constraint `(a, b, w)`: a path crosses it at most once. -/
theorem Conn.snoc_iff {C : List (Nat × Nat × T)} {a b x y : Nat} {w : T} :
    Conn (C ++ [(a, b, w)]) x y ↔ Conn C x y ∨ (Conn C x a ∧ Conn C b y) ∨ (Conn C x b ∧ Conn C a y) := by
  constructor
  · intro h
    induction h with
    | refl => exact Or.inl (Conn.refl _)
    | @step y z _ he ih =>
      obtain ⟨w', hw⟩ := he
      have he' : (∃ w'', (y, z, w'') ∈ C ∨ (z, y, w'') ∈ C) ∨ (y = a ∧ z = b) ∨ (y = b ∧ z = a) := by
        simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq] at hw
        rcases hw with (h | ⟨rfl, rfl, -⟩) | (h | ⟨rfl, rfl, -⟩)
        · exact Or.inl ⟨w', Or.inl h⟩
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · exact Or.inl ⟨w', Or.inr h⟩
        · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      rcases he' with he' | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (Conn.step h he')
        · exact Or.inr (Or.inl ⟨h1, Conn.step h2 he'⟩)
        · exact Or.inr (Or.inr ⟨h1, Conn.step h2 he'⟩)
      · rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr (Or.inl ⟨h, Conn.refl _⟩)
        · exact Or.inr (Or.inl ⟨h1, Conn.refl _⟩)
        · exact Or.inl h1
      · rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr (Or.inr ⟨h, Conn.refl _⟩)
        · exact Or.inl h1
        · exact Or.inr (Or.inr ⟨h1, Conn.refl _⟩)
  · have hm : ∀ {p q}, Conn C p q → Conn (C ++ [(a, b, w)]) p q := fun h => Conn.mono (fun c hc => by simp [hc]) h
    have hab : Conn (C ++ [(a, b, w)]) a b := Conn.step (Conn.refl _) ⟨w, Or.inl (by simp)⟩
    rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact hm h
    · exact Conn.trans (Conn.trans (hm h1) hab) (hm h2)
    · exact Conn.trans (Conn.trans (hm h1) (Conn.symm hab)) (hm h2)

end Proofs.WufMath
