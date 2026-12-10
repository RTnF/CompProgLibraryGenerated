import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # The closest pair of points

`packing`: at most 8 points are near the middle line when the ones on the same side are far from each other. -/

namespace Proofs.Math.ClosestPair

/-- The squared distance of two points. -/
def sq (x y : Nat → Int) (i j : Nat) : Int := (x i - x j) * (x i - x j) + (y i - y j) * (y i - y j)

theorem sq_comm (x y : Nat → Int) (i j : Nat) : sq x y i j = sq x y j i := by unfold sq; ring

theorem sq_x (x y : Nat → Int) (i j : Nat) : (x i - x j) * (x i - x j) ≤ sq x y i j := by
  unfold sq; nlinarith [mul_self_nonneg (y i - y j)]

theorem sq_y (x y : Nat → Int) (i j : Nat) : (y i - y j) * (y i - y j) ≤ sq x y i j := by
  unfold sq; nlinarith [mul_self_nonneg (x i - x j)]

/-- Two numbers in the same half of `[0, √D)` are nearer than `√D / 2`. -/
theorem half {D u v : Int} (hv : 0 ≤ v) (huv : v ≤ u) (hu : u * u < D) (h : 4 * (u * u) < D ↔ 4 * (v * v) < D) :
    4 * ((u - v) * (u - v)) < D := by
  by_cases c : 4 * (u * u) < D
  · nlinarith
  · have c2 : D ≤ 4 * (v * v) := not_lt.mp fun hc => c (h.mpr hc)
    by_contra hc
    have hc3 := not_lt.mp hc
    clear hc
    obtain ⟨w, hw⟩ : ∃ w, w = u - v := ⟨_, rfl⟩
    rw [← hw] at hc3
    have hw0 : 0 ≤ w := by omega
    obtain rfl : u = w + v := by omega
    clear hw
    have hD : 0 < D := by nlinarith
    have h4 : D ≤ 4 * (w * v) := by
      by_contra h5
      have h5 := not_le.mp h5
      have h6 : 0 ≤ 4 * (w * v) := by positivity
      have h7 : (4 * (w * v)) * (4 * (w * v)) < D * D := by nlinarith
      have h8 : D * D ≤ (4 * (w * w)) * (4 * (v * v)) := mul_le_mul hc3 c2 hD.le (by positivity)
      nlinarith
    nlinarith

theorem half' {D u v : Int} (hu0 : 0 ≤ u) (hv0 : 0 ≤ v) (hu : u * u < D) (hv : v * v < D)
    (h : 4 * (u * u) < D ↔ 4 * (v * v) < D) : 4 * ((u - v) * (u - v)) < D := by
  rcases le_total v u with c | c
  · exact half hv0 c hu h
  · have := half hu0 c hv h.symm
    nlinarith

/-- There are not 9 points near the point `(m, y0)`. -/
theorem packing (x y : Nat → Int) (side : Nat → Prop) (m y0 D : Int) (p : Fin 9 → Nat) (hinj : Function.Injective p)
    (hx : ∀ i, (x (p i) - m) * (x (p i) - m) < D) (hl : ∀ i, ¬ side (p i) → x (p i) ≤ m) (hr : ∀ i, side (p i) → m ≤ x (p i))
    (hy0 : ∀ i, y0 ≤ y (p i)) (hy : ∀ i, (y (p i) - y0) * (y (p i) - y0) < D)
    (hd : ∀ i j, p i ≠ p j → (side (p i) ↔ side (p j)) → D ≤ sq x y (p i) (p j)) : False := by
  classical
  let f : Fin 9 → Bool × Bool × Bool := fun i => (decide (side (p i)),
    decide (4 * ((x (p i) - m) * (x (p i) - m)) < D), decide (4 * ((y (p i) - y0) * (y (p i) - y0)) < D))
  obtain ⟨i, j, hij, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  simp only [f, Prod.mk.injEq, decide_eq_decide] at hf
  obtain ⟨f1, f2, f3⟩ := hf
  have h1 := hd i j (fun h => hij (hinj h)) f1
  have h2 : 4 * ((x (p i) - x (p j)) * (x (p i) - x (p j))) < D := by
    by_cases c : side (p i)
    · have := half' (u := x (p i) - m) (v := x (p j) - m) (by have := hr i c; omega) (by have := hr j (f1.mp c); omega)
        (hx i) (hx j) f2
      rwa [show x (p i) - m - (x (p j) - m) = x (p i) - x (p j) by ring] at this
    · have := half' (u := m - x (p i)) (v := m - x (p j)) (D := D) (by have := hl i c; omega)
        (by have := hl j (fun h => c (f1.mpr h)); omega) (by have := hx i; nlinarith) (by have := hx j; nlinarith)
        (by rw [show (m - x (p i)) * (m - x (p i)) = (x (p i) - m) * (x (p i) - m) by ring,
          show (m - x (p j)) * (m - x (p j)) = (x (p j) - m) * (x (p j) - m) by ring]; exact f2)
      rw [show m - x (p i) - (m - x (p j)) = -(x (p i) - x (p j)) by ring, neg_mul_neg] at this
      exact this
  have h3 := half' (u := y (p i) - y0) (v := y (p j) - y0) (by have := hy0 i; omega) (by have := hy0 j; omega) (hy i) (hy j) f3
  rw [show y (p i) - y0 - (y (p j) - y0) = y (p i) - y (p j) by ring] at h3
  have h4 : 0 ≤ D := le_trans (mul_self_nonneg _) (hx i).le
  unfold sq at h1
  linarith

end Proofs.Math.ClosestPair
