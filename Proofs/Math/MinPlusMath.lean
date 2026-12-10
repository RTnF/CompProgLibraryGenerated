import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # The min-plus convolution of a convex sequence

`mv a b k j` is the value of the row `k` and the column `j`, and `Opt` says that a column has the least value of its
row. The least columns are monotone (`opt_up`, `opt_down`), so the row `k` can be searched between the columns of two
other rows (`opt_between`). -/

namespace Proofs.Math.MinPlus

/-- `a[0], ..., a[n-1]` is convex. -/
def Convex (n : Nat) (a : Nat → Int) : Prop := ∀ i, i + 2 < n → a (i + 1) - a i ≤ a (i + 2) - a (i + 1)

/-- The column `j` is in the row `k`. -/
def Col (n m k j : Nat) : Prop := j ≤ k ∧ k < j + n ∧ j < m

/-- The value of the row `k` at the column `j`. -/
def mv (a b : Nat → Int) (k j : Nat) : Int := a (k - j) + b j

/-- `j` has the least value of the row `k`. -/
def Opt (n m : Nat) (a b : Nat → Int) (k j : Nat) : Prop := Col n m k j ∧ ∀ j', Col n m k j' → mv a b k j ≤ mv a b k j'

variable {n m : Nat} {a b : Nat → Int}

theorem slope (h : Convex n a) (d i : Nat) (hi : i + d + 1 < n) : a (i + 1) - a i ≤ a (i + d + 1) - a (i + d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 := ih (by omega)
    have h2 := h (i + d) (by omega)
    rw [show i + (d + 1) + 1 = i + d + 2 by omega, show i + (d + 1) = i + d + 1 by omega]
    omega

theorem chord (h : Convex n a) (d p e : Nat) (hn : p + e + d < n) : a (p + d) - a p ≤ a (p + e + d) - a (p + e) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 := ih (by omega)
    have h2 := slope h e (p + d) (by omega)
    rw [show p + d + e + 1 = p + e + (d + 1) by omega, show p + d + e = p + e + d by omega] at h2
    rw [show p + (d + 1) = p + d + 1 by omega]
    omega

/-- The matrix is Monge. -/
theorem monge (h : Convex n a) {k k' j j' : Nat} (hk : k ≤ k') (hj : j ≤ j') (hj' : j' ≤ k) (hn : k' < j + n) :
    mv a b k j + mv a b k' j' ≤ mv a b k j' + mv a b k' j := by
  have := chord h (k' - k) (k - j') (j' - j) (by omega)
  unfold mv
  rw [show k - j' + (k' - k) = k' - j' by omega, show k - j' + (j' - j) + (k' - k) = k' - j by omega,
    show k - j' + (j' - j) = k - j by omega] at this
  omega

/-- The columns before the least one of an upper row are not better. -/
theorem opt_up (h : Convex n a) {k k' j j' : Nat} (ho : Opt n m a b k j) (hk : k ≤ k') (hj : j' < j) (hc : Col n m k' j') :
    Col n m k' j ∧ mv a b k' j ≤ mv a b k' j' := by
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := ho
  obtain ⟨c1, c2, c3⟩ := hc
  refine ⟨⟨by omega, by omega, h3⟩, ?_⟩
  have := h4 j' ⟨by omega, by omega, c3⟩
  have := monge (b := b) h hk hj.le h1 c2
  omega

/-- The columns after the least one of a lower row are not better. -/
theorem opt_down (h : Convex n a) {k k' j j' : Nat} (ho : Opt n m a b k j) (hk : k' ≤ k) (hj : j < j') (hc : Col n m k' j') :
    Col n m k' j ∧ mv a b k' j ≤ mv a b k' j' := by
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := ho
  obtain ⟨c1, c2, c3⟩ := hc
  refine ⟨⟨by omega, by omega, h3⟩, ?_⟩
  have := h4 j' ⟨by omega, by omega, c3⟩
  have := monge (b := b) h hk hj.le c1 h2
  omega

/-- The least value of the row `k` is in the columns `lo, ..., hi`. -/
def Lo (n m : Nat) (a b : Nat → Int) (k lo : Nat) : Prop :=
  lo ≤ k ∧ lo < m ∧ ∀ j, Col n m k j → j < lo → Col n m k lo ∧ mv a b k lo ≤ mv a b k j
def Hi (n m : Nat) (a b : Nat → Int) (k hi : Nat) : Prop :=
  k + 1 ≤ hi + n ∧ hi < m ∧ ∀ j, Col n m k j → hi < j → Col n m k hi ∧ mv a b k hi ≤ mv a b k j

theorem opt_between {k lo hi j : Nat} (hl : Lo n m a b k lo) (hh : Hi n m a b k hi) (hlh : lo ≤ hi)
    (hj : max lo (k + 1 - n) ≤ j ∧ j ≤ min hi k)
    (ho : ∀ j', max lo (k + 1 - n) ≤ j' → j' ≤ min hi k → mv a b k j ≤ mv a b k j') : Opt n m a b k j := by
  obtain ⟨l1, l2, l3⟩ := hl
  obtain ⟨h1, h2, h3⟩ := hh
  refine ⟨⟨by omega, by omega, by omega⟩, fun j' hc => ?_⟩
  by_cases c1 : j' < lo
  · obtain ⟨⟨e1, e2, e3⟩, e4⟩ := l3 j' hc c1
    exact le_trans (ho lo (by omega) (by omega)) e4
  · by_cases c2 : hi < j'
    · obtain ⟨⟨e1, e2, e3⟩, e4⟩ := h3 j' hc c2
      exact le_trans (ho hi (by omega) (by omega)) e4
    · obtain ⟨e1, e2, e3⟩ := hc
      exact ho j' (by omega) (by omega)

theorem lo_zero (k : Nat) (hm : 1 ≤ m) : Lo n m a b k 0 := ⟨by omega, hm, fun j _ h => absurd h (by omega)⟩

theorem hi_last {k : Nat} (hm : 1 ≤ m) (hk : k + 1 < n + m) : Hi n m a b k (m - 1) :=
  ⟨by omega, by omega, fun j hc h => absurd hc.2.2 (by omega)⟩

theorem lo_opt (h : Convex n a) {k k' j : Nat} (ho : Opt n m a b k j) (hk : k ≤ k') : Lo n m a b k' j :=
  ⟨le_trans ho.1.1 hk, ho.1.2.2, fun _ hc hj => opt_up h ho hk hj hc⟩

theorem hi_opt (h : Convex n a) {k k' j : Nat} (ho : Opt n m a b k j) (hk : k' ≤ k) : Hi n m a b k' j :=
  ⟨by have := ho.1.2.1; omega, ho.1.2.2, fun _ hc hj => opt_down h ho hk hj hc⟩

end Proofs.Math.MinPlus
