import Mathlib.Order.Basic

/-! # Manacher's algorithm (library/string/manacher.hpp)

The sequence `s` of length `n` is read with a gap between neighbours: position `a < m = 2n - 1` is `s (a / 2)` when `a`
is even and a gap when `a` is odd. `E a b`: positions `a` and `b` hold the same symbol (two gaps, or two equal
characters). `P i k`: the positions `i - j`, `i + j` match for every `j < k` (a palindrome of radius `k` around `i`).
`IsRad i k`: `k` is the largest such radius.
-/

namespace Proofs.ManacherMath

variable {T : Type} (s : Nat → T) (m : Nat)

def E (a b : Nat) : Prop := (a % 2 = 1 ∧ b % 2 = 1) ∨ (a % 2 = 0 ∧ b % 2 = 0 ∧ s (a / 2) = s (b / 2))

def P (i k : Nat) : Prop := k ≤ i + 1 ∧ i + k ≤ m ∧ ∀ j < k, E s (i - j) (i + j)

def IsRad (i k : Nat) : Prop := 1 ≤ k ∧ P s m i k ∧ (k = i + 1 ∨ i + k = m ∨ ¬ E s (i - k) (i + k))

variable {s m}

theorem E_refl (a : Nat) : E s a a := by
  unfold E; rcases Nat.mod_two_eq_zero_or_one a with h | h <;> simp [h]

theorem E_symm {a b : Nat} (h : E s a b) : E s b a := by
  unfold E at *; rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · exact Or.inl ⟨h2, h1⟩
  · exact Or.inr ⟨h2, h1, h3.symm⟩

theorem E_trans {a b c : Nat} (h1 : E s a b) (h2 : E s b c) : E s a c := by
  unfold E at *
  rcases h1 with ⟨a1, a2⟩ | ⟨a1, a2, a3⟩ <;> rcases h2 with ⟨b1, b2⟩ | ⟨b1, b2, b3⟩
  · exact Or.inl ⟨a1, b2⟩
  · omega
  · omega
  · exact Or.inr ⟨a1, b2, a3.trans b3⟩

theorem P_one {i : Nat} (hi : i < m) : P s m i 1 :=
  ⟨by omega, by omega, fun j hj => by rw [show j = 0 by omega]; simp [E_refl]⟩

theorem P_succ {i k : Nat} (h : P s m i k) (hk : k ≤ i) (hm : i + k < m) (he : E s (i - k) (i + k)) :
    P s m i (k + 1) := by
  refine ⟨by omega, by omega, fun j hj => ?_⟩
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h' | rfl
  · exact h.2.2 j h'
  · exact he

/-- A maximal radius bounds every radius. -/
theorem rad_max {i k k' : Nat} (hr : IsRad s m i k) (hp : P s m i k') : k' ≤ k := by
  obtain ⟨-, ⟨h1, h2, -⟩, h3⟩ := hr
  obtain ⟨g1, g2, g3⟩ := hp
  by_contra hlt
  rcases h3 with h3 | h3 | h3
  · omega
  · omega
  · exact h3 (g3 k (by omega))

/-- Inside the palindrome around `c` (radius `r - c`), the radius at `i` is at least the mirrored radius at
`j = 2c - i`, capped at the distance to the right end `r`. -/
theorem mirror_init {c r i rj : Nat} (hc : P s m c (r - c)) (hci : c < i) (hir : i < r) (hcr : c < r)
    (hj : IsRad s m (2 * c - i) rj) : P s m i (min rj (r - i)) := by
  obtain ⟨c1, c2, c3⟩ := hc
  obtain ⟨-, ⟨j1, j2, j3⟩, -⟩ := hj
  -- the palindrome around `c` reflects `x` to `2c - x`
  have refl : ∀ x, 2 * c + 1 ≤ x + r → x < r → E s x (2 * c - x) := by
    intro x h1 h2
    rcases Nat.lt_or_ge x c with hx | hx
    · have := c3 (c - x) (by omega)
      rw [show c - (c - x) = x by omega, show c + (c - x) = 2 * c - x by omega] at this
      exact this
    · have := c3 (x - c) (by omega)
      rw [show c - (x - c) = 2 * c - x by omega, show c + (x - c) = x by omega] at this
      exact E_symm this
  refine ⟨by omega, by omega, fun t ht => ?_⟩
  have ht1 : t < rj := Nat.lt_of_lt_of_le ht (Nat.min_le_left _ _)
  have ht2 : t < r - i := Nat.lt_of_lt_of_le ht (Nat.min_le_right _ _)
  have e1 := refl (i - t) (by omega) (by omega)
  have e2 := j3 t ht1
  have e3 := refl (i + t) (by omega) (by omega)
  rw [show 2 * c - (i - t) = 2 * c - i + t by omega] at e1
  rw [show 2 * c - (i + t) = 2 * c - i - t by omega] at e3
  exact E_trans e1 (E_trans (E_symm e2) (E_symm e3))

/-- If the mirrored radius stops before `r`, the radius at `i` is exactly it. -/
theorem mirror_exact {c r i rj : Nat} (hc : P s m c (r - c)) (hci : c < i) (hir : i < r) (hcr : c < r)
    (hj : IsRad s m (2 * c - i) rj) (hlt : rj < r - i) : IsRad s m i rj := by
  have hp := mirror_init hc hci hir hcr hj
  rw [Nat.min_eq_left (by omega)] at hp
  obtain ⟨c1, c2, c3⟩ := hc
  obtain ⟨hj1, ⟨j1, j2, j3⟩, j4⟩ := hj
  refine ⟨hj1, hp, Or.inr (Or.inr fun he => ?_)⟩
  have refl : ∀ x, 2 * c + 1 ≤ x + r → x < r → E s x (2 * c - x) := by
    intro x h1 h2
    rcases Nat.lt_or_ge x c with hx | hx
    · have := c3 (c - x) (by omega)
      rw [show c - (c - x) = x by omega, show c + (c - x) = 2 * c - x by omega] at this
      exact this
    · have := c3 (x - c) (by omega)
      rw [show c - (x - c) = 2 * c - x by omega, show c + (x - c) = x by omega] at this
      exact E_symm this
  have e1 := refl (i - rj) (by omega) (by omega)
  have e3 := refl (i + rj) (by omega) (by omega)
  rw [show 2 * c - (i - rj) = 2 * c - i + rj by omega] at e1
  rw [show 2 * c - (i + rj) = 2 * c - i - rj by omega] at e3
  -- the mirrored positions match, contradicting the maximality at `j`
  have : E s (2 * c - i - rj) (2 * c - i + rj) := E_trans (E_symm e3) (E_trans (E_symm he) e1)
  rcases j4 with h | h | h
  · omega
  · omega
  · exact h this

/-- `s[lo .. lo + len)` is a palindrome inside `s[0 .. n)`. -/
def PalAt (s : Nat → T) (n lo len : Nat) : Prop := lo + len ≤ n ∧ ∀ a < len, s (lo + a) = s (lo + len - 1 - a)

theorem E_even {a b : Nat} (ha : a % 2 = 0) (hb : b % 2 = 0) : E s a b ↔ s (a / 2) = s (b / 2) := by
  unfold E; constructor
  · rintro (⟨h1, -⟩ | ⟨-, -, h⟩); omega; exact h
  · intro h; exact Or.inr ⟨ha, hb, h⟩

theorem E_odd {a b : Nat} (ha : a % 2 = 1) (hb : b % 2 = 1) : E s a b := Or.inl ⟨ha, hb⟩

/-- A palindrome of `s` centered at position `i` of the gapped sequence is a radius of the same length. -/
theorem pal_iff {n lo len i : Nat} (hn : 1 ≤ n) (hc : 2 * lo + len = i + 1) (hi : i < 2 * n - 1) :
    PalAt s n lo len ↔ P s (2 * n - 1) i len := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨by omega, by omega, fun j hj => ?_⟩
    rcases Nat.mod_two_eq_zero_or_one (i - j) with he | ho
    · have he' : (i + j) % 2 = 0 := by omega
      rw [E_even he he']
      have := h2 ((i - j) / 2 - lo) (by omega)
      rw [show lo + ((i - j) / 2 - lo) = (i - j) / 2 by omega,
        show lo + len - 1 - ((i - j) / 2 - lo) = (i + j) / 2 by omega] at this
      exact this
    · exact E_odd ho (by omega)
  · rintro ⟨h1, h2, h3⟩
    refine ⟨by omega, fun a ha => ?_⟩
    rcases Nat.lt_or_ge (2 * (lo + a)) i with hlt | hge
    · have := h3 (i - 2 * (lo + a)) (by omega)
      rw [show i - (i - 2 * (lo + a)) = 2 * (lo + a) by omega,
        show i + (i - 2 * (lo + a)) = 2 * (lo + len - 1 - a) by omega] at this
      rw [E_even (by omega) (by omega)] at this
      simpa using this
    · have := h3 (2 * (lo + a) - i) (by omega)
      rw [show i - (2 * (lo + a) - i) = 2 * (lo + len - 1 - a) by omega,
        show i + (2 * (lo + a) - i) = 2 * (lo + a) by omega] at this
      rw [E_even (by omega) (by omega)] at this
      simpa using this.symm

theorem P_mono {i k k' : Nat} (h : P s m i k) (hk : k' ≤ k) : P s m i k' :=
  ⟨by have := h.1; omega, by have := h.2.1; omega, fun j hj => h.2.2 j (by omega)⟩

/-- The answer at center `i` from the maximal radius `R`: the longest palindrome length of the right parity. -/
theorem answer {n i R : Nat} (hn : 1 ≤ n) (hi : i < 2 * n - 1) (hR : IsRad s (2 * n - 1) i R) :
    let L := if i % 2 = 0 then (R - 1) / 2 * 2 + 1 else R / 2 * 2
    2 * ((i + 1 - L) / 2) + L = i + 1 ∧ PalAt s n ((i + 1 - L) / 2) L ∧
      ∀ lo len, 2 * lo + len = i + 1 → PalAt s n lo len → len ≤ L := by
  intro L
  have hR1 := hR.1
  have hRP := hR.2.1
  have hRi := hRP.1
  have hL : L ≤ R ∧ L ≤ i + 1 ∧ L % 2 = (i + 1) % 2 ∧ R ≤ L + 1 := by
    simp only [L]; split <;> omega
  have hc : 2 * ((i + 1 - L) / 2) + L = i + 1 := by omega
  refine ⟨hc, (pal_iff hn hc hi).mpr (P_mono hRP hL.1), fun lo len hlen hp => ?_⟩
  have := rad_max hR ((pal_iff hn hlen hi).mp hp)
  omega

end Proofs.ManacherMath
