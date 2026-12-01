import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! # The number theoretic transform of library/fps/convolution.hpp

`peval p n y = Σ_{i<n} p i * y^i`. A block of length `B` at `base` holds `P mod (X^B - c)` when its polynomial agrees
with `P` at every `y` with `y^B = c` (`Holds`). The forward stages split a block into 2 or 4 blocks (`step2`,
`step4`); the inverse stages combine them, doubling or quadrupling the polynomial (`istep2`, `istep4`). `rev L s` is
the bit reversal of `s` in `L` bits; `rev_succ` describes the twiddle update between consecutive blocks. -/

namespace Proofs.Ntt

open Finset

section
variable {F : Type} [Field F]

def peval (p : ℕ → F) (n : ℕ) (y : F) : F := ∑ i ∈ range n, p i * y ^ i

/-- The block `a[base, base + B)` agrees with `P` on the roots of `y^B = c`. -/
def Holds (a : ℕ → F) (base B : ℕ) (c : F) (P : F → F) : Prop :=
  ∀ y : F, y ^ B = c → peval (fun i => a (base + i)) B y = P y

theorem peval_split (a : ℕ → F) (q : ℕ) (y : F) :
    peval a (q + q) y = peval a q y + y ^ q * peval (fun i => a (q + i)) q y := by
  unfold peval
  rw [sum_range_add, mul_sum]
  congr 1
  apply sum_congr rfl; intro i _; rw [pow_add]; ring

theorem peval_split4 (a : ℕ → F) (q : ℕ) (y : F) :
    peval a (4 * q) y = peval a q y + y ^ q * peval (fun i => a (q + i)) q y +
      (y ^ q) ^ 2 * peval (fun i => a (2 * q + i)) q y + (y ^ q) ^ 3 * peval (fun i => a (3 * q + i)) q y := by
  have h1 : 4 * q = (q + q) + (q + q) := by ring
  rw [h1, peval_split, peval_split, peval_split (fun i => a (q + q + i))]
  simp only [← add_assoc, ← pow_mul]
  have e1 : ∀ i, q + q + i = 2 * q + i := fun i => by ring
  have e2 : ∀ i, q + q + (q + i) = 3 * q + i := fun i => by ring
  simp only [e1, e2, pow_add, two_mul]
  ring

theorem peval_add (a b : ℕ → F) (n : ℕ) (y : F) : peval (fun i => a i + b i) n y = peval a n y + peval b n y := by
  unfold peval; rw [← sum_add_distrib]; apply sum_congr rfl; intro i _; ring

theorem peval_smul (a : ℕ → F) (c : F) (n : ℕ) (y : F) : peval (fun i => c * a i) n y = c * peval a n y := by
  unfold peval; rw [mul_sum]; apply sum_congr rfl; intro i _; ring

theorem peval_congr {a b : ℕ → F} {n : ℕ} (h : ∀ i, i < n → a i = b i) (y : F) : peval a n y = peval b n y := by
  unfold peval; apply sum_congr rfl; intro i hi; rw [h i (mem_range.1 hi)]

/-- Forward radix-2: `(u, v) ↦ (u + d v, u - d v)` splits `X^(2q) - d^2` into `X^q - d` and `X^q + d`. -/
theorem step2 {a a' : ℕ → F} {base q : ℕ} {c d : F} {P : F → F} (hd : d * d = c) (h : Holds a base (q + q) c P)
    (hl : ∀ i, i < q → a' (base + i) = a (base + i) + d * a (base + q + i))
    (hr : ∀ i, i < q → a' (base + q + i) = a (base + i) - d * a (base + q + i)) :
    Holds a' base q d P ∧ Holds a' (base + q) q (-d) P := by
  constructor
  · intro y hy
    have := h y (by rw [show q + q = 2 * q by ring, pow_mul, ← hd]; rw [← pow_mul, mul_comm, pow_mul, hy]; ring)
    rw [← this, peval_split, peval_congr (b := fun i => a (base + i) + d * a (base + q + i)) (fun i hi => hl i hi),
      peval_add, peval_smul, hy]
    congr 2; apply peval_congr; intro i _; ring_nf
  · intro y hy
    have := h y (by rw [show q + q = 2 * q by ring, mul_comm, pow_mul, hy, ← hd]; ring)
    rw [← this, peval_split]
    rw [peval_congr (b := fun i => a (base + i) + (-d) * a (base + q + i)) (fun i hi => by
      rw [show base + q + i = base + q + i from rfl, hr i hi]; ring)]
    rw [peval_add, peval_smul, hy]
    congr 2; apply peval_congr; intro i _; ring_nf

/-- Forward radix-4 with `r^4 = c` and `im^2 = -1`: the children `X^q - e` for `e = r, -r, r im, -r im`. -/
theorem step4 {a a' : ℕ → F} {base q : ℕ} {c r im : F} {P : F → F} (hr4 : r ^ 4 = c) (him : im * im = -1)
    (h : Holds a base (4 * q) c P)
    (h0 : ∀ i, i < q → a' (base + i) = a (base + i) + r ^ 2 * a (base + 2 * q + i) + r * a (base + q + i) +
      r ^ 3 * a (base + 3 * q + i))
    (h1 : ∀ i, i < q → a' (base + q + i) = a (base + i) + r ^ 2 * a (base + 2 * q + i) -
      (r * a (base + q + i) + r ^ 3 * a (base + 3 * q + i)))
    (h2 : ∀ i, i < q → a' (base + 2 * q + i) = a (base + i) - r ^ 2 * a (base + 2 * q + i) +
      (r * a (base + q + i) - r ^ 3 * a (base + 3 * q + i)) * im)
    (h3 : ∀ i, i < q → a' (base + 3 * q + i) = a (base + i) - r ^ 2 * a (base + 2 * q + i) -
      (r * a (base + q + i) - r ^ 3 * a (base + 3 * q + i)) * im) :
    Holds a' base q r P ∧ Holds a' (base + q) q (-r) P ∧ Holds a' (base + 2 * q) q (r * im) P ∧
      Holds a' (base + 3 * q) q (-(r * im)) P := by
  have im4 : im ^ 4 = 1 := by
    have : im ^ 4 = (im * im) * (im * im) := by ring
    rw [this, him]; ring
  have key : ∀ y : F, ∀ e : F, y ^ q = e → e ^ 4 = c → peval (fun i => a (base + i)) (4 * q) y =
      peval (fun i => a (base + i)) q y + e * peval (fun i => a (base + q + i)) q y +
      e ^ 2 * peval (fun i => a (base + 2 * q + i)) q y + e ^ 3 * peval (fun i => a (base + 3 * q + i)) q y := by
    intro y e hy _
    rw [peval_split4, hy]
    simp only [add_assoc]
  have hpow : ∀ y : F, ∀ e : F, y ^ q = e → e ^ 4 = c → y ^ (4 * q) = c := by
    intro y e hy he; rw [mul_comm, pow_mul, hy, he]
  refine ⟨fun y hy => ?_, fun y hy => ?_, fun y hy => ?_, fun y hy => ?_⟩
  · have hc : r ^ 4 = c := hr4
    rw [← h y (hpow y r hy hc), key y r hy hc]
    rw [peval_congr (fun i hi => h0 i hi)]
    simp only [peval_add, peval_smul, peval, ← sum_add_distrib, mul_sum]
    apply sum_congr rfl; intro i _; ring
  · have hc : (-r) ^ 4 = c := by rw [← hr4]; ring
    rw [← h y (hpow y _ hy hc), key y _ hy hc]
    rw [peval_congr (fun i hi => h1 i hi)]
    simp only [peval, ← sum_add_distrib, mul_sum]
    apply sum_congr rfl; intro i _; ring
  · have hc : (r * im) ^ 4 = c := by rw [mul_pow, im4, mul_one, hr4]
    rw [← h y (hpow y _ hy hc), key y _ hy hc]
    rw [peval_congr (fun i hi => h2 i hi)]
    simp only [peval, ← sum_add_distrib, mul_sum]
    apply sum_congr rfl; intro i _
    have : im ^ 2 = -1 := by rw [sq, him]
    have : im ^ 3 = -im := by rw [pow_succ, this]; ring
    ring_nf; rw [‹im ^ 2 = -1›, ‹im ^ 3 = -im›]; ring
  · have hc : (-(r * im)) ^ 4 = c := by rw [neg_pow, mul_pow, im4]; rw [← hr4]; ring
    rw [← h y (hpow y _ hy hc), key y _ hy hc]
    rw [peval_congr (fun i hi => h3 i hi)]
    simp only [peval, ← sum_add_distrib, mul_sum]
    apply sum_congr rfl; intro i _
    have : im ^ 2 = -1 := by rw [sq, him]
    have : im ^ 3 = -im := by rw [pow_succ, this]; ring
    ring_nf; rw [‹im ^ 2 = -1›, ‹im ^ 3 = -im›]; ring

theorem fourth_roots {e r im : F} (him : im * im = -1) (h : e ^ 4 = r ^ 4) :
    e = r ∨ e = -r ∨ e = r * im ∨ e = -(r * im) := by
  have him2 : im ^ 2 = -1 := by rw [sq, him]
  have hf : (e - r) * (e + r) * (e - r * im) * (e + r * im) = 0 := by
    have : (e - r) * (e + r) * (e - r * im) * (e + r * im) = (e ^ 2 - r ^ 2) * (e ^ 2 - r ^ 2 * im ^ 2) := by ring
    rw [this, him2]
    have : (e ^ 2 - r ^ 2) * (e ^ 2 - r ^ 2 * -1) = e ^ 4 - r ^ 4 := by ring
    rw [this, h, sub_self]
  rcases mul_eq_zero.1 hf with h1 | h1
  · rcases mul_eq_zero.1 h1 with h2 | h2
    · rcases mul_eq_zero.1 h2 with h3 | h3
      · left; exact sub_eq_zero.1 h3
      · right; left; exact eq_neg_of_add_eq_zero_left h3
    · right; right; left; exact sub_eq_zero.1 h2
  · right; right; right; exact eq_neg_of_add_eq_zero_left h1

/-- Inverse radix-2: `(l, r) ↦ (l + r, (l - r) d⁻¹)` combines the blocks for `X^q - d` and `X^q + d` into twice the
block for `X^(2q) - d^2`. -/
theorem istep2 {a a' : ℕ → F} {base q : ℕ} {d f : F} {P : F → F} (hd : d ≠ 0)
    (hl : Holds a base q d (fun y => f * P y)) (hr : Holds a (base + q) q (-d) (fun y => f * P y))
    (h0 : ∀ i, i < q → a' (base + i) = a (base + i) + a (base + q + i))
    (h1 : ∀ i, i < q → a' (base + q + i) = (a (base + i) - a (base + q + i)) * d⁻¹) :
    Holds a' base (q + q) (d * d) (fun y => 2 * f * P y) := by
  intro y hy
  have hsq : y ^ q = d ∨ y ^ q = -d := by
    have : (y ^ q) ^ 2 = d ^ 2 := by rw [sq, ← pow_add, hy, sq]
    exact sq_eq_sq_iff_eq_or_eq_neg.1 this
  have hs := peval_split (fun i => a' (base + i)) q y
  try simp only at hs
  rw [hs]
  have e1 : peval (fun i => a' (base + i)) q y =
      peval (fun i => a (base + i)) q y + peval (fun i => a (base + q + i)) q y := by
    rw [← peval_add]; exact peval_congr (fun i hi => h0 i hi) y
  have e2 : peval (fun i => a' (base + (q + i))) q y =
      d⁻¹ * (peval (fun i => a (base + i)) q y - peval (fun i => a (base + q + i)) q y) := by
    rw [peval_congr (b := fun i => d⁻¹ * (a (base + i) - a (base + q + i)))
      (fun i hi => by rw [show base + (q + i) = base + q + i by ring, h1 i hi]; ring), peval_smul]
    congr 1; unfold peval; rw [← sum_sub_distrib]; apply sum_congr rfl; intro i _; ring
  rw [e1, e2]
  rcases hsq with h | h
  · rw [h, hl y h]
    have : peval (fun i => a (base + q + i)) q y = peval (fun i => a (base + q + i)) q y := rfl
    field_simp; ring
  · rw [h, hr y h]; field_simp; ring

/-- Inverse radix-4 (`ir = r⁻¹`, `iim = im⁻¹`): four times the block for `X^(4q) - r^4`. -/
theorem istep4 {a a' : ℕ → F} {base q : ℕ} {r im f : F} {P : F → F} (hr : r ≠ 0) (him : im * im = -1)
    (h0 : Holds a base q r (fun y => f * P y)) (h1 : Holds a (base + q) q (-r) (fun y => f * P y))
    (h2 : Holds a (base + 2 * q) q (r * im) (fun y => f * P y))
    (h3 : Holds a (base + 3 * q) q (-(r * im)) (fun y => f * P y))
    (e0 : ∀ i, i < q → a' (base + i) = a (base + i) + a (base + q + i) + a (base + 2 * q + i) + a (base + 3 * q + i))
    (e1 : ∀ i, i < q → a' (base + q + i) =
      (a (base + i) - a (base + q + i) + (a (base + 2 * q + i) - a (base + 3 * q + i)) * im⁻¹) * r⁻¹)
    (e2 : ∀ i, i < q → a' (base + 2 * q + i) =
      (a (base + i) + a (base + q + i) - a (base + 2 * q + i) - a (base + 3 * q + i)) * r⁻¹ ^ 2)
    (e3 : ∀ i, i < q → a' (base + 3 * q + i) =
      (a (base + i) - a (base + q + i) - (a (base + 2 * q + i) - a (base + 3 * q + i)) * im⁻¹) * r⁻¹ ^ 3) :
    Holds a' base (4 * q) (r ^ 4) (fun y => 4 * f * P y) := by
  intro y hy
  have hiinv : im⁻¹ = -im := inv_eq_of_mul_eq_one_right (by linear_combination -him)
  have him2 : im ^ 2 = -1 := by rw [sq, him]
  have hri : r * r⁻¹ = 1 := mul_inv_cancel₀ hr
  have h4 : (y ^ q) ^ 4 = r ^ 4 := by rw [← pow_mul, mul_comm, hy]
  have hs := peval_split4 (fun i => a' (base + i)) q y
  rw [hs]
  set A0 := peval (fun i => a (base + i)) q y
  set A1 := peval (fun i => a (base + q + i)) q y
  set A2 := peval (fun i => a (base + 2 * q + i)) q y
  set A3 := peval (fun i => a (base + 3 * q + i)) q y
  have c1 : ∀ i, i < q → a' (base + (q + i)) =
      (a (base + i) - a (base + q + i) + (a (base + 2 * q + i) - a (base + 3 * q + i)) * im⁻¹) * r⁻¹ :=
    fun i hi => by rw [show base + (q + i) = base + q + i by ring]; exact e1 i hi
  have c2 : ∀ i, i < q → a' (base + (2 * q + i)) =
      (a (base + i) + a (base + q + i) - a (base + 2 * q + i) - a (base + 3 * q + i)) * r⁻¹ ^ 2 :=
    fun i hi => by rw [show base + (2 * q + i) = base + 2 * q + i by ring]; exact e2 i hi
  have c3 : ∀ i, i < q → a' (base + (3 * q + i)) =
      (a (base + i) - a (base + q + i) - (a (base + 2 * q + i) - a (base + 3 * q + i)) * im⁻¹) * r⁻¹ ^ 3 :=
    fun i hi => by rw [show base + (3 * q + i) = base + 3 * q + i by ring]; exact e3 i hi
  have s0 : peval (fun i => a' (base + i)) q y = A0 + A1 + A2 + A3 := by
    rw [peval_congr (fun i hi => e0 i hi)]; unfold A0 A1 A2 A3 peval
    rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]; apply sum_congr rfl; intro i _; ring
  have s1 : peval (fun i => a' (base + (q + i))) q y = (A0 - A1 + (A2 - A3) * im⁻¹) * r⁻¹ := by
    rw [peval_congr c1]; unfold A0 A1 A2 A3 peval
    simp only [sub_mul, add_mul, sum_mul, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl; intro i _; ring
  have s2 : peval (fun i => a' (base + (2 * q + i))) q y = (A0 + A1 - A2 - A3) * r⁻¹ ^ 2 := by
    rw [peval_congr c2]; unfold A0 A1 A2 A3 peval
    simp only [sub_mul, add_mul, sum_mul, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl; intro i _; ring
  have s3 : peval (fun i => a' (base + (3 * q + i))) q y = (A0 - A1 - (A2 - A3) * im⁻¹) * r⁻¹ ^ 3 := by
    rw [peval_congr c3]; unfold A0 A1 A2 A3 peval
    simp only [sub_mul, add_mul, sum_mul, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl; intro i _; ring
  rw [s0, s1, s2, s3, hiinv]
  show _ = 4 * f * P y
  rcases fourth_roots him h4 with h | h | h | h
  · have hA : A0 = f * P y := h0 y h
    rw [h]
    linear_combination ((A0 - A1 + (A2 - A3) * -im) + (r * r⁻¹ + 1) * (A0 + A1 - A2 - A3) +
      ((r * r⁻¹) ^ 2 + r * r⁻¹ + 1) * (A0 - A1 - (A2 - A3) * -im)) * hri + 4 * hA
  · have hA : A1 = f * P y := h1 y h
    rw [h]
    linear_combination (-(A0 - A1 + (A2 - A3) * -im) + (r * r⁻¹ + 1) * (A0 + A1 - A2 - A3) -
      ((r * r⁻¹) ^ 2 + r * r⁻¹ + 1) * (A0 - A1 - (A2 - A3) * -im)) * hri + 4 * hA
  · have hA : A2 = f * P y := h2 y h
    rw [h]
    linear_combination (im * (A0 - A1 + (A2 - A3) * -im) + im ^ 2 * (r * r⁻¹ + 1) * (A0 + A1 - A2 - A3) +
      im ^ 3 * ((r * r⁻¹) ^ 2 + r * r⁻¹ + 1) * (A0 - A1 - (A2 - A3) * -im)) * hri +
      ((A2 - A3) * (im ^ 2 - 1) + (A0 - A1) * im + (A0 + A1 - 2 * A2)) * him2 + 4 * hA
  · have hA : A3 = f * P y := h3 y h
    rw [h]
    linear_combination (-im * (A0 - A1 + (A2 - A3) * -im) + im ^ 2 * (r * r⁻¹ + 1) * (A0 + A1 - A2 - A3) +
      (-im) ^ 3 * ((r * r⁻¹) ^ 2 + r * r⁻¹ + 1) * (A0 - A1 - (A2 - A3) * -im)) * hri +
      (-(A2 - A3) * (im ^ 2 - 1) - (A0 - A1) * im + (A0 + A1 - 2 * A3)) * him2 + 4 * hA

end

section Conv
variable {F : Type} [Field F]

/-- The linear convolution of the sequences `a` (length `n`) and `b` (length `m`). -/
def conv (a b : ℕ → F) (n m : ℕ) (k : ℕ) : F :=
  ∑ i ∈ range n, if i ≤ k ∧ k - i < m then a i * b (k - i) else 0

theorem reindex_inner (a b : ℕ → F) (m L i : ℕ) (y : F) (hi : i + m ≤ L) :
    ∑ j ∈ range m, a i * y ^ i * (b j * y ^ j) =
      ∑ k ∈ range L, (if i ≤ k ∧ k - i < m then a i * b (k - i) else 0) * y ^ k := by
  rw [← sum_subset (s₁ := (range m).image (fun j => i + j)) (s₂ := range L)]
  · rw [sum_image (fun x _ y _ h => by omega)]
    apply sum_congr rfl
    intro j hj
    have hj' := mem_range.1 hj
    rw [if_pos ⟨by omega, by omega⟩, show i + j - i = j by omega, pow_add]; ring
  · intro x hx
    simp only [mem_image, mem_range] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    exact mem_range.2 (by omega)
  · intro x _ hx
    simp only [mem_image, mem_range, not_exists, not_and] at hx
    split
    · rename_i h; exfalso; exact hx (x - i) h.2 (by omega)
    · simp

theorem peval_mul_conv (a b : ℕ → F) (n m L : ℕ) (hL : n + m ≤ L + 1) (hm : 0 < m) (y : F) :
    peval a n y * peval b m y = peval (conv a b n m) L y := by
  unfold peval conv
  rw [sum_mul_sum]
  calc ∑ i ∈ range n, ∑ j ∈ range m, a i * y ^ i * (b j * y ^ j)
      = ∑ i ∈ range n, ∑ k ∈ range L, (if i ≤ k ∧ k - i < m then a i * b (k - i) else 0) * y ^ k := by
        apply sum_congr rfl; intro i hi
        exact reindex_inner a b m L i y (by have := mem_range.1 hi; omega)
    _ = ∑ k ∈ range L, (∑ i ∈ range n, if i ≤ k ∧ k - i < m then a i * b (k - i) else 0) * y ^ k := by
        rw [sum_comm]; apply sum_congr rfl; intro k _; rw [sum_mul]

/-- A polynomial of degree below `N` vanishing at `N` distinct points is zero. -/
theorem coeffs_zero (u : ℕ → F) (N : ℕ) (w : F) (hw : ∀ i j, i < N → j < N → w ^ i = w ^ j → i = j)
    (h : ∀ k, k < N → peval u N (w ^ k) = 0) : ∀ i, i < N → u i = 0 := by
  classical
  let Q : Polynomial F := ∑ i ∈ range N, Polynomial.C (u i) * Polynomial.X ^ i
  have hQ : ∀ y, Q.eval y = peval u N y := by
    intro y; simp [Q, peval, Polynomial.eval_finset_sum]
  have hdeg : Q.natDegree < N ∨ Q = 0 := by
    by_cases hQ0 : Q = 0
    · exact Or.inr hQ0
    · left
      rcases Nat.eq_zero_or_pos N with hN | hN
      · subst hN; simp [Q] at hQ0
      · have := Polynomial.natDegree_sum_le_of_forall_le (range N) (fun i => Polynomial.C (u i) * Polynomial.X ^ i)
          (n := N - 1) (fun i hi => by
            have := mem_range.1 hi
            exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega))
        exact lt_of_le_of_lt this (by omega)
  have hQz : Q = 0 := by
    rcases hdeg with hd | hd
    · apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' Q ((range N).image (fun k => w ^ k))
      · intro y hy
        obtain ⟨k, hk, rfl⟩ := mem_image.1 hy
        rw [hQ]; exact h k (mem_range.1 hk)
      · rw [card_image_of_injOn (fun i hi j hj hij => hw i j (mem_range.1 hi) (mem_range.1 hj) hij), card_range]
        exact hd
    · exact hd
  intro i hi
  have := congrArg (fun P => Polynomial.coeff P i) hQz
  simp only [Q, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_zero] at this
  rw [sum_eq_single i (fun j _ hj => by simp [Ne.symm hj]) (fun h' => absurd (mem_range.2 hi) h')] at this
  simpa using this

end Conv

/-! ### Bit reversal -/

/-- The bit reversal of `s` in `L` bits. -/
def rev : ℕ → ℕ → ℕ
  | 0, _ => 0
  | L + 1, s => (s % 2) * 2 ^ L + rev L (s / 2)

/-- The number of trailing one bits. -/
def tz1 (s : ℕ) : ℕ := if h : s % 2 = 1 then tz1 (s / 2) + 1 else 0
decreasing_by omega

theorem rev_zero : ∀ L, rev L 0 = 0
  | 0 => rfl
  | L + 1 => by simp [rev, rev_zero L]

theorem rev_lt : ∀ L s, rev L s < 2 ^ L
  | 0, _ => by simp [rev]
  | L + 1, s => by
    simp only [rev, pow_succ]
    have := rev_lt L (s / 2)
    rcases Nat.mod_two_eq_zero_or_one s with h | h <;> rw [h] <;> omega

theorem rev_two_mul (L s : ℕ) : rev (L + 1) (2 * s) = rev L s := by
  simp [rev, Nat.mul_mod_right, Nat.mul_div_cancel_left]

theorem rev_two_mul_add_one (L s : ℕ) : rev (L + 1) (2 * s + 1) = 2 ^ L + rev L s := by
  simp only [rev]
  have h1 : (2 * s + 1) % 2 = 1 := by omega
  have h2 : (2 * s + 1) / 2 = s := by omega
  rw [h1, h2]; ring

/-- Between consecutive blocks: the low `k = tz1 s` bits fall from one to zero and bit `k` rises. -/
theorem rev_succ : ∀ L s, s + 1 < 2 ^ L →
    rev L (s + 1) + ∑ j ∈ range (tz1 s), 2 ^ (L - 1 - j) = rev L s + 2 ^ (L - 1 - tz1 s) ∧ tz1 s < L
  | 0, s, h => by simp at h
  | L + 1, s, h => by
    rcases Nat.mod_two_eq_zero_or_one s with hs | hs
    · have ht : tz1 s = 0 := by unfold tz1; simp [hs]
      rw [ht]
      simp only [rev, range_zero, sum_empty, Nat.add_zero, Nat.sub_zero, Nat.add_sub_cancel]
      have h1 : (s + 1) % 2 = 1 := by omega
      have h2 : (s + 1) / 2 = s / 2 := by omega
      rw [h1, h2, hs]; constructor
      · ring
      · omega
    · have ht : tz1 s = tz1 (s / 2) + 1 := by rw [tz1]; simp [hs]
      have hsplit : s = 2 * (s / 2) + 1 := by omega
      have hlt : s / 2 + 1 < 2 ^ L := by rw [pow_succ] at h; omega
      obtain ⟨ih, ihk⟩ := rev_succ L (s / 2) hlt
      have e1 : rev (L + 1) (s + 1) = rev L (s / 2 + 1) := by
        rw [show s + 1 = 2 * (s / 2 + 1) by omega, rev_two_mul]
      have e2 : rev (L + 1) s = 2 ^ L + rev L (s / 2) := by
        conv_lhs => rw [hsplit]
        exact rev_two_mul_add_one L (s / 2)
      rw [e1, e2, ht, sum_range_succ']
      refine ⟨?_, by omega⟩
      have e3 : ∑ j ∈ range (tz1 (s / 2)), 2 ^ (L + 1 - 1 - (j + 1)) = ∑ j ∈ range (tz1 (s / 2)), 2 ^ (L - 1 - j) := by
        apply sum_congr rfl; intro j _; congr 1; omega
      rw [e3, show L + 1 - 1 - 0 = L by omega, show L + 1 - 1 - (tz1 (s / 2) + 1) = L - 1 - tz1 (s / 2) by omega]
      omega

end Proofs.Ntt
