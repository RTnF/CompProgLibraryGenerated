import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.Sqrt

/-! # Mo's order (library/array/mo_order.hpp)

The sort key of a query `(l, r)` with block width `w`: `(l / w) (n + 1) + (r or n − r by the parity of l / w)`. Along a
list ordered by the key, one step moves at most `w + (w + n) Δblock + Δkey` (`step_le`); summing (`cost_le`) and
bounding the blocks by `n / w ≤ 2 ⌊√q⌋` gives `q + 8 (n + 1)(⌊√q⌋ + 1)` (`mo_bound`). -/

namespace Proofs.MoMath

/-- The block of a query (`l / w`) and its sort key. -/
def blk (w : Int) (x : Int × Int) : Int := x.1 / w

def key (n w : Int) (x : Int × Int) : Int := blk w x * (n + 1) + (if blk w x % 2 = 0 then x.2 else n - x.2)

/-- Moving both ends from query `a` to query `b`. -/
def step (a b : Int × Int) : Int := |b.1 - a.1| + |b.2 - a.2|

def Valid (n : Int) (x : Int × Int) : Prop := 0 ≤ x.1 ∧ x.1 ≤ x.2 ∧ x.2 ≤ n

theorem blk_nonneg {w : Int} (hw : 1 ≤ w) {x : Int × Int} (hx : 0 ≤ x.1) : 0 ≤ blk w x := Int.ediv_nonneg hx (by omega)

theorem blk_mono {n w : Int} (hw : 1 ≤ w) (hn : 0 ≤ n) {a b : Int × Int} (ha : Valid n a) (hb : Valid n b)
    (h : key n w a ≤ key n w b) : blk w a ≤ blk w b := by
  unfold key at h
  by_cases h' : blk w a ≤ blk w b
  · exact h'
  have hc : blk w b < blk w a := by omega
  exfalso
  have h1 : blk w b * (n + 1) + (n + 1) ≤ blk w a * (n + 1) := by nlinarith
  obtain ⟨_, _, _⟩ := ha; obtain ⟨_, _, _⟩ := hb
  split_ifs at h <;> linarith

theorem step_le {n w : Int} (hw : 1 ≤ w) (hn : 0 ≤ n) {a b : Int × Int} (ha : Valid n a) (hb : Valid n b)
    (h : key n w a ≤ key n w b) :
    step a b ≤ w + (w + n) * (blk w b - blk w a) + (key n w b - key n w a) := by
  have hm := blk_mono hw hn ha hb h
  obtain ⟨a0, a1, a2⟩ := ha; obtain ⟨b0, b1, b2⟩ := hb
  have hra : w * blk w a + a.1 % w = a.1 := Int.mul_ediv_add_emod a.1 w
  have hrb : w * blk w b + b.1 % w = b.1 := Int.mul_ediv_add_emod b.1 w
  have hma := Int.emod_nonneg a.1 (show w ≠ 0 by omega)
  have hmb := Int.emod_nonneg b.1 (show w ≠ 0 by omega)
  have hla := Int.emod_lt_of_pos a.1 (show 0 < w by omega)
  have hlb := Int.emod_lt_of_pos b.1 (show 0 < w by omega)
  rcases lt_or_eq_of_le hm with hlt | heq
  · have hd : 1 ≤ blk w b - blk w a := by omega
    have hl : |b.1 - a.1| ≤ w * (blk w b - blk w a) + w := by
      rw [abs_le]; constructor <;> nlinarith
    have hr : |b.2 - a.2| ≤ n := by rw [abs_le]; constructor <;> linarith
    have hnd : n ≤ n * (blk w b - blk w a) := by nlinarith
    unfold step; nlinarith
  · have hl : |b.1 - a.1| ≤ w := by
      rw [abs_le]; constructor <;> nlinarith
    have hr : |b.2 - a.2| ≤ key n w b - key n w a := by
      unfold key at h ⊢
      simp only [heq] at h ⊢
      split_ifs at h ⊢
      · rw [abs_of_nonneg (by linarith)]; linarith
      · rw [abs_of_nonpos (by linarith)]; linarith
    unfold step; rw [heq, sub_self, mul_zero]; linarith

/-- The moves along a list of queries. -/
def cost : List (Int × Int) → Int
  | a :: b :: t => step a b + cost (b :: t)
  | _ => 0

theorem cost_le {n w : Int} (hw : 1 ≤ w) (hn : 0 ≤ n) :
    ∀ (L : List (Int × Int)) (a : Int × Int), (∀ x ∈ a :: L, Valid n x) → List.IsChain (fun x y => key n w x ≤ key n w y) (a :: L) →
      cost (a :: L) ≤ L.length * w + (w + n) * (blk w ((a :: L).getLast (by simp)) - blk w a) +
        (key n w ((a :: L).getLast (by simp)) - key n w a)
  | [], a, _, _ => by simp [cost]
  | b :: t, a, hv, hc => by
    have hab : key n w a ≤ key n w b := (List.isChain_cons_cons.mp hc).1
    have ih := cost_le hw hn t b (fun x hx => hv x (List.mem_cons_of_mem _ hx)) (List.isChain_cons_cons.mp hc).2
    have hs := step_le hw hn (hv a (by simp)) (hv b (by simp)) hab
    have hlast : (a :: b :: t).getLast (by simp) = (b :: t).getLast (by simp) := by simp
    simp only [cost, hlast]
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at ih ⊢
    nlinarith

/-- The block width for `n` and `s = ⌊√q⌋`: `max 1 (n / s)` (`1` when `s = 0`). -/
def width (n s : Int) : Int := if s = 0 then 1 else (if n / s = 0 then 1 else n / s)

theorem div_facts (n w : Int) (hw : 0 < w) : w * (n / w) ≤ n ∧ n < w * (n / w) + w := by
  have h1 := Int.mul_ediv_add_emod n w
  have h2 := Int.emod_nonneg n (show w ≠ 0 by omega)
  have h3 := Int.emod_lt_of_pos n hw
  constructor <;> linarith

theorem mo_bound {n s q : Int} (hn : 0 ≤ n) (hs : 0 ≤ s) (hsq : s * s ≤ q) (hq : q < (s + 1) * (s + 1))
    (L : List (Int × Int)) (hlen : (L.length : Int) = q) (hv : ∀ x ∈ L, Valid n x)
    (hc : List.IsChain (fun x y => key n (width n s) x ≤ key n (width n s) y) L) :
    cost L ≤ q + 8 * (n + 1) * (s + 1) := by
  cases L with
  | nil => simp [cost]; nlinarith
  | cons a t =>
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hlen
    have hs1 : 1 ≤ s := by
      by_contra h0
      have : s = 0 := by omega
      subst this; simp at hq; omega
    set w := width n s with hwdef
    have hw : 1 ≤ w := by
      simp only [hwdef, width, show s ≠ 0 by omega, if_false]
      split_ifs with h
      · exact le_refl _
      · have := Int.ediv_nonneg hn (show 0 ≤ s by omega); omega
    have H := cost_le hw hn t a hv hc
    set D := n / w with hD
    have hDw := div_facts n w (by omega)
    have hD0 : 0 ≤ D := Int.ediv_nonneg hn (by omega)
    have hblk : ∀ x ∈ a :: t, 0 ≤ blk w x ∧ blk w x ≤ D := fun x hx =>
      ⟨blk_nonneg hw (hv x hx).1, Int.ediv_le_ediv (by omega) (by have := hv x hx; unfold Valid at this; omega)⟩
    have hkey : ∀ x ∈ a :: t, 0 ≤ key n w x ∧ key n w x ≤ D * (n + 1) + n := by
      intro x hx
      obtain ⟨b0, b1⟩ := hblk x hx
      obtain ⟨v0, v1, v2⟩ := hv x hx
      unfold key; split_ifs <;> constructor <;> nlinarith
    have hlm := List.getLast_mem (l := a :: t) (by simp)
    obtain ⟨l0, l1⟩ := hblk _ hlm
    obtain ⟨a0, a1⟩ := hblk a (by simp)
    obtain ⟨k0, k1⟩ := hkey _ hlm
    obtain ⟨ka0, ka1⟩ := hkey a (by simp)
    -- (A) (q - 1) w ≤ q + n (s + 2); (B) D ≤ 2 s
    have hsw := div_facts n s (by omega)
    have hA : (t.length : Int) * w ≤ q + n * (s + 2) := by
      simp only [hwdef, width, show s ≠ 0 by omega, if_false]
      split_ifs with h
      · nlinarith
      · have hq2 : q ≤ s * s + 2 * s := by nlinarith
        have hsl : s * (n / s) ≤ n := hsw.1
        have h0 : 0 ≤ n / s := Int.ediv_nonneg hn (by omega)
        nlinarith
    have hB : D ≤ 2 * s := by
      have : D < 2 * s + 1 := by
        rw [hD]; apply (Int.ediv_lt_iff_lt_mul (by omega)).mpr
        simp only [hwdef, width, show s ≠ 0 by omega, if_false]
        split_ifs with h
        · rw [h] at hsw; linarith [hsw.2]
        · have h0 : 1 ≤ n / s := by have := Int.ediv_nonneg hn (show 0 ≤ s by omega); omega
          nlinarith [hsw.2]
      omega
    have hwD : w * D ≤ n := hDw.1
    have h1 : (w + n) * (blk w ((a :: t).getLast (by simp)) - blk w a) ≤ (w + n) * D := by
      apply mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    nlinarith

end Proofs.MoMath
