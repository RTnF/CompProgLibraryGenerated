import Mathlib.LinearAlgebra.Matrix.Rank
import Proofs.Cpp.Gen.Gauss
import Proofs.Cpp.Lib.Basic
import Proofs.Math.GaussMath

/-! # Gaussian elimination (library/number/gauss.hpp)

`T` is mapped into a field `F` by an injective `z` preserving the operations (`Rep`). `determinant`: the processed
columns stay triangular (`BT`, `OInv`), row swaps flip the sign and row operations keep the determinant, so the result
is `Matrix.det`. `linear_solve`: every step keeps the solution set (`SolEq`) and builds a reduced echelon form (`Ech`);
the returned vector solves the system (`sol_ok`), and an empty result means a zero row with a nonzero right-hand side
(`nosol`). `matrix_rank` runs the same elimination with the right-hand side `0`: the kernel is kept (`ker_eq`), so by
rank-nullity the rank equals that of the reduced form, the number of pivots (`rank_rref`). -/

open Std.Do Proofs.Cpp Proofs.Cpp.Gen Proofs.GaussMath Matrix

namespace Proofs.Cpp.Gauss

variable {T : Type} [Inhabited T] [Zero T] [One T] [Sub T] [Mul T] [Neg T] [Div T] [DecidableEq T]
variable {F : Type} [Field F]

/-- `z` maps `T` into the field `F`, injectively, preserving the operations used. -/
structure Rep (z : T → F) : Prop where
  zero : z 0 = 0
  one : z 1 = 1
  sub : ∀ a b, z (a - b) = z a - z b
  mul : ∀ a b, z (a * b) = z a * z b
  neg : ∀ a, z (-a) = - z a
  div1 : ∀ a, z a ≠ 0 → z (1 / a) = (z a)⁻¹
  inj : ∀ a b, z a = z b → a = b

/-- The `n × n` matrix of the rows `a` through `z`. -/
def toM (z : T → F) (n : Nat) (a : Array (Array T)) : Matrix (Fin n) (Fin n) F := fun i j => z (a[i.val]!)[j.val]!

/-- `a` has `n` rows of length `n`. -/
def Sq (n : Nat) (a : Array (Array T)) : Prop := a.size = n ∧ ∀ i < n, (a[i]!).size = n

theorem toM_swap (z : T → F) {n : Nat} {a : Array (Array T)} (ha : a.size = n) {p c : Nat} (hp : p < n) (hc : c < n) :
    toM z n (set (set a (p : Int) (get a (c : Int))) (c : Int) (get a (p : Int))) =
      (toM z n a).submatrix (Equiv.swap (⟨p, hp⟩ : Fin n) ⟨c, hc⟩) id := by
  funext i j
  simp only [toM, submatrix_apply, id]
  have h1 : (p : Int).toNat < a.size := by simp; omega
  have h2 : (c : Int).toNat < (set a (p : Int) (get a (c : Int))).size := by simp [set]; omega
  rw [getElemBang_set _ _ _ _ h2, getElemBang_set _ _ _ _ h1]
  simp only [Int.toNat_natCast, get]
  by_cases e1 : i.val = c
  · have : Equiv.swap (⟨p, hp⟩ : Fin n) ⟨c, hc⟩ i = ⟨p, hp⟩ := by
      rw [show i = ⟨c, hc⟩ from Fin.ext e1]; exact Equiv.swap_apply_right _ _
    simp [e1, this]
  · by_cases e2 : i.val = p
    · have : Equiv.swap (⟨p, hp⟩ : Fin n) ⟨c, hc⟩ i = ⟨c, hc⟩ := by
        rw [show i = ⟨p, hp⟩ from Fin.ext e2]; exact Equiv.swap_apply_left _ _
      have hpc : p ≠ c := by omega
      simp [e1, e2, this, hpc]
    · have : Equiv.swap (⟨p, hp⟩ : Fin n) ⟨c, hc⟩ i = i := by
        apply Equiv.swap_apply_of_ne_of_ne <;> intro h <;> simp_all [Fin.ext_iff]
      simp [e1, e2, this]

theorem toM_rowop (z : T → F) {n : Nat} {b b' : Array (Array T)} {r c : Nat} (hr : r < n) (hc : c < n) (f : F)
    (hrows : ∀ i, i ≠ r → b'[i]! = b[i]!)
    (hrow : ∀ k < n, z (b'[r]!)[k]! = z (b[r]!)[k]! + f * z (b[c]!)[k]!) :
    toM z n b' = (toM z n b).updateRow ⟨r, hr⟩ (toM z n b ⟨r, hr⟩ + f • toM z n b ⟨c, hc⟩) := by
  funext i j
  simp only [toM, updateRow_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  by_cases e : i = ⟨r, hr⟩
  · subst e; simp only [if_true]; exact hrow j.val j.isLt
  · rw [if_neg e, hrows i.val (fun h => e (Fin.ext h))]

/-- Outer loop after `len` columns: the processed columns are triangular and `det` tracks the pivots up to a sign;
or the determinant was returned. -/
def OInv (z : T → F) (n : Nat) (a0 : Array (Array T)) (len : Nat) (suf : List Int)
    (w : Option T × Array (Array T) × T) : Prop :=
  (w.1 = none ∧ Sq n w.2.1 ∧ BT len (toM z n w.2.1) ∧ ∃ s : F, (s = 1 ∨ s = -1) ∧
    (toM z n a0).det = s * (toM z n w.2.1).det ∧ z w.2.2 = s * ∏ i ∈ Finset.range len, z ((w.2.1[i]!)[i]!)) ∨
  (∃ v, w.1 = some v ∧ z v = (toM z n a0).det ∧ suf = [])

/-- Row loop for column `c`: rows `c < i < r` are cleared in column `c`; the determinant and rows `≤ c` are kept. -/
def RInv (z : T → F) (n : Nat) (As : Array (Array T)) (c r : Nat) (w : Array (Array T)) : Prop :=
  Sq n w ∧ BT c (toM z n w) ∧ (∀ i, c < i → i < r → z ((w[i]!)[c]!) = 0) ∧ (toM z n w).det = (toM z n As).det ∧
    (∀ i ≤ c, w[i]! = As[i]!)

/-- Entry loop of the row operation on row `r`: columns `c ≤ j < k` are updated. -/
def KInv (z : T → F) (n : Nat) (b : Array (Array T)) (c r k : Nat) (fz : F) (w : Array (Array T)) : Prop :=
  w.size = n ∧ (∀ i, i ≠ r → w[i]! = b[i]!) ∧ (w[r]!).size = n ∧
    ∀ j < n, z ((w[r]!)[j]!) = if c ≤ j ∧ j < k then z ((b[r]!)[j]!) - fz * z ((b[c]!)[j]!) else z ((b[r]!)[j]!)

theorem kinv_step (z : T → F) (hz : Rep z) {n : Nat} {b w : Array (Array T)} {c r k : Nat} {f : T}
    (hK : KInv z n b c r k (z f) w) (hk : k < n) (hr : r < n) (hc : c < n) (hcr : c ≠ r) (hck : c ≤ k) :
    KInv z n b c r (k + 1) (z f)
      (set w (r : Int) (set (get w (r : Int)) (k : Int) (get (get w (r : Int)) (k : Int) - f * get (get w (c : Int)) (k : Int)))) := by
  obtain ⟨h1, h2, h3, h4⟩ := hK
  have hrs : (r : Int).toNat < w.size := by simp; omega
  have hks : (k : Int).toNat < (get w (r : Int)).size := by simp [get]; omega
  refine ⟨by simp [set, h1], fun i hi => ?_, ?_, fun j hj => ?_⟩
  · rw [getElemBang_set _ _ _ _ hrs]; simp only [Int.toNat_natCast, if_neg hi]; exact h2 i hi
  · rw [getElemBang_set _ _ _ _ hrs]; simp [set, get, h3]
  · rw [getElemBang_set _ _ _ _ hrs]; simp only [Int.toNat_natCast, if_true]
    rw [getElemBang_set _ _ _ _ hks]; simp only [Int.toNat_natCast]
    by_cases e : j = k
    · subst e
      simp only [if_true, get, Int.toNat_natCast, hz.sub, hz.mul]
      rw [h4 j hj, h2 c hcr]
      simp; intro h; omega
    · simp only [if_neg e, get, Int.toNat_natCast]
      rw [h4 j hj]
      by_cases e2 : c ≤ j ∧ j < k
      · simp only [e2, show c ≤ j ∧ j < k + 1 by omega, if_true, and_self]
      · simp only [e2, show ¬(c ≤ j ∧ j < k + 1) by omega, if_false]

theorem rinv_step (z : T → F) {n : Nat} {As w w' : Array (Array T)} {c r : Nat} {fz : F}
    (hR : RInv z n As c r w) (hcr : c < r) (hr : r < n) (hK : KInv z n w c r n fz w')
    (hf : fz = z ((w[r]!)[c]!) * (z ((As[c]!)[c]!))⁻¹) (hpiv : z ((As[c]!)[c]!) ≠ 0) :
    RInv z n As c (r + 1) w' := by
  obtain ⟨⟨hs1, hs2⟩, hbt, hclr, hdet, hrows⟩ := hR
  obtain ⟨k1, k2, k3, k4⟩ := hK
  have hc : c < n := by omega
  have hwc : w[c]! = As[c]! := hrows c (le_refl _)
  have hrow : ∀ k < n, z ((w'[r]!)[k]!) = z ((w[r]!)[k]!) + (-fz) * z ((w[c]!)[k]!) := by
    intro k hk
    rw [k4 k hk]
    by_cases e : c ≤ k ∧ k < n
    · rw [if_pos e]; ring
    · rw [if_neg e]
      have : z ((w[c]!)[k]!) = 0 := hbt ⟨c, hc⟩ ⟨k, hk⟩ (by simp; omega) (by simp; omega)
      rw [this]; ring
  have hM := toM_rowop z (b := w) (b' := w') hr hc (-fz) k2 hrow
  refine ⟨⟨k1, fun i hi => ?_⟩, fun i j hj hji => ?_, fun i hi1 hi2 => ?_, ?_, fun i hi => ?_⟩
  · by_cases e : i = r
    · rw [e]; exact k3
    · rw [k2 i e]; exact hs2 i hi
  · rw [hM]; simp only [updateRow_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    split
    · have h1 : toM z n w ⟨r, hr⟩ j = 0 := by
        rename_i e; rw [← e]; exact hbt i j hj hji
      have h2 : toM z n w ⟨c, hc⟩ j = 0 := hbt ⟨c, hc⟩ j hj (by simp; omega)
      rw [h1, h2]; ring
    · exact hbt i j hj hji
  · by_cases e : i = r
    · subst e
      rw [hrow c hc, hf, hwc]; field_simp; ring
    · rw [k2 i e]; exact hclr i hi1 (by omega)
  · rw [hM, det_rowop _ (fun h => by simp [Fin.ext_iff] at h; omega)]; exact hdet
  · rw [k2 i (by omega)]; exact hrows i hi

theorem swap_rows {n : Nat} {a : Array (Array T)} (ha : a.size = n) {p c : Nat} (hp : p < n) (hc : c < n) (i : Nat) :
    (set (set a (p : Int) (get a (c : Int))) (c : Int) (get a (p : Int)))[i]! =
      if i = c then a[p]! else if i = p then a[c]! else a[i]! := by
  have h1 : (p : Int).toNat < a.size := by simp; omega
  have h2 : (c : Int).toNat < (set a (p : Int) (get a (c : Int))).size := by simp [set]; omega
  rw [getElemBang_set _ _ _ _ h2, getElemBang_set _ _ _ _ h1]
  simp only [Int.toNat_natCast, get]

theorem bt_swap (z : T → F) {n : Nat} {a : Array (Array T)} (ha : a.size = n) {p c : Nat} (hp : p < n) (hc : c < n)
    (hcp : c ≤ p) (hbt : BT c (toM z n a)) :
    BT c (toM z n (set (set a (p : Int) (get a (c : Int))) (c : Int) (get a (p : Int)))) := by
  rw [toM_swap z ha hp hc]
  intro i j hj hji
  simp only [submatrix_apply, id]
  apply hbt _ j hj
  by_cases e1 : i = ⟨c, hc⟩
  · subst e1; rw [Equiv.swap_apply_right]; simp; omega
  · by_cases e2 : i = ⟨p, hp⟩
    · subst e2; rw [Equiv.swap_apply_left]; simp; omega
    · rw [Equiv.swap_apply_of_ne_of_ne e2 e1]; exact hji

theorem det_swap_rows (z : T → F) {n : Nat} {a : Array (Array T)} (ha : a.size = n) {p c : Nat} (hp : p < n)
    (hc : c < n) :
    (toM z n (set (set a (p : Int) (get a (c : Int))) (c : Int) (get a (p : Int)))).det =
      (if p ≠ c then -1 else 1) * (toM z n a).det := by
  rw [toM_swap z ha hp hc]
  by_cases e : p = c
  · subst e; simp
  · rw [det_swap (by simp [Fin.ext_iff]; exact e)]; simp [e]

theorem diag_swap_rows {n : Nat} {a : Array (Array T)} (ha : a.size = n) {p c : Nat} (hp : p < n) (hc : c < n)
    (hcp : c ≤ p) (z : T → F) :
    ∏ i ∈ Finset.range c, z (((set (set a (p : Int) (get a (c : Int))) (c : Int) (get a (p : Int)))[i]!)[i]!) =
      ∏ i ∈ Finset.range c, z ((a[i]!)[i]!) := by
  apply Finset.prod_congr rfl
  intro i hi; simp at hi
  rw [swap_rows ha hp hc, if_neg (by omega), if_neg (by omega)]

theorem determinant_spec (z : T → F) (hz : Rep z) (a : Array (Array T)) (n : Nat) (hsq : Sq n a) (hn : n < 2 ^ 31)
    (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.determinant a
    ⦃⇓ r c => ⌜z r = (toM z n a).det ∧ c ≤ t0 + 1 + n * ((n + 1) * (n + 1) + 3)⌝⦄ := by
  mvcgen [cp.determinant]
  case inv1 =>
    exact ⇓⟨xs, w⟩ c => ⌜OInv z n a xs.prefix.length xs.suffix w ∧
      c ≤ t0 + 1 + xs.prefix.length * ((n + 1) * (n + 1) + 3)⌝
  case inv2 =>
    rename_i s0 h0 n0 pref cur suff hr b S1 A1 D1 s1 hI1 p hpn t1 A2 A3 D2 D3 INV s2 hdone
    exact ⇓⟨xs, w⟩ c => ⌜RInv z n A3 cur.toNat (cur.toNat + 1 + xs.prefix.length) w ∧
      c ≤ s2 + xs.prefix.length * (n + 2)⌝
  case inv3 =>
    rename_i s0 h0 n0 pref cur suff hr b S1 A1 D1 s1 hI1 p hpn t1 A2 A3 D2 D3 INV s2 hdone pref2 cur2 suff2 hr2 b2 s3
      hI2 f
    exact ⇓⟨xs, w⟩ c => ⌜KInv z n b2 cur.toNat cur2.toNat (cur.toNat + xs.prefix.length) (z f) w ∧
      c ≤ s3 + 1 + xs.prefix.length⌝
  case vc1.inv =>
    rename_i s0 h0 n0 pref cur suff hr b S1 A1 D1 s1 hI1
    exact ⟨fun p c => ⌜cur ≤ p ∧ p ≤ n ∧ (∀ q : Nat, cur.toNat ≤ q → (q : Int) < p → z ((b.2.1[q]!)[cur.toNat]!) = 0) ∧
        c ≤ s1 + 1 + (p - cur).toNat⌝,
      fun p c => ⌜cur ≤ p ∧ p ≤ n ∧ (∀ q : Nat, cur.toNat ≤ q → (q : Int) < p → z ((b.2.1[q]!)[cur.toNat]!) = 0) ∧
        (p < n → z ((b.2.1[p.toNat]!)[cur.toNat]!) ≠ 0) ∧ c ≤ s1 + 2 + (p - cur).toNat⌝,
      fun p => (n - p).toNat⟩
  case vc2.step.isTrue =>
    rename_i s0 h0 n0 pref cur suff hr b S1 A1 D1 s1 hI1 p s hinv hcond
    obtain ⟨h1, h2, h3, h4⟩ := hinv
    refine ⟨h1, h2, h3, fun hpn => ?_, by omega⟩
    have hn0 : n0 = n := by simp [n0, size, hsq.1]
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not] at hcond
    rcases hcond with hc | hc
    · omega
    · intro hzero; apply hc
      simp only [A1, S1, get]
      exact hz.inj _ _ (by rw [hzero, hz.zero])
  case vc3.step.isFalse =>
    rename_i s0 h0 n0 pref cur suff hr b S1 A1 D1 s1 hI1 p s hinv hcond p'
    obtain ⟨h1, h2, h3, h4⟩ := hinv
    have hn0 : n0 = n := by simp [n0, size, hsq.1]
    have hcond' : (decide (p < n0) && decide (get (get A1 p) cur = 0)) = true := by simpa using hcond
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond'
    obtain ⟨hpl, hpz⟩ := hcond'
    simp only [A1, S1, get] at hpz
    refine ⟨⟨by omega, by omega, fun q hq1 hq2 => ?_, by omega⟩, by simp only [p']; omega⟩
    by_cases e : (q : Int) = p
    · have : q = p.toNat := by omega
      rw [this, hpz, hz.zero]
    · exact h3 q hq1 (by omega)
  case vc4.step.pre =>
    rename_i s0 h0 n0 pref cur suff hr b S1 A1 D1 s1 hI1
    have hc := range_cursor hr
    have hl := range_prefix_length hr
    have hn0 : n0 = n := by simp [n0, size, hsq.1]
    refine ⟨⟨le_refl _, by omega, fun q hq1 hq2 => by omega, by simp⟩, ?_⟩
    simp [fuel]; have : (2:Nat) ^ 31 < 2 ^ 64 := by decide
    omega
  case vc7.step.pre =>
    rename_i s0 h0 n0 pref cur suff hr b S1 A1 D1 s1 hI1 p hpn t1 A2 A3 D2 D3 INV s2 hdone pref2 cur2 suff2 hr2 b2 s3
      hI2 f
    have hc2 := range_cursor hr2
    have hl2 := range_prefix_length hr2
    have hn0 : n0 = n := by simp [n0, size, hsq.1]
    obtain ⟨⟨⟨hs1, hs2⟩, -, -, -, -⟩, -⟩ := hI2
    have hl2' : (pref2.length : Int) < n0 - (cur + 1) := Int.lt_toNat.mp hl2
    have hc := range_cursor hr
    have hr2n : cur2.toNat < n := by omega
    refine ⟨⟨hs1, fun i _ => rfl, hs2 cur2.toNat hr2n, fun j hj => ?_⟩, ?_⟩
    · simp
    · simp
  case vc6.step =>
    rename_i s0 h0 n0 pref cur suff hr b S1 A1 D1 s1 hI1 p hpn t1 A2 A3 D2 D3 INV s2 hdone pref2 cur2 suff2 hr2 b2 s3
      hI2 f pref3 cur3 suff3 hr3 b3 s hI3 a'
    have hn0 : n0 = n := by simp [n0, size, hsq.1]
    have hc := range_cursor hr
    have hc2 := range_cursor hr2
    have hl2 := range_prefix_length hr2
    have hc3 := range_cursor hr3
    have hl3 := range_prefix_length hr3
    obtain ⟨hK, hcost⟩ := hI3
    have key := kinv_step z hz hK (k := cur.toNat + pref3.length) (by omega) (by omega) (by omega) (by omega) (by omega)
    refine ⟨?_, by simp at hcost ⊢; omega⟩
    simp only [List.length_append, List.length_singleton, a', f]
    rw [show cur.toNat + (pref3.length + 1) = cur.toNat + pref3.length + 1 by omega]
    have e1 : ((cur.toNat + pref3.length : Nat) : Int) = cur3 := by omega
    have e2 : ((cur2.toNat : Nat) : Int) = cur2 := by omega
    have e3 : ((cur.toNat : Nat) : Int) = cur := by omega
    rw [e1, e2, e3] at key
    exact key
  case vc8.step.post.success =>
    rename_i s0 h0 n0 pref cur suff hr b S1 A1 D1 s1 hI1 p hpn t1 A2 A3 D2 D3 INV s2 hdone pref2 cur2 suff2 hr2 b2 s3
      hI2 f r' s hI3
    have hn0 : n0 = n := by simp [n0, size, hsq.1]
    have hc := range_cursor hr
    have hl := range_prefix_length hr
    obtain ⟨d1, d2, d3, d4, d5⟩ := hdone
    have hpn' : p ≠ n0 := by simpa using hpn
    have hpiv0 := d4 (by omega)
    obtain ⟨hnone, ⟨hsa, hsb⟩, hbt, sg, hsg, hdet, hdd⟩ | ⟨v, hv, -, hsuf⟩ := hI1.1
    rotate_left
    · simp at hsuf
    have hpivA3 : z ((A3[cur.toNat]!)[cur.toNat]!) ≠ 0 := by
      have : A3 = set (set A1 ((p.toNat : Nat) : Int) (get A1 ((cur.toNat : Nat) : Int))) ((cur.toNat : Nat) : Int)
          (get A1 ((p.toNat : Nat) : Int)) := by
        simp only [A3, A2, t1, show ((p.toNat : Nat) : Int) = p by omega, show ((cur.toNat : Nat) : Int) = cur by omega]
      rw [this, swap_rows (by simpa [A1, S1] using hsa) (by omega) (by omega)]; simpa [A1, S1] using hpiv0
    have hc2 := range_cursor hr2
    have hl2 : (pref2.length : Int) < n0 - (cur + 1) := Int.lt_toNat.mp (range_prefix_length hr2)
    obtain ⟨hR, hcost2⟩ := hI2
    obtain ⟨hK, hcost3⟩ := hI3
    have hlenk : (range cur n0).length = n - cur.toNat := by rw [range_length]; omega
    rw [hlenk, show cur.toNat + (n - cur.toNat) = n by omega] at hK
    have hINV : z INV = (z ((A3[cur.toNat]!)[cur.toNat]!))⁻¹ := by
      simp only [INV, get]; exact hz.div1 _ hpivA3
    replace hR : RInv z n A3 cur.toNat (cur.toNat + 1 + pref2.length) b2 := hR
    rw [show cur.toNat + 1 + pref2.length = cur2.toNat by omega] at hR
    replace hK : KInv z n b2 cur.toNat cur2.toNat n (z f) r' := hK
    have key := rinv_step z hR (by omega) (by omega) hK
      (by simp only [f, hz.mul, hINV, get]) hpivA3
    refine ⟨?_, ?_⟩
    · simp only [List.length_append, List.length_singleton]
      rw [show cur.toNat + 1 + (pref2.length + 1) = cur2.toNat + 1 by omega]; exact key
    · simp only [List.length_append, List.length_singleton] at hcost2 hcost3 ⊢
      rw [Nat.add_mul, Nat.one_mul]; omega
  case vc5.step.post.success.isTrue =>
    rename_i s0 h0 n0 pref cur suff hr b S1 A1 D1 s1 hI1 p hpn s hdone
    have hn0 : n0 = n := by simp [n0, size, hsq.1]
    have hc := range_cursor hr
    have hl := range_prefix_length hr
    obtain ⟨d1, d2, d3, d4, d5⟩ := hdone
    have hpn' : p = n0 := by simpa using hpn
    obtain ⟨⟨hnone, ⟨hsa, hsb⟩, hbt, sg, hsg, hdet, hdd⟩ | ⟨v, hv, -, hsuf⟩, hcost⟩ := hI1
    · have hlen : (range 0 n0).length = n := by rw [range_length]; omega
      have hcn : cur.toNat < n := by omega
      have hz0 : (toM z n b.2.1).det = 0 := by
        apply det_zero_col hcn
        · have : pref.length = cur.toNat := by omega
          rw [← this]; exact hbt
        · intro i hi
          simp only [toM]
          have := d3 i.val (by omega) (by omega)
          simpa [A1, S1] using this
      refine ⟨Or.inr ⟨0, rfl, by rw [hz.zero, hdet, hz0, mul_zero], rfl⟩, ?_⟩
      simp only [hlen] at hcost ⊢
      have : pref.length + 1 ≤ n := by omega
      have h2 : s ≤ s1 + 2 + n := by omega
      nlinarith
    · simp at hsuf
  case vc10.step.post.success.isFalse.pre =>
    rename_i s0 h0 n0 pref cur suff hr b S1 A1 D1 s1 hI1 p hpn t1 A2 A3 D2 D3 INV s2 hdone
    have hn0 : n0 = n := by simp [n0, size, hsq.1]
    have hc := range_cursor hr
    have hl := range_prefix_length hr
    obtain ⟨d1, d2, d3, d4, d5⟩ := hdone
    have hpn' : p ≠ n0 := by simpa using hpn
    have hpiv0 := d4 (by omega)
    obtain ⟨hnone, ⟨hsa, hsb⟩, hbt, sg, hsg, hdet, hdd⟩ | ⟨v, hv, -, hsuf⟩ := hI1.1
    rotate_left
    · simp at hsuf
    have hpivA3 : z ((A3[cur.toNat]!)[cur.toNat]!) ≠ 0 := by
      have : A3 = set (set A1 ((p.toNat : Nat) : Int) (get A1 ((cur.toNat : Nat) : Int))) ((cur.toNat : Nat) : Int)
          (get A1 ((p.toNat : Nat) : Int)) := by
        simp only [A3, A2, t1, show ((p.toNat : Nat) : Int) = p by omega, show ((cur.toNat : Nat) : Int) = cur by omega]
      rw [this, swap_rows (by simpa [A1, S1] using hsa) (by omega) (by omega)]; simpa [A1, S1] using hpiv0
    have hA3 : A3 = set (set A1 ((p.toNat : Nat) : Int) (get A1 ((cur.toNat : Nat) : Int))) ((cur.toNat : Nat) : Int)
        (get A1 ((p.toNat : Nat) : Int)) := by
      simp only [A3, A2, t1, show ((p.toNat : Nat) : Int) = p by omega, show ((cur.toNat : Nat) : Int) = cur by omega]
    have hsa' : A1.size = n := by simpa [A1, S1] using hsa
    have hsb' : ∀ i < n, (A1[i]!).size = n := by simpa [A1, S1] using hsb
    have hpl : pref.length = cur.toNat := by omega
    refine ⟨⟨⟨?_, fun i hi => ?_⟩, ?_, fun i h1 h2 => by simp at h2; omega, rfl, fun i _ => rfl⟩, by simp⟩
    · rw [hA3]; simp [set, hsa']
    · rw [hA3, swap_rows hsa' (by omega) (by omega)]
      split
      · exact hsb' _ (by omega)
      · split
        · exact hsb' _ (by omega)
        · exact hsb' i hi
    · rw [hA3]; apply bt_swap z hsa' (by omega) (by omega) (by omega)
      rw [← hpl]; simpa [A1, S1] using hbt
  case vc11.step.post.success.isFalse.post.success =>
    rename_i s0 h0 n0 pref cur suff hr b S1 A1 D1 s1 hI1 p hpn t1 A2 A3 D2 D3 INV s2 hdone r' s hI2
    have hn0 : n0 = n := by simp [n0, size, hsq.1]
    have hc := range_cursor hr
    have hl := range_prefix_length hr
    obtain ⟨d1, d2, d3, d4, d5⟩ := hdone
    have hpn' : p ≠ n0 := by simpa using hpn
    have hpiv0 := d4 (by omega)
    obtain ⟨hnone, ⟨hsa, hsb⟩, hbt, sg, hsg, hdet, hdd⟩ | ⟨v, hv, -, hsuf⟩ := hI1.1
    rotate_left
    · simp at hsuf
    have hpivA3 : z ((A3[cur.toNat]!)[cur.toNat]!) ≠ 0 := by
      have : A3 = set (set A1 ((p.toNat : Nat) : Int) (get A1 ((cur.toNat : Nat) : Int))) ((cur.toNat : Nat) : Int)
          (get A1 ((p.toNat : Nat) : Int)) := by
        simp only [A3, A2, t1, show ((p.toNat : Nat) : Int) = p by omega, show ((cur.toNat : Nat) : Int) = cur by omega]
      rw [this, swap_rows (by simpa [A1, S1] using hsa) (by omega) (by omega)]; simpa [A1, S1] using hpiv0
    have hA3 : A3 = set (set A1 ((p.toNat : Nat) : Int) (get A1 ((cur.toNat : Nat) : Int))) ((cur.toNat : Nat) : Int)
        (get A1 ((p.toNat : Nat) : Int)) := by
      simp only [A3, A2, t1, show ((p.toNat : Nat) : Int) = p by omega, show ((cur.toNat : Nat) : Int) = cur by omega]
    have hsa' : A1.size = n := by simpa [A1, S1] using hsa
    have hpl : pref.length = cur.toNat := by omega
    obtain ⟨⟨⟨hr1, hr2⟩, hrbt, hclr, hrdet, hrows⟩, hcost2⟩ := hI2
    have hlenr : (range (cur + 1) n0).length = n - cur.toNat - 1 := by rw [range_length]; omega
    rw [hlenr, show cur.toNat + 1 + (n - cur.toNat - 1) = n by omega] at hclr
    have hbt1 : BT cur.toNat (toM z n A1) := by rw [← hpl]; simpa [A1, S1] using hbt
    obtain ⟨hcost1, -⟩ := And.intro hI1.2 trivial
    refine ⟨Or.inl ⟨rfl, ⟨hr1, hr2⟩, ?_, (if p ≠ cur then -sg else sg), ?_, ?_, ?_⟩, ?_⟩
    · -- column `cur` is cleared too
      simp only [List.length_append, List.length_singleton]
      intro i j hj hji
      by_cases e : j.val = cur.toNat
      · have := hclr i.val (by omega) i.isLt
        simp only [toM]; rw [show j.val = cur.toNat from e]; exact this
      · exact hrbt i j (by omega) hji
    · split <;> rcases hsg with h | h <;> simp [h]
    · rw [hdet, hrdet, hA3, det_swap_rows z hsa' (by omega) (by omega)]
      have e1 : (p.toNat ≠ cur.toNat) ↔ (p ≠ cur) := by omega
      have hA1 : A1 = b.2.1 := rfl
      by_cases e : p ≠ cur
      · simp [e, show p.toNat ≠ cur.toNat by omega, hA1]
      · simp [e, show ¬ (p.toNat ≠ cur.toNat) by omega, hA1]
    · simp only [List.length_append, List.length_singleton, Finset.prod_range_succ]
      rw [hpl]
      have hdiag : ∏ i ∈ Finset.range cur.toNat, z ((r'[i]!)[i]!) = ∏ i ∈ Finset.range cur.toNat, z ((A1[i]!)[i]!) := by
        rw [← diag_swap_rows hsa' (p := p.toNat) (c := cur.toNat) (by omega) (by omega) (by omega) z, ← hA3]
        apply Finset.prod_congr rfl; intro i hi; simp at hi; rw [hrows i (by omega)]
      rw [hdiag, hrows cur.toNat (le_refl _)]
      simp only [D3, D2, D1, S1, get, hz.mul]
      have hdd' : z b.2.2 = sg * ∏ i ∈ Finset.range cur.toNat, z ((A1[i]!)[i]!) := by
        rw [← hpl]; simpa [A1, S1] using hdd
      by_cases e : p ≠ cur
      · rw [if_pos (by simpa using e), if_pos e, hz.neg, hdd']; ring
      · rw [if_neg (by simpa using e), if_neg e, hdd']; ring
    · simp only [List.length_append, List.length_singleton] at hcost1 hcost2 ⊢
      rw [hlenr] at hcost2
      have hcn : cur.toNat < n := by omega
      have h1 : s2 ≤ s1 + 2 + n := by omega
      have h3 : (n - cur.toNat - 1) * (n + 2) ≤ (n - 1) * (n + 2) := Nat.mul_le_mul_right _ (by omega)
      have h4 : (n - 1) * (n + 2) + n + 2 ≤ (n + 1) * (n + 1) + 3 := by
        rcases n with _ | m
        · omega
        · simp only [Nat.add_sub_cancel]; nlinarith
      nlinarith
  case vc13.pre =>
    rename_i s0 h0 n0
    refine ⟨Or.inl ⟨rfl, hsq, fun i j hj => by simp at hj, 1, Or.inl rfl, by simp, by simp [hz.one]⟩, by simp; omega⟩
  case vc14.post.success.h_1 =>
    rename_i s0 h0 n0 r rr S1 D1 v hx' s hinv
    obtain ⟨⟨hnone, -⟩ | ⟨v', hv', hzv, -⟩, hcost⟩ := hinv
    · have : r.1 = some v := hx'; rw [this] at hnone; simp at hnone
    · have : r.1 = some v := hx'; rw [this] at hv'; simp at hv'
      have hn0 : n0 = n := by simp [n0, size, hsq.1]
      have hlen : (range 0 n0).length = n := by rw [range_length]; omega
      simp only [hlen] at hcost
      rw [hv']; exact ⟨hzv, by omega⟩
  case vc15.post.success.h_2 =>
    rename_i s0 h0 n0 r rr S1 D1 hx' s hinv
    obtain ⟨⟨hnone, hsq', hbt, sg, hsg, hdet, hdd⟩ | ⟨v', hv', -, -⟩, hcost⟩ := hinv
    · have hn0 : n0 = n := by simp [n0, size, hsq.1]
      have hlen : (range 0 n0).length = n := by rw [range_length]; omega
      simp only [hlen] at hbt hdd hcost
      refine ⟨?_, by omega⟩
      rw [hdet, det_triangular hbt, hdd]
      simp only [D1, S1, toM]
      congr 1
      exact (Finset.prod_range (fun i => z ((r.2.1[i]!)[i]!)))
    · have : r.1 = none := hx'; rw [this] at hv'; simp at hv'
  all_goals simp

/-- The `n × m` matrix of the rows `a`. -/
def toR (z : T → F) (n m : Nat) (a : Array (Array T)) : Matrix (Fin n) (Fin m) F := fun i j => z ((a[i.val]!)[j.val]!)

def toV (z : T → F) (n : Nat) (b : Array T) : Fin n → F := fun i => z (b[i.val]!)

/-- `a` has `n` rows of length `m`. -/
def Rect (n m : Nat) (a : Array (Array T)) : Prop := a.size = n ∧ ∀ i < n, (a[i]!).size = m

/-- Same solutions. -/
def SolEq (z : T → F) (n m : Nat) (A0 : Array (Array T)) (b0 : Array T) (a : Array (Array T)) (b : Array T) : Prop :=
  ∀ x : Fin m → F, (toR z n m A0) *ᵥ x = toV z n b0 ↔ (toR z n m a) *ᵥ x = toV z n b

/-- Reduced echelon form on the first `c` columns with `rk` pivots `piv`. -/
def Ech (z : T → F) (n : Nat) (a : Array (Array T)) (piv : Array Int) (rk c : Nat) : Prop :=
  (∀ i < rk, 0 ≤ piv[i]! ∧ (piv[i]!).toNat < c) ∧ (∀ i j, i < j → j < rk → piv[i]! < piv[j]!) ∧
  (∀ i < rk, ∀ i' < n, z ((a[i']!)[(piv[i]!).toNat]!) = if i' = i then 1 else 0) ∧
  (∀ i, rk ≤ i → i < n → ∀ j < c, z ((a[i]!)[j]!) = 0)

/-- The elimination loop state. -/
def SInv (z : T → F) (n m : Nat) (A0 : Array (Array T)) (b0 : Array T)
    (w : Array (Array T) × Array T × Array Int × Int × Int) : Prop :=
  Rect n m w.1 ∧ w.2.1.size = n ∧ w.2.2.1.size = w.2.2.2.1.toNat ∧ 0 ≤ w.2.2.2.1 ∧ w.2.2.2.1 ≤ n ∧
    w.2.2.2.1 ≤ w.2.2.2.2 ∧ w.2.2.2.2 ≤ m ∧ SolEq z n m A0 b0 w.1 w.2.1 ∧
    Ech z n w.1 w.2.2.1 w.2.2.2.1.toNat w.2.2.2.2.toNat

/-- Normalising row `rk` by `s` on columns `c ≤ j < k`. -/
def NR (z : T → F) (n m : Nat) (A : Array (Array T)) (rk c k : Nat) (s : F) (w : Array (Array T)) : Prop :=
  w.size = n ∧ (∀ i, i ≠ rk → w[i]! = A[i]!) ∧ (w[rk]!).size = m ∧
    ∀ j < m, z ((w[rk]!)[j]!) = if c ≤ j ∧ j < k then z ((A[rk]!)[j]!) * s else z ((A[rk]!)[j]!)

/-- Clearing column `c` in rows `< r` other than `rk`; columns `< c` and row `rk` are kept. -/
def EInv (z : T → F) (n m : Nat) (An : Array (Array T)) (bn : Array T) (rk c r : Nat)
    (w : Array (Array T) × Array T) : Prop :=
  Rect n m w.1 ∧ w.2.size = n ∧ SolEq z n m An bn w.1 w.2 ∧ w.1[rk]! = An[rk]! ∧ w.2[rk]! = bn[rk]! ∧
    (∀ r' < r, r' ≠ rk → z ((w.1[r']!)[c]!) = 0) ∧ (∀ i < n, ∀ j < c, z ((w.1[i]!)[j]!) = z ((An[i]!)[j]!))

/-- Row operation on row `r` with row `rk`, columns `c ≤ j < k` done. -/
def KR (z : T → F) (n m : Nat) (w0 : Array (Array T)) (c rk r k : Nat) (fz : F) (w : Array (Array T)) : Prop :=
  w.size = n ∧ (∀ i, i ≠ r → w[i]! = w0[i]!) ∧ (w[r]!).size = m ∧
    ∀ j < m, z ((w[r]!)[j]!) = if c ≤ j ∧ j < k then z ((w0[r]!)[j]!) - fz * z ((w0[rk]!)[j]!) else z ((w0[r]!)[j]!)

theorem toR_swap (z : T → F) {n m : Nat} {a : Array (Array T)} (ha : a.size = n) {p c : Nat} (hp : p < n) (hc : c < n) :
    toR z n m (set (set a (p : Int) (get a (c : Int))) (c : Int) (get a (p : Int))) =
      (toR z n m a).submatrix (Equiv.swap (⟨p, hp⟩ : Fin n) ⟨c, hc⟩) id := by
  funext i j
  simp only [toR, submatrix_apply, id]
  rw [swap_rows ha hp hc]
  by_cases e1 : i.val = c
  · have : Equiv.swap (⟨p, hp⟩ : Fin n) ⟨c, hc⟩ i = ⟨p, hp⟩ := by
      rw [show i = ⟨c, hc⟩ from Fin.ext e1]; exact Equiv.swap_apply_right _ _
    simp [e1, this]
  · by_cases e2 : i.val = p
    · have : Equiv.swap (⟨p, hp⟩ : Fin n) ⟨c, hc⟩ i = ⟨c, hc⟩ := by
        rw [show i = ⟨p, hp⟩ from Fin.ext e2]; exact Equiv.swap_apply_left _ _
      have hpc : p ≠ c := by omega
      simp [e1, e2, this, hpc]
    · have : Equiv.swap (⟨p, hp⟩ : Fin n) ⟨c, hc⟩ i = i := by
        apply Equiv.swap_apply_of_ne_of_ne <;> intro h <;> simp_all [Fin.ext_iff]
      simp [e1, e2, this]

theorem toV_swap (z : T → F) {n : Nat} {b : Array T} (hb : b.size = n) {p c : Nat} (hp : p < n) (hc : c < n) :
    toV z n (set (set b (p : Int) (get b (c : Int))) (c : Int) (get b (p : Int))) =
      toV z n b ∘ (Equiv.swap (⟨p, hp⟩ : Fin n) ⟨c, hc⟩) := by
  funext i
  simp only [toV, Function.comp_apply]
  have h1 : (p : Int).toNat < b.size := by simp; omega
  have h2 : (c : Int).toNat < (set b (p : Int) (get b (c : Int))).size := by simp [set]; omega
  rw [getElemBang_set _ _ _ _ h2, getElemBang_set _ _ _ _ h1]
  simp only [Int.toNat_natCast, get]
  by_cases e1 : i.val = c
  · have : Equiv.swap (⟨p, hp⟩ : Fin n) ⟨c, hc⟩ i = ⟨p, hp⟩ := by
      rw [show i = ⟨c, hc⟩ from Fin.ext e1]; exact Equiv.swap_apply_right _ _
    simp [e1, this]
  · by_cases e2 : i.val = p
    · have : Equiv.swap (⟨p, hp⟩ : Fin n) ⟨c, hc⟩ i = ⟨c, hc⟩ := by
        rw [show i = ⟨p, hp⟩ from Fin.ext e2]; exact Equiv.swap_apply_left _ _
      have hpc : p ≠ c := by omega
      simp [e1, e2, this, hpc]
    · have : Equiv.swap (⟨p, hp⟩ : Fin n) ⟨c, hc⟩ i = i := by
        apply Equiv.swap_apply_of_ne_of_ne <;> intro h <;> simp_all [Fin.ext_iff]
      simp [e1, e2, this]

/-- Swapping rows `p` and `rk` (both at least `rk`) keeps the state invariant facts. -/
theorem sinv_swap (z : T → F) {n m : Nat} {A0 a : Array (Array T)} {b0 b : Array T} {piv : Array Int} {rk c p : Nat}
    (hR : Rect n m a) (hb : b.size = n) (hp : p < n) (hrk : rk ≤ p) (hsol : SolEq z n m A0 b0 a b)
    (hE : Ech z n a piv rk c) :
    let a' := set (set a (p : Int) (get a (rk : Int))) (rk : Int) (get a (p : Int))
    let b' := set (set b (p : Int) (get b (rk : Int))) (rk : Int) (get b (p : Int))
    Rect n m a' ∧ b'.size = n ∧ SolEq z n m A0 b0 a' b' ∧ Ech z n a' piv rk c ∧
      a'[rk]! = a[p]! := by
  intro a' b'
  obtain ⟨hs1, hs2⟩ := hR
  have hrkn : rk < n := by omega
  have hsw := swap_rows hs1 hp hrkn
  refine ⟨⟨by simp [a', set, hs1], fun i hi => ?_⟩, by simp [b', set, hb], fun x => ?_, ?_, by rw [show a' = set (set a (p : Int) (get a (rk : Int))) (rk : Int) (get a (p : Int)) from rfl, hsw]; simp⟩
  · simp only [a', hsw]; split
    · exact hs2 p hp
    · split
      · exact hs2 rk hrkn
      · exact hs2 i hi
  · rw [hsol x, sol_swap (toR z n m a) (toV z n b) ⟨p, hp⟩ ⟨rk, hrkn⟩ x, ← toR_swap z hs1 hp hrkn, ← toV_swap z hb hp hrkn]
  · obtain ⟨e1, e2, e3, e4⟩ := hE
    refine ⟨e1, e2, fun i hi i' hi' => ?_, fun i h1 h2 j hj => ?_⟩
    · simp only [a', hsw]
      split
      · rename_i h; rw [e3 i hi p hp, h]; simp only [show p ≠ i by omega, show rk ≠ i by omega, if_false]
      · split
        · rename_i h1 h2; rw [e3 i hi rk hrkn, h2]
          simp only [show rk ≠ i by omega, show p ≠ i by omega, if_false]
        · exact e3 i hi i' hi'
    · simp only [a', hsw]
      split
      · exact e4 p hrk hp j hj
      · split
        · exact e4 rk (le_refl _) hrkn j hj
        · exact e4 i h1 h2 j hj

theorem nr_step (z : T → F) (hz : Rep z) {n m : Nat} {A w : Array (Array T)} {rk c k : Nat} {inv : T}
    (hN : NR z n m A rk c k (z inv) w) (hk : k < m) (hrk : rk < n) (hck : c ≤ k) :
    NR z n m A rk c (k + 1) (z inv)
      (set w (rk : Int) (set (get w (rk : Int)) (k : Int) (get (get w (rk : Int)) (k : Int) * inv))) := by
  obtain ⟨h1, h2, h3, h4⟩ := hN
  have hrs : (rk : Int).toNat < w.size := by simp; omega
  have hks : (k : Int).toNat < (get w (rk : Int)).size := by simp [get]; omega
  refine ⟨by simp [set, h1], fun i hi => ?_, ?_, fun j hj => ?_⟩
  · rw [getElemBang_set _ _ _ _ hrs]; simp only [Int.toNat_natCast, if_neg hi]; exact h2 i hi
  · rw [getElemBang_set _ _ _ _ hrs]; simp [set, get, h3]
  · rw [getElemBang_set _ _ _ _ hrs]; simp only [Int.toNat_natCast, if_true]
    rw [getElemBang_set _ _ _ _ hks]; simp only [Int.toNat_natCast]
    by_cases e : j = k
    · subst e
      simp only [if_true, get, Int.toNat_natCast, hz.mul]
      rw [h4 j hj]; simp; intro h; omega
    · simp only [if_neg e, get, Int.toNat_natCast]
      rw [h4 j hj]
      by_cases e2 : c ≤ j ∧ j < k
      · simp only [e2, show c ≤ j ∧ j < k + 1 by omega, if_true, and_self]
      · simp only [e2, show ¬(c ≤ j ∧ j < k + 1) by omega, if_false]

theorem kr_step (z : T → F) (hz : Rep z) {n m : Nat} {w0 w : Array (Array T)} {c rk r k : Nat} {f : T}
    (hK : KR z n m w0 c rk r k (z f) w) (hk : k < m) (hr : r < n) (hrk : rk < n) (hne : rk ≠ r) (hck : c ≤ k) :
    KR z n m w0 c rk r (k + 1) (z f)
      (set w (r : Int) (set (get w (r : Int)) (k : Int) (get (get w (r : Int)) (k : Int) - f * get (get w (rk : Int)) (k : Int)))) := by
  obtain ⟨h1, h2, h3, h4⟩ := hK
  have hrs : (r : Int).toNat < w.size := by simp; omega
  have hks : (k : Int).toNat < (get w (r : Int)).size := by simp [get]; omega
  refine ⟨by simp [set, h1], fun i hi => ?_, ?_, fun j hj => ?_⟩
  · rw [getElemBang_set _ _ _ _ hrs]; simp only [Int.toNat_natCast, if_neg hi]; exact h2 i hi
  · rw [getElemBang_set _ _ _ _ hrs]; simp [set, get, h3]
  · rw [getElemBang_set _ _ _ _ hrs]; simp only [Int.toNat_natCast, if_true]
    rw [getElemBang_set _ _ _ _ hks]; simp only [Int.toNat_natCast]
    by_cases e : j = k
    · subst e
      simp only [if_true, get, Int.toNat_natCast, hz.sub, hz.mul]
      rw [h4 j hj, h2 rk hne]
      simp; intro h; omega
    · simp only [if_neg e, get, Int.toNat_natCast]
      rw [h4 j hj]
      by_cases e2 : c ≤ j ∧ j < k
      · simp only [e2, show c ≤ j ∧ j < k + 1 by omega, if_true, and_self]
      · simp only [e2, show ¬(c ≤ j ∧ j < k + 1) by omega, if_false]

theorem toR_rowop (z : T → F) {n m : Nat} {b b' : Array (Array T)} {r c : Nat} (hr : r < n) (hc : c < n) (f : F)
    (hrows : ∀ i, i ≠ r → b'[i]! = b[i]!)
    (hrow : ∀ k < m, z (b'[r]!)[k]! = z (b[r]!)[k]! + f * z (b[c]!)[k]!) :
    toR z n m b' = (toR z n m b).updateRow ⟨r, hr⟩ (toR z n m b ⟨r, hr⟩ + f • toR z n m b ⟨c, hc⟩) := by
  funext i j
  simp only [toR, updateRow_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  by_cases e : i = ⟨r, hr⟩
  · subst e; simp only [if_true]; exact hrow j.val j.isLt
  · rw [if_neg e, hrows i.val (fun h => e (Fin.ext h))]

theorem toR_scale (z : T → F) {n m : Nat} {b b' : Array (Array T)} {r : Nat} (hr : r < n) (s : F)
    (hrows : ∀ i, i ≠ r → b'[i]! = b[i]!) (hrow : ∀ k < m, z (b'[r]!)[k]! = s * z (b[r]!)[k]!) :
    toR z n m b' = (toR z n m b).updateRow ⟨r, hr⟩ (s • toR z n m b ⟨r, hr⟩) := by
  funext i j
  simp only [toR, updateRow_apply, Pi.smul_apply, smul_eq_mul]
  by_cases e : i = ⟨r, hr⟩
  · subst e; simp only [if_true]; exact hrow j.val j.isLt
  · rw [if_neg e, hrows i.val (fun h => e (Fin.ext h))]

theorem toV_set (z : T → F) {n : Nat} {b : Array T} (hb : b.size = n) {r : Nat} (hr : r < n) (x : T) :
    toV z n (set b (r : Int) x) = Function.update (toV z n b) ⟨r, hr⟩ (z x) := by
  funext i
  simp only [toV]
  rw [getElemBang_set _ _ _ _ (by simp; omega)]
  by_cases e : i = ⟨r, hr⟩
  · subst e; simp
  · rw [Function.update_of_ne e]; simp only [Int.toNat_natCast]; rw [if_neg (fun h => e (Fin.ext h))]; rfl

theorem norm_done (z : T → F) (hz : Rep z) {n m : Nat} {As w : Array (Array T)} {bs : Array T} {rk c : Nat} {inv : T}
    (hR : Rect n m As) (hb : bs.size = n) (hrk : rk < n) (hN : NR z n m As rk c m (z inv) w) (hs : z inv ≠ 0)
    (hzero : ∀ j < c, z ((As[rk]!)[j]!) = 0) :
    Rect n m w ∧ SolEq z n m As bs w (set bs (rk : Int) (get bs (rk : Int) * inv)) ∧ (∀ i, i ≠ rk → w[i]! = As[i]!) ∧
      (∀ j < m, z ((w[rk]!)[j]!) = z inv * z ((As[rk]!)[j]!)) := by
  obtain ⟨h1, h2, h3, h4⟩ := hN
  have hrow : ∀ j < m, z ((w[rk]!)[j]!) = z inv * z ((As[rk]!)[j]!) := by
    intro j hj; rw [h4 j hj]
    split
    · ring
    · have : z ((As[rk]!)[j]!) = 0 := hzero j (by omega)
      rw [this]; ring
  refine ⟨⟨h1, fun i hi => ?_⟩, fun x => ?_, h2, hrow⟩
  · by_cases e : i = rk
    · rw [e]; exact h3
    · rw [h2 i e]; exact hR.2 i hi
  · rw [toR_scale z (b := As) (b' := w) hrk (z inv) h2 hrow, toV_set z hb hrk]
    simp only [get, hz.mul, Int.toNat_natCast]
    rw [sol_scale (toR z n m As) (toV z n bs) ⟨rk, hrk⟩ hs x]
    simp only [toV, mul_comm]

theorem elim_step (z : T → F) (hz : Rep z) {n m : Nat} {An w w' : Array (Array T)} {bn wb : Array T} {rk c r : Nat} {f : T}
    (hE : EInv z n m An bn rk c r (w, wb)) (hr : r < n) (hne : rk ≠ r) (hrk : rk < n) (hc : c < m)
    (hK : KR z n m w c rk r m (z f) w') (hf : f = get (get w (r : Int)) (c : Int)) (hpiv1 : z ((An[rk]!)[c]!) = 1)
    (hzero : ∀ j < c, z ((An[rk]!)[j]!) = 0) :
    EInv z n m An bn rk c (r + 1) (w', set wb (r : Int) (get wb (r : Int) - f * get wb (rk : Int))) := by
  obtain ⟨⟨hs1, hs2⟩, hbs, hsol, hwrk, hbrk, hclr, hcols⟩ := hE
  simp only at hs1 hs2 hbs hsol hwrk hbrk hclr hcols
  obtain ⟨k1, k2, k3, k4⟩ := hK
  have hrow : ∀ k < m, z ((w'[r]!)[k]!) = z ((w[r]!)[k]!) + (-z f) * z ((w[rk]!)[k]!) := by
    intro k hk
    rw [k4 k hk]
    by_cases e : c ≤ k ∧ k < m
    · rw [if_pos e]; ring
    · rw [if_neg e]
      have : z ((w[rk]!)[k]!) = 0 := by rw [hwrk]; exact hzero k (by omega)
      rw [this]; ring
  refine ⟨⟨k1, fun i hi => ?_⟩, by simp [set, hbs], fun x => ?_, by rw [k2 rk hne]; exact hwrk, ?_,
    fun r' hr' hne' => ?_, fun i hi j hj => ?_⟩
  · by_cases e : i = r
    · rw [e]; exact k3
    · rw [k2 i e]; exact hs2 i hi
  · rw [hsol x, toR_rowop z (b := w) (b' := w') hr hrk (-z f) k2 hrow, toV_set z hbs hr]
    simp only [get, hz.sub, hz.mul, Int.toNat_natCast]
    rw [sol_rowop (toR z n m w) (toV z n wb) (r := ⟨r, hr⟩) (q := ⟨rk, hrk⟩) (by simp [Fin.ext_iff]; omega) (-z f) x]
    simp only [toV, sub_eq_add_neg, neg_mul]
  · rw [getElemBang_set _ _ _ _ (by simp only [Int.toNat_natCast]; omega)]; simp only [Int.toNat_natCast, if_neg hne]; exact hbrk
  · by_cases e : r' = r
    · subst e
      rw [hrow c hc, hwrk, hpiv1, hf]; simp [get]
    · rw [k2 r' e]; exact hclr r' (by omega) hne'
  · by_cases e : i = r
    · subst e
      rw [k4 j (by omega), if_neg (by omega)]; exact hcols i hi j hj
    · rw [k2 i e]; exact hcols i hi j hj

theorem elim_skip (z : T → F) {n m : Nat} {An : Array (Array T)} {bn : Array T} {rk c r : Nat}
    {w : Array (Array T) × Array T} (hE : EInv z n m An bn rk c r w) (hr : r = rk) :
    EInv z n m An bn rk c (r + 1) w := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hE
  exact ⟨h1, h2, h3, h4, h5, fun r' hr' hne => h6 r' (by omega) hne, h7⟩

theorem no_pivot (z : T → F) {n m : Nat} {A0 a : Array (Array T)} {b0 b : Array T} {piv : Array Int} {rk c : Int}
    (hS : SInv z n m A0 b0 (a, b, piv, rk, c)) (hc : c < m)
    (hz : ∀ q : Nat, rk.toNat ≤ q → q < n → z ((a[q]!)[c.toNat]!) = 0) :
    SInv z n m A0 b0 (a, b, piv, rk, c + 1) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, e1, e2, e3, e4⟩ := hS
  refine ⟨h1, h2, h3, h4, h5, by simp only at h6 ⊢; omega, by simp only at h7 ⊢; omega, h8,
    fun i hi => ⟨(e1 i hi).1, by have := (e1 i hi).2; simp only at this ⊢; omega⟩, e2, e3, fun i hi1 hi2 j hj => ?_⟩
  simp only at hj hi1 hi2 ⊢
  by_cases e : j = c.toNat
  · rw [e]; exact hz i hi1 hi2
  · exact e4 i hi1 hi2 j (by simp only at h6 ⊢; omega)

theorem col_done (z : T → F) {n m : Nat} {A0 As An w : Array (Array T)} {b0 bs bn wb : Array T} {piv : Array Int}
    {rk c : Nat} {s : F} (hcm : c < m) (hrkn : rk < n) (hrkc : rk ≤ c) (hpsz : piv.size = rk)
    (hsolS : SolEq z n m A0 b0 As bs) (hES : Ech z n As piv rk c)
    (hAnRows : ∀ i, i ≠ rk → An[i]! = As[i]!) (hAnRow : ∀ j < m, z ((An[rk]!)[j]!) = s * z ((As[rk]!)[j]!))
    (hs : s * z ((As[rk]!)[c]!) = 1) (hsolN : SolEq z n m As bs An bn) (hE : EInv z n m An bn rk c n (w, wb)) :
    SInv z n m A0 b0 (w, wb, piv.push (c : Int), (rk : Int) + 1, (c : Int) + 1) := by
  obtain ⟨hRw, hbw, hsolE, hwrk, -, hclr, hcols⟩ := hE
  simp only at hRw hbw hsolE hwrk hclr hcols
  obtain ⟨e1, e2, e3, e4⟩ := hES
  have hpush : ∀ i, i < rk + 1 → (piv.push (c : Int))[i]! = if i < rk then piv[i]! else (c : Int) := by
    intro i hi; rw [getElemBang_push, hpsz]
    by_cases h : i < rk
    · simp [h]
    · simp [h, show i = rk by omega]
  have hnat : ((rk : Int) + 1).toNat = rk + 1 := by omega
  have hnatc : ((c : Int) + 1).toNat = c + 1 := by omega
  simp only [SInv, hnat, hnatc]
  refine ⟨hRw, hbw, by simp [hpsz], by omega, by omega, by omega, by omega,
    fun x => (hsolS x).trans ((hsolN x).trans (hsolE x)), ?_⟩
  refine ⟨fun i hi => ?_, fun i j hij hj => ?_, fun i hi i' hi' => ?_, fun i hi1 hi2 j hj => ?_⟩
  · rw [hpush i hi]; split
    · have := e1 i (by omega); omega
    · omega
  · rw [hpush i (by omega), hpush j hj, if_pos (show i < rk by omega)]; split
    · exact e2 i j hij (by assumption)
    · have := e1 i (by omega); omega
  · rw [hpush i hi]; split
    · rename_i hir
      obtain ⟨p0, p1⟩ := e1 i hir
      rw [hcols i' hi' _ p1]
      by_cases e : i' = rk
      · subst e; rw [hAnRow _ (by omega), e4 i' (le_refl _) hi' _ p1, mul_zero, if_neg (by omega)]
      · rw [hAnRows i' e]; exact e3 i hir i' hi'
    · have hirk : i = rk := by omega
      simp only [Int.toNat_natCast, hirk]
      by_cases e : i' = rk
      · subst e; rw [hwrk, hAnRow c hcm, hs, if_pos rfl]
      · rw [hclr i' hi' e, if_neg e]
  · by_cases e : j = c
    · subst e; exact hclr i hi2 (by omega)
    · rw [hcols i hi2 j (by omega), hAnRows i (by omega)]; exact e4 i (by omega) hi2 j (by omega)

theorem nosol (z : T → F) {n m : Nat} {a : Array (Array T)} {b : Array T} {piv : Array Int} {rk r : Nat}
    (hE : Ech z n a piv rk m) (hr1 : rk ≤ r) (hr2 : r < n) (hb : z (b[r]!) ≠ 0) :
    ¬ ∃ x : Fin m → F, (toR z n m a) *ᵥ x = toV z n b := by
  rintro ⟨x, hx⟩
  have := congrFun hx ⟨r, hr2⟩
  simp only [mulVec, dotProduct, toR, toV] at this
  rw [Finset.sum_eq_zero (fun j _ => by rw [hE.2.2.2 r hr1 hr2 j.val j.isLt, zero_mul])] at this
  exact hb this.symm

/-- The solution: `b[i]` at pivot column `piv[i]`, `0` elsewhere. -/
def solX (z : T → F) (m : Nat) (b : Array T) (piv : Array Int) (rk : Nat) : Fin m → F :=
  fun j => ∑ i ∈ Finset.range rk, if j.val = (piv[i]!).toNat then z (b[i]!) else 0

theorem sol_ok (z : T → F) {n m : Nat} {a : Array (Array T)} {b : Array T} {piv : Array Int} {rk c : Nat}
    (hE : Ech z n a piv rk c) (hcm : c ≤ m) (hzero : ∀ r, rk ≤ r → r < n → z (b[r]!) = 0) :
    (toR z n m a) *ᵥ (solX z m b piv rk) = toV z n b := by
  funext i
  simp only [mulVec, dotProduct, toR, toV, solX, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ k ∈ Finset.range rk, (∑ j : Fin m, z ((a[i.val]!)[j.val]!) *
      (if j.val = (piv[k]!).toNat then z (b[k]!) else 0)) = z ((a[i.val]!)[(piv[k]!).toNat]!) * z (b[k]!) := by
    intro k hk; simp at hk
    have hpk : (piv[k]!).toNat < m := by have := (hE.1 k hk).2; omega
    rw [Finset.sum_eq_single ⟨(piv[k]!).toNat, hpk⟩]
    · simp
    · intro j _ hj; rw [if_neg (fun h => hj (Fin.ext h)), mul_zero]
    · simp
  rw [Finset.sum_congr rfl hterm]
  have hdelta : ∀ k ∈ Finset.range rk, z ((a[i.val]!)[(piv[k]!).toNat]!) * z (b[k]!) =
      if i.val = k then z (b[k]!) else 0 := by
    intro k hk; simp at hk
    rw [hE.2.2.1 k hk i.val i.isLt]; split <;> simp
  rw [Finset.sum_congr rfl hdelta, Finset.sum_ite_eq]
  split
  · rename_i h; simp at h; rfl
  · rename_i h; simp at h; rw [hzero i.val h i.isLt]

theorem m0_eq {n m : Nat} {a : Array (Array T)} (hR : Rect n m a) (hn0 : n = 0 → m = 0) :
    (if decide (size a = 0) = true then 0 else size (get a 0)) = (m : Int) := by
  by_cases h : n = 0
  · have : size a = 0 := by simp [size, hR.1, h]
    simp [this, hn0 h]
  · have : size a ≠ 0 := by simp [size, hR.1, h]
    rw [if_neg (by simpa using this)]
    have h2 := hR.2 0 (by omega)
    simp only [size, get]; simp; omega

theorem pivot_facts (z : T → F) (hz : Rep z) {n m : Nat} {A0 A R : Array (Array T)} {b0 B : Array T} {P : Array Int}
    {rk c p : Nat} {inv : T}
    (hRA : Rect n m A) (hB : B.size = n) (hsol : SolEq z n m A0 b0 A B) (hE : Ech z n A P rk c)
    (hcm : c < m) (hp1 : rk ≤ p) (hp2 : p < n) (hpiv : z ((A[p]!)[c]!) ≠ 0)
    (hinv : inv = 1 / get (get (set (set A (p : Int) (get A (rk : Int))) (rk : Int) (get A (p : Int))) (rk : Int)) (c : Int))
    (hN : NR z n m (set (set A (p : Int) (get A (rk : Int))) (rk : Int) (get A (p : Int))) rk c m (z inv) R) :
    let A3 := set (set A (p : Int) (get A (rk : Int))) (rk : Int) (get A (p : Int))
    let B3 := set (set B (p : Int) (get B (rk : Int))) (rk : Int) (get B (p : Int))
    let B4 := set B3 (rk : Int) (get B3 (rk : Int) * inv)
    Rect n m A3 ∧ B3.size = n ∧ SolEq z n m A0 b0 A3 B3 ∧ Ech z n A3 P rk c ∧
      Rect n m R ∧ B4.size = n ∧ SolEq z n m A3 B3 R B4 ∧ (∀ i, i ≠ rk → R[i]! = A3[i]!) ∧
      (∀ j < m, z ((R[rk]!)[j]!) = z inv * z ((A3[rk]!)[j]!)) ∧ z inv * z ((A3[rk]!)[c]!) = 1 ∧
      z ((R[rk]!)[c]!) = 1 ∧ (∀ j < c, z ((R[rk]!)[j]!) = 0) ∧ (∀ j < c, z ((A3[rk]!)[j]!) = 0) := by
  intro A3 B3 B4
  obtain ⟨h1, h2, h3, h4, h5⟩ := sinv_swap z hRA hB hp2 hp1 hsol hE
  have hrkn : rk < n := by omega
  have hpiv3 : z ((A3[rk]!)[c]!) ≠ 0 := by
    show z (((set (set A (p : Int) (get A (rk : Int))) (rk : Int) (get A (p : Int)))[rk]!)[c]!) ≠ 0
    rw [h5]; exact hpiv
  have hzinv : z inv = (z ((A3[rk]!)[c]!))⁻¹ := by rw [hinv]; simp only [get, Int.toNat_natCast]; exact hz.div1 _ hpiv3
  have hs : z inv ≠ 0 := by rw [hzinv]; exact inv_ne_zero hpiv3
  have hz3 : ∀ j < c, z ((A3[rk]!)[j]!) = 0 := fun j hj => h4.2.2.2 rk (le_refl _) hrkn j hj
  obtain ⟨g1, g2, g3, g4⟩ := norm_done z hz h1 h2 hrkn hN hs hz3
  have hone : z inv * z ((A3[rk]!)[c]!) = 1 := by rw [hzinv]; exact inv_mul_cancel₀ hpiv3
  refine ⟨h1, h2, h3, h4, g1, by show (set B3 (rk : Int) (get B3 (rk : Int) * inv)).size = n; simp only [set, Array.size_set!]; exact h2, g2, g3, g4, hone, by rw [g4 c hcm]; exact hone,
    fun j hj => by rw [g4 j (by omega), hz3 j hj, mul_zero], hz3⟩

theorem pivot_factsI (z : T → F) (hz : Rep z) {n m : Nat} {A0 A R : Array (Array T)} {b0 B : Array T} {P : Array Int}
    {rk c p : Int} {inv : T} (h0 : 0 ≤ rk) (hc0 : 0 ≤ c)
    (hRA : Rect n m A) (hB : B.size = n) (hsol : SolEq z n m A0 b0 A B) (hE : Ech z n A P rk.toNat c.toNat)
    (hcm : c < m) (hp1 : rk ≤ p) (hp2 : p < n) (hpiv : z ((A[p.toNat]!)[c.toNat]!) ≠ 0)
    (hinv : inv = 1 / get (get (set (set A p (get A rk)) rk (get A p)) rk) c)
    (hN : NR z n m (set (set A p (get A rk)) rk (get A p)) rk.toNat c.toNat m (z inv) R) :
    let A3 := set (set A p (get A rk)) rk (get A p)
    let B3 := set (set B p (get B rk)) rk (get B p)
    let B4 := set B3 rk (get B3 rk * inv)
    Rect n m A3 ∧ B3.size = n ∧ SolEq z n m A0 b0 A3 B3 ∧ Ech z n A3 P rk.toNat c.toNat ∧
      Rect n m R ∧ B4.size = n ∧ SolEq z n m A3 B3 R B4 ∧ (∀ i, i ≠ rk.toNat → R[i]! = A3[i]!) ∧
      (∀ j < m, z ((R[rk.toNat]!)[j]!) = z inv * z ((A3[rk.toNat]!)[j]!)) ∧ z inv * z ((A3[rk.toNat]!)[c.toNat]!) = 1 ∧
      z ((R[rk.toNat]!)[c.toNat]!) = 1 ∧ (∀ j < c.toNat, z ((R[rk.toNat]!)[j]!) = 0) ∧
      (∀ j < c.toNat, z ((A3[rk.toNat]!)[j]!) = 0) := by
  obtain ⟨k, rfl⟩ : ∃ k : Nat, rk = k := ⟨rk.toNat, by omega⟩
  obtain ⟨cc, rfl⟩ : ∃ cc : Nat, c = cc := ⟨c.toNat, by omega⟩
  obtain ⟨pp, rfl⟩ : ∃ pp : Nat, p = pp := ⟨p.toNat, by omega⟩
  simp only [Int.toNat_natCast] at *
  exact pivot_facts z hz hRA hB hsol hE (by omega) (by omega) (by omega) hpiv hinv hN

theorem linear_solve_spec (z : T → F) (hz : Rep z) (a : Array (Array T)) (b : Array T) (n m : Nat) (hR : Rect n m a)
    (hb : b.size = n) (hn0 : n = 0 → m = 0) (hn : n < 2 ^ 31) (hm : m < 2 ^ 31) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.linear_solve a b
    ⦃⇓ r c => ⌜((r.size = m ∧ (toR z n m a) *ᵥ (fun j => z (r[j.val]!)) = toV z n b) ∨
        (r.size = 0 ∧ ¬ ∃ x : Fin m → F, (toR z n m a) *ᵥ x = toV z n b)) ∧
      c ≤ t0 + 2 + m * ((n + 2) * (m + 3)) + 2 * n + m⌝⦄ := by
  mvcgen [cp.linear_solve]
  case vc1.inv =>
    exact ⟨fun W c => ⌜SInv z n m a b W ∧ c ≤ t0 + 1 + W.2.2.2.2.toNat * ((n + 2) * (m + 3))⌝,
      fun W c => ⌜SInv z n m a b W ∧ ¬ (W.2.2.2.2 < m ∧ W.2.2.2.1 < n) ∧
        c ≤ t0 + 2 + W.2.2.2.2.toNat * ((n + 2) * (m + 3))⌝,
      fun W => ((m : Int) - W.2.2.2.2).toNat⟩
  case vc3.inv =>
    rename_i s0 h0 n0 m0 piv0 W A1 S1 B1 S2 P1 S3 RK C s1 hI hcond
    exact ⟨fun p c => ⌜RK ≤ p ∧ p ≤ n ∧ (∀ q : Nat, RK.toNat ≤ q → (q : Int) < p → z ((A1[q]!)[C.toNat]!) = 0) ∧
        c ≤ s1 + 1 + (p - RK).toNat⌝,
      fun p c => ⌜RK ≤ p ∧ p ≤ n ∧ (∀ q : Nat, RK.toNat ≤ q → (q : Int) < p → z ((A1[q]!)[C.toNat]!) = 0) ∧
        (p < n → z ((A1[p.toNat]!)[C.toNat]!) ≠ 0) ∧ c ≤ s1 + 2 + (p - RK).toNat⌝,
      fun p => ((n : Int) - p).toNat⟩
  case inv1 =>
    rename_i s0 h0 n0 m0 piv0 W A1 S1 B1 S2 P1 S3 RK C s1 hI hcond p jp hp t1 A2 A3 t2 B2 B3 INV s2 hpd
    exact ⇓⟨xs, w⟩ c => ⌜NR z n m A3 RK.toNat C.toNat (C.toNat + xs.prefix.length) (z INV) w ∧
      c ≤ s2 + xs.prefix.length⌝
  case inv2 =>
    rename_i s0 h0 n0 m0 piv0 W A1 S1 B1 S2 P1 S3 RK C s1 hI hcond p jp hp t1 A2 A3 t2 B2 B3 INV s2 hpd R B4 s3 hN
    exact ⇓⟨xs, w⟩ c => ⌜EInv z n m R B4 RK.toNat C.toNat xs.prefix.length w ∧
      c ≤ s3 + xs.prefix.length * (m + 1)⌝
  case inv3 =>
    rename_i s0 h0 n0 m0 piv0 W A1 S1 B1 S2 P1 S3 RK C s1 hI hcond p jp hp t1 A2 A3 t2 B2 B3 INV s2 hpd R B4 s3 hN
      pref cur suff hr2 W2 A4 B5 s4 hI2 hne f
    exact ⇓⟨xs, w⟩ c => ⌜KR z n m A4 C.toNat RK.toNat cur.toNat (C.toNat + xs.prefix.length) (z f) w ∧
      c ≤ s4 + 1 + xs.prefix.length⌝
  case inv4 =>
    rename_i s0 h0 n0 m0 piv0 R S1 B1 S2 P1 S3 RK s1 hdone
    exact ⇓⟨xs, w⟩ c => ⌜((w.1 = none ∧ ∀ i : Nat, RK.toNat ≤ i → i < RK.toNat + xs.prefix.length → z (B1[i]!) = 0) ∨
        (w.1 = some (List.toArray []) ∧ (¬ ∃ x : Fin m → F, (toR z n m a) *ᵥ x = toV z n b) ∧ xs.suffix = [])) ∧
      c ≤ s1 + xs.prefix.length⌝
  case inv5 =>
    rename_i s0 h0 n0 m0 piv0 R S1 B1 S2 P1 S3 RK s1 hdone r2 u s2 hchk X0
    exact ⇓⟨xs, x⟩ c => ⌜x.size = m ∧ (∀ j < m, z (x[j]!) =
        ∑ i ∈ Finset.range xs.prefix.length, if j = (P1[i]!).toNat then z (B1[i]!) else 0) ∧ c ≤ s2 + m + xs.prefix.length⌝
  case vc2.step.isTrue =>
    rename_i s0 h0 n0 m0 piv0 W A1 S1 B1 S2 P1 S3 RK C s hinv hcond
    have hn' : n0 = n := by simp [n0, size, hR.1]
    have hm' : m0 = m := m0_eq hR hn0
    obtain ⟨hS, hc⟩ := hinv
    have hcond' : ¬ (C < m0 ∧ RK < n0) := by intro h; simp at hcond; omega
    rw [hm', hn'] at hcond'
    exact ⟨hS, hcond', by simp only [C, S3, S2, S1] at hc ⊢; omega⟩
  case vc4.step.isTrue =>
    rename_i s0 h0 n0 m0 piv0 W A1 S1 B1 S2 P1 S3 RK C s1 hI hcond p s hinv hc2
    have hn' : n0 = n := by simp [n0, size, hR.1]
    obtain ⟨h1, h2, h3, h4⟩ := hinv
    refine ⟨h1, h2, h3, fun hpn => ?_, by omega⟩
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not] at hc2
    rcases hc2 with hc | hc
    · omega
    · intro hzero; apply hc
      simp only [A1, get]
      exact hz.inj _ _ (by rw [hzero, hz.zero])
  case vc5.step.isFalse =>
    rename_i s0 h0 n0 m0 piv0 W A1 S1 B1 S2 P1 S3 RK C s1 hI hcond p s hinv hc2 p'
    have hn' : n0 = n := by simp [n0, size, hR.1]
    obtain ⟨h1, h2, h3, h4⟩ := hinv
    have hc2' : (decide (p < n0) && decide (get (get A1 p) C = 0)) = true := by simpa using hc2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc2'
    obtain ⟨hpl, hpz⟩ := hc2'
    simp only [A1, get] at hpz
    refine ⟨⟨by omega, by omega, fun q hq1 hq2 => ?_, by omega⟩, by simp only [p']; omega⟩
    by_cases e : (q : Int) = p
    · have : q = p.toNat := by omega
      rw [this]; simp only [A1]; rw [hpz, hz.zero]
    · exact h3 q hq1 (by omega)
  case vc6.step.isFalse.pre =>
    rename_i s0 h0 n0 m0 piv0 W A1 S1 B1 S2 P1 S3 RK C s1 hI hcond
    have hn' : n0 = n := by simp [n0, size, hR.1]
    obtain ⟨hS, hc⟩ := hI
    obtain ⟨-, -, -, h4, h5, -⟩ := hS
    simp only [RK, S3, S2, S1] at h4 h5 ⊢
    refine ⟨⟨le_refl _, by omega, fun q hq1 hq2 => by omega, by simp⟩, ?_⟩
    simp [fuel]; have : (2:Nat) ^ 31 < 2 ^ 64 := by decide
    omega
  case vc19.pre =>
    rename_i s0 h0 n0 m0 piv0
    refine ⟨⟨⟨hR, hb, by simp [piv0], le_refl _, by simp, le_refl _, by simp, fun x => Iff.rfl,
      fun i hi => by simp at hi, fun i j _ hj => by simp at hj, fun i hi => by simp at hi, fun i _ _ j hj => by simp at hj⟩,
      by simp; omega⟩, ?_⟩
    simp [fuel]; have : (2:Nat) ^ 31 < 2 ^ 64 := by decide
    omega
  case vc8.step.isFalse.post.success.isTrue.pre =>
    rename_i s0 h0 n0 m0 piv0 W A1 S1 B1 S2 P1 S3 RK C s1 hI hcond p jp hp t1 A2 A3 t2 B2 B3 INV s2 hpd
    refine ⟨⟨?_, fun i _ => rfl, ?_, fun j hj => by simp⟩, by simp⟩
    · simp only [A3, A2, set]; simp
      have := hI.1.1.1; simp only [A1] at this ⊢; omega
    · have hn' : n0 = n := by simp [n0, size, hR.1]
      have hm' : m0 = m := m0_eq hR hn0
      have hc' : C < m0 ∧ RK < n0 := by simpa using hcond
      obtain ⟨d1, d2, -, -, -⟩ := hpd
      have hp' : p < n0 := by simpa using hp
      obtain ⟨⟨hra, hrb⟩, -, -, h4, h5, h6, h7, -⟩ := hI.1
      simp only [RK, C, S3, S2, S1] at h4 h5 h6 h7 hc' d1 d2 ⊢
      have hsw := swap_rows hra (p := p.toNat) (c := W.2.2.2.1.toNat) (by omega) (by omega)
      have e1 : A3 = set (set W.1 ((p.toNat : Nat) : Int) (get W.1 ((W.2.2.2.1.toNat : Nat) : Int)))
          ((W.2.2.2.1.toNat : Nat) : Int) (get W.1 ((p.toNat : Nat) : Int)) := by
        simp only [A3, A2, t1, A1, RK, S3, S2, S1, show ((p.toNat : Nat) : Int) = p by omega,
          show ((W.2.2.2.1.toNat : Nat) : Int) = W.2.2.2.1 by omega]
      rw [e1, hsw]; simp only [if_true]; exact hrb _ (by omega)
  case vc7.step =>
    rename_i s0 h0 n0 m0 piv0 W A1 S1 B1 S2 P1 S3 RK C s1 hI hcond p jp hp t1 A2 A3 t2 B2 B3 INV s2 hpd pref cur suff
      hr W' s hN a'
    have hn' : n0 = n := by simp [n0, size, hR.1]
    have hm' : m0 = m := m0_eq hR hn0
    have hc' : C < m0 ∧ RK < n0 := by simpa using hcond
    have hcur := range_cursor hr
    have hl : (pref.length : Int) < m0 - C := Int.lt_toNat.mp (range_prefix_length hr)
    obtain ⟨-, -, -, h4, h5, h6, h7, -⟩ := hI.1
    obtain ⟨hN, hcost⟩ := hN
    simp only [RK, C, S3, S2, S1] at h4 h5 h6 h7 hc' hcur hl hN ⊢
    have key := nr_step z hz hN (k := W.2.2.2.2.toNat + pref.length) (by omega) (by omega) (by omega)
    refine ⟨?_, by simp at hcost ⊢; omega⟩
    simp only [List.length_append, List.length_singleton, a']
    rw [show W.2.2.2.2.toNat + (pref.length + 1) = W.2.2.2.2.toNat + pref.length + 1 by omega]
    have e1 : ((W.2.2.2.2.toNat + pref.length : Nat) : Int) = cur := by omega
    have e2 : ((W.2.2.2.1.toNat : Nat) : Int) = W.2.2.2.1 := by omega
    rw [e1, e2] at key
    exact key
  case vc14.step.isFalse.post.success.isTrue.post.success.pre =>
    rename_i s0 h0 n0 m0 piv0 W A1 S1 B1 S2 P1 S3 RK C s1 hI hcond p jp hp t1 A2 A3 t2 B2 B3 INV s2 hpd R B4 s3 hN
    have hn' : n0 = n := by simp [n0, size, hR.1]
    have hm' : m0 = m := m0_eq hR hn0
    have hc' : C < m0 ∧ RK < n0 := by simpa using hcond
    have hp' : p < n0 := by simpa using hp
    obtain ⟨d1, d2, -, d4, d5⟩ := hpd
    have eRK : W.2.2.2.1 = RK := rfl
    have eC : W.2.2.2.2 = C := rfl
    have eA : W.1 = A1 := rfl
    have eB : W.2.1 = B1 := rfl
    have eP : W.2.2.1 = P1 := rfl
    obtain ⟨hRA, hBs, hPs, h4, h5, h6, h7, hsol, hE⟩ := hI.1
    simp only [eRK, eC, eA, eB, eP] at hRA hBs hPs h4 h5 h6 h7 hsol hE
    obtain ⟨hNR, hNc⟩ := hN
    have hlenN : (range C m0).length = m - C.toNat := by rw [range_length]; omega
    rw [hlenN, show C.toNat + (m - C.toNat) = m by omega] at hNR
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13⟩ :=
      pivot_factsI z hz (A0 := a) (b0 := b) h4 (by omega) hRA hBs hsol hE (by omega) d1 (by omega) (d4 (by omega)) rfl hNR
    exact ⟨⟨g5, g6, fun x => Iff.rfl, rfl, rfl, fun r' hr' => by simp at hr', fun i _ j _ => rfl⟩, by simp⟩
  case vc10.step.isTrue.pre =>
    rename_i s0 h0 n0 m0 piv0 W A1 S1 B1 S2 P1 S3 RK C s1 hI hcond p jp hp t1 A2 A3 t2 B2 B3 INV s2 hpd R B4 s3 hN
      pref cur suff hr2 W2 A4 B5 s4 hI2 hne f
    have hn' : n0 = n := by simp [n0, size, hR.1]
    have hcur := range_cursor hr2
    have hlr : (pref.length : Int) < n0 - 0 := Int.lt_toNat.mp (range_prefix_length hr2)
    obtain ⟨hEI, hc4⟩ := hI2
    obtain ⟨⟨hr1, hr2'⟩, -⟩ := hEI
    exact ⟨⟨hr1, fun i _ => rfl, hr2' _ (by omega), fun j hj => by simp⟩, by simp⟩
  case vc9.step =>
    rename_i s0 h0 n0 m0 piv0 W A1 S1 B1 S2 P1 S3 RK C s1 hI hcond p jp hp t1 A2 A3 t2 B2 B3 INV s2 hpd R B4 s3 hN
      pref cur suff hr2 W2 A4 B5 s4 hI2 hne f pref3 cur3 suff3 hr3 W3 s5 hK3 a'
    have hn' : n0 = n := by simp [n0, size, hR.1]
    have hm' : m0 = m := m0_eq hR hn0
    have hc' : C < m0 ∧ RK < n0 := by simpa using hcond
    have hp' : p < n0 := by simpa using hp
    obtain ⟨d1, d2, -, d4, d5⟩ := hpd
    have eRK : W.2.2.2.1 = RK := rfl
    have eC : W.2.2.2.2 = C := rfl
    have eA : W.1 = A1 := rfl
    have eB : W.2.1 = B1 := rfl
    have eP : W.2.2.1 = P1 := rfl
    obtain ⟨hRA, hBs, hPs, h4, h5, h6, h7, hsol, hE⟩ := hI.1
    simp only [eRK, eC, eA, eB, eP] at hRA hBs hPs h4 h5 h6 h7 hsol hE
    obtain ⟨hNR, hNc⟩ := hN
    have hlenN : (range C m0).length = m - C.toNat := by rw [range_length]; omega
    rw [hlenN, show C.toNat + (m - C.toNat) = m by omega] at hNR
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13⟩ :=
      pivot_factsI z hz (A0 := a) (b0 := b) h4 (by omega) hRA hBs hsol hE (by omega) d1 (by omega) (d4 (by omega)) rfl hNR
    have hcur := range_cursor hr2
    have hlr : (pref.length : Int) < n0 - 0 := Int.lt_toNat.mp (range_prefix_length hr2)
    obtain ⟨hEI, hc4⟩ := hI2
    have hcur3 := range_cursor hr3
    have hl3 : (pref3.length : Int) < m0 - C := Int.lt_toNat.mp (range_prefix_length hr3)
    obtain ⟨hK, hc5⟩ := hK3
    have hne' : RK ≠ cur := fun h => (by simpa using hne : ¬ cur = RK) h.symm
    have key := kr_step z hz hK (k := C.toNat + pref3.length) (by omega) (by omega) (by omega) (by omega) (by omega)
    refine ⟨?_, by simp at hc5 ⊢; omega⟩
    simp only [List.length_append, List.length_singleton, a', f]
    rw [show C.toNat + (pref3.length + 1) = C.toNat + pref3.length + 1 by omega]
    have e1 : ((C.toNat + pref3.length : Nat) : Int) = cur3 := by omega
    have e2 : ((cur.toNat : Nat) : Int) = cur := by omega
    have e3 : ((RK.toNat : Nat) : Int) = RK := by omega
    rw [e1, e2, e3] at key
    exact key
  case vc11.step.isTrue.post.success =>
    rename_i s0 h0 n0 m0 piv0 W A1 S1 B1 S2 P1 S3 RK C s1 hI hcond p jp hp t1 A2 A3 t2 B2 B3 INV s2 hpd R B4 s3 hN
      pref cur suff hr2 W2 A4 B5 s4 hI2 hne f r' b' s5 hK3
    have hn' : n0 = n := by simp [n0, size, hR.1]
    have hm' : m0 = m := m0_eq hR hn0
    have hc' : C < m0 ∧ RK < n0 := by simpa using hcond
    have hp' : p < n0 := by simpa using hp
    obtain ⟨d1, d2, -, d4, d5⟩ := hpd
    have eRK : W.2.2.2.1 = RK := rfl
    have eC : W.2.2.2.2 = C := rfl
    have eA : W.1 = A1 := rfl
    have eB : W.2.1 = B1 := rfl
    have eP : W.2.2.1 = P1 := rfl
    obtain ⟨hRA, hBs, hPs, h4, h5, h6, h7, hsol, hE⟩ := hI.1
    simp only [eRK, eC, eA, eB, eP] at hRA hBs hPs h4 h5 h6 h7 hsol hE
    obtain ⟨hNR, hNc⟩ := hN
    have hlenN : (range C m0).length = m - C.toNat := by rw [range_length]; omega
    rw [hlenN, show C.toNat + (m - C.toNat) = m by omega] at hNR
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13⟩ :=
      pivot_factsI z hz (A0 := a) (b0 := b) h4 (by omega) hRA hBs hsol hE (by omega) d1 (by omega) (d4 (by omega)) rfl hNR
    have hcur := range_cursor hr2
    have hlr : (pref.length : Int) < n0 - 0 := Int.lt_toNat.mp (range_prefix_length hr2)
    obtain ⟨hEI, hc4⟩ := hI2
    obtain ⟨hK, hc5⟩ := hK3
    have hne' : RK ≠ cur := fun h => (by simpa using hne : ¬ cur = RK) h.symm
    have hlenK : (range C m0).length = m - C.toNat := by rw [range_length]; omega
    rw [hlenK, show C.toNat + (m - C.toNat) = m by omega] at hK
    have eW : W2 = (A4, B5) := rfl
    rw [eW] at hEI
    replace hEI : EInv z n m R B4 RK.toNat C.toNat pref.length (A4, B5) := hEI
    rw [show pref.length = cur.toNat by omega] at hEI
    have key := elim_step z hz hEI (r := cur.toNat) (by omega) (by omega) (by omega) (by omega) hK
      (by simp only [f, show ((cur.toNat : Nat) : Int) = cur by omega, show ((C.toNat : Nat) : Int) = C by omega])
      g11 g12
    refine ⟨?_, ?_⟩
    · simp only [List.length_append, List.length_singleton, b']
      rw [show pref.length + 1 = cur.toNat + 1 by omega]
      rw [show ((cur.toNat : Nat) : Int) = cur by omega, show ((RK.toNat : Nat) : Int) = RK by omega] at key
      exact key
    · simp only [List.length_append, List.length_singleton] at hc4 hc5 ⊢
      rw [hlenK] at hc5
      rw [Nat.add_mul, Nat.one_mul]; omega
  case vc13.step.isFalse =>
    rename_i s0 h0 n0 m0 piv0 W A1 S1 B1 S2 P1 S3 RK C s1 hI hcond p jp hp t1 A2 A3 t2 B2 B3 INV s2 hpd R B4 s3 hN
      pref cur suff hr2 W2 A4 B5 s4 hI2 hne
    have hn' : n0 = n := by simp [n0, size, hR.1]
    have hcur := range_cursor hr2
    have hlr : (pref.length : Int) < n0 - 0 := Int.lt_toNat.mp (range_prefix_length hr2)
    obtain ⟨hEI, hc4⟩ := hI2
    have he : cur = RK := by simpa using hne
    refine ⟨?_, ?_⟩
    · simp only [List.length_append, List.length_singleton]
      exact elim_skip z hEI (by omega)
    · simp only [List.length_append, List.length_singleton] at hc4 ⊢
      rw [Nat.add_mul, Nat.one_mul]; omega
  case vc15.step.isFalse.post.success.isTrue.post.success.post.success =>
    rename_i s0 h0 n0 m0 piv0 W A1 S1 B1 S2 P1 S3 RK C s1 hI hcond p jp hp t1 A2 A3 t2 B2 B3 INV s2 hpd R B4 s3 hN
      r' a' b' s4 hI2 piv' rk' c'
    have hn' : n0 = n := by simp [n0, size, hR.1]
    have hm' : m0 = m := m0_eq hR hn0
    have hc' : C < m0 ∧ RK < n0 := by simpa using hcond
    have hp' : p < n0 := by simpa using hp
    obtain ⟨d1, d2, -, d4, d5⟩ := hpd
    have eRK : W.2.2.2.1 = RK := rfl
    have eC : W.2.2.2.2 = C := rfl
    have eA : W.1 = A1 := rfl
    have eB : W.2.1 = B1 := rfl
    have eP : W.2.2.1 = P1 := rfl
    obtain ⟨hRA, hBs, hPs, h4, h5, h6, h7, hsol, hE⟩ := hI.1
    simp only [eRK, eC, eA, eB, eP] at hRA hBs hPs h4 h5 h6 h7 hsol hE
    obtain ⟨hNR, hNc⟩ := hN
    have hlenN : (range C m0).length = m - C.toNat := by rw [range_length]; omega
    rw [hlenN, show C.toNat + (m - C.toNat) = m by omega] at hNR
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13⟩ :=
      pivot_factsI z hz (A0 := a) (b0 := b) h4 (by omega) hRA hBs hsol hE (by omega) d1 (by omega) (d4 (by omega)) rfl hNR
    obtain ⟨hEI, hc4⟩ := hI2
    have hlenR : (range 0 n0).length = n := by rw [range_length]; omega
    rw [hlenR] at hEI hc4
    have eR : r' = (a', b') := rfl
    rw [eR] at hEI
    have key := col_done z (A0 := a) (b0 := b) (rk := RK.toNat) (c := C.toNat) (by omega) (by omega) (by omega)
      (by rw [hPs]) g3 g4 g8 g9 g10 g7 hEI
    rw [show ((RK.toNat : Nat) : Int) = RK by omega, show ((C.toNat : Nat) : Int) = C by omega] at key
    obtain ⟨-, hcost1⟩ := hI
    simp only [eC] at hcost1
    have hnc : s3 ≤ s2 + (m - C.toNat) := by simpa [hlenN] using hNc
    have hK : (n + 2) * (m + 3) = n * m + 3 * n + 2 * m + 6 := by ring
    have hnm : n * (m + 1) = n * m + n := by ring
    refine ⟨⟨key, ?_⟩, ?_⟩
    · simp only [c', show (C + 1).toNat = C.toNat + 1 by omega]
      rw [Nat.add_mul, Nat.one_mul]; omega
    · simp only [c']; omega
  case vc18.step.isFalse.post.success.isFalse =>
    rename_i s0 h0 n0 m0 piv0 W A1 S1 B1 S2 P1 S3 RK C s1 hI hcond p jp hnp C' s hpd
    have hn' : n0 = n := by simp [n0, size, hR.1]
    have hm' : m0 = m := m0_eq hR hn0
    have hc' : C < m0 ∧ RK < n0 := by simpa using hcond
    have hnp' : ¬ p < n0 := by simpa using hnp
    obtain ⟨d1, d2, d3, -, d5⟩ := hpd
    obtain ⟨hS, hcost1⟩ := hI
    have key := no_pivot z (A0 := a) (b0 := b) (a := W.1) (b := W.2.1) (piv := W.2.2.1) (rk := W.2.2.2.1)
      (c := W.2.2.2.2) hS (by simp only [C, S3, S2, S1] at hc'; omega) (fun q hq1 hq2 => d3 q hq1 (by omega))
    have hK : (n + 2) * (m + 3) = n * m + 3 * n + 2 * m + 6 := by ring
    refine ⟨⟨key, ?_⟩, ?_⟩
    · have q4 := hS.2.2.2.1
      have q6 := hS.2.2.2.2.2.1
      have e1 : C'.toNat = W.2.2.2.2.toNat + 1 := by simp only [C', C, S3, S2, S1]; omega
      simp only [C, S3, S2, S1, RK] at d5 d1 d2 hcost1
      rw [e1, Nat.add_mul, Nat.one_mul]; omega
    · simp only [C', C, S3, S2, S1] at hc' ⊢; omega
  case vc22.post.success.pre =>
    rename_i s0 h0 n0 m0 piv0 R S1 B1 S2 P1 S3 RK s1 hdone
    exact ⟨Or.inl ⟨rfl, fun i h1 h2 => by simp at h2; omega⟩, by simp⟩
  case vc21.step.isFalse =>
    rename_i s0 h0 n0 m0 piv0 R S1 B1 S2 P1 S3 RK s1 hdone pref cur suff hr W s hinv hcond
    have hn' : n0 = n := by simp [n0, size, hR.1]
    have hm' : m0 = m := m0_eq hR hn0
    obtain ⟨hS, hexit, hcost0⟩ := hdone
    obtain ⟨hRA, hBs, hPs, h4, h5, h6, h7, hsol, hE⟩ := hS
    have eRK : R.2.2.2.1 = RK := rfl
    have eB : R.2.1 = B1 := rfl
    have eP : R.2.2.1 = P1 := rfl
    simp only [eRK, eB, eP] at hRA hBs hPs h4 h5 h6 h7 hsol hE hexit
    have hcur := range_cursor hr
    obtain ⟨⟨hnone, hz0⟩ | ⟨-, -, hsuf⟩, hc⟩ := hinv
    · have hb0 : z (B1[cur.toNat]!) = 0 := by
        have : ¬ (get B1 cur ≠ 0) := by simpa using hcond
        simp only [get, not_not] at this; rw [this, hz.zero]
      replace hz0 : ∀ i : Nat, RK.toNat ≤ i → i < RK.toNat + pref.length → z (B1[i]!) = 0 := hz0
      refine ⟨Or.inl ⟨rfl, fun i h1 h2 => ?_⟩, by simp at hc ⊢; omega⟩
      have h2' : i < RK.toNat + (pref.length + 1) := by simpa using h2
      by_cases e : i = cur.toNat
      · rw [e]; exact hb0
      · exact hz0 i h1 (by omega)
    · simp at hsuf
  case vc20.step.isTrue =>
    rename_i s0 h0 n0 m0 piv0 R S1 B1 S2 P1 S3 RK s1 hdone pref cur suff hr W s hinv hcond
    have hn' : n0 = n := by simp [n0, size, hR.1]
    have hm' : m0 = m := m0_eq hR hn0
    obtain ⟨hS, hexit, hcost0⟩ := hdone
    obtain ⟨hRA, hBs, hPs, h4, h5, h6, h7, hsol, hE⟩ := hS
    have eRK : R.2.2.2.1 = RK := rfl
    have eB : R.2.1 = B1 := rfl
    have eP : R.2.2.1 = P1 := rfl
    simp only [eRK, eB, eP] at hRA hBs hPs h4 h5 h6 h7 hsol hE hexit
    have hcur := range_cursor hr
    have hl : (pref.length : Int) < n0 - RK := Int.lt_toNat.mp (range_prefix_length hr)
    obtain ⟨⟨hnone, hz0⟩ | ⟨-, -, hsuf⟩, hc⟩ := hinv
    · have hbne : z (B1[cur.toNat]!) ≠ 0 := by
        have : get B1 cur ≠ 0 := by simpa using hcond
        intro h; apply this; simp only [get]; exact hz.inj _ _ (by rw [h, hz.zero])
      have hCm : R.2.2.2.2 = m := by
        have : ¬ (R.2.2.2.2 < m ∧ RK < n) := hexit
        omega
      rw [hCm] at hE
      have hns := nosol z (by simpa using hE) (r := cur.toNat) (by omega) (by omega) hbne
      have hlen : (range RK n0).length = n - RK.toNat := by rw [range_length]; omega
      refine ⟨Or.inr ⟨rfl, fun ⟨x, hx⟩ => hns ⟨x, (hsol x).mp hx⟩, rfl⟩, ?_⟩
      simp only [hlen]; simp at hc; omega
    · simp at hsuf
  case vc23.post.success.post.success.h_1 =>
    rename_i s0 h0 n0 m0 piv0 R S1 B1 S2 P1 S3 RK s1 hdone r2 a' hx' s hinv
    obtain ⟨⟨hnone, -⟩ | ⟨hsome, hns, -⟩, hc⟩ := hinv
    · rw [hx'] at hnone; simp at hnone
    · rw [hx'] at hsome; simp at hsome
      subst hsome
      have hn' : n0 = n := by simp [n0, size, hR.1]
      have q4 : 0 ≤ RK := hdone.1.2.2.2.1
      have q7 : R.2.2.2.2 ≤ m := hdone.1.2.2.2.2.2.2.1
      have hcost0 := hdone.2.2
      have hlen : (range RK n0).length ≤ n := by rw [range_length]; omega
      refine ⟨Or.inr ⟨by simp, hns⟩, ?_⟩
      have hc' : s ≤ s1 + (range RK n0).length := hc
      have : R.2.2.2.2.toNat ≤ m := by omega
      have hK : R.2.2.2.2.toNat * ((n + 2) * (m + 3)) ≤ m * ((n + 2) * (m + 3)) := Nat.mul_le_mul_right _ this
      omega
  case vc25.post.success.post.success.h_2.pre =>
    rename_i s0 h0 n0 m0 piv0 R S1 B1 S2 P1 S3 RK s1 hdone r2 u s2 hchk X0
    have hm' : m0 = m := m0_eq hR hn0
    refine ⟨by show (replicate m0 (0 : T)).size = m; rw [hm']; simp [replicate], fun j hj => ?_, by simp [hm']⟩
    simp only [X0, replicate, hm', Int.toNat_natCast, Finset.range_zero, Finset.sum_empty]
    rw [getElem!_pos (Array.replicate m (0 : T)) j (by simpa using hj)]; simp [hz.zero]
  case vc24.step =>
    rename_i s0 h0 n0 m0 piv0 R S1 B1 S2 P1 S3 RK s1 hdone r2 u s2 hchk X0 pref cur suff hr x s hinv x'
    have hn' : n0 = n := by simp [n0, size, hR.1]
    have hm' : m0 = m := m0_eq hR hn0
    obtain ⟨hS, hexit, hcost0⟩ := hdone
    obtain ⟨hRA, hBs, hPs, h4, h5, h6, h7, hsol, hE⟩ := hS
    have eRK : R.2.2.2.1 = RK := rfl
    have eB : R.2.1 = B1 := rfl
    have eP : R.2.2.1 = P1 := rfl
    simp only [eRK, eB, eP] at hRA hBs hPs h4 h5 h6 h7 hsol hE hexit
    have hcur := range_cursor hr
    have hl : (pref.length : Int) < RK - 0 := Int.lt_toNat.mp (range_prefix_length hr)
    obtain ⟨hxs, hxv, hc⟩ := hinv
    obtain ⟨e1, e2, -, -⟩ := hE
    have hi : cur.toNat < RK.toNat := by omega
    have hpi := e1 cur.toNat hi
    have hpS : (P1[cur.toNat]!).toNat < m := by
      have : R.2.2.2.2 ≤ m := h7
      omega
    refine ⟨by simp [x', set, hxs], fun j hj => ?_, by simp at hc ⊢; omega⟩
    simp only [x', get, List.length_append, List.length_singleton, Finset.sum_range_succ]
    rw [getElemBang_set _ _ _ _ (by rw [hxs]; omega)]
    rw [show pref.length = cur.toNat by omega]
    by_cases e : j = (P1[cur.toNat]!).toNat
    · rw [if_pos e, if_pos e]
      have hold : ∑ i ∈ Finset.range cur.toNat, (if j = (P1[i]!).toNat then z (B1[i]!) else 0) = 0 := by
        apply Finset.sum_eq_zero; intro i hi'; have hi'' := Finset.mem_range.mp hi'
        have := e2 i cur.toNat hi'' hi
        have := (e1 i (by omega)).1
        rw [if_neg (by omega)]
      rw [hold, zero_add]
    · rw [if_neg e, if_neg e, add_zero, hxv j hj, show pref.length = cur.toNat by omega]
  case vc26.post.success.post.success.h_2.post.success =>
    rename_i s0 h0 n0 m0 piv0 R S1 B1 S2 P1 S3 RK s1 hdone r2 u s2 hchk X0 rx s3 hfill
    have hn' : n0 = n := by simp [n0, size, hR.1]
    have hm' : m0 = m := m0_eq hR hn0
    obtain ⟨hS, hexit, hcost0⟩ := hdone
    obtain ⟨hRA, hBs, hPs, h4, h5, h6, h7, hsol, hE⟩ := hS
    have eRK : R.2.2.2.1 = RK := rfl
    have eB : R.2.1 = B1 := rfl
    have eP : R.2.2.1 = P1 := rfl
    simp only [eRK, eB, eP] at hRA hBs hPs h4 h5 h6 h7 hsol hE hexit
    obtain ⟨hxs, hxv, hc3⟩ := hfill
    obtain ⟨⟨hnone, hz0⟩ | ⟨hsome, -, -⟩, hc2⟩ := hchk
    · have hlenC : (range RK n0).length = n - RK.toNat := by rw [range_length]; omega
      have hlenF : (range 0 RK).length = RK.toNat := by rw [range_length]; omega
      rw [hlenC] at hz0 hc2
      rw [hlenF] at hxv hc3
      have hxeq : (fun j : Fin m => z (rx[j.val]!)) = solX z m B1 P1 RK.toNat := by
        funext j; rw [hxv j.val j.isLt]; rfl
      have hok := sol_ok z hE (show R.2.2.2.2.toNat ≤ m by omega) (fun r h1 h2 => hz0 r h1 (by omega))
      refine ⟨Or.inl ⟨by rw [hxs], ?_⟩, ?_⟩
      · rw [hxeq]; exact (hsol _).mpr hok
      · have hm' : m0 = m := m0_eq hR hn0
        have : R.2.2.2.2.toNat ≤ m := by omega
        have hK : R.2.2.2.2.toNat * ((n + 2) * (m + 3)) ≤ m * ((n + 2) * (m + 3)) := Nat.mul_le_mul_right _ this
        omega
    · rw [u] at hsome; simp at hsome
  all_goals simp

theorem ker_eq (z : T → F) (hz : Rep z) {n m : Nat} {A0 cur : Array (Array T)} {bc : Array T}
    (h : SolEq z n m A0 (Array.replicate n (0 : T)) cur bc) (x : Fin m → F) :
    (toR z n m A0) *ᵥ x = 0 ↔ (toR z n m cur) *ᵥ x = 0 := by
  have h0 : toV z n (Array.replicate n (0 : T)) = 0 := by
    funext i; simp [toV, hz.zero]
  have hb : toV z n bc = 0 := by
    have := (h 0).mp (by rw [h0]; simp)
    rw [← this]; simp
  constructor
  · intro hx; have := (h x).mp (by rw [hx, h0]); rw [this, hb]
  · intro hx; have := (h x).mpr (by rw [hx, hb]); rwa [h0] at this

theorem rank_eq_of_ker {n m : Nat} {M N : Matrix (Fin n) (Fin m) F} (h : ∀ x, M *ᵥ x = 0 ↔ N *ᵥ x = 0) :
    M.rank = N.rank := by
  have hk : LinearMap.ker M.mulVecLin = LinearMap.ker N.mulVecLin := by
    ext x; simp only [LinearMap.mem_ker, mulVecLin_apply]; exact h x
  have h1 := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  have h2 := LinearMap.finrank_range_add_finrank_ker N.mulVecLin
  rw [hk] at h1
  unfold Matrix.rank; omega

theorem rank_rref (z : T → F) {n m : Nat} {cur : Array (Array T)} {piv : Array Int} {rk c : Nat}
    (hE : Ech z n cur piv rk c) (hrk : rk ≤ n) (hcm : c ≤ m) (hdone : c = m ∨ rk = n) :
    (toR z n m cur).rank = rk := by
  obtain ⟨e1, e2, e3, e4⟩ := hE
  let f : Fin rk → (Fin n → F) := fun i => Pi.single (Fin.castLE hrk i) 1
  have hli : LinearIndependent F f := by
    have := (Pi.basisFun F (Fin n)).linearIndependent.comp (Fin.castLE hrk) (Fin.castLE_injective hrk)
    convert this using 1; funext i; simp [f]
  have hrange : LinearMap.range (toR z n m cur).mulVecLin = Submodule.span F (Set.range f) := by
    apply le_antisymm
    · rintro v ⟨x, rfl⟩
      have hv : (toR z n m cur).mulVecLin x = ∑ i : Fin rk, ((toR z n m cur) *ᵥ x) (Fin.castLE hrk i) • f i := by
        funext k
        simp only [mulVecLin_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, f]
        by_cases hk : k.val < rk
        · rw [Finset.sum_eq_single ⟨k.val, hk⟩]
          · simp [Fin.castLE]
          · intro i _ hi; rw [Pi.single_apply, if_neg]; · simp
            intro e; apply hi; apply Fin.ext; simp [Fin.ext_iff, Fin.castLE] at e ⊢; omega
          · simp
        · rw [Finset.sum_eq_zero]
          · simp only [mulVec, dotProduct, toR]
            apply Finset.sum_eq_zero; intro j _
            rcases hdone with hc | hc
            · rw [e4 k.val (by omega) k.isLt j.val (by omega), zero_mul]
            · omega
          · intro i _; rw [Pi.single_apply, if_neg]; · simp
            intro e; simp [Fin.ext_iff, Fin.castLE] at e; omega
      rw [hv]
      exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
    · rw [Submodule.span_le]
      rintro v ⟨i, rfl⟩
      have hpi := e1 i.val i.isLt
      refine ⟨Pi.single ⟨(piv[i.val]!).toNat, by omega⟩ 1, ?_⟩
      funext k
      simp only [mulVecLin_apply, mulVec_single_one, col_apply, toR, f]
      rw [e3 i.val i.isLt k.val k.isLt, Pi.single_apply]
      simp [Fin.ext_iff, Fin.castLE]
  unfold Matrix.rank
  rw [hrange, finrank_span_eq_card hli, Fintype.card_fin]

theorem matrix_rank_spec (z : T → F) (hz : Rep z) (a : Array (Array T)) (n m : Nat) (hR : Rect n m a)
    (hn0 : n = 0 → m = 0) (hn : n < 2 ^ 31) (hm : m < 2 ^ 31) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.matrix_rank a
    ⦃⇓ r c => ⌜r = ((Matrix.rank (toR z n m a)) : Int) ∧ c ≤ t0 + 2 + n + m * ((n + 2) * (m + 3))⌝⦄ := by
  mvcgen [cp.matrix_rank]
  case vc1.inv =>
    exact ⟨fun W c => ⌜SInv z n m a (Array.replicate n (0 : T)) W ∧ c ≤ t0 + 1 + n + W.2.2.2.2.toNat * ((n + 2) * (m + 3))⌝,
      fun W c => ⌜SInv z n m a (Array.replicate n (0 : T)) W ∧ ¬ (W.2.2.2.2 < m ∧ W.2.2.2.1 < n) ∧
        c ≤ t0 + 2 + n + W.2.2.2.2.toNat * ((n + 2) * (m + 3))⌝,
      fun W => ((m : Int) - W.2.2.2.2).toNat⟩
  case vc3.inv =>
    rename_i s0 h0 n0 m0 b00 piv0 W A1 S1 B1 S2 P1 S3 RK C s1 hI hcond
    exact ⟨fun p c => ⌜RK ≤ p ∧ p ≤ n ∧ (∀ q : Nat, RK.toNat ≤ q → (q : Int) < p → z ((A1[q]!)[C.toNat]!) = 0) ∧
        c ≤ s1 + 1 + (p - RK).toNat⌝,
      fun p c => ⌜RK ≤ p ∧ p ≤ n ∧ (∀ q : Nat, RK.toNat ≤ q → (q : Int) < p → z ((A1[q]!)[C.toNat]!) = 0) ∧
        (p < n → z ((A1[p.toNat]!)[C.toNat]!) ≠ 0) ∧ c ≤ s1 + 2 + (p - RK).toNat⌝,
      fun p => ((n : Int) - p).toNat⟩
  case inv1 =>
    rename_i s0 h0 n0 m0 b00 piv0 W A1 S1 B1 S2 P1 S3 RK C s1 hI hcond p jp hp t1 A2 A3 t2 B2 B3 INV s2 hpd
    exact ⇓⟨xs, w⟩ c => ⌜NR z n m A3 RK.toNat C.toNat (C.toNat + xs.prefix.length) (z INV) w ∧
      c ≤ s2 + xs.prefix.length⌝
  case inv2 =>
    rename_i s0 h0 n0 m0 b00 piv0 W A1 S1 B1 S2 P1 S3 RK C s1 hI hcond p jp hp t1 A2 A3 t2 B2 B3 INV s2 hpd R B4 s3 hN
    exact ⇓⟨xs, w⟩ c => ⌜EInv z n m R B4 RK.toNat C.toNat xs.prefix.length w ∧
      c ≤ s3 + xs.prefix.length * (m + 1)⌝
  case inv3 =>
    rename_i s0 h0 n0 m0 b00 piv0 W A1 S1 B1 S2 P1 S3 RK C s1 hI hcond p jp hp t1 A2 A3 t2 B2 B3 INV s2 hpd R B4 s3 hN
      pref cur suff hr2 W2 A4 B5 s4 hI2 hne f
    exact ⇓⟨xs, w⟩ c => ⌜KR z n m A4 C.toNat RK.toNat cur.toNat (C.toNat + xs.prefix.length) (z f) w ∧
      c ≤ s4 + 1 + xs.prefix.length⌝
  case vc2.step.isTrue =>
    rename_i s0 h0 n0 m0 b00 piv0 W A1 S1 B1 S2 P1 S3 RK C s hinv hcond
    have hn' : n0 = n := by simp [n0, size, hR.1]
    have hm' : m0 = m := m0_eq hR hn0
    obtain ⟨hS, hc⟩ := hinv
    have hcond' : ¬ (C < m0 ∧ RK < n0) := by intro h; simp at hcond; omega
    rw [hm', hn'] at hcond'
    exact ⟨hS, hcond', by simp only [C, S3, S2, S1] at hc ⊢; omega⟩
  case vc4.step.isTrue =>
    rename_i s0 h0 n0 m0 b00 piv0 W A1 S1 B1 S2 P1 S3 RK C s1 hI hcond p s hinv hc2
    have hn' : n0 = n := by simp [n0, size, hR.1]
    obtain ⟨h1, h2, h3, h4⟩ := hinv
    refine ⟨h1, h2, h3, fun hpn => ?_, by omega⟩
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not] at hc2
    rcases hc2 with hc | hc
    · omega
    · intro hzero; apply hc
      simp only [A1, get]
      exact hz.inj _ _ (by rw [hzero, hz.zero])
  case vc5.step.isFalse =>
    rename_i s0 h0 n0 m0 b00 piv0 W A1 S1 B1 S2 P1 S3 RK C s1 hI hcond p s hinv hc2 p'
    have hn' : n0 = n := by simp [n0, size, hR.1]
    obtain ⟨h1, h2, h3, h4⟩ := hinv
    have hc2' : (decide (p < n0) && decide (get (get A1 p) C = 0)) = true := by simpa using hc2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc2'
    obtain ⟨hpl, hpz⟩ := hc2'
    simp only [A1, get] at hpz
    refine ⟨⟨by omega, by omega, fun q hq1 hq2 => ?_, by omega⟩, by simp only [p']; omega⟩
    by_cases e : (q : Int) = p
    · have : q = p.toNat := by omega
      rw [this]; simp only [A1]; rw [hpz, hz.zero]
    · exact h3 q hq1 (by omega)
  case vc6.step.isFalse.pre =>
    rename_i s0 h0 n0 m0 b00 piv0 W A1 S1 B1 S2 P1 S3 RK C s1 hI hcond
    have hn' : n0 = n := by simp [n0, size, hR.1]
    obtain ⟨hS, hc⟩ := hI
    obtain ⟨-, -, -, h4, h5, -⟩ := hS
    simp only [RK, S3, S2, S1] at h4 h5 ⊢
    refine ⟨⟨le_refl _, by omega, fun q hq1 hq2 => by omega, by simp⟩, ?_⟩
    simp [fuel]; have : (2:Nat) ^ 31 < 2 ^ 64 := by decide
    omega
  case vc19.pre =>
    rename_i s0 h0 n0 m0 b00 piv0
    refine ⟨⟨⟨hR, by simp [b00, replicate, n0, size, hR.1], by simp [piv0], le_refl _, by simp, le_refl _, by simp, fun x => by simp [toV, b00, replicate, n0, size, hR.1],
      fun i hi => by simp at hi, fun i j _ hj => by simp at hj, fun i hi => by simp at hi, fun i _ _ j hj => by simp at hj⟩,
      by have : size a = (n : Int) := by simp [size, hR.1]
         simp; omega⟩, ?_⟩
    simp [fuel]; have : (2:Nat) ^ 31 < 2 ^ 64 := by decide
    omega
  case vc8.step.isFalse.post.success.isTrue.pre =>
    rename_i s0 h0 n0 m0 b00 piv0 W A1 S1 B1 S2 P1 S3 RK C s1 hI hcond p jp hp t1 A2 A3 t2 B2 B3 INV s2 hpd
    refine ⟨⟨?_, fun i _ => rfl, ?_, fun j hj => by simp⟩, by simp⟩
    · simp only [A3, A2, set]; simp
      have := hI.1.1.1; simp only [A1] at this ⊢; omega
    · have hn' : n0 = n := by simp [n0, size, hR.1]
      have hm' : m0 = m := m0_eq hR hn0
      have hc' : C < m0 ∧ RK < n0 := by simpa using hcond
      obtain ⟨d1, d2, -, -, -⟩ := hpd
      have hp' : p < n0 := by simpa using hp
      obtain ⟨⟨hra, hrb⟩, -, -, h4, h5, h6, h7, -⟩ := hI.1
      simp only [RK, C, S3, S2, S1] at h4 h5 h6 h7 hc' d1 d2 ⊢
      have hsw := swap_rows hra (p := p.toNat) (c := W.2.2.2.1.toNat) (by omega) (by omega)
      have e1 : A3 = set (set W.1 ((p.toNat : Nat) : Int) (get W.1 ((W.2.2.2.1.toNat : Nat) : Int)))
          ((W.2.2.2.1.toNat : Nat) : Int) (get W.1 ((p.toNat : Nat) : Int)) := by
        simp only [A3, A2, t1, A1, RK, S3, S2, S1, show ((p.toNat : Nat) : Int) = p by omega,
          show ((W.2.2.2.1.toNat : Nat) : Int) = W.2.2.2.1 by omega]
      rw [e1, hsw]; simp only [if_true]; exact hrb _ (by omega)
  case vc7.step =>
    rename_i s0 h0 n0 m0 b00 piv0 W A1 S1 B1 S2 P1 S3 RK C s1 hI hcond p jp hp t1 A2 A3 t2 B2 B3 INV s2 hpd pref cur suff
      hr W' s hN a'
    have hn' : n0 = n := by simp [n0, size, hR.1]
    have hm' : m0 = m := m0_eq hR hn0
    have hc' : C < m0 ∧ RK < n0 := by simpa using hcond
    have hcur := range_cursor hr
    have hl : (pref.length : Int) < m0 - C := Int.lt_toNat.mp (range_prefix_length hr)
    obtain ⟨-, -, -, h4, h5, h6, h7, -⟩ := hI.1
    obtain ⟨hN, hcost⟩ := hN
    simp only [RK, C, S3, S2, S1] at h4 h5 h6 h7 hc' hcur hl hN ⊢
    have key := nr_step z hz hN (k := W.2.2.2.2.toNat + pref.length) (by omega) (by omega) (by omega)
    refine ⟨?_, by simp at hcost ⊢; omega⟩
    simp only [List.length_append, List.length_singleton, a']
    rw [show W.2.2.2.2.toNat + (pref.length + 1) = W.2.2.2.2.toNat + pref.length + 1 by omega]
    have e1 : ((W.2.2.2.2.toNat + pref.length : Nat) : Int) = cur := by omega
    have e2 : ((W.2.2.2.1.toNat : Nat) : Int) = W.2.2.2.1 := by omega
    rw [e1, e2] at key
    exact key
  case vc14.step.isFalse.post.success.isTrue.post.success.pre =>
    rename_i s0 h0 n0 m0 b00 piv0 W A1 S1 B1 S2 P1 S3 RK C s1 hI hcond p jp hp t1 A2 A3 t2 B2 B3 INV s2 hpd R B4 s3 hN
    have hn' : n0 = n := by simp [n0, size, hR.1]
    have hm' : m0 = m := m0_eq hR hn0
    have hc' : C < m0 ∧ RK < n0 := by simpa using hcond
    have hp' : p < n0 := by simpa using hp
    obtain ⟨d1, d2, -, d4, d5⟩ := hpd
    have eRK : W.2.2.2.1 = RK := rfl
    have eC : W.2.2.2.2 = C := rfl
    have eA : W.1 = A1 := rfl
    have eB : W.2.1 = B1 := rfl
    have eP : W.2.2.1 = P1 := rfl
    obtain ⟨hRA, hBs, hPs, h4, h5, h6, h7, hsol, hE⟩ := hI.1
    simp only [eRK, eC, eA, eB, eP] at hRA hBs hPs h4 h5 h6 h7 hsol hE
    obtain ⟨hNR, hNc⟩ := hN
    have hlenN : (range C m0).length = m - C.toNat := by rw [range_length]; omega
    rw [hlenN, show C.toNat + (m - C.toNat) = m by omega] at hNR
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13⟩ :=
      pivot_factsI z hz (A0 := a) (b0 := Array.replicate n (0 : T)) h4 (by omega) hRA hBs hsol hE (by omega) d1 (by omega) (d4 (by omega)) rfl hNR
    exact ⟨⟨g5, g6, fun x => by simp [toV, b00, replicate, n0, size, hR.1], rfl, rfl, fun r' hr' => by simp at hr', fun i _ j _ => rfl⟩, by simp⟩
  case vc10.step.isTrue.pre =>
    rename_i s0 h0 n0 m0 b00 piv0 W A1 S1 B1 S2 P1 S3 RK C s1 hI hcond p jp hp t1 A2 A3 t2 B2 B3 INV s2 hpd R B4 s3 hN
      pref cur suff hr2 W2 A4 B5 s4 hI2 hne f
    have hn' : n0 = n := by simp [n0, size, hR.1]
    have hcur := range_cursor hr2
    have hlr : (pref.length : Int) < n0 - 0 := Int.lt_toNat.mp (range_prefix_length hr2)
    obtain ⟨hEI, hc4⟩ := hI2
    obtain ⟨⟨hr1, hr2'⟩, -⟩ := hEI
    exact ⟨⟨hr1, fun i _ => rfl, hr2' _ (by omega), fun j hj => by simp⟩, by simp⟩
  case vc9.step =>
    rename_i s0 h0 n0 m0 b00 piv0 W A1 S1 B1 S2 P1 S3 RK C s1 hI hcond p jp hp t1 A2 A3 t2 B2 B3 INV s2 hpd R B4 s3 hN
      pref cur suff hr2 W2 A4 B5 s4 hI2 hne f pref3 cur3 suff3 hr3 W3 s5 hK3 a'
    have hn' : n0 = n := by simp [n0, size, hR.1]
    have hm' : m0 = m := m0_eq hR hn0
    have hc' : C < m0 ∧ RK < n0 := by simpa using hcond
    have hp' : p < n0 := by simpa using hp
    obtain ⟨d1, d2, -, d4, d5⟩ := hpd
    have eRK : W.2.2.2.1 = RK := rfl
    have eC : W.2.2.2.2 = C := rfl
    have eA : W.1 = A1 := rfl
    have eB : W.2.1 = B1 := rfl
    have eP : W.2.2.1 = P1 := rfl
    obtain ⟨hRA, hBs, hPs, h4, h5, h6, h7, hsol, hE⟩ := hI.1
    simp only [eRK, eC, eA, eB, eP] at hRA hBs hPs h4 h5 h6 h7 hsol hE
    obtain ⟨hNR, hNc⟩ := hN
    have hlenN : (range C m0).length = m - C.toNat := by rw [range_length]; omega
    rw [hlenN, show C.toNat + (m - C.toNat) = m by omega] at hNR
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13⟩ :=
      pivot_factsI z hz (A0 := a) (b0 := Array.replicate n (0 : T)) h4 (by omega) hRA hBs hsol hE (by omega) d1 (by omega) (d4 (by omega)) rfl hNR
    have hcur := range_cursor hr2
    have hlr : (pref.length : Int) < n0 - 0 := Int.lt_toNat.mp (range_prefix_length hr2)
    obtain ⟨hEI, hc4⟩ := hI2
    have hcur3 := range_cursor hr3
    have hl3 : (pref3.length : Int) < m0 - C := Int.lt_toNat.mp (range_prefix_length hr3)
    obtain ⟨hK, hc5⟩ := hK3
    have hne' : RK ≠ cur := fun h => (by simpa using hne : ¬ cur = RK) h.symm
    have key := kr_step z hz hK (k := C.toNat + pref3.length) (by omega) (by omega) (by omega) (by omega) (by omega)
    refine ⟨?_, by simp at hc5 ⊢; omega⟩
    simp only [List.length_append, List.length_singleton, a', f]
    rw [show C.toNat + (pref3.length + 1) = C.toNat + pref3.length + 1 by omega]
    have e1 : ((C.toNat + pref3.length : Nat) : Int) = cur3 := by omega
    have e2 : ((cur.toNat : Nat) : Int) = cur := by omega
    have e3 : ((RK.toNat : Nat) : Int) = RK := by omega
    rw [e1, e2, e3] at key
    exact key
  case vc11.step.isTrue.post.success =>
    rename_i s0 h0 n0 m0 b00 piv0 W A1 S1 B1 S2 P1 S3 RK C s1 hI hcond p jp hp t1 A2 A3 t2 B2 B3 INV s2 hpd R B4 s3 hN
      pref cur suff hr2 W2 A4 B5 s4 hI2 hne f r' b' s5 hK3
    have hn' : n0 = n := by simp [n0, size, hR.1]
    have hm' : m0 = m := m0_eq hR hn0
    have hc' : C < m0 ∧ RK < n0 := by simpa using hcond
    have hp' : p < n0 := by simpa using hp
    obtain ⟨d1, d2, -, d4, d5⟩ := hpd
    have eRK : W.2.2.2.1 = RK := rfl
    have eC : W.2.2.2.2 = C := rfl
    have eA : W.1 = A1 := rfl
    have eB : W.2.1 = B1 := rfl
    have eP : W.2.2.1 = P1 := rfl
    obtain ⟨hRA, hBs, hPs, h4, h5, h6, h7, hsol, hE⟩ := hI.1
    simp only [eRK, eC, eA, eB, eP] at hRA hBs hPs h4 h5 h6 h7 hsol hE
    obtain ⟨hNR, hNc⟩ := hN
    have hlenN : (range C m0).length = m - C.toNat := by rw [range_length]; omega
    rw [hlenN, show C.toNat + (m - C.toNat) = m by omega] at hNR
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13⟩ :=
      pivot_factsI z hz (A0 := a) (b0 := Array.replicate n (0 : T)) h4 (by omega) hRA hBs hsol hE (by omega) d1 (by omega) (d4 (by omega)) rfl hNR
    have hcur := range_cursor hr2
    have hlr : (pref.length : Int) < n0 - 0 := Int.lt_toNat.mp (range_prefix_length hr2)
    obtain ⟨hEI, hc4⟩ := hI2
    obtain ⟨hK, hc5⟩ := hK3
    have hne' : RK ≠ cur := fun h => (by simpa using hne : ¬ cur = RK) h.symm
    have hlenK : (range C m0).length = m - C.toNat := by rw [range_length]; omega
    rw [hlenK, show C.toNat + (m - C.toNat) = m by omega] at hK
    have eW : W2 = (A4, B5) := rfl
    rw [eW] at hEI
    replace hEI : EInv z n m R B4 RK.toNat C.toNat pref.length (A4, B5) := hEI
    rw [show pref.length = cur.toNat by omega] at hEI
    have key := elim_step z hz hEI (r := cur.toNat) (by omega) (by omega) (by omega) (by omega) hK
      (by simp only [f, show ((cur.toNat : Nat) : Int) = cur by omega, show ((C.toNat : Nat) : Int) = C by omega])
      g11 g12
    refine ⟨?_, ?_⟩
    · simp only [List.length_append, List.length_singleton, b']
      rw [show pref.length + 1 = cur.toNat + 1 by omega]
      rw [show ((cur.toNat : Nat) : Int) = cur by omega, show ((RK.toNat : Nat) : Int) = RK by omega] at key
      exact key
    · simp only [List.length_append, List.length_singleton] at hc4 hc5 ⊢
      rw [hlenK] at hc5
      rw [Nat.add_mul, Nat.one_mul]; omega
  case vc13.step.isFalse =>
    rename_i s0 h0 n0 m0 b00 piv0 W A1 S1 B1 S2 P1 S3 RK C s1 hI hcond p jp hp t1 A2 A3 t2 B2 B3 INV s2 hpd R B4 s3 hN
      pref cur suff hr2 W2 A4 B5 s4 hI2 hne
    have hn' : n0 = n := by simp [n0, size, hR.1]
    have hcur := range_cursor hr2
    have hlr : (pref.length : Int) < n0 - 0 := Int.lt_toNat.mp (range_prefix_length hr2)
    obtain ⟨hEI, hc4⟩ := hI2
    have he : cur = RK := by simpa using hne
    refine ⟨?_, ?_⟩
    · simp only [List.length_append, List.length_singleton]
      exact elim_skip z hEI (by omega)
    · simp only [List.length_append, List.length_singleton] at hc4 ⊢
      rw [Nat.add_mul, Nat.one_mul]; omega
  case vc15.step.isFalse.post.success.isTrue.post.success.post.success =>
    rename_i s0 h0 n0 m0 b00 piv0 W A1 S1 B1 S2 P1 S3 RK C s1 hI hcond p jp hp t1 A2 A3 t2 B2 B3 INV s2 hpd R B4 s3 hN
      r' a' b' s4 hI2 piv' rk' c'
    have hn' : n0 = n := by simp [n0, size, hR.1]
    have hm' : m0 = m := m0_eq hR hn0
    have hc' : C < m0 ∧ RK < n0 := by simpa using hcond
    have hp' : p < n0 := by simpa using hp
    obtain ⟨d1, d2, -, d4, d5⟩ := hpd
    have eRK : W.2.2.2.1 = RK := rfl
    have eC : W.2.2.2.2 = C := rfl
    have eA : W.1 = A1 := rfl
    have eB : W.2.1 = B1 := rfl
    have eP : W.2.2.1 = P1 := rfl
    obtain ⟨hRA, hBs, hPs, h4, h5, h6, h7, hsol, hE⟩ := hI.1
    simp only [eRK, eC, eA, eB, eP] at hRA hBs hPs h4 h5 h6 h7 hsol hE
    obtain ⟨hNR, hNc⟩ := hN
    have hlenN : (range C m0).length = m - C.toNat := by rw [range_length]; omega
    rw [hlenN, show C.toNat + (m - C.toNat) = m by omega] at hNR
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13⟩ :=
      pivot_factsI z hz (A0 := a) (b0 := Array.replicate n (0 : T)) h4 (by omega) hRA hBs hsol hE (by omega) d1 (by omega) (d4 (by omega)) rfl hNR
    obtain ⟨hEI, hc4⟩ := hI2
    have hlenR : (range 0 n0).length = n := by rw [range_length]; omega
    rw [hlenR] at hEI hc4
    have eR : r' = (a', b') := rfl
    rw [eR] at hEI
    have key := col_done z (A0 := a) (b0 := Array.replicate n (0 : T)) (rk := RK.toNat) (c := C.toNat) (by omega) (by omega) (by omega)
      (by rw [hPs]) g3 g4 g8 g9 g10 g7 hEI
    rw [show ((RK.toNat : Nat) : Int) = RK by omega, show ((C.toNat : Nat) : Int) = C by omega] at key
    obtain ⟨-, hcost1⟩ := hI
    simp only [eC] at hcost1
    have hnc : s3 ≤ s2 + (m - C.toNat) := by simpa [hlenN] using hNc
    have hK : (n + 2) * (m + 3) = n * m + 3 * n + 2 * m + 6 := by ring
    have hnm : n * (m + 1) = n * m + n := by ring
    refine ⟨⟨key, ?_⟩, ?_⟩
    · simp only [c', show (C + 1).toNat = C.toNat + 1 by omega]
      rw [Nat.add_mul, Nat.one_mul]; omega
    · simp only [c']; omega
  case vc18.step.isFalse.post.success.isFalse =>
    rename_i s0 h0 n0 m0 b00 piv0 W A1 S1 B1 S2 P1 S3 RK C s1 hI hcond p jp hnp C' s hpd
    have hn' : n0 = n := by simp [n0, size, hR.1]
    have hm' : m0 = m := m0_eq hR hn0
    have hc' : C < m0 ∧ RK < n0 := by simpa using hcond
    have hnp' : ¬ p < n0 := by simpa using hnp
    obtain ⟨d1, d2, d3, -, d5⟩ := hpd
    obtain ⟨hS, hcost1⟩ := hI
    have key := no_pivot z (A0 := a) (b0 := Array.replicate n (0 : T)) (a := W.1) (b := W.2.1) (piv := W.2.2.1) (rk := W.2.2.2.1)
      (c := W.2.2.2.2) hS (by simp only [C, S3, S2, S1] at hc'; omega) (fun q hq1 hq2 => d3 q hq1 (by omega))
    have hK : (n + 2) * (m + 3) = n * m + 3 * n + 2 * m + 6 := by ring
    refine ⟨⟨key, ?_⟩, ?_⟩
    · have q4 := hS.2.2.2.1
      have q6 := hS.2.2.2.2.2.1
      have e1 : C'.toNat = W.2.2.2.2.toNat + 1 := by simp only [C', C, S3, S2, S1]; omega
      simp only [C, S3, S2, S1, RK] at d5 d1 d2 hcost1
      rw [e1, Nat.add_mul, Nat.one_mul]; omega
    · simp only [C', C, S3, S2, S1] at hc' ⊢; omega
  case vc20.post.success =>
    rename_i s0 h0 n0 m0 b00 piv0 R S1 S2 S3 RK s hdone
    obtain ⟨hS, hexit, hcost⟩ := hdone
    obtain ⟨hRA, hBs, hPs, h4, h5, h6, h7, hsol, hE⟩ := hS
    have hk := ker_eq z hz hsol
    have hr1 := rank_eq_of_ker hk
    have hr2 := rank_rref z (n := n) (m := m) hE (by omega) (by omega) (by omega)
    refine ⟨by simp only [RK, S3, S2, S1]; rw [hr1, hr2]; omega, ?_⟩
    have : R.2.2.2.2.toNat ≤ m := by omega
    have hK : R.2.2.2.2.toNat * ((n + 2) * (m + 3)) ≤ m * ((n + 2) * (m + 3)) := Nat.mul_le_mul_right _ this
    omega
  all_goals simp

end Proofs.Cpp.Gauss
