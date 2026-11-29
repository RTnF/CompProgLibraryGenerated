import Proofs.Math.TreeReroot

/-! # Diameter and eccentricities of a tree with nonnegative costs (`Tree::diameter`, `Tree::height`)

With nonnegative edge costs, the Gromov product at the root (the cost depth of the lowest common ancestor)
satisfies `min (g x z) (g z y) ≤ g x y` (`gromov`). Hence a vertex `a` farthest from the root is, for every pair
`x y`, at least as far from one of them as they are from each other (`far_lemma`). Applied at the vertices `s`
(any), `a` (farthest from `s`) and `b` (farthest from `a`) through rerooting:
* `diameter_bound`: every distance is at most `D a b`;
* `ecc_bound`: the distance from `v` to any vertex is at most `max (D v a) (D v b)`. -/

namespace Proofs.TreeMetric

set_option linter.unusedSectionVars false

section
variable {n r : Nat} {p d : Nat → Nat} (T : RT n r p d) (c : Nat → Int) (hc : ∀ v, v < n → v ≠ r → 0 ≤ c v)
include T hc

theorem C_mono' {a v : Nat} (hv : v < n) (h : Anc r p a v) : C r p d c a ≤ C r p d c v := by
  obtain ⟨k, rfl⟩ := h
  induction k generalizing v with
  | zero => exact le_refl _
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    refine le_trans (ih (up_lt T hv)) ?_
    by_cases hr : v = r
    · subst hr; rw [up_root T]
    · rw [C_up T c hv hr]; linarith [hc v hv hr]

theorem C_nonneg {v : Nat} (hv : v < n) : 0 ≤ C r p d c v := by
  have := C_mono' T c hc hv (anc_root T hv); rwa [C_root T] at this

/-- The ultrametric inequality of the Gromov product at the root. -/
theorem gromov {x y z : Nat} (hx : x < n) (hy : y < n) (hz : z < n) :
    min (C r p d c (L r p d x z)) (C r p d c (L r p d z y)) ≤ C r p d c (L r p d x y) := by
  have hA := L_anc_y T hx hz
  have hB := L_anc_x T z y
  rcases anc_total T hA hB with h | h
  · -- `L x z` is above `L z y`, so it is a common ancestor of `x` and `y`
    have hy' : Anc r p (L r p d x z) y := anc_trans T h (L_anc_y T hz hy)
    have := (anc_iff_L T hx hy).1 ⟨L_anc_x T x z, hy'⟩
    exact le_trans (min_le_left _ _) (C_mono' T c hc (L_lt T hx) this)
  · have hx' : Anc r p (L r p d z y) x := anc_trans T h (L_anc_x T x z)
    have := (anc_iff_L T hx hy).1 ⟨hx', L_anc_y T hz hy⟩
    exact le_trans (min_le_right _ _) (C_mono' T c hc (L_lt T hx) this)

/-- A vertex `a` of maximum cost depth is at least as far from `x` or `y` as `x` and `y` are from each other. -/
theorem far_lemma {a x y : Nat} (ha : a < n) (hx : x < n) (hy : y < n)
    (hmax : ∀ z, z < n → C r p d c z ≤ C r p d c a) :
    D r p d c x y ≤ max (D r p d c a x) (D r p d c a y) := by
  have hg := gromov T c hc hx hy ha
  have e1 : L r p d a x = L r p d x a := L_symm T ha hx
  unfold D at *
  rw [e1]
  rcases le_total (C r p d c (L r p d x a)) (C r p d c (L r p d a y)) with h | h
  · rw [min_eq_left h] at hg
    have := hmax y hy
    exact le_max_of_le_left (by linarith)
  · rw [min_eq_right h] at hg
    have := hmax x hx
    exact le_max_of_le_right (by linarith)

end

/-! ### Through rerooting -/

section
variable {n r : Nat} {p d : Nat → Nat} (T : RT n r p d) (c : Nat → Int) (hc : ∀ v, v < n → v ≠ r → 0 ≤ c v)
include T hc

/-- The costs of the presentation at `s` are nonnegative. -/
theorem rcost_nonneg {s : Nat} (hs : s < n) : ∀ v, v < n → v ≠ s → 0 ≤ rcost T s hs c v := by
  intro v hv hvs
  have hadj := (reroot_adj T hs v (rpar T s hs v)).1 (adj_up (reroot_RT T hs) hv hvs |> fun h => by
    simpa [up, hvs] using h)
  unfold rcost wt
  split
  · rename_i h; exact hc _ hadj.2.1 h.1
  · by_cases hvr : v = r
    · exfalso
      rcases hadj.2.2 with h | h
      · rename_i hn; exact hn h
      · exact h.1 hvr
    · exact hc v hv hvr

/-- `far_lemma` at any vertex `s`: a vertex `a` farthest from `s`. -/
theorem far_lemma_at {s a x y : Nat} (hs : s < n) (ha : a < n) (hx : x < n) (hy : y < n)
    (hmax : ∀ z, z < n → D r p d c s z ≤ D r p d c s a) :
    D r p d c x y ≤ max (D r p d c a x) (D r p d c a y) := by
  have T' := reroot_RT T hs
  have E : ∀ u v, u < n → v < n → D s (rpar T s hs) (rdep T s hs) (rcost T s hs c) u v = D r p d c u v :=
    fun u v hu hv => D_eq T T' (reroot_adj T hs) (fun v w h => reroot_wt T hs c h) hu hv
  rw [← E x y hx hy, ← E a x ha hx, ← E a y ha hy]
  refine far_lemma T' _ (rcost_nonneg T c hc hs) ha hx hy (fun z hz => ?_)
  rw [← D_reroot T c hs hz, ← D_reroot T c hs ha]; exact hmax z hz

/-- The double sweep: `a` farthest from some `s`, `b` farthest from `a`; every distance is at most `D a b`. -/
theorem diameter_bound {s a b : Nat} (hs : s < n) (ha : a < n) (hb : b < n)
    (ha' : ∀ z, z < n → D r p d c s z ≤ D r p d c s a) (hb' : ∀ z, z < n → D r p d c a z ≤ D r p d c a b) :
    ∀ x y, x < n → y < n → D r p d c x y ≤ D r p d c a b := by
  intro x y hx hy
  exact le_trans (far_lemma_at T c hc hs ha hx hy ha') (max_le (hb' x hx) (hb' y hy))

/-- The eccentricity of `v` is attained at an end of the diameter. -/
theorem ecc_bound {s a b : Nat} (hs : s < n) (ha : a < n) (hb : b < n)
    (ha' : ∀ z, z < n → D r p d c s z ≤ D r p d c s a) (hb' : ∀ z, z < n → D r p d c a z ≤ D r p d c a b)
    {v z : Nat} (hv : v < n) (hz : z < n) :
    D r p d c v z ≤ max (D r p d c v a) (D r p d c v b) := by
  have hdiam := diameter_bound T c hc hs ha hb ha' hb'
  have T' := reroot_RT T ha
  have E : ∀ u w, u < n → w < n → D a (rpar T a ha) (rdep T a ha) (rcost T a ha c) u w = D r p d c u w :=
    fun u w hu hw => D_eq T T' (reroot_adj T ha) (fun v w h => reroot_wt T ha c h) hu hw
  -- the Gromov product at `a`
  set C' := C a (rpar T a ha) (rdep T a ha) (rcost T a ha c)
  set L' := L a (rpar T a ha) (rdep T a ha)
  have hc' := rcost_nonneg T c hc ha
  have hD : ∀ u w, u < n → w < n → D r p d c u w = C' u + C' w - 2 * C' (L' u w) := by
    intro u w hu hw; rw [← E u w hu hw]; rfl
  have hCa : ∀ u, u < n → C' u = D r p d c a u := fun u hu => (D_reroot T c ha hu).symm
  have hg := gromov T' _ hc' hv hz hb
  rw [hD v z hv hz, D_symm T c hv ha, hD v b hv hb, ← hCa v hv]
  have hzb := hb' z hz
  rw [← hCa z hz, ← hCa b hb] at hzb
  have hbz := hdiam b z hb hz
  rw [← hCa b hb, hD b z hb hz] at hbz
  rcases le_total (C' (L' v b)) (C' (L' b z)) with h | h
  · rw [min_eq_left h] at hg; exact le_max_of_le_right (by linarith)
  · rw [min_eq_right h] at hg; exact le_max_of_le_left (by linarith)

end

end Proofs.TreeMetric
