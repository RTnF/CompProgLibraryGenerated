import Proofs.Math.TreeMetric

/-! # Binary lifting for the lowest common ancestor (`Tree::lowest_common_ancestor`)

In a rooted presentation: lifting the deeper vertex to the depth of the other keeps the lowest common ancestor
(`L_lift`); at equal depths with `u ≠ v` and `t = d u - d (L u v) ≤ 2^(k+1)`, the ancestors `2^k` levels up differ
exactly when `2^k < t`, and a jump keeps the lowest common ancestor (`lift_step`); with `t ≤ 1` the parent of `u`
is the lowest common ancestor (`lift_final`). -/

namespace Proofs.TreeMetric

set_option linter.unusedSectionVars false

section
variable {n r : Nat} {p d : Nat → Nat} (T : RT n r p d)
include T

/-- A depth is less than the number of vertices: the chain to the root has distinct vertices. -/
theorem depth_lt {a : Nat} (ha : a < n) : d a < n := by
  have hnd : ((List.range (d a + 1)).map fun k => (up r p)^[k] a).Nodup := by
    refine List.Nodup.map_on (fun x hx y hy hxy => ?_) List.nodup_range
    have e := congrArg d hxy
    rw [d_iter T _ ha, d_iter T _ ha] at e
    simp at hx hy; omega
  have hsub : ((List.range (d a + 1)).map fun k => (up r p)^[k] a) ⊆ List.range n := by
    intro x hx
    obtain ⟨k, _, rfl⟩ := List.mem_map.1 hx
    exact List.mem_range.2 (iter_lt T k ha)
  have := List.Nodup.length_le_of_subset hnd hsub
  simp at this; omega

theorem iter_anc (k : Nat) (u : Nat) : Anc r p ((up r p)^[k] u) u := ⟨k, rfl⟩

/-- An ancestor of `u` no deeper than an ancestor `a` of `u` is an ancestor of `a`. -/
theorem anc_of_le {a b u : Nat} (hu : u < n) (ha : Anc r p a u) (hb : Anc r p b u) (h : d b ≤ d a) :
    Anc r p b a := by
  rcases anc_total T ha hb with h' | h'
  · have := anc_d T (anc_lt T hu hb) h'
    have : a = b := anc_same_d T hu ha hb (by omega)
    rw [this]; exact anc_refl T b
  · exact h'

theorem L_lift {u v : Nat} (hu : u < n) (hv : v < n) (h : d v ≤ d u) :
    L r p d u v = L r p d ((up r p)^[d u - d v] u) v := by
  set u' := (up r p)^[d u - d v] u with hu'
  have hu'n : u' < n := iter_lt T _ hu
  have hdu' : d u' = d v := by rw [hu', d_iter T _ hu]; omega
  apply L_unique T hu hv
  · exact anc_trans T (L_anc_x T u' v) (iter_anc T _ u)
  · exact L_anc_y T hu'n hv
  · intro b h1 h2
    have hbd : d b ≤ d u' := by rw [hdu']; exact anc_d T hv h2
    exact (anc_iff_L T hu'n hv).1 ⟨anc_of_le T hu (iter_anc T _ u) h1 hbd, h2⟩

theorem L_lt_d {u v : Nat} (hu : u < n) (hv : v < n) (hd : d u = d v) (hne : u ≠ v) :
    d (L r p d u v) < d u := by
  have h1 := anc_d T hu (L_anc_x T u v)
  rcases Nat.lt_or_eq_of_le h1 with h | h
  · exact h
  · exfalso
    have e1 : L r p d u v = u := anc_same_d T hu (L_anc_x T u v) (anc_refl T u) h
    have e2 : L r p d u v = v := anc_same_d T hv (L_anc_y T hu hv) (anc_refl T v) (by rw [h, hd])
    exact hne (e1.symm.trans e2)

/-- One level of the descending search. -/
theorem lift_step {u v : Nat} (hu : u < n) (hv : v < n) (hd : d u = d v) (hne : u ≠ v) (k : Nat) :
    let a := (up r p)^[2 ^ k] u
    let b := (up r p)^[2 ^ k] v
    (2 ^ k < d u - d (L r p d u v) → a ≠ b ∧ a < n ∧ b < n ∧ d a = d b ∧ L r p d a b = L r p d u v ∧
        d a - d (L r p d a b) = d u - d (L r p d u v) - 2 ^ k) ∧
      (d u - d (L r p d u v) ≤ 2 ^ k → a = b) := by
  intro a b
  have hln := L_lt T hu (y := v)
  have hla := L_anc_x T u v
  have hlb := L_anc_y T hu hv
  have han : a < n := iter_lt T _ hu
  have hbn : b < n := iter_lt T _ hv
  have hda : d a = d u - 2 ^ k := d_iter T _ hu
  have hdb : d b = d v - 2 ^ k := d_iter T _ hv
  have hLd := anc_d T hu hla
  refine ⟨fun hlt => ?_, fun hle => ?_⟩
  · -- both are strictly below `(L r p d u v)`, so they differ and `(L r p d u v)` stays the lowest common ancestor
    have hla' : Anc r p (L r p d u v) a := anc_of_le T hu (iter_anc T _ u) hla (by rw [hda]; generalize 2 ^ k = K at *; omega)
    have hlb' : Anc r p (L r p d u v) b := anc_of_le T hv (iter_anc T _ v) hlb (by rw [hdb, ← hd]; generalize 2 ^ k = K at *; omega)
    have hL : L r p d a b = (L r p d u v) := by
      apply L_unique T han hbn hla' hlb'
      intro c h1 h2
      exact (anc_iff_L T hu hv).1 ⟨anc_trans T h1 (iter_anc T _ u), anc_trans T h2 (iter_anc T _ v)⟩
    refine ⟨fun hab => ?_, han, hbn, by omega, hL, by rw [hL, hda]; omega⟩
    -- equal ancestors would be a common ancestor deeper than `(L r p d u v)`
    have : Anc r p a (L r p d u v) := (anc_iff_L T hu hv).1 ⟨iter_anc T _ u, hab ▸ iter_anc T _ v⟩
    have := anc_d T hln this; omega
  · have h1 : Anc r p a (L r p d u v) := anc_of_le T hu hla (iter_anc T _ u) (by rw [hda]; omega)
    have h2 : Anc r p b (L r p d u v) := anc_of_le T hv hlb (iter_anc T _ v) (by rw [hdb, ← hd]; omega)
    exact anc_same_d T hln h1 h2 (by omega)

/-- With `t ≤ 1` the parent of `u` is the lowest common ancestor. -/
theorem lift_final {u v : Nat} (hu : u < n) (hv : v < n) (hd : d u = d v) (hne : u ≠ v)
    (ht : d u - d (L r p d u v) ≤ 1) : up r p u = L r p d u v := by
  have hlt := L_lt_d T hu hv hd hne
  have hla := L_anc_x T u v
  have hl := L_lt T hu (y := v)
  have hur : u ≠ r := by intro h; subst h; rw [T.root_d] at hlt; omega
  exact anc_same_d T hu (anc_up_self T u) hla (by rw [d_up T hu]; omega)

end

end Proofs.TreeMetric
