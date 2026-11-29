import Proofs.Cpp.Tree.Ancestor
import Proofs.Cpp.Doubling

/-! # `Tree::build_ancestor`, `Tree::distance` and the getters (library/tree/tree.hpp)

`build_ancestor()` stores `doubling(P, max(n - 1, 1))` for the parent row `P` of the root: the table of `f x = P[x]`
with `W = bitWidth(max(n - 1, 1))` levels (`n ≤ 2^W`, `1 ≤ W`). `distance(u, v)` checks the vertices, calls
`lowest_common_ancestor` and returns `Cd[u] + Cd[v] - 2 Cd[l]` for the cost depth row `Cd` of the root. -/

open Std.Do Proofs.Cpp Proofs.Cpp.Gen Proofs.TreeMetric

namespace Proofs.Cpp.Tree

theorem lt_pow_bitWidth (m : Nat) : m < 2 ^ bitWidth m := by
  by_contra h
  have := lt_bitWidth (m := bitWidth m) (n := m) (by omega)
  omega

theorem op_index_spec {Cost E : Type} [Inhabited E] (g : cp.Tree Cost E) (i : Int) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.Tree.op_index g i ⦃⇓ r c => ⌜r.1 = get g.adj i ∧ r.2 = g ∧ c = t0 + 1⌝⦄ := by
  mvcgen [cp.Tree.op_index]
  all_goals (cases g; simp_all +zetaDelta)

theorem depth_spec {Cost E : Type} (g : cp.Tree Cost E) (v : Int) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.Tree.depth g v ⦃⇓ r c => ⌜r = get (get g.depth_ g.root_) v ∧ c = t0 + 1⌝⦄ := by
  mvcgen [cp.Tree.depth]
  all_goals simp_all +zetaDelta

theorem cost_depth_spec {Cost E : Type} [Inhabited Cost] (g : cp.Tree Cost E) (v : Int) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.Tree.cost_depth g v
    ⦃⇓ r c => ⌜r = get (get g.cost_depth_ g.root_) v ∧ c = t0 + 1⌝⦄ := by
  mvcgen [cp.Tree.cost_depth]
  all_goals simp_all +zetaDelta

/-- `build_ancestor()`: the doubling table of the parent row of the root. -/
theorem build_ancestor_spec {Cost E : Type} (g : cp.Tree Cost E) (n : Nat) (hn : g.n_ = n) (hn0 : 0 < n)
    (hn31 : n < 2 ^ 31) (hP : (get g.parent_ g.root_).size = n)
    (hPr : ∀ x : Nat, x < n → 0 ≤ (get g.parent_ g.root_)[x]! ∧ (get g.parent_ g.root_)[x]! < n) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.Tree.build_ancestor g
    ⦃⇓ r c => ⌜r = { g with ancestor_ := r.ancestor_ } ∧
      TabK r.ancestor_ (fun x => (get g.parent_ g.root_)[x.toNat]!) n (bitWidth (max (n - 1) 1)) ∧
      n ≤ 2 ^ bitWidth (max (n - 1) 1) ∧ 1 ≤ bitWidth (max (n - 1) 1) ∧
      c ≤ t0 + 4 + 2 * n + 3 * bitWidth (max (n - 1) 1) + bitWidth (max (n - 1) 1) * (1 + 2 * n)⌝⦄ := by
  have hk : (UInt64.ofInt (max (g.n_ - 1) 1)).toNat = max (n - 1) 1 := by
    have : max (g.n_ - 1) 1 = ((max (n - 1) 1 : Nat) : Int) := by rw [hn]; omega
    rw [this]
    simp only [UInt64.ofInt, UInt64.toNat_ofNat']
    rw [Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast, Nat.mod_eq_of_lt (by omega)]
  have hD := fun t => Doubling.doubling_spec (get g.parent_ g.root_) (UInt64.ofInt (max (g.n_ - 1) 1))
    (by rw [hk]; omega) (by rw [hP]; omega) (fun i hi => by rw [hP] at hi ⊢; exact hPr i hi) t
  have hW := lt_pow_bitWidth (max (n - 1) 1)
  have hW1 : 1 ≤ bitWidth (max (n - 1) 1) := by
    have := lt_bitWidth (m := 0) (n := max (n - 1) 1) (by simp); omega
  mvcgen [cp.Tree.build_ancestor]
  apply (Triple.iff.mp (wp_of_triple (fun t => hD t))) _
  · intro A c ⟨hsz, hrows, hc⟩
    rw [hk] at hsz hc
    refine ⟨by cases g; rfl, ⟨hsz, fun k hk' x hx => ?_⟩, by omega, hW1, by rw [hP] at hc; omega⟩
    have := (hrows k (by omega)).2 x (by rw [hP]; exact hx)
    rw [this]; rfl

theorem lca_wp {Cost E : Type} (g : cp.Tree Cost E) (n r W : Nat) (q dep : Nat → Nat) (T : RT n r q dep)
    (f : Int → Int) (hf : ∀ x : Nat, x < n → f x = ((up r q x : Nat) : Int)) (hroot : g.root_ = r)
    (hD : ∀ x : Nat, x < n → get (get g.depth_ r) x = dep x) (hA : TabK g.ancestor_ f n W) (hW : n ≤ 2 ^ W)
    (hW1 : 1 ≤ W) (hn : n < 2 ^ 30) (u v : Int) {Q : PostCond Int PS} :
    ⦃fun t => ⌜0 ≤ u ∧ u < n ∧ 0 ≤ v ∧ v < n ∧ ∀ (res : Int) c, (res = (L r q dep u.toNat v.toNat : Int) ∧
      c ≤ t + 4 + bitWidth n + W) → (Q.1 res c).down⌝⦄ cp.Tree.lowest_common_ancestor g u v ⦃Q⦄ := by
  apply Triple.iff.mpr
  intro t ⟨hu0, hun, hv0, hvn, hk⟩
  have e1 : ((u.toNat : Nat) : Int) = u := by omega
  have e2 : ((v.toNat : Nat) : Int) = v := by omega
  have W' := wp_of_triple (Q := Q) (fun t0 => by
    have := lca_spec g n r W q dep T f hf hroot hD hA hW hW1 hn u.toNat v.toNat (by omega) (by omega) t0
    rw [e1, e2] at this; exact this)
  exact (Triple.iff.mp W') t hk

/-- `distance(u, v)`: the cost depths of `u` and `v` minus twice that of their lowest common ancestor. -/
theorem distance_spec {E : Type} (g : cp.Tree Int E) (n r W : Nat) (q dep : Nat → Nat) (T : RT n r q dep)
    (f : Int → Int) (hf : ∀ x : Nat, x < n → f x = ((up r q x : Nat) : Int)) (hroot : g.root_ = r)
    (hD : ∀ x : Nat, x < n → get (get g.depth_ r) x = dep x) (hA : TabK g.ancestor_ f n W) (hW : n ≤ 2 ^ W)
    (hW1 : 1 ≤ W) (hn : n < 2 ^ 30) (hn_ : g.n_ = n) (u v : Nat) (hu : u < n) (hv : v < n) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.Tree.distance g u v
    ⦃⇓ res c => ⌜res = (get (get g.cost_depth_ r) u) + (get (get g.cost_depth_ r) v) -
        2 * get (get g.cost_depth_ r) (L r q dep u v) ∧ c ≤ t0 + 5 + bitWidth n + W⌝⦄ := by
  have hL : ∀ (g' : cp.Tree Int E) (a b : Int) {Q : PostCond Int PS},
      ⦃fun t => ⌜g' = g ∧ 0 ≤ a ∧ a < n ∧ 0 ≤ b ∧ b < n ∧ ∀ (res : Int) c, (res = (L r q dep a.toNat b.toNat : Int) ∧
        c ≤ t + 4 + bitWidth n + W) → (Q.1 res c).down⌝⦄ cp.Tree.lowest_common_ancestor g' a b ⦃Q⦄ := by
    intro g' a b Q
    apply Triple.iff.mpr
    intro t ⟨hg, h⟩
    subst hg
    exact (Triple.iff.mp (lca_wp (Q := Q) g' n r W q dep T f hf hroot hD hA hW hW1 hn a b)) t h
  mvcgen [cp.Tree.distance, hL]
  case vc1.isTrue.isTrue.isTrue.isTrue =>
    rename_i h0
    refine ⟨by cases g; rfl, by omega, by omega, by omega, by omega, ?_⟩
    intro res c hres hc
    refine wp_at c ?_
    mvcgen
    simp +zetaDelta only [hroot, hres, Int.toNat_natCast]
    refine ⟨by push_cast; ring, by omega⟩
  all_goals (rename_i h; simp only [decide_eq_true_eq] at h; omega)

end Proofs.Cpp.Tree
