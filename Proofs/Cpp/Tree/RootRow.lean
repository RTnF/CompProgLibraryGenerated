import Proofs.Cpp.Tree.Lca
import Proofs.Math.TreeAgree

/-! # The row of the root on a tree (library/tree/tree.hpp)

On a tree, the built row of the root `rt` is a rooted presentation: the parent `q x = parent_[rt][x]` (the next
vertex on the simple walk from `x` to `rt`), the depth `dep x = depth_[rt][x]` (the number of edges to `rt`) and the
cost depth `cost_depth_[rt][x] = D rt x` (`root_row`). With the ancestor table of `build_ancestor()`:
* `ancestor_tree`: `ancestor(v, i)` is the `i`-th vertex up from `v` (the root when `i ≥ dep v`);
* `lca_tree`: `lowest_common_ancestor(u, v)` is the lowest common ancestor in this presentation;
* `distance_tree`: `distance(u, v) = D u v`, the weight of the simple walk between `u` and `v`. -/

open Std.Do Proofs.Cpp Proofs.Cpp.Gen Proofs.TreeMetric

namespace Proofs.Cpp.Tree

variable {E : Type} [Inhabited E] [Field "to" E Int] [Field "cost" E Int]

/-- The parent function of the row of the root. -/
def rq (g : cp.Tree Int E) (x : Nat) : Nat := ((get g.parent_ g.root_)[x]!).toNat
/-- The depth function of the row of the root. -/
def rdepth (g : cp.Tree Int E) (x : Nat) : Nat := ((get g.depth_ g.root_)[x]!).toNat

theorem root_row (g : cp.Tree Int E) (n : Nat) (G : Good g n) {r0 : Nat} {p d : Nat → Nat} {c : Nat → Int}
    (T : TreeG n (gr g.adj) r0 p d c) (h0 : 0 ≤ g.root_) (hrn : g.root_ < n)
    (hb : get g.farthest_node_ g.root_ ≠ -1) :
    RT n g.root_.toNat (rq g) (rdepth g) ∧ (get g.parent_ g.root_).size = n ∧
    (∀ x : Nat, x < n → 0 ≤ (get g.parent_ g.root_)[x]! ∧ (get g.parent_ g.root_)[x]! < n) ∧
    (∀ x : Nat, x < n → get (get g.depth_ (g.root_.toNat : Int)) x = rdepth g x) ∧
    (∀ x : Nat, x < n → (get g.parent_ g.root_)[x]! = ((up g.root_.toNat (rq g) x : Nat) : Int)) ∧
    (∀ x : Nat, x < n → x ≠ g.root_.toNat →
      ∃ t, SWalk (Adj n r0 p) x g.root_.toNat (x :: rq g x :: t)) ∧
    (∀ x : Nat, x < n → (get g.cost_depth_ g.root_)[x]! = D r0 p d c g.root_.toNat x) := by
  set rt := g.root_.toNat with hrt
  have hrti : (rt : Int) = g.root_ := by omega
  have hb' : get g.farthest_node_ (rt : Int) ≠ -1 := by rw [hrti]; exact hb
  obtain ⟨pl, hspl, hpl, hcl, hps, hds, hcs, hdnn, htree, _, _, _, _, hPs, _, _⟩ := G.built rt (by omega) hb'
  rw [hrti] at hps hds hcs hdnn htree hPs
  have S := search_tree T (by omega) hspl hpl hcl hds hcs hdnn htree
  have hall : ∀ x, x < n → x ∈ pl := fun x hx => (S x hx).1
  have RT' : RT n rt (rq g) (rdepth g) :=
    { root_lt := by omega
      root_d := by simp [rdepth, hds]
      par_lt := fun x hx hxr => by
        obtain ⟨h1, h2, _⟩ := htree x (hall x hx) hxr; exact hpl _ h2
      par_d := fun x hx hxr => by
        obtain ⟨h1, h2, k, _, h5, _⟩ := htree x (hall x hx) hxr
        have := hdnn _ h2
        simp only [rdepth, rq]; omega }
  refine ⟨RT', hPs, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx hxr => ?_, fun x hx => ?_⟩
  · by_cases hxr : x = rt
    · subst hxr; rw [hps]; omega
    · obtain ⟨h1, h2, _⟩ := htree x (hall x hx) hxr
      have := hpl _ h2; omega
  · rw [hrti, get_natCast]; simp only [rdepth]; have := hdnn x (hall x hx); omega
  · simp only [up]
    split
    · rename_i h; subst h; rw [hps]; omega
    · rename_i hxr; obtain ⟨h1, _⟩ := htree x (hall x hx) hxr; simp only [rq]; omega
  · exact ((S x hx).2.2.2 hxr).2
  · exact (S x hx).2.1

/-- The state after the construction and `build_ancestor()`: a good state of a tree whose root row is built and
whose ancestor table is the doubling table of the parent row with `W` levels. -/
structure Ready (g : cp.Tree Int E) (n W : Nat) (r0 : Nat) (p d : Nat → Nat) (c : Nat → Int) : Prop where
  good : Good g n
  tree : TreeG n (gr g.adj) r0 p d c
  root0 : 0 ≤ g.root_
  rootn : g.root_ < n
  built : get g.farthest_node_ g.root_ ≠ -1
  tab : TabK g.ancestor_ (fun y => (get g.parent_ g.root_)[y.toNat]!) n W
  levels : n ≤ 2 ^ W
  level1 : 1 ≤ W
  small : n < 2 ^ 30

section
variable {g : cp.Tree Int E} {n W r0 : Nat} {p d : Nat → Nat} {c : Nat → Int} (R : Ready g n W r0 p d c)
include R

theorem ready_f : ∀ x : Nat, x < n →
    (fun y : Int => (get g.parent_ g.root_)[y.toNat]!) (x : Int) = ((up g.root_.toNat (rq g) x : Nat) : Int) := by
  intro x hx
  exact (root_row g n R.good R.tree R.root0 R.rootn R.built).2.2.2.2.1 x hx

/-- `ancestor(v, i)`: the vertex `i` steps up from `v` towards the root. -/
theorem ancestor_tree (v i : Nat) (hv : v < n) (hi : i < n) (t0 : Nat) :
    ⦃fun k => ⌜k = t0⌝⦄ cp.Tree.ancestor g v i
    ⦃⇓ res k => ⌜res = (((up g.root_.toNat (rq g))^[i] v : Nat) : Int) ∧ k = t0 + 2 + bitWidth i⌝⦄ := by
  obtain ⟨RT', _, _, _, _, _, _⟩ := root_row g n R.good R.tree R.root0 R.rootn R.built
  have hf := ready_f R
  obtain ⟨res, k, hrun, hres, hk⟩ := run_of_triple (ancestor_spec g _ n v i (f_range RT' _ hf) (by omega)
    (by omega) (by have := R.small; omega) (tabOK_of RT' _ R.tab R.levels i hi) t0)
  apply triple_of_run res k hrun
  simp only [Int.toNat_natCast] at hres hk
  exact ⟨by rw [hres, f_iter RT' _ hf _ _ hv], hk⟩

/-- `lowest_common_ancestor(u, v)` in the tree rooted at the root. -/
theorem lca_tree (u v : Nat) (hu : u < n) (hv : v < n) (t0 : Nat) :
    ⦃fun k => ⌜k = t0⌝⦄ cp.Tree.lowest_common_ancestor g u v
    ⦃⇓ res k => ⌜res = L g.root_.toNat (rq g) (rdepth g) u v ∧ k ≤ t0 + 4 + bitWidth n + W⌝⦄ := by
  obtain ⟨RT', _, _, hD, _, _, _⟩ := root_row g n R.good R.tree R.root0 R.rootn R.built
  have := lca_spec g n g.root_.toNat W (rq g) (rdepth g) RT' _ (ready_f R) (by have := R.root0; omega) hD R.tab
    R.levels R.level1 R.small u v hu hv t0
  exact this

/-- `distance(u, v)` is the tree distance. -/
theorem distance_tree (u v : Nat) (hu : u < n) (hv : v < n) (t0 : Nat) :
    ⦃fun k => ⌜k = t0⌝⦄ cp.Tree.distance g u v
    ⦃⇓ res k => ⌜res = D r0 p d c u v ∧ k ≤ t0 + 5 + bitWidth n + W⌝⦄ := by
  obtain ⟨RT', _, _, hD, _, hwalk, hCd⟩ := root_row g n R.good R.tree R.root0 R.rootn R.built
  set rt := g.root_.toNat with hrt
  have hrti : g.root_ = (rt : Int) := by have := R.root0; omega
  have hrtn : rt < n := by have := R.rootn; omega
  obtain ⟨res, k, hrun, hres, hk⟩ := run_of_triple (distance_spec g n rt W (rq g) (rdepth g) RT' _ (ready_f R)
    hrti hD R.tab R.levels R.level1 R.small R.good.n_eq u v hu hv t0)
  apply triple_of_run res k hrun
  refine ⟨?_, hk⟩
  have T0 := R.tree.rt
  have Rr := reroot_RT T0 hrtn
  -- the row presentation is the presentation at the root
  have hp : ∀ x, x < n → x ≠ rt → rq g x = rpar T0 rt hrtn x := by
    intro x hx hxr
    obtain ⟨t, W'⟩ := hwalk x hx hxr
    simp [rpar, rtail_eq T0 hrtn hx W']
  have hd := d_unique RT' (by
    refine { root_lt := hrtn, root_d := Rr.root_d, par_lt := fun x hx hxr => ?_, par_d := fun x hx hxr => ?_ }
    · rw [hp x hx hxr]; exact Rr.par_lt x hx hxr
    · rw [hp x hx hxr]; exact Rr.par_d x hx hxr : RT n rt (rq g) (rdep T0 rt hrtn))
  have hd' : ∀ x, x < n → rdepth g x = rdep T0 rt hrtn x := hd
  have hl := L_agree RT' Rr hp hd' hu hv
  have hCx : ∀ x, x < n → (get (get g.cost_depth_ (rt : Int)) (x : Int)) = C rt (rpar T0 rt hrtn) (rdep T0 rt hrtn)
      (rcost T0 rt hrtn c) x := by
    intro x hx; rw [get_natCast, ← hrti, hCd x hx, D_reroot T0 c hrtn hx]
  rw [hres, hCx u hu, hCx v hv, hl, hCx _ (L_lt Rr hu)]
  rw [← D_eq T0 Rr (reroot_adj T0 hrtn) (fun v w h => reroot_wt T0 hrtn c h) hu hv]
  unfold D; ring

end

end Proofs.Cpp.Tree
