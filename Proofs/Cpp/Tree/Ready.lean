import Proofs.Cpp.Tree.RootRow
import Proofs.Cpp.Tree.ParentTree
import Proofs.Cpp.Tree.Path

/-! # From the constructors to `Ready` (library/tree/tree.hpp)

`TreeG` depends only on the rows of the vertices (`treeG_congr`). After a constructor on a tree, the state is good
with the row of the root built; `build_ancestor()` then gives `Ready` (`build_ancestor_ready`), the state of the
statements about `ancestor`, `lowest_common_ancestor` and `distance` (`Proofs/Cpp/Tree/RootRow.lean`). -/

open Std.Do Proofs.Cpp Proofs.Cpp.Gen Proofs.TreeMetric

namespace Proofs.Cpp.Tree

theorem treeG_congr {n : Nat} {G G' : Nat → List (Int × Int)} {r : Nat} {p d : Nat → Nat} {c : Nat → Int}
    (h : ∀ v, v < n → G v = G' v) (T : TreeG n G r p d c) : TreeG n G' r p d c where
  rt := T.rt
  arcs := fun v hv e he => T.arcs v hv e (by rw [h v hv]; exact he)
  full := fun v w hvw => by rw [← h v hvw.1]; exact T.full v w hvw
  nodup := fun v hv => by rw [← h v hv]; exact T.nodup v hv

variable {E : Type} [Inhabited E] [Field "to" E Int] [Field "cost" E Int]

theorem build_ancestor_ready (g : cp.Tree Int E) (n : Nat) (G : Good g n) {r0 : Nat} {p d : Nat → Nat}
    {c : Nat → Int} (T : TreeG n (gr g.adj) r0 p d c) (h0 : 0 ≤ g.root_) (hrn : g.root_ < n)
    (hb : get g.farthest_node_ g.root_ ≠ -1) (hn : n < 2 ^ 30) (t0 : Nat) :
    ⦃fun k => ⌜k = t0⌝⦄ cp.Tree.build_ancestor g
    ⦃⇓ res k => ⌜Ready res n (bitWidth (max (n - 1) 1)) r0 p d c ∧ res.adj = g.adj ∧ res.root_ = g.root_ ∧
      k ≤ t0 + 4 + 2 * n + 3 * bitWidth (max (n - 1) 1) + bitWidth (max (n - 1) 1) * (1 + 2 * n)⌝⦄ := by
  obtain ⟨_, hPs, hPr, _, _, _, _⟩ := root_row g n G T h0 hrn hb
  have hn0 : 0 < n := by omega
  obtain ⟨res, k, hrun, hres, htab, hW, hW1, hk⟩ :=
    run_of_triple (build_ancestor_spec g n G.n_eq hn0 (by omega) hPs hPr t0)
  apply triple_of_run res k hrun
  have e : res = { g with ancestor_ := res.ancestor_ } := hres
  refine ⟨?_, by rw [e], by rw [e], hk⟩
  rw [e]
  exact { good := { G with }, tree := T, root0 := h0, rootn := hrn, built := hb, tab := htab, levels := hW,
          level1 := hW1, small := hn }

end Proofs.Cpp.Tree
