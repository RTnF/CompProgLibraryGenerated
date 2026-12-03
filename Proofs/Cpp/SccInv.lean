import Proofs.Cpp.Lib.Basic

/-! # Tarjan's algorithm: the invariant of `scc` (library/graph/scc.hpp)

The graph is given by CSR arrays: the arcs leaving `u` are `target[head[u] .. head[u + 1])` (`E`). The state of the
explicit-stack DFS is `ord`, `low`, `ids`, `it` (vertex arrays), the Tarjan stack `vis` (visited, not yet assigned to a
component, in increasing `ord`), the call stack `stk`, the counters `now` (visited vertices) and `groups`
(components found). `ord v = -1`: white; `0 ≤ ord v < now`: active (in `vis`); `ord v = N`: assigned (`ids v` is its
component, components are found in reverse topological order).
-/

open Proofs.Cpp

namespace Proofs.Cpp.Scc

/-- An arc of the CSR arrays. -/
def E (head target : Array Int) (u w : Nat) : Prop :=
  ∃ k : Nat, head[u]! ≤ (k : Int) ∧ (k : Int) < head[u + 1]! ∧ target[k]! = (w : Int)

/-- Reachability by arcs. -/
inductive Reach (head target : Array Int) : Nat → Nat → Prop where
  | refl (u : Nat) : Reach head target u u
  | step {u v w : Nat} : E head target u v → Reach head target v w → Reach head target u w

theorem Reach.trans {head target : Array Int} {u v w : Nat} (h1 : Reach head target u v)
    (h2 : Reach head target v w) : Reach head target u w := by
  induction h1 with
  | refl => exact h2
  | step e _ ih => exact Reach.step e (ih h2)

theorem Reach.single {head target : Array Int} {u v : Nat} (e : E head target u v) : Reach head target u v :=
  Reach.step e (Reach.refl v)

/-- `v` is active: visited and not yet assigned. -/
def Act (N : Nat) (ord : Array Int) (v : Nat) : Prop := 0 ≤ ord[v]! ∧ ord[v]! < N

/-- The vertices as natural numbers. -/
def vl (a : Array Int) : List Nat := a.toList.map Int.toNat

/-- The invariant of the DFS (all phases). -/
structure Inv (N : Nat) (head target : Array Int) (ord low ids it vis stk : Array Int) (now groups : Nat) : Prop where
  szo : ord.size = N
  szl : low.size = N
  szi : ids.size = N
  szt : it.size = N
  hsz : head.size = N + 1
  head_nonneg : ∀ u ≤ N, 0 ≤ head[u]!
  head_mono : ∀ u < N, head[u]! ≤ head[u + 1]!
  tgt : ∀ u < N, ∀ k : Nat, head[u]! ≤ (k : Int) → (k : Int) < head[u + 1]! → 0 ≤ target[k]! ∧ (target[k]!).toNat < N
  ord_range : ∀ v < N, ord[v]! = -1 ∨ (0 ≤ ord[v]! ∧ ord[v]! < now) ∨ ord[v]! = N
  now_le : now ≤ N
  vis_range : ∀ x ∈ vis.toList, 0 ≤ x ∧ x < N
  stk_range : ∀ x ∈ stk.toList, 0 ≤ x ∧ x < N
  vis_sorted : (vl vis).Pairwise (fun a b => ord[a]! < ord[b]!)
  vis_mem : ∀ v < N, Act N ord v ↔ v ∈ vl vis
  stk_sub : (vl stk).Sublist (vl vis)
  stk_edge : ∀ k (h : k + 1 < (vl stk).length), E head target (vl stk)[k] (vl stk)[k + 1]
  it_gray : ∀ g ∈ vl stk, head[g]! ≤ it[g]! ∧ it[g]! ≤ head[g + 1]!
  it_fin : ∀ v < N, ord[v]! ≠ -1 → v ∉ vl stk → it[v]! = head[v + 1]!
  scanned : ∀ v < N, ord[v]! ≠ -1 → ∀ k : Nat, head[v]! ≤ (k : Int) → (k : Int) < it[v]! →
    ord[(target[k]!).toNat]! ≠ -1 ∧ (Act N ord (target[k]!).toNat → low[v]! ≤ ord[(target[k]!).toNat]!)
  low_le : ∀ v < N, Act N ord v → low[v]! ≤ ord[v]!
  low_fin : ∀ v < N, Act N ord v → v ∉ vl stk → low[v]! < ord[v]!
  low_wit : ∀ v < N, Act N ord v → ∃ x < N, Act N ord x ∧ ord[x]! = low[v]! ∧ Reach head target v x
  prop : ∀ u < N, Act N ord u → u ∉ vl stk → ∀ g ∈ vl stk, ord[g]! < ord[u]! →
    (∀ g' ∈ vl stk, ord[g']! < ord[u]! → ord[g']! ≤ ord[g]!) → low[g]! ≤ low[u]!
  gray_reach : ∀ g ∈ vl stk, ∀ u < N, Act N ord u → ord[g]! ≤ ord[u]! → Reach head target g u
  asg_closed : ∀ u < N, ord[u]! = N → ∀ y < N, E head target u y → ord[y]! = N
  asg_ids : ∀ u < N, ord[u]! = N → 0 ≤ ids[u]! ∧ ids[u]! < groups
  asg_scc : ∀ u < N, ∀ w < N, ord[u]! = N → ord[w]! = N →
    (ids[u]! = ids[w]! ↔ Reach head target u w ∧ Reach head target w u)
  asg_topo : ∀ u < N, ∀ y < N, ord[u]! = N → E head target u y → ids[y]! ≤ ids[u]!
  asg_used : ∀ g < groups, ∃ u < N, ord[u]! = N ∧ ids[u]! = g
  now_cnt : now = ((List.range N).filter (fun v => ord[v]! ≠ -1)).length
  phase_stk : ∀ h : 0 < (vl stk).length, ∀ u < N, Act N ord u → ord[(vl stk)[0]]! ≤ ord[u]!
  phase_empty : vl stk = [] → vl vis = []

/-! ## Basic facts -/

theorem set_get_int (v : Array Int) (i : Nat) (x : Int) (k : Nat) (hi : i < v.size) :
    (set v (i : Int) x)[k]! = if k = i then x else v[k]! := by
  rw [getElemBang_set v i x k (by simpa using hi)]; simp

theorem vl_push (a : Array Int) (x : Nat) : vl (a.push (x : Int)) = vl a ++ [x] := by
  simp [vl]

theorem vl_pop (a : Array Int) : vl a.pop = (vl a).dropLast := by
  simp [vl, List.map_dropLast]

theorem vl_length (a : Array Int) : (vl a).length = a.size := by simp [vl]

theorem back_eq (a : Array Int) (h : 0 < a.size) (hr : ∀ x ∈ a.toList, 0 ≤ x) :
    back a = (((vl a).getLast (by rw [← List.length_pos_iff, vl_length]; exact h) : Nat) : Int) := by
  unfold back vl
  rw [Array.back!_eq_back?, Array.back?_eq_getElem?]
  rw [List.getLast_map]
  simp [Array.getElem?_eq_getElem (show a.size - 1 < a.size by omega), List.getLast_eq_getElem]
  have := hr a[a.size - 1] (Array.getElem_mem_toList _)
  omega

theorem Reach.closed {N : Nat} {head target ord : Array Int}
    (hc : ∀ u < N, ord[u]! = N → ∀ y < N, E head target u y → ord[y]! = N)
    (hE : ∀ u y, E head target u y → y < N) {u y : Nat} (hu : u < N) (h : Reach head target u y)
    (ho : ord[u]! = N) : ord[y]! = N := by
  induction h with
  | refl => exact ho
  | step e _ ih => exact ih (hE _ _ e) (hc _ hu ho _ (hE _ _ e) e)

end Proofs.Cpp.Scc
