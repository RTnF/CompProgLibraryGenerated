import Proofs.Cpp.Tree.BuildDepth
import Proofs.Math.TreeSearchSpec
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! # The state of `Tree<Cost, E>` (library/tree/tree.hpp)

`Good g n`: the tables have one row per vertex and the rows of every start vertex `s` with
`farthest_node_[s] ≠ -1` hold a finished search from `s` (`RowOk`). `build_depth_good`: `build_depth(f)` keeps the
state good, builds the row of `f` and changes no other row; the work is at most `3 + 7 n + 2 m`
(`m` = the number of edges in the rows). -/

open Std.Do Proofs.Cpp Proofs.Cpp.Gen Proofs.TreeDfs Proofs.TreeMetric

namespace Proofs.Cpp.Tree

variable {E : Type} [Inhabited E] [Field "to" E Int] [Field "cost" E Int]

/-- A finished search from `s`: parents `P`, depths `Dp`, cost depths `Cd`, farthest vertex `F` at `H`. -/
def RowOk (n : Nat) (G : Nat → List (Int × Int)) (s : Nat) (P Dp Cd : Array Int) (F H : Int) : Prop :=
  ∃ pl : List Nat, s ∈ pl ∧ (∀ x ∈ pl, x < n) ∧ (∀ x ∈ pl, ∀ e ∈ G x, e.1.toNat ∈ pl) ∧
    P[s]! = s ∧ Dp[s]! = 0 ∧ Cd[s]! = 0 ∧ (∀ x ∈ pl, 0 ≤ Dp[x]!) ∧
    (∀ x ∈ pl, x ≠ s → 0 ≤ P[x]! ∧ P[x]!.toNat ∈ pl ∧
      ∃ k, ((x : Int), k) ∈ G P[x]!.toNat ∧ Dp[x]! = Dp[P[x]!.toNat]! + 1 ∧ Cd[x]! = Cd[P[x]!.toNat]! + k) ∧
    0 ≤ F ∧ F.toNat ∈ pl ∧ H = Cd[F.toNat]! ∧ (∀ x ∈ pl, Cd[x]! ≤ H) ∧
    P.size = n ∧ Dp.size = n ∧ Cd.size = n

/-- The number of edges in the rows. -/
def edgeCount (adj : Array (Array E)) (n : Nat) : Nat := ((List.range n).map fun v => (adj[v]!).size).sum

structure Good (g : cp.Tree Int E) (n : Nat) : Prop where
  n_eq : g.n_ = n
  adj_size : g.adj.size = n
  parent_size : g.parent_.size = n
  depth_size : g.depth_.size = n
  cost_size : g.cost_depth_.size = n
  far_size : g.farthest_node_.size = n
  height_size : g.height_.size = n
  graph : GraphOk n (gr g.adj)
  small : 2 * n + 1 < 2 ^ 64
  built : ∀ s, s < n → get g.farthest_node_ s ≠ -1 →
    RowOk n (gr g.adj) s (get g.parent_ s) (get g.depth_ s) (get g.cost_depth_ s)
      (get g.farthest_node_ s) (get g.height_ s)

theorem sum_le_range (w : Nat → Nat) : ∀ (n : Nat) (l : List Nat), l.Nodup → (∀ x ∈ l, x < n) →
    (l.map w).sum ≤ ((List.range n).map w).sum := by
  intro n
  induction n with
  | zero => intro l _ h; cases l with
    | nil => simp
    | cons x _ => exact absurd (h x List.mem_cons_self) (by omega)
  | succ n ih =>
    intro l hnd h
    rw [List.range_succ, List.map_append, List.sum_append]
    by_cases hn : n ∈ l
    · have hp := List.perm_cons_erase hn
      rw [(hp.map w).sum_eq, List.map_cons, List.sum_cons]
      have hnd' := (hp.nodup_iff.1 hnd)
      have := ih (l.erase n) (List.nodup_cons.1 hnd').2 (fun x hx => by
        have hx' := List.mem_of_mem_erase hx
        have := h x hx'
        have : x ≠ n := fun e => (List.nodup_cons.1 hnd').1 (e ▸ hx)
        omega)
      simp; omega
    · have := ih l hnd (fun x hx => by have := h x hx; have : x ≠ n := fun e => hn (e ▸ hx); omega)
      simp; omega

theorem scanWork_le (adj : Array (Array E)) {n : Nat} {pl : List Nat} (hnd : pl.Nodup) (hlt : ∀ x ∈ pl, x < n) :
    scanWork adj pl ≤ 3 * n + 2 * edgeCount adj n := by
  have := sum_le_range (fun x => 3 + 2 * (gr adj x).length) n pl hnd hlt
  unfold scanWork; refine le_trans this (le_of_eq ?_)
  unfold edgeCount
  clear this hnd hlt
  induction n with
  | zero => rfl
  | succ n ih => simp [List.range_succ, List.sum_append, gr] at ih ⊢; rw [ih]; ring

/-- The tables other than row `f`. -/
def SameOff (g g' : cp.Tree Int E) (f : Nat) : Prop :=
  g'.n_ = g.n_ ∧ g'.root_ = g.root_ ∧ g'.adj = g.adj ∧ g'.ancestor_ = g.ancestor_ ∧
  ∀ s : Nat, s ≠ f → get g'.parent_ s = get g.parent_ s ∧ get g'.depth_ s = get g.depth_ s ∧
    get g'.cost_depth_ s = get g.cost_depth_ s ∧ get g'.farthest_node_ s = get g.farthest_node_ s ∧
    get g'.height_ s = get g.height_ s

theorem get_set_ne {α : Type} [Inhabited α] (a : Array α) (i : Nat) (x : α) (s : Nat) (h : s ≠ i) :
    get (set a i x) s = get a s := by
  by_cases hi : i < a.size
  · rw [get_eq, get_eq, Int.toNat_natCast, getElemBang_set a i x s (by simpa using hi)]
    simp [h]
  · have : set a i x = a := by
      simp [Proofs.Cpp.set, Array.setIfInBounds, hi]
    rw [this]

theorem get_row_set' {α : Type} [Inhabited α] (a : Array α) {f : Nat} (hf : f < a.size) (x : α) :
    get (set a f x) f = x := get_set_self a f x (by omega) (by simpa using hf)

/-- `build_depth(f)` on a good state. -/
theorem build_depth_good (g : cp.Tree Int E) (n f : Nat) (G : Good g n) (hf : f < n) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.Tree.build_depth g f
    ⦃⇓ r c => ⌜Good r n ∧ get r.farthest_node_ f ≠ -1 ∧ SameOff g r f ∧ r.adj = g.adj ∧
      (get g.farthest_node_ f ≠ -1 → r = g) ∧ c ≤ t0 + 3 + 7 * n + 2 * edgeCount g.adj n⌝⦄ := by
  by_cases hb : get g.farthest_node_ f = -1
  · obtain ⟨r, c, hrun, st, pl, mc, fa, I, M, hS, hr, hc⟩ :=
      run_of_triple (build_depth_spec g f n G.n_eq hf (by rw [G.parent_size]; exact hf)
        (by rw [G.depth_size]; exact hf) (by rw [G.cost_size]; exact hf) hb G.graph G.small t0)
    obtain ⟨hfpl, hcl, htree, hfa0, hfapl, hmc, hmax, _, hdnn⟩ := final_facts G.graph I M hS hf
    have hpf : f < g.parent_.size := by rw [G.parent_size]; exact hf
    have hdf : f < g.depth_.size := by rw [G.depth_size]; exact hf
    have hcf : f < g.cost_depth_.size := by rw [G.cost_size]; exact hf
    have hff : f < g.farthest_node_.size := by rw [G.far_size]; exact hf
    have hhf : f < g.height_.size := by rw [G.height_size]; exact hf
    have rowP : st.1 = set g.parent_ f (P f st) := I.rowP
    have rowD : st.2.1 = set g.depth_ f (Dp f st) := I.rowD
    have rowC : st.2.2.1 = set g.cost_depth_ f (Cd f st) := I.rowC
    subst hr
    apply triple_of_run _ c hrun
    have hfa : get (set g.farthest_node_ f fa) f = fa := get_row_set' g.farthest_node_ hff fa
    have hfH : get (set g.height_ f mc) f = mc := get_row_set' g.height_ hhf mc
    refine ⟨?_, by simp only; rw [hfa]; omega, ?_, rfl, fun h => absurd hb h, ?_⟩
    · refine { n_eq := G.n_eq, adj_size := G.adj_size, parent_size := by simp only; rw [rowP, size_set]; exact G.parent_size
               depth_size := by simp only; rw [rowD, size_set]; exact G.depth_size
               cost_size := by simp only; rw [rowC, size_set]; exact G.cost_size
               far_size := by simp only [size_set]; exact G.far_size
               height_size := by simp only [size_set]; exact G.height_size
               graph := G.graph, small := G.small, built := ?_ }
      intro s hs hbs
      simp only at hbs ⊢
      by_cases hsf : s = f
      · subst hsf
        rw [hfa, hfH]
        have e1 : get st.1 s = P s st := rfl
        have e2 : get st.2.1 s = Dp s st := rfl
        have e3 : get st.2.2.1 s = Cd s st := rfl
        rw [e1, e2, e3]
        exact ⟨pl, hfpl, I.pllt, hcl, I.pf, I.df, I.cf, hdnn, htree, hfa0, hfapl, hmc, hmax, I.szP, I.szD, I.szC⟩
      · rw [get_set_ne _ _ _ _ hsf] at hbs ⊢
        rw [get_set_ne _ _ _ _ hsf]
        rw [rowP, rowD, rowC, get_set_ne _ _ _ _ hsf, get_set_ne _ _ _ _ hsf, get_set_ne _ _ _ _ hsf]
        exact G.built s hs hbs
    · refine ⟨rfl, rfl, rfl, rfl, fun s hs => ?_⟩
      simp only
      rw [rowP, rowD, rowC]
      exact ⟨get_set_ne _ _ _ _ hs, get_set_ne _ _ _ _ hs, get_set_ne _ _ _ _ hs, get_set_ne _ _ _ _ hs,
        get_set_ne _ _ _ _ hs⟩
    · have := scanWork_le g.adj I.plnd I.pllt; omega
  · obtain ⟨r, c, hrun, hr, hc⟩ := run_of_triple (build_depth_built g f hb t0)
    subst hr
    apply triple_of_run _ c hrun
    refine ⟨G, hb, ⟨rfl, rfl, rfl, rfl, fun s _ => ⟨rfl, rfl, rfl, rfl, rfl⟩⟩, rfl, fun _ => rfl, by omega⟩

/-- `build_depth` as a step for `mvcgen`: the precondition carries the good state and the vertex bound. -/
theorem build_depth_wp (g : cp.Tree Int E) (f : Int) (n : Nat) {Q : PostCond (cp.Tree Int E) PS} :
    ⦃fun t => ⌜Good g n ∧ 0 ≤ f ∧ f < n ∧ ∀ r c, (Good r n ∧ get r.farthest_node_ f ≠ -1 ∧ SameOff g r f.toNat ∧
        r.adj = g.adj ∧ (get g.farthest_node_ f ≠ -1 → r = g) ∧ c ≤ t + 3 + 7 * n + 2 * edgeCount g.adj n) →
        (Q.1 r c).down⌝⦄ cp.Tree.build_depth g f ⦃Q⦄ := by
  apply Triple.iff.mpr
  intro t hv
  obtain ⟨G, h0, hf, hk⟩ := hv
  have hfi : ((f.toNat : Nat) : Int) = f := by omega
  have W := wp_of_triple (Q := Q) (fun t0 => by
    have := build_depth_good g n f.toNat G (by omega) t0
    rw [hfi] at this; exact this)
  apply (Triple.iff.mp W) t
  intro r c h
  exact hk r c h

end Proofs.Cpp.Tree
