import Proofs.Math.TreeReroot
import Proofs.Math.TreeDfs

/-! # The search of `Tree::build_depth` on a tree (library/tree/tree.hpp)

`TreeG n G r p d c`: the adjacency lists `G` (pairs `(head, cost)`) are a tree presented by `RT n r p d` with edge
costs `c` (the cost of the edge between `v` and its parent `p v` is `c v`): every edge joins adjacent vertices with
their cost, every adjacent pair has an edge, and no row repeats a head. The edges of the C++ class come in both
directions, so the rows describe the undirected tree.

`search_tree`: after the search from `f` (`TreeDfs.final_facts`), every vertex is visited, the cost depth of `x`
is the distance `D f x`, its depth is the number of edges `D₁ f x` (unit costs), and the parent of `x ≠ f` is the
second vertex of the simple walk from `x` to `f`. -/

namespace Proofs.TreeMetric

open Proofs.TreeDfs

/-- The rows `G` describe the tree `RT n r p d` with edge costs `c`. -/
structure TreeG (n : Nat) (G : Nat → List (Int × Int)) (r : Nat) (p d : Nat → Nat) (c : Nat → Int) : Prop where
  rt : RT n r p d
  arcs : ∀ v, v < n → ∀ e ∈ G v, 0 ≤ e.1 ∧ Adj n r p v e.1.toNat ∧ e.2 = wt r p c v e.1.toNat
  full : ∀ v w, Adj n r p v w → ∃ k, ((w : Int), k) ∈ G v
  nodup : ∀ v, v < n → ((G v).map (·.1)).Nodup

theorem TreeG.graphOk {n : Nat} {G : Nat → List (Int × Int)} {r : Nat} {p d : Nat → Nat} {c : Nat → Int}
    (T : TreeG n G r p d c) : GraphOk n G := by
  intro x hx e he
  obtain ⟨h0, hadj, _⟩ := T.arcs x hx e he
  exact ⟨h0, by have := hadj.2.1; omega⟩

section
variable {n : Nat} {G : Nat → List (Int × Int)} {r : Nat} {p d : Nat → Nat} {c : Nat → Int}
  (T : TreeG n G r p d c)
include T

theorem wt_one {v w : Nat} : wt r p (fun _ => 1) v w = 1 := by unfold wt; split <;> rfl

theorem wsum_one : ∀ (l : List Nat), wsum (wt r p (fun _ => 1)) l = (l.length - 1 : Nat)
  | [] => rfl
  | [_] => rfl
  | x :: y :: t => by
    simp only [wsum, wt_one T, wsum_one (y :: t), List.length_cons]
    push_cast; omega

/-- The parent chains of the search are simple walks to the start vertex with the cost depth as weight. -/
theorem chain_walk {f : Nat} (hf : f < n) {pl : List Nat} {P Dp Cd : Array Int} (hfpl : f ∈ pl)
    (hpl : ∀ x ∈ pl, x < n)
    (hdf : Dp[f]! = 0) (hcf : Cd[f]! = 0) (hdnn : ∀ x ∈ pl, 0 ≤ Dp[x]!)
    (htree : ∀ x ∈ pl, x ≠ f → 0 ≤ P[x]! ∧ P[x]!.toNat ∈ pl ∧
      ∃ k, ((x : Int), k) ∈ G P[x]!.toNat ∧ Dp[x]! = Dp[P[x]!.toNat]! + 1 ∧ Cd[x]! = Cd[P[x]!.toNat]! + k) :
    ∀ (m : Nat) (x : Nat), x ∈ pl → Dp[x]! = m →
      ∃ t, SWalk (Adj n r p) x f (x :: t) ∧ wsum (wt r p c) (x :: t) = Cd[x]! ∧ t.length = m ∧
        (∀ y ∈ x :: t, y ∈ pl ∧ Dp[y]! ≤ m) ∧ (x ≠ f → t.head? = some P[x]!.toNat) := by
  intro m
  induction m with
  | zero =>
    intro x hx hm
    have hxf : x = f := by
      by_contra hne
      obtain ⟨_, hp, _, _, h, _⟩ := htree x hx hne
      have := hdnn _ hp; omega
    subst hxf
    refine ⟨[], ⟨rfl, rfl, List.isChain_singleton _, List.nodup_singleton _⟩, by simp [wsum, hcf], rfl, ?_,
      fun h => absurd rfl h⟩
    intro y hy; simp at hy; subst hy; exact ⟨hx, by omega⟩
  | succ m ih =>
    intro x hx hm
    have hxf : x ≠ f := by rintro rfl; rw [hdf] at hm; omega
    obtain ⟨hp0, hp, k, hk, hd', hc'⟩ := htree x hx hxf
    set q := P[x]!.toNat with hq
    obtain ⟨t, W, hw, hl, hy, _⟩ := ih q hp (by omega)
    have hxn := hpl x hx
    have hqn := hpl q hp
    obtain ⟨_, hadj, hkc⟩ := T.arcs q hqn _ hk
    simp only [Int.toNat_natCast] at hadj hkc
    have hadj' := adj_symm T.rt hadj
    have hxt : x ∉ q :: t := by
      intro h; have := (hy x h).2; omega
    refine ⟨q :: t, ⟨rfl, by simpa [List.getLast?_cons_cons] using W.last,
      List.isChain_cons_cons.2 ⟨hadj', W.chain⟩, List.nodup_cons.2 ⟨hxt, W.nodup⟩⟩, ?_, by simp [hl], ?_,
      fun _ => rfl⟩
    · rw [wsum, hw, hc', hkc, wt_symm T.rt c hadj]; ring
    · intro y hy'
      rcases List.mem_cons.1 hy' with rfl | hy'
      · exact ⟨hx, by omega⟩
      · have := hy y hy'; exact ⟨this.1, by omega⟩

/-- The search from `f` on a tree. -/
theorem search_tree {f : Nat} (hf : f < n) {pl : List Nat} {P Dp Cd : Array Int} (hfpl : f ∈ pl)
    (hpl : ∀ x ∈ pl, x < n) (hclosed : ∀ x ∈ pl, ∀ e ∈ G x, e.1.toNat ∈ pl)
    (hdf : Dp[f]! = 0) (hcf : Cd[f]! = 0) (hdnn : ∀ x ∈ pl, 0 ≤ Dp[x]!)
    (htree : ∀ x ∈ pl, x ≠ f → 0 ≤ P[x]! ∧ P[x]!.toNat ∈ pl ∧
      ∃ k, ((x : Int), k) ∈ G P[x]!.toNat ∧ Dp[x]! = Dp[P[x]!.toNat]! + 1 ∧ Cd[x]! = Cd[P[x]!.toNat]! + k) :
    ∀ x, x < n → x ∈ pl ∧ Cd[x]! = D r p d c f x ∧ Dp[x]! = D r p d (fun _ => 1) f x ∧
      (x ≠ f → 0 ≤ P[x]! ∧ ∃ t, SWalk (Adj n r p) x f (x :: P[x]!.toNat :: t)) := by
  have R := T.rt
  -- every vertex is visited: the visited set is closed under adjacency and contains `f`
  have hall : ∀ x, x < n → x ∈ pl := by
    intro x hx
    have hreach : Reach (Adj n r p) f x :=
      reach_trans (reach_root R hf) (reach_symm (fun _ _ h => adj_symm R h) (reach_root R hx))
    suffices ∀ a b, Reach (Adj n r p) a b → a ∈ pl → b ∈ pl from this f x hreach hfpl
    intro a b h
    induction h with
    | refl => exact id
    | step hab _ ih =>
      intro ha
      obtain ⟨k, hk⟩ := T.full _ _ hab
      exact ih (by simpa using hclosed _ ha _ hk)
  intro x hx
  have hxpl := hall x hx
  obtain ⟨m, hm⟩ : ∃ m : Nat, Dp[x]! = m := ⟨(Dp[x]!).toNat, by have := hdnn x hxpl; omega⟩
  obtain ⟨t, W, hw, hl, _, hhead⟩ := chain_walk T hf hfpl hpl hdf hcf hdnn htree m x hxpl hm
  have e1 := walk_weight R c t x f hx W
  have e2 := walk_weight R (fun _ => 1) t x f hx W
  rw [wsum_one T] at e2
  refine ⟨hxpl, ?_, ?_, ?_⟩
  · rw [← hw, e1]; unfold D; rw [L_symm R hf hx]; ring
  · rw [hm]; have : (x :: t).length - 1 = m := by simp [hl]
    rw [this] at e2; rw [e2]; unfold D; rw [L_symm R hf hx]; ring
  · intro hxf
    obtain ⟨hp0, _⟩ := htree x hxpl hxf
    refine ⟨hp0, ?_⟩
    have := hhead hxf
    cases t with
    | nil => simp at this
    | cons y t => simp at this; subst this; exact ⟨t, W⟩

end

end Proofs.TreeMetric
