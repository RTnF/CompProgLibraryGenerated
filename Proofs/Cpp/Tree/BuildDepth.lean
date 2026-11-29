import Proofs.Cpp.Gen.Tree
import Proofs.Math.TreeDfs
import Proofs.Cpp.Lib.PQ

/-! # `Tree::build_depth` (library/tree/tree.hpp): the search on any graph

For a start vertex `f` whose row is not built yet (`farthest_node_[f] = -1`), `build_depth(f)` writes the rows `f`
of `parent_`, `depth_` and `cost_depth_` and the entries `f` of `farthest_node_` and `height_`. The rows satisfy the
invariant of `Proofs/Math/TreeDfs.lean` with an empty stack (`TreeDfs.final_facts` reads them). The work is
`3 + 4 n + Σ (3 + 2 deg x)` over the visited vertices `x`. A built row is not rebuilt (`build_depth_built`). -/

open Std.Do Proofs.Cpp Proofs.Cpp.Gen Proofs.TreeDfs

namespace Proofs.Cpp.Tree

variable {E : Type} [Inhabited E] [Field "to" E Int] [Field "cost" E Int]

/-- An edge as `(head, cost)`. -/
def edgeOf (e : E) : Int × Int := (Field.get (member := "to") e, Field.get (member := "cost") e)

/-- The edges out of `v`. -/
def gr (adj : Array (Array E)) (v : Nat) : List (Int × Int) := (adj[v]!).toList.map edgeOf

/-- The work of the scans of the popped vertices. -/
def scanWork (adj : Array (Array E)) (pl : List Nat) : Nat := (pl.map fun x => 3 + 2 * (gr adj x).length).sum

theorem build_depth_built (g : cp.Tree Int E) (f : Int) (h : get g.farthest_node_ f ≠ -1) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.Tree.build_depth g f ⦃⇓ r c => ⌜r = g ∧ c = t0 + 1⌝⦄ := by
  mvcgen [cp.Tree.build_depth]
  all_goals (cases g; simp_all +zetaDelta)

theorem scanWork_append (adj : Array (Array E)) (pl : List Nat) (x : Nat) :
    scanWork adj (pl ++ [x]) = scanWork adj pl + (3 + 2 * (gr adj x).length) := by
  simp [scanWork]

/-- One iteration of the outer loop: the pop, the scan and the update of the farthest vertex. -/
theorem pop_step {g : cp.Tree Int E} {f n : Nat} (hG : GraphOk n (gr g.adj)) {st : BSt} {pl : List Nat}
    {mc fa : Int} {q : Int × Int × Int} {tail : List (Int × Int × Int)}
    (I : BInv n f (gr g.adj) g.parent_ g.depth_ g.cost_depth_ (gr g.adj) st pl) (hM : MaxOk f st pl mc fa)
    (hS : st.2.2.2.2 = q :: tail) {r : BSt}
    (hr : r = ((get g.adj q.1).toList.map edgeOf).foldl (relaxP f q.1 q.2.1 q.2.2)
      (st.1, st.2.1, st.2.2.1, st.2.2.2.1, tail)) {t0 c0 c : Nat} (hc0 : c0 ≤ t0 + 2 + 4 * n + scanWork g.adj pl)
    (hc : c ≤ c0 + 3 + 2 * ((get g.adj q.1).toList.map edgeOf).length) :
    ∃ pl', BInv n f (gr g.adj) g.parent_ g.depth_ g.cost_depth_ (gr g.adj) r pl' ∧
      MaxOk f r pl' (if mc < q.2.2 then q.2.2 else mc) (if mc < q.2.2 then q.1 else fa) ∧
      c ≤ t0 + 2 + 4 * n + scanWork g.adj pl' ∧ mu r < mu st := by
  obtain ⟨J, M, hL, hnode, _⟩ := pop_inv hG I hM hS
  have hrow : (get g.adj q.1).toList.map edgeOf = gr g.adj q.1.toNat := by simp [gr, get_eq]
  rw [hrow] at hr hc
  rw [← hr] at J M
  refine ⟨_, J, M, ?_, ?_⟩
  · rw [scanWork_append]; omega
  · have hmu := fold_mu (f := f) (node := q.1) (d := q.2.1) (dc := q.2.2) (n := n) (gr g.adj q.1.toNat)
      (st.1, st.2.1, st.2.2.1, st.2.2.2.1, tail) I.szV (hG _ hnode)
    rw [← hr] at hmu
    have : mu (st.1, st.2.1, st.2.2.1, st.2.2.2.1, tail) + 1 = mu st := by
      simp only [mu, S, V, hS, List.length_cons]; omega
    omega

theorem build_depth_spec (g : cp.Tree Int E) (f n : Nat) (hn : g.n_ = n) (hf : f < n)
    (hp : f < g.parent_.size) (hd : f < g.depth_.size) (hc : f < g.cost_depth_.size)
    (hfar : get g.farthest_node_ f = -1) (hG : GraphOk n (gr g.adj)) (hsmall : 2 * n + 1 < 2 ^ 64) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.Tree.build_depth g f
    ⦃⇓ r c => ⌜∃ st pl mc fa, BInv n f (gr g.adj) g.parent_ g.depth_ g.cost_depth_ (gr g.adj) st pl ∧
      MaxOk f st pl mc fa ∧ S st = [] ∧
      r = { g with parent_ := st.1, depth_ := st.2.1, cost_depth_ := st.2.2.1,
                   farthest_node_ := set g.farthest_node_ f fa, height_ := set g.height_ f mc } ∧
      c ≤ t0 + 3 + 4 * n + scanWork g.adj pl⌝⦄ := by
  mvcgen [cp.Tree.build_depth, Proofs.Cpp.stackPush, Proofs.Cpp.stackTop, Proofs.Cpp.stackPop]
  case vc1.isTrue =>
    rename_i h; simp only [decide_eq_true_eq] at h; exact absurd hfar h
  case vc2.inv =>
    exact ⟨fun b c => ⌜∃ pl, BInv n f (gr g.adj) g.parent_ g.depth_ g.cost_depth_ (gr g.adj)
              (b.1, b.2.1, b.2.2.1, b.2.2.2.1, b.2.2.2.2.1) pl ∧
              MaxOk f (b.1, b.2.1, b.2.2.1, b.2.2.2.1, b.2.2.2.2.1) pl b.2.2.2.2.2.1 b.2.2.2.2.2.2 ∧
              c ≤ t0 + 2 + 4 * n + scanWork g.adj pl⌝,
           fun b c => ⌜∃ pl, BInv n f (gr g.adj) g.parent_ g.depth_ g.cost_depth_ (gr g.adj)
              (b.1, b.2.1, b.2.2.1, b.2.2.2.1, b.2.2.2.2.1) pl ∧
              MaxOk f (b.1, b.2.1, b.2.2.1, b.2.2.2.1, b.2.2.2.2.1) pl b.2.2.2.2.2.1 b.2.2.2.2.2.2 ∧
              b.2.2.2.2.1 = [] ∧ c ≤ t0 + 3 + 4 * n + scanWork g.adj pl⌝,
           fun b => mu (b.1, b.2.1, b.2.2.1, b.2.2.2.1, b.2.2.2.2.1)⟩
  case inv1 =>
    rename_i b _ _ _ _ _ _ _ _ _ _ _ _ c0 _ _ q tail _ _ _ _ _ _
    exact ⇓⟨xs, st⟩ c => ⌜st = (xs.prefix.map edgeOf).foldl (relaxP f q.1 q.2.1 q.2.2)
        (b.1, b.2.1, b.2.2.1, b.2.2.2.1, tail) ∧ c ≤ c0 + 3 + 2 * xs.prefix.length⌝
  case inv2 =>
    rename_i b _ _ _ _ _ _ _ _ _ _ _ _ c0 _ _ q tail _ _ _ _ _ _
    exact ⇓⟨xs, st⟩ c => ⌜st = (xs.prefix.map edgeOf).foldl (relaxP f q.1 q.2.1 q.2.2)
        (b.1, b.2.1, b.2.2.1, b.2.2.2.1, tail) ∧ c ≤ c0 + 3 + 2 * xs.prefix.length⌝
  case vc4.step.isTrue =>
    rename_i pref cur suff hsplit b _ _ _ _ _ _ _ _ c hinv hcond _ _ _ _
    obtain ⟨heq, hc⟩ := hinv
    refine ⟨?_, by simp only [List.length_append, List.length_singleton] at hc ⊢; omega⟩
    rw [List.map_append, List.foldl_append, ← heq]
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
    unfold relaxP edgeOf
    split
    · rfl
    · contradiction
  case vc5.step.isFalse =>
    rename_i pref cur suff hsplit b _ _ _ _ _ _ _ _ c hinv hcond
    obtain ⟨heq, hc⟩ := hinv
    refine ⟨?_, by simp only [List.length_append, List.length_singleton] at hc ⊢; omega⟩
    rw [List.map_append, List.foldl_append, ← heq]
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
    unfold relaxP edgeOf
    split
    · contradiction
    · rfl
  case vc9.step.isTrue =>
    rename_i pref cur suff hsplit b _ _ _ _ _ _ _ _ c hinv hcond _ _ _ _
    obtain ⟨heq, hc⟩ := hinv
    refine ⟨?_, by simp only [List.length_append, List.length_singleton] at hc ⊢; omega⟩
    rw [List.map_append, List.foldl_append, ← heq]
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
    unfold relaxP edgeOf
    split
    · rfl
    · contradiction
  case vc10.step.isFalse =>
    rename_i pref cur suff hsplit b _ _ _ _ _ _ _ _ c hinv hcond
    obtain ⟨heq, hc⟩ := hinv
    refine ⟨?_, by simp only [List.length_append, List.length_singleton] at hc ⊢; omega⟩
    rw [List.map_append, List.foldl_append, ← heq]
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
    unfold relaxP edgeOf
    split
    · contradiction
    · rfl
  case vc6.step.isFalse.h_1.isTrue.pre => exact ⟨rfl, le_refl _⟩
  case vc7.step.isFalse.h_1.isTrue.post.success =>
    rename_i b _ _ _ _ _ _ _ _ _ _ _ _ c0 hcont _ q tail hS _ _ _ _ hlt r _ _ _ _ _ _ _ _ c hinv
    obtain ⟨pl, I, M, hc0⟩ := hcont
    obtain ⟨hr, hc⟩ := hinv
    obtain ⟨pl', J, M', hc', hmu⟩ := pop_step hG I M hS hr hc0 (by simpa using hc)
    have hlt' : b.2.2.2.2.2.1 < q.2.2 := by simpa using hlt
    rw [if_pos hlt', if_pos hlt'] at M'
    exact ⟨⟨pl', J, M', hc'⟩, hmu⟩
  case vc11.step.isFalse.h_1.isFalse.pre => exact ⟨rfl, le_refl _⟩
  case vc12.step.isFalse.h_1.isFalse.post.success =>
    rename_i b _ _ _ _ _ _ _ _ _ _ _ _ c0 hcont _ q tail hS _ _ _ _ hlt r _ _ _ _ _ _ _ _ c hinv
    obtain ⟨pl, I, M, hc0⟩ := hcont
    obtain ⟨hr, hc⟩ := hinv
    obtain ⟨pl', J, M', hc', hmu⟩ := pop_step hG I M hS hr hc0 (by simpa using hc)
    have hlt' : ¬ b.2.2.2.2.2.1 < q.2.2 := by simpa using hlt
    rw [if_neg hlt', if_neg hlt'] at M'
    exact ⟨⟨pl', J, M', hc'⟩, hmu⟩
  case vc3.step.isTrue =>
    rename_i b _ _ _ _ _ _ _ _ _ _ _ _ c hcont hbrk
    obtain ⟨pl, I, M, hc⟩ := hcont
    have hlen := stack_len I
    have hnil : b.2.2.2.2.1 = [] := by
      have h0 : UInt64.ofNat b.2.2.2.2.1.length = 0 := by simpa using hbrk
      have : b.2.2.2.2.1.length = 0 := by
        have := congrArg UInt64.toNat h0
        simp only [UInt64.toNat_ofNat', UInt64.toNat_zero] at this
        simp only [S] at hlen
        rw [Nat.mod_eq_of_lt (by omega)] at this; exact this
      exact List.eq_nil_of_length_eq_zero this
    exact ⟨pl, I, M, hnil, by omega⟩
  case vc14.step.isFalse.h_2 =>
    rename_i _ _ hne hnil
    exfalso; rw [hnil] at hne; simp at hne
  case vc15.isFalse.pre =>
    obtain ⟨I, M, hmu⟩ := init_inv (G := gr g.adj) (n := n) hn hf hp hd hc
    refine ⟨⟨[], I, M, ?_⟩, ?_⟩
    · simp [scanWork]; omega
    · exact lt_of_le_of_lt hmu (by unfold Cpp.fuel; omega)
  case vc16.isFalse.post.success =>
    rename_i b _ _ _ _ _ _ _ _ _ _ _ _ c hdone
    obtain ⟨pl, I, M, hnil, hc⟩ := hdone
    refine ⟨_, pl, _, _, I, M, hnil, ?_, hc⟩
    cases g; rfl
  all_goals (first | trivial | simp)

end Proofs.Cpp.Tree
