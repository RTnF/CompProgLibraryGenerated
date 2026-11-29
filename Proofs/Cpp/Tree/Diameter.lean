import Proofs.Cpp.Tree.State
import Proofs.Math.TreeDiameter

/-! # `Tree::diameter` and `Tree::height` (library/tree/tree.hpp)

`diameter()` builds the rows of `0` and of `f0 = farthest_node_[0]` and returns `(f0, farthest_node_[f0],
height_[f0])`. On a tree with nonnegative costs this is a pair of vertices at the largest distance with that
distance (`diameter_tree`). `height()` builds the row of `f1 = farthest_node_[f0]` too and returns
`h[i] = max(cost_depth_[f0][i], cost_depth_[f1][i])`, the largest distance from `i` (`height_tree`). -/

open Std.Do Proofs.Cpp Proofs.Cpp.Gen Proofs.TreeDfs Proofs.TreeMetric

namespace Proofs.Cpp.Tree

variable {E : Type} [Inhabited E] [Field "to" E Int] [Field "cost" E Int]

/-- `r` extends `g`: the same vertices, root, edges and ancestor table, and the built rows of `g` are unchanged. -/
def Grows (g r : cp.Tree Int E) : Prop :=
  r.n_ = g.n_ ∧ r.root_ = g.root_ ∧ r.adj = g.adj ∧ r.ancestor_ = g.ancestor_ ∧
  ∀ s : Int, get g.farthest_node_ s ≠ -1 → get r.parent_ s = get g.parent_ s ∧ get r.depth_ s = get g.depth_ s ∧
    get r.cost_depth_ s = get g.cost_depth_ s ∧ get r.farthest_node_ s = get g.farthest_node_ s ∧
    get r.height_ s = get g.height_ s

theorem grows_refl (g : cp.Tree Int E) : Grows g g := ⟨rfl, rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩⟩

theorem grows_trans {g h r : cp.Tree Int E} (h1 : Grows g h) (h2 : Grows h r) : Grows g r := by
  obtain ⟨a1, b1, c1, d1, e1⟩ := h1; obtain ⟨a2, b2, c2, d2, e2⟩ := h2
  refine ⟨a2.trans a1, b2.trans b1, c2.trans c1, d2.trans d1, fun s hs => ?_⟩
  obtain ⟨p1, q1, r1, s1, t1⟩ := e1 s hs
  obtain ⟨p2, q2, r2, s2, t2⟩ := e2 s (by rw [s1]; exact hs)
  exact ⟨p2.trans p1, q2.trans q1, r2.trans r1, s2.trans s1, t2.trans t1⟩

theorem grows_of_build {g r : cp.Tree Int E} {f : Int} (hf : 0 ≤ f) (hs : SameOff g r f.toNat)
    (hb : get g.farthest_node_ f ≠ -1 → r = g) : Grows g r := by
  obtain ⟨a, b, c, d, e⟩ := hs
  refine ⟨a, b, c, d, fun s hs' => ?_⟩
  by_cases hsf : s = f
  · subst hsf; rw [hb hs']; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · by_cases hs0 : 0 ≤ s
    · have := e s.toNat (by omega)
      rw [show ((s.toNat : Nat) : Int) = s by omega] at this; exact this
    · -- negative indices read the default of every array
      have h1 : ∀ {α : Type} [Inhabited α] (v : Array α), get v s = get v 0 := by
        intro α _ v; simp [get_eq, show s.toNat = 0 by omega]
      rw [h1 r.parent_, h1 g.parent_, h1 r.depth_, h1 g.depth_, h1 r.cost_depth_, h1 g.cost_depth_,
        h1 r.farthest_node_, h1 g.farthest_node_, h1 r.height_, h1 g.height_]
      rw [h1 g.farthest_node_] at hs'
      by_cases h0 : (0 : Int) = f
      · subst h0; rw [hb hs']; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      · have := e 0 (by omega); exact this

theorem bd_eta (g : cp.Tree Int E) (f : Int) (t : Nat) :
    StateT.run (cp.Tree.build_depth (cp.Tree.mk g.n_ g.root_ g.adj g.parent_ g.depth_ g.cost_depth_ g.ancestor_
      g.farthest_node_ g.height_) f) t = StateT.run (cp.Tree.build_depth g f) t := rfl

@[simp] theorem run_tick (t : Nat) : StateT.run Proofs.Cpp.tick t = some ((), t + 1) := rfl

theorem diameter_spec (g : cp.Tree Int E) (n : Nat) (G : Good g n) (hn : 0 < n) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.Tree.diameter g
    ⦃⇓ r c => ⌜Good r.2 n ∧ Grows g r.2 ∧ get r.2.farthest_node_ 0 ≠ -1 ∧ r.1.1 = get r.2.farthest_node_ 0 ∧
      0 ≤ r.1.1 ∧ r.1.1 < n ∧ get r.2.farthest_node_ r.1.1 ≠ -1 ∧ r.1.2.1 = get r.2.farthest_node_ r.1.1 ∧
      r.1.2.2 = get r.2.height_ r.1.1 ∧ c ≤ t0 + 7 + 14 * n + 4 * edgeCount g.adj n⌝⦄ := by
  obtain ⟨r1, c1, h1, G1, hb1, hs1, ha1, hk1, hc1⟩ := run_of_triple (build_depth_good g n 0 G hn (t0 + 1))
  obtain ⟨pl, hspl, hpl, _, _, _, _, _, _, hF0, hFpl, _, _, _⟩ := G1.built 0 hn hb1
  simp only [Nat.cast_zero] at h1 hb1 hk1 hF0 hFpl
  set f0 := get r1.farthest_node_ 0 with hf0
  have hf0n : f0.toNat < n := hpl _ hFpl
  obtain ⟨r2, c2, h2, G2, hb2, hs2, ha2, hk2, hc2⟩ := run_of_triple (build_depth_good r1 n f0.toNat G1 hf0n c1)
  have hcast : ((f0.toNat : Nat) : Int) = f0 := by omega
  rw [hcast] at h2 hb2 hk2
  have hg1 : Grows g r1 := grows_of_build (f := 0) (le_refl _) hs1 hk1
  have hg2 : Grows r1 r2 := grows_of_build (f := f0) hF0 (by rw [show f0.toNat = f0.toNat from rfl]; exact hs2) hk2
  apply triple_of_run ((f0, get r2.farthest_node_ f0, get r2.height_ f0), r2) c2
  · simp only [cp.Tree.diameter, StateT.run_bind, run_tick] at h1 h2 ⊢
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [bd_eta g, h1]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [bd_eta r1, ← hf0, h2]
    rfl
  · obtain ⟨_, _, _, e0, _⟩ := hg2.2.2.2.2 0 hb1
    rw [ha1] at hc2
    refine ⟨G2, grows_trans hg1 hg2, by rw [e0]; exact hb1, by simp only; rw [e0], hF0, by show f0 < n; omega, hb2,
      rfl, rfl, by omega⟩

/-- A built row of a tree: the cost depths are the distances from `s`, the depths the numbers of edges, and the
farthest vertex is at the largest distance, the height. -/
theorem row_tree {g : cp.Tree Int E} {n : Nat} (G : Good g n) {r : Nat} {p d : Nat → Nat} {c : Nat → Int}
    (T : TreeG n (gr g.adj) r p d c) {s : Nat} (hs : s < n) (hb : get g.farthest_node_ s ≠ -1) :
    (∀ x, x < n → (get g.cost_depth_ s)[x]! = D r p d c s x ∧ (get g.depth_ s)[x]! = D r p d (fun _ => 1) s x ∧
      (x ≠ s → 0 ≤ (get g.parent_ s)[x]! ∧
        ∃ t, SWalk (Adj n r p) x s (x :: (get g.parent_ s)[x]!.toNat :: t))) ∧
    (get g.parent_ s)[s]! = s ∧
    0 ≤ get g.farthest_node_ s ∧ (get g.farthest_node_ s).toNat < n ∧
    get g.height_ s = D r p d c s (get g.farthest_node_ s).toNat ∧
    ∀ z, z < n → D r p d c s z ≤ D r p d c s (get g.farthest_node_ s).toNat := by
  obtain ⟨pl, hspl, hpl, hcl, hps, hds, hcs, hdnn, htree, hF0, hFpl, hH, hmax, _⟩ := G.built s hs hb
  have S := search_tree T hs hspl hpl hcl hds hcs hdnn htree
  refine ⟨fun x hx => (S x hx).2, hps, hF0, hpl _ hFpl, ?_, ?_⟩
  · rw [hH]; exact (S _ (hpl _ hFpl)).2.1
  · intro z hz
    rw [← (S z hz).2.1, ← (S _ (hpl _ hFpl)).2.1, ← hH]
    exact hmax z (S z hz).1

/-- `diameter()` on a tree with nonnegative costs: `(a, b, len)` with `len = D a b`, the largest distance. -/
theorem diameter_tree (g : cp.Tree Int E) (n : Nat) (G : Good g n) (hn : 0 < n) {r : Nat} {p d : Nat → Nat}
    {c : Nat → Int} (T : TreeG n (gr g.adj) r p d c) (hc : ∀ v, v < n → v ≠ r → 0 ≤ c v) (t0 : Nat) :
    ⦃fun k => ⌜k = t0⌝⦄ cp.Tree.diameter g
    ⦃⇓ res k => ⌜Good res.2 n ∧ Grows g res.2 ∧ 0 ≤ res.1.1 ∧ res.1.1 < n ∧ 0 ≤ res.1.2.1 ∧ res.1.2.1 < n ∧
      res.1.2.2 = D r p d c res.1.1.toNat res.1.2.1.toNat ∧
      (∀ x y, x < n → y < n → D r p d c x y ≤ res.1.2.2) ∧ k ≤ t0 + 7 + 14 * n + 4 * edgeCount g.adj n⌝⦄ := by
  obtain ⟨res, k, hrun, G2, hg, hb0, ha, ha0, han, hbb, hbv, hlen, hk⟩ := run_of_triple (diameter_spec g n G hn t0)
  apply triple_of_run res k hrun
  have hadj : res.2.adj = g.adj := hg.2.2.1
  have T' : TreeG n (gr res.2.adj) r p d c := by rw [hadj]; exact T
  have R0 := row_tree G2 T' hn hb0
  have hat : ((res.1.1.toNat : Nat) : Int) = res.1.1 := by omega
  have hbuilt : get res.2.farthest_node_ (res.1.1.toNat : Nat) ≠ -1 := by rw [hat]; exact hbb
  have Ra := row_tree G2 T' (by omega) hbuilt
  rw [hat] at Ra
  obtain ⟨_, _, hF0, hFn, hH0, hmax0⟩ := R0
  obtain ⟨_, _, hFa, hFan, hHa, hmaxa⟩ := Ra
  rw [← hbv] at hFa hFan hHa hmaxa
  simp only [Nat.cast_zero] at hmax0
  rw [← ha] at hmax0
  refine ⟨G2, hg, ha0, han, hFa, by omega, by rw [hlen, hHa], ?_, hk⟩
  intro x y hx hy
  rw [hlen, hHa]
  exact diameter_bound T.rt c hc (Nat.zero_lt_of_lt hn |> fun _ => hn) (by omega) hFan hmax0 hmaxa x y hx hy

/-- A goal `wp⟦x⟧ Q k` from a triple at the tick `k` (to continue `mvcgen` after a call specification). -/
theorem wp_at {α : Type} {x : M α} {Q : PostCond α PS} (k : Nat) (h : ⦃fun s => ⌜s = k⌝⦄ x ⦃Q⦄) :
    (wp⟦x⟧ Q k).down := (Triple.iff.mp h) k rfl

/-- The facts of `diameter_spec` (the result `res` from the tick `t`). -/
def DiamPost (g : cp.Tree Int E) (n t : Nat) (res : (Int × Int × Int) × cp.Tree Int E) (k : Nat) : Prop :=
  Good res.2 n ∧ Grows g res.2 ∧ get res.2.farthest_node_ 0 ≠ -1 ∧ res.1.1 = get res.2.farthest_node_ 0 ∧
    0 ≤ res.1.1 ∧ res.1.1 < n ∧ get res.2.farthest_node_ res.1.1 ≠ -1 ∧
    res.1.2.1 = get res.2.farthest_node_ res.1.1 ∧ res.1.2.2 = get res.2.height_ res.1.1 ∧
    k ≤ t + 7 + 14 * n + 4 * edgeCount g.adj n

theorem diameter_wp (g : cp.Tree Int E) (n : Nat) {Q : PostCond ((Int × Int × Int) × cp.Tree Int E) PS} :
    ⦃fun t => ⌜Good g n ∧ 0 < n ∧ ∀ res k, DiamPost g n t res k → (Q.1 res k).down⌝⦄ cp.Tree.diameter g ⦃Q⦄ := by
  apply Triple.iff.mpr
  intro t hv
  obtain ⟨G, hn, hk⟩ := hv
  apply (Triple.iff.mp (wp_of_triple (Q := Q) (fun t0 => diameter_spec g n G hn t0))) t
  intro res k h
  exact hk res k h

/-- The facts of `height()`: the rows of `f0` and `f1` (the result of `diameter()` in `res.2`'s history) and the
heights `h`. -/
def HeightPost (g : cp.Tree Int E) (n t : Nat) (res : Array Int × cp.Tree Int E) (k : Nat) : Prop :=
  ∃ f0 f1 : Int, Good res.2 n ∧ Grows g res.2 ∧ get res.2.farthest_node_ 0 ≠ -1 ∧
    f0 = get res.2.farthest_node_ 0 ∧ 0 ≤ f0 ∧ f0 < n ∧ get res.2.farthest_node_ f0 ≠ -1 ∧
    f1 = get res.2.farthest_node_ f0 ∧ 0 ≤ f1 ∧ f1 < n ∧ get res.2.farthest_node_ f1 ≠ -1 ∧
    res.1.size = n ∧
    (∀ i : Nat, i < n → res.1[i]! = max (get res.2.cost_depth_ f0)[i]! (get res.2.cost_depth_ f1)[i]!) ∧
    k ≤ t + 11 + 23 * n + 6 * edgeCount g.adj n

theorem height_spec (g : cp.Tree Int E) (n : Nat) (G : Good g n) (hn : 0 < n) (t0 : Nat) :
    ⦃fun k => ⌜k = t0⌝⦄ cp.Tree.height g ⦃⇓ res k => ⌜HeightPost g n t0 res k⌝⦄ := by
  have hD : ∀ (g' : cp.Tree Int E) {Q : PostCond ((Int × Int × Int) × cp.Tree Int E) PS}, _ :=
    fun g' {Q} => diameter_wp (Q := Q) g' n
  mvcgen [cp.Tree.height, hD]
  refine ⟨G, hn, ?_⟩
  intro dres k hdp
  obtain ⟨G1, hg1, hb0, ha, ha0, han, hbb, hbv, _, hk1⟩ := hdp
  obtain ⟨pl, _, hpl, _, _, _, _, _, _, hF0, hFpl, _, _, _⟩ := G1.built dres.1.1.toNat (by omega)
    (by rw [show ((dres.1.1.toNat : Nat) : Int) = dres.1.1 by omega]; exact hbb)
  rw [show ((dres.1.1.toNat : Nat) : Int) = dres.1.1 by omega, ← hbv] at hF0 hFpl
  have hf1n : dres.1.2.1.toNat < n := hpl _ hFpl
  refine wp_at k ?_
  have hB : ∀ (g' : cp.Tree Int E) (f : Int) {Q : PostCond (cp.Tree Int E) PS}, _ :=
    fun g' f {Q} => build_depth_wp (Q := Q) g' f n
  mvcgen [hB]
  refine ⟨G1, hF0, by omega, ?_⟩
  intro r2 k2 G2 hb2 hs2 ha2 hk2 hc2
  have hg2 : Grows dres.2 r2 := grows_of_build hF0 hs2 hk2
  refine wp_at k2 ?_
  mvcgen
  case inv1 =>
    exact ⇓⟨xs, h⟩ c => ⌜h.size = n ∧ c = k2 + n + xs.prefix.length ∧ ∀ i : Nat, i < xs.prefix.length →
      h[i]! = max (get r2.cost_depth_ dres.1.1)[i]! (get r2.cost_depth_ dres.1.2.1)[i]!⌝
  case vc1.step =>
    rename_i pref cur suff hsplit h c hinv
    obtain ⟨hsz, hc, hh⟩ := hinv
    have hcur := range_cursor hsplit
    have hlt := range_prefix_length hsplit
    rw [G2.n_eq] at hlt
    simp only [zero_add] at hcur
    simp only at hc hh
    have hlt' : pref.length < n := by omega
    refine ⟨by simp [hsz], by simp; omega, ?_⟩
    intro i hi
    simp only [List.length_append, List.length_singleton] at hi
    rw [getElemBang_set _ _ _ _ (by rw [hsz, hcur]; simp; omega), hcur]
    simp only [Int.toNat_natCast]
    split
    · rename_i hip; subst hip; simp [get_eq]
    · exact hh i (by omega)
  case vc2.vc1.vc1.pre =>
    refine ⟨by simp [replicate, G2.n_eq], ?_, fun i hi => by simp at hi⟩
    simp [G2.n_eq]; assumption
  case vc3.vc1.vc1.post.success =>
    rename_i h c hinv
    obtain ⟨hsz, hc, hh⟩ := hinv
    have hlen : (range 0 r2.n_).length = n := by rw [range_length, G2.n_eq]; simp
    rw [hlen] at hh hc
    obtain ⟨_, _, _, e0, _⟩ := hg2.2.2.2.2 0 hb0
    obtain ⟨_, _, _, ea, _⟩ := hg2.2.2.2.2 dres.1.1 hbb
    have hadj1 : dres.2.adj = g.adj := hg1.2.2.1
    rw [hadj1] at hc2
    show HeightPost g n t0 (h, r2) c
    refine ⟨dres.1.1, dres.1.2.1, G2, grows_trans hg1 hg2, by rw [e0]; exact hb0, by rw [e0]; exact ha, ha0, han,
      by rw [ea]; exact hbb, by rw [ea]; exact hbv, hF0, by omega, hb2, hsz, hh, ?_⟩
    simp +zetaDelta only at hk1
    omega
  all_goals (first | trivial | simp)

/-- `height()` on a tree with nonnegative costs: `h[i]` is the largest distance from `i`, attained at an end of
the diameter. -/
theorem height_tree (g : cp.Tree Int E) (n : Nat) (G : Good g n) (hn : 0 < n) {r : Nat} {p d : Nat → Nat}
    {c : Nat → Int} (T : TreeG n (gr g.adj) r p d c) (hc : ∀ v, v < n → v ≠ r → 0 ≤ c v) (t0 : Nat) :
    ⦃fun k => ⌜k = t0⌝⦄ cp.Tree.height g
    ⦃⇓ res k => ⌜Good res.2 n ∧ Grows g res.2 ∧ res.1.size = n ∧
      (∀ i, i < n → (∀ z, z < n → D r p d c i z ≤ res.1[i]!) ∧ ∃ z, z < n ∧ res.1[i]! = D r p d c i z) ∧
      k ≤ t0 + 11 + 23 * n + 6 * edgeCount g.adj n⌝⦄ := by
  obtain ⟨res, k, hrun, f0, f1, G2, hg, hb0, hf0, hf00, hf0n, hb1, hf1, hf10, hf1n, hb2, hsz, hh, hk⟩ :=
    run_of_triple (height_spec g n G hn t0)
  apply triple_of_run res k hrun
  have T' : TreeG n (gr res.2.adj) r p d c := by rw [hg.2.2.1]; exact T
  have c0 : ((f0.toNat : Nat) : Int) = f0 := by omega
  have c1 : ((f1.toNat : Nat) : Int) = f1 := by omega
  have R0 := row_tree G2 T' hn hb0
  have Ra := row_tree G2 T' (s := f0.toNat) (by omega) (by rw [c0]; exact hb1)
  have Rb := row_tree G2 T' (s := f1.toNat) (by omega) (by rw [c1]; exact hb2)
  rw [c0] at Ra; rw [c1] at Rb
  obtain ⟨_, _, _, _, _, hmax0⟩ := R0
  obtain ⟨Da, _, _, _, _, hmaxa⟩ := Ra
  obtain ⟨Db, _, _, _, _, _⟩ := Rb
  simp only [Nat.cast_zero] at hmax0
  rw [← hf0] at hmax0
  rw [← hf1] at hmaxa
  refine ⟨G2, hg, hsz, fun i hi => ?_, hk⟩
  have hv : res.1[i]! = max (D r p d c f0.toNat i) (D r p d c f1.toNat i) := by
    rw [hh i hi, (Da i hi).1, (Db i hi).1]
  have sa := D_symm T.rt c (show f0.toNat < n by omega) hi
  have sb := D_symm T.rt c (show f1.toNat < n by omega) hi
  refine ⟨fun z hz => ?_, ?_⟩
  · rw [hv, sa, sb]
    exact ecc_bound T.rt c hc hn (by omega) (by omega) hmax0 hmaxa hi hz
  · rcases le_total (D r p d c f0.toNat i) (D r p d c f1.toNat i) with h | h
    · exact ⟨f1.toNat, by omega, by rw [hv, max_eq_right h, sb]⟩
    · exact ⟨f0.toNat, by omega, by rw [hv, max_eq_left h, sa]⟩

end Proofs.Cpp.Tree
