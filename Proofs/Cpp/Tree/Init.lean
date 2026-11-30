import Proofs.Cpp.Tree.Diameter
import Proofs.Cpp.Tree.Edge
import Proofs.Cpp.Edge

/-! # The constructors of `Tree<Cost, E>` with `E = Edge<long long>` (library/tree/tree.hpp)

Each constructor fills the rows `adj` and builds the row of the root. The rows of the edge-list constructors are
`rowsE` (the edge `i` is appended to the row of `from[i]` as `(to[i], cost[i])` and then to the row of `to[i]` as
`(from[i], cost[i])`), those of the parent-array constructors `rowsP`. -/

open Std.Do Proofs.Cpp Proofs.Cpp.Gen Proofs.TreeDfs Proofs.TreeMetric Proofs.Cpp.Edge

namespace Proofs.Cpp.Tree

abbrev TE := cp.Edge Int

/-- The rows after the first `k` edges of the edge lists. -/
def rowsE (fr tt : Array Int) (w : Nat → Int) : Nat → Nat → List (Int × Int)
  | 0, _ => []
  | k + 1, v => rowsE fr tt w k v ++ (if (fr[k]!).toNat = v then [(tt[k]!, w k)] else []) ++
      (if (tt[k]!).toNat = v then [(fr[k]!, w k)] else [])

/-- The rows after appending `e` to the row of `u`. -/
theorem gr_push (adj : Array (Array TE)) (u : Int) (e : TE) (hu : u.toNat < adj.size) (v : Nat) :
    gr (set adj u ((get adj u).push e)) v = gr adj v ++ (if u.toNat = v then [edgeOf e] else []) := by
  unfold gr
  rw [getElemBang_set _ _ _ _ hu]
  by_cases h : v = u.toNat
  · subst h; simp [get_eq]
  · rw [if_neg h, if_neg (Ne.symm h)]; simp

theorem edgeOf_mk (a b i c : Int) : edgeOf (⟨a, b, i, c⟩ : TE) = (b, c) := rfl

theorem size_push_set (adj : Array (Array TE)) (u : Int) (e : TE) :
    (set adj u ((get adj u).push e)).size = adj.size := size_set _ _ _

theorem sum_indicator (a : Nat) : ∀ n : Nat,
    ((List.range n).map fun v => if a = v then 1 else 0).sum = if a < n then 1 else 0
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, sum_indicator a n]
    by_cases h : a = n
    · subst h; simp
    · simp [h]; by_cases h' : a < n
      · simp [h']; omega
      · simp [h']; omega

theorem len_ite {α : Type} (a v : Nat) (x : α) : (if a = v then [x] else []).length = if a = v then 1 else 0 := by
  split <;> rfl

theorem rowsE_len (fr tt : Array Int) (w : Nat → Int) (n : Nat) :
    ∀ k, (∀ j, j < k → (fr[j]!).toNat < n ∧ (tt[j]!).toNat < n) →
      ((List.range n).map fun v => (rowsE fr tt w k v).length).sum = 2 * k := by
  intro k
  induction k with
  | zero => intro _; simp [rowsE]
  | succ k ih =>
    intro h
    have hk := h k (by omega)
    simp only [rowsE, List.length_append, len_ite]
    rw [List.sum_map_add, List.sum_map_add, ih (fun j hj => h j (by omega)), sum_indicator, sum_indicator,
      if_pos hk.1, if_pos hk.2]
    ring

theorem rowsE_ok (fr tt : Array Int) (w : Nat → Int) (n : Nat) (hfr : ∀ k, k < fr.size → 0 ≤ fr[k]! ∧ fr[k]! < n)
    (htr : ∀ k, k < fr.size → 0 ≤ tt[k]! ∧ tt[k]! < n) :
    ∀ k, k ≤ fr.size → ∀ v, ∀ e ∈ rowsE fr tt w k v, 0 ≤ e.1 ∧ e.1 < n := by
  intro k
  induction k with
  | zero => intro _ v e he; simp [rowsE] at he
  | succ k ih =>
    intro hk v e he
    simp only [rowsE, List.mem_append] at he
    rcases he with (he | he) | he
    · exact ih (by omega) v e he
    · split at he
      · simp at he; subst he; exact htr k (by omega)
      · simp at he
    · split at he
      · simp at he; subst he; exact hfr k (by omega)
      · simp at he

/-- The state before the constructor builds the row of the root. -/
theorem fresh_good {n : Nat} {nI root : Int} (hnI : nI = n) {adj : Array (Array TE)} (hadj : adj.size = n)
    (hG : GraphOk n (gr adj)) (hs : 2 * n + 1 < 2 ^ 64) :
    Good (⟨nI, root, adj, replicate nI (List.toArray []), replicate nI (List.toArray []), replicate nI (List.toArray []), (List.toArray []), replicate nI (-1),
      replicate nI (Int.cast (-1))⟩ : cp.Tree Int TE) n := by
  subst hnI
  refine { n_eq := rfl, adj_size := hadj, parent_size := by simp [replicate], depth_size := by simp [replicate]
           cost_size := by simp [replicate], far_size := by simp [replicate], height_size := by simp [replicate]
           graph := hG, small := hs, built := ?_ }
  intro s hs' hb
  exfalso; apply hb
  simp [get_eq, replicate, hs']

/-- `Tree(root, from, to, cost)` with `n - 1` edges whose ends are vertices: the rows are `rowsE` and the row of the
root is built. -/
theorem init_edges_spec (root : Int) (fr tt co : Array Int) (cs : ConstructState.State TE) (n : Nat)
    (hn : fr.size + 1 = n) (htt : tt.size = fr.size) (hco : co.size = fr.size) (hr0 : 0 ≤ root) (hrn : root < n)
    (hfr : ∀ k, k < fr.size → 0 ≤ fr[k]! ∧ fr[k]! < n) (htr : ∀ k, k < fr.size → 0 ≤ tt[k]! ∧ tt[k]! < n)
    (hsmall : 2 * n + 1 < 2 ^ 64) (t0 : Nat) :
    ⦃fun k => ⌜k = t0⌝⦄ cp.Tree.init_int_vec_vec_vec_cstate (Cost := Int) (E := TE) root fr tt co cs
    ⦃⇓ r k => ⌜Good r.1 n ∧ r.1.root_ = root ∧ r.1.ancestor_ = (List.toArray []) ∧
      (∀ v, v < n → gr r.1.adj v = rowsE fr tt (fun k => co[k]!) (n - 1) v) ∧ get r.1.farthest_node_ root ≠ -1 ∧
      r.2.1 = fr ∧ r.2.2.1 = tt ∧ r.2.2.2.1 = co ∧ k ≤ t0 + 4 + 18 * n + 2 * edgeCount r.1.adj n⌝⦄ := by
  have hB : ∀ (g' : cp.Tree Int TE) (f : Int) {Q : PostCond (cp.Tree Int TE) PS}, _ :=
    fun g' f {Q} => build_depth_wp (Q := Q) g' f n
  mvcgen [cp.Tree.init_int_vec_vec_vec_cstate, Construct.make, cp.Edge.init_int_int_T, hB]
  case inv1 =>
    exact ⇓⟨xs, b⟩ c => ⌜b.1.size = n ∧ (∀ v, v < n → gr b.1 v = rowsE fr tt (fun k => co[k]!) xs.prefix.length v) ∧
      c = t0 + 1 + 6 * n + 5 * xs.prefix.length⌝
  case vc1.step.isTrue.isTrue.isTrue.isTrue =>
    rename_i pref cur suff hsplit b _ _ c hinv h1 h2 h3 h4 _ _ _ _ _ _ _ _ _ _ _ _ _ _
    obtain ⟨hsz, hrows, hc⟩ := hinv
    simp only at hsz hrows hc
    have hcur := range_cursor hsplit
    have hlt := range_prefix_length hsplit
    simp only [zero_add] at hcur
    have hk : pref.length < fr.size := by simp +zetaDelta [size] at hlt; omega
    have ef : get fr cur = fr[pref.length]! := by rw [get_eq, hcur]; simp
    have et : get tt cur = tt[pref.length]! := by rw [get_eq, hcur]; simp
    have ec : get co cur = co[pref.length]! := by rw [get_eq, hcur]; simp
    obtain ⟨f0, f1⟩ := hfr _ hk
    obtain ⟨t0', t1'⟩ := htr _ hk
    simp +zetaDelta only
    refine ⟨?_, ?_, by simp; omega⟩
    · simp only [size_set]; exact hsz
    · intro v hv
      simp only [List.length_append, List.length_singleton]
      rw [gr_push _ _ _ (by simp only [size_set]; rw [hsz]; omega), gr_push _ _ _ (by rw [hsz]; omega),
        hrows v hv, edgeOf_mk, edgeOf_mk]
      simp only [rowsE, ef, et, ec, List.append_assoc]
  case vc2.step.isTrue.isTrue.isTrue.isFalse =>
    rename_i pref cur suff hsplit b _ _ c hinv h1 h2 h3 h4
    have hcur := range_cursor hsplit; have hlt := range_prefix_length hsplit
    simp only [zero_add] at hcur
    have hk : pref.length < fr.size := by simp +zetaDelta [size] at hlt; omega
    have := htr _ hk; simp +zetaDelta [get_eq, hcur, size] at h4; omega
  case vc3.step.isTrue.isTrue.isFalse =>
    rename_i pref cur suff hsplit b _ _ c hinv h1 h2 h3
    have hcur := range_cursor hsplit; have hlt := range_prefix_length hsplit
    simp only [zero_add] at hcur
    have hk : pref.length < fr.size := by simp +zetaDelta [size] at hlt; omega
    have := htr _ hk; simp +zetaDelta [get_eq, hcur, size] at h3; omega
  case vc4.step.isTrue.isFalse =>
    rename_i pref cur suff hsplit b _ _ c hinv h1 h2
    have hcur := range_cursor hsplit; have hlt := range_prefix_length hsplit
    simp only [zero_add] at hcur
    have hk : pref.length < fr.size := by simp +zetaDelta [size] at hlt; omega
    have := hfr _ hk; simp +zetaDelta [get_eq, hcur, size] at h2; omega
  case vc5.step.isFalse =>
    rename_i pref cur suff hsplit b _ _ c hinv h1
    have hcur := range_cursor hsplit; have hlt := range_prefix_length hsplit
    simp only [zero_add] at hcur
    have hk : pref.length < fr.size := by simp +zetaDelta [size] at hlt; omega
    have := hfr _ hk; simp +zetaDelta [get_eq, hcur, size] at h1; omega
  case vc6.isTrue.isTrue.pre =>
    simp +zetaDelta only
    refine ⟨by simp [replicate, size]; omega, fun v hv => by simp only [gr, rowsE, replicate, rep_bang]; split <;> rfl, by simp [size]; omega⟩
  case vc7.isTrue.isTrue.post.success =>
    rename_i b _ _ c hinv
    obtain ⟨hsz, hrows, hc⟩ := hinv
    have hlen : (range 0 (size fr + 1 - 1)).length = n - 1 := by rw [range_length]; simp [size]; omega
    simp only at hsz hrows hc
    rw [show (range 0 (size fr + 1 - 1)).length = n - 1 from hlen] at hrows hc
    have hG : GraphOk n (gr b.1) := by
      intro x hx e he
      rw [hrows x hx] at he
      exact rowsE_ok fr tt _ n hfr htr (n - 1) (by omega) x e he
    refine ⟨fresh_good (by simp +zetaDelta [size]; omega) hsz hG hsmall, hr0, hrn, ?_⟩
    intro r k G' hb hs ha hk hk'
    refine wp_at k ?_
    mvcgen
    obtain ⟨e1, e2, e3, e4, _⟩ := hs
    refine ⟨G', e2, e4, fun v hv => by rw [ha]; exact hrows v hv, hb, trivial, trivial, trivial, ?_⟩
    rw [ha]; omega
  all_goals (first | trivial | simp_all +zetaDelta [size])

/-- `Tree(root, from, to)`: as `Tree(root, from, to, cost)` with every cost `1`. -/
theorem init_unit_spec (root : Int) (fr tt : Array Int) (cs : ConstructState.State TE) (n : Nat)
    (hn : fr.size + 1 = n) (htt : tt.size = fr.size) (hr0 : 0 ≤ root) (hrn : root < n)
    (hfr : ∀ k, k < fr.size → 0 ≤ fr[k]! ∧ fr[k]! < n) (htr : ∀ k, k < fr.size → 0 ≤ tt[k]! ∧ tt[k]! < n)
    (hsmall : 2 * n + 1 < 2 ^ 64) (t0 : Nat) :
    ⦃fun k => ⌜k = t0⌝⦄ cp.Tree.init_int_vec_vec_cstate (Cost := Int) (E := TE) root fr tt cs
    ⦃⇓ r k => ⌜Good r.1 n ∧ r.1.root_ = root ∧ r.1.ancestor_ = (List.toArray []) ∧
      (∀ v, v < n → gr r.1.adj v = rowsE fr tt (fun _ => 1) (n - 1) v) ∧ get r.1.farthest_node_ root ≠ -1 ∧
      r.2.1 = fr ∧ r.2.2.1 = tt ∧ k ≤ t0 + 4 + 18 * n + 2 * edgeCount r.1.adj n⌝⦄ := by
  have hB : ∀ (g' : cp.Tree Int TE) (f : Int) {Q : PostCond (cp.Tree Int TE) PS}, _ :=
    fun g' f {Q} => build_depth_wp (Q := Q) g' f n
  mvcgen [cp.Tree.init_int_vec_vec_cstate, Construct.make, cp.Edge.init_int_int, hB]
  case inv1 =>
    exact ⇓⟨xs, b⟩ c => ⌜b.1.size = n ∧ (∀ v, v < n → gr b.1 v = rowsE fr tt (fun _ => 1) xs.prefix.length v) ∧
      c = t0 + 1 + 6 * n + 5 * xs.prefix.length⌝
  case vc1.step.isTrue.isTrue.isTrue.isTrue =>
    rename_i pref cur suff hsplit b _ _ c hinv h1 h2 h3 h4 _ _ _ _ _ _ _ _ _ _ _ _
    obtain ⟨hsz, hrows, hc⟩ := hinv
    simp only at hsz hrows hc
    have hcur := range_cursor hsplit
    have hlt := range_prefix_length hsplit
    simp only [zero_add] at hcur
    have hk : pref.length < fr.size := by simp +zetaDelta [size] at hlt; omega
    have ef : get fr cur = fr[pref.length]! := by rw [get_eq, hcur]; simp
    have et : get tt cur = tt[pref.length]! := by rw [get_eq, hcur]; simp
    obtain ⟨f0, f1⟩ := hfr _ hk
    obtain ⟨t0', t1'⟩ := htr _ hk
    simp +zetaDelta only
    refine ⟨?_, ?_, by simp; omega⟩
    · simp only [size_set]; exact hsz
    · intro v hv
      simp only [List.length_append, List.length_singleton]
      rw [gr_push _ _ _ (by simp only [size_set]; rw [hsz]; omega), gr_push _ _ _ (by rw [hsz]; omega),
        hrows v hv, edgeOf_mk, edgeOf_mk]
      simp only [rowsE, ef, et, List.append_assoc]
  case vc2.step.isTrue.isTrue.isTrue.isFalse =>
    rename_i pref cur suff hsplit b _ _ c hinv h1 h2 h3 h4
    have hcur := range_cursor hsplit; have hlt := range_prefix_length hsplit
    simp only [zero_add] at hcur
    have hk : pref.length < fr.size := by simp +zetaDelta [size] at hlt; omega
    have := htr _ hk; simp +zetaDelta [get_eq, hcur, size] at h4; omega
  case vc3.step.isTrue.isTrue.isFalse =>
    rename_i pref cur suff hsplit b _ _ c hinv h1 h2 h3
    have hcur := range_cursor hsplit; have hlt := range_prefix_length hsplit
    simp only [zero_add] at hcur
    have hk : pref.length < fr.size := by simp +zetaDelta [size] at hlt; omega
    have := htr _ hk; simp +zetaDelta [get_eq, hcur, size] at h3; omega
  case vc4.step.isTrue.isFalse =>
    rename_i pref cur suff hsplit b _ _ c hinv h1 h2
    have hcur := range_cursor hsplit; have hlt := range_prefix_length hsplit
    simp only [zero_add] at hcur
    have hk : pref.length < fr.size := by simp +zetaDelta [size] at hlt; omega
    have := hfr _ hk; simp +zetaDelta [get_eq, hcur, size] at h2; omega
  case vc5.step.isFalse =>
    rename_i pref cur suff hsplit b _ _ c hinv h1
    have hcur := range_cursor hsplit; have hlt := range_prefix_length hsplit
    simp only [zero_add] at hcur
    have hk : pref.length < fr.size := by simp +zetaDelta [size] at hlt; omega
    have := hfr _ hk; simp +zetaDelta [get_eq, hcur, size] at h1; omega
  case vc6.isTrue.pre =>
    simp +zetaDelta only
    refine ⟨by simp [replicate, size]; omega, fun v hv => by simp only [gr, rowsE, replicate, rep_bang]; split <;> rfl, by simp [size]; omega⟩
  case vc7.isTrue.post.success =>
    rename_i b _ _ c hinv
    obtain ⟨hsz, hrows, hc⟩ := hinv
    have hlen : (range 0 (size fr + 1 - 1)).length = n - 1 := by rw [range_length]; simp [size]; omega
    simp only at hsz hrows hc
    rw [show (range 0 (size fr + 1 - 1)).length = n - 1 from hlen] at hrows hc
    have hG : GraphOk n (gr b.1) := by
      intro x hx e he
      rw [hrows x hx] at he
      exact rowsE_ok fr tt _ n hfr htr (n - 1) (by omega) x e he
    refine ⟨fresh_good (by simp +zetaDelta [size]; omega) hsz hG hsmall, hr0, hrn, ?_⟩
    intro r k G' hb hs ha hk hk'
    refine wp_at k ?_
    mvcgen
    obtain ⟨e1, e2, e3, e4, _⟩ := hs
    refine ⟨G', e2, e4, fun v hv => by rw [ha]; exact hrows v hv, hb, trivial, trivial, ?_⟩
    rw [ha]; omega
  all_goals (first | trivial | simp_all +zetaDelta [size])

/-- Whether `i` has a parent edge in the parent array (`i ≠ parent[i]` and `parent[i]` is a vertex). -/
def hasPar (par : Array Int) (n i : Nat) : Prop := (i : Int) ≠ par[i]! ∧ 0 ≤ par[i]! ∧ par[i]! < n

instance (par : Array Int) (n i : Nat) : Decidable (hasPar par n i) := by unfold hasPar; infer_instance

/-- The rows after the first `k` entries of a parent array. -/
def rowsP (par : Array Int) (n : Nat) : Nat → Nat → List (Int × Int)
  | 0, _ => []
  | k + 1, v => rowsP par n k v ++
      (if hasPar par n k then (if (par[k]!).toNat = v then [((k : Int), 1)] else []) ++
        (if k = v then [(par[k]!, 1)] else []) else [])

theorem rowsP_ok (par : Array Int) (n : Nat) : ∀ k, k ≤ n → ∀ v, ∀ e ∈ rowsP par n k v, 0 ≤ e.1 ∧ e.1 < n := by
  intro k
  induction k with
  | zero => intro _ v e he; simp [rowsP] at he
  | succ k ih =>
    intro hk v e he
    simp only [rowsP, List.mem_append] at he
    rcases he with he | he
    · exact ih (by omega) v e he
    · split at he
      · rename_i hp
        simp only [List.mem_append] at he
        rcases he with he | he
        · split at he
          · simp at he; subst he; simp; omega
          · simp at he
        · split at he
          · simp at he; subst he; exact ⟨hp.2.1, hp.2.2⟩
          · simp at he
      · simp at he

/-- `Tree(root, parent)`: the rows are `rowsP` and the row of the root is built. -/
theorem init_parent_spec (root : Int) (par : Array Int) (cs : ConstructState.State TE) (n : Nat)
    (hn : par.size = n) (hn0 : 0 < n) (hr0 : 0 ≤ root) (hrn : root < n) (hsmall : 2 * n + 1 < 2 ^ 64) (t0 : Nat) :
    ⦃fun k => ⌜k = t0⌝⦄ cp.Tree.init_int_vec_cstate (Cost := Int) (E := TE) root par cs
    ⦃⇓ r k => ⌜Good r.1 n ∧ r.1.root_ = root ∧ r.1.ancestor_ = (List.toArray []) ∧
      (∀ v, v < n → gr r.1.adj v = rowsP par n n v) ∧ get r.1.farthest_node_ root ≠ -1 ∧
      r.2.1 = par ∧ k ≤ t0 + 4 + 18 * n + 2 * edgeCount r.1.adj n⌝⦄ := by
  have hB : ∀ (g' : cp.Tree Int TE) (f : Int) {Q : PostCond (cp.Tree Int TE) PS}, _ :=
    fun g' f {Q} => build_depth_wp (Q := Q) g' f n
  mvcgen [cp.Tree.init_int_vec_cstate, Construct.make, cp.Edge.init_int_int, hB]
  case inv1 =>
    exact ⇓⟨xs, b⟩ c => ⌜b.1.size = n ∧ (∀ v, v < n → gr b.1 v = rowsP par n xs.prefix.length v) ∧
      c ≤ t0 + 1 + 6 * n + 5 * xs.prefix.length⌝
  case vc1.step.isTrue =>
    rename_i pref cur suff hsplit b _ _ c hinv hcond _ _ _ _ _ _ _ _ _ _
    obtain ⟨hsz, hrows, hc⟩ := hinv
    simp only at hsz hrows hc
    have hcur := range_cursor hsplit
    have hlt := range_prefix_length hsplit
    simp only [zero_add] at hcur
    have hk : pref.length < n := by simp +zetaDelta [size] at hlt; omega
    have ep : get par cur = par[pref.length]! := by rw [get_eq, hcur]; simp
    have hp : hasPar par n pref.length := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, ep, hcur] at hcond
      refine ⟨hcond.1.1, hcond.1.2, by simpa +zetaDelta [size, hn] using hcond.2⟩
    simp +zetaDelta only
    refine ⟨?_, ?_, by simp; omega⟩
    · simp only [size_set]; exact hsz
    · intro v hv
      simp only [List.length_append, List.length_singleton]
      rw [gr_push _ _ _ (by simp only [size_set]; rw [hsz, hcur]; simp; omega),
        gr_push _ _ _ (by rw [hsz, ep]; have := hp.2.2; omega), hrows v hv, edgeOf_mk, edgeOf_mk]
      simp only [rowsP, if_pos hp, ep, hcur, List.append_assoc, Int.toNat_natCast, get_natCast]
  case vc2.step.isFalse =>
    rename_i pref cur suff hsplit b _ _ c hinv hcond
    obtain ⟨hsz, hrows, hc⟩ := hinv
    simp only at hsz hrows hc
    have hcur := range_cursor hsplit
    simp only [zero_add] at hcur
    have ep : get par cur = par[pref.length]! := by rw [get_eq, hcur]; simp
    have hp : ¬ hasPar par n pref.length := by
      intro hp; apply hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq, ep, hcur]
      exact ⟨⟨hp.1, hp.2.1⟩, by simpa +zetaDelta [size, hn] using hp.2.2⟩
    refine ⟨hsz, fun v hv => ?_, by simp; omega⟩
    simp only [List.length_append, List.length_singleton, rowsP, if_neg hp, List.append_nil]
    exact hrows v hv
  case vc3.isTrue.pre =>
    simp +zetaDelta only
    refine ⟨by simp [replicate, size, hn], fun v hv => by simp only [gr, rowsP, replicate, rep_bang]; split <;> rfl,
      by simp [size, hn]; omega⟩
  case vc4.isTrue.post.success =>
    rename_i b _ _ c hinv
    obtain ⟨hsz, hrows, hc⟩ := hinv
    have hlen : (range 0 (size par)).length = n := by rw [range_length]; simp [size, hn]
    simp only at hsz hrows hc
    rw [show (range 0 (size par)).length = n from hlen] at hrows hc
    have hG : GraphOk n (gr b.1) := by
      intro x hx e he
      rw [hrows x hx] at he
      exact rowsP_ok par n n le_rfl x e he
    refine ⟨fresh_good (by simp +zetaDelta [size, hn]) hsz hG hsmall, hr0, hrn, ?_⟩
    intro r k G' hb hs ha hk hk'
    refine wp_at k ?_
    mvcgen
    obtain ⟨e1, e2, e3, e4, _⟩ := hs
    refine ⟨G', e2, e4, fun v hv => by rw [ha]; exact hrows v hv, hb, trivial, ?_⟩
    rw [ha]; omega
  all_goals (first | trivial | simp_all +zetaDelta [size])

/-- The root found by `Tree(parent)`: the last `i < k` with `parent[i] = i` or `parent[i] < 0` (`-1` if none). -/
def findRoot (par : Array Int) : Nat → Int
  | 0 => -1
  | k + 1 => if par[k]! = k ∨ par[k]! < 0 then k else findRoot par k

theorem findRoot_lt (par : Array Int) : ∀ k, findRoot par k < k
  | 0 => by simp [findRoot]
  | k + 1 => by
    simp only [findRoot]; split
    · omega
    · have := findRoot_lt par k; omega

/-- `Tree(parent)`: the root is `findRoot par n` (it must exist); then as `Tree(root, parent)`. -/
theorem init_parent_root_spec (par : Array Int) (cs : ConstructState.State TE) (n : Nat)
    (hn : par.size = n) (hn0 : 0 < n) (hr0 : 0 ≤ findRoot par n) (hsmall : 2 * n + 1 < 2 ^ 64) (t0 : Nat) :
    ⦃fun k => ⌜k = t0⌝⦄ cp.Tree.init_vec_cstate (Cost := Int) (E := TE) par cs
    ⦃⇓ r k => ⌜Good r.1 n ∧ r.1.root_ = findRoot par n ∧ r.1.ancestor_ = (List.toArray []) ∧
      (∀ v, v < n → gr r.1.adj v = rowsP par n n v) ∧ get r.1.farthest_node_ (findRoot par n) ≠ -1 ∧
      r.2.1 = par ∧ k ≤ t0 + 4 + 19 * n + 2 * edgeCount r.1.adj n⌝⦄ := by
  have hB : ∀ (g' : cp.Tree Int TE) (f : Int) {Q : PostCond (cp.Tree Int TE) PS}, _ :=
    fun g' f {Q} => build_depth_wp (Q := Q) g' f n
  mvcgen [cp.Tree.init_vec_cstate, Construct.make, cp.Edge.init_int_int, hB]
  case inv1 =>
    exact ⇓⟨xs, r⟩ c => ⌜r = findRoot par xs.prefix.length ∧ c = t0 + 1 + 6 * n + xs.prefix.length⌝
  case inv2 =>
    exact ⇓⟨xs, b⟩ c => ⌜b.1.size = n ∧ (∀ v, v < n → gr b.1 v = rowsP par n xs.prefix.length v) ∧
      c ≤ t0 + 1 + 7 * n + 5 * xs.prefix.length⌝
  case vc1.step.isTrue =>
    rename_i pref cur suff hsplit r c hinv hcond
    obtain ⟨hr, hc⟩ := hinv
    simp only at hr hc
    have hcur := range_cursor hsplit
    simp only [zero_add] at hcur
    have ep : get par cur = par[pref.length]! := by rw [get_eq, hcur]; simp
    refine ⟨?_, by simp; omega⟩
    simp only [List.length_append, List.length_singleton, findRoot]
    rw [if_pos (by simp only [Bool.or_eq_true, decide_eq_true_eq, ep, hcur] at hcond; exact hcond)]
    exact hcur
  case vc2.step.isFalse =>
    rename_i pref cur suff hsplit r c hinv hcond
    obtain ⟨hr, hc⟩ := hinv
    simp only at hr hc
    have hcur := range_cursor hsplit
    simp only [zero_add] at hcur
    have ep : get par cur = par[pref.length]! := by rw [get_eq, hcur]; simp
    refine ⟨?_, by simp; omega⟩
    simp only [List.length_append, List.length_singleton, findRoot]
    rw [if_neg (by simp only [Bool.or_eq_true, decide_eq_true_eq, ep, hcur] at hcond; exact hcond)]
    exact hr
  case vc3.isTrue.pre =>
    refine ⟨rfl, ?_⟩
    simp +zetaDelta [size, hn]; omega
  case vc4.step.isTrue =>
    rename_i pref cur suff hsplit b _ _ c hinv hcond _ _ _ _ _ _ _ _ _ _
    obtain ⟨hsz, hrows, hc⟩ := hinv
    simp only at hsz hrows hc
    have hcur := range_cursor hsplit
    have hlt := range_prefix_length hsplit
    simp only [zero_add] at hcur
    have hk : pref.length < n := by simp +zetaDelta [size] at hlt; omega
    have ep : get par cur = par[pref.length]! := by rw [get_eq, hcur]; simp
    have hp : hasPar par n pref.length := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, ep, hcur] at hcond
      refine ⟨hcond.1.1, hcond.1.2, by simpa +zetaDelta [size, hn] using hcond.2⟩
    simp +zetaDelta only
    refine ⟨?_, ?_, by simp; omega⟩
    · simp only [size_set]; exact hsz
    · intro v hv
      simp only [List.length_append, List.length_singleton]
      rw [gr_push _ _ _ (by simp only [size_set]; rw [hsz, hcur]; simp; omega),
        gr_push _ _ _ (by rw [hsz, ep]; have := hp.2.2; omega), hrows v hv, edgeOf_mk, edgeOf_mk]
      simp only [rowsP, if_pos hp, ep, hcur, List.append_assoc, Int.toNat_natCast, get_natCast]
  case vc5.step.isFalse =>
    rename_i pref cur suff hsplit b _ _ c hinv hcond
    obtain ⟨hsz, hrows, hc⟩ := hinv
    simp only at hsz hrows hc
    have hcur := range_cursor hsplit
    simp only [zero_add] at hcur
    have ep : get par cur = par[pref.length]! := by rw [get_eq, hcur]; simp
    have hp : ¬ hasPar par n pref.length := by
      intro hp; apply hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq, ep, hcur]
      exact ⟨⟨hp.1, hp.2.1⟩, by simpa +zetaDelta [size, hn] using hp.2.2⟩
    refine ⟨hsz, fun v hv => ?_, by simp; omega⟩
    simp only [List.length_append, List.length_singleton, rowsP, if_neg hp, List.append_nil]
    exact hrows v hv
  case vc6.isTrue.post.success.isTrue.pre =>
    rename_i r c hroot _
    obtain ⟨_, hc⟩ := hroot
    have hlen : (range 0 (size par)).length = n := by rw [range_length]; simp [size, hn]
    simp +zetaDelta only at hc ⊢
    rw [hlen] at hc
    refine ⟨by simp [replicate, size, hn], fun v hv => by simp only [gr, rowsP, replicate, rep_bang]; split <;> rfl,
      by simp; omega⟩
  case vc7.isTrue.post.success.isTrue.post.success =>
    rename_i rr c0 hroot hrr b _ _ c hinv
    obtain ⟨hrf, _⟩ := hroot
    obtain ⟨hsz, hrows, hc⟩ := hinv
    have hlen : (range 0 (size par)).length = n := by rw [range_length]; simp [size, hn]
    simp +zetaDelta only at hrf hsz hrows hc
    rw [hlen] at hrows hc hrf
    have hG : GraphOk n (gr b.1) := by
      intro x hx e he
      rw [hrows x hx] at he
      exact rowsP_ok par n n le_rfl x e he
    have hrn : findRoot par n < n := findRoot_lt par n
    rw [← hrf] at hr0 hrn
    refine ⟨fresh_good (by simp +zetaDelta [size, hn]) hsz hG hsmall, hr0, hrn, ?_⟩
    intro r k G' hb hs ha hk hk'
    refine wp_at k ?_
    mvcgen
    obtain ⟨e1, e2, e3, e4, _⟩ := hs
    refine ⟨G', by rw [e2, hrf], e4, fun v hv => by rw [ha]; exact hrows v hv, by rw [← hrf]; exact hb, trivial, ?_⟩
    rw [ha]; omega
  case vc9.isTrue.post.success.isFalse =>
    rename_i r c hroot hneg
    obtain ⟨hrf, _⟩ := hroot
    have hlen : (range 0 (size par)).length = n := by rw [range_length]; simp [size, hn]
    simp +zetaDelta only at hrf
    rw [hlen] at hrf
    simp at hneg; omega
  all_goals (first | trivial | simp_all +zetaDelta [size])

end Proofs.Cpp.Tree
