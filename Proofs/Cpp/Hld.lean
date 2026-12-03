import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Proofs.Cpp.Gen.Hld
import Proofs.Cpp.Lib.Basic
import Proofs.Math.HldMath

/-! # Heavy-light decomposition (library/tree/hld.hpp)

The input `g` is the adjacency list of a tree rooted at `root`, described by a parent function `p` and a depth `d`
(`TreeAdj`: `g[v]` lists each child of `v` once and possibly the parent).

* `init_spec`: the constructor builds `Valid` fields — parents, depths, subtree sizes, a heavy child of maximum size,
  heads of the heavy paths, positions forming a permutation where every subtree is an interval and the heavy child
  follows its parent, and `order` the inverse permutation — in at most `2 + 12 n + 2 Σ |g[v]|` steps.
  The loops: BFS (`BfsInv`), sizes and heavy children in reverse BFS order (`SizeInv`), positions in BFS order
  (`PosInv`, `PosIn`; `HldMath.block`), and the inverse permutation.
* `pos_spec`, `order_spec`, `subtree_spec`: the positions and the subtree interval.
* `lca_spec`: the lowest common ancestor, in at most `2 + 2 log2 n` steps (a jump over a light edge more than
  doubles the subtree, `jump_double`).
* `path_spec`: the ranges cover exactly the positions of the vertices on the `u`–`v` path; at most `2 log2 n + 1`
  ranges.
-/

open Std.Do Proofs.Cpp Proofs.Cpp.Gen Proofs.HldMath

namespace Proofs.Cpp.Hld

/-- `g` is the adjacency list of the rooted tree `(p, d)`: `g[v]` lists each child of `v` once, and possibly the parent. -/
structure TreeAdj (g : Array (Array Int)) (root : Nat) (p d : Nat → Nat) : Prop where
  rooted : Rooted g.size root p d
  adj : ∀ v < g.size, ∀ x ∈ (g[v]!).toList, 0 ≤ x ∧ x.toNat < g.size ∧
    (Child root p v x.toNat ∨ (v ≠ root ∧ x.toNat = p v))
  complete : ∀ v < g.size, ∀ c < g.size, Child root p v c → (c : Int) ∈ (g[v]!).toList
  nodup : ∀ v < g.size, (g[v]!).toList.Nodup

/-- The BFS after `tail` vertices were queued and `k` were processed; while processing `B[k]`, `pre` is the part of
its adjacency list already scanned. -/
structure BfsInv (g : Array (Array Int)) (root : Nat) (p d : Nat → Nat) (P D B : Array Int) (tail k : Nat)
    (pre : List Int) : Prop where
  szP : P.size = g.size
  szD : D.size = g.size
  szB : B.size = g.size
  kt : k ≤ tail
  tn : tail ≤ g.size
  t1 : 1 ≤ tail
  ent : ∀ i < tail, 0 ≤ B[i]! ∧ B[i]!.toNat < g.size
  inj : ∀ i < tail, ∀ j < tail, B[i]! = B[j]! → i = j
  b0 : B[0]! = root
  lab : ∀ i < tail, P[B[i]!.toNat]! = p B[i]!.toNat ∧ D[B[i]!.toNat]! = d B[i]!.toNat
  clo : ∀ i < k, ∀ c < g.size, Child root p B[i]!.toNat c → ∃ j < tail, B[j]! = c
  cloPre : ∀ c < g.size, Child root p B[k]!.toNat c → (c : Int) ∈ pre → ∃ j < tail, B[j]! = c
  par : ∀ i < tail, 0 < i → B[i]!.toNat ≠ root ∧
    ∃ j < i, B[j]!.toNat = p B[i]!.toNat ∧ (j < k ∨ (j = k ∧ B[i]! ∈ pre))

theorem nodup_bound {l : List Nat} (hl : l.Nodup) {n : Nat} (h : ∀ x ∈ l, x < n) : l.length ≤ n := by
  have h1 : l.toFinset.card = l.length := List.toFinset_card_of_nodup hl
  have h2 : l.toFinset ⊆ Finset.range n := by
    intro x hx; simp only [List.mem_toFinset] at hx; simpa using h x hx
  have := Finset.card_le_card h2
  simp only [Finset.card_range] at this
  omega

/-- The queued vertices are distinct, so at most `n` of them. -/
theorem queued_list (B : Array Int) (tail n : Nat) (ent : ∀ i < tail, 0 ≤ B[i]! ∧ B[i]!.toNat < n)
    (inj : ∀ i < tail, ∀ j < tail, B[i]! = B[j]! → i = j) :
    ((List.range tail).map (fun i => B[i]!.toNat)).Nodup := by
  induction tail with
  | zero => simp
  | succ t ih =>
    rw [List.range_succ, List.map_append, List.nodup_append]
    refine ⟨ih (fun i hi => ent i (by omega)) (fun i hi j hj => inj i (by omega) j (by omega)), by simp, ?_⟩
    intro a ha b hb e
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
    subst hb
    rw [List.mem_range] at hi
    have h1 := ent i (by omega); have h2 := ent t (by omega)
    have := inj i (by omega) t (by omega) (by omega)
    omega

/-- One more distinct vertex fits: `tail < n`. -/
theorem queue_room (B : Array Int) (tail n : Nat) (ent : ∀ i < tail, 0 ≤ B[i]! ∧ B[i]!.toNat < n)
    (inj : ∀ i < tail, ∀ j < tail, B[i]! = B[j]! → i = j) (w : Nat) (hw : w < n)
    (hnew : ∀ i < tail, B[i]! ≠ w) : tail < n := by
  have hnd := queued_list B tail n ent inj
  have hnd' : (w :: (List.range tail).map (fun i => B[i]!.toNat)).Nodup := by
    refine List.nodup_cons.mpr ⟨fun hm => ?_, hnd⟩
    obtain ⟨i, hi, e⟩ := List.mem_map.mp hm
    rw [List.mem_range] at hi
    have := ent i hi
    exact hnew i hi (by omega)
  have := nodup_bound hnd' (n := n) (by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hw
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      exact (ent i (List.mem_range.mp hi)).2)
  simp at this; omega

theorem getD_set (A : Array Int) (i : Int) (x : Int) (j : Nat) (hi : i.toNat < A.size) :
    (set A i x)[j]! = if j = i.toNat then x else A[j]! := getElemBang_set A i x j hi

section Bfs

variable {g : Array (Array Int)} {root : Nat} {p d : Nat → Nat}

/-- An adjacent vertex other than the parent is a child. -/
theorem adj_child (hT : TreeAdj g root p d) {v : Nat} (hv : v < g.size) {w : Int} (hw : w ∈ (g[v]!).toList)
    (hpar : v ≠ root → w.toNat ≠ p v) : Child root p v w.toNat := by
  rcases (hT.adj v hv w hw).2.2 with h | ⟨h1, h2⟩
  · exact h
  · exact absurd h2 (hpar h1)

/-- A child is not the parent (depths differ). -/
theorem child_ne_parent (hT : TreeAdj g root p d) {v c : Nat} (hv : v < g.size) (hc : c < g.size)
    (h : Child root p v c) : c ≠ p v := by
  intro e
  have h1 := child_depth hT.rooted h hc
  have hvr : v ≠ root := by
    intro hv0; subst hv0; rw [hT.rooted.p_root] at e; exact h.1 e
  have h2 := hT.rooted.d_succ v hv hvr
  rw [← e] at h2; omega

theorem bfs_append (hT : TreeAdj g root p d) {P D B : Array Int} {tail k : Nat} {pre suff : List Int} {w : Int}
    (hI : BfsInv g root p d P D B tail k pre) (hk : k < tail)
    (hsplit : (g[B[k]!.toNat]!).toList = pre ++ w :: suff)
    (hne : w ≠ P[B[k]!.toNat]!) :
    BfsInv g root p d (set P w B[k]!) (set D w (D[B[k]!.toNat]! + 1)) (set B tail w) (tail + 1) k (pre ++ [w]) := by
  have n := g.size
  obtain ⟨hk0, hkn⟩ := hI.ent k hk
  have hwmem : w ∈ (g[B[k]!.toNat]!).toList := by rw [hsplit]; simp
  obtain ⟨hw0, hwn, -⟩ := hT.adj B[k]!.toNat hkn w hwmem
  have hlabv := hI.lab k hk
  -- `w` is a child of `B[k]!.toNat`
  have hchild : Child root p B[k]!.toNat w.toNat := adj_child hT hkn hwmem (by
    intro hvr e
    apply hne
    rw [hlabv.1]; omega)
  -- `w` is not queued yet
  have hnew : ∀ i < tail, B[i]! ≠ w := by
    intro i hi e
    have hwr : B[i]!.toNat ≠ root := by rw [e]; exact hchild.1
    have hi0 : 0 < i := by
      rcases Nat.eq_zero_or_pos i with h | h
      · subst h; exact absurd hI.b0 (by intro h'; apply hwr; rw [h']; simp)
      · exact h
    obtain ⟨-, j, hj, hjp, hjk⟩ := hI.par i hi hi0
    rw [e, hchild.2] at hjp
    have hjv : B[j]! = B[k]! := by
      have := hI.ent j (by omega); omega
    rcases hjk with hjk | ⟨-, hin⟩
    · exact absurd (hI.inj j (by omega) k hk hjv) (by omega)
    · rw [e] at hin
      have hnd := hT.nodup B[k]!.toNat hkn
      rw [hsplit, List.nodup_append] at hnd
      exact hnd.2.2 w hin w List.mem_cons_self rfl
  have htn : tail < g.size := queue_room B tail g.size hI.ent hI.inj w.toNat hwn (by
    intro i hi e; apply hnew i hi; have := hI.ent i hi; omega)
  have hBt : ∀ i, i < tail → (set B tail w)[i]! = B[i]! := by
    intro i hi; rw [getD_set _ _ _ _ (by simp [hI.szB]; omega), if_neg (by simp; omega)]
  have hBnew : (set B tail w)[tail]! = w := by
    rw [getD_set _ _ _ _ (by simp [hI.szB]; omega), if_pos (by simp)]
  have hBk : (set B tail w)[k]! = B[k]! := hBt k hk
  have hPset : ∀ x : Nat, (set P w B[k]!)[x]! = if x = w.toNat then B[k]! else P[x]! := by
    intro x; exact getD_set _ _ _ _ (by rw [hI.szP]; exact hwn)
  have hDset : ∀ x : Nat, (set D w (D[B[k]!.toNat]! + 1))[x]! = if x = w.toNat then D[B[k]!.toNat]! + 1 else D[x]! := by
    intro x; exact getD_set _ _ _ _ (by rw [hI.szD]; exact hwn)
  -- the queued vertices other than `w`
  have hqne : ∀ i < tail, B[i]!.toNat ≠ w.toNat := by
    intro i hi e; apply hnew i hi; have := hI.ent i hi; omega
  refine ⟨by simp [set, hI.szP], by simp [set, hI.szD], by simp [set, hI.szB], by omega, htn, by omega,
    ?ent, ?inj, ?b0, ?lab, ?clo, ?cloPre, ?par⟩
  case ent =>
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
    · rw [hBt i h]; exact hI.ent i h
    · rw [hBnew]; exact ⟨hw0, hwn⟩
  case inj =>
    intro i hi j hj e
    have hval : ∀ x < tail + 1, (set B tail w)[x]! = if x = tail then w else B[x]! := by
      intro x hx
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hx) with h | rfl
      · rw [hBt x h, if_neg (by omega)]
      · rw [hBnew, if_pos rfl]
    rw [hval i hi, hval j hj] at e
    by_cases hit : i = tail <;> by_cases hjt : j = tail <;> simp only [hit, hjt, if_true, if_false] at e
    · omega
    · exact absurd e.symm (hnew j (by omega))
    · exact absurd e (hnew i (by omega))
    · exact hI.inj i (by omega) j (by omega) e
  case b0 => rw [hBt 0 hI.t1]; exact hI.b0
  case lab =>
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
    · rw [hBt i h, hPset, hDset, if_neg (hqne i h), if_neg (hqne i h)]; exact hI.lab i h
    · rw [hBnew, hPset, hDset, if_pos rfl, if_pos rfl, hlabv.2, child_depth hT.rooted hchild hwn, hchild.2]
      refine ⟨by omega, by push_cast; ring⟩
  case clo =>
    intro i hi c hc hch
    rw [hBt i (by omega)] at hch
    obtain ⟨j, hj, e⟩ := hI.clo i hi c hc hch
    exact ⟨j, by omega, by rw [hBt j hj]; exact e⟩
  case cloPre =>
    intro c hc hch hin
    rw [hBk] at hch
    rcases List.mem_append.mp hin with hin | hin
    · obtain ⟨j, hj, e⟩ := hI.cloPre c hc hch hin
      exact ⟨j, by omega, by rw [hBt j hj]; exact e⟩
    · simp only [List.mem_singleton] at hin
      exact ⟨tail, by omega, by rw [hBnew, hin]⟩
  case par =>
    intro i hi hi0
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
    · rw [hBt i h]
      obtain ⟨hr, j, hj, hjp, hjk⟩ := hI.par i h hi0
      refine ⟨hr, j, hj, by rw [hBt j (by omega)]; exact hjp, ?_⟩
      rcases hjk with hjk | ⟨rfl, hin⟩
      · exact Or.inl hjk
      · exact Or.inr ⟨rfl, List.mem_append_left _ hin⟩
    · rw [hBnew]
      refine ⟨hchild.1, k, hk, by rw [hBk, hchild.2], Or.inr ⟨rfl, by simp⟩⟩

theorem bfs_skip (hT : TreeAdj g root p d) {P D B : Array Int} {tail k : Nat} {pre suff : List Int} {w : Int}
    (hI : BfsInv g root p d P D B tail k pre) (hk : k < tail)
    (hsplit : (g[B[k]!.toNat]!).toList = pre ++ w :: suff)
    (heq : w = P[B[k]!.toNat]!) : BfsInv g root p d P D B tail k (pre ++ [w]) := by
  obtain ⟨hk0, hkn⟩ := hI.ent k hk
  have hlabv := hI.lab k hk
  refine { hI with cloPre := fun c hc hch hin => ?_, par := fun i hi hi0 => ?_ }
  · rcases List.mem_append.mp hin with hin | hin
    · exact hI.cloPre c hc hch hin
    · simp only [List.mem_singleton] at hin
      exfalso
      apply child_ne_parent hT hkn hc hch
      rw [hlabv.1] at heq
      omega
  · obtain ⟨hr, j, hj, hjp, hjk⟩ := hI.par i hi hi0
    refine ⟨hr, j, hj, hjp, ?_⟩
    rcases hjk with hjk | ⟨hjk, hin⟩
    · exact Or.inl hjk
    · exact Or.inr ⟨hjk, List.mem_append_left _ hin⟩

theorem bfs_next (hT : TreeAdj g root p d) {P D B : Array Int} {tail k : Nat}
    (hI : BfsInv g root p d P D B tail k (g[B[k]!.toNat]!).toList) (hk : k < tail) :
    BfsInv g root p d P D B tail (k + 1) [] := by
  obtain ⟨hk0, hkn⟩ := hI.ent k hk
  refine ⟨hI.szP, hI.szD, hI.szB, by omega, hI.tn, hI.t1, hI.ent, hI.inj, hI.b0, hI.lab,
    fun i hi c hc hch => ?_, fun c _ _ hin => by simp at hin, fun i hi hi0 => ?_⟩
  · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
    · exact hI.clo i h c hc hch
    · exact hI.cloPre c hc hch (hT.complete _ hkn c hc hch)
  · obtain ⟨hr, j, hj, hjp, hjk⟩ := hI.par i hi hi0
    refine ⟨hr, j, hj, hjp, Or.inl ?_⟩
    rcases hjk with hjk | ⟨hjk, -⟩ <;> omega

theorem bfs_init (hT : TreeAdj g root p d) :
    BfsInv g root p d (set (replicate g.size (-1)) root root) (replicate g.size 0)
      (set (replicate g.size 0) 0 root) 1 0 [] := by
  have hr := hT.rooted.root_lt
  have hB0 : (set (replicate (g.size : Int) 0) 0 (root : Int))[0]! = root := by
    rw [getD_set _ _ _ _ (by simp [replicate]; omega), if_pos (by simp)]
  refine ⟨by simp [set, replicate], by simp [replicate], by simp [set, replicate], by omega, by omega, le_refl _,
    fun i hi => ?_, fun i hi j hj _ => by omega, hB0, fun i hi => ?_, fun i hi => by omega,
    fun _ _ _ hin => by simp at hin, fun i hi hi0 => by omega⟩
  · have : i = 0 := by omega
    subst this; rw [hB0]; simp; omega
  · have : i = 0 := by omega
    subst this
    rw [hB0]
    simp only [Int.toNat_natCast]
    rw [getD_set _ _ _ _ (by simp [replicate]; omega), if_pos (by simp), hT.rooted.p_root, hT.rooted.d_root]
    refine ⟨rfl, ?_⟩
    simp [replicate, getElem!_pos, hr]

/-- When the queue is exhausted, every vertex was queued. -/
theorem bfs_done (hT : TreeAdj g root p d) {P D B : Array Int} {tail : Nat}
    (hI : BfsInv g root p d P D B tail tail []) : tail = g.size ∧ ∀ w < g.size, ∃ i < tail, B[i]! = w := by
  have hall : ∀ t, ∀ w < g.size, d w = t → ∃ i < tail, B[i]! = w := by
    intro t
    induction t with
    | zero =>
      intro w hw hd
      have : w = root := by
        by_contra hne
        have := hT.rooted.d_succ w hw hne
        omega
      exact ⟨0, hI.t1, by rw [hI.b0, this]⟩
    | succ t ih =>
      intro w hw hd
      have hne : w ≠ root := by intro e; rw [e, hT.rooted.d_root] at hd; omega
      have hpw := hT.rooted.p_lt w hw
      have := hT.rooted.d_succ w hw hne
      obtain ⟨i, hi, e⟩ := ih (p w) hpw (by omega)
      have hii := hI.ent i hi
      exact hI.clo i hi w hw (by rw [show B[i]!.toNat = p w by omega]; exact ⟨hne, rfl⟩)
  have hall' : ∀ w < g.size, ∃ i < tail, B[i]! = w := fun w hw => hall _ w hw rfl
  refine ⟨le_antisymm hI.tn ?_, hall'⟩
  -- every vertex is among the `tail` queued ones
  have h1 : Finset.range g.size ⊆ ((List.range tail).map (fun i => B[i]!.toNat)).toFinset := by
    intro x hx
    rw [Finset.mem_range] at hx
    obtain ⟨i, hi, e⟩ := hall' x hx
    simp only [List.mem_toFinset, List.mem_map, List.mem_range]
    exact ⟨i, hi, by omega⟩
  have h2 := Finset.card_le_card h1
  have h3 := List.toFinset_card_le ((List.range tail).map (fun i => B[i]!.toNat))
  simp only [Finset.card_range, List.length_map, List.length_range] at h2 h3
  omega

end Bfs

section Sizes

variable {g : Array (Array Int)} {root : Nat} {p d : Nat → Nat}

/-- `c` sits at a BFS position in `[lo, n)`. -/
def Proc (n : Nat) (B : Array Int) (lo c : Nat) : Prop := ∃ i, lo ≤ i ∧ i < n ∧ B[i]!.toNat = c

open Classical in
/-- The size and heavy-child arrays after the BFS positions `lo .. n-1` were processed: `S[x]` is one plus the sizes of
the processed children, `H[x]` a processed child of maximum size (or `-1`). -/
structure SizeInv (n root : Nat) (p : Nat → Nat) (B S H : Array Int) (lo : Nat) : Prop where
  szS : S.size = n
  szH : H.size = n
  sizeEq : ∀ x < n, S[x]! = 1 + ((((kids n root p x).filter (fun c => decide (Proc n B lo c))).map (sz n p)).sum : Nat)
  heavyEq : ∀ x < n, (H[x]! = -1 ∧ ∀ c ∈ kids n root p x, ¬ Proc n B lo c) ∨
    (0 ≤ H[x]! ∧ H[x]!.toNat ∈ kids n root p x ∧ Proc n B lo H[x]!.toNat ∧
      ∀ c ∈ kids n root p x, Proc n B lo c → sz n p c ≤ sz n p H[x]!.toNat)

theorem mem_kids {n x c : Nat} : c ∈ kids n root p x ↔ c < n ∧ Child root p x c := by
  unfold kids; simp [List.mem_filter, List.mem_range]

theorem kids_nodup (n x : Nat) : (kids n root p x).Nodup := List.Nodup.filter _ List.nodup_range

theorem sum_filter_insert {l : List Nat} (hl : l.Nodup) (q q' : Nat → Bool) (f : Nat → Nat) {v : Nat}
    (hv : v ∈ l) (hqv : q v = false) (hq'v : q' v = true) (h : ∀ x ∈ l, x ≠ v → q' x = q x) :
    ((l.filter q').map f).sum = ((l.filter q).map f).sum + f v := by
  induction l with
  | nil => simp at hv
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    by_cases ha : a = v
    · subst ha
      have ht : t.filter q' = t.filter q := List.filter_congr (fun x hx => h x (List.mem_cons_of_mem _ hx)
        (fun e => hl.1 (e ▸ hx)))
      simp [List.filter_cons, hqv, hq'v, ht]; omega
    · have hvt : v ∈ t := by
        rcases List.mem_cons.mp hv with e | e
        · exact absurd e.symm ha
        · exact e
      have := ih hl.2 hvt (fun x hx hxv => h x (List.mem_cons_of_mem _ hx) hxv)
      rw [List.filter_cons, List.filter_cons, h a List.mem_cons_self ha]
      split <;> simp_all <;> omega

variable {n : Nat} {B : Array Int}

/-- The BFS order: a permutation of the vertices, the root first, each vertex after its parent. -/
structure BfsOrder (n root : Nat) (p : Nat → Nat) (B : Array Int) : Prop where
  ent : ∀ i < n, 0 ≤ B[i]! ∧ B[i]!.toNat < n
  inj : ∀ i < n, ∀ j < n, B[i]! = B[j]! → i = j
  all : ∀ w < n, ∃ i < n, B[i]! = w
  b0 : B[0]! = root
  par : ∀ i < n, 0 < i → B[i]!.toNat ≠ root ∧ ∃ j < i, B[j]!.toNat = p B[i]!.toNat

/-- The children of the vertex at position `k` come later. -/
theorem kids_later (O : BfsOrder n root p B) {k c : Nat} (hk : k < n) (hc : c ∈ kids n root p B[k]!.toNat) :
    Proc n B (k + 1) c := by
  obtain ⟨hcn, hch⟩ := mem_kids.mp hc
  obtain ⟨j, hj, e⟩ := O.all c hcn
  have hj0 : 0 < j := by
    rcases Nat.eq_zero_or_pos j with h | h
    · subst h; rw [O.b0] at e; exact absurd (by omega) hch.1
    · exact h
  obtain ⟨-, i, hi, hip⟩ := O.par j hj hj0
  rw [e, Int.toNat_natCast, hch.2] at hip
  have hik : i = k := O.inj i (by omega) k hk (by have := O.ent i (by omega); have := O.ent k hk; omega)
  exact ⟨j, by omega, hj, by rw [e]; simp⟩

theorem proc_pred {k c : Nat} (O : BfsOrder n root p B) (hk : k < n) :
    Proc n B k c ↔ Proc n B (k + 1) c ∨ c = B[k]!.toNat := by
  constructor
  · rintro ⟨i, hi, hin, e⟩
    rcases Nat.lt_or_eq_of_le hi with h | rfl
    · exact Or.inl ⟨i, h, hin, e⟩
    · exact Or.inr e.symm
  · rintro (⟨i, hi, hin, e⟩ | e)
    · exact ⟨i, by omega, hin, e⟩
    · exact ⟨k, le_refl _, hk, e.symm⟩

theorem not_proc_self (O : BfsOrder n root p B) {k : Nat} (hk : k < n) : ¬ Proc n B (k + 1) B[k]!.toNat := by
  rintro ⟨i, hi, hin, e⟩
  have := O.inj i hin k hk (by have := O.ent i hin; have := O.ent k hk; omega)
  omega

/-- A processed vertex has its final size. -/
theorem size_final (T : Rooted n root p d) (O : BfsOrder n root p B) {S H : Array Int} {lo : Nat}
    (hI : SizeInv n root p B S H lo) {k : Nat} (hlo : lo ≤ k + 1) (hk : k < n) :
    S[B[k]!.toNat]! = sz n p B[k]!.toNat := by
  have hvn := (O.ent k hk).2
  rw [hI.sizeEq _ hvn, sz_succ T hvn]
  push_cast
  congr 2
  rw [List.filter_eq_self.mpr]
  intro c hc
  obtain ⟨i, hi, hin, e⟩ := kids_later O hk hc
  simpa using ⟨i, by omega, hin, e⟩

open Classical in
theorem size_step (T : Rooted n root p d) (O : BfsOrder n root p B) {S H : Array Int} {k : Nat}
    (hk1 : 1 ≤ k) (hk : k < n) (hI : SizeInv n root p B S H (k + 1)) :
    SizeInv n root p B (set S (p B[k]!.toNat) (S[p B[k]!.toNat]! + S[B[k]!.toNat]!))
      (if H[p B[k]!.toNat]! = -1 ∨
          (set S (p B[k]!.toNat) (S[p B[k]!.toNat]! + S[B[k]!.toNat]!))[H[p B[k]!.toNat]!.toNat]! <
          (set S (p B[k]!.toNat) (S[p B[k]!.toNat]! + S[B[k]!.toNat]!))[B[k]!.toNat]!
        then set H (p B[k]!.toNat) B[k]!.toNat else H) k := by
  set v := B[k]!.toNat with hv
  set q := p v with hq
  have hvn : v < n := (O.ent k hk).2
  have hvr : v ≠ root := (O.par k hk (by omega)).1
  have hqn : q < n := T.p_lt v hvn
  have hvkid : v ∈ kids n root p q := mem_kids.mpr ⟨hvn, hvr, rfl⟩
  have hvq : v ≠ q := by
    intro e; have := T.d_succ v hvn hvr; rw [← hq, ← e] at this; omega
  have hSv : S[v]! = sz n p v := size_final T O hI (by omega) hk
  have hS'x : ∀ x : Nat, (set S q (S[q]! + S[v]!))[x]! = if x = q then S[q]! + S[v]! else S[x]! := by
    intro x; rw [getElemBang_set _ _ _ _ (by rw [hI.szS]; simpa using hqn)]; simp
  have hproc : ∀ c, Proc n B k c ↔ Proc n B (k + 1) c ∨ c = v := fun c => proc_pred O hk
  have hnotv := not_proc_self O hk
  -- the filters change only by `v`, which is a child of `q` only
  have hfilt : ∀ x < n, x ≠ q → (kids n root p x).filter (fun c => decide (Proc n B k c)) =
      (kids n root p x).filter (fun c => decide (Proc n B (k + 1) c)) := by
    intro x hx hxq
    apply List.filter_congr
    intro c hc
    rw [hproc]
    by_cases hcv : c = v
    · subst hcv; exact absurd (mem_kids.mp hc).2.2 (by rw [← hq]; exact fun e => hxq e.symm)
    · simp [hcv]
  have hfiltq : (((kids n root p q).filter (fun c => decide (Proc n B k c))).map (sz n p)).sum =
      (((kids n root p q).filter (fun c => decide (Proc n B (k + 1) c))).map (sz n p)).sum + sz n p v :=
    sum_filter_insert (kids_nodup n q) _ _ _ hvkid (by simpa using hnotv) (by simp [hproc])
      (fun x _ hxv => by simp [hproc, hxv])
  refine ⟨by simp [set, hI.szS], ?_, fun x hx => ?_, fun x hx => ?_⟩
  · split <;> simp [set, hI.szH]
  · rw [hS'x]
    split
    · rename_i hxq; subst hxq
      rw [hI.sizeEq _ hx, hSv, hfiltq]; push_cast; ring
    · rename_i hxq; rw [hI.sizeEq _ hx, hfilt x hx hxq]
  · -- heavy children
    have hsetx : ∀ x, x ≠ q → (set H q v)[x]! = H[x]! := by
      intro x hxq
      rw [getElemBang_set _ _ _ _ (by rw [hI.szH]; simpa using hqn)]; simp [hxq]
    by_cases hxq : x = q
    · subst hxq
      have hHq := hI.heavyEq q hqn
      have hHset : (set H q v)[q]! = v := by
        rw [getElemBang_set _ _ _ _ (by rw [hI.szH]; simpa using hqn)]; simp
      split
      · rename_i hcond
        right
        rw [hHset]
        refine ⟨by omega, by simpa using hvkid, (hproc v).mpr (Or.inr rfl), fun c hc hcp => ?_⟩
        rcases (hproc c).mp hcp with hcp | rfl
        · rcases hHq with ⟨-, hno⟩ | ⟨hh0, hhk, hhp, hmax⟩
          · exact absurd hcp (hno c hc)
          · rcases hcond with hc1 | hc2
            · omega
            · -- the old heavy child is smaller than `v`
              have hhq : H[q]!.toNat ≠ q := by
                intro e; have := (mem_kids.mp hhk).2; rw [e] at this
                obtain ⟨hh1, hh2⟩ := this
                have := T.d_succ q hqn hh1; rw [hh2] at this; omega
              rw [hS'x, hS'x, if_neg hhq, if_neg hvq, hSv] at hc2
              obtain ⟨i, hi, hin, e⟩ := hhp
              have hS'h : S[H[q]!.toNat]! = sz n p H[q]!.toNat := by
                rw [← e]; exact size_final T O hI (by omega) hin
              rw [hS'h] at hc2
              have := hmax c hc hcp
              simp only [Int.toNat_natCast]; omega
        · simp
      · rename_i hcond
        simp only [not_or] at hcond
        obtain ⟨hne1, hle⟩ := hcond
        rcases hHq with ⟨h1, -⟩ | ⟨hh0, hhk, hhp, hmax⟩
        · exact absurd h1 hne1
        · right
          refine ⟨hh0, hhk, (hproc _).mpr (Or.inl hhp), fun c hc hcp => ?_⟩
          rcases (hproc c).mp hcp with hcp | rfl
          · exact hmax c hc hcp
          · have hhq : H[q]!.toNat ≠ q := by
              intro e; have := (mem_kids.mp hhk).2; rw [e] at this
              obtain ⟨hh1, hh2⟩ := this
              have := T.d_succ q hqn hh1; rw [hh2] at this; omega
            rw [hS'x, hS'x, if_neg hhq, if_neg hvq, hSv] at hle
            obtain ⟨i, hi, hin, e⟩ := hhp
            have hS'h : S[H[q]!.toNat]! = sz n p H[q]!.toNat := by
              rw [← e]; exact size_final T O hI (by omega) hin
            rw [hS'h] at hle
            omega
    · have hHx : ∀ H' : Array Int, (H' = set H q v ∨ H' = H) → H'[x]! = H[x]! := by
        rintro H' (rfl | rfl)
        · exact hsetx x hxq
        · rfl
      rw [hHx _ (by split_ifs <;> simp)]
      rcases hI.heavyEq x hx with ⟨h1, hno⟩ | ⟨hh0, hhk, hhp, hmax⟩
      · left
        refine ⟨h1, fun c hc hcp => ?_⟩
        rcases (hproc c).mp hcp with hcp | rfl
        · exact hno c hc hcp
        · exact hxq ((mem_kids.mp hc).2.2.symm.trans rfl)
      · right
        refine ⟨hh0, hhk, (hproc _).mpr (Or.inl hhp), fun c hc hcp => ?_⟩
        rcases (hproc c).mp hcp with hcp | rfl
        · exact hmax c hc hcp
        · exact absurd ((mem_kids.mp hc).2.2.symm.trans rfl) hxq

open Classical in
theorem size_init (n root : Nat) (p : Nat → Nat) (B : Array Int) :
    SizeInv n root p B (replicate n 1) (replicate n (-1)) n := by
  have hno : ∀ c, ¬ Proc n B n c := fun c ⟨i, hi, hin, _⟩ => by omega
  refine ⟨by simp [replicate], by simp [replicate], fun x hx => ?_, fun x hx => Or.inl ⟨?_, fun c _ => hno c⟩⟩
  · rw [List.filter_eq_nil_iff.mpr (fun c _ => by simpa using hno c)]
    simp [replicate, getElem!_pos, hx]
  · simp [replicate, getElem!_pos, hx]

theorem proc_one (O : BfsOrder n root p B) {c : Nat} (hc : c < n) (hcr : c ≠ root) : Proc n B 1 c := by
  obtain ⟨i, hi, e⟩ := O.all c hc
  have hi0 : 0 < i := by
    rcases Nat.eq_zero_or_pos i with h | h
    · subst h; rw [O.b0] at e; exact absurd (by omega) hcr
    · exact h
  exact ⟨i, hi0, hi, by rw [e]; simp⟩

open Classical in
/-- After the whole loop: the sizes are the subtree sizes, and `H[x]` is a child of maximum size (or `-1` for a leaf). -/
theorem size_done (T : Rooted n root p d) (O : BfsOrder n root p B) {S H : Array Int}
    (hI : SizeInv n root p B S H 1) :
    ∀ x < n, S[x]! = sz n p x ∧ ((H[x]! = -1 ∧ kids n root p x = []) ∨
      (0 ≤ H[x]! ∧ H[x]!.toNat ∈ kids n root p x ∧ ∀ c ∈ kids n root p x, sz n p c ≤ sz n p H[x]!.toNat)) := by
  intro x hx
  have hall : ∀ c ∈ kids n root p x, Proc n B 1 c := fun c hc =>
    proc_one O (mem_kids.mp hc).1 (mem_kids.mp hc).2.1
  refine ⟨?_, ?_⟩
  · rw [hI.sizeEq x hx, sz_succ T hx, List.filter_eq_self.mpr (fun c hc => by simpa using hall c hc)]; push_cast; ring
  · rcases hI.heavyEq x hx with ⟨h1, hno⟩ | ⟨hh0, hhk, -, hmax⟩
    · left; refine ⟨h1, ?_⟩
      rw [List.eq_nil_iff_forall_not_mem]; intro c hc; exact hno c hc (hall c hc)
    · right; exact ⟨hh0, hhk, fun c hc => hmax c hc (hall c hc)⟩

end Sizes

section BfsOut
variable {g : Array (Array Int)} {root : Nat} {p d : Nat → Nat}

/-- The finished BFS: a BFS order, and the parent and depth arrays. -/
theorem bfs_order (hT : TreeAdj g root p d) {P D B : Array Int} {tail : Nat}
    (hI : BfsInv g root p d P D B tail tail []) :
    tail = g.size ∧ BfsOrder g.size root p B ∧ ∀ w < g.size, P[w]! = p w ∧ D[w]! = d w := by
  obtain ⟨htn, hall⟩ := bfs_done hT hI
  subst htn
  refine ⟨rfl, ⟨hI.ent, hI.inj, hall, hI.b0, fun i hi hi0 => ?_⟩, fun w hw => ?_⟩
  · obtain ⟨hr, j, hj, hjp, -⟩ := hI.par i hi hi0
    exact ⟨hr, j, hj, hjp⟩
  · obtain ⟨i, hi, e⟩ := hall w hw
    have := hI.lab i hi
    rw [e, Int.toNat_natCast] at this
    exact this

end BfsOut

theorem rangeDown_cursor {a b cur : Int} {pref suff : List Int} (h : rangeDown a b = pref ++ cur :: suff) :
    cur = b - pref.length ∧ pref.length < (b - a + 1).toNat := by
  have hl : pref.length < (rangeDown a b).length := by rw [h]; simp
  have e := congrArg (fun l => l[pref.length]?) h
  simp only [List.getElem?_append_right (Nat.le_refl pref.length), Nat.sub_self, List.getElem?_cons_zero] at e
  simp only [rangeDown, List.length_map, List.length_range] at e hl
  rw [List.getElem?_map, List.getElem?_range hl] at e
  simp at e
  exact ⟨by omega, hl⟩

theorem getElem_set_ne' {A : Array Int} {n w z : Nat} (hA : A.size = n) (hw : w < n) (hz : z ≠ w) (x : Int) :
    (set A w x)[z]! = A[z]! := by
  rw [getElemBang_set _ _ _ _ (by rw [hA]; simpa using hw)]; simp [hz]

theorem getElem_set_eq' {A : Array Int} {n w : Nat} (hA : A.size = n) (hw : w < n) (x : Int) :
    (set A w x)[w]! = x := by
  rw [getElemBang_set _ _ _ _ (by rw [hA]; simpa using hw)]; simp

section Order

variable {g : Array (Array Int)} {root : Nat} {p d : Nat → Nat}

/-- The order in which the positions loop visits the children of `v`: the heavy child, then the other children in
the order of `g[v]`. -/
def ordO (g : Array (Array Int)) (P H : Array Int) (v : Nat) : List Nat :=
  (if H[v]! = -1 then [] else [H[v]!.toNat]) ++
    ((g[v]!.toList.filter (fun w => decide (w ≠ P[v]!) && decide (w ≠ H[v]!))).map Int.toNat)

/-- The heavy-child array after the sizes loop. -/
def HeavyOK (n root : Nat) (p : Nat → Nat) (H : Array Int) : Prop :=
  ∀ x < n, (H[x]! = -1 ∧ kids n root p x = []) ∨
    (0 ≤ H[x]! ∧ H[x]!.toNat ∈ kids n root p x ∧ ∀ c ∈ kids n root p x, sz n p c ≤ sz n p H[x]!.toNat)

theorem childOrder (hT : TreeAdj g root p d) {P H : Array Int} (hP : ∀ w < g.size, P[w]! = p w)
    (hH : HeavyOK g.size root p H) : ChildOrder g.size root p (ordO g P H) := by
  have T := hT.rooted
  -- the light entries are exactly the children other than the heavy one
  have hlight : ∀ v < g.size, ∀ w ∈ (g[v]!).toList, (decide (w ≠ P[v]!) && decide (w ≠ H[v]!)) = true ↔
      (Child root p v w.toNat ∧ w ≠ H[v]!) := by
    intro v hv w hw
    obtain ⟨hw0, hwn, hadj⟩ := hT.adj v hv w hw
    simp only [Bool.and_eq_true, decide_eq_true_eq, hP v hv]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      rcases hadj with h | ⟨hvr, e⟩
      · exact h
      · exact absurd (by omega) h1
    · rintro ⟨h1, h2⟩
      refine ⟨fun e => child_ne_parent hT hv hwn h1 (by omega), h2⟩
  refine ⟨fun v hv => ?_, fun v hv c => ?_⟩
  · unfold ordO
    rw [List.nodup_append]
    refine ⟨by split <;> simp, ?_, ?_⟩
    · refine List.Nodup.map_on ?_ ((hT.nodup v hv).filter _)
      intro x hx y hy e
      have := (hT.adj v hv x (List.mem_filter.mp hx).1).1
      have := (hT.adj v hv y (List.mem_filter.mp hy).1).1
      omega
    · intro a ha b hb e
      split at ha
      · simp at ha
      · rename_i hne
        simp only [List.mem_singleton] at ha
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hb
        obtain ⟨hwg, hwc⟩ := List.mem_filter.mp hw
        have hw0 := (hT.adj v hv w hwg).1
        have := ((hlight v hv w hwg).mp hwc).2
        rcases hH v hv with ⟨h1, -⟩ | ⟨h0, -⟩
        · exact hne h1
        · subst ha; exact this (by omega)
  · unfold ordO
    rw [List.mem_append, mem_kids]
    constructor
    · rintro (hc | hc)
      · split at hc
        · simp at hc
        · simp only [List.mem_singleton] at hc
          subst hc
          rcases hH v hv with ⟨h1, -⟩ | ⟨-, hk, -⟩
          · contradiction
          · exact mem_kids.mp hk
      · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hc
        obtain ⟨hwg, hwc⟩ := List.mem_filter.mp hw
        exact ⟨(hT.adj v hv w hwg).2.1, ((hlight v hv w hwg).mp hwc).1⟩
    · rintro ⟨hcn, hch⟩
      by_cases hcH : (c : Int) = H[v]!
      · left
        rw [if_neg (by omega)]
        simp; omega
      · right
        have hcg := hT.complete v hv c hcn hch
        exact List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨hcg, (hlight v hv c hcg).mpr ⟨by simpa using hch, hcH⟩⟩,
          by simp⟩

theorem offL_mid (f : Nat → Nat) (l1 l2 : List Nat) (c : Nat) (hc : c ∉ l1) :
    offL f (l1 ++ c :: l2) c = (l1.map f).sum := by
  induction l1 with
  | nil => simp [offL]
  | cons a t ih =>
    have hac : a ≠ c := fun e => hc (e ▸ List.mem_cons_self)
    have ht : c ∉ t := fun h => hc (List.mem_cons_of_mem _ h)
    have := ih ht
    unfold offL at this ⊢
    have hb : (a != c) = true := by simpa using hac
    simp only [List.cons_append, List.takeWhile_cons, hb, ite_true, List.map_cons, List.sum_cons]
    omega

/-- The parent of `c` was processed before position `k`. -/
def PDone (B : Array Int) (p : Nat → Nat) (k c : Nat) : Prop := ∃ j < k, B[j]!.toNat = p c

/-- The positions loop after `k` BFS positions: every vertex whose parent was processed has its position and head. -/
structure PosInv (n root : Nat) (p : Nat → Nat) (B H : Array Int) (O : Nat → List Nat) (HD PS : Array Int)
    (k : Nat) : Prop where
  szHD : HD.size = n
  szPS : PS.size = n
  rootPS : PS[root]! = 0
  rootHD : HD[root]! = root
  rel : ∀ c < n, c ≠ root → PDone B p k c →
    PS[c]! = PS[p c]! + 1 + offL (sz n p) (O (p c)) c ∧ HD[c]! = (if (c : Int) = H[p c]! then HD[p c]! else c)

/-- While processing `v = B[k]`: the children in `vis` (a prefix of `O v`) have their positions, and `nxt` is the
next free position. -/
structure PosIn (n root : Nat) (p : Nat → Nat) (B H : Array Int) (O : Nat → List Nat) (HD PS : Array Int)
    (k : Nat) (vis : List Nat) (nxt : Int) : Prop where
  base : PosInv n root p B H O HD PS k
  visRel : ∀ c ∈ vis, PS[c]! = PS[B[k]!.toNat]! + 1 + offL (sz n p) (O B[k]!.toNat) c ∧
    HD[c]! = (if (c : Int) = H[B[k]!.toNat]! then HD[B[k]!.toNat]! else c)
  nxtEq : nxt = PS[B[k]!.toNat]! + 1 + ((vis.map (sz n p)).sum : Nat)

variable {n : Nat} {B : Array Int}

/-- A child of the vertex at position `k` is neither processed-parent nor the parent of one. -/
theorem fresh_child (T : Rooted n root p d) (O' : BfsOrder n root p B) {k w : Nat} (hk : k < n)
    (hw : w ∈ kids n root p B[k]!.toNat) :
    w ≠ root ∧ ¬ PDone B p k w ∧ ∀ c, PDone B p k c → w ≠ p c := by
  obtain ⟨hwn, hwc⟩ := mem_kids.mp hw
  refine ⟨hwc.1, ?_, fun c ⟨j, hj, e⟩ hwp => ?_⟩
  · rintro ⟨j, hj, e⟩
    rw [hwc.2] at e
    have := O'.inj j (by omega) k hk (by have := O'.ent j (by omega); have := O'.ent k hk; omega)
    omega
  · -- `p c` sits before `k`, every child of `B[k]` after
    obtain ⟨i, hi, hin, e2⟩ := kids_later O' hk hw
    rw [← hwp] at e
    have := O'.inj i hin j (by omega) (by have := O'.ent i hin; have := O'.ent j (by omega); omega)
    omega

theorem posInv_set (T : Rooted n root p d) (O' : BfsOrder n root p B) {H : Array Int} {O : Nat → List Nat}
    {HD PS : Array Int} {k w : Nat} (hk : k < n) (hw : w ∈ kids n root p B[k]!.toNat)
    (hI : PosInv n root p B H O HD PS k) (x y : Int) :
    PosInv n root p B H O (set HD w x) (set PS w y) k := by
  obtain ⟨hwr, hwd, hwp⟩ := fresh_child T O' hk hw
  have hwn := (mem_kids.mp hw).1
  have hHD : ∀ z : Nat, z ≠ w → (set HD w x)[z]! = HD[z]! := by
    intro z hz; rw [getElemBang_set _ _ _ _ (by rw [hI.szHD]; simpa using hwn)]; simp [hz]
  have hPS : ∀ z : Nat, z ≠ w → (set PS w y)[z]! = PS[z]! := by
    intro z hz; rw [getElemBang_set _ _ _ _ (by rw [hI.szPS]; simpa using hwn)]; simp [hz]
  refine ⟨by simp [set, hI.szHD], by simp [set, hI.szPS], by rw [hPS _ (Ne.symm hwr)]; exact hI.rootPS,
    by rw [hHD _ (Ne.symm hwr)]; exact hI.rootHD, fun c hc hcr hcd => ?_⟩
  have hcw : c ≠ w := fun e => hwd (e ▸ hcd)
  have hpw : p c ≠ w := fun e => hwp c hcd e.symm
  rw [hPS c hcw, hPS (p c) hpw, hHD c hcw, hHD (p c) hpw]
  exact hI.rel c hc hcr hcd

theorem kid_ne_self (T : Rooted n root p d) {v w : Nat} (hw : w ∈ kids n root p v) : w ≠ v := by
  obtain ⟨hwn, hwr, hwp⟩ := mem_kids.mp hw
  intro e; subst e
  have := T.d_succ w hwn hwr; rw [hwp] at this; omega

/-- Visiting one more child `w` of `v = B[k]` (the next one in `O v`). -/
theorem posIn_step (T : Rooted n root p d) (O' : BfsOrder n root p B) {H : Array Int} {O : Nat → List Nat}
    {HD PS : Array Int} {k w : Nat} {vis rest : List Nat} {nxt : Int} (hk : k < n)
    (hw : w ∈ kids n root p B[k]!.toNat) (hsplit : O B[k]!.toNat = vis ++ w :: rest)
    (hnd : (O B[k]!.toNat).Nodup) (hI : PosIn n root p B H O HD PS k vis nxt) (x : Int)
    (hx : x = (if (w : Int) = H[B[k]!.toNat]! then HD[B[k]!.toNat]! else w)) :
    PosIn n root p B H O (set HD w x) (set PS w nxt) k (vis ++ [w]) (nxt + sz n p w) := by
  have hwn := (mem_kids.mp hw).1
  have hwv : w ≠ B[k]!.toNat := kid_ne_self T hw
  have hHD : ∀ z : Nat, z ≠ w → (set HD w x)[z]! = HD[z]! := by
    intro z hz; rw [getElem_set_ne' hI.base.szHD hwn hz]
  have hPS : ∀ z : Nat, z ≠ w → (set PS w nxt)[z]! = PS[z]! := by
    intro z hz; rw [getElem_set_ne' hI.base.szPS hwn hz]
  have hwvis : w ∉ vis := by
    rw [hsplit, List.nodup_append] at hnd
    exact fun h => hnd.2.2 w h w List.mem_cons_self rfl
  refine ⟨posInv_set T O' hk hw hI.base x nxt, fun c hc => ?_, ?_⟩
  · rw [hPS _ (Ne.symm hwv), hHD _ (Ne.symm hwv)]
    rcases List.mem_append.mp hc with hc | hc
    · have hcw : c ≠ w := fun e => hwvis (e ▸ hc)
      rw [hPS c hcw, hHD c hcw]; exact hI.visRel c hc
    · simp only [List.mem_singleton] at hc; subst hc
      rw [getElem_set_eq' hI.base.szPS hwn, getElem_set_eq' hI.base.szHD hwn, hI.nxtEq, hsplit,
        offL_mid _ _ _ _ hwvis]
      exact ⟨rfl, hx⟩
  · rw [hPS _ (Ne.symm hwv), hI.nxtEq, List.map_append, List.sum_append]; simp; ring

theorem posIn_start {H : Array Int} {O : Nat → List Nat} {HD PS : Array Int} {k : Nat}
    (hI : PosInv n root p B H O HD PS k) : PosIn n root p B H O HD PS k [] (PS[B[k]!.toNat]! + 1) :=
  ⟨hI, fun c hc => by simp at hc, by simp⟩

theorem posIn_finish (O' : BfsOrder n root p B) {H : Array Int} {O : Nat → List Nat} (hO : ChildOrder n root p O)
    {HD PS : Array Int} {k : Nat} {nxt : Int} (hk : k < n)
    (hI : PosIn n root p B H O HD PS k (O B[k]!.toNat) nxt) : PosInv n root p B H O HD PS (k + 1) := by
  refine { hI.base with rel := fun c hc hcr hcd => ?_ }
  obtain ⟨j, hj, e⟩ := hcd
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | rfl
  · exact hI.base.rel c hc hcr ⟨j, h, e⟩
  · have hcO : c ∈ O B[j]!.toNat := (hO.mem _ (O'.ent j hk).2 c).mpr (mem_kids.mpr ⟨hc, hcr, e.symm⟩)
    rw [← e]
    exact hI.visRel c hcO

theorem posInv_init {H : Array Int} {O : Nat → List Nat} (hr : root < n) :
    PosInv n root p B H O (set (replicate n 0) root root) (set (replicate n 0) root 0) 0 := by
  refine ⟨by simp [set, replicate], by simp [set, replicate], ?_, ?_, fun c _ _ ⟨j, hj, _⟩ => by omega⟩
  · rw [getElem_set_eq' (by simp [replicate]) hr]
  · rw [getElem_set_eq' (by simp [replicate]) hr]

open Classical in
theorem size_facts (T : Rooted n root p d) (O' : BfsOrder n root p B) {S H : Array Int} (hn : 1 ≤ n)
    (hI : SizeInv n root p B S H (n - (rangeDown 1 ((n : Int) - 1)).length)) :
    (∀ x < n, S[x]! = sz n p x) ∧ HeavyOK n root p H := by
  have hl : (rangeDown 1 ((n : Int) - 1)).length = n - 1 := by simp [rangeDown]
  rw [hl, show n - (n - 1) = 1 by omega] at hI
  have := size_done T O' hI
  exact ⟨fun x hx => (this x hx).1, fun x hx => (this x hx).2⟩

/-- The light children among the scanned entries `pre` of `g[v]`. -/
def lightsOf (P H : Array Int) (v : Nat) (pre : List Int) : List Nat :=
  (pre.filter (fun w => decide (w ≠ P[v]!) && decide (w ≠ H[v]!))).map Int.toNat

/-- The heavy child as a list. -/
def heavyL (H : Array Int) (v : Nat) : List Nat := if H[v]! = -1 then [] else [H[v]!.toNat]

theorem ordO_eq (g : Array (Array Int)) (P H : Array Int) (v : Nat) :
    ordO g P H v = heavyL H v ++ lightsOf P H v (g[v]!).toList := rfl

theorem lightsOf_append (P H : Array Int) (v : Nat) (l1 l2 : List Int) :
    lightsOf P H v (l1 ++ l2) = lightsOf P H v l1 ++ lightsOf P H v l2 := by
  simp [lightsOf, List.filter_append]

theorem inner_light (hT : TreeAdj g root p d) (O' : BfsOrder g.size root p B) {P H S : Array Int}
    (hP : ∀ w < g.size, P[w]! = p w) (hH : HeavyOK g.size root p H) (hS : ∀ x < g.size, S[x]! = sz g.size p x)
    {HD PS : Array Int} {k : Nat} {pre suff : List Int} {w nxt : Int} (hk : k < g.size)
    (hsplit : (g[B[k]!.toNat]!).toList = pre ++ w :: suff)
    (hcond : (decide (w ≠ P[B[k]!.toNat]!) && decide (w ≠ H[B[k]!.toNat]!)) = true)
    (hI : PosIn g.size root p B H (ordO g P H) HD PS k (heavyL H B[k]!.toNat ++ lightsOf P H B[k]!.toNat pre) nxt) :
    PosIn g.size root p B H (ordO g P H) (set HD w w) (set PS w nxt) k
      (heavyL H B[k]!.toNat ++ lightsOf P H B[k]!.toNat (pre ++ [w])) (nxt + S[w.toNat]!) := by
  have hvn := (O'.ent k hk).2
  have hwg : w ∈ (g[B[k]!.toNat]!).toList := by rw [hsplit]; simp
  obtain ⟨hw0, hwn, hadj⟩ := hT.adj _ hvn w hwg
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
  obtain ⟨hc1, hc2⟩ := hcond
  have hchild : Child root p B[k]!.toNat w.toNat := by
    rcases hadj with h | ⟨-, e⟩
    · exact h
    · exact absurd (by rw [hP _ hvn]; omega) hc1
  have hwk : w.toNat ∈ kids g.size root p B[k]!.toNat := mem_kids.mpr ⟨hwn, hchild⟩
  have hO := childOrder hT hP hH
  have hsp : ordO g P H B[k]!.toNat =
      (heavyL H B[k]!.toNat ++ lightsOf P H B[k]!.toNat pre) ++ w.toNat :: lightsOf P H B[k]!.toNat suff := by
    rw [ordO_eq, hsplit, lightsOf_append]
    simp only [lightsOf, List.filter_cons, Bool.and_eq_true, decide_eq_true_eq]
    rw [if_pos ⟨hc1, hc2⟩]; simp
  have hww : ((w.toNat : Nat) : Int) = w := by omega
  have := posIn_step hT.rooted O' hk hwk hsp (hO.nodup _ hvn) hI w (by
    rw [if_neg (by rw [hww]; exact hc2)]; exact hww.symm)
  rw [hww] at this
  rw [hS _ hwn, lightsOf_append, ← List.append_assoc]
  convert this using 2
  simp [lightsOf, hc1, hc2]

theorem inner_skip {P H : Array Int} {v : Nat} {pre : List Int} {w : Int}
    (hcond : ¬ (decide (w ≠ P[v]!) && decide (w ≠ H[v]!)) = true) :
    lightsOf P H v (pre ++ [w]) = lightsOf P H v pre := by
  rw [lightsOf_append]
  simp only [Bool.not_eq_true, Bool.and_eq_false_iff, decide_eq_false_iff_not, not_not] at hcond
  have : lightsOf P H v [w] = [] := by
    unfold lightsOf
    rcases hcond with h | h <;> simp [h]
  rw [this, List.append_nil]

/-- After the positions loop: the positions are a permutation, each subtree fills its interval, and the heads follow
the heavy children. -/
theorem pos_final (T : Rooted n root p d) (O' : BfsOrder n root p B) {H : Array Int} {O : Nat → List Nat}
    (hO : ChildOrder n root p O) {HD PS : Array Int} (hI : PosInv n root p B H O HD PS n) :
    (∀ v < n, 0 ≤ PS[v]!) ∧
    (∀ c < n, c ≠ root → PS[c]!.toNat = PS[p c]!.toNat + 1 + offL (sz n p) (O (p c)) c ∧
      HD[c]! = (if (c : Int) = H[p c]! then HD[p c]! else c)) ∧
    (∀ v < n, PS[v]!.toNat < n) ∧ (∀ v < n, ∀ w < n, PS[v]!.toNat = PS[w]!.toNat → v = w) ∧
    (∀ x < n, ∃ v < n, PS[v]!.toNat = x) ∧
    (∀ v < n, ∀ w < n, Desc p v w ↔ (PS[v]!.toNat ≤ PS[w]!.toNat ∧ PS[w]!.toNat < PS[v]!.toNat + sz n p v)) := by
  have hall : ∀ c < n, c ≠ root → PDone B p n c := by
    intro c hc hcr
    obtain ⟨j, hj, e⟩ := O'.all (p c) (T.p_lt c hc)
    exact ⟨j, hj, by rw [e]; simp⟩
  have hrel := fun c hc hcr => hI.rel c hc hcr (hall c hc hcr)
  -- nonnegative, by induction on the depth
  have hnn : ∀ t, ∀ v < n, d v = t → 0 ≤ PS[v]! := by
    intro t
    induction t with
    | zero =>
      intro v hv hd
      have : v = root := by
        by_contra hne; have := T.d_succ v hv hne; omega
      rw [this, hI.rootPS]
    | succ t ih =>
      intro v hv hd
      have hne : v ≠ root := by intro e; rw [e, T.d_root] at hd; omega
      have h1 := ih (p v) (T.p_lt v hv) (by have := T.d_succ v hv hne; omega)
      rw [(hrel v hv hne).1]; omega
  have hnn' : ∀ v < n, 0 ≤ PS[v]! := fun v hv => hnn _ v hv rfl
  have hrelN : ∀ c < n, c ≠ root → PS[c]!.toNat = PS[p c]!.toNat + 1 + offL (sz n p) (O (p c)) c := by
    intro c hc hcr
    have := (hrel c hc hcr).1
    have := hnn' (p c) (T.p_lt c hc)
    omega
  obtain ⟨h1, h2, h3, h4⟩ := positions T hO (fun v => PS[v]!.toNat) (by simp [hI.rootPS]) hrelN
  exact ⟨hnn', fun c hc hcr => ⟨hrelN c hc hcr, (hrel c hc hcr).2⟩, h1, h2, h3, h4⟩

end Order

/-- The adjacency entries scanned for the first `k` queued vertices. -/
def degs (g : Array (Array Int)) (B : Array Int) (k : Nat) : Nat :=
  ((List.range k).map (fun i => (g[B[i]!.toNat]!).size)).sum

theorem degs_succ (g : Array (Array Int)) (B : Array Int) (k : Nat) :
    degs g B (k + 1) = degs g B k + (g[B[k]!.toNat]!).size := by
  simp [degs, List.range_succ]

theorem degs_congr (g : Array (Array Int)) (B B' : Array Int) (k : Nat) (h : ∀ i < k, B'[i]! = B[i]!) :
    degs g B' k = degs g B k := by
  unfold degs; congr 1; apply List.map_congr_left; intro i hi; rw [h i (List.mem_range.mp hi)]

/-- The fields of a built `HLD` on the rooted tree `(p, d)`. -/
structure Valid (n root : Nat) (p d : Nat → Nat) (h : cp.HLD) : Prop where
  nEq : h.n_ = n
  par : ∀ v < n, h.parent_[v]! = p v
  dep : ∀ v < n, h.depth_[v]! = d v
  size : ∀ v < n, h.size_[v]! = sz n p v
  heavy : HeavyOK n root p h.heavy_
  headRoot : h.head_[root]! = root
  headRel : ∀ c < n, c ≠ root → h.head_[c]! = if (c : Int) = h.heavy_[p c]! then h.head_[p c]! else c
  posNN : ∀ v < n, 0 ≤ h.pos_[v]!
  posLt : ∀ v < n, h.pos_[v]!.toNat < n
  posInj : ∀ v < n, ∀ w < n, h.pos_[v]!.toNat = h.pos_[w]!.toNat → v = w
  posSub : ∀ v < n, ∀ w < n, Desc p v w ↔
    (h.pos_[v]!.toNat ≤ h.pos_[w]!.toNat ∧ h.pos_[w]!.toNat < h.pos_[v]!.toNat + sz n p v)
  posHeavy : ∀ v < n, h.heavy_[v]! ≠ -1 → h.pos_[h.heavy_[v]!.toNat]!.toNat = h.pos_[v]!.toNat + 1
  ordSize : h.order_.size = n
  ord : ∀ v < n, h.order_[h.pos_[v]!.toNat]! = v

/-- The total length of the adjacency lists. -/
def degSum (g : Array (Array Int)) : Nat := ((List.range g.size).map (fun v => (g[v]!).size)).sum

theorem degs_perm {g : Array (Array Int)} {root : Nat} {p : Nat → Nat} {B : Array Int}
    (O : BfsOrder g.size root p B) : degs g B g.size = degSum g := by
  unfold degs degSum
  have hperm : ((List.range g.size).map (fun i => B[i]!.toNat)).Perm (List.range g.size) := by
    apply (List.perm_ext_iff_of_nodup _ List.nodup_range).mpr
    · intro x
      simp only [List.mem_map, List.mem_range]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact (O.ent i hi).2
      · intro hx; obtain ⟨i, hi, e⟩ := O.all x hx; exact ⟨i, hi, by omega⟩
    · exact queued_list B g.size g.size O.ent O.inj
  have := (hperm.map (fun v => (g[v]!).size)).sum_eq
  rw [List.map_map] at this
  exact this

section Heads

variable {n root : Nat} {p d : Nat → Nat} {h : cp.HLD}

/-- `c` is the heavy child of its parent. -/
def IsHeavy (h : cp.HLD) (root : Nat) (p : Nat → Nat) (c : Nat) : Prop := c ≠ root ∧ (c : Int) = h.heavy_[p c]!

/-- The head of `x`. -/
def hd (h : cp.HLD) (x : Nat) : Nat := (h.head_[x]!).toNat

theorem desc_parent_of_ne (T : Rooted n root p d) {x y : Nat} (hx : x < n) (hyx : Desc p y x) (hne : x ≠ y) :
    Desc p y (p x) := by
  obtain ⟨hd1, hk⟩ := desc_depth T hx hyx
  have hlt : d y < d x := by
    rcases Nat.lt_or_eq_of_le hd1 with h1 | h1
    · exact h1
    · rw [h1, Nat.sub_self] at hk; exact absurd hk.symm (Ne.symm hne)
  exact ⟨d x - d y - 1, by rw [← anc_succ, show d x - d y - 1 + 1 = d x - d y by omega]; exact hk⟩

theorem head_basic (T : Rooted n root p d) (V : Valid n root p d h) :
    ∀ x < n, 0 ≤ h.head_[x]! ∧ hd h x < n ∧ Desc p (hd h x) x ∧ hd h (hd h x) = hd h x ∧
      (hd h x = root ∨ ¬ IsHeavy h root p (hd h x)) := by
  have hr := T.root_lt
  have hrr : hd h root = root := by simp [hd, V.headRoot]
  have key : ∀ t, ∀ x < n, d x = t → 0 ≤ h.head_[x]! ∧ hd h x < n ∧ Desc p (hd h x) x ∧
      hd h (hd h x) = hd h x ∧ (hd h x = root ∨ ¬ IsHeavy h root p (hd h x)) := by
    intro t
    induction t with
    | zero =>
      intro x hx hdx
      have : x = root := by by_contra hne; have := T.d_succ x hx hne; omega
      subst this
      refine ⟨by rw [V.headRoot]; omega, by rw [hrr]; exact hr, by rw [hrr]; exact desc_refl _, by rw [hrr, hrr],
        Or.inl hrr⟩
    | succ t ih =>
      intro x hx hdx
      have hxr : x ≠ root := by intro e; rw [e, T.d_root] at hdx; omega
      have hpx := T.p_lt x hx
      have hrel := V.headRel x hx hxr
      by_cases hh : (x : Int) = h.heavy_[p x]!
      · rw [if_pos hh] at hrel
        have hhd : hd h x = hd h (p x) := by simp [hd, hrel]
        obtain ⟨a, b, c, e, f⟩ := ih (p x) hpx (by have := T.d_succ x hx hxr; omega)
        rw [hhd]
        exact ⟨by rw [hrel]; exact a, b, desc_parent c, e, f⟩
      · rw [if_neg hh] at hrel
        have hhd : hd h x = x := by simp [hd, hrel]
        rw [hhd, hhd]
        refine ⟨by rw [hrel]; omega, hx, desc_refl _, rfl, Or.inr (fun ⟨_, e⟩ => hh e)⟩
  exact fun x hx => key _ x hx rfl

/-- The vertices between the head of `x` and `x` share its head, and their positions step by one. -/
theorem chain (T : Rooted n root p d) (V : Valid n root p d h) :
    ∀ x < n, ∀ y, Desc p y x → d (hd h x) ≤ d y →
      hd h y = hd h x ∧ h.pos_[x]!.toNat = h.pos_[y]!.toNat + (d x - d y) := by
  have key : ∀ k, ∀ x < n, ∀ y, Desc p y x → d (hd h x) ≤ d y → d x - d y = k →
      hd h y = hd h x ∧ h.pos_[x]!.toNat = h.pos_[y]!.toNat + (d x - d y) := by
    intro k
    induction k with
    | zero =>
      intro x hx y hyx hle hk
      have hdy := (desc_depth T hx hyx)
      have : y = x := by rw [show d x - d y = 0 by omega] at hdy; exact hdy.2.symm
      subst this; simp
    | succ k ih =>
      intro x hx y hyx hle hk
      have hne : x ≠ y := by intro e; subst e; omega
      have hxr : x ≠ root := by
        intro e; rw [e] at hyx hk
        have := (desc_depth T T.root_lt hyx).1; rw [T.d_root] at this hk; omega
      have hpx := T.p_lt x hx
      have hrel := V.headRel x hx hxr
      have hdpx := T.d_succ x hx hxr
      by_cases hh : (x : Int) = h.heavy_[p x]!
      · rw [if_pos hh] at hrel
        have hhd : hd h x = hd h (p x) := by simp [hd, hrel]
        have hyp := desc_parent_of_ne T hx hyx hne
        obtain ⟨e1, e2⟩ := ih (p x) hpx y hyp (by rw [← hhd]; exact hle) (by omega)
        refine ⟨by rw [e1, hhd], ?_⟩
        have hpos := V.posHeavy (p x) hpx (by rw [← hh]; omega)
        rw [← hh, Int.toNat_natCast] at hpos
        omega
      · rw [if_neg hh] at hrel
        have hhd : hd h x = x := by simp [hd, hrel]
        rw [hhd] at hle
        have := (desc_depth T hx hyx).1
        omega
  exact fun x hx y hyx hle => key _ x hx y hyx hle rfl

/-- Two vertices with the same head lie on one chain: the shallower is an ancestor of the deeper. -/
theorem same_head (T : Rooted n root p d) (V : Valid n root p d h) {x y : Nat} (hx : x < n) (hy : y < n)
    (he : hd h x = hd h y) (hle : d x ≤ d y) : Desc p x y := by
  have hB := head_basic T V
  -- the ancestor of `y` at the depth of `x` is on the chain, hence has the same head and position offset
  obtain ⟨-, -, hdy, -, -⟩ := hB y hy
  obtain ⟨-, -, hdx, -, -⟩ := hB x hx
  have hdhx := (desc_depth T hx hdx).1
  let z := anc p (d y - d x) y
  have hz : Desc p z y := ⟨d y - d x, rfl⟩
  have hzn : z < n := iterate_lt T _ hy
  have hdz : d z = d x := by have := d_iterate T hy (d y - d x) (by omega); simp only [z]; omega
  obtain ⟨c1, c2⟩ := chain T V y hy z hz (by rw [hdz, ← he]; exact hdhx)
  -- `x` and `z` are both at depth `d x` on the chain of the same head: equal positions
  have hhz : Desc p (hd h y) z := by
    have e := (desc_depth T hy hdy).2
    have h3 : d (hd h y) ≤ d x := by rw [← he]; exact hdhx
    refine ⟨d x - d (hd h y), ?_⟩
    show anc p (d x - d (hd h y)) (anc p (d y - d x) y) = hd h y
    rw [← anc_add, show d x - d (hd h y) + (d y - d x) = d y - d (hd h y) by omega]; exact e
  obtain ⟨-, p1⟩ := chain T V x hx (hd h x) hdx (le_refl _)
  obtain ⟨-, p2⟩ := chain T V z hzn (hd h y) hhz (by rw [c1])
  rw [← he] at p2
  have : z = x := V.posInj z hzn x hx (by rw [hdz] at p2; omega)
  rw [← this]; exact hz

theorem one_le_sum (f : Nat → Nat) {l : List Nat} {y : Nat} (hy : y ∈ l) : f y ≤ (l.map f).sum := by
  induction l with
  | nil => simp at hy
  | cons x t ih =>
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hy with rfl | hy'
    · omega
    · have := ih hy'; omega

theorem two_le_sum (f : Nat → Nat) {l : List Nat} (hl : l.Nodup) {a b : Nat} (ha : a ∈ l) (hb : b ∈ l)
    (hab : a ≠ b) : f a + f b ≤ (l.map f).sum := by
  induction l with
  | nil => simp at ha
  | cons x t ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.sum_cons]
    have hle : ∀ y ∈ t, f y ≤ (t.map f).sum := fun y hy => one_le_sum f hy
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · exact absurd rfl hab
    · have := hle b hb'; omega
    · have := hle a ha'; omega
    · have := ih hl.2 ha' hb'; omega

/-- A light child has at most half of its parent's subtree. -/
theorem light_double (T : Rooted n root p d) (V : Valid n root p d h) {c : Nat} (hc : c < n) (hcr : c ≠ root)
    (hl : ¬ IsHeavy h root p c) : 2 * sz n p c + 1 ≤ sz n p (p c) := by
  have hpc := T.p_lt c hc
  have hck : c ∈ kids n root p (p c) := mem_kids.mpr ⟨hc, hcr, rfl⟩
  rcases V.heavy (p c) hpc with ⟨-, he⟩ | ⟨h0, hk, hmax⟩
  · rw [he] at hck; simp at hck
  · have hne : h.heavy_[p c]!.toNat ≠ c := by
      intro e; apply hl; refine ⟨hcr, ?_⟩; omega
    have := two_le_sum (sz n p) (kids_nodup n (p c)) hck hk (Ne.symm hne)
    have := hmax c hck
    have := sz_succ T hpc
    omega

/-- Two ancestors of the same vertex are comparable. -/
theorem anc_comparable (T : Rooted n root p d) {a b x : Nat} (hx : x < n) (ha : Desc p a x) (hb : Desc p b x)
    (hab : d a ≤ d b) : Desc p a b := by
  have hbn := desc_lt T hx hb
  have hdb := (desc_depth T hx hb).1
  let z := anc p (d b - d a) b
  have hz : Desc p z x := desc_trans ⟨d b - d a, rfl⟩ hb
  have hdz : d z = d a := by have := d_iterate T hbn (d b - d a) (by have := (desc_depth T hx ha).1; omega); simp only [z]; omega
  have := desc_unique T hx hz ha hdz
  exact ⟨d b - d a, this⟩

/-- One step of the `lca`/`path` loops: if the heads differ and the head of `u` is not shallower, the common
ancestors of `u` and `v` are those of `p (hd u)` and `v`. -/
theorem lca_step (T : Rooted n root p d) (V : Valid n root p d h) {u v : Nat} (hu : u < n) (hv : v < n)
    (hne : hd h u ≠ hd h v) (hle : d (hd h v) ≤ d (hd h u)) :
    hd h u ≠ root ∧ ¬ Desc p (hd h u) v ∧ ∀ b, (Desc p b u ∧ Desc p b v) ↔ (Desc p b (p (hd h u)) ∧ Desc p b v) := by
  obtain ⟨-, hun, hdu, hhu, -⟩ := head_basic T V u hu
  obtain ⟨-, hvn, hdv, -, -⟩ := head_basic T V v hv
  have hr : hd h u ≠ root := by
    intro e
    rw [e, T.d_root] at hle
    have : hd h v = root := by by_contra hne'; have := T.d_succ _ hvn hne'; omega
    exact hne (by rw [e, this])
  have hnd : ¬ Desc p (hd h u) v := by
    intro hd'
    have hdd := (desc_depth T hv hd').1
    obtain ⟨c1, -⟩ := chain T V v hv (hd h u) hd' hle
    exact hne (by rw [← c1, hhu])
  refine ⟨hr, hnd, fun b => ⟨fun ⟨h1, h2⟩ => ⟨?_, h2⟩, fun ⟨h1, h2⟩ => ⟨?_, h2⟩⟩⟩
  · rcases le_or_gt (d (hd h u)) (d b) with hdb | hdb
    · exact absurd (desc_trans (anc_comparable T hu hdu h1 hdb) h2) hnd
    · have hbu := anc_comparable T hu h1 hdu (by omega)
      exact desc_parent_of_ne T hun hbu (by intro e; subst e; omega)
  · exact desc_trans h1 (desc_trans ⟨1, rfl⟩ hdu)

/-- On the chain of `x`: the vertices from `t` down to `x` are exactly the positions `pos t .. pos x`. -/
theorem seg_iff (T : Rooted n root p d) (V : Valid n root p d h) {x t : Nat} (hx : x < n) (htx : Desc p t x)
    (ht : d (hd h x) ≤ d t) (w : Nat) (hw : w < n) :
    (Desc p t w ∧ Desc p w x) ↔ (h.pos_[t]!.toNat ≤ h.pos_[w]!.toNat ∧ h.pos_[w]!.toNat ≤ h.pos_[x]!.toNat) := by
  have htn := desc_lt T hx htx
  obtain ⟨-, ptx⟩ := chain T V x hx t htx ht
  have hdt := (desc_depth T hx htx).1
  constructor
  · rintro ⟨h1, h2⟩
    have hdw := (desc_depth T hw h1).1
    obtain ⟨-, pwx⟩ := chain T V x hx w h2 (by omega)
    have := (chain T V x hx t htx ht).1
    obtain ⟨-, ptw⟩ := chain T V w hw t h1 (by rw [(chain T V x hx w h2 (by omega)).1]; exact ht)
    omega
  · rintro ⟨h1, h2⟩
    -- the ancestor of `x` at the matching depth has the position of `w`
    let k := h.pos_[w]!.toNat - h.pos_[t]!.toNat
    let z := anc p (d x - d t - k) x
    have hz : Desc p z x := ⟨_, rfl⟩
    have hzn : z < n := iterate_lt T _ hx
    have hdz : d z = d t + k := by
      have := d_iterate T hx (d x - d t - k) (by omega); simp only [z, k] at this ⊢; omega
    obtain ⟨-, pzx⟩ := chain T V x hx z hz (by omega)
    have hzw : z = w := V.posInj z hzn w hw (by simp only [k] at hdz; omega)
    rw [← hzw]
    exact ⟨anc_comparable T hx htx hz (by omega), hz⟩

end Heads

theorem init_spec (g : Array (Array Int)) (root : Nat) (p d : Nat → Nat) (hT : TreeAdj g root p d) (hn : g.size < 2 ^ 30) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.HLD.init g root
    ⦃⇓ r c => ⌜Valid g.size root p d r ∧ c ≤ t0 + 2 + 12 * g.size + 2 * degSum g⌝⦄ := by
  mvcgen [cp.HLD.init]
  case vc1.inv =>
    rename_i s0 h0 n0 t1 par0 t2 dep0 t3 sz0 t4 hv0 t5 hd0 t6 pos0 t7 ord0 bfs0 bfs1 par1
    exact ⟨fun st c => ⌜BfsInv g root p d st.1 st.2.1 st.2.2.1 st.2.2.2.1.toNat st.2.2.2.2.toNat [] ∧
        0 ≤ st.2.2.2.2 ∧ 1 ≤ st.2.2.2.1 ∧ c = s0 + 1 + 8 * g.size + st.2.2.2.2.toNat + degs g st.2.2.1 st.2.2.2.2.toNat⌝,
      fun st c => ⌜BfsInv g root p d st.1 st.2.1 st.2.2.1 st.2.2.2.1.toNat st.2.2.2.1.toNat [] ∧
        st.2.2.2.2 = st.2.2.2.1 ∧ 1 ≤ st.2.2.2.1 ∧
        c = s0 + 1 + 8 * g.size + st.2.2.2.1.toNat + degs g st.2.2.1 st.2.2.2.1.toNat + 1⌝,
      fun st => g.size + 1 - st.2.2.2.2.toNat⟩
  case inv1 =>
    rename_i s0 h0 n0 t1 par0 t2 dep0 t3 sz0 t4 hv0 t5 hd0 t6 pos0 t7 ord0 bfs0 bfs1 par1 b P ss2 D ss1 B ss T K s1 hcont hlt v
    exact ⇓⟨xs, st⟩ c => ⌜BfsInv g root p d st.1 st.2.1 st.2.2.1 st.2.2.2.toNat K.toNat xs.prefix ∧ T ≤ st.2.2.2 ∧
      (∀ i < T.toNat, st.2.2.1[i]! = B[i]!) ∧ c = s1 + 1 + xs.prefix.length⌝
  case vc2.step.isTrue =>
    rename_i s0 h0 n0 t1 par0 t2 dep0 t3 sz0 t4 hv0 t5 hd0 t6 pos0 t7 ord0 bfs0 bfs1 par1 b P ss2 D ss1 B ss T K s1 hcont hge
    simp only [P, ss2, D, ss1, B, ss, T, K] at hcont hge ⊢
    obtain ⟨hI, hK0, hT1, hc⟩ := hcont
    simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, not_lt] at hge
    have hkt : b.2.2.2.2.toNat ≤ b.2.2.2.1.toNat := hI.kt
    have hKT : b.2.2.2.2 = b.2.2.2.1 := by omega
    rw [hKT] at hc
    refine ⟨?_, hKT, hT1, by omega⟩
    rw [← hKT] at hI ⊢
    rw [hKT] at hI ⊢
    exact hI
  case vc5.step.isFalse.pre =>
    rename_i s0 h0 n0 t1 par0 t2 dep0 t3 sz0 t4 hv0 t5 hd0 t6 pos0 t7 ord0 bfs0 bfs1 par1 b P ss2 D ss1 B ss T K s1 hcont hlt v
    simp only [v, P, ss2, D, ss1, B, ss, T, K] at hcont hlt ⊢
    obtain ⟨hI, hK0, hT1, hc⟩ := hcont
    exact ⟨hI, le_refl _, fun _ _ => trivial, by simp⟩
  case vc3.step.isTrue =>
    rename_i s0 h0 n0 t1 par0 t2 dep0 t3 sz0 t4 hv0 t5 hd0 t6 pos0 t7 ord0 bfs0 bfs1 par1 b P ss2 D ss1 B ss T K s1 hcont hlt v pref cur suff hr bb P1 sa D1 sb B1 T1 s2 hinv hne P2 D2 B2 T2
    simp only [v, P1, sa, D1, sb, B1, T1, P2, D2, B2, T2, P, ss2, D, ss1, B, ss, T, K] at hcont hlt hr hinv hne ⊢
    obtain ⟨hI0, hK0, hT1, hc⟩ := hcont
    obtain ⟨hI, hTT, hagree, hc2⟩ := hinv
    have hlt' : b.2.2.2.2 < b.2.2.2.1 := by simpa using hlt
    simp only [decide_eq_true_eq] at hne
    generalize bb.2.2.2 = T1 at *
    have hKT : b.2.2.2.2.toNat < b.2.2.2.1.toNat := by omega
    have hKT1 : b.2.2.2.2.toNat < T1.toNat := by omega
    have hvB : bb.2.2.1[b.2.2.2.2.toNat]! = get b.2.2.1 b.2.2.2.2 := by rw [hagree _ hKT]; rfl
    have hsplit : (g[bb.2.2.1[b.2.2.2.2.toNat]!.toNat]!).toList = pref ++ cur :: suff := by rw [hvB]; exact hr
    have hne' : cur ≠ bb.1[bb.2.2.1[b.2.2.2.2.toNat]!.toNat]! := by rw [hvB]; exact hne
    have hA := bfs_append hT hI hKT1 hsplit hne'
    have hT1n : ((T1.toNat : Nat) : Int) = T1 := by omega
    rw [hT1n, hvB] at hA
    have hT2 : (T1 + 1).toNat = T1.toNat + 1 := by omega
    rw [hT2]
    refine ⟨?_, by omega, fun i hi => ?_, by simp; omega⟩
    · simpa [get] using hA
    · rw [getElemBang_set _ _ _ _ (by have := hI.szB; have := hA.tn; omega), if_neg (by omega)]
      exact hagree i hi
  case vc4.step.isFalse =>
    rename_i s0 h0 n0 t1 par0 t2 dep0 t3 sz0 t4 hv0 t5 hd0 t6 pos0 t7 ord0 bfs0 bfs1 par1 b P ss2 D ss1 B ss T K s1 hcont hlt v pref cur suff hr bb P1 sa D1 sb B1 T1 s2 hinv heq
    simp only [v, P1, sa, D1, sb, B1, T1, P, ss2, D, ss1, B, ss, T, K] at hcont hlt hr hinv heq ⊢
    obtain ⟨hI0, hK0, hT1, hc⟩ := hcont
    obtain ⟨hI, hTT, hagree, hc2⟩ := hinv
    have hlt' : b.2.2.2.2 < b.2.2.2.1 := by simpa using hlt
    simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, not_not] at heq
    generalize bb.2.2.2 = T1 at *
    have hKT : b.2.2.2.2.toNat < b.2.2.2.1.toNat := by omega
    have hKT1 : b.2.2.2.2.toNat < T1.toNat := by omega
    have hvB : bb.2.2.1[b.2.2.2.2.toNat]! = get b.2.2.1 b.2.2.2.2 := by rw [hagree _ hKT]; rfl
    have hsplit : (g[bb.2.2.1[b.2.2.2.2.toNat]!.toNat]!).toList = pref ++ cur :: suff := by rw [hvB]; exact hr
    have heq' : cur = bb.1[bb.2.2.1[b.2.2.2.2.toNat]!.toNat]! := by rw [hvB]; exact heq
    exact ⟨bfs_skip hT hI hKT1 hsplit heq', hTT, hagree, by simp; omega⟩
  case vc6.step.isFalse.post.success =>
    rename_i s0 h0 n0 t1 par0 t2 dep0 t3 sz0 t4 hv0 t5 hd0 t6 pos0 t7 ord0 bfs0 bfs1 par1 b P ss2 D ss1 B ss T K s1 hcont hlt v r P1 sa D1 sb B1 T1 K1 s2 hpost
    simp only [v, P1, sa, D1, sb, B1, T1, K1, P, ss2, D, ss1, B, ss, T, K] at hcont hlt hpost ⊢
    obtain ⟨hI0, hK0, hT1, hc⟩ := hcont
    obtain ⟨hI, hTT, hagree, hc2⟩ := hpost
    have hlt' : b.2.2.2.2 < b.2.2.2.1 := by simpa using hlt
    have hKT : b.2.2.2.2.toNat < b.2.2.2.1.toNat := by omega
    have hKT1 : b.2.2.2.2.toNat < r.2.2.2.toNat := by omega
    have hvB : r.2.2.1[b.2.2.2.2.toNat]! = get b.2.2.1 b.2.2.2.2 := by rw [hagree _ hKT]; rfl
    rw [← hvB] at hI
    have hN := bfs_next hT hI hKT1
    have hK1 : (b.2.2.2.2 + 1).toNat = b.2.2.2.2.toNat + 1 := by omega
    have hdeg := degs_congr g b.2.2.1 r.2.2.1 b.2.2.2.2.toNat (fun i hi => hagree i (by omega))
    have htn := hI0.tn
    rw [hK1]
    refine ⟨⟨hN, by omega, by omega, ?_⟩, by omega⟩
    rw [degs_succ, hdeg, hvB]
    try simp only [List.length_append, List.length_cons, List.length_nil] at hc2
    simp only [get, Array.length_toList] at hc2 ⊢
    omega
  case vc8.pre =>
    rename_i s0 h0 n0 t1 par0 t2 dep0 t3 sz0 t4 hv0 t5 hd0 t6 pos0 t7 ord0 bfs0 bfs1 par1
    simp only
    refine ⟨⟨?_, by omega, by omega, ?_⟩, by simp [fuel]; omega⟩
    · simpa [par1, par0, t1, bfs1, bfs0, n0, dep0, t2, size] using bfs_init hT
    · simp [t1, t2, t3, t4, t5, t6, t7, n0, size, degs]; omega
  case inv2 =>
    rename_i s0 h0 n0 t1 par0 t2 dep0 t3 sz0 t4 hv0 t5 hd0 t6 pos0 t7 ord0 bfs0 bfs1 par1 r Pf sa Df sb Bf s1 hdone
    exact ⇓⟨xs, st⟩ c => ⌜SizeInv g.size root p r.2.2.1 st.1 st.2 (g.size - xs.prefix.length) ∧
      xs.prefix.length < g.size ∧ c = s1 + xs.prefix.length⌝
  case vc11.post.success.pre =>
    rename_i s0 h0 n0 t1 par0 t2 dep0 t3 sz0 t4 hv0 t5 hd0 t6 pos0 t7 ord0 bfs0 bfs1 par1 r Pf sa Df sb Bf s1 hdone
    simp only [Pf, sa, Df, sb, Bf] at *
    obtain ⟨hD, -, -, -⟩ := hdone
    obtain ⟨hTn, O, hPD⟩ := bfs_order hT hD
    have := size_init g.size root p r.2.2.1
    refine ⟨by simpa [sz0, hv0, t3, t4, size] using this, by have := hT.rooted.root_lt; simp; omega, by simp⟩
  case vc9.step.isTrue =>
    rename_i s0 h0 n0 t1 par0 t2 dep0 t3 sz0 t4 hv0 t5 hd0 t6 pos0 t7 ord0 bfs0 bfs1 par1 r Pf sa Df sb Bf s1 hdone pref cur suff hr b S1 H1 s2 hinv v q S2 hcond H2
    simp only [Pf, sa, Df, sb, Bf] at hdone
    obtain ⟨hD, -, -, -⟩ := hdone
    obtain ⟨hTn, O, hPD⟩ := bfs_order hT hD
    simp only [Pf, sa, Df, sb, Bf, S1, H1, v, q, S2, H2] at hcond hinv hr ⊢
    obtain ⟨hcur, hlen⟩ := rangeDown_cursor hr
    obtain ⟨hI, hpl, hc⟩ := hinv
    simp only [n0, size] at hcur hlen
    have hlen' : pref.length < g.size - 1 := by omega
    have hkk : cur.toNat = g.size - 1 - pref.length := by omega
    have hlo : g.size - pref.length = cur.toNat + 1 := by omega
    rw [hlo] at hI
    have hkn : cur.toNat < g.size := by omega
    obtain ⟨hB0, hBn⟩ := O.ent cur.toNat hkn
    have e1 : get r.2.2.1 cur = ((r.2.2.1[cur.toNat]!.toNat : Nat) : Int) := by simp only [get]; omega
    have hvn : r.2.2.1[cur.toNat]!.toNat < g.size := hBn
    have e2 : get r.1 ((r.2.2.1[cur.toNat]!.toNat : Nat) : Int) = ((p r.2.2.1[cur.toNat]!.toNat : Nat) : Int) := by
      simp only [get, Int.toNat_natCast]; exact (hPD _ hvn).1
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.or_eq_false_iff,
      decide_eq_false_iff_not] at hcond
    simp only [e1, e2] at hcond ⊢
    have hS := size_step hT.rooted O (by omega) hkn hI
    simp only [get, Int.toNat_natCast] at hcond ⊢
    rw [if_pos hcond] at hS
    refine ⟨?_, by simp; omega, by simp; omega⟩
    rw [show g.size - (pref ++ [cur]).length = cur.toNat by simp; omega]
    exact hS
  case vc10.step.isFalse =>
    rename_i s0 h0 n0 t1 par0 t2 dep0 t3 sz0 t4 hv0 t5 hd0 t6 pos0 t7 ord0 bfs0 bfs1 par1 r Pf sa Df sb Bf s1 hdone pref cur suff hr b S1 H1 s2 hinv v q S2 hcond
    simp only [Pf, sa, Df, sb, Bf] at hdone
    obtain ⟨hD, -, -, -⟩ := hdone
    obtain ⟨hTn, O, hPD⟩ := bfs_order hT hD
    have H2 := 0
    simp only [Pf, sa, Df, sb, Bf, S1, H1, v, q, S2, v] at hcond hinv hr ⊢
    obtain ⟨hcur, hlen⟩ := rangeDown_cursor hr
    obtain ⟨hI, hpl, hc⟩ := hinv
    simp only [n0, size] at hcur hlen
    have hlen' : pref.length < g.size - 1 := by omega
    have hkk : cur.toNat = g.size - 1 - pref.length := by omega
    have hlo : g.size - pref.length = cur.toNat + 1 := by omega
    rw [hlo] at hI
    have hkn : cur.toNat < g.size := by omega
    obtain ⟨hB0, hBn⟩ := O.ent cur.toNat hkn
    have e1 : get r.2.2.1 cur = ((r.2.2.1[cur.toNat]!.toNat : Nat) : Int) := by simp only [get]; omega
    have hvn : r.2.2.1[cur.toNat]!.toNat < g.size := hBn
    have e2 : get r.1 ((r.2.2.1[cur.toNat]!.toNat : Nat) : Int) = ((p r.2.2.1[cur.toNat]!.toNat : Nat) : Int) := by
      simp only [get, Int.toNat_natCast]; exact (hPD _ hvn).1
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.or_eq_false_iff,
      decide_eq_false_iff_not] at hcond
    simp only [e1, e2] at hcond ⊢
    have hS := size_step hT.rooted O (by omega) hkn hI
    simp only [get, Int.toNat_natCast] at hcond ⊢
    rw [if_neg hcond] at hS
    refine ⟨?_, by simp; omega, by simp; omega⟩
    rw [show g.size - (pref ++ [cur]).length = cur.toNat by simp; omega]
    exact hS
  case inv3 =>
    rename_i s0 h0 n0 t1 par0 t2 dep0 t3 sz0 t4 hv0 t5 hd0 t6 pos0 t7 ord0 bfs0 bfs1 par1 r Pf sa Df sb Bf s1 hdone rs Sz Hv hd1 ps1 s2 hsz
    exact ⇓⟨xs, st⟩ c => ⌜PosInv g.size root p r.2.2.1 rs.2 (ordO g r.1 rs.2) st.1 st.2 xs.prefix.length ∧
      c = s2 + xs.prefix.length + degs g r.2.2.1 xs.prefix.length⌝
  case vc22.post.success.post.success.pre =>
    rename_i s0 h0 n0 t1 par0 t2 dep0 t3 sz0 t4 hv0 t5 hd0 t6 pos0 t7 ord0 bfs0 bfs1 par1 r Pf sa Df sb Bf s1 hdone rs Sz Hv hd1 ps1 s2 hsz
    simp only [hd1, ps1, hd0, pos0, t5, t6, size]
    exact ⟨posInv_init hT.rooted.root_lt, by simp [degs]⟩
  case inv4 =>
    rename_i s0 h0 n0 t1 par0 t2 dep0 t3 sz0 t4 hv0 t5 hd0 t6 pos0 t7 ord0 bfs0 bfs1 par1 r Pf sa Df sb Bf s1 hdone rs Sz Hv hd1 ps1 s2 hsz pref cur suff hr b HD PS s3 hinv v nxt0 jp hh HD1 PS1 nxt1
    exact ⇓⟨xs, st⟩ c => ⌜PosIn g.size root p r.2.2.1 rs.2 (ordO g r.1 rs.2) st.1 st.2.1 cur.toNat
      (heavyL rs.2 (r.2.2.1[cur.toNat]!).toNat ++ lightsOf r.1 rs.2 (r.2.2.1[cur.toNat]!).toNat xs.prefix) st.2.2 ∧
      c = s3 + 1 + xs.prefix.length⌝
  case inv5 =>
    rename_i s0 h0 n0 t1 par0 t2 dep0 t3 sz0 t4 hv0 t5 hd0 t6 pos0 t7 ord0 bfs0 bfs1 par1 r Pf sa Df sb Bf s1 hdone rs Sz Hv hd1 ps1 s2 hsz pref cur suff hr b HD PS s3 hinv v nxt0 jp hh
    exact ⇓⟨xs, st⟩ c => ⌜PosIn g.size root p r.2.2.1 rs.2 (ordO g r.1 rs.2) st.1 st.2.1 cur.toNat
      (heavyL rs.2 (r.2.2.1[cur.toNat]!).toNat ++ lightsOf r.1 rs.2 (r.2.2.1[cur.toNat]!).toNat xs.prefix) st.2.2 ∧
      c = s3 + 1 + xs.prefix.length⌝
  case vc14.step.isTrue.pre =>
    rename_i s0 h0 n0 t1 par0 t2 dep0 t3 sz0 t4 hv0 t5 hd0 t6 pos0 t7 ord0 bfs0 bfs1 par1 r Pf sa Df sb Bf s1 hdone rs Sz Hv hd1 ps1 s2 hsz pref cur suff hr b HD PS s3 hinv v nxt0 jp hh HD1 PS1 nxt1
    simp only [Pf, sa, Df, sb, Bf] at hdone
    obtain ⟨hD, -, -, -⟩ := hdone
    obtain ⟨hTn, O', hPD⟩ := bfs_order hT hD
    have hn1 : 1 ≤ g.size := by have := hT.rooted.root_lt; omega
    simp only [n0, size] at hsz
    obtain ⟨hSI, -, -⟩ := hsz
    obtain ⟨hS, hH⟩ := size_facts hT.rooted O' hn1 hSI
    have hP : ∀ w < g.size, r.1[w]! = p w := fun w hw => (hPD w hw).1
    have hcur := range_cursor hr
    have hlen := range_prefix_length hr
    simp only [n0, size] at hcur hlen
    have hk : cur.toNat < g.size := by omega
    have hkp : cur.toNat = pref.length := by omega
    obtain ⟨hB0, hBn⟩ := O'.ent cur.toNat hk
    have hvI : v = ((r.2.2.1[cur.toNat]!.toNat : Nat) : Int) := by simp only [v, Bf, sb, sa, get]; omega
    obtain ⟨hPI, hc3⟩ := hinv
    simp only [HD, PS] at hPI
    rw [hkp.symm] at hPI
    have hHv := hH _ hBn
    simp only [Hv] at hh
    rw [hvI] at hh
    simp only [get, Int.toNat_natCast] at hh
    have hh : ¬ rs.2[r.2.2.1[cur.toNat]!.toNat]! = -1 := of_decide_eq_true hh
    rcases hHv with ⟨h1, -⟩ | ⟨h0, hhk, -⟩
    · exact absurd h1 hh
    · have hO := childOrder hT hP hH
      have hsp : ordO g r.1 rs.2 r.2.2.1[cur.toNat]!.toNat =
          [] ++ rs.2[r.2.2.1[cur.toNat]!.toNat]!.toNat :: lightsOf r.1 rs.2 r.2.2.1[cur.toNat]!.toNat
            (g[r.2.2.1[cur.toNat]!.toNat]!).toList := by
        rw [ordO_eq]; simp only [heavyL, if_neg hh]; rfl
      have hst := posIn_step hT.rooted O' hk hhk hsp (hO.nodup _ hBn) (posIn_start hPI)
        (HD[r.2.2.1[cur.toNat]!.toNat]!) (by rw [if_pos (by omega)])
      have hhI : ((rs.2[r.2.2.1[cur.toNat]!.toNat]!.toNat : Nat) : Int) = rs.2[r.2.2.1[cur.toNat]!.toNat]! := by omega
      rw [hhI] at hst
      simp only [HD] at hst
      simp only [HD1, PS1, nxt1, nxt0, HD, PS, Hv, Sz, hvI, get, Int.toNat_natCast]
      refine ⟨?_, by simp⟩
      rw [hS _ (mem_kids.mp hhk).1]
      simpa [heavyL, hh, lightsOf] using hst
  case vc12.step.isTrue =>
    rename_i s0 h0 n0 t1 par0 t2 dep0 t3 sz0 t4 hv0 t5 hd0 t6 pos0 t7 ord0 bfs0 bfs1 par1 r Pf sa Df sb Bf s1 hdone rs Sz Hv hd1 ps1 s2 hsz pref cur suff hr b HD PS s3 hinv v nxt0 jp hh HD1 PS1 nxt1 pref2 cur2 suff2 hr2 bb HDi ssi PSi nxti s4 hin hcond HD2 PS2 nxt2
    simp only [Pf, sa, Df, sb, Bf] at hdone
    obtain ⟨hD, -, -, -⟩ := hdone
    obtain ⟨hTn, O', hPD⟩ := bfs_order hT hD
    have hn1 : 1 ≤ g.size := by have := hT.rooted.root_lt; omega
    simp only [n0, size] at hsz
    obtain ⟨hSI, -, -⟩ := hsz
    obtain ⟨hS, hH⟩ := size_facts hT.rooted O' hn1 hSI
    have hP : ∀ w < g.size, r.1[w]! = p w := fun w hw => (hPD w hw).1
    have hcur := range_cursor hr
    have hlen := range_prefix_length hr
    simp only [n0, size] at hcur hlen
    have hk : cur.toNat < g.size := by omega
    have hkp : cur.toNat = pref.length := by omega
    obtain ⟨hB0, hBn⟩ := O'.ent cur.toNat hk
    have hvI : v = ((r.2.2.1[cur.toNat]!.toNat : Nat) : Int) := by simp only [v, Bf, sb, sa, get]; omega
    obtain ⟨hI, hc4⟩ := hin
    simp only [HDi, ssi, PSi, nxti] at hI hc4
    have hsplit : (g[r.2.2.1[cur.toNat]!.toNat]!).toList = pref2 ++ cur2 :: suff2 := by
      rw [← hr2]; simp only [hvI, get, Int.toNat_natCast]
    simp only [Pf, Hv, hvI, get, Int.toNat_natCast] at hcond
    have hst := inner_light hT O' hP hH hS hk hsplit hcond hI
    simp only [HD2, PS2, nxt2, HDi, ssi, PSi, nxti, Sz, get]
    exact ⟨hst, by simp; omega⟩
  case vc13.step.isFalse =>
    rename_i s0 h0 n0 t1 par0 t2 dep0 t3 sz0 t4 hv0 t5 hd0 t6 pos0 t7 ord0 bfs0 bfs1 par1 r Pf sa Df sb Bf s1 hdone rs Sz Hv hd1 ps1 s2 hsz pref cur suff hr b HD PS s3 hinv v nxt0 jp hh HD1 PS1 nxt1 pref2 cur2 suff2 hr2 bb HDi ssi PSi nxti s4 hin hcond
    simp only [Pf, sa, Df, sb, Bf] at hdone
    obtain ⟨hD, -, -, -⟩ := hdone
    obtain ⟨hTn, O', hPD⟩ := bfs_order hT hD
    have hn1 : 1 ≤ g.size := by have := hT.rooted.root_lt; omega
    simp only [n0, size] at hsz
    obtain ⟨hSI, -, -⟩ := hsz
    obtain ⟨hS, hH⟩ := size_facts hT.rooted O' hn1 hSI
    have hP : ∀ w < g.size, r.1[w]! = p w := fun w hw => (hPD w hw).1
    have hcur := range_cursor hr
    have hlen := range_prefix_length hr
    simp only [n0, size] at hcur hlen
    have hk : cur.toNat < g.size := by omega
    have hkp : cur.toNat = pref.length := by omega
    obtain ⟨hB0, hBn⟩ := O'.ent cur.toNat hk
    have hvI : v = ((r.2.2.1[cur.toNat]!.toNat : Nat) : Int) := by simp only [v, Bf, sb, sa, get]; omega
    obtain ⟨hI, hc4⟩ := hin
    simp only [Pf, Hv, hvI, get, Int.toNat_natCast] at hcond
    simp only [HDi, ssi, PSi, nxti] at hI hc4 ⊢
    rw [inner_skip hcond]
    exact ⟨hI, by simp; omega⟩
  case vc15.step.isTrue.post.success =>
    rename_i s0 h0 n0 t1 par0 t2 dep0 t3 sz0 t4 hv0 t5 hd0 t6 pos0 t7 ord0 bfs0 bfs1 par1 r Pf sa Df sb Bf s1 hdone rs Sz Hv hd1 ps1 s2 hsz pref cur suff hr b HD PS s3 hinv v nxt0 jp hh HD1 PS1 nxt1 rr HDf ssf PSf s5 hpost
    simp only [Pf, sa, Df, sb, Bf] at hdone
    obtain ⟨hD, -, -, -⟩ := hdone
    obtain ⟨hTn, O', hPD⟩ := bfs_order hT hD
    have hn1 : 1 ≤ g.size := by have := hT.rooted.root_lt; omega
    simp only [n0, size] at hsz
    obtain ⟨hSI, -, -⟩ := hsz
    obtain ⟨hS, hH⟩ := size_facts hT.rooted O' hn1 hSI
    have hP : ∀ w < g.size, r.1[w]! = p w := fun w hw => (hPD w hw).1
    have hcur := range_cursor hr
    have hlen := range_prefix_length hr
    simp only [n0, size] at hcur hlen
    have hk : cur.toNat < g.size := by omega
    have hkp : cur.toNat = pref.length := by omega
    obtain ⟨hB0, hBn⟩ := O'.ent cur.toNat hk
    have hvI : v = ((r.2.2.1[cur.toNat]!.toNat : Nat) : Int) := by simp only [v, Bf, sb, sa, get]; omega
    obtain ⟨hPI, hc3⟩ := hinv
    obtain ⟨hI, hc5⟩ := hpost
    have hO := childOrder hT hP hH
    simp only [hvI, get, Int.toNat_natCast] at hI hc5 hc3 ⊢
    rw [← ordO_eq] at hI
    have hfin := posIn_finish O' hO hk hI
    simp only [HDf, ssf, PSf]
    rw [hkp] at hfin
    simp only [List.length_append, List.length_singleton]
    refine ⟨hfin, ?_⟩
    rw [degs_succ, ← hkp]
    try simp only [Array.length_toList] at hc5
    rw [← hkp] at hc3
    omega
  case vc17.step.isTrue =>
    rename_i s0 h0 n0 t1 par0 t2 dep0 t3 sz0 t4 hv0 t5 hd0 t6 pos0 t7 ord0 bfs0 bfs1 par1 r Pf sa Df sb Bf s1 hdone rs Sz Hv hd1 ps1 s2 hsz pref cur suff hr b HD PS s3 hinv v nxt0 jp hh pref2 cur2 suff2 hr2 bb HDi ssi PSi nxti s4 hin hcond HD2 PS2 nxt2
    simp only [Pf, sa, Df, sb, Bf] at hdone
    obtain ⟨hD, -, -, -⟩ := hdone
    obtain ⟨hTn, O', hPD⟩ := bfs_order hT hD
    have hn1 : 1 ≤ g.size := by have := hT.rooted.root_lt; omega
    simp only [n0, size] at hsz
    obtain ⟨hSI, -, -⟩ := hsz
    obtain ⟨hS, hH⟩ := size_facts hT.rooted O' hn1 hSI
    have hP : ∀ w < g.size, r.1[w]! = p w := fun w hw => (hPD w hw).1
    have hcur := range_cursor hr
    have hlen := range_prefix_length hr
    simp only [n0, size] at hcur hlen
    have hk : cur.toNat < g.size := by omega
    have hkp : cur.toNat = pref.length := by omega
    obtain ⟨hB0, hBn⟩ := O'.ent cur.toNat hk
    have hvI : v = ((r.2.2.1[cur.toNat]!.toNat : Nat) : Int) := by simp only [v, Bf, sb, sa, get]; omega
    obtain ⟨hI, hc4⟩ := hin
    simp only [HDi, ssi, PSi, nxti] at hI hc4
    have hsplit : (g[r.2.2.1[cur.toNat]!.toNat]!).toList = pref2 ++ cur2 :: suff2 := by
      rw [← hr2]; simp only [hvI, get, Int.toNat_natCast]
    simp only [Pf, Hv, hvI, get, Int.toNat_natCast] at hcond
    have hst := inner_light hT O' hP hH hS hk hsplit hcond hI
    simp only [HD2, PS2, nxt2, HDi, ssi, PSi, nxti, Sz, get]
    exact ⟨hst, by simp; omega⟩
  case vc18.step.isFalse =>
    rename_i s0 h0 n0 t1 par0 t2 dep0 t3 sz0 t4 hv0 t5 hd0 t6 pos0 t7 ord0 bfs0 bfs1 par1 r Pf sa Df sb Bf s1 hdone rs Sz Hv hd1 ps1 s2 hsz pref cur suff hr b HD PS s3 hinv v nxt0 jp hh pref2 cur2 suff2 hr2 bb HDi ssi PSi nxti s4 hin hcond
    simp only [Pf, sa, Df, sb, Bf] at hdone
    obtain ⟨hD, -, -, -⟩ := hdone
    obtain ⟨hTn, O', hPD⟩ := bfs_order hT hD
    have hn1 : 1 ≤ g.size := by have := hT.rooted.root_lt; omega
    simp only [n0, size] at hsz
    obtain ⟨hSI, -, -⟩ := hsz
    obtain ⟨hS, hH⟩ := size_facts hT.rooted O' hn1 hSI
    have hP : ∀ w < g.size, r.1[w]! = p w := fun w hw => (hPD w hw).1
    have hcur := range_cursor hr
    have hlen := range_prefix_length hr
    simp only [n0, size] at hcur hlen
    have hk : cur.toNat < g.size := by omega
    have hkp : cur.toNat = pref.length := by omega
    obtain ⟨hB0, hBn⟩ := O'.ent cur.toNat hk
    have hvI : v = ((r.2.2.1[cur.toNat]!.toNat : Nat) : Int) := by simp only [v, Bf, sb, sa, get]; omega
    obtain ⟨hI, hc4⟩ := hin
    simp only [Pf, Hv, hvI, get, Int.toNat_natCast] at hcond
    simp only [HDi, ssi, PSi, nxti] at hI hc4 ⊢
    rw [inner_skip hcond]
    exact ⟨hI, by simp; omega⟩
  case vc20.step.isFalse.post.success =>
    rename_i s0 h0 n0 t1 par0 t2 dep0 t3 sz0 t4 hv0 t5 hd0 t6 pos0 t7 ord0 bfs0 bfs1 par1 r Pf sa Df sb Bf s1 hdone rs Sz Hv hd1 ps1 s2 hsz pref cur suff hr b HD PS s3 hinv v nxt0 jp hh rr HDf ssf PSf s5 hpost
    simp only [Pf, sa, Df, sb, Bf] at hdone
    obtain ⟨hD, -, -, -⟩ := hdone
    obtain ⟨hTn, O', hPD⟩ := bfs_order hT hD
    have hn1 : 1 ≤ g.size := by have := hT.rooted.root_lt; omega
    simp only [n0, size] at hsz
    obtain ⟨hSI, -, -⟩ := hsz
    obtain ⟨hS, hH⟩ := size_facts hT.rooted O' hn1 hSI
    have hP : ∀ w < g.size, r.1[w]! = p w := fun w hw => (hPD w hw).1
    have hcur := range_cursor hr
    have hlen := range_prefix_length hr
    simp only [n0, size] at hcur hlen
    have hk : cur.toNat < g.size := by omega
    have hkp : cur.toNat = pref.length := by omega
    obtain ⟨hB0, hBn⟩ := O'.ent cur.toNat hk
    have hvI : v = ((r.2.2.1[cur.toNat]!.toNat : Nat) : Int) := by simp only [v, Bf, sb, sa, get]; omega
    obtain ⟨hPI, hc3⟩ := hinv
    obtain ⟨hI, hc5⟩ := hpost
    have hO := childOrder hT hP hH
    simp only [hvI, get, Int.toNat_natCast] at hI hc5 hc3 ⊢
    rw [← ordO_eq] at hI
    have hfin := posIn_finish O' hO hk hI
    simp only [HDf, ssf, PSf]
    rw [hkp] at hfin
    simp only [List.length_append, List.length_singleton]
    refine ⟨hfin, ?_⟩
    rw [degs_succ, ← hkp]
    try simp only [Array.length_toList] at hc5
    rw [← hkp] at hc3
    omega
  case vc19.step.isFalse.pre =>
    rename_i s0 h0 n0 t1 par0 t2 dep0 t3 sz0 t4 hv0 t5 hd0 t6 pos0 t7 ord0 bfs0 bfs1 par1 r Pf sa Df sb Bf s1 hdone rs Sz Hv hd1 ps1 s2 hsz pref cur suff hr b HD PS s3 hinv v nxt0 jp hh
    simp only [Pf, sa, Df, sb, Bf] at hdone
    obtain ⟨hD, -, -, -⟩ := hdone
    obtain ⟨hTn, O', hPD⟩ := bfs_order hT hD
    have hn1 : 1 ≤ g.size := by have := hT.rooted.root_lt; omega
    simp only [n0, size] at hsz
    obtain ⟨hSI, -, -⟩ := hsz
    obtain ⟨hS, hH⟩ := size_facts hT.rooted O' hn1 hSI
    have hP : ∀ w < g.size, r.1[w]! = p w := fun w hw => (hPD w hw).1
    have hcur := range_cursor hr
    have hlen := range_prefix_length hr
    simp only [n0, size] at hcur hlen
    have hk : cur.toNat < g.size := by omega
    have hkp : cur.toNat = pref.length := by omega
    obtain ⟨hB0, hBn⟩ := O'.ent cur.toNat hk
    have hvI : v = ((r.2.2.1[cur.toNat]!.toNat : Nat) : Int) := by simp only [v, Bf, sb, sa, get]; omega
    obtain ⟨hPI, hc3⟩ := hinv
    simp only [HD, PS] at hPI
    rw [hkp.symm] at hPI
    simp only [Hv] at hh
    rw [hvI] at hh
    simp only [get, Int.toNat_natCast] at hh
    have hh : rs.2[r.2.2.1[cur.toNat]!.toNat]! = -1 := by
      have := of_decide_eq_false (Bool.eq_false_iff.mpr hh); exact Classical.not_not.mp this
    simp only [nxt0, HD, PS, hvI, get, Int.toNat_natCast]
    refine ⟨?_, by simp⟩
    simpa [heavyL, hh, lightsOf] using posIn_start hPI
  case inv6 =>
    rename_i s0 h0 n0 t1 par0 t2 dep0 t3 sz0 t4 hv0 t5 hd0 t6 pos0 t7 ord0 bfs0 bfs1 par1 r Pf sa Df sb Bf s1 hdone rs Sz Hv hd1 ps1 s2 hsz rp HDF PSF s3 hpos
    exact ⇓⟨xs, ord⟩ c => ⌜ord.size = g.size ∧ (∀ v < xs.prefix.length, ord[(rp.2[v]!).toNat]! = v) ∧
      c = s3 + xs.prefix.length⌝
  case vc24.post.success.post.success.post.success.pre =>
    rename_i s0 h0 n0 t1 par0 t2 dep0 t3 sz0 t4 hv0 t5 hd0 t6 pos0 t7 ord0 bfs0 bfs1 par1 r Pf sa Df sb Bf s1 hdone rs Sz Hv hd1 ps1 s2 hsz rp HDF PSF s3 hpos
    exact ⟨by simp [ord0, t7, replicate, size], fun v hv => by simp at hv, by simp⟩
  case vc23.step =>
    rename_i s0 h0 n0 t1 par0 t2 dep0 t3 sz0 t4 hv0 t5 hd0 t6 pos0 t7 ord0 bfs0 bfs1 par1 r Pf sa Df sb Bf s1 hdone rs Sz Hv hd1 ps1 s2 hsz rp HDF PSF s3 hpos pref cur suff hr ord s4 hinv ord2
    simp only [Pf, sa, Df, sb, Bf] at hdone
    obtain ⟨hD, -, -, -⟩ := hdone
    obtain ⟨hTn, O', hPD⟩ := bfs_order hT hD
    have hn1 : 1 ≤ g.size := by have := hT.rooted.root_lt; omega
    simp only [n0, size] at hsz
    obtain ⟨hSI, -, -⟩ := hsz
    obtain ⟨hS, hH⟩ := size_facts hT.rooted O' hn1 hSI
    have hP : ∀ w < g.size, r.1[w]! = p w := fun w hw => (hPD w hw).1
    have hO := childOrder hT hP hH
    simp only [n0, size, range_length] at hpos
    obtain ⟨hPI, -⟩ := hpos
    simp only [show ((g.size : Int) - 0).toNat = g.size by omega] at hPI
    obtain ⟨pnn, prel, plt, pinj, ponto, psub⟩ := pos_final hT.rooted O' hO hPI
    have hcur := range_cursor hr
    have hlen := range_prefix_length hr
    simp only [n0, size] at hcur hlen
    simp only at hinv ⊢
    obtain ⟨h1, h2, h3⟩ := hinv
    have hk : cur.toNat < g.size := by omega
    simp only [ord2, PSF, get]
    have hpk := plt cur.toNat hk
    refine ⟨by simp [set, h1], fun v hv => ?_, by simp; omega⟩
    simp only [List.length_append, List.length_singleton] at hv
    rw [getElemBang_set _ _ _ _ (by rw [h1]; omega)]
    by_cases hvk : v = pref.length
    · have hck : cur.toNat = v := by omega
      rw [hck, if_pos rfl]; omega
    · rw [if_neg (fun e => hvk (by have := pinj v (by omega) cur.toNat hk e; omega))]
      exact h2 v (by omega)
  case vc25.post.success.post.success.post.success.post.success =>
    rename_i s0 h0 n0 t1 par0 t2 dep0 t3 sz0 t4 hv0 t5 hd0 t6 pos0 t7 ord0 bfs0 bfs1 par1 r Pf sa Df sb Bf s1 hdone rs Sz Hv hd1 ps1 s2 hsz rp HDF PSF s3 hpos ro s4 hord
    simp only [Pf, sa, Df, sb, Bf] at hdone
    obtain ⟨hD, -, hT1, hc1⟩ := hdone
    obtain ⟨hTn, O', hPD⟩ := bfs_order hT hD
    have hn1 : 1 ≤ g.size := by have := hT.rooted.root_lt; omega
    simp only [n0, size] at hsz
    obtain ⟨hSI, -, hc2⟩ := hsz
    obtain ⟨hS, hH⟩ := size_facts hT.rooted O' hn1 hSI
    have hP : ∀ w < g.size, r.1[w]! = p w := fun w hw => (hPD w hw).1
    have hO := childOrder hT hP hH
    simp only [n0, size, range_length] at hpos
    obtain ⟨hPI, hc3⟩ := hpos
    simp only [show ((g.size : Int) - 0).toNat = g.size by omega] at hPI hc3
    obtain ⟨pnn, prel, plt, pinj, ponto, psub⟩ := pos_final hT.rooted O' hO hPI
    simp only [n0, size, range_length, show ((g.size : Int) - 0).toNat = g.size by omega] at hord
    obtain ⟨ho1, ho2, hc4⟩ := hord
    have hl : (rangeDown 1 ((g.size : Int) - 1)).length = g.size - 1 := by simp [rangeDown]
    rw [hl] at hc2
    rw [hTn, degs_perm O'] at hc1
    rw [degs_perm O'] at hc3
    refine ⟨⟨by simp [n0, size], fun v hv => (hPD v hv).1, fun v hv => (hPD v hv).2, hS, hH, hPI.rootHD,
      fun c hc hcr => (prel c hc hcr).2, pnn, plt, pinj, psub, fun v hv hne => ?_, ho1, fun v hv => ho2 v hv⟩,
      by omega⟩
    have hne' : rs.2[v]! ≠ -1 := hne
    show rp.2[rs.2[v]!.toNat]!.toNat = rp.2[v]!.toNat + 1
    rcases hH v hv with ⟨h1, -⟩ | ⟨h0, hk, -⟩
    · exact absurd h1 hne'
    · obtain ⟨hcn, hcr, hcp⟩ := mem_kids.mp hk
      have hrel := (prel _ hcn hcr).1
      rw [hcp] at hrel
      have : offL (sz g.size p) (ordO g r.1 rs.2 v) rs.2[v]!.toNat = 0 := by
        rw [ordO_eq]; simp [heavyL, hne', offL]
      omega
  all_goals simp

/-- `a` is the lowest common ancestor of `u` and `v`. -/
def IsLca (p : Nat → Nat) (u v a : Nat) : Prop :=
  Desc p a u ∧ Desc p a v ∧ ∀ b, Desc p b u → Desc p b v → Desc p b a

theorem pow_le_log2 {k m : Nat} (h : 2 ^ k ≤ m) : k ≤ Nat.log2 m :=
  (Nat.le_log2 (by have := Nat.one_le_two_pow (n := k); omega)).mpr h

theorem head_get (T : Rooted n root p d) (V : Valid n root p d h) {x : Int} (h0 : 0 ≤ x) (hx : x < n) :
    get h.head_ x = ((hd h x.toNat : Nat) : Int) := by
  have := (head_basic T V x.toNat (by omega)).1
  simp only [get, hd]; omega

theorem depth_get (V : Valid n root p d h) {m : Nat} (hm : m < n) : get h.depth_ (m : Int) = d m := by
  simp only [get, Int.toNat_natCast]; exact V.dep m hm

theorem parent_get (V : Valid n root p d h) {m : Nat} (hm : m < n) : get h.parent_ (m : Int) = p m := by
  simp only [get, Int.toNat_natCast]; exact V.par m hm

/-- A jump from `x` to the parent of its head: the subtree more than doubles. -/
theorem jump_double (T : Rooted n root p d) (V : Valid n root p d h) {x : Nat} (hx : x < n) (hr : hd h x ≠ root) :
    2 * sz n p x < sz n p (p (hd h x)) := by
  obtain ⟨-, hxn, hdx, -, hhead⟩ := head_basic T V x hx
  have hl : ¬ IsHeavy h root p (hd h x) := by rcases hhead with e | e; exact absurd e hr; exact e
  have := light_double T V hxn hr hl
  -- `x` is in the subtree of its head
  have hsub : sz n p x ≤ sz n p (hd h x) := by
    unfold sz
    apply List.countP_mono_left
    intro w _ hw
    simp only [decide_eq_true_eq] at hw ⊢
    exact desc_trans hdx hw
  omega

theorem sz_le (x : Nat) : sz n p x ≤ n := by
  unfold sz; exact le_trans (List.countP_le_length) (by simp)

theorem sz_pos (T : Rooted n root p d) {x : Nat} (hx : x < n) : 1 ≤ sz n p x := by
  have := sz_succ T hx; omega

/-- The depth is below `n`: the ancestors of `x` are `d x + 1` distinct vertices. -/
theorem depth_lt (T : Rooted n root p d) {x : Nat} (hx : x < n) : d x < n := by
  classical
  have hinj : Set.InjOn (fun k => anc p k x) (Finset.range (d x + 1) : Set Nat) := by
    intro a ha b hb e
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    have h1 := d_iterate T hx a (by omega)
    have h2 := d_iterate T hx b (by omega)
    simp only at e
    rw [e] at h1; omega
  have hsub : (Finset.range (d x + 1)).image (fun k => anc p k x) ⊆ Finset.range n := by
    intro y hy
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_range.mpr (iterate_lt T k hx)
  have := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj] at this
  simp at this; omega

theorem lca_spec (T : Rooted n root p d) (V : Valid n root p d h) (hn : n < 2 ^ 30) (u v : Nat) (hu : u < n) (hv : v < n)
    (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.HLD.lca h u v
    ⦃⇓ r c => ⌜0 ≤ r ∧ IsLca p u v r.toNat ∧ c ≤ t0 + 2 + 2 * Nat.log2 n⌝⦄ := by
  mvcgen [cp.HLD.lca]
  case vc1.inv =>
    exact ⟨fun st c => ⌜0 ≤ st.1 ∧ st.1 < n ∧ 0 ≤ st.2 ∧ st.2 < n ∧
        (∀ b, (Desc p b st.1.toNat ∧ Desc p b st.2.toNat) ↔ (Desc p b u ∧ Desc p b v)) ∧
        ∃ ju jv, 2 ^ ju ≤ sz n p st.1.toNat ∧ 2 ^ jv ≤ sz n p st.2.toNat ∧ c = t0 + 1 + ju + jv⌝,
      fun st c => ⌜0 ≤ st.1 ∧ st.1 < n ∧ 0 ≤ st.2 ∧ st.2 < n ∧ hd h st.1.toNat = hd h st.2.toNat ∧
        (∀ b, (Desc p b st.1.toNat ∧ Desc p b st.2.toNat) ↔ (Desc p b u ∧ Desc p b v)) ∧
        ∃ ju jv, 2 ^ ju ≤ sz n p st.1.toNat ∧ 2 ^ jv ≤ sz n p st.2.toNat ∧ c = t0 + 2 + ju + jv⌝,
      fun st => d st.1.toNat + d st.2.toNat⟩
  case vc3.step.isFalse.isTrue =>
    rename_i s0 h0 par dep hdA u1 v1 b uu vv s1 hcont hne hlt vnew
    simp only [uu, vv, par, dep, hdA] at hcont hne hlt ⊢
    obtain ⟨hu0, hun, hv0, hvn, hcom, ju, jv, hju, hjv, hc⟩ := hcont
    have hne' : ¬ (!decide (get h.head_ b.1 ≠ get h.head_ b.2)) = true := hne
    simp only [Bool.not_eq_true', Bool.not_eq_false', decide_eq_true_eq] at hne'
    rw [head_get T V hu0 hun, head_get T V hv0 hvn] at hne' hlt
    have hne'' : hd h b.1.toNat ≠ hd h b.2.toNat := by intro e; apply hne'; rw [e]; simp
    obtain ⟨-, hhu, -, -, -⟩ := head_basic T V b.1.toNat (by omega)
    obtain ⟨-, hhv, -, -, -⟩ := head_basic T V b.2.toNat (by omega)
    rw [depth_get V hhu, depth_get V hhv] at hlt
    simp only [decide_eq_true_eq] at hlt
    obtain ⟨hr, -, hstep⟩ := lca_step T V (u := b.2.toNat) (v := b.1.toNat) (by omega) (by omega) (Ne.symm hne'') (by omega)
    have hpn := T.p_lt _ hhv
    simp only [vnew, par, hdA, vv, uu]
    rw [head_get T V hv0 hvn, parent_get V hhv]
    refine ⟨⟨hu0, hun, by omega, by omega, fun c => ?_, ju, jv + 1, hju, ?_, by omega⟩, ?_⟩
    · rw [Int.toNat_natCast, and_comm (a := Desc p c b.1.toNat), ← hstep c, and_comm]; exact hcom c
    · rw [Int.toNat_natCast, pow_succ]; have := jump_double T V (x := b.2.toNat) (by omega) hr; omega
    · rw [Int.toNat_natCast]
      have := T.d_succ _ hhv hr
      have := (desc_depth T (by omega : b.2.toNat < n) (head_basic T V b.2.toNat (by omega)).2.2.1).1
      omega
  case vc4.step.isFalse.isFalse =>
    rename_i s0 h0 par dep hdA u1 v1 b uu vv s1 hcont hne hlt unew
    simp only [uu, vv, par, dep, hdA] at hcont hne hlt ⊢
    obtain ⟨hu0, hun, hv0, hvn, hcom, ju, jv, hju, hjv, hc⟩ := hcont
    have hne' : ¬ (!decide (get h.head_ b.1 ≠ get h.head_ b.2)) = true := hne
    simp only [Bool.not_eq_true', Bool.not_eq_false', decide_eq_true_eq] at hne'
    rw [head_get T V hu0 hun, head_get T V hv0 hvn] at hne' hlt
    have hne'' : hd h b.1.toNat ≠ hd h b.2.toNat := by intro e; apply hne'; rw [e]; simp
    obtain ⟨-, hhu, -, -, -⟩ := head_basic T V b.1.toNat (by omega)
    obtain ⟨-, hhv, -, -, -⟩ := head_basic T V b.2.toNat (by omega)
    rw [depth_get V hhu, depth_get V hhv] at hlt
    simp only [decide_eq_true_eq, not_lt] at hlt
    obtain ⟨hr, -, hstep⟩ := lca_step T V (u := b.1.toNat) (v := b.2.toNat) (by omega) (by omega) hne'' (by omega)
    simp only [unew, par, hdA, vv, uu]
    rw [head_get T V hu0 hun, parent_get V hhu]
    have hpn := T.p_lt _ hhu
    refine ⟨⟨by omega, by omega, hv0, hvn, fun c => ?_, ju + 1, jv, ?_, hjv, by omega⟩, ?_⟩
    · rw [← hcom c, Int.toNat_natCast, hstep c]
    · rw [Int.toNat_natCast, pow_succ]; have := jump_double T V (x := b.1.toNat) (by omega) hr; omega
    · rw [Int.toNat_natCast]
      have := T.d_succ _ hhu hr
      have := (desc_depth T (by omega : b.1.toNat < n) (head_basic T V b.1.toNat (by omega)).2.2.1).1
      omega
  case vc2.step.isTrue =>
    rename_i s0 h0 par dep hdA u1 v1 b uu vv s1 hcont hbrk
    simp only [uu, vv, hdA] at hcont hbrk ⊢
    obtain ⟨hu0, hun, hv0, hvn, hcom, ju, jv, hju, hjv, hc⟩ := hcont
    simp only [Bool.not_eq_true', Bool.not_eq_false', decide_eq_true_eq, ne_eq, Bool.not_eq_eq_eq_not,
      Bool.not_true, decide_eq_false_iff_not, not_not] at hbrk
    rw [head_get T V hu0 hun, head_get T V hv0 hvn] at hbrk
    exact ⟨hu0, hun, hv0, hvn, by exact_mod_cast hbrk, hcom, ju, jv, hju, hjv, by omega⟩
  case vc5.pre =>
    rename_i s0 h0 par dep hdA u1 v1
    simp only [u1, v1, Int.toNat_natCast]
    refine ⟨⟨by omega, by omega, by omega, by omega, fun b => by simp, 0, 0, ?_, ?_, by simp; omega⟩, ?_⟩
    · simpa using sz_pos T hu
    · simpa using sz_pos T hv
    · have h1 := depth_lt T hu
      have h2 := depth_lt T hv
      simp only [fuel, Int.toNat_natCast]
      omega
  case vc6.post.success =>
    rename_i s0 h0 par dep hdA u1 v1 r uu vv s1 hdone
    simp only [uu, vv, dep] at hdone ⊢
    obtain ⟨hu0, hun, hv0, hvn, hhead, hcom, ju, jv, hju, hjv, hc⟩ := hdone
    have h1 := pow_le_log2 (le_trans hju (sz_le (n := n) (p := p) _))
    have h2 := pow_le_log2 (le_trans hjv (sz_le (n := n) (p := p) _))
    have hun' : r.1.toNat < n := by omega
    have hvn' : r.2.toNat < n := by omega
    rw [show get h.depth_ r.1 = d r.1.toNat by rw [show r.1 = ((r.1.toNat : Nat) : Int) by omega]; exact depth_get V hun',
      show get h.depth_ r.2 = d r.2.toNat by rw [show r.2 = ((r.2.toNat : Nat) : Int) by omega]; exact depth_get V hvn']
    have hlca : ∀ w, (w = r.1.toNat ∨ w = r.2.toNat) → Desc p w r.1.toNat → Desc p w r.2.toNat → IsLca p u v w := by
      intro w hw h1 h2
      refine ⟨((hcom w).mp ⟨h1, h2⟩).1, ((hcom w).mp ⟨h1, h2⟩).2, fun b hb1 hb2 => ?_⟩
      obtain ⟨c1, c2⟩ := (hcom b).mpr ⟨hb1, hb2⟩
      rcases hw with rfl | rfl
      · exact c1
      · exact c2
    split
    · rename_i hlt
      simp only [decide_eq_true_eq, Nat.cast_lt] at hlt
      refine ⟨hu0, hlca _ (Or.inl rfl) (desc_refl _) (same_head T V hun' hvn' hhead (by omega)), by omega⟩
    · rename_i hlt
      simp only [decide_eq_true_eq, Nat.cast_lt, not_lt] at hlt
      refine ⟨hv0, hlca _ (Or.inr rfl) (same_head T V hvn' hun' hhead.symm (by omega)) (desc_refl _), by omega⟩
  all_goals simp

/-- `w` is on the path between `u` and `v`. -/
def OnPath (p : Nat → Nat) (u v w : Nat) : Prop :=
  ∃ a, IsLca p u v a ∧ Desc p a w ∧ (Desc p w u ∨ Desc p w v)

/-- The position of `w` lies in one of the ranges `[l, r)`. -/
def Covered (h : cp.HLD) (R : List (Int × Int)) (w : Nat) : Prop := ∃ q ∈ R, q.1 ≤ h.pos_[w]! ∧ h.pos_[w]! < q.2

theorem isLca_symm {u v a : Nat} : IsLca p u v a ↔ IsLca p v u a :=
  ⟨fun ⟨h1, h2, h3⟩ => ⟨h2, h1, fun b x y => h3 b y x⟩, fun ⟨h1, h2, h3⟩ => ⟨h2, h1, fun b x y => h3 b y x⟩⟩

theorem onPath_symm {u v w : Nat} : OnPath p u v w ↔ OnPath p v u w := by
  unfold OnPath
  constructor <;> rintro ⟨a, ha, h1, h2⟩ <;> exact ⟨a, isLca_symm.mp ha, h1, h2.symm⟩

/-- Every two vertices have a lowest common ancestor. -/
theorem lca_exists (T : Rooted n root p d) {u v : Nat} (hu : u < n) (hv : v < n) : ∃ a, IsLca p u v a := by
  classical
  have hex : ∃ k, Desc p (anc p k u) v := ⟨d u, by rw [iterate_depth T hu]; exact desc_root T hv⟩
  let k := Nat.find hex
  refine ⟨anc p k u, ⟨k, rfl⟩, Nat.find_spec hex, fun b hbu hbv => ?_⟩
  obtain ⟨j, hj⟩ := hbu
  have hkj : k ≤ j := Nat.find_min' hex (by rw [hj]; exact hbv)
  exact ⟨j - k, by rw [← anc_add, show j - k + k = j by omega, hj]⟩

theorem isLca_congr {u v u' v' : Nat} (h : ∀ b, (Desc p b u ∧ Desc p b v) ↔ (Desc p b u' ∧ Desc p b v')) (a : Nat) :
    IsLca p u v a ↔ IsLca p u' v' a := by
  unfold IsLca
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨((h a).mp ⟨h1, h2⟩).1, ((h a).mp ⟨h1, h2⟩).2, fun b x y => h3 b ((h b).mpr ⟨x, y⟩).1 ((h b).mpr ⟨x, y⟩).2⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨((h a).mpr ⟨h1, h2⟩).1, ((h a).mpr ⟨h1, h2⟩).2, fun b x y => h3 b ((h b).mp ⟨x, y⟩).1 ((h b).mp ⟨x, y⟩).2⟩

/-- One jump of `u`: the path splits into the chain from the head of `u` to `u` and the path from `p (hd u)`. -/
theorem onPath_step (T : Rooted n root p d) (V : Valid n root p d h) {u v : Nat} (hu : u < n) (hv : v < n)
    (hne : hd h u ≠ hd h v) (hle : d (hd h v) ≤ d (hd h u)) (w : Nat) (hw : w < n) :
    OnPath p u v w ↔ OnPath p (p (hd h u)) v w ∨ (Desc p (hd h u) w ∧ Desc p w u) := by
  obtain ⟨hr, -, hstep⟩ := lca_step T V hu hv hne hle
  obtain ⟨-, hun, hdu, -, -⟩ := head_basic T V u hu
  have hcong := isLca_congr hstep
  have hpu : Desc p (p (hd h u)) u := desc_trans ⟨1, rfl⟩ hdu
  constructor
  · rintro ⟨a, ha, haw, hwu | hwv⟩
    · rcases le_or_gt (d (hd h u)) (d w) with hdw | hdw
      · exact Or.inr ⟨anc_comparable T hu hdu hwu hdw, hwu⟩
      · have hwh := anc_comparable T hu hwu hdu (by omega)
        exact Or.inl ⟨a, (hcong a).mp ha, haw, Or.inl (desc_parent_of_ne T hun hwh (by intro e; subst e; omega))⟩
    · exact Or.inl ⟨a, (hcong a).mp ha, haw, Or.inr hwv⟩
  · rintro (⟨a, ha, haw, hwu | hwv⟩ | ⟨h1, h2⟩)
    · exact ⟨a, (hcong a).mpr ha, haw, Or.inl (desc_trans hwu hpu)⟩
    · exact ⟨a, (hcong a).mpr ha, haw, Or.inr hwv⟩
    · obtain ⟨a, ha⟩ := lca_exists T hu hv
      have hap : Desc p a (p (hd h u)) := ((hstep a).mp ⟨ha.1, ha.2.1⟩).1
      exact ⟨a, ha, desc_trans (desc_trans hap ⟨1, rfl⟩) h1, Or.inl h2⟩

/-- On one chain with `u` above `v`: the path is the chain segment from `u` to `v`. -/
theorem onPath_chain (T : Rooted n root p d) (V : Valid n root p d h) {u v : Nat} (hu : u < n) (hv : v < n)
    (he : hd h u = hd h v) (hle : d u ≤ d v) (w : Nat) (hw : w < n) :
    OnPath p u v w ↔ (h.pos_[u]!.toNat ≤ h.pos_[w]!.toNat ∧ h.pos_[w]!.toNat ≤ h.pos_[v]!.toNat) := by
  have huv := same_head T V hu hv he hle
  have hlca : IsLca p u v u := ⟨desc_refl _, huv, fun b h1 _ => h1⟩
  obtain ⟨-, -, hdu, -, -⟩ := head_basic T V u hu
  have ht : d (hd h v) ≤ d u := by rw [← he]; exact (desc_depth T hu hdu).1
  rw [← seg_iff T V hv huv ht w hw]
  constructor
  · rintro ⟨a, ha, haw, hwu | hwv⟩
    · have hau : a = u := by
        have := ha.2.2 u (desc_refl _) huv
        have h1 := (desc_depth T (desc_lt T hu ha.1) this).1
        have h2 := (desc_depth T hu ha.1).1
        exact desc_unique T hu ha.1 (desc_refl _) (by omega)
      subst hau
      have : w = a := by
        have h1 := (desc_depth T hw haw).1; have h2 := (desc_depth T hu hwu).1
        exact (desc_unique T hu hwu (desc_refl _) (by omega)).trans rfl
      subst this; exact ⟨desc_refl _, huv⟩
    · have hau : a = u := by
        have := ha.2.2 u (desc_refl _) huv
        exact desc_unique T hu ha.1 (desc_refl _) (by
          have h1 := (desc_depth T (desc_lt T hu ha.1) this).1; have h2 := (desc_depth T hu ha.1).1; omega)
      subst hau; exact ⟨haw, hwv⟩
  · rintro ⟨h1, h2⟩
    exact ⟨u, hlca, h1, Or.inr h2⟩

theorem covered_push (h : cp.HLD) (R : List (Int × Int)) (q : Int × Int) (w : Nat) :
    Covered h (R ++ [q]) w ↔ Covered h R w ∨ (q.1 ≤ h.pos_[w]! ∧ h.pos_[w]! < q.2) := by
  unfold Covered; simp [List.mem_append, or_and_right, exists_or]

theorem path_spec (T : Rooted n root p d) (V : Valid n root p d h) (hn : n < 2 ^ 30) (u v : Nat) (hu : u < n)
    (hv : v < n) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.HLD.path h u v
    ⦃⇓ r c => ⌜(∀ w < n, OnPath p u v w ↔ Covered h r.toList w) ∧ r.size ≤ 2 * Nat.log2 n + 1 ∧
      c ≤ t0 + 4 + 6 * Nat.log2 n⌝⦄ := by
  mvcgen [cp.HLD.path]
  case vc1.inv =>
    exact ⟨fun st c => ⌜0 ≤ st.1 ∧ st.1 < n ∧ 0 ≤ st.2.1 ∧ st.2.1 < n ∧
        (∀ w < n, OnPath p u v w ↔ (OnPath p st.1.toNat st.2.1.toNat w ∨ Covered h st.2.2.toList w)) ∧
        ∃ ju jv, 2 ^ ju ≤ sz n p st.1.toNat ∧ 2 ^ jv ≤ sz n p st.2.1.toNat ∧ st.2.2.size = ju + jv ∧
          c = t0 + 1 + 2 * (ju + jv)⌝,
      fun st c => ⌜0 ≤ st.1 ∧ st.1 < n ∧ 0 ≤ st.2.1 ∧ st.2.1 < n ∧ hd h st.1.toNat = hd h st.2.1.toNat ∧
        (∀ w < n, OnPath p u v w ↔ (OnPath p st.1.toNat st.2.1.toNat w ∨ Covered h st.2.2.toList w)) ∧
        ∃ ju jv, 2 ^ ju ≤ sz n p st.1.toNat ∧ 2 ^ jv ≤ sz n p st.2.1.toNat ∧ st.2.2.size = ju + jv ∧
          c = t0 + 2 + 2 * (ju + jv)⌝,
      fun st => d st.1.toNat + d st.2.1.toNat⟩
  case vc3.step.isFalse.isTrue =>
    rename_i s0 h0 par dep hdA psA u1 v1 r1 b uu ss vv rr s1 hcont hne hlt res2 vnew
    simp only [uu, ss, vv, rr, par, dep, hdA, psA] at hcont hne hlt ⊢
    obtain ⟨hu0, hun, hv0, hvn, hcov, ju, jv, hju, hjv, hsz, hc⟩ := hcont
    have hne' : ¬ (!decide (get h.head_ b.1 ≠ get h.head_ b.2.1)) = true := hne
    rw [head_get T V hu0 hun, head_get T V hv0 hvn] at hne' hlt
    have hne'' : hd h b.1.toNat ≠ hd h b.2.1.toNat := by intro e; apply hne'; rw [e]; simp
    obtain ⟨-, hhu, -, -, -⟩ := head_basic T V b.1.toNat (by omega)
    obtain ⟨-, hhv, -, -, -⟩ := head_basic T V b.2.1.toNat (by omega)
    rw [depth_get V hhu, depth_get V hhv] at hlt
    have hposnn := V.posNN
    simp only [decide_eq_true_eq, Nat.cast_lt] at hlt
    obtain ⟨hr, -, -⟩ := lca_step T V (u := b.2.1.toNat) (v := b.1.toNat) (by omega) (by omega) (Ne.symm hne'') (by omega)
    have hpn := T.p_lt _ hhv
    simp only [res2, vnew, psA, par, hdA, vv, rr, ss, uu]
    rw [head_get T V hv0 hvn, parent_get V hhv]
    simp only [get, Int.toNat_natCast]
    refine ⟨⟨hu0, hun, by omega, by omega, fun w hw => ?_, ju, jv + 1, hju, ?_, by simp; omega, by omega⟩, ?_⟩
    · rw [hcov w hw, Array.toList_push, covered_push, onPath_symm,
        onPath_step T V (u := b.2.1.toNat) (v := b.1.toNat) (by omega) (by omega) (Ne.symm hne'') (by omega) w hw,
        seg_iff T V (by omega) (head_basic T V _ (by omega)).2.2.1 (le_refl _) w hw, onPath_symm]
      have := hposnn w hw; have := hposnn _ hhv; have := hposnn b.2.1.toNat (by omega)
      simp only
      constructor
      · rintro ((h1 | ⟨h1, h2⟩) | h3)
        · exact Or.inl h1
        · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
        · exact Or.inr (Or.inl h3)
      · rintro (h1 | h3 | ⟨h1, h2⟩)
        · exact Or.inl (Or.inl h1)
        · exact Or.inr h3
        · exact Or.inl (Or.inr ⟨by omega, by omega⟩)
    · rw [pow_succ]; have := jump_double T V (x := b.2.1.toNat) (by omega) hr; omega
    · have := T.d_succ _ hhv hr
      have := (desc_depth T (by omega : b.2.1.toNat < n) (head_basic T V b.2.1.toNat (by omega)).2.2.1).1
      omega
  case vc4.step.isFalse.isFalse =>
    rename_i s0 h0 par dep hdA psA u1 v1 r1 b uu ss vv rr s1 hcont hne hlt res2 unew
    simp only [uu, ss, vv, rr, par, dep, hdA, psA] at hcont hne hlt ⊢
    obtain ⟨hu0, hun, hv0, hvn, hcov, ju, jv, hju, hjv, hsz, hc⟩ := hcont
    have hne' : ¬ (!decide (get h.head_ b.1 ≠ get h.head_ b.2.1)) = true := hne
    rw [head_get T V hu0 hun, head_get T V hv0 hvn] at hne' hlt
    have hne'' : hd h b.1.toNat ≠ hd h b.2.1.toNat := by intro e; apply hne'; rw [e]; simp
    obtain ⟨-, hhu, -, -, -⟩ := head_basic T V b.1.toNat (by omega)
    obtain ⟨-, hhv, -, -, -⟩ := head_basic T V b.2.1.toNat (by omega)
    rw [depth_get V hhu, depth_get V hhv] at hlt
    have hposnn := V.posNN
    simp only [decide_eq_true_eq, Nat.cast_lt, not_lt] at hlt
    obtain ⟨hr, -, -⟩ := lca_step T V (u := b.1.toNat) (v := b.2.1.toNat) (by omega) (by omega) hne'' (by omega)
    have hpn := T.p_lt _ hhu
    simp only [res2, unew, psA, par, hdA, uu, rr, ss, vv]
    rw [head_get T V hu0 hun, parent_get V hhu]
    simp only [get, Int.toNat_natCast]
    refine ⟨⟨by omega, by omega, hv0, hvn, fun w hw => ?_, ju + 1, jv, ?_, hjv, by simp; omega, by omega⟩, ?_⟩
    · rw [hcov w hw, Array.toList_push, covered_push,
        onPath_step T V (u := b.1.toNat) (v := b.2.1.toNat) (by omega) (by omega) hne'' (by omega) w hw,
        seg_iff T V (by omega) (head_basic T V _ (by omega)).2.2.1 (le_refl _) w hw]
      have := hposnn w hw; have := hposnn _ hhu; have := hposnn b.1.toNat (by omega)
      simp only
      constructor
      · rintro ((h1 | ⟨h1, h2⟩) | h3)
        · exact Or.inl h1
        · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
        · exact Or.inr (Or.inl h3)
      · rintro (h1 | h3 | ⟨h1, h2⟩)
        · exact Or.inl (Or.inl h1)
        · exact Or.inr h3
        · exact Or.inl (Or.inr ⟨by omega, by omega⟩)
    · rw [pow_succ]; have := jump_double T V (x := b.1.toNat) (by omega) hr; omega
    · have := T.d_succ _ hhu hr
      have := (desc_depth T (by omega : b.1.toNat < n) (head_basic T V b.1.toNat (by omega)).2.2.1).1
      omega
  case vc2.step.isTrue =>
    rename_i s0 h0 par dep hdA psA u1 v1 r1 b uu ss vv rr s1 hcont hbrk
    simp only [uu, ss, vv, rr, hdA] at hcont hbrk ⊢
    obtain ⟨hu0, hun, hv0, hvn, hcov, ju, jv, hju, hjv, hsz, hc⟩ := hcont
    simp only [Bool.not_eq_true', Bool.not_eq_false', decide_eq_true_eq, ne_eq, Bool.not_eq_eq_eq_not,
      Bool.not_true, decide_eq_false_iff_not, not_not] at hbrk
    rw [head_get T V hu0 hun, head_get T V hv0 hvn] at hbrk
    exact ⟨hu0, hun, hv0, hvn, by exact_mod_cast hbrk, hcov, ju, jv, hju, hjv, hsz, by omega⟩
  case vc5.pre =>
    rename_i s0 h0 par dep hdA psA u1 v1 r1
    simp only [u1, v1, r1, Int.toNat_natCast]
    refine ⟨⟨by omega, by omega, by omega, by omega, fun w _ => by simp [Covered], 0, 0, ?_, ?_, by simp, by simp; omega⟩, ?_⟩
    · simpa using sz_pos T hu
    · simpa using sz_pos T hv
    · have := depth_lt T hu; have := depth_lt T hv
      simp only [fuel, Int.toNat_natCast]; omega
  case vc6.post.success.isTrue =>
    rename_i s0 h0 par dep hdA psA u1 v1 r1 r uu ss vv rr jp hcmp s1 hdone res2
    simp only [uu, ss, vv, rr, psA, res2] at hdone hcmp ⊢
    obtain ⟨hu0, hun, hv0, hvn, hhead, hcov, ju, jv, hju, hjv, hsz, hc⟩ := hdone
    have h1 := pow_le_log2 (le_trans hju (sz_le (n := n) (p := p) _))
    have h2 := pow_le_log2 (le_trans hjv (sz_le (n := n) (p := p) _))
    have hun' : r.1.toNat < n := by omega
    have hvn' : r.2.1.toNat < n := by omega
    have hposnn := V.posNN
    have pu := hposnn _ hun'; have pv := hposnn _ hvn'
    have eu : get h.pos_ r.1 = h.pos_[r.1.toNat]! := rfl
    have ev : get h.pos_ r.2.1 = h.pos_[r.2.1.toNat]! := rfl
    rw [eu, ev] at hcmp ⊢
    simp only [decide_eq_true_eq] at hcmp
    have hle : d r.1.toNat ≤ d r.2.1.toNat := by
      by_contra hlt
      have hvu := same_head T V hvn' hun' hhead.symm (by omega)
      obtain ⟨-, -, hdv, -, -⟩ := head_basic T V r.2.1.toNat hvn'
      obtain ⟨-, e⟩ := chain T V r.1.toNat hun' r.2.1.toNat hvu (by
        rw [hhead]; exact (desc_depth T hvn' hdv).1)
      omega
    refine ⟨fun w hw => ?_, by simp; omega, by simp; omega⟩
    rw [hcov w hw, onPath_chain T V hun' hvn' hhead hle w hw, Array.toList_push, covered_push]
    have := hposnn w hw
    simp only
    constructor
    · rintro (⟨a1, a2⟩ | h3)
      · exact Or.inr ⟨by omega, by omega⟩
      · exact Or.inl h3
    · rintro (h3 | ⟨a1, a2⟩)
      · exact Or.inr h3
      · exact Or.inl ⟨by omega, by omega⟩
  case vc7.post.success.isFalse =>
    rename_i s0 h0 par dep hdA psA u1 v1 r1 r uu ss vv rr jp hcmp s1 hdone res2
    simp only [uu, ss, vv, rr, psA, res2] at hdone hcmp ⊢
    obtain ⟨hu0, hun, hv0, hvn, hhead, hcov, ju, jv, hju, hjv, hsz, hc⟩ := hdone
    have h1 := pow_le_log2 (le_trans hju (sz_le (n := n) (p := p) _))
    have h2 := pow_le_log2 (le_trans hjv (sz_le (n := n) (p := p) _))
    have hun' : r.1.toNat < n := by omega
    have hvn' : r.2.1.toNat < n := by omega
    have hposnn := V.posNN
    have pu := hposnn _ hun'; have pv := hposnn _ hvn'
    have eu : get h.pos_ r.1 = h.pos_[r.1.toNat]! := rfl
    have ev : get h.pos_ r.2.1 = h.pos_[r.2.1.toNat]! := rfl
    rw [eu, ev] at hcmp ⊢
    simp only [decide_eq_true_eq] at hcmp
    have hle : d r.2.1.toNat ≤ d r.1.toNat := by
      by_contra hlt
      have huv := same_head T V hun' hvn' hhead (by omega)
      obtain ⟨-, -, hdu, -, -⟩ := head_basic T V r.1.toNat hun'
      obtain ⟨-, e⟩ := chain T V r.2.1.toNat hvn' r.1.toNat huv (by
        rw [← hhead]; exact (desc_depth T hun' hdu).1)
      omega
    refine ⟨fun w hw => ?_, by simp; omega, by simp; omega⟩
    rw [hcov w hw, onPath_symm, onPath_chain T V hvn' hun' hhead.symm hle w hw, Array.toList_push, covered_push]
    have := hposnn w hw
    simp only
    constructor
    · rintro (⟨a1, a2⟩ | h3)
      · exact Or.inr ⟨by omega, by omega⟩
      · exact Or.inl h3
    · rintro (h3 | ⟨a1, a2⟩)
      · exact Or.inr h3
      · exact Or.inl ⟨by omega, by omega⟩
  all_goals simp

/-- `pos(v)`: a position in `0 .. n-1`; distinct vertices get distinct positions. -/
theorem pos_spec (V : Valid n root p d h) (v : Nat) (hv : v < n) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.HLD.pos h v
    ⦃⇓ r c => ⌜r = h.pos_[v]! ∧ 0 ≤ r ∧ r < n ∧ h.order_[r.toNat]! = v ∧ c = t0 + 1⌝⦄ := by
  mvcgen [cp.HLD.pos]
  simp +zetaDelta only [get, Int.toNat_natCast]
  have := V.posNN v hv; have := V.posLt v hv
  exact ⟨trivial, by omega, by omega, V.ord v hv, by omega⟩

/-- `order()`: the vertex at each position (the inverse of `pos`). -/
theorem order_spec (V : Valid n root p d h) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.HLD.order h
    ⦃⇓ r c => ⌜r.size = n ∧ (∀ v < n, r[h.pos_[v]!.toNat]! = v) ∧ c = t0 + 1⌝⦄ := by
  mvcgen [cp.HLD.order]
  exact ⟨V.ordSize, V.ord, by omega⟩

/-- `subtree(v)`: the range `[l, r)` of the positions of the subtree of `v`. -/
theorem subtree_spec (V : Valid n root p d h) (v : Nat) (hv : v < n) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.HLD.subtree h v
    ⦃⇓ r c => ⌜(∀ w < n, Desc p v w ↔ (r.1 ≤ h.pos_[w]! ∧ h.pos_[w]! < r.2)) ∧ c = t0 + 1⌝⦄ := by
  mvcgen [cp.HLD.subtree]
  simp +zetaDelta only [get, Int.toNat_natCast]
  refine ⟨fun w hw => ?_, by omega⟩
  rw [V.posSub v hv w hw, V.size v hv]
  have := V.posNN v hv; have := V.posNN w hw
  omega

end Proofs.Cpp.Hld
