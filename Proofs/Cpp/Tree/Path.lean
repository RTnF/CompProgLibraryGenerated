import Proofs.Cpp.Tree.RootRow
import Proofs.Math.TreePathDfs

/-! # `Tree::path` (library/tree/tree.hpp)

`path(from, to)` searches from `from` with a stack and `path_parent`, stops when `to` is on top and returns the
parents from `to` back to `from`. When `to` is reachable (`path_spec`), the result starts at `to`, ends at `from`,
has distinct vertices and each step goes from a vertex to its parent along an edge out of the parent. On a tree
(`path_tree`) it is the simple walk from `to` to `from`. -/

open Std.Do Proofs.Cpp Proofs.Cpp.Gen Proofs.TreePathDfs Proofs.TreeMetric

namespace Proofs.Cpp.Tree

variable {E : Type} [Inhabited E] [Field "to" E Int]

/-- The heads of the edges out of `v`. -/
def heads (adj : Array (Array E)) (v : Nat) : List Int := (adj[v]!).toList.map (Field.get (member := "to"))

/-- The work of the scans of the popped vertices. -/
def scanQ (adj : Array (Array E)) (pl : List Nat) : Nat := (pl.map fun x => 3 + 2 * (heads adj x).length).sum

theorem scanQ_append (adj : Array (Array E)) (pl : List Nat) (x : Nat) :
    scanQ adj (pl ++ [x]) = scanQ adj pl + (3 + 2 * (heads adj x).length) := by simp [scanQ]

/-- The result of `path`: from `t` to `f`, distinct vertices, each step to the parent along one of its edges. -/
def PathOk (n f t : Nat) (G : Nat → List Int) (L : List Int) : Prop :=
  L.head? = some (t : Int) ∧ L.getLast? = some (f : Int) ∧ (∀ y ∈ L, 0 ≤ y ∧ y < n) ∧ L.Nodup ∧
    List.IsChain (fun a b : Int => 0 ≤ b ∧ b < n ∧ a ∈ G b.toNat) L

theorem nodup_len {n : Nat} {L : List Int} (hnd : L.Nodup) (h : ∀ y ∈ L, 0 ≤ y ∧ y < n) : L.length ≤ n := by
  have hsub : L ⊆ (List.range n).map (fun k : Nat => (k : Int)) := by
    intro x hx
    obtain ⟨h0, h1⟩ := h x hx
    exact List.mem_map.2 ⟨x.toNat, List.mem_range.2 (by omega), by omega⟩
  have := List.Nodup.length_le_of_subset hnd hsub
  simpa using this

/-- The chain from the target on top of the stack. -/
theorem target_chain {n f t : Nat} {G : Nat → List Int} {cl : Nat → List Int} {st : QSt} {pl : List Nat}
    {dg : Nat → Nat} (hf : f < n) (I : QInv n f t G cl st pl dg) {tail : List Int} (hS : st.1 = (t : Int) :: tail) :
    ∃ L, PChain st.2 t L ∧ PathOk n f t G L := by
  have ht : (t : Int) ∈ st.1 := by rw [hS]; exact List.mem_cons_self
  obtain ⟨h0, htn, _⟩ := I.stk _ ht
  have htn' : t < n := by omega
  have hv : st.2[t]! ≠ -1 := (I.disc t htn').2 (Or.inr ht)
  obtain ⟨L, hL, hlast, hall, hnd, hch⟩ := chain_of_inv hf I _ t htn' hv rfl
  obtain ⟨l, rfl⟩ := hL.head
  exact ⟨_, hL, rfl, hlast, fun y hy => ⟨(hall y hy).1, (hall y hy).2.1⟩, hnd, hch⟩

/-- The pop of `q ≠ t`, the scan of its edges, the measure and the work. -/
theorem popQ_step (g : cp.Tree Int E) {n f t : Nat} (hG : ∀ x, x < n → ∀ w ∈ heads g.adj x, 0 ≤ w ∧ w < n)
    {st : QSt} {pl : List Nat} {dg : Nat → Nat} {q : Int} {tail : List Int}
    (I : QInv n f t (heads g.adj) (heads g.adj) st pl dg) (hS : st.1 = q :: tail) (hqt : q ≠ t)
    {r : QSt} (hr : r = ((get g.adj q).toList.map (Field.get (member := "to") (Value := Int))).foldl (relaxQ q) (tail, st.2))
    {t0 c0 c : Nat} (hc0 : c0 ≤ t0 + 2 + n + scanQ g.adj pl)
    (hc : c ≤ c0 + 3 + 2 * ((get g.adj q).toList.map (Field.get (member := "to") (Value := Int))).length) :
    ∃ pl' dg', QInv n f t (heads g.adj) (heads g.adj) r pl' dg' ∧ c ≤ t0 + 2 + n + scanQ g.adj pl' ∧
      muQ r < muQ st := by
  obtain ⟨dg', J, hL, hnode, _⟩ := popQ_inv (dg := dg) hG I hS hqt
  have hrow : (get g.adj q).toList.map (Field.get (member := "to")) = heads g.adj q.toNat := by simp [heads, get_eq]
  rw [hrow] at hr hc
  rw [← hr] at J
  refine ⟨_, dg', J, by rw [scanQ_append]; omega, ?_⟩
  have hq : q ∈ st.1 := by rw [hS]; exact List.mem_cons_self
  have hq0 := (I.stk q hq).1
  have hmu := fold_muQ q hq0 (n := n) (heads g.adj q.toNat) (tail, st.2) I.sz (hG _ hnode)
  rw [← hr] at hmu
  have : muQ (tail, st.2) + 1 = muQ st := by simp only [muQ, hS, List.length_cons]; omega
  omega

theorem path_spec (g : cp.Tree Int E) (n f t : Nat) (hn : g.n_ = n) (hf : f < n) (ht : t < n)
    (hG : ∀ x, x < n → ∀ w ∈ heads g.adj x, 0 ≤ w ∧ w < n)
    (hreach : Reach (fun x y => x < n ∧ (y : Int) ∈ heads g.adj x) f t) (hsmall : 2 * n + 1 < 2 ^ 64)
    (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.Tree.path g f t
    ⦃⇓ r c => ⌜PathOk n f t (heads g.adj) r.toList ∧
      ∃ pl : List Nat, pl.Nodup ∧ (∀ x ∈ pl, x < n) ∧ c ≤ t0 + 8 + 4 * n + scanQ g.adj pl⌝⦄ := by
  mvcgen [cp.Tree.path, Proofs.Cpp.stackPush, Proofs.Cpp.stackTop, Proofs.Cpp.stackPop]
  case vc1.inv =>
    exact ⟨fun b c => ⌜b.1 = none ∧ ∃ pl dg, QInv n f t (heads g.adj) (heads g.adj) (b.2.1, b.2.2) pl dg ∧
              c ≤ t0 + 2 + n + scanQ g.adj pl⌝,
           fun b c => ⌜∃ p, b.1 = some p ∧ PathOk n f t (heads g.adj) p.toList ∧
              ∃ pl : List Nat, pl.Nodup ∧ (∀ x ∈ pl, x < n) ∧ c ≤ t0 + 8 + 4 * n + scanQ g.adj pl⌝,
           fun b => muQ (b.2.1, b.2.2)⟩
  case vc3.inv =>
    rename_i b _ _ _ c0 hcont _ q tail hS _ _
    exact ⟨fun ⟨path, i⟩ c => ⌜∃ L', PChain b.2.2 i L' ∧ PChain b.2.2 t (path.toList ++ L') ∧
              (∀ y ∈ path.toList ++ L', 0 ≤ y ∧ y < n) ∧ (path.toList ++ L').Nodup ∧
              c ≤ c0 + 2 + 2 * path.size⌝,
           fun ⟨path, i⟩ c => ⌜PChain b.2.2 t (path.toList ++ [i]) ∧ get b.2.2 i = i ∧
              (∀ y ∈ path.toList ++ [i], 0 ≤ y ∧ y < n) ∧ (path.toList ++ [i]).Nodup ∧
              c ≤ c0 + 3 + 2 * path.size⌝,
           fun ⟨path, _⟩ => n + 1 - path.size⟩
  case inv1 =>
    rename_i b _ _ _ c0 hcont _ q tail hS _
    exact ⇓⟨xs, st⟩ c => ⌜st = (xs.prefix.map (Field.get (member := "to"))).foldl (relaxQ q) (tail, b.2.2) ∧
      c ≤ c0 + 3 + 2 * xs.prefix.length⌝
  case vc2.step.isTrue =>
    rename_i b _ _ _ c hcont hbrk
    obtain ⟨_, pl, dg, I, _⟩ := hcont
    have hlen := stack_lenQ I
    simp only at hlen
    have hnil : b.2.1 = [] := by
      have h0 : UInt64.ofNat b.2.1.length = 0 := by simpa using hbrk
      have := congrArg UInt64.toNat h0
      simp only [UInt64.toNat_ofNat', UInt64.toNat_zero] at this
      rw [Nat.mod_eq_of_lt (by omega)] at this
      exact List.eq_nil_of_length_eq_zero this
    exact (no_break hf hG I hnil hreach).elim
  case vc13.step.isFalse.h_2 =>
    rename_i _ _ hne hnil
    exfalso; rw [hnil] at hne; simp at hne
  case vc14.pre =>
    have I := initQ (G := heads g.adj) hf ht
    simp +zetaDelta only [hn]
    refine ⟨⟨trivial, [], fun _ => 0, I, ?_⟩, ?_⟩
    · simp [scanQ]; omega
    · have hc := Array.count_le_size (a := (-1 : Int)) (xs := set (replicate (n : Int) (-1)) (f : Int) (f : Int))
      simp only [size_set, replicate, Array.size_replicate, Int.toNat_natCast] at hc
      simp only [muQ, List.length_cons, List.length_nil, replicate, Int.toNat_natCast]
      unfold Cpp.fuel; omega
  case vc4.step.isTrue =>
    rename_i b _ _ c hcont hexit
    obtain ⟨L', hL', hL, hin, hnd, hc⟩ := hcont
    cases hL' with
    | stop _ h => simp +zetaDelta only; exact ⟨hL, h, hin, hnd, by omega⟩
    | step _ _ hne _ => exfalso; simp at hexit; exact hne hexit.symm
  case vc5.step.isFalse =>
    rename_i b _ _ c hcont hexit _ _
    obtain ⟨L', hL', hL, hin, hnd, hc⟩ := hcont
    cases hL' with
    | stop _ h => exfalso; simp at hexit; exact hexit h.symm
    | step _ l hne hl =>
      simp +zetaDelta only
      have hlen := nodup_len hnd hin
      simp only [List.length_append, List.length_cons, Array.length_toList] at hlen
      refine ⟨⟨l, hl, ?_, ?_, ?_, by simp; omega⟩, by simp; omega⟩
      · simpa [Array.toList_push] using hL
      · simpa [Array.toList_push, or_assoc] using hin
      · simpa [Array.toList_push] using hnd
  case vc6.step.isFalse.h_1.isTrue.pre =>
    rename_i b _ _ _ c hcont _ q tail hS hqt _
    obtain ⟨_, pl, dg, I, hc⟩ := hcont
    have hq : q = (t : Int) := by simpa using hqt
    subst hq
    obtain ⟨L, hL, hok⟩ := target_chain hf I hS
    simp +zetaDelta only
    refine ⟨⟨L, hL, by simpa using hL, by simpa using hok.2.2.1, by simpa using hok.2.2.2.1, by simp⟩, ?_⟩
    unfold Cpp.fuel; simp; omega
  case vc8.step.isTrue =>
    rename_i pref cur suff hsplit st _ _ c hinv hcond _
    obtain ⟨heq, hc⟩ := hinv
    refine ⟨?_, by simp only [List.length_append, List.length_singleton] at hc ⊢; omega⟩
    rw [List.map_append, List.foldl_append, ← heq]
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
    unfold relaxQ
    split
    · rfl
    · contradiction
  case vc9.step.isFalse =>
    rename_i pref cur suff hsplit st _ _ c hinv hcond
    obtain ⟨heq, hc⟩ := hinv
    refine ⟨?_, by simp only [List.length_append, List.length_singleton] at hc ⊢; omega⟩
    rw [List.map_append, List.foldl_append, ← heq]
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
    unfold relaxQ
    split
    · contradiction
    · rfl
  case vc10.step.isFalse.h_1.isFalse.pre => exact ⟨rfl, by simp⟩
  case vc7.step.isFalse.h_1.isTrue.post.success =>
    rename_i b _ _ _ c0 hcont _ q tail hS hqt _ r _ c hdone _
    obtain ⟨_, pl, dg, I, hc0⟩ := hcont
    have hq : q = (t : Int) := by simpa using hqt
    subst hq
    obtain ⟨L, hL, hok⟩ := target_chain hf I hS
    obtain ⟨hP, _, hin, hnd, hc⟩ := hdone
    have hLe := PChain.unique hL hP
    have hi : r.2 = (f : Int) := by
      have := hok.2.1; rw [hLe] at this; simpa using this
    have hlen := nodup_len hnd hin
    simp only [List.length_append, List.length_singleton, Array.length_toList] at hlen
    simp +zetaDelta only
    refine ⟨_, rfl, ?_, pl, I.plnd, I.pllt, by simp; omega⟩
    rw [Array.toList_push, ← hi, ← hLe]; exact hok
  case vc11.step.isFalse.h_1.isFalse.post.success =>
    rename_i b _ _ _ c0 hcont _ q tail hS hqt r _ _ c hinv
    obtain ⟨_, pl, dg, I, hc0⟩ := hcont
    obtain ⟨hr, hc⟩ := hinv
    have hqt' : q ≠ (t : Int) := by simpa using hqt
    obtain ⟨pl', dg', J, hc', hmu⟩ := popQ_step g hG I hS hqt' hr hc0 (by simpa using hc)
    exact ⟨⟨rfl, pl', dg', J, hc'⟩, hmu⟩
  case vc15.post.success.h_1 =>
    rename_i r _ a hsome c hdone
    obtain ⟨p, hp, hok, hpl⟩ := hdone
    have hs : r.1 = some a := hsome
    have : p = a := by rw [hs] at hp; exact (Option.some.inj hp).symm
    subst this
    exact ⟨hok, hpl⟩
  case vc16.post.success.h_2 =>
    rename_i r _ hnone c hdone
    obtain ⟨p, hp, _⟩ := hdone
    have hs : r.1 = none := hnone
    rw [hs] at hp; cases hp
  all_goals (first | trivial | simp)

section
variable [Field "cost" E Int]

theorem heads_eq (adj : Array (Array E)) (v : Nat) : heads adj v = (gr adj v).map Prod.fst := by
  simp [heads, gr, edgeOf]

/-- `path(from, to)` on a tree: the simple walk from `to` to `from` (there is exactly one, `walk_unique`). -/
theorem path_tree (g : cp.Tree Int E) (n : Nat) (G : Good g n) {r : Nat} {p d : Nat → Nat} {c : Nat → Int}
    (T : TreeG n (gr g.adj) r p d c) (f t : Nat) (hf : f < n) (ht : t < n) (t0 : Nat) :
    ⦃fun k => ⌜k = t0⌝⦄ cp.Tree.path g f t
    ⦃⇓ res k => ⌜(∃ l : List Nat, res.toList = l.map (fun x : Nat => (x : Int)) ∧ SWalk (Adj n r p) t f l) ∧
      k ≤ t0 + 8 + 7 * n + 2 * edgeCount g.adj n⌝⦄ := by
  have hG : ∀ x, x < n → ∀ w ∈ heads g.adj x, 0 ≤ w ∧ w < n := by
    intro x hx w hw; rw [heads_eq] at hw
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hw
    exact G.graph x hx e he
  have harc : ∀ x y : Nat, x < n → ((y : Int) ∈ heads g.adj x ↔ Adj n r p x y) := by
    intro x y hx
    rw [heads_eq]
    constructor
    · intro h; obtain ⟨e, he, he1⟩ := List.mem_map.1 h
      obtain ⟨_, hadj, _⟩ := T.arcs x hx e he
      rw [he1] at hadj; simpa using hadj
    · intro h; obtain ⟨k, hk⟩ := T.full x y h
      exact List.mem_map.2 ⟨_, hk, rfl⟩
  have hreach : Reach (fun x y => x < n ∧ (y : Int) ∈ heads g.adj x) f t := by
    have R := T.rt
    have h1 : Reach (Adj n r p) f t :=
      reach_trans (reach_root R hf) (reach_symm (fun _ _ h => adj_symm R h) (reach_root R ht))
    clear harc
    induction h1 with
    | refl => exact .refl _
    | @step x y z hxy _ ih =>
      exact .step ⟨hxy.1, (by
        have := T.full x y hxy
        obtain ⟨k, hk⟩ := this
        rw [heads_eq]; exact List.mem_map.2 ⟨_, hk, rfl⟩)⟩ (ih hxy.2.1 ‹_›)
  obtain ⟨res, k, hrun, ⟨hh, hl, hin, hnd, hch⟩, pl, hplnd, hpllt, hk⟩ :=
    run_of_triple (path_spec g n f t G.n_eq hf ht hG hreach G.small t0)
  apply triple_of_run res k hrun
  refine ⟨⟨res.toList.map Int.toNat, ?_, ?_⟩, ?_⟩
  · rw [List.map_map]
    conv_lhs => rw [← List.map_id res.toList]
    apply List.map_congr_left; intro y hy; simp; have := (hin y hy).1; omega
  · refine ⟨?_, ?_, ?_, ?_⟩
    · cases hr : res.toList with
      | nil => rw [hr] at hh; simp at hh
      | cons a l => rw [hr] at hh; simp at hh ⊢; omega
    · rw [List.getLast?_map, hl]; simp
    · have H : ∀ a b : Int, a ∈ res.toList → b ∈ res.toList →
          (0 ≤ b ∧ b < n ∧ a ∈ heads g.adj b.toNat) → Adj n r p a.toNat b.toNat := by
        intro a b ha hb ⟨h0, hbn, hab⟩
        have ha0 := (hin a ha).1
        rw [show a = ((a.toNat : Nat) : Int) by omega] at hab
        exact adj_symm T.rt ((harc _ _ (by omega)).1 hab)
      exact List.isChain_map_of_isChain _ (fun _ _ h => h) (hch.imp_of_mem_imp H) |> fun h => by
        simpa using (List.isChain_map Int.toNat).2 (hch.imp_of_mem_imp H)
    · refine List.Nodup.map_on (fun a ha b hb hab => ?_) hnd
      have := (hin a ha).1; have := (hin b hb).1; omega
  · have h1 : scanQ g.adj pl ≤ 3 * n + 2 * edgeCount g.adj n := by
      have := scanWork_le g.adj hplnd hpllt
      have e : scanQ g.adj pl = scanWork g.adj pl := by
        simp [scanQ, scanWork, heads_eq]
      omega
    omega

end

end Proofs.Cpp.Tree
