import Mathlib.Tactic.Linarith
import Mathlib.Order.Nat
import Mathlib.Tactic.Ring
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Nodup

/-! # Trees as rooted presentations (`Tree<Cost, E>`, library/tree/tree.hpp)

A tree on the vertices `0 .. n-1` is presented by a root `r`, a parent function `p` and the depth `d` (`d r = 0`,
`d v = d (p v) + 1`). Two vertices are adjacent when one is the parent of the other (`Adj`). Every result is stated
for an arbitrary presentation; `Proofs/Math/TreeReroot.lean` shows that a tree has a presentation at every vertex.

Main facts:
* `anc_iff_L`: the common ancestors of `x` and `y` are the ancestors of `L x y` (the lowest common ancestor).
* `walk_weight`: every simple walk from `u` to `v` has the weight `C u + C v - 2 C (L u v)`, where `C` is the cost
  of the chain to the root and the cost of an edge is the cost `c` of its lower end.
* `walk_unique`: there is at most one simple walk between two vertices.
* `walk_exists`: there is one. -/

namespace Proofs.TreeMetric

set_option linter.unusedSectionVars false

/-- A rooted presentation: root `r < n`, parent `p` (inside the vertices) and depth `d`. -/
structure RT (n r : Nat) (p d : Nat → Nat) : Prop where
  root_lt : r < n
  root_d : d r = 0
  par_lt : ∀ v, v < n → v ≠ r → p v < n
  par_d : ∀ v, v < n → v ≠ r → d v = d (p v) + 1

/-- One step towards the root (the root stays). -/
def up (r : Nat) (p : Nat → Nat) (v : Nat) : Nat := if v = r then r else p v

/-- `a` is `v` or an ancestor of `v`. -/
def Anc (r : Nat) (p : Nat → Nat) (a v : Nat) : Prop := ∃ k, (up r p)^[k] v = a

/-- Adjacency of two vertices: one is the parent of the other. -/
def Adj (n r : Nat) (p : Nat → Nat) (v w : Nat) : Prop := v < n ∧ w < n ∧ ((w ≠ r ∧ p w = v) ∨ (v ≠ r ∧ w = p v))

/-- The cost of the edge `v w`: the cost `c` of its lower end. -/
def wt (r : Nat) (p : Nat → Nat) (c : Nat → Int) (v w : Nat) : Int := if w ≠ r ∧ p w = v then c w else c v

/-- The cost of the first `k` steps of the chain from `v`. -/
def cchain (r : Nat) (p : Nat → Nat) (c : Nat → Int) : Nat → Nat → Int
  | 0, _ => 0
  | k + 1, v => c v + cchain r p c k (up r p v)

/-- The cost depth: the cost of the chain from `v` to the root. -/
def C (r : Nat) (p d : Nat → Nat) (c : Nat → Int) (v : Nat) : Int := cchain r p c (d v) v

/-- Whether `up^(d x - j) x = up^(d y - j) y` (the ancestors at depth `j` agree). -/
def Agree (r : Nat) (p d : Nat → Nat) (x y j : Nat) : Prop := (up r p)^[d x - j] x = (up r p)^[d y - j] y

instance (r : Nat) (p d : Nat → Nat) (x y : Nat) : DecidablePred (Agree r p d x y) :=
  fun j => inferInstanceAs (Decidable (_ = _))

/-- The depth of the lowest common ancestor. -/
def ldep (r : Nat) (p d : Nat → Nat) (x y : Nat) : Nat := Nat.findGreatest (Agree r p d x y) (min (d x) (d y))

/-- The lowest common ancestor. -/
def L (r : Nat) (p d : Nat → Nat) (x y : Nat) : Nat := (up r p)^[d x - ldep r p d x y] x

/-- The weight of a walk: the sum of the edge costs. -/
def wsum (f : Nat → Nat → Int) : List Nat → Int
  | x :: y :: t => f x y + wsum f (y :: t)
  | _ => 0

/-- A simple walk from `u` to `v` along `R`. -/
structure SWalk (R : Nat → Nat → Prop) (u v : Nat) (l : List Nat) : Prop where
  head : l.head? = some u
  last : l.getLast? = some v
  chain : List.IsChain R l
  nodup : l.Nodup

section
variable {n r : Nat} {p d : Nat → Nat} (T : RT n r p d)
include T

theorem up_lt {v : Nat} (hv : v < n) : up r p v < n := by
  unfold up; split
  · exact T.root_lt
  · exact T.par_lt v hv ‹_›

theorem iter_lt (k : Nat) {v : Nat} (hv : v < n) : (up r p)^[k] v < n := by
  induction k generalizing v with
  | zero => exact hv
  | succ k ih => rw [Function.iterate_succ_apply]; exact ih (up_lt T hv)

theorem d_up {v : Nat} (hv : v < n) : d (up r p v) = d v - 1 := by
  unfold up; split
  · subst_vars; rw [T.root_d]
  · rw [T.par_d v hv ‹_›]; omega

theorem d_iter (k : Nat) {v : Nat} (hv : v < n) : d ((up r p)^[k] v) = d v - k := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, ih (up_lt T hv), d_up T hv]; omega

theorem eq_root_of_d {v : Nat} (hv : v < n) (h : d v = 0) : v = r := by
  by_contra hne; have := T.par_d v hv hne; omega

theorem iter_d {v : Nat} (hv : v < n) : (up r p)^[d v] v = r :=
  eq_root_of_d T (iter_lt T _ hv) (by rw [d_iter T _ hv]; omega)

theorem up_root : up r p r = r := by simp [up]

theorem iter_root (k : Nat) : (up r p)^[k] r = r := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, up_root T, ih]

/-- Steps beyond the root stay there. -/
theorem iter_ge {v : Nat} (hv : v < n) (k : Nat) (hk : d v ≤ k) : (up r p)^[k] v = r := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_comm, Function.iterate_add_apply, iter_d T hv, iter_root T]

theorem anc_refl (v : Nat) : Anc r p v v := ⟨0, rfl⟩

theorem anc_lt {a v : Nat} (hv : v < n) (h : Anc r p a v) : a < n := by
  obtain ⟨k, rfl⟩ := h; exact iter_lt T k hv

/-- An ancestor is the ancestor at its depth. -/
theorem anc_eq {a v : Nat} (hv : v < n) (h : Anc r p a v) : (up r p)^[d v - d a] v = a ∧ d a ≤ d v := by
  obtain ⟨k, rfl⟩ := h
  rw [d_iter T k hv]
  by_cases hk : k ≤ d v
  · refine ⟨?_, by omega⟩; congr 1; omega
  · rw [show d v - (d v - k) = d v by omega]
    exact ⟨by rw [iter_d T hv, iter_ge T hv k (by omega)], by omega⟩

theorem anc_d {a v : Nat} (hv : v < n) (h : Anc r p a v) : d a ≤ d v := (anc_eq T hv h).2

theorem anc_root {v : Nat} (hv : v < n) : Anc r p r v := ⟨d v, iter_d T hv⟩

theorem anc_trans {a b v : Nat} (h1 : Anc r p a b) (h2 : Anc r p b v) : Anc r p a v := by
  obtain ⟨k, rfl⟩ := h1; obtain ⟨j, rfl⟩ := h2
  exact ⟨k + j, by rw [Function.iterate_add_apply]⟩

theorem anc_up_self (v : Nat) : Anc r p (up r p v) v := ⟨1, rfl⟩

theorem anc_of_anc_up {a v : Nat} (h : Anc r p a (up r p v)) : Anc r p a v :=
  anc_trans T h (anc_up_self T v)

theorem anc_antisymm {a b : Nat} (hb : b < n) (h1 : Anc r p a b) (h2 : Anc r p b a) : a = b := by
  have ha := anc_lt T hb h1
  have e1 := anc_d T hb h1; have e2 := anc_d T ha h2
  have := (anc_eq T hb h1).1
  rw [show d b - d a = 0 by omega] at this
  exact this.symm

/-- Two ancestors of the same vertex are comparable. -/
theorem anc_total {a b v : Nat} (h1 : Anc r p a v) (h2 : Anc r p b v) : Anc r p a b ∨ Anc r p b a := by
  obtain ⟨k, rfl⟩ := h1; obtain ⟨j, rfl⟩ := h2
  rcases Nat.le_total j k with h | h
  · left; obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h
    exact ⟨i, by rw [← Function.iterate_add_apply, Nat.add_comm]⟩
  · right; obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h
    exact ⟨i, by rw [← Function.iterate_add_apply, Nat.add_comm]⟩

/-- An ancestor other than `v` itself is an ancestor of `up v`. -/
theorem anc_up {a v : Nat} (h : Anc r p a v) (hne : a ≠ v) : Anc r p a (up r p v) := by
  obtain ⟨k, rfl⟩ := h
  cases k with
  | zero => exact absurd rfl hne
  | succ k => exact ⟨k, by rw [Function.iterate_succ_apply]⟩

/-- Ancestors at the same depth are equal. -/
theorem anc_same_d {a b v : Nat} (hv : v < n) (h1 : Anc r p a v) (h2 : Anc r p b v) (h : d a = d b) : a = b := by
  have e1 := (anc_eq T hv h1).1; have e2 := (anc_eq T hv h2).1
  rw [← e1, ← e2, h]

theorem up_ne {v : Nat} (hv : v < n) (hr : v ≠ r) : up r p v ≠ v := by
  intro h; have := d_up T hv; rw [h] at this; have := T.par_d v hv hr; omega

/-! ### Adjacency -/

theorem adj_symm {v w : Nat} (h : Adj n r p v w) : Adj n r p w v := by
  obtain ⟨hv, hw, h⟩ := h
  refine ⟨hw, hv, ?_⟩
  rcases h with h | h
  · exact Or.inr ⟨h.1, h.2.symm⟩
  · exact Or.inl ⟨h.1, h.2.symm⟩

theorem up_of_child {v w : Nat} (h : w ≠ r ∧ p w = v) : up r p w = v := by simp [up, h.1, h.2]

theorem adj_up {v : Nat} (hv : v < n) (hr : v ≠ r) : Adj n r p v (up r p v) :=
  ⟨hv, up_lt T hv, Or.inr ⟨hr, by simp [up, hr]⟩⟩

theorem adj_ne {v w : Nat} (h : Adj n r p v w) : v ≠ w := by
  obtain ⟨hv, hw, h⟩ := h
  rintro rfl
  rcases h with h | h
  · have := T.par_d v hw h.1; rw [h.2] at this; omega
  · have := T.par_d v hv h.1; rw [← h.2] at this; omega

theorem adj_d {v w : Nat} (h : Adj n r p v w) : d w = d v + 1 ∨ d v = d w + 1 := by
  obtain ⟨hv, hw, h⟩ := h
  rcases h with h | h
  · left; rw [T.par_d w hw h.1, h.2]
  · right; rw [T.par_d v hv h.1, h.2]

/-- From the subtree of `a`, an edge leads into the subtree or to the parent of `a`. -/
theorem adj_out {a x y : Nat} (ha : Anc r p a x) (h : Adj n r p x y) :
    Anc r p a y ∨ (x = a ∧ y = up r p a ∧ a ≠ r) := by
  obtain ⟨_, _, h⟩ := h
  rcases h with h | h
  · left; exact anc_of_anc_up T (by rw [up_of_child T h]; exact ha)
  · by_cases hxa : x = a
    · subst hxa; right; exact ⟨rfl, by simp [up, h.1, h.2], h.1⟩
    · left; have := anc_up T ha (fun e => hxa e.symm); simp only [up, h.1, ite_false] at this; rw [h.2]; exact this

/-- An edge enters the subtree of `a` only at `a`, from its parent. -/
theorem adj_in {a x y : Nat} (ha : ¬ Anc r p a x) (hy' : Anc r p a y) (h : Adj n r p x y) :
    y = a ∧ x = up r p a ∧ a ≠ r := by
  rcases adj_out T hy' (adj_symm T h) with h' | h'
  · exact absurd h' ha
  · exact ⟨h'.1, h'.2.1, h'.2.2⟩

/-! ### Cost depth -/

theorem C_root (c : Nat → Int) : C r p d c r = 0 := by simp [C, T.root_d, cchain]

theorem C_par (c : Nat → Int) {v : Nat} (hv : v < n) (hr : v ≠ r) : C r p d c v = c v + C r p d c (p v) := by
  unfold C; rw [T.par_d v hv hr, cchain]; simp [up, hr]

theorem C_up (c : Nat → Int) {v : Nat} (hv : v < n) (hr : v ≠ r) : C r p d c v = c v + C r p d c (up r p v) := by
  rw [C_par T c hv hr]; simp [up, hr]

/-- With unit costs the cost depth is the depth. -/
theorem C_one {v : Nat} (hv : v < n) : C r p d (fun _ => 1) v = d v := by
  suffices ∀ k v, v < n → d v = k → C r p d (fun _ => 1) v = k by exact this _ v hv rfl
  intro k
  induction k with
  | zero => intro v hv hk; rw [eq_root_of_d T hv hk, C_root T]; simp
  | succ k ih =>
    intro v hv hk
    have hr : v ≠ r := by rintro rfl; rw [T.root_d] at hk; omega
    rw [C_up T _ hv hr, ih _ (up_lt T hv) (by rw [d_up T hv]; omega)]; push_cast; omega

/-- With nonnegative costs the cost depth grows down the tree. -/
theorem C_mono (c : Nat → Int) (hc : ∀ v, v < n → 0 ≤ c v) {a v : Nat} (hv : v < n) (h : Anc r p a v) :
    C r p d c a ≤ C r p d c v := by
  obtain ⟨k, rfl⟩ := h
  induction k generalizing v with
  | zero => exact le_refl _
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    refine le_trans (ih (up_lt T hv)) ?_
    by_cases hr : v = r
    · subst hr; rw [up_root T]
    · rw [C_up T c hv hr]; linarith [hc v hv]

/-! ### Lowest common ancestor -/

theorem agree_zero {x y : Nat} (hx : x < n) (hy : y < n) : Agree r p d x y 0 := by
  unfold Agree; rw [Nat.sub_zero, Nat.sub_zero, iter_d T hx, iter_d T hy]

theorem L_anc_x (x y : Nat) : Anc r p (L r p d x y) x := ⟨_, rfl⟩

theorem ldep_le {x y : Nat} : ldep r p d x y ≤ min (d x) (d y) := Nat.findGreatest_le _

theorem L_eq_y {x y : Nat} (hx : x < n) (hy : y < n) :
    L r p d x y = (up r p)^[d y - ldep r p d x y] y :=
  Nat.findGreatest_spec (P := Agree r p d x y) (Nat.zero_le _) (agree_zero T hx hy)

theorem L_anc_y {x y : Nat} (hx : x < n) (hy : y < n) : Anc r p (L r p d x y) y := ⟨_, (L_eq_y T hx hy).symm⟩

theorem d_L {x y : Nat} (hx : x < n) : d (L r p d x y) = ldep r p d x y := by
  unfold L; rw [d_iter T _ hx]; have := ldep_le T (x := x) (y := y)
  have := Nat.min_le_left (d x) (d y); omega

theorem L_lt {x y : Nat} (hx : x < n) : L r p d x y < n := iter_lt T _ hx

/-- The common ancestors of `x` and `y` are the ancestors of `L x y`. -/
theorem anc_iff_L {a x y : Nat} (hx : x < n) (hy : y < n) :
    (Anc r p a x ∧ Anc r p a y) ↔ Anc r p a (L r p d x y) := by
  constructor
  · rintro ⟨h1, h2⟩
    have e1 := anc_eq T hx h1; have e2 := anc_eq T hy h2
    have hag : Agree r p d x y (d a) := by unfold Agree; rw [e1.1, e2.1]
    have hle : d a ≤ ldep r p d x y := Nat.le_findGreatest (le_min e1.2 e2.2) hag
    rcases anc_total T h1 (L_anc_x T x y) with h | h
    · exact h
    · have := anc_d T (anc_lt T hx h1) h; rw [d_L T hx] at this
      have : a = L r p d x y := anc_same_d T hx h1 (L_anc_x T x y) (by rw [d_L T hx]; omega)
      rw [this]; exact anc_refl T _
  · intro h; exact ⟨anc_trans T h (L_anc_x T x y), anc_trans T h (L_anc_y T hx hy)⟩

/-- A common ancestor that every common ancestor is an ancestor of is the lowest common ancestor. -/
theorem L_unique {a x y : Nat} (hx : x < n) (hy : y < n) (h1 : Anc r p a x) (h2 : Anc r p a y)
    (h : ∀ b, Anc r p b x → Anc r p b y → Anc r p b a) : L r p d x y = a := by
  have ha := anc_lt T hx h1
  apply anc_antisymm T ha
  · exact h _ (L_anc_x T x y) (L_anc_y T hx hy)
  · exact (anc_iff_L T hx hy).1 ⟨h1, h2⟩

theorem L_symm {x y : Nat} (hx : x < n) (hy : y < n) : L r p d x y = L r p d y x :=
  L_unique T hx hy (L_anc_y T hy hx) (L_anc_x T y x)
    (fun b h1 h2 => (anc_iff_L T hy hx).1 ⟨h2, h1⟩)

theorem L_of_anc {x y : Nat} (hx : x < n) (hy : y < n) (h : Anc r p x y) : L r p d x y = x :=
  L_unique T hx hy (anc_refl T x) h (fun _ h1 _ => h1)

theorem L_self {x : Nat} (hx : x < n) : L r p d x x = x := L_of_anc T hx hx (anc_refl T x)

/-- Moving `u` to its parent keeps the lowest common ancestor when `u` is not an ancestor of `v`. -/
theorem L_up {u v : Nat} (hu : u < n) (hv : v < n) (h : ¬ Anc r p u v) :
    L r p d u v = L r p d (up r p u) v := by
  have hu' := up_lt T hu
  have hne : L r p d u v ≠ u := by intro e; exact h (e ▸ L_anc_y T hu hv)
  symm
  apply L_unique T hu' hv (anc_up T (L_anc_x T u v) hne) (L_anc_y T hu hv)
  intro b h1 h2
  exact (anc_iff_L T hu hv).1 ⟨anc_of_anc_up T h1, h2⟩

end

/-! ### Walks -/

section Walks
variable {n r : Nat} {p d : Nat → Nat} (T : RT n r p d)
include T

omit T in
/-- A walk that starts inside a set and ends outside has an edge that leaves the set. -/
theorem exit_edge (S : Nat → Prop) (R : Nat → Nat → Prop) :
    ∀ (l : List Nat) (a b : Nat), List.IsChain R (a :: l) → (a :: l).getLast? = some b → S a → ¬ S b →
      ∃ x y, R x y ∧ S x ∧ ¬ S y ∧ x ∈ a :: l ∧ y ∈ a :: l := by
  intro l
  induction l with
  | nil => intro a b _ hl ha hb; simp at hl; subst hl; exact absurd ha hb
  | cons c l ih =>
    intro a b hc hl ha hb
    rw [List.isChain_cons_cons] at hc
    by_cases hS : S c
    · obtain ⟨x, y, h1, h2, h3, h4, h5⟩ := ih c b hc.2 (by simpa [List.getLast?_cons_cons] using hl) hS hb
      exact ⟨x, y, h1, h2, h3, List.mem_cons_of_mem _ h4, List.mem_cons_of_mem _ h5⟩
    · exact ⟨a, c, hc.1, ha, hS, by simp, by simp⟩

theorem walk_mem_lt : ∀ (t : List Nat) (u : Nat), u < n → List.IsChain (Adj n r p) (u :: t) → ∀ x ∈ u :: t, x < n := by
  intro t
  induction t with
  | nil => intro u hu _ x hx; simp at hx; rw [hx]; exact hu
  | cons w t ih =>
    intro u hu hc x hx
    have hc' := List.isChain_cons_cons.1 hc
    rcases List.mem_cons.1 hx with e | e
    · rw [e]; exact hu
    · exact ih w hc'.1.2.1 hc'.2 x e

omit T in
theorem swalk_tail {R : Nat → Nat → Prop} {u w v : Nat} {t : List Nat} (h : SWalk R u v (u :: w :: t)) :
    SWalk R w v (w :: t) where
  head := rfl
  last := by simpa [List.getLast?_cons_cons] using h.last
  chain := (List.isChain_cons_cons.1 h.chain).2
  nodup := (List.nodup_cons.1 h.nodup).2

omit T in
theorem swalk_nil {R : Nat → Nat → Prop} {u v : Nat} (h : SWalk R u v [u]) : u = v := by
  simpa using h.last

omit T in
theorem last_mem {u v : Nat} {t : List Nat} (h : (u :: t).getLast? = some v) : v ∈ u :: t :=
  List.mem_of_getLast? h

/-- The first step of a simple walk from `u` to `v`: down to the child above `v` when `v` is in the subtree of
`u`, otherwise up to the parent. -/
theorem first_step {u w v : Nat} {t : List Nat} (h : SWalk (Adj n r p) u v (u :: w :: t)) :
    (Anc r p u v ∧ w ≠ r ∧ p w = u ∧ Anc r p w v) ∨ (¬ Anc r p u v ∧ u ≠ r ∧ w = p u) := by
  have hc := List.isChain_cons_cons.1 h.chain
  have hn := List.nodup_cons.1 h.nodup
  have ht := swalk_tail h
  obtain ⟨hu, hw, hadj⟩ := hc.1
  rcases hadj with hch | hpar
  · left
    have hwv : Anc r p w v := by
      by_contra hn'
      obtain ⟨x, y, hxy, hx, hy, _, hym⟩ :=
        exit_edge (Anc r p w) (Adj n r p) t w v ht.chain ht.last (anc_refl T w) hn'
      rcases adj_out T hx hxy with h' | h'
      · exact hy h'
      · rw [h'.2.1, up_of_child T hch] at hym; exact hn.1 hym
    have huw : Anc r p u w := by rw [← up_of_child T hch]; exact anc_up_self T w
    exact ⟨anc_trans T huw hwv, hch.1, hch.2, hwv⟩
  · right
    refine ⟨?_, hpar.1, hpar.2⟩
    intro huv
    have hw' : ¬ Anc r p u w := by
      intro h'; have := anc_d T hw h'; have := T.par_d u hu hpar.1; rw [← hpar.2] at this; omega
    obtain ⟨x, y, hxy, hx, hy, _, hym⟩ :=
      exit_edge (fun z => ¬ Anc r p u z) (Adj n r p) t w v ht.chain ht.last hw' (not_not.2 huv)
    have := adj_in T hx (not_not.1 hy) hxy
    rw [this.1] at hym; exact hn.1 hym

/-- The weight of a simple walk. -/
theorem walk_weight (c : Nat → Int) : ∀ (t : List Nat) (u v : Nat), u < n → SWalk (Adj n r p) u v (u :: t) →
    wsum (wt r p c) (u :: t) = C r p d c u + C r p d c v - 2 * C r p d c (L r p d u v) := by
  intro t
  induction t with
  | nil => intro u v hu h; rw [← swalk_nil h, L_self T hu]; simp [wsum]; ring
  | cons w t ih =>
    intro u v hu h
    have ht := swalk_tail h
    have hw := (List.isChain_cons_cons.1 h.chain).1.2.1
    have hv : v < n := by
      have := last_mem h.last
      exact (walk_mem_lt T _ _ hu h.chain) v this
    rw [wsum, ih w v hw ht]
    rcases first_step T h with ⟨huv, hwr, hpw, hwv⟩ | ⟨huv, hur, hwu⟩
    · have hwt : wt r p c u w = c w := by simp [wt, hwr, hpw]
      rw [hwt, L_of_anc T hw hv hwv, L_of_anc T hu hv huv, C_par T c hw hwr, hpw]; ring
    · have hwt : wt r p c u w = c u := by
        have : ¬ (w ≠ r ∧ p w = u) := by
          rintro ⟨h1, h2⟩
          have := T.par_d w hw h1; have := T.par_d u hu hur; rw [h2] at *; rw [← hwu] at *; omega
        simp only [wt, this, ite_false]
      have hup : up r p u = w := by simp [up, hur, hwu]
      rw [hwt, L_up T hu hv huv, hup, C_par T c hu hur, ← hwu]; ring

/-- Simple walks are unique. -/
theorem walk_unique : ∀ (t1 t2 : List Nat) (u v : Nat), SWalk (Adj n r p) u v (u :: t1) →
    SWalk (Adj n r p) u v (u :: t2) → t1 = t2 := by
  intro t1
  induction t1 with
  | nil =>
    intro t2 u v h1 h2
    cases t2 with
    | nil => rfl
    | cons w t2 =>
      have := swalk_nil h1; subst this
      have hm := List.mem_of_getLast? (by simpa [List.getLast?_cons_cons] using h2.last : (w :: t2).getLast? = some u)
      exact absurd hm (List.nodup_cons.1 h2.nodup).1
  | cons w t1 ih =>
    intro t2 u v h1 h2
    cases t2 with
    | nil =>
      have := swalk_nil h2; subst this
      have hm := List.mem_of_getLast? (by simpa [List.getLast?_cons_cons] using h1.last : (w :: t1).getLast? = some u)
      exact absurd hm (List.nodup_cons.1 h1.nodup).1
    | cons w' t2 =>
      have hww : w = w' := by
        rcases first_step T h1 with ⟨a1, b1, c1, d1⟩ | ⟨a1, b1, c1⟩ <;>
          rcases first_step T h2 with ⟨a2, b2, c2, d2⟩ | ⟨a2, b2, c2⟩
        · have hv : v < n := walk_mem_lt T _ _ (List.isChain_cons_cons.1 h1.chain).1.1 h1.chain v (last_mem h1.last)
          have hw := (List.isChain_cons_cons.1 h1.chain).1.2.1
          have hw' := (List.isChain_cons_cons.1 h2.chain).1.2.1
          refine anc_same_d T hv d1 d2 ?_
          rw [T.par_d w hw b1, T.par_d w' hw' b2, c1, c2]
        · exact absurd a1 a2
        · exact absurd a2 a1
        · rw [c1, c2]
      subst hww
      rw [ih t2 w v (swalk_tail h1) (swalk_tail h2)]

/-- Reachability along `R`. -/
inductive Reach (R : Nat → Nat → Prop) : Nat → Nat → Prop
  | refl (x : Nat) : Reach R x x
  | step {x y z : Nat} : R x y → Reach R y z → Reach R x z

omit T in
theorem reach_trans {R : Nat → Nat → Prop} {x y z : Nat} (h1 : Reach R x y) (h2 : Reach R y z) : Reach R x z := by
  induction h1 with
  | refl => exact h2
  | step h _ ih => exact .step h (ih h2)

omit T in
theorem reach_symm {R : Nat → Nat → Prop} (hR : ∀ x y, R x y → R y x) {x y : Nat} (h : Reach R x y) :
    Reach R y x := by
  induction h with
  | refl => exact .refl _
  | step h _ ih => exact reach_trans ih (.step (hR _ _ h) (.refl _))

omit T in
/-- A walk can be shortened to a simple walk. -/
theorem simple_of_reach {R : Nat → Nat → Prop} {x z : Nat} (h : Reach R x z) : ∃ t, SWalk R x z (x :: t) := by
  induction h with
  | refl x => exact ⟨[], ⟨rfl, rfl, List.isChain_singleton _, List.nodup_singleton _⟩⟩
  | @step x y z hxy _ ih =>
    obtain ⟨t, hw⟩ := ih
    by_cases hx : x ∈ y :: t
    · obtain ⟨s, t', he⟩ := List.append_of_mem hx
      have hsuf : (x :: t') <:+ (y :: t) := ⟨s, he.symm⟩
      refine ⟨t', ⟨rfl, ?_, hw.chain.suffix hsuf, hw.nodup.sublist hsuf.sublist⟩⟩
      have := hw.last; rw [he] at this
      simpa [List.getLast?_append] using this
    · refine ⟨y :: t, ⟨rfl, ?_, List.isChain_cons_cons.2 ⟨hxy, hw.chain⟩, List.nodup_cons.2 ⟨hx, hw.nodup⟩⟩⟩
      simpa [List.getLast?_cons_cons] using hw.last

theorem reach_root {x : Nat} (hx : x < n) : Reach (Adj n r p) x r := by
  suffices ∀ k x, x < n → d x = k → Reach (Adj n r p) x r from this _ x hx rfl
  intro k
  induction k with
  | zero => intro x hx hk; rw [eq_root_of_d T hx hk]; exact .refl _
  | succ k ih =>
    intro x hx hk
    have hr : x ≠ r := by rintro rfl; rw [T.root_d] at hk; omega
    exact .step (adj_up T hx hr) (ih _ (up_lt T hx) (by rw [d_up T hx]; omega))

/-- Any two vertices are joined by a simple walk. -/
theorem walk_exists {x y : Nat} (hx : x < n) (hy : y < n) : ∃ t, SWalk (Adj n r p) x y (x :: t) :=
  simple_of_reach (reach_trans (reach_root T hx) (reach_symm (fun _ _ h => adj_symm T h) (reach_root T hy)))

/-- The tree distance (weight of the simple walk). -/
def D (r : Nat) (p d : Nat → Nat) (c : Nat → Int) (x y : Nat) : Int :=
  C r p d c x + C r p d c y - 2 * C r p d c (L r p d x y)

theorem D_symm (c : Nat → Int) {x y : Nat} (hx : x < n) (hy : y < n) : D r p d c x y = D r p d c y x := by
  unfold D; rw [L_symm T hx hy]; ring

theorem D_self (c : Nat → Int) {x : Nat} (hx : x < n) : D r p d c x x = 0 := by
  unfold D; rw [L_self T hx]; ring

theorem D_root (c : Nat → Int) {x : Nat} (hx : x < n) : D r p d c r x = C r p d c x := by
  unfold D; rw [L_of_anc T T.root_lt hx (anc_root T hx), C_root T]; ring

end Walks

end Proofs.TreeMetric
