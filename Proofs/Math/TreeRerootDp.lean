import Proofs.Math.TreeLca

/-! # The rerooting DP of `Tree::full_tree_dp` (library/tree/tree.hpp)

A rooted presentation `RT n rt q dep` and the rows `H v` (the heads of the edges out of `v`, as `Int`): every head is
an adjacent vertex, every adjacent vertex is a head, no head repeats (`HeadsOk`). The children of `x` are the heads
other than the parent (`kids`, in the order of the row). For a commutative monoid `op`, `e` and a map `su`:
* `D x = su (fold (kids x).map D)`: the value of the subtree of `x`;
* `U c = su (U p ⊕ fold [D w | w ∈ kids p, w ≠ c])` for the parent `p` of `c`, `U rt = e`: the value of the rest of
  the tree seen from `c`;
* the result for `x` is `su (U x ⊕ fold (kids x).map D)`. -/

namespace Proofs.TreeMetric

set_option linter.unusedSectionVars false

/-- The rows are the adjacency of the presentation. -/
structure HeadsOk (n rt : Nat) (q : Nat → Nat) (H : Nat → List Int) : Prop where
  head : ∀ v, v < n → ∀ w ∈ H v, 0 ≤ w ∧ Adj n rt q v w.toNat
  full : ∀ v w, Adj n rt q v w → (w : Int) ∈ H v
  nodup : ∀ v, v < n → (H v).Nodup

/-- The commutative monoid. -/
structure CMon (M : Type) where
  op : M → M → M
  e : M
  assoc : ∀ a b c, op (op a b) c = op a (op b c)
  comm : ∀ a b, op a b = op b a
  e_op : ∀ a, op e a = a

variable {M : Type} (m : CMon M) (su : M → M)

def fold (l : List M) : M := l.foldl m.op m.e

theorem foldl_op (l : List M) (a : M) : l.foldl m.op a = m.op a (fold m l) := by
  induction l generalizing a with
  | nil => simp only [List.foldl_nil, fold]; rw [m.comm, m.e_op]
  | cons x l ih =>
    simp only [List.foldl_cons, fold]
    rw [ih, ih (m.op m.e x), m.e_op, m.assoc]

theorem fold_append (l l' : List M) : fold m (l ++ l') = m.op (fold m l) (fold m l') := by
  unfold fold; rw [List.foldl_append, foldl_op]; rfl

theorem fold_cons (x : M) (l : List M) : fold m (x :: l) = m.op x (fold m l) := by
  unfold fold; rw [List.foldl_cons, foldl_op, m.e_op]; rfl

theorem fold_perm {l l' : List M} (h : l.Perm l') : fold m l = fold m l' := by
  induction h with
  | nil => rfl
  | cons x _ ih => rw [fold_cons, fold_cons, ih]
  | swap x y l => rw [fold_cons, fold_cons, fold_cons, fold_cons, ← m.assoc, ← m.assoc, m.comm x y]
  | trans _ _ ih1 ih2 => rw [ih1, ih2]

theorem fold_reverse (l : List M) : fold m l.reverse = fold m l := fold_perm m (List.reverse_perm l)

section
variable {n rt : Nat} {q dep : Nat → Nat} (T : RT n rt q dep) {H : Nat → List Int} (HO : HeadsOk n rt q H)

/-- The parent as a head (`-1` at the root). -/
def parI (rt : Nat) (q : Nat → Nat) (x : Nat) : Int := if x = rt then -1 else (q x : Int)

/-- The children in the order of the row. -/
def kids (rt : Nat) (q : Nat → Nat) (H : Nat → List Int) (x : Nat) : List Int :=
  (H x).filter fun w => decide (w ≠ parI rt q x)

include T HO

theorem kid_iff {x : Nat} (hx : x < n) (w : Int) :
    w ∈ kids rt q H x ↔ 0 ≤ w ∧ w.toNat < n ∧ w.toNat ≠ rt ∧ q w.toNat = x := by
  unfold kids
  rw [List.mem_filter]
  constructor
  · rintro ⟨hw, hne⟩
    obtain ⟨h0, ⟨_, hwn, hadj⟩⟩ := HO.head x hx w hw
    simp only [decide_eq_true_eq] at hne
    rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h0, hwn, h1, h2⟩
    · exfalso; apply hne; unfold parI; rw [if_neg h1]; omega
  · rintro ⟨h0, hwn, hr, hq⟩
    refine ⟨?_, ?_⟩
    · have := HO.full x w.toNat ⟨hx, hwn, Or.inl ⟨hr, hq⟩⟩
      rwa [show ((w.toNat : Nat) : Int) = w by omega] at this
    · simp only [decide_eq_true_eq]
      unfold parI
      split
      · omega
      · rename_i hxr
        intro h
        -- `w` would be both a child and the parent of `x`
        have e1 : w.toNat = q x := by omega
        have d1 := T.par_d w.toNat hwn hr
        have d2 := T.par_d x hx hxr
        rw [hq] at d1; rw [← e1] at d2; omega

theorem kid_dep {x : Nat} (hx : x < n) {w : Int} (hw : w ∈ kids rt q H x) :
    w.toNat < n ∧ dep w.toNat = dep x + 1 := by
  obtain ⟨_, hwn, hr, hq⟩ := (kid_iff T HO hx w).1 hw
  exact ⟨hwn, by rw [T.par_d _ hwn hr, hq]⟩

end

/-- The subtree values (fuel `k`). -/
def Df (rt : Nat) (q : Nat → Nat) (H : Nat → List Int) : Nat → Nat → M
  | 0, _ => m.e
  | k + 1, x => su (fold m ((kids rt q H x).map fun w => Df rt q H k w.toNat))

/-- The value of the subtree of `x`. -/
def D' (n rt : Nat) (q dep : Nat → Nat) (H : Nat → List Int) (x : Nat) : M := Df m su rt q H (n - dep x) x

section
variable {n rt : Nat} {q dep : Nat → Nat} (T : RT n rt q dep) {H : Nat → List Int} (HO : HeadsOk n rt q H)
include T HO

theorem D'_eq {x : Nat} (hx : x < n) :
    D' m su n rt q dep H x = su (fold m ((kids rt q H x).map fun w => D' m su n rt q dep H w.toNat)) := by
  unfold D'
  have hd := depth_lt T hx
  obtain ⟨k, hk⟩ : ∃ k, n - dep x = k + 1 := ⟨n - dep x - 1, by omega⟩
  rw [hk, Df]
  congr 2
  apply List.map_congr_left
  intro w hw
  obtain ⟨_, hdw⟩ := kid_dep T HO hx hw
  congr 1; omega

end

/-- The values from the parent side (fuel `k`). -/
def Uf (n rt : Nat) (q dep : Nat → Nat) (H : Nat → List Int) : Nat → Nat → M
  | 0, _ => m.e
  | k + 1, c =>
    su (m.op (Uf n rt q dep H k (q c))
      (fold m (((kids rt q H (q c)).filter fun w => decide (w ≠ (c : Int))).map
        fun w => D' m su n rt q dep H w.toNat)))

/-- The value of the part of the tree outside the subtree of `c`, as seen from `c` (`e` at the root). -/
def U' (n rt : Nat) (q dep : Nat → Nat) (H : Nat → List Int) (c : Nat) : M := Uf m su n rt q dep H (dep c) c

/-- The result of `full_tree_dp` for `x`. -/
def Full (n rt : Nat) (q dep : Nat → Nat) (H : Nat → List Int) (x : Nat) : M :=
  su (m.op (U' m su n rt q dep H x) (fold m ((kids rt q H x).map fun w => D' m su n rt q dep H w.toNat)))

section Subtrees
variable {n rt : Nat} {q dep : Nat → Nat} (T : RT n rt q dep) {H : Nat → List Int} (HO : HeadsOk n rt q H)
include T HO

/-- A vertex below `node` is in the subtree of one of its children. -/
theorem below_kid {node x : Nat} (hnode : node < n) (hx : x < n) (h : Anc rt q node x) (hne : x ≠ node) :
    ∃ w ∈ kids rt q H node, Anc rt q w.toNat x := by
  have hd := anc_d T hx h
  have hlt : dep node < dep x := by
    rcases Nat.lt_or_eq_of_le hd with h' | h'
    · exact h'
    · exact absurd (anc_same_d T hx h (anc_refl T x) h') (Ne.symm hne)
  set w := (up rt q)^[dep x - dep node - 1] x with hw
  have hwn : w < n := iter_lt T _ hx
  have hdw : dep w = dep node + 1 := by rw [hw, d_iter T _ hx]; omega
  have hwx : Anc rt q w x := ⟨_, hw.symm⟩
  have hwr : w ≠ rt := by intro h; rw [h, T.root_d] at hdw; omega
  have hpw : q w = node := by
    have h1 : Anc rt q (up rt q w) x := anc_trans T (anc_up_self T w) hwx
    have h2 := anc_same_d T hx h1 h (by rw [d_up T hwn]; omega)
    simpa [up, hwr] using h2
  refine ⟨(w : Int), (kid_iff T HO hnode _).2 ⟨by omega, by simpa using hwn, by simpa using hwr, by simpa using hpw⟩,
    by simpa using hwx⟩

/-- Distinct children have disjoint subtrees. -/
theorem kids_disjoint {node : Nat} (hnode : node < n) {w w' : Int} (hw : w ∈ kids rt q H node)
    (hw' : w' ∈ kids rt q H node) (hne : w ≠ w') {x : Nat} (hx : x < n) (h1 : Anc rt q w.toNat x)
    (h2 : Anc rt q w'.toNat x) : False := by
  obtain ⟨h0, hwn, _, _⟩ := (kid_iff T HO hnode w).1 hw
  obtain ⟨h0', hwn', _, _⟩ := (kid_iff T HO hnode w').1 hw'
  have d1 := (kid_dep T HO hnode hw).2
  have d2 := (kid_dep T HO hnode hw').2
  have := anc_same_d T hx h1 h2 (by omega)
  exact hne (by omega)

theorem kid_anc {node : Nat} (hnode : node < n) {w : Int} (hw : w ∈ kids rt q H node) {x : Nat}
    (h : Anc rt q w.toNat x) : Anc rt q node x := by
  obtain ⟨_, hwn, hr, hq⟩ := (kid_iff T HO hnode w).1 hw
  refine anc_trans T ?_ h
  have := anc_up_self T w.toNat
  simpa [up, hr, hq] using this

theorem kid_not_anc {node : Nat} (hnode : node < n) {w : Int} (hw : w ∈ kids rt q H node) :
    ¬ Anc rt q w.toNat node := by
  intro h
  have := anc_d T hnode h
  have := (kid_dep T HO hnode hw).2
  omega

end Subtrees

end Proofs.TreeMetric
