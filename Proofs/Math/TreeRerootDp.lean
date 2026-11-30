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

section Up
variable {M : Type} (m : CMon M) (su : M → M)
variable {n rt : Nat} {q dep : Nat → Nat} (T : RT n rt q dep) {H : Nat → List Int} (HO : HeadsOk n rt q H)
include T HO

theorem U'_root : U' m su n rt q dep H rt = m.e := by simp [U', T.root_d, Uf]

theorem U'_eq {c : Nat} (hc : c < n) (hcr : c ≠ rt) :
    U' m su n rt q dep H c = su (m.op (U' m su n rt q dep H (q c))
      (fold m (((kids rt q H (q c)).filter fun w => decide (w ≠ (c : Int))).map
        fun w => D' m su n rt q dep H w.toNat))) := by
  unfold U'
  rw [T.par_d c hc hcr, Uf]

theorem Full_root : Full m su n rt q dep H rt = D' m su n rt q dep H rt := by
  unfold Full; rw [U'_root m su T HO, m.e_op, D'_eq m su T HO T.root_lt]

/-- The value given to the child at position `i` of the children of `x`:
`su (U x ⊕ (first i children) ⊕ (the others, in reverse))` is `U` of the child. -/
theorem child_value {x : Nat} (hx : x < n) (i : Nat) (hi : i < (kids rt q H x).length) :
    let ks := (kids rt q H x).map fun w => D' m su n rt q dep H w.toNat
    su (m.op (m.op (U' m su n rt q dep H x) (fold m (ks.take i))) (fold m ((ks.drop (i + 1)).reverse))) =
      U' m su n rt q dep H ((kids rt q H x)[i]).toNat := by
  intro ks
  set c := (kids rt q H x)[i] with hcdef
  have hck : c ∈ kids rt q H x := List.getElem_mem _
  obtain ⟨c0, cn, cr, cq⟩ := (kid_iff T HO hx c).1 hck
  rw [U'_eq m su T HO cn cr, cq, fold_reverse, m.assoc, ← fold_append]
  congr 2
  -- the children other than `c` are the ones before and after position `i`
  have hnd : (kids rt q H x).Nodup := (HO.nodup x hx).filter _
  have hci : ((c.toNat : Nat) : Int) = c := by omega
  rw [hci]
  have hsplit : (kids rt q H x) = (kids rt q H x).take i ++ c :: (kids rt q H x).drop (i + 1) := by
    conv_lhs => rw [← List.take_append_drop i (kids rt q H x)]
    rw [List.drop_eq_getElem_cons hi]
  have hfilt : (kids rt q H x).filter (fun w => decide (w ≠ c)) =
      (kids rt q H x).take i ++ (kids rt q H x).drop (i + 1) := by
    conv_lhs => rw [hsplit]
    rw [List.filter_append, List.filter_cons]
    have hnd' := hnd; rw [hsplit] at hnd'
    rw [List.nodup_append] at hnd'
    obtain ⟨hnd1, hnd2, hdisj⟩ := hnd'
    rw [List.filter_eq_self.2, if_neg (by simp), List.filter_eq_self.2]
    · intro w' hw'; simp only [ne_eq, decide_eq_true_eq]; intro e; rw [e] at hw'
      exact (List.nodup_cons.1 hnd2).1 hw'
    · intro w' hw'; simp only [ne_eq, decide_eq_true_eq]; intro e; rw [e] at hw'
      exact hdisj c hw' c (List.mem_cons_self) rfl
  rw [hfilt, List.map_append, List.map_take, List.map_drop]

end Up

section Size
open Classical

/-- The number of vertices of the subtree of `x`. -/
noncomputable def sz (n rt : Nat) (q : Nat → Nat) (x : Nat) : Nat := (List.range n).countP fun y => decide (Anc rt q x y)

theorem countP_or {α : Type} (p r : α → Bool) (l : List α) (h : ∀ a ∈ l, ¬ (p a ∧ r a)) :
    l.countP (fun a => p a || r a) = l.countP p + l.countP r := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.countP_cons]
    rw [ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]
    have := h a List.mem_cons_self
    cases hp : p a <;> cases hr : r a <;> simp_all <;> omega

variable {n rt : Nat} {q dep : Nat → Nat} (T : RT n rt q dep) {H : Nat → List Int} (HO : HeadsOk n rt q H)
include T HO

theorem countP_kids {x : Nat} (hx : x < n) : ∀ (ks : List Int), ks.Nodup → (∀ c ∈ ks, c ∈ kids rt q H x) →
    (List.range n).countP (fun y => decide (∃ c ∈ ks, Anc rt q c.toNat y)) =
      (ks.map fun c => sz n rt q c.toNat).sum := by
  intro ks
  induction ks with
  | nil => intro _ _; simp
  | cons c ks ih =>
    intro hnd hk
    have hnd' := List.nodup_cons.1 hnd
    have e : (fun y => decide (∃ c' ∈ c :: ks, Anc rt q c'.toNat y)) =
        (fun y => decide (Anc rt q c.toNat y) || decide (∃ c' ∈ ks, Anc rt q c'.toNat y)) := by
      funext y; simp
    rw [e, countP_or, ih hnd'.2 (fun c' h => hk c' (List.mem_cons_of_mem _ h))]
    · simp [sz]
    · intro y hy ⟨h1, h2⟩
      simp only [decide_eq_true_eq] at h1 h2
      obtain ⟨c', hc', h3⟩ := h2
      exact kids_disjoint T HO hx (hk c List.mem_cons_self) (hk c' (List.mem_cons_of_mem _ hc'))
        (fun e => hnd'.1 (e ▸ hc')) (List.mem_range.1 hy) h1 h3

/-- The subtree of `x` is `x` and the subtrees of its children. -/
theorem sz_eq {x : Nat} (hx : x < n) :
    sz n rt q x = 1 + ((kids rt q H x).map fun c => sz n rt q c.toNat).sum := by
  have hnd : (kids rt q H x).Nodup := (HO.nodup x hx).filter _
  rw [← countP_kids T HO hx _ hnd (fun c h => h)]
  unfold sz
  have e : (List.range n).countP (fun y => decide (Anc rt q x y)) =
      (List.range n).countP (fun y => decide (y = x) || decide (∃ c ∈ kids rt q H x, Anc rt q c.toNat y)) := by
    apply List.countP_congr
    intro y hy
    have hy' := List.mem_range.1 hy
    by_cases hyx : y = x
    · subst hyx; simp [anc_refl T]
    · simp only [hyx, decide_false, Bool.false_or, decide_eq_true_eq]
      constructor
      · intro h; exact below_kid T HO hx hy' h hyx
      · rintro ⟨c, hc, h⟩; exact kid_anc T HO hx hc h
  rw [e, countP_or]
  · congr 1
    rw [List.countP_eq_length_filter]
    have : (List.range n).filter (fun y => decide (y = x)) = [x] := by
      rw [List.filter_eq]; simp [List.count_range, hx]
    rw [this]; rfl
  · intro y _ ⟨h1, h2⟩
    simp only [decide_eq_true_eq] at h1 h2
    subst h1
    obtain ⟨c, hc, h⟩ := h2
    exact kid_not_anc T HO hx hc h

theorem sz_le {x : Nat} : sz n rt q x ≤ n := by
  unfold sz; exact le_trans (List.countP_le_length) (by simp)

end Size

section Bfs
open Classical
variable {M : Type} [Inhabited M] (m : CMon M) (su : M → M)
variable {n rt : Nat} {q dep : Nat → Nat} (T : RT n rt q dep) {H : Nat → List Int} (HO : HeadsOk n rt q H)

/-- The invariant of the breadth-first pass: popped vertices `pl`, queue `Q` of `(x, parent, U x)`, results `dpf`. -/
structure BfsInv (n rt : Nat) (q dep : Nat → Nat) (H : Nat → List Int) (pl : List Nat) (Q : List (Int × Int × M))
    (dpf : Array M) : Prop where
  plnd : pl.Nodup
  pllt : ∀ x ∈ pl, x < n
  qe : ∀ e ∈ Q, 0 ≤ e.1 ∧ e.1 < n ∧ e.2.1 = parI rt q e.1.toNat ∧ e.2.2 = U' m su n rt q dep H e.1.toNat
  qnd : (Q.map (·.1)).Nodup
  qdisj : ∀ e ∈ Q, e.1.toNat ∉ pl
  closed : ∀ x ∈ pl, ∀ w ∈ kids rt q H x, w.toNat ∈ pl ∨ w ∈ Q.map (·.1)
  qpar : ∀ e ∈ Q, e.1.toNat ≠ rt → q e.1.toNat ∈ pl
  plpar : ∀ x ∈ pl, x ≠ rt → q x ∈ pl
  root : rt ∈ pl ∨ (pl = [] ∧ Q = [((rt : Int), -1, m.e)])
  size : dpf.size = n
  vroot : dpf[rt]! = Full m su n rt q dep H rt
  vals : ∀ x ∈ pl, dpf[x]! = Full m su n rt q dep H x

/-- The measure: the vertices of the subtrees of the queued vertices. -/
noncomputable def qmeasure (n rt : Nat) (q : Nat → Nat) (Q : List (Int × Int × M)) : Nat :=
  (Q.map fun e => sz n rt q e.1.toNat).sum

include T HO

theorem bfs_pop {pl : List Nat} {e : Int × Int × M} {tail : List (Int × Int × M)} {dpf dpf' : Array M}
    (I : BfsInv m su n rt q dep H pl (e :: tail) dpf) (hsz : dpf'.size = n)
    (hsame : ∀ y : Nat, y ≠ e.1.toNat → dpf'[y]! = dpf[y]!)
    (hx : dpf'[e.1.toNat]! = Full m su n rt q dep H e.1.toNat) :
    BfsInv m su n rt q dep H (pl ++ [e.1.toNat])
      (tail ++ (kids rt q H e.1.toNat).map fun c => (c, (e.1.toNat : Int), U' m su n rt q dep H c.toNat)) dpf' ∧
    qmeasure n rt q (tail ++ (kids rt q H e.1.toNat).map fun c => (c, (e.1.toNat : Int), U' m su n rt q dep H c.toNat)) + 1 =
      qmeasure n rt q (e :: tail) := by
  set x := e.1.toNat with hxdef
  obtain ⟨e0, en, ep, ev⟩ := I.qe e List.mem_cons_self
  have hxn : x < n := by omega
  have hxpl : x ∉ pl := I.qdisj e List.mem_cons_self
  have hqnd := I.qnd; simp only [List.map_cons, List.nodup_cons] at hqnd
  have hkn : (kids rt q H x).Nodup := (HO.nodup x hxn).filter _
  -- a child of `x` was not seen: its parent `x` is not popped
  have hknew : ∀ c ∈ kids rt q H x, c.toNat ∉ pl ∧ c ∉ tail.map (·.1) ∧ c.toNat ≠ x := by
    intro c hc
    obtain ⟨c0, cn, cr, cq⟩ := (kid_iff T HO hxn c).1 hc
    refine ⟨fun h => hxpl (cq ▸ I.plpar _ h cr), fun h => ?_, ?_⟩
    · obtain ⟨e', he', rfl⟩ := List.mem_map.1 h
      exact hxpl (cq ▸ I.qpar e' (List.mem_cons_of_mem _ he') cr)
    · intro h; have := (kid_dep T HO hxn hc).2; rw [h] at this; omega
  have hxroot : x = rt → pl = [] ∨ True := fun _ => Or.inr trivial
  refine ⟨{ plnd := ?_, pllt := ?_, qe := ?_, qnd := ?_, qdisj := ?_, closed := ?_, qpar := ?_, plpar := ?_,
            root := ?_, size := hsz, vroot := ?_, vals := ?_ }, ?_⟩
  · exact List.nodup_append.2 ⟨I.plnd, List.nodup_singleton _, by
      intro a ha b hb; simp at hb; subst hb; intro h; subst h; exact hxpl ha⟩
  · intro y hy; rcases List.mem_append.1 hy with h | h
    · exact I.pllt y h
    · simp at h; rw [h]; exact hxn
  · intro e' he'
    rcases List.mem_append.1 he' with h | h
    · exact I.qe e' (List.mem_cons_of_mem _ h)
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 h
      obtain ⟨c0, cn, cr, cq⟩ := (kid_iff T HO hxn c).1 hc
      exact ⟨c0, by omega, by simp [parI, cr, cq], rfl⟩
  · rw [List.map_append, List.nodup_append]
    refine ⟨hqnd.2, ?_, ?_⟩
    · rw [List.map_map]; simpa [Function.comp_def] using hkn
    · intro a ha b hb hab; subst hab
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 (by simpa [List.map_map, Function.comp_def] using hb :
        a ∈ (kids rt q H x).map id)
      exact (hknew c (by simpa using hc)).2.1 ha
  · intro e' he'
    simp only [List.mem_append, List.mem_singleton, not_or]
    rcases List.mem_append.1 he' with h | h
    · refine ⟨I.qdisj e' (List.mem_cons_of_mem _ h), fun h' => hqnd.1 ?_⟩
      have := (I.qe e' (List.mem_cons_of_mem _ h)).1
      have : e'.1 = e.1 := by omega
      rw [← this]; exact List.mem_map.2 ⟨e', h, rfl⟩
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 h
      exact ⟨(hknew c hc).1, (hknew c hc).2.2⟩
  · intro y hy w hw
    rcases List.mem_append.1 hy with h | h
    · rcases I.closed y h w hw with h' | h'
      · exact Or.inl (List.mem_append_left _ h')
      · simp only [List.map_cons, List.mem_cons] at h'
        rcases h' with h' | h'
        · left; simp; omega
        · right; rw [List.map_append]; exact List.mem_append_left _ h'
    · simp at h; subst h
      right; rw [List.map_append, List.map_map]; apply List.mem_append_right
      simpa [Function.comp_def] using hw
  · intro e' he' hr
    rcases List.mem_append.1 he' with h | h
    · exact List.mem_append_left _ (I.qpar e' (List.mem_cons_of_mem _ h) hr)
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 h
      obtain ⟨c0, cn, cr, cq⟩ := (kid_iff T HO hxn c).1 hc
      simp [cq]
  · intro y hy hr
    rcases List.mem_append.1 hy with h | h
    · exact List.mem_append_left _ (I.plpar y h hr)
    · simp at h; subst h; exact List.mem_append_left _ (I.qpar e List.mem_cons_self hr)
  · left
    rcases I.root with h | ⟨h1, h2⟩
    · exact List.mem_append_left _ h
    · simp only [List.cons.injEq] at h2; rw [hxdef, h2.1]; simp
  · by_cases hr : rt = x
    · calc dpf'[rt]! = dpf'[x]! := by rw [hr]
        _ = Full m su n rt q dep H x := hx
        _ = Full m su n rt q dep H rt := by rw [← hr]
    · rw [hsame rt hr]; exact I.vroot
  · intro y hy
    rcases List.mem_append.1 hy with h | h
    · have : y ≠ x := fun e' => hxpl (e' ▸ h)
      rw [hsame y this]; exact I.vals y h
    · simp at h; rw [h]; exact hx
  · unfold qmeasure
    rw [List.map_append, List.sum_append, List.map_cons, List.sum_cons, List.map_map,
      sz_eq T HO hxn]
    simp [Function.comp_def]; omega

theorem bfs_init {dpf : Array M} (hsz : dpf.size = n) (hv : dpf[rt]! = Full m su n rt q dep H rt) :
    BfsInv m su n rt q dep H [] [((rt : Int), -1, m.e)] dpf where
  plnd := List.nodup_nil
  pllt := by simp
  qe := by
    intro e he; simp at he; subst he
    exact ⟨by omega, by have := T.root_lt; omega, by simp [parI], by simp [U'_root m su T HO]⟩
  qnd := by simp
  qdisj := by simp
  closed := by simp
  qpar := by intro e he hr; simp at he; subst he; simp at hr
  plpar := by simp
  root := Or.inr ⟨rfl, rfl⟩
  size := hsz
  vroot := hv
  vals := by simp

theorem bfs_done {pl : List Nat} {dpf : Array M} (I : BfsInv m su n rt q dep H pl [] dpf) :
    ∀ x, x < n → dpf[x]! = Full m su n rt q dep H x := by
  have hrt : rt ∈ pl := by
    rcases I.root with h | ⟨_, h⟩
    · exact h
    · simp at h
  suffices ∀ k x, x < n → dep x = k → x ∈ pl by
    intro x hx; exact I.vals x (this _ x hx rfl)
  intro k
  induction k with
  | zero => intro x hx hk; rw [eq_root_of_d T hx hk]; exact hrt
  | succ k ih =>
    intro x hx hk
    have hxr : x ≠ rt := by rintro rfl; rw [T.root_d] at hk; omega
    have hp := ih (q x) (T.par_lt x hx hxr) (by have := T.par_d x hx hxr; omega)
    have hk' : (x : Int) ∈ kids rt q H (q x) :=
      (kid_iff T HO (T.par_lt x hx hxr) x).2 ⟨by omega, by simpa using hx, by simpa using hxr, by simp⟩
    rcases I.closed (q x) hp x hk' with h | h
    · simpa using h
    · simp at h

end Bfs

end Proofs.TreeMetric
