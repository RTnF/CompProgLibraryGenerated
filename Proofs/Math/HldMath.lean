import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Rooted trees for the heavy-light decomposition (library/tree/hld.hpp)

A rooted tree on `0 .. n-1` is given by a parent function `p` (with `p root = root`) and a depth `d` that grows by one
from parent to child. `Desc v w`: `w` is in the subtree of `v` (`v` is reached from `w` by following parents).
`sz v`: the number of vertices in the subtree of `v`.
-/

namespace Proofs.HldMath

/-- A rooted tree on `0 .. n-1`. -/
structure Rooted (n root : Nat) (p d : Nat → Nat) : Prop where
  root_lt : root < n
  p_lt : ∀ v < n, p v < n
  p_root : p root = root
  d_root : d root = 0
  d_succ : ∀ v < n, v ≠ root → d v = d (p v) + 1

variable {n root : Nat} {p d : Nat → Nat}

/-- `c` is a child of `v`. -/
def Child (root : Nat) (p : Nat → Nat) (v c : Nat) : Prop := c ≠ root ∧ p c = v

/-- The `k`-th ancestor. -/
def anc (p : Nat → Nat) : Nat → Nat → Nat
  | 0, w => w
  | k + 1, w => p (anc p k w)

theorem anc_succ' (k w : Nat) : anc p (k + 1) w = p (anc p k w) := rfl

theorem anc_succ (k w : Nat) : anc p (k + 1) w = anc p k (p w) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [anc_succ', ih, anc_succ']

theorem anc_add (a b w : Nat) : anc p (a + b) w = anc p a (anc p b w) := by
  induction a with
  | zero => simp [anc]
  | succ a ih => rw [show a + 1 + b = (a + b) + 1 by omega, anc_succ', ih, anc_succ']

/-- `w` is in the subtree of `v`. -/
def Desc (p : Nat → Nat) (v w : Nat) : Prop := ∃ k, anc p (k) w = v

theorem desc_refl (v : Nat) : Desc p v v := ⟨0, rfl⟩

theorem desc_parent {v w : Nat} (h : Desc p v (p w)) : Desc p v w := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k + 1, by rw [anc_succ]; exact hk⟩

theorem iterate_lt (T : Rooted n root p d) (k : Nat) {w : Nat} (hw : w < n) : anc p (k) w < n := by
  induction k with
  | zero => exact hw
  | succ k ih => rw [anc_succ']; exact T.p_lt _ ih

/-- Following `k` parents from a vertex of depth at least `k` lowers the depth by `k`. -/
theorem d_iterate (T : Rooted n root p d) {w : Nat} (hw : w < n) (k : Nat) (hk : k ≤ d w) :
    d (anc p (k) w) + k = d w := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [anc_succ']
    have h1 := ih (by omega)
    have hlt := iterate_lt T k hw
    have hne : anc p (k) w ≠ root := by
      intro e; rw [e, T.d_root] at h1; omega
    have := T.d_succ _ hlt hne
    omega

theorem iterate_root (T : Rooted n root p d) (k : Nat) : anc p (k) root = root := by
  induction k with
  | zero => rfl
  | succ k ih => rw [anc_succ', ih, T.p_root]

/-- The ancestor at depth zero is the root. -/
theorem iterate_depth (T : Rooted n root p d) {w : Nat} (hw : w < n) : anc p (d w) w = root := by
  by_contra hne
  have h := d_iterate T hw (d w) (Nat.le_refl _)
  have hlt := iterate_lt T (d w) hw
  have := T.d_succ _ hlt hne
  omega

theorem desc_root (T : Rooted n root p d) {w : Nat} (hw : w < n) : Desc p root w := ⟨d w, iterate_depth T hw⟩

/-- A descendant is at least as deep, and the path to it has length `d w - d v`. -/
theorem desc_depth (T : Rooted n root p d) {v w : Nat} (hw : w < n) (h : Desc p v w) :
    d v ≤ d w ∧ anc p (d w - d v) w = v := by
  obtain ⟨k, hk⟩ := h
  by_cases hkd : k ≤ d w
  · have := d_iterate T hw k hkd
    rw [hk] at this
    refine ⟨by omega, ?_⟩
    rw [show d w - d v = k by omega, hk]
  · -- beyond the root the iterates stay at the root
    have e : anc p (k) w = anc p (k - d w) (anc p (d w) w) := by
      rw [← anc_add]; congr 1; omega
    rw [iterate_depth T hw, iterate_root T] at e
    rw [hk] at e
    subst e
    rw [T.d_root]
    exact ⟨Nat.zero_le _, by simpa using iterate_depth T hw⟩

theorem desc_unique (T : Rooted n root p d) {v v' w : Nat} (hw : w < n) (h : Desc p v w) (h' : Desc p v' w)
    (hd : d v = d v') : v = v' := by
  have a := (desc_depth T hw h).2
  have b := (desc_depth T hw h').2
  rw [hd] at a
  exact a.symm.trans b

theorem desc_lt (T : Rooted n root p d) {v w : Nat} (hw : w < n) (h : Desc p v w) : v < n := by
  obtain ⟨k, rfl⟩ := h; exact iterate_lt T k hw

theorem desc_trans {u v w : Nat} (h1 : Desc p u v) (h2 : Desc p v w) : Desc p u w := by
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  exact ⟨a + b, by rw [anc_add, hb, ha]⟩

/-- A proper descendant of `v` lies under exactly one child of `v`. -/
theorem desc_child (T : Rooted n root p d) {v w : Nat} (hw : w < n) (h : Desc p v w) (hne : w ≠ v) :
    ∃ c, Child root p v c ∧ Desc p c w := by
  obtain ⟨hdv, hk⟩ := desc_depth T hw h
  have hlt : d v < d w := by
    rcases Nat.lt_or_eq_of_le hdv with h1 | h1
    · exact h1
    · rw [h1, Nat.sub_self] at hk; exact absurd hk.symm (Ne.symm hne)
  let c := anc p (d w - d v - 1) w
  have hc : p c = v := by
    show p (anc p (d w - d v - 1) w) = v
    rw [← anc_succ' (p := p), show d w - d v - 1 + 1 = d w - d v by omega, hk]
  have hcroot : c ≠ root := by
    intro e
    have := d_iterate T hw (d w - d v - 1) (by omega)
    show False
    simp only [c] at e
    rw [e, T.d_root] at this
    omega
  exact ⟨c, ⟨hcroot, hc⟩, ⟨d w - d v - 1, rfl⟩⟩

theorem child_desc {v c w : Nat} (hc : Child root p v c) (h : Desc p c w) : Desc p v w :=
  desc_trans ⟨1, hc.2⟩ h

theorem child_depth (T : Rooted n root p d) {v c : Nat} (hc : Child root p v c) (hcn : c < n) : d c = d v + 1 := by
  rw [T.d_succ c hcn hc.1, hc.2]

open Classical in
/-- The size of the subtree of `v`. -/
noncomputable def sz (n : Nat) (p : Nat → Nat) (v : Nat) : Nat := (List.range n).countP (fun w => decide (Desc p v w))

open Classical in
/-- The children of `v`, in increasing order. -/
noncomputable def kids (n root : Nat) (p : Nat → Nat) (v : Nat) : List Nat :=
  (List.range n).filter (fun c => decide (Child root p v c))

theorem sum_map_add {β : Type} (l : List β) (f g : β → Nat) :
    (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem sum_map_zero {β : Type} (l : List β) (f : β → Nat) (h : ∀ x ∈ l, f x = 0) : (l.map f).sum = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem countP_sum {β : Type} (l : List β) (q : β → Bool) : l.countP q = (l.map (fun w => if q w then 1 else 0)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.countP_cons, List.map_cons, List.sum_cons, ih]; omega

theorem sum_countP_swap {α β : Type} (K : List α) (l : List β) (P : α → β → Bool) :
    (K.map (fun c => l.countP (P c))).sum = (l.map (fun w => K.countP (fun c => P c w))).sum := by
  induction K with
  | nil => simp only [List.map_nil, List.sum_nil, List.countP_nil]; exact (sum_map_zero l _ (fun _ _ => rfl)).symm
  | cons c K ih =>
    simp only [List.map_cons, List.sum_cons, List.countP_cons]
    rw [ih, countP_sum l (P c), ← sum_map_add]
    congr 1; apply List.map_congr_left; intro x _; omega

theorem sum_indicator_eq_one (l : List Nat) (hl : l.Nodup) {v : Nat} (hv : v ∈ l) :
    (l.map (fun w => if w = v then 1 else 0)).sum = 1 := by
  induction l with
  | nil => simp at hv
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.sum_cons]
    by_cases h : a = v
    · subst h
      have : (l.map (fun w => if w = a then 1 else 0)).sum = 0 := by
        apply sum_map_zero
        intro w hw
        have : w ≠ a := fun e => hl.1 (e ▸ hw)
        simp [this]
      rw [this]; simp
    · have hv' : v ∈ l := by
        rcases List.mem_cons.mp hv with e | e
        · exact absurd e.symm h
        · exact e
      rw [if_neg h, ih hl.2 hv']

open Classical in
/-- The subtree of `v` is `v` and the subtrees of its children. -/
theorem sz_succ (T : Rooted n root p d) {v : Nat} (hv : v < n) :
    sz n p v = 1 + ((kids n root p v).map (sz n p)).sum := by
  have hkey : ∀ w ∈ List.range n, (if decide (Desc p v w) then 1 else 0) =
      (if w = v then 1 else 0) + (kids n root p v).countP (fun c => decide (Desc p c w)) := by
    intro w hw
    rw [List.mem_range] at hw
    unfold kids
    rw [List.countP_filter]
    by_cases hwv : w = v
    · subst hwv
      rw [List.countP_eq_zero.mpr]
      · simp [desc_refl]
      · intro c _
        simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
        intro hd hc
        have h1 := (desc_depth T hw hd).1
        have := child_depth T hc (desc_lt T hw hd)
        omega
    · by_cases hd : Desc p v w
      · obtain ⟨c, hc, hcw⟩ := desc_child T hw hd hwv
        have hcn : c < n := desc_lt T hw hcw
        simp only [hd, decide_true, if_true, hwv, if_false, Nat.zero_add]
        -- exactly one child is an ancestor of `w`
        have : (List.range n).countP (fun x => decide (Desc p x w) && decide (Child root p v x)) =
            (List.range n).countP (fun x => decide (x = c)) := by
          apply List.countP_congr
          intro x hx
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          constructor
          · rintro ⟨h1, h2⟩
            exact desc_unique T hw h1 hcw (by rw [child_depth T h2 (desc_lt T hw h1), child_depth T hc hcn])
          · rintro rfl; exact ⟨hcw, hc⟩
        rw [this, countP_sum]
        simp only [decide_eq_true_eq]
        exact (sum_indicator_eq_one _ List.nodup_range (List.mem_range.mpr hcn)).symm
      · simp only [hd, decide_false, Bool.false_eq_true, if_false, hwv, Nat.zero_add]
        rw [List.countP_eq_zero.mpr]
        intro c _
        simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
        intro hcw hc
        exact hd (child_desc hc hcw)
  unfold sz
  rw [sum_countP_swap, countP_sum, List.map_congr_left hkey, sum_map_add,
    sum_indicator_eq_one _ List.nodup_range (List.mem_range.mpr hv)]

/-- The total weight of the elements before `x`. -/
def offL (f : Nat → Nat) (l : List Nat) (x : Nat) : Nat := ((l.takeWhile (fun y => y != x)).map f).sum

theorem offL_le (f : Nat → Nat) (l : List Nat) {x : Nat} (hx : x ∈ l) : offL f l x + f x ≤ (l.map f).sum := by
  induction l with
  | nil => simp at hx
  | cons a t ih =>
    unfold offL
    by_cases ha : a = x
    · subst ha; simp
    · have hxt : x ∈ t := by
        rcases List.mem_cons.mp hx with e | e
        · exact absurd e.symm ha
        · exact e
      have := ih hxt
      unfold offL at this
      have hb : (a != x) = true := by simpa using ha
      simp only [List.takeWhile_cons, hb, ite_true, List.map_cons, List.sum_cons]
      omega

theorem offL_disj (f : Nat → Nat) (l : List Nat) (hl : l.Nodup) {x y : Nat} (hx : x ∈ l) (hy : y ∈ l)
    (hxy : x ≠ y) : offL f l x + f x ≤ offL f l y ∨ offL f l y + f y ≤ offL f l x := by
  induction l with
  | nil => simp at hx
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    unfold offL
    by_cases hax : a = x
    · subst hax
      left
      have hyt : y ∈ t := by
        rcases List.mem_cons.mp hy with e | e
        · exact absurd e.symm hxy
        · exact e
      have hay : a ≠ y := hxy
      simp [List.takeWhile_cons, hay]
    · by_cases hay : a = y
      · subst hay
        right
        simp [List.takeWhile_cons, hax]
      · have hxt : x ∈ t := by
          rcases List.mem_cons.mp hx with e | e
          · exact absurd e.symm hax
          · exact e
        have hyt : y ∈ t := by
          rcases List.mem_cons.mp hy with e | e
          · exact absurd e.symm hay
          · exact e
        have := ih hl.2 hxt hyt
        unfold offL at this
        have hbx : (a != x) = true := by simpa using hax
        have hby : (a != y) = true := by simpa using hay
        simp only [List.takeWhile_cons, hbx, hby, ite_true, List.map_cons, List.sum_cons]
        omega

/-- The children in their visiting order `O v`: a duplicate-free list of exactly the children. -/
structure ChildOrder (n root : Nat) (p : Nat → Nat) (O : Nat → List Nat) : Prop where
  nodup : ∀ v < n, (O v).Nodup
  mem : ∀ v < n, ∀ c, c ∈ O v ↔ c ∈ kids n root p v

theorem mem_kids_iff {v c : Nat} : c ∈ kids n root p v ↔ c < n ∧ Child root p v c := by
  unfold kids; simp [List.mem_filter, List.mem_range]

theorem sum_order (T : Rooted n root p d) {O : Nat → List Nat} (hO : ChildOrder n root p O) {v : Nat} (hv : v < n) :
    ((O v).map (sz n p)).sum + 1 = sz n p v := by
  have hperm : (O v).Perm (kids n root p v) :=
    (List.perm_ext_iff_of_nodup (hO.nodup v hv) (List.Nodup.filter _ List.nodup_range)).mpr (hO.mem v hv)
  rw [hperm.map (sz n p) |>.sum_eq, sz_succ T hv]; omega

/-- Positions given by "parent + 1 + the sizes of the earlier children" map each subtree injectively onto
`[f v, f v + sz v)`. -/
theorem block (T : Rooted n root p d) {O : Nat → List Nat} (hO : ChildOrder n root p O) (f : Nat → Nat)
    (hrel : ∀ c < n, c ≠ root → f c = f (p c) + 1 + offL (sz n p) (O (p c)) c) :
    ∀ v < n, (∀ w < n, Desc p v w → f v ≤ f w ∧ f w < f v + sz n p v) ∧
      (∀ w1 < n, ∀ w2 < n, Desc p v w1 → Desc p v w2 → f w1 = f w2 → w1 = w2) := by
  intro v
  induction h : sz n p v using Nat.strong_induction_on generalizing v with
  | _ m ih =>
    intro hv
    have hsum := sum_order T hO hv
    -- facts about a child `c` of `v`
    have hchild : ∀ c, Child root p v c → c < n →
        c ∈ O v ∧ sz n p c < m ∧ f c = f v + 1 + offL (sz n p) (O v) c ∧
        offL (sz n p) (O v) c + sz n p c + 1 ≤ m := by
      intro c hc hcn
      have hcO : c ∈ O v := (hO.mem v hv c).mpr (mem_kids_iff.mpr ⟨hcn, hc⟩)
      have hle := offL_le (sz n p) (O v) hcO
      refine ⟨hcO, by omega, by rw [hrel c hcn hc.1, hc.2], by omega⟩
    refine ⟨fun w hw hvw => ?_, fun w1 hw1 w2 hw2 h1 h2 he => ?_⟩
    · by_cases hwv : w = v
      · subst hwv; omega
      · obtain ⟨c, hc, hcw⟩ := desc_child T hw hvw hwv
        have hcn := desc_lt T hw hcw
        obtain ⟨hcO, hlt, hfc, hoff⟩ := hchild c hc hcn
        have := (ih _ hlt c rfl hcn).1 w hw hcw
        omega
    · -- the vertex itself is first, the subtrees of the children follow in disjoint blocks
      have hpos : ∀ w < n, Desc p v w → w ≠ v → ∃ c, Child root p v c ∧ c < n ∧ Desc p c w ∧
          f c ≤ f w ∧ f w < f c + sz n p c := by
        intro w hw hvw hwv
        obtain ⟨c, hc, hcw⟩ := desc_child T hw hvw hwv
        have hcn := desc_lt T hw hcw
        obtain ⟨-, hlt, -, -⟩ := hchild c hc hcn
        exact ⟨c, hc, hcn, hcw, (ih _ hlt c rfl hcn).1 w hw hcw⟩
      by_cases e1 : w1 = v <;> by_cases e2 : w2 = v
      · rw [e1, e2]
      · obtain ⟨c, hc, hcn, -, hf, -⟩ := hpos w2 hw2 h2 e2
        obtain ⟨-, -, hfc, -⟩ := hchild c hc hcn
        subst e1; omega
      · obtain ⟨c, hc, hcn, -, hf, -⟩ := hpos w1 hw1 h1 e1
        obtain ⟨-, -, hfc, -⟩ := hchild c hc hcn
        subst e2; omega
      · obtain ⟨c1, hc1, hc1n, hd1, hf1, hf1'⟩ := hpos w1 hw1 h1 e1
        obtain ⟨c2, hc2, hc2n, hd2, hf2, hf2'⟩ := hpos w2 hw2 h2 e2
        obtain ⟨hO1, hlt1, hfc1, -⟩ := hchild c1 hc1 hc1n
        obtain ⟨hO2, -, hfc2, -⟩ := hchild c2 hc2 hc2n
        by_cases hcc : c1 = c2
        · subst hcc; exact (ih _ hlt1 c1 rfl hc1n).2 w1 hw1 w2 hw2 hd1 hd2 he
        · exfalso
          rcases offL_disj (sz n p) (O v) (hO.nodup v hv) hO1 hO2 hcc with h | h <;> omega

open Classical in
theorem sz_root (T : Rooted n root p d) : sz n p root = n := by
  unfold sz
  rw [List.countP_eq_length.mpr (fun w hw => by simpa using desc_root T (List.mem_range.mp hw))]
  simp

/-- An injective map of `0 .. n-1` into itself is onto. -/
theorem onto_of_inj (f : Nat → Nat) (hlt : ∀ v < n, f v < n) (hinj : ∀ v < n, ∀ w < n, f v = f w → v = w) :
    ∀ x < n, ∃ v < n, f v = x := by
  classical
  have himg : (Finset.range n).image f = Finset.range n := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_range.mpr (hlt v (Finset.mem_range.mp hv))
    · rw [Finset.card_image_of_injOn (fun v hv w hw e => hinj v (by simpa using hv) w (by simpa using hw) e)]
  intro x hx
  have : x ∈ (Finset.range n).image f := by rw [himg]; exact Finset.mem_range.mpr hx
  obtain ⟨v, hv, e⟩ := Finset.mem_image.mp this
  exact ⟨v, Finset.mem_range.mp hv, e⟩

/-- The positions form a permutation of `0 .. n-1` whose restriction to each subtree is onto its interval. -/
theorem positions (T : Rooted n root p d) {O : Nat → List Nat} (hO : ChildOrder n root p O) (f : Nat → Nat)
    (hroot : f root = 0) (hrel : ∀ c < n, c ≠ root → f c = f (p c) + 1 + offL (sz n p) (O (p c)) c) :
    (∀ v < n, f v < n) ∧ (∀ v < n, ∀ w < n, f v = f w → v = w) ∧ (∀ x < n, ∃ v < n, f v = x) ∧
    (∀ v < n, ∀ w < n, Desc p v w ↔ (f v ≤ f w ∧ f w < f v + sz n p v)) := by
  have hB := block T hO f hrel
  have hr := T.root_lt
  have hlt : ∀ v < n, f v < n := fun v hv => by
    have := ((hB root hr).1 v hv (desc_root T hv)).2; rw [hroot, sz_root T] at this; omega
  have hinj : ∀ v < n, ∀ w < n, f v = f w → v = w := fun v hv w hw e =>
    (hB root hr).2 v hv w hw (desc_root T hv) (desc_root T hw) e
  refine ⟨hlt, hinj, onto_of_inj f hlt hinj, fun v hv w hw => ⟨(hB v hv).1 w hw, fun ⟨h1, h2⟩ => ?_⟩⟩
  -- the subtree of `v` already fills its interval, so `w` is in it
  have hsub : ∀ x, f v ≤ x → x < f v + sz n p v → ∃ u < n, Desc p v u ∧ f u = x := by
    classical
    let L := (List.range n).filter (fun u => decide (Desc p v u))
    have hLlen : L.length = sz n p v := by simp only [L, sz]; rw [List.countP_eq_length_filter]
    have hLnd : L.Nodup := List.Nodup.filter _ List.nodup_range
    have hmemL : ∀ u, u ∈ L ↔ u < n ∧ Desc p v u := by intro u; simp [L]
    have himg : L.toFinset.image (fun u => f u - f v) = Finset.range (sz n p v) := by
      apply Finset.eq_of_subset_of_card_le
      · intro y hy
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hy
        rw [List.mem_toFinset, hmemL] at hu
        have := (hB v hv).1 u hu.1 hu.2
        exact Finset.mem_range.mpr (by omega)
      · rw [Finset.card_image_of_injOn (fun a ha b hb e => by
          rw [Finset.mem_coe, List.mem_toFinset, hmemL] at ha hb
          have h1 := (hB v hv).1 a ha.1 ha.2
          have h2 := (hB v hv).1 b hb.1 hb.2
          exact hinj a ha.1 b hb.1 (by omega)), List.toFinset_card_of_nodup hLnd, hLlen]
        simp
    intro x hx1 hx2
    have : x - f v ∈ L.toFinset.image (fun u => f u - f v) := by rw [himg]; exact Finset.mem_range.mpr (by omega)
    obtain ⟨u, hu, e⟩ := Finset.mem_image.mp this
    rw [List.mem_toFinset, hmemL] at hu
    have := (hB v hv).1 u hu.1 hu.2
    exact ⟨u, hu.1, hu.2, by omega⟩
  obtain ⟨u, hu, hvu, e⟩ := hsub (f w) h1 h2
  rw [← hinj u hu w hw e]; exact hvu

end Proofs.HldMath
