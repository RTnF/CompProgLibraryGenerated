import Proofs.Math.TreeMetric

/-! # Rerooting a tree (`Tree<Cost, E>`, library/tree/tree.hpp)

`reroot`: a tree presented at the root `r` has a presentation at every vertex `s` with the same adjacency and the
same edge costs. Consequently the distance `D` (the weight of the simple walk) does not depend on the
presentation (`D_eq`). The parent of `v` in the new presentation is the second vertex of the simple walk from `v`
to `s`. -/

namespace Proofs.TreeMetric

set_option linter.unusedSectionVars false

section
variable {n r : Nat} {p d : Nat → Nat} (T : RT n r p d)
include T

/-- The cost of an edge does not depend on its direction. -/
theorem wt_symm (c : Nat → Int) {v w : Nat} (h : Adj n r p v w) : wt r p c v w = wt r p c w v := by
  obtain ⟨hv, hw, h'⟩ := h
  unfold wt
  rcases h' with h' | h'
  · have : ¬ (v ≠ r ∧ p v = w) := by
      rintro ⟨h1, h2⟩
      have := T.par_d v hv h1; have := T.par_d w hw h'.1; rw [h2] at *; rw [h'.2] at *; omega
    simp only [h', this, ne_eq, not_false_eq_true, and_self, ite_true, ite_false]
  · have : ¬ (w ≠ r ∧ p w = v) := by
      rintro ⟨h1, h2⟩
      have := T.par_d v hv h'.1; have := T.par_d w hw h1; rw [h2] at *; rw [← h'.2] at *; omega
    have h2 : (v ≠ r ∧ p v = w) := ⟨h'.1, h'.2.symm⟩
    rw [ite_eq_right_of_eq_false _ _ (eq_false this), ite_eq_left_of_eq_true _ _ (eq_true h2)]

omit T in
theorem wsum_congr {R : Nat → Nat → Prop} (f g : Nat → Nat → Int) (hfg : ∀ v w, R v w → f v w = g v w) :
    ∀ (l : List Nat), List.IsChain R l → wsum f l = wsum g l
  | [] , _ => rfl
  | [_], _ => rfl
  | x :: y :: t, h => by
    rw [List.isChain_cons_cons] at h
    simp only [wsum]; rw [hfg x y h.1, wsum_congr f g hfg (y :: t) h.2]

/-- The tail of the chosen simple walk from `v` to `s`. -/
noncomputable def rtail (s : Nat) (hs : s < n) (v : Nat) : List Nat :=
  if hv : v < n then Classical.choose (walk_exists T hv hs) else []

theorem rtail_spec {s : Nat} (hs : s < n) {v : Nat} (hv : v < n) : SWalk (Adj n r p) v s (v :: rtail T s hs v) := by
  unfold rtail; rw [dif_pos hv]; exact Classical.choose_spec (walk_exists T hv hs)

/-- The tail of any simple walk from `v` to `s` is the chosen one. -/
theorem rtail_eq {s : Nat} (hs : s < n) {v : Nat} (hv : v < n) {t : List Nat} (h : SWalk (Adj n r p) v s (v :: t)) :
    rtail T s hs v = t :=
  walk_unique T _ _ v s (rtail_spec T hs hv) h

noncomputable def rpar (s : Nat) (hs : s < n) (v : Nat) : Nat := (rtail T s hs v).head?.getD s

noncomputable def rdep (s : Nat) (hs : s < n) (v : Nat) : Nat := (rtail T s hs v).length

theorem rtail_nil {s : Nat} (hs : s < n) : rtail T s hs s = [] :=
  rtail_eq T hs hs ⟨rfl, rfl, List.isChain_singleton _, List.nodup_singleton _⟩

theorem rtail_cons {s : Nat} (hs : s < n) {v : Nat} (hv : v < n) (hne : v ≠ s) :
    ∃ t, rtail T s hs v = rpar T s hs v :: t ∧ rtail T s hs (rpar T s hs v) = t ∧
      Adj n r p v (rpar T s hs v) := by
  have h := rtail_spec T hs hv
  cases ht : rtail T s hs v with
  | nil => rw [ht] at h; exact absurd (swalk_nil h) hne
  | cons w t =>
    rw [ht] at h
    have hw : rpar T s hs v = w := by simp [rpar, ht]
    rw [hw]
    exact ⟨t, rfl, rtail_eq T hs (List.isChain_cons_cons.1 h.chain).1.2.1 (swalk_tail h),
      (List.isChain_cons_cons.1 h.chain).1⟩

/-- The presentation at `s`. -/
theorem reroot_RT {s : Nat} (hs : s < n) : RT n s (rpar T s hs) (rdep T s hs) where
  root_lt := hs
  root_d := by simp [rdep, rtail_nil T hs]
  par_lt := fun v hv hne => (rtail_cons T hs hv hne).choose_spec.2.2.2.1
  par_d := fun v hv hne => by
    obtain ⟨t, h1, h2, _⟩ := rtail_cons T hs hv hne
    simp [rdep, h1, h2]

/-- The new presentation has the same adjacency. -/
theorem reroot_adj {s : Nat} (hs : s < n) (v w : Nat) : Adj n s (rpar T s hs) v w ↔ Adj n r p v w := by
  constructor
  · rintro ⟨hv, hw, h⟩
    rcases h with h | h
    · rw [← h.2]; exact adj_symm T (rtail_cons T hs hw h.1).choose_spec.2.2
    · rw [h.2]; exact (rtail_cons T hs hv h.1).choose_spec.2.2
  · intro hadj
    have hv := hadj.1; have hw := hadj.2.1
    refine ⟨hv, hw, ?_⟩
    have Pv := rtail_spec T hs hv
    by_cases hmem : w ∈ v :: rtail T s hs v
    · right
      have hwv : w ≠ v := (adj_ne T hadj).symm
      have hmem' : w ∈ rtail T s hs v := by
        rcases List.mem_cons.1 hmem with e | e
        · exact absurd e hwv
        · exact e
      have hvs : v ≠ s := by
        intro e; subst e; exact absurd hmem' (by rw [rtail_nil T hs]; simp)
      refine ⟨hvs, ?_⟩
      obtain ⟨a, b, hab⟩ := List.append_of_mem hmem'
      -- the prefix `v :: a ++ [w]` is a simple walk from `v` to `w`, as is `[v, w]`
      have hpre : (v :: a ++ [w]) <+: (v :: rtail T s hs v) := ⟨b, by rw [hab]; simp⟩
      have W1 : SWalk (Adj n r p) v w (v :: (a ++ [w])) :=
        ⟨rfl, by rw [← List.cons_append]; exact List.getLast?_concat .., Pv.chain.prefix hpre,
          Pv.nodup.sublist hpre.sublist⟩
      have W2 : SWalk (Adj n r p) v w [v, w] :=
        ⟨rfl, rfl, List.isChain_cons_cons.2 ⟨hadj, List.isChain_singleton _⟩,
          List.nodup_cons.2 ⟨by simp [hwv.symm], List.nodup_singleton _⟩⟩
      have := walk_unique T _ _ v w W1 W2
      have ha : a = [] := by
        cases a with
        | nil => rfl
        | cons x a => simp at this
      have : rtail T s hs v = w :: b := by rw [hab, ha]; rfl
      simp [rpar, this]
    · left
      have hws : w ≠ s := by
        intro e; subst e; exact hmem (last_mem Pv.last)
      refine ⟨hws, ?_⟩
      have W : SWalk (Adj n r p) w s (w :: v :: rtail T s hs v) :=
        ⟨rfl, by simpa [List.getLast?_cons_cons] using Pv.last,
          List.isChain_cons_cons.2 ⟨adj_symm T hadj, Pv.chain⟩, List.nodup_cons.2 ⟨hmem, Pv.nodup⟩⟩
      simp [rpar, rtail_eq T hs hw W]

/-- The edge costs of the new presentation. -/
noncomputable def rcost (s : Nat) (hs : s < n) (c : Nat → Int) (v : Nat) : Int := wt r p c v (rpar T s hs v)

theorem reroot_wt {s : Nat} (hs : s < n) (c : Nat → Int) {v w : Nat} (h : Adj n r p v w) :
    wt s (rpar T s hs) (rcost T s hs c) v w = wt r p c v w := by
  have h' := (reroot_adj T hs v w).2 h
  obtain ⟨_, _, h''⟩ := h'
  unfold wt at ⊢
  by_cases hc : w ≠ s ∧ rpar T s hs w = v
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]; unfold rcost; rw [hc.2]; exact (wt_symm T c h).symm
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]; unfold rcost
    rcases h'' with h'' | h''
    · exact absurd h'' hc
    · rw [← h''.2]; rfl

end

/-! ### The distance does not depend on the presentation -/

/-- Two presentations with the same adjacency and edge costs have the same distances. -/
theorem D_eq {n r r' : Nat} {p d p' d' : Nat → Nat} {c c' : Nat → Int} (T : RT n r p d) (T' : RT n r' p' d')
    (hadj : ∀ v w, Adj n r' p' v w ↔ Adj n r p v w)
    (hwt : ∀ v w, Adj n r p v w → wt r' p' c' v w = wt r p c v w) {x y : Nat} (hx : x < n) (hy : y < n) :
    D r' p' d' c' x y = D r p d c x y := by
  obtain ⟨t, W⟩ := walk_exists T hx hy
  have W' : SWalk (Adj n r' p') x y (x :: t) :=
    ⟨W.head, W.last, W.chain.imp (fun _ _ h => (hadj _ _).2 h), W.nodup⟩
  have e1 := walk_weight T c t x y hx W
  have e2 := walk_weight T' c' t x y hx W'
  unfold D; rw [← e1, ← e2]
  exact wsum_congr _ _ hwt _ W.chain

/-- The distance from `s` is the cost depth of the presentation at `s`. -/
theorem D_reroot {n r : Nat} {p d : Nat → Nat} (T : RT n r p d) (c : Nat → Int) {s x : Nat} (hs : s < n)
    (hx : x < n) :
    D r p d c s x = C s (rpar T s hs) (rdep T s hs) (rcost T s hs c) x := by
  rw [← D_eq T (reroot_RT T hs) (reroot_adj T hs) (fun v w h => reroot_wt T hs c h) hs hx]
  exact D_root (reroot_RT T hs) _ hx

end Proofs.TreeMetric
