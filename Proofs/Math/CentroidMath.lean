import Proofs.Math.HldMath

/-! Centroid decomposition: components of the alive vertices of a tree rooted at `0`, their sizes, and how removing
one vertex splits a component. A component is given by its top `t`: the vertices `x` below `t` whose path up to `t`
is alive. -/

namespace Proofs.CentroidMath

open Proofs.HldMath

variable {n : Nat} {p d : Nat → Nat}

theorem desc_antisymm (T : Rooted n 0 p d) {a b : Nat} (hb : b < n) (h1 : Desc p a b) (h2 : Desc p b a) : a = b := by
  have ha : a < n := desc_lt T hb h1
  have e1 := (desc_depth T hb h1).1
  have e2 := (desc_depth T ha h2).1
  exact desc_unique T hb h1 (desc_refl b) (by omega)

/-- Two ancestors of `w` are comparable. -/
theorem desc_comparable (T : Rooted n 0 p d) {a b w : Nat} (hw : w < n) (ha : Desc p a w) (hb : Desc p b w)
    (hab : d a ≤ d b) : Desc p a b := by
  obtain ⟨-, ka⟩ := desc_depth T hw ha
  obtain ⟨hbw, kb⟩ := desc_depth T hw hb
  have hda := (desc_depth T hw ha).1
  refine ⟨d b - d a, ?_⟩
  calc anc p (d b - d a) b = anc p (d b - d a) (anc p (d w - d b) w) := by rw [kb]
    _ = anc p (d w - d a) w := by rw [← anc_add, show d b - d a + (d w - d b) = d w - d a by omega]
    _ = a := ka

/-- An ancestor of `c` is `c` or an ancestor of its parent. -/
theorem desc_cases {y c : Nat} (h : Desc p y c) : y = c ∨ Desc p y (p c) := by
  obtain ⟨k, hk⟩ := h
  cases k with
  | zero => exact Or.inl hk.symm
  | succ k => exact Or.inr ⟨k, by rw [← anc_succ]; exact hk⟩

/-- `x` is in the component with top `t` of the alive vertices `al`. -/
def InK (p : Nat → Nat) (n : Nat) (al : Nat → Prop) (t x : Nat) : Prop :=
  x < n ∧ Desc p t x ∧ ∀ y, Desc p y x → Desc p t y → al y

theorem inK_al {al : Nat → Prop} {t x : Nat} (h : InK p n al t x) : al x := h.2.2 x (desc_refl x) h.2.1

theorem inK_top_al {al : Nat → Prop} {t x : Nat} (h : InK p n al t x) : al t := h.2.2 t h.2.1 (desc_refl t)

theorem inK_top_lt (T : Rooted n 0 p d) {al : Nat → Prop} {t x : Nat} (h : InK p n al t x) : t < n :=
  desc_lt T h.1 h.2.1

theorem inK_self (T : Rooted n 0 p d) {al : Nat → Prop} {t : Nat} (ht : t < n) (hal : al t) : InK p n al t t :=
  ⟨ht, desc_refl t, fun y h1 h2 => by rw [desc_antisymm T ht h1 h2]; exact hal⟩

/-- The parent of a non-top vertex of a component is in it. -/
theorem inK_parent (T : Rooted n 0 p d) {al : Nat → Prop} {t x : Nat} (h : InK p n al t x) (hx : x ≠ t) :
    InK p n al t (p x) := by
  obtain ⟨hxn, hd, ha⟩ := h
  rcases desc_cases hd with e | e
  · exact absurd e.symm hx
  · have hx0 : x ≠ 0 := by
      intro e0; subst e0
      rw [T.p_root] at e
      exact hx (desc_antisymm T hxn e (desc_trans (desc_root T (desc_lt T hxn e)) (desc_refl _)) ▸ rfl)
    exact ⟨T.p_lt x hxn, e, fun y h1 h2 => ha y (desc_parent h1) h2⟩

/-- An alive child of a vertex of a component is in it. -/
theorem inK_child (T : Rooted n 0 p d) {al : Nat → Prop} {t v c : Nat} (h : InK p n al t v) (hc : Child 0 p v c)
    (hcn : c < n) (hal : al c) : InK p n al t c := by
  obtain ⟨hvn, hd, ha⟩ := h
  refine ⟨hcn, desc_trans hd ⟨1, hc.2⟩, fun y h1 h2 => ?_⟩
  rcases desc_cases h1 with e | e
  · rw [e]; exact hal
  · rw [hc.2] at e; exact ha y e h2

open Classical in
/-- The size of the component part below `t`. -/
noncomputable def csz (p : Nat → Nat) (n : Nat) (al : Nat → Prop) (t : Nat) : Nat :=
  (List.range n).countP (fun x => decide (InK p n al t x))

open Classical in
/-- The alive children of `v`. -/
noncomputable def akids (p : Nat → Nat) (n : Nat) (al : Nat → Prop) (v : Nat) : List Nat :=
  (kids n 0 p v).filter (fun c => decide (al c))

theorem mem_kids' {v c : Nat} : c ∈ kids n 0 p v ↔ c < n ∧ Child 0 p v c := by
  unfold kids; simp [List.mem_filter, List.mem_range]

theorem mem_akids {al : Nat → Prop} {v c : Nat} : c ∈ akids p n al v ↔ c < n ∧ Child 0 p v c ∧ al c := by
  unfold akids; rw [List.mem_filter, mem_kids']; simp [and_assoc]

theorem akids_nodup (al : Nat → Prop) (v : Nat) : (akids p n al v).Nodup := (List.nodup_range.filter _).filter _

/-- Below an alive child of a vertex of the component, the component parts agree. -/
theorem inK_of_child (T : Rooted n 0 p d) {al : Nat → Prop} {v c x : Nat} (hv : al v) (hc : Child 0 p v c)
    (h : InK p n al c x) : InK p n al v x := by
  obtain ⟨hxn, hd, ha⟩ := h
  refine ⟨hxn, desc_trans ⟨1, hc.2⟩ hd, fun y h1 h2 => ?_⟩
  have hcn : c < n := desc_lt T hxn hd
  have hyn : y < n := desc_lt T hxn h1
  by_cases hdy : d c ≤ d y
  · exact ha y h1 (desc_comparable T hxn hd h1 hdy)
  · have hyc : Desc p y c := desc_comparable T hxn h1 hd (by omega)
    rcases desc_cases hyc with e | e
    · rw [e] at hdy; omega
    · rw [hc.2] at e
      rw [desc_antisymm T (desc_lt T hcn ⟨1, hc.2⟩) e h2]; exact hv

open Classical in
/-- The part below `t` is `t` and the parts below its alive children. -/
theorem csz_succ (T : Rooted n 0 p d) {al : Nat → Prop} {t : Nat} (ht : t < n) (hal : al t) :
    csz p n al t = 1 + ((akids p n al t).map (csz p n al)).sum := by
  have hkey : ∀ w ∈ List.range n, (if decide (InK p n al t w) then 1 else 0) =
      (if w = t then 1 else 0) + (akids p n al t).countP (fun c => decide (InK p n al c w)) := by
    intro w hw
    rw [List.mem_range] at hw
    unfold akids kids
    rw [List.countP_filter, List.countP_filter]
    by_cases hwt : w = t
    · subst hwt
      rw [List.countP_eq_zero.mpr]
      · simp [inK_self T hw hal]
      · intro c _
        simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
        intro hd hc
        have h1 := (desc_depth T hw hd.1.2.1).1
        have := child_depth T hc (desc_lt T hw hd.1.2.1)
        omega
    · by_cases hd : InK p n al t w
      · obtain ⟨c, hc, hcw⟩ := desc_child T hw hd.2.1 hwt
        have hcn : c < n := desc_lt T hw hcw
        have hcal : al c := hd.2.2 c hcw ⟨1, hc.2⟩
        have hcK : InK p n al c w := ⟨hw, hcw, fun y h1 h2 => hd.2.2 y h1 (desc_trans ⟨1, hc.2⟩ h2)⟩
        simp only [hd, decide_true, if_true, hwt, if_false, Nat.zero_add]
        have : (List.range n).countP (fun x => (decide (InK p n al x w) && decide (al x)) &&
            decide (Child 0 p t x)) = (List.range n).countP (fun x => decide (x = c)) := by
          apply List.countP_congr
          intro x hx
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          constructor
          · rintro ⟨⟨h1, -⟩, h2⟩
            exact desc_unique T hw h1.2.1 hcw
              (by rw [child_depth T h2 (desc_lt T hw h1.2.1), child_depth T hc hcn])
          · rintro rfl; exact ⟨⟨hcK, hcal⟩, hc⟩
        rw [this, countP_sum]
        simp only [decide_eq_true_eq]
        exact (sum_indicator_eq_one _ List.nodup_range (List.mem_range.mpr hcn)).symm
      · simp only [hd, decide_false, Bool.false_eq_true, if_false, hwt, Nat.zero_add]
        rw [List.countP_eq_zero.mpr]
        intro c _
        simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
        intro hcw hc
        exact hd (inK_of_child T hal hc hcw.1)
  unfold csz
  rw [sum_countP_swap, countP_sum, List.map_congr_left hkey, sum_map_add,
    sum_indicator_eq_one _ List.nodup_range (List.mem_range.mpr ht)]

/-! Removing a vertex `c` of the component of `t`. -/

/-- The alive vertices once `c` is removed. -/
def rm (al : Nat → Prop) (c : Nat) : Nat → Prop := fun x => al x ∧ x ≠ c

theorem inK_trans (T : Rooted n 0 p d) {al : Nat → Prop} {t c x : Nat} (hc : InK p n al t c) (h : InK p n al c x) :
    InK p n al t x := by
  obtain ⟨hxn, hd, ha⟩ := h
  refine ⟨hxn, desc_trans hc.2.1 hd, fun y h1 h2 => ?_⟩
  by_cases hdy : d c ≤ d y
  · exact ha y h1 (desc_comparable T hxn hd h1 hdy)
  · exact hc.2.2 y (desc_comparable T hxn h1 hd (by omega)) h2

theorem inK_mono {al al' : Nat → Prop} (hal : ∀ x, al' x → al x) {t x : Nat} (h : InK p n al' t x) :
    InK p n al t x := ⟨h.1, h.2.1, fun y h1 h2 => hal y (h.2.2 y h1 h2)⟩

/-- Below an alive child `w` of `c`, removing `c` changes nothing. -/
theorem inK_rm_child (T : Rooted n 0 p d) {al : Nat → Prop} {c w x : Nat} (hw : Child 0 p c w) (hwn : w < n) :
    InK p n (rm al c) w x ↔ InK p n al w x := by
  constructor
  · exact inK_mono (fun y hy => hy.1)
  · rintro ⟨hxn, hd, ha⟩
    refine ⟨hxn, hd, fun y h1 h2 => ⟨ha y h1 h2, ?_⟩⟩
    rintro rfl
    have := (desc_depth T (desc_lt T hxn h1) h2).1
    have := child_depth T hw hwn
    omega

/-- Above `c`, the component of `t` loses the part below `c`. -/
theorem inK_rm_top (T : Rooted n 0 p d) {al : Nat → Prop} {t c x : Nat} (hc : InK p n al t c) :
    InK p n (rm al c) t x ↔ InK p n al t x ∧ ¬ InK p n al c x := by
  constructor
  · intro h
    refine ⟨inK_mono (fun y hy => hy.1) h, fun h' => ?_⟩
    exact (h.2.2 c h'.2.1 hc.2.1).2 rfl
  · rintro ⟨⟨hxn, hd, ha⟩, hn⟩
    refine ⟨hxn, hd, fun y h1 h2 => ⟨ha y h1 h2, ?_⟩⟩
    rintro rfl
    exact hn ⟨hxn, h1, fun z hz1 hz2 => ha z hz1 (desc_trans h2 hz2)⟩

/-- A vertex of the component other than `c` lies below an alive child of `c` or, when `c ≠ t`, in the component of
`t` without `c`. -/
theorem inK_rm_cover (T : Rooted n 0 p d) {al : Nat → Prop} {t c x : Nat} (hc : InK p n al t c)
    (h : InK p n al t x) (hxc : x ≠ c) :
    (∃ w ∈ akids p n al c, InK p n al w x) ∨ (c ≠ t ∧ InK p n (rm al c) t x) := by
  by_cases hd : Desc p c x
  · have hcx : InK p n al c x := ⟨h.1, hd, fun y h1 h2 => h.2.2 y h1 (desc_trans hc.2.1 h2)⟩
    obtain ⟨w, hw, hwx⟩ := desc_child T h.1 hd hxc
    have hwn : w < n := desc_lt T h.1 hwx
    refine Or.inl ⟨w, mem_akids.mpr ⟨hwn, hw, hcx.2.2 w hwx ⟨1, hw.2⟩⟩,
      ⟨h.1, hwx, fun y h1 h2 => hcx.2.2 y h1 (desc_trans ⟨1, hw.2⟩ h2)⟩⟩
  · refine Or.inr ⟨fun e => hd (e ▸ h.2.1), (inK_rm_top T hc).mpr ⟨h, fun h' => hd h'.2.1⟩⟩

theorem inK_child_sub (T : Rooted n 0 p d) {al : Nat → Prop} {t c w x : Nat} (hc : InK p n al t c)
    (hw : w ∈ akids p n al c) (h : InK p n al w x) : InK p n al t x :=
  inK_trans T hc (inK_of_child T (inK_al hc) (mem_akids.mp hw).2.1 h)

theorem inK_kids_disjoint (T : Rooted n 0 p d) {al : Nat → Prop} {c w1 w2 x : Nat} (h1 : w1 ∈ akids p n al c)
    (h2 : w2 ∈ akids p n al c) (hx1 : InK p n al w1 x) (hx2 : InK p n al w2 x) : w1 = w2 := by
  obtain ⟨n1, c1, -⟩ := mem_akids.mp h1
  obtain ⟨n2, c2, -⟩ := mem_akids.mp h2
  exact desc_unique T hx1.1 hx1.2.1 hx2.2.1 (by rw [child_depth T c1 n1, child_depth T c2 n2])

theorem inK_kid_not_top (T : Rooted n 0 p d) {al : Nat → Prop} {t c w x : Nat} (hc : InK p n al t c)
    (hw : w ∈ akids p n al c) (h : InK p n al w x) : ¬ InK p n (rm al c) t x := by
  rw [inK_rm_top T hc]
  rintro ⟨-, hn⟩
  exact hn (inK_of_child T (inK_al hc) (mem_akids.mp hw).2.1 h)

/-- A component not containing `c` is unchanged by removing `c`. -/
theorem inK_rm_other (T : Rooted n 0 p d) {al : Nat → Prop} {t2 c x : Nat} (hc : ¬ InK p n al t2 c) (hcn : c < n) :
    InK p n (rm al c) t2 x ↔ InK p n al t2 x := by
  constructor
  · exact inK_mono (fun y hy => hy.1)
  · rintro ⟨hxn, hd, ha⟩
    refine ⟨hxn, hd, fun y h1 h2 => ⟨ha y h1 h2, ?_⟩⟩
    rintro rfl
    exact hc ⟨hcn, h2, fun z hz1 hz2 => ha z (desc_trans hz1 h1) hz2⟩

open Classical in
theorem csz_rm_child (T : Rooted n 0 p d) {al : Nat → Prop} {c w : Nat} (hw : Child 0 p c w) (hwn : w < n) :
    csz p n (rm al c) w = csz p n al w := by
  unfold csz; apply List.countP_congr; intro x _; simp [inK_rm_child T hw hwn]

open Classical in
theorem csz_rm_top (T : Rooted n 0 p d) {al : Nat → Prop} {t c : Nat} (hc : InK p n al t c) :
    csz p n (rm al c) t + csz p n al c = csz p n al t := by
  unfold csz
  rw [countP_sum, countP_sum, countP_sum, ← sum_map_add]
  congr 1
  apply List.map_congr_left
  intro x _
  have := inK_rm_top T hc (x := x)
  by_cases h1 : InK p n al c x
  · have h2 := inK_trans T hc h1
    simp [h1, h2, this]
  · by_cases h2 : InK p n al t x <;> simp [h1, h2, this]

theorem le_sum_mem {l : List Nat} {a : Nat} (h : a ∈ l) : a ≤ l.sum := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with e | e
    · omega
    · have := ih e; omega

open Classical in
theorem csz_le (al : Nat → Prop) (t : Nat) : csz p n al t ≤ n := by
  unfold csz; have := List.countP_le_length (l := List.range n) (p := fun x => decide (InK p n al t x)); simpa using this

theorem csz_pos (T : Rooted n 0 p d) {al : Nat → Prop} {t : Nat} (ht : t < n) (hal : al t) : 1 ≤ csz p n al t := by
  rw [csz_succ T ht hal]; omega

theorem csz_kid_lt (T : Rooted n 0 p d) {al : Nat → Prop} {c w : Nat} (hcn : c < n) (hal : al c)
    (hw : w ∈ akids p n al c) : csz p n al w < csz p n al c := by
  rw [csz_succ T hcn hal]
  have := le_sum_mem (List.mem_map_of_mem (f := csz p n al) hw)
  omega

theorem csz_mono (T : Rooted n 0 p d) {al : Nat → Prop} {t c : Nat} (hc : InK p n al t c) :
    csz p n al c ≤ csz p n al t := by
  have := csz_rm_top T hc; omega

end Proofs.CentroidMath
