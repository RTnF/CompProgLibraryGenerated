import Mathlib.Data.Finset.Basic
import Mathlib.Data.List.Basic

/-! # Two-edge-connected and biconnected components

A multigraph is a relation `J e u w`: the edge `e` joins `u` and `w` (in either direction). `TE u v`: `u` and `v` stay
connected whichever edge is removed. `Cyc l u`: `l` (edges with the vertices they lead to) is a simple cycle through
`u`. `Forest` is what a depth-first search provides; `HeadE` / `HeadB` are the conditions by which the algorithms start
a new component, and the theorems `te_iff` and `same_iff` say that the components are right. -/

open Relation

namespace Proofs.Bicc

/-- The edges of a multigraph. -/
structure Gr (J : Nat → Nat → Nat → Prop) : Prop where
  symm : ∀ {e u w}, J e u w → J e w u
  uniq : ∀ {e u w a b}, J e u w → J e a b → (a = u ∧ b = w) ∨ (a = w ∧ b = u)

/-! ## Walks and simple cycles -/

/-- `l` is a walk from `u` to `w`: the edges taken, with the vertices they lead to. -/
def Wk (J : Nat → Nat → Nat → Prop) : Nat → List (Nat × Nat) → Nat → Prop
  | u, [], w => u = w
  | u, p :: l, w => J p.1 u p.2 ∧ Wk J p.2 l w

/-- A simple cycle from `u` to `u`: no vertex and no edge is repeated. -/
def Cyc (J : Nat → Nat → Nat → Prop) (l : List (Nat × Nat)) (u : Nat) : Prop :=
  l ≠ [] ∧ Wk J u l u ∧ (l.map Prod.fst).Nodup ∧ (l.map Prod.snd).Nodup

/-- Some simple cycle contains both edges. -/
def OnCyc (J : Nat → Nat → Nat → Prop) (e f : Nat) : Prop :=
  ∃ l u, Cyc J l u ∧ e ∈ l.map Prod.fst ∧ f ∈ l.map Prod.fst

section Walks

variable {J : Nat → Nat → Nat → Prop}

theorem wk_append {u w : Nat} {l1 l2 : List (Nat × Nat)} :
    Wk J u (l1 ++ l2) w ↔ ∃ x, Wk J u l1 x ∧ Wk J x l2 w := by
  induction l1 generalizing u with
  | nil => simp [Wk]
  | cons p l1 ih =>
    simp only [List.cons_append, Wk, ih]
    constructor
    · rintro ⟨h, x, h1, h2⟩; exact ⟨x, ⟨h, h1⟩, h2⟩
    · rintro ⟨x, ⟨h, h1⟩, h2⟩; exact ⟨h, x, h1, h2⟩

theorem wk_last {u w : Nat} {l : List (Nat × Nat)} (h : Wk J u l w) (hl : l ≠ []) : w ∈ l.map Prod.snd := by
  induction l generalizing u with
  | nil => exact absurd rfl hl
  | cons p l ih =>
    by_cases e : l = []
    · subst e; simp only [Wk] at h; simp [h.2]
    · simp only [List.map_cons, List.mem_cons]; exact Or.inr (ih h.2 e)

theorem wk_mem {u w : Nat} {l : List (Nat × Nat)} (h : Wk J u l w) {e x : Nat} (he : (e, x) ∈ l) :
    ∃ y l1 l2, l = l1 ++ (e, x) :: l2 ∧ Wk J u l1 y ∧ J e y x ∧ Wk J x l2 w := by
  obtain ⟨l1, l2, rfl⟩ := List.append_of_mem he
  obtain ⟨y, h1, h2⟩ := wk_append.mp h
  exact ⟨y, l1, l2, rfl, h1, h2.1, h2.2⟩

/-- A walk reaches `x` somewhere. -/
theorem wk_split {u w x : Nat} {l : List (Nat × Nat)} (h : Wk J u l w) (hx : x ∈ l.map Prod.snd) :
    ∃ l1 l2, l = l1 ++ l2 ∧ Wk J u l1 x ∧ Wk J x l2 w ∧ x ∈ l1.map Prod.snd := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
  obtain ⟨y, l1, l2, e, h1, h2, h3⟩ := wk_mem h (e := p.1) (x := p.2) hp
  refine ⟨l1 ++ [p], l2, by rw [e]; simp, wk_append.mpr ⟨y, h1, h2, rfl⟩, h3, by simp⟩

theorem wk_rev (G : Gr J) {u w : Nat} {l : List (Nat × Nat)} (h : Wk J u l w) :
    ∃ l', Wk J w l' u ∧ (l'.map Prod.fst).Perm (l.map Prod.fst) ∧ (w :: l'.map Prod.snd).Perm (u :: l.map Prod.snd) := by
  induction l generalizing u with
  | nil => exact ⟨[], h.symm, List.Perm.refl _, by rw [show u = w from h]⟩
  | cons p l ih =>
    obtain ⟨l', h1, h2, h3⟩ := ih h.2
    refine ⟨l' ++ [(p.1, u)], wk_append.mpr ⟨p.2, h1, G.symm h.1, rfl⟩, ?_, ?_⟩
    · simp only [List.map_append, List.map_cons, List.map_nil]
      exact (List.perm_append_comm).trans (by simpa using h2)
    · simp only [List.map_append, List.map_cons, List.map_nil]
      have : (w :: (l'.map Prod.snd ++ [u])).Perm (u :: (w :: l'.map Prod.snd)) := by
        rw [← List.cons_append]; exact List.perm_append_comm
      exact this.trans (List.Perm.cons _ h3)

theorem cyc_rot {l : List (Nat × Nat)} {u x : Nat} (h : Cyc J l u) (hx : x ∈ l.map Prod.snd) :
    ∃ l', Cyc J l' x ∧ l'.Perm l := by
  obtain ⟨l1, l2, rfl, h1, h2, h3⟩ := wk_split h.2.1 hx
  have hp : (l2 ++ l1).Perm (l1 ++ l2) := List.perm_append_comm
  refine ⟨l2 ++ l1, ⟨?_, wk_append.mpr ⟨u, h2, h1⟩, ?_, ?_⟩, hp⟩
  · intro e; apply h.1
    have := hp.length_eq
    rw [e] at this
    exact List.length_eq_zero_iff.mp this.symm
  · exact (hp.map _).nodup_iff.mpr h.2.2.1
  · exact (hp.map _).nodup_iff.mpr h.2.2.2

/-- Rotate a cycle so that it begins with a given edge. -/
theorem cyc_first {l : List (Nat × Nat)} {u g : Nat} (h : Cyc J l u) (hg : g ∈ l.map Prod.fst) :
    ∃ x y R, Cyc J ((g, y) :: R) x ∧ ((g, y) :: R).Perm l := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hg
  obtain ⟨x, l1, l2, rfl, h1, h2, h3⟩ := wk_mem h.2.1 (e := p.1) (x := p.2) hp
  have hp : ((p.1, p.2) :: l2 ++ l1).Perm (l1 ++ (p.1, p.2) :: l2) := List.perm_append_comm
  exact ⟨x, p.2, l2 ++ l1, ⟨by simp, ⟨h2, wk_append.mpr ⟨u, h3, h1⟩⟩, (hp.map _).nodup_iff.mpr h.2.2.1,
    (hp.map _).nodup_iff.mpr h.2.2.2⟩, hp⟩

/-- Both endpoints of an edge of a cycle are on the cycle. -/
theorem cyc_ends (G : Gr J) {l : List (Nat × Nat)} {u e a b : Nat} (h : Cyc J l u) (he : e ∈ l.map Prod.fst)
    (hj : J e a b) : a ∈ l.map Prod.snd ∧ b ∈ l.map Prod.snd := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
  obtain ⟨y, l1, l2, e, h1, h2, h3⟩ := wk_mem h.2.1 (e := p.1) (x := p.2) hp
  have hy : y ∈ l.map Prod.snd := by
    by_cases e1 : l1 = []
    · subst e1
      rw [show y = u from (show u = y from h1).symm]; exact wk_last h.2.1 h.1
    · rw [e, List.map_append]; exact List.mem_append_left _ (wk_last h1 e1)
  have hx : p.2 ∈ l.map Prod.snd := List.mem_map_of_mem hp
  rcases G.uniq h2 hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨hy, hx⟩
  · exact ⟨hx, hy⟩

/-- A loop on a simple cycle is the only edge. -/
theorem cyc_loop (G : Gr J) {l : List (Nat × Nat)} {u e a f : Nat} (h : Cyc J l u) (he : e ∈ l.map Prod.fst)
    (hj : J e a a) (hf : f ∈ l.map Prod.fst) : f = e := by
  obtain ⟨x, y, R, hc, hp⟩ := cyc_first h he
  have hf := (hp.map Prod.fst).mem_iff.mpr hf
  have hxy : x = y := by
    rcases G.uniq hj hc.2.1.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact h1.trans h2.symm
  by_cases e1 : R = []
  · subst e1; simpa using hf
  · have := wk_last hc.2.1.2 e1
    have nd := hc.2.2.2
    simp only [List.map_cons, List.nodup_cons] at nd
    rw [hxy] at this
    exact absurd this nd.1

/-- The first vertex of a walk in `S`; `F` are edges inside `S`. -/
theorem first_in (S F : Nat → Prop) (hF : ∀ {h y x}, J h y x → F h → S y ∧ S x) {l : List (Nat × Nat)} {u w : Nat}
    (h : Wk J u l w) (hw : S w) :
    ∃ A B a, l = A ++ B ∧ Wk J u A a ∧ S a ∧ Wk J a B w ∧ (∀ x ∈ u :: A.map Prod.snd, S x → x = a) ∧
      ∀ e ∈ A.map Prod.fst, ¬ F e := by
  induction l generalizing u with
  | nil =>
    have h : u = w := h
    subst h
    exact ⟨[], [], u, rfl, rfl, hw, rfl, by simp, by simp⟩
  | cons p l ih =>
    by_cases hu : S u
    · exact ⟨[], p :: l, u, rfl, rfl, hu, h, by simp, by simp⟩
    · obtain ⟨A, B, a, e, h1, h2, h3, h4, h5⟩ := ih h.2
      refine ⟨p :: A, B, a, by rw [e]; rfl, ⟨h.1, h1⟩, h2, h3, ?_, ?_⟩
      · intro x hx hs
        rcases List.mem_cons.mp hx with rfl | hx
        · exact absurd hs hu
        · exact h4 x hx hs
      · intro e he
        rcases List.mem_cons.mp he with rfl | he
        · exact fun hf => hu (hF h.1 hf).1
        · exact h5 e he

/-- The last vertex of a walk in `S`. -/
theorem last_in (S F : Nat → Prop) (hF : ∀ {h y x}, J h y x → F h → S y ∧ S x) {l : List (Nat × Nat)} {u w : Nat}
    (h : Wk J u l w) (hu : S u) :
    ∃ A B b, l = A ++ B ∧ b ∈ u :: A.map Prod.snd ∧ S b ∧ Wk J b B w ∧ (∀ x ∈ B.map Prod.snd, ¬ S x) ∧
      ∀ e ∈ B.map Prod.fst, ¬ F e := by
  induction l generalizing u with
  | nil => exact ⟨[], [], u, rfl, by simp, hu, h, by simp, by simp⟩
  | cons p l ih =>
    by_cases hp : ∃ x ∈ (p :: l).map Prod.snd, S x
    · by_cases hp2 : S p.2
      · obtain ⟨A, B, b, e, h1, h2, h3, h4, h5⟩ := ih h.2 hp2
        exact ⟨p :: A, B, b, by rw [e]; rfl, List.mem_cons_of_mem _ h1, h2, h3, h4, h5⟩
      · -- the statement for `p.2` needs a vertex in `S`: go to the first one
        obtain ⟨x, hx, hs⟩ := hp
        have hx : x ∈ l.map Prod.snd := by
          rcases List.mem_cons.mp hx with rfl | hx
          · exact absurd hs hp2
          · exact hx
        obtain ⟨l1, l2, e, g1, g2, g3⟩ := wk_split h.2 hx
        have key : ∀ (l : List (Nat × Nat)) (v : Nat), Wk J v l w → (∃ x ∈ l.map Prod.snd, S x) →
            ∃ A B b, l = A ++ B ∧ b ∈ A.map Prod.snd ∧ S b ∧ Wk J b B w ∧ (∀ x ∈ B.map Prod.snd, ¬ S x) ∧
              ∀ e ∈ B.map Prod.fst, ¬ F e := by
          intro l
          induction l with
          | nil => rintro v _ ⟨x, hx, _⟩; simp at hx
          | cons q l ih2 =>
            rintro v hv ⟨x, hx, hs⟩
            by_cases hq : ∃ x ∈ l.map Prod.snd, S x
            · obtain ⟨A, B, b, e, k1, k2⟩ := ih2 q.2 hv.2 hq
              exact ⟨q :: A, B, b, by rw [e]; rfl, List.mem_cons_of_mem _ k1, k2⟩
            · have : S q.2 := by
                rcases List.mem_cons.mp hx with rfl | hx
                · exact hs
                · exact absurd ⟨x, hx, hs⟩ hq
              refine ⟨[q], l, q.2, rfl, by simp, this, hv.2, fun x hx hs => hq ⟨x, hx, hs⟩, ?_⟩
              intro e he hf
              obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
              obtain ⟨y, _, _, _, _, hj, _⟩ := wk_mem hv.2 (e := p.1) (x := p.2) hp
              exact hq ⟨p.2, List.mem_map_of_mem hp, (hF hj hf).2⟩
        obtain ⟨A, B, b, e, k1, k2⟩ := key l p.2 h.2 ⟨x, hx, hs⟩
        exact ⟨p :: A, B, b, by rw [e]; rfl, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ k1), k2⟩
    · refine ⟨[], p :: l, u, rfl, by simp, hu, h, fun x hx hs => hp ⟨x, hx, hs⟩, ?_⟩
      intro e he hf
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp he
      obtain ⟨y, _, _, _, _, hj, _⟩ := wk_mem h (e := q.1) (x := q.2) hq
      exact hp ⟨q.2, List.mem_map_of_mem hq, (hF hj hf).2⟩

theorem onCyc_symm {e f : Nat} (h : OnCyc J e f) : OnCyc J f e := by
  obtain ⟨l, u, h1, h2, h3⟩ := h; exact ⟨l, u, h1, h3, h2⟩

/-- Two cycles with a common edge: a cycle through any edges of the two. -/
theorem onCyc_trans (G : Gr J) {e f g : Nat} (h1 : OnCyc J e f) (h2 : OnCyc J f g) : OnCyc J e g := by
  obtain ⟨C, u, hC, he, hf⟩ := h1
  obtain ⟨D, v, hD, hf', hg⟩ := h2
  by_cases hgC : g ∈ C.map Prod.fst
  · exact ⟨C, u, hC, he, hgC⟩
  have hfg : f ≠ g := fun c => hgC (c ▸ hf)
  obtain ⟨x, y, R, hR, hp⟩ := cyc_first hD hg
  have hfR : f ∈ R.map Prod.fst := by
    have := (hp.map Prod.fst).mem_iff.mpr hf'
    rcases List.mem_cons.mp this with h | h
    · exact absurd h hfg
    · exact h
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hfR
  obtain ⟨z', R1, R2, eR, w1, w2, w3⟩ := wk_mem hR.2.1.2 (e := q.1) (x := q.2) hq
  let S : Nat → Prop := fun x => x ∈ C.map Prod.snd
  let F : Nat → Prop := fun e => e ∈ C.map Prod.fst
  have hF : ∀ {h y x}, J h y x → F h → S y ∧ S x := fun hj hm => cyc_ends G hC hm hj
  obtain ⟨sz', sz⟩ := hF w2 hf
  obtain ⟨A, A', a, eA, a1, a2, a3, a4, a5⟩ := first_in S F hF w1 sz'
  obtain ⟨B', B, b, eB, b1, b2, b3, b4, b5⟩ := last_in S F hF w3 sz
  have hgxy : J g x y := hR.2.1.1
  have nd1 := hR.2.2.1
  have nd2 := hR.2.2.2
  rw [eR, eA, eB] at nd1 nd2
  simp only [List.map_cons, List.map_append] at nd1 nd2
  -- `a ≠ b`
  have ha : a ∈ y :: A.map Prod.snd := by
    by_cases e : A = []
    · subst e; rw [show y = a from a1]; simp
    · exact List.mem_cons_of_mem _ (wk_last a1 e)
  have hab : a ≠ b := by
    intro e
    rw [← e] at b1
    simp only [List.nodup_cons, List.nodup_append, List.mem_append, List.mem_cons] at nd2 ha b1
    obtain ⟨n1, ⟨_, n2⟩⟩ := nd2
    rcases ha with ha | ha
    · rw [ha] at b1
      exact n1 (by tauto)
    · rcases b1 with b1 | b1
      · exact n2.2 a (Or.inl ha) a (Or.inl b1) rfl
      · exact n2.2 a (Or.inl ha) a (Or.inr (Or.inl b1)) rfl
  -- an arc of `C` from `a` to `b` with `e`
  obtain ⟨Q, q1, q2, q3, q4, q5, q6⟩ : ∃ Q, Wk J a Q b ∧ e ∈ Q.map Prod.fst ∧ (∀ h ∈ Q.map Prod.fst, F h) ∧
      (Q.map Prod.fst).Nodup ∧ (a :: Q.map Prod.snd).Nodup ∧ ∀ x ∈ Q.map Prod.snd, S x := by
    obtain ⟨C', hC', hpC⟩ := cyc_rot hC a2
    have hS : ∀ x, x ∈ C'.map Prod.snd ↔ S x := fun x => (hpC.map Prod.snd).mem_iff
    have hE : ∀ x, x ∈ C'.map Prod.fst ↔ F x := fun x => (hpC.map Prod.fst).mem_iff
    obtain ⟨Q1, Q2, eQ, k1, k2, k3⟩ := wk_split hC'.2.1 ((hS b).mpr b2)
    have hQ2 : Q2 ≠ [] := by rintro rfl; exact hab (show b = a from k2).symm
    have m1 := hC'.2.2.1
    have m2 := hC'.2.2.2
    rw [eQ, List.map_append] at m1 m2
    rw [eQ, List.map_append] at hS hE
    obtain ⟨m3, m4, m5⟩ := List.nodup_append.mp m1
    obtain ⟨m6, m7, m8⟩ := List.nodup_append.mp m2
    have haQ : a ∈ Q2.map Prod.snd := wk_last k2 hQ2
    rcases List.mem_append.mp ((hE e).mpr he) with h | h
    · refine ⟨Q1, k1, h, fun h hh => (hE h).mp (List.mem_append_left _ hh), m3,
        List.nodup_cons.mpr ⟨fun hh => m8 a hh a haQ rfl, m6⟩, fun x hx => (hS x).mp (List.mem_append_left _ hx)⟩
    · obtain ⟨Q, r1, r2, r3⟩ := wk_rev G k2
      refine ⟨Q, r1, r2.mem_iff.mpr h, fun h hh => (hE h).mp (List.mem_append_right _ (r2.mem_iff.mp hh)),
        r2.nodup_iff.mpr m4, r3.nodup_iff.mpr (List.nodup_cons.mpr ⟨fun hh => m8 b k3 b hh rfl, m7⟩), fun x hx => ?_⟩
      rcases List.mem_cons.mp (r3.mem_iff.mp (List.mem_cons_of_mem _ hx)) with rfl | h
      · exact b2
      · exact (hS x).mp (List.mem_append_right _ h)
  -- the rest of `D`
  refine ⟨Q ++ (B ++ (g, y) :: A), a, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · simp
  · exact wk_append.mpr ⟨b, q1, wk_append.mpr ⟨x, b3, hgxy, a1⟩⟩
  · simp only [List.map_append, List.map_cons]
    refine List.nodup_append.mpr ⟨q4, ?_, ?_⟩
    · have : (g :: (A.map Prod.fst ++ B.map Prod.fst)).Nodup := by
        refine List.Nodup.sublist ?_ nd1
        refine List.Sublist.cons_cons _ ?_
        rw [List.append_assoc]
        refine List.Sublist.append (List.Sublist.refl _) ?_
        exact List.Sublist.trans (List.Sublist.cons _ (List.sublist_append_right _ _)) (List.sublist_append_right _ _)
      refine (List.Perm.nodup_iff ?_).mpr this
      exact List.perm_append_comm
    · intro h hh h' hh' ee
      subst ee
      have hm := q3 h hh
      rcases List.mem_append.mp hh' with hh' | hh'
      · exact b5 h hh' hm
      · rcases List.mem_cons.mp hh' with rfl | hh'
        · exact hgC hm
        · exact a5 h hh' hm
  · simp only [List.map_append, List.map_cons]
    refine List.nodup_append.mpr ⟨(List.nodup_cons.mp q5).2, ?_, ?_⟩
    · have : (y :: (A.map Prod.snd ++ B.map Prod.snd)).Nodup := by
        refine List.Nodup.sublist ?_ nd2
        refine List.Sublist.cons_cons _ ?_
        rw [List.append_assoc]
        refine List.Sublist.append (List.Sublist.refl _) ?_
        exact List.Sublist.trans (List.Sublist.cons _ (List.sublist_append_right _ _)) (List.sublist_append_right _ _)
      refine (List.Perm.nodup_iff ?_).mpr this
      exact List.perm_append_comm
    · intro h hh h' hh' ee
      subst ee
      rcases List.mem_append.mp hh' with hh' | hh'
      · exact b4 h hh' (q6 h hh)
      · have := a4 h hh' (q6 h hh)
        subst this
        exact (List.nodup_cons.mp q5).1 hh
  · rw [List.map_append]; exact List.mem_append_left _ q2
  · simp

end Walks

/-! ## Depth-first search forests -/

/-- The ancestors (with the vertex itself) for a parent relation. -/
abbrev Anc (P : Nat → Nat → Prop) : Nat → Nat → Prop := ReflTransGen P

/-- `P p v`: `p` is the parent of `v`; `T v` is the edge to the parent (negative for a root). -/
structure Forest (J : Nat → Nat → Nat → Prop) (n : Nat) (rk : Nat → Nat) (P : Nat → Nat → Prop) (T : Nat → Int) :
    Prop where
  fn : ∀ {p q v}, P p v → P q v → p = q
  lt : ∀ {p v}, P p v → rk p < rk v
  inj : ∀ {u v}, u < n → v < n → rk u = rk v → u = v
  bd : ∀ {p v}, P p v → p < n ∧ v < n
  edge : ∀ {p v}, P p v → ∃ e : Nat, T v = e ∧ J e p v
  root : ∀ {v}, (∀ p, ¬ P p v) → T v < 0
  jbd : ∀ {e u w}, J e u w → u < n ∧ w < n
  cmp : ∀ {e u w}, J e u w → Anc P u w ∨ Anc P w u

section Trees

variable {J : Nat → Nat → Nat → Prop} {n : Nat} {rk : Nat → Nat} {P : Nat → Nat → Prop} {T : Nat → Int}

theorem anc_rk (F : Forest J n rk P T) {a b : Nat} (h : Anc P a b) : a = b ∨ rk a < rk b := by
  induction h with
  | refl => exact Or.inl rfl
  | tail _ hp ih =>
    right
    have := F.lt hp
    rcases ih with rfl | h <;> omega

theorem anc_le (F : Forest J n rk P T) {a b : Nat} (h : Anc P a b) : rk a ≤ rk b := by
  rcases anc_rk F h with rfl | h <;> omega

theorem anc_par (F : Forest J n rk P T) {a p v : Nat} (h : Anc P a v) (hp : P p v) (hne : a ≠ v) : Anc P a p := by
  rcases ReflTransGen.cases_tail h with e | ⟨q, h1, h2⟩
  · exact absurd e.symm hne
  · rw [F.fn hp h2]; exact h1

theorem anc_total (F : Forest J n rk P T) {a b v : Nat} (ha : Anc P a v) (hb : Anc P b v) : Anc P a b ∨ Anc P b a := by
  induction ha with
  | refl => exact Or.inr hb
  | tail h hp ih =>
    rename_i x y
    by_cases e : b = y
    · subst e; exact Or.inl (ReflTransGen.tail h hp)
    · exact ih (anc_par F hb hp e)

theorem anc_parent {a b : Nat} (h : Anc P a b) (hne : a ≠ b) : ∃ p, P p b := by
  rcases ReflTransGen.cases_tail h with e | ⟨q, _, h2⟩
  · exact absurd e.symm hne
  · exact ⟨q, h2⟩

/-- The edge to the parent determines the vertex. -/
theorem tree_inj (G : Gr J) (F : Forest J n rk P T) {p u q v : Nat} (hu : P p u) (hv : P q v) (h : T u = T v) : u = v := by
  obtain ⟨e, e1, j1⟩ := F.edge hu
  obtain ⟨f, f1, j2⟩ := F.edge hv
  have : e = f := by omega
  subst this
  have := F.lt hu
  have := F.lt hv
  rcases G.uniq j1 j2 with ⟨_, h⟩ | ⟨rfl, rfl⟩
  · exact h.symm
  · omega

/-! ### The least rank -/

/-- `x` is the value `low v` of `low_ranks`. -/
def Low (J : Nat → Nat → Nat → Prop) (rk : Nat → Nat) (P : Nat → Nat → Prop) (T : Nat → Int) (v : Nat) (x : Int) : Prop :=
  x ≤ rk v ∧ (∀ e u w, J e u w → (e : Int) ≠ T u → Anc P v u → x ≤ rk w) ∧
    (x = rk v ∨ ∃ e u w, J e u w ∧ (e : Int) ≠ T u ∧ Anc P v u ∧ x = rk w)

/-- Only the edge to the parent leaves the subtree of `v`. -/
def HeadE (J : Nat → Nat → Nat → Prop) (P : Nat → Nat → Prop) (T : Nat → Int) (v : Nat) : Prop :=
  ∀ e u w, J e u w → (e : Int) ≠ T v → Anc P v u → Anc P v w

/-- `v` has a parent, and the edges that leave the subtree of `v` lead to it. -/
def HeadB (J : Nat → Nat → Nat → Prop) (P : Nat → Nat → Prop) (v : Nat) : Prop :=
  ∃ p, P p v ∧ ∀ e u w, J e u w → Anc P v u → Anc P v w ∨ w = p

/-- What an edge out of a subtree looks like. -/
theorem out_edge (F : Forest J n rk P T) {e u w v : Nat} (hj : J e u w) (hu : Anc P v u) :
    Anc P v w ∨ (Anc P w v ∧ rk w < rk v) := by
  rcases F.cmp hj with h | h
  · exact Or.inl (hu.trans h)
  · rcases anc_total F hu h with h2 | h2
    · exact Or.inl h2
    · rcases anc_rk F h2 with rfl | h3
      · exact Or.inl ReflTransGen.refl
      · exact Or.inr ⟨h2, h3⟩

theorem headE_iff (G : Gr J) (F : Forest J n rk P T) {v : Nat} {x : Int} (hx : Low J rk P T v x) :
    x = rk v ↔ HeadE J P T v := by
  obtain ⟨h1, h2, h3⟩ := hx
  constructor
  · rintro h e u w hj he hu
    by_cases heu : (e : Int) = T u
    · have huv : v ≠ u := by rintro rfl; exact he heu
      obtain ⟨p, hp⟩ := anc_parent hu huv
      obtain ⟨f, f1, j2⟩ := F.edge hp
      have : e = f := by omega
      subst this
      have hvp := anc_par F hu hp huv
      rcases G.uniq j2 hj with ⟨h9, _⟩ | ⟨_, h9⟩
      · have := F.lt hp; rw [h9] at this; omega
      · rw [h9]; exact hvp
    · have := h2 e u w hj heu hu
      rcases out_edge F hj hu with h | ⟨_, h⟩
      · exact h
      · omega
  · intro h
    rcases h3 with h3 | ⟨e, u, w, hj, he, hu, hw⟩
    · exact h3
    · by_cases hev : (e : Int) = T v
      · -- then `u ≠ v`, and `u` is the parent of `v`
        have huv : u ≠ v := by rintro rfl; exact he hev
        by_cases hp : ∃ p, P p v
        · obtain ⟨p, hp⟩ := hp
          obtain ⟨f, f1, j2⟩ := F.edge hp
          have : e = f := by omega
          subst this
          have := F.lt hp
          have := anc_le F hu
          rcases G.uniq j2 hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · omega
          · exact absurd rfl huv
        · have := F.root (fun p h => hp ⟨p, h⟩)
          omega
      · have := anc_le F (h e u w hj hev hu)
        omega

theorem not_headE (F : Forest J n rk P T) {v : Nat} (h : ¬ HeadE J P T v) :
    ∃ p e u w, P p v ∧ J e u w ∧ (e : Int) ≠ T v ∧ Anc P v u ∧ Anc P w p := by
  unfold HeadE at h
  push_neg at h
  obtain ⟨e, u, w, hj, he, hu, hw⟩ := h
  rcases out_edge F hj hu with h | ⟨h, hlt⟩
  · exact absurd h hw
  · obtain ⟨p, hp⟩ := anc_parent h (fun c => hw (c ▸ ReflTransGen.refl))
    exact ⟨p, e, u, w, hp, hj, he, hu, anc_par F h hp (fun c => hw (c ▸ ReflTransGen.refl))⟩

theorem headB_iff (G : Gr J) (F : Forest J n rk P T) {p v : Nat} (hp : P p v) {x : Int} (hx : Low J rk P T v x) :
    (rk p : Int) ≤ x ↔ HeadB J P v := by
  obtain ⟨h1, h2, h3⟩ := hx
  have hlt := F.lt hp
  constructor
  · refine fun h => ⟨p, hp, fun e u w hj hu => ?_⟩
    rcases out_edge F hj hu with h4 | ⟨h4, h5⟩
    · exact Or.inl h4
    · have hwp := anc_par F h4 hp (by rintro rfl; omega)
      by_cases heu : (e : Int) = T u
      · obtain ⟨q, hq⟩ : ∃ q, P q u := by
          by_contra c
          have := F.root (fun p h => c ⟨p, h⟩)
          omega
        obtain ⟨f, f1, j2⟩ := F.edge hq
        have : e = f := by omega
        subst this
        have hwq : w = q := by
          rcases G.uniq j2 hj with ⟨h9, _⟩ | ⟨_, h9⟩
          · have := F.lt hq; rw [h9] at this; omega
          · exact h9
        subst hwq
        by_cases huv : v = u
        · subst huv; exact Or.inr (F.fn hq hp)
        · exact Or.inl (anc_par F hu hq huv)
      · have := h2 e u w hj heu hu
        rcases anc_rk F hwp with rfl | h6
        · exact Or.inr rfl
        · omega
  · rintro ⟨q, hq, h⟩
    have := F.fn hp hq
    subst this
    rcases h3 with h3 | ⟨e, u, w, hj, he, hu, hw⟩
    · omega
    · rcases h e u w hj hu with h4 | rfl
      · have := anc_le F h4; omega
      · omega

theorem not_headB (G : Gr J) (F : Forest J n rk P T) {p v : Nat} (hp : P p v) (h : ¬ HeadB J P v) :
    ∃ e u w, J e u w ∧ Anc P v u ∧ Anc P w p ∧ w ≠ p ∧ (e : Int) ≠ T u := by
  unfold HeadB at h
  push_neg at h
  obtain ⟨e, u, w, hj, hu, hw, hwp⟩ := h p hp
  rcases out_edge F hj hu with h | ⟨h, hlt⟩
  · exact absurd h hw
  · refine ⟨e, u, w, hj, hu, anc_par F h hp (fun c => hw (c ▸ ReflTransGen.refl)), hwp, fun heu => ?_⟩
    obtain ⟨q, hq⟩ : ∃ q, P q u := by
      by_contra c
      have := F.root (fun p h => c ⟨p, h⟩)
      omega
    obtain ⟨f, f1, j2⟩ := F.edge hq
    have : e = f := by omega
    subst this
    have hwq : w = q := by
      rcases G.uniq j2 hj with ⟨h9, _⟩ | ⟨_, h9⟩
      · have := F.lt hq; rw [h9] at this; omega
      · exact h9
    subst hwq
    by_cases huv : v = u
    · subst huv; exact hwp (F.fn hq hp)
    · exact hw (anc_par F hu hq huv)

/-! ### Heads -/

/-- `h` is the nearest ancestor of `v` with `H`. -/
inductive Hd (H : Nat → Prop) (P : Nat → Nat → Prop) : Nat → Nat → Prop
  | self {v : Nat} : H v → Hd H P v v
  | up {p v h : Nat} : ¬ H v → P p v → Hd H P p h → Hd H P v h

theorem hd_anc {H : Nat → Prop} {v h : Nat} (hd : Hd H P v h) : Anc P h v ∧ H h := by
  induction hd with
  | self h => exact ⟨ReflTransGen.refl, h⟩
  | up _ hp _ ih => exact ⟨ReflTransGen.tail ih.1 hp, ih.2⟩

theorem hd_fn (F : Forest J n rk P T) {H : Nat → Prop} {v h g : Nat} (h1 : Hd H P v h) (h2 : Hd H P v g) : h = g := by
  induction h1 with
  | self h =>
    cases h2 with
    | self _ => rfl
    | up h3 _ _ => exact absurd h h3
  | up h3 hp _ ih =>
    cases h2 with
    | self h => exact absurd h h3
    | up _ hq h4 => exact ih (F.fn hp hq ▸ h4)

/-- A head above `v` is above the head of `v`. -/
theorem hd_above (F : Forest J n rk P T) {H : Nat → Prop} {v h x : Nat} (hd : Hd H P v h) (hx : H x) (ha : Anc P x v) :
    Anc P x h := by
  induction hd with
  | self _ => exact ha
  | up h3 hp _ ih => exact ih (anc_par F ha hp (by rintro rfl; exact h3 hx))

/-! ### Two-edge-connected components -/

/-- Connected without the edge `e`. -/
def Conn (J : Nat → Nat → Nat → Prop) (e : Nat) : Nat → Nat → Prop := ReflTransGen (fun u w => ∃ f, f ≠ e ∧ J f u w)

/-- Connected, whichever edge is removed (also when none is: `e` need not be an edge of the graph). -/
def TE (J : Nat → Nat → Nat → Prop) (u v : Nat) : Prop := ∀ e, Conn J e u v

theorem conn_symm (G : Gr J) {e u v : Nat} (h : Conn J e u v) : Conn J e v u := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ hf ih =>
    obtain ⟨f, h1, h2⟩ := hf
    exact ReflTransGen.head ⟨f, h1, G.symm h2⟩ ih

/-- Along the tree. -/
theorem conn_tree (F : Forest J n rk P T) {e a b : Nat} (h : Anc P a b)
    (hT : ∀ x, Anc P a x → x ≠ a → Anc P x b → T x ≠ e) : Conn J e a b := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail h hp ih =>
    rename_i x y
    refine ReflTransGen.tail (ih (fun z h1 h2 h3 => hT z h1 h2 (h3.tail hp))) ?_
    obtain ⟨f, f1, j⟩ := F.edge hp
    refine ⟨f, fun c => hT y (h.tail hp) ?_ ReflTransGen.refl (by rw [f1, c]), j⟩
    rintro rfl
    have := anc_le F h
    have := F.lt hp
    omega

theorem te_par (G : Gr J) (F : Forest J n rk P T) {v : Nat} (h : ¬ HeadE J P T v) {q : Nat} (hq : P q v) : TE J q v := by
  obtain ⟨p, f, u, w, hp, hj, hf, hu, hw⟩ := not_headE F h
  have := F.fn hq hp
  subst this
  intro e
  by_cases he : T v = e
  · have hlt := F.lt hq
    have c1 : Conn J e w q := conn_tree F hw (fun x _ hxw hx c => by
      have : x ≠ v := by rintro rfl; have := anc_le F hx; omega
      obtain ⟨r, hr⟩ := anc_parent ‹Anc P w x› (Ne.symm hxw)
      exact this (tree_inj G F hr hq (c.trans he.symm)))
    have c2 : Conn J e v u := conn_tree F hu (fun x hx hxv _ c => by
      obtain ⟨r, hr⟩ := anc_parent hx (Ne.symm hxv)
      exact hxv (tree_inj G F hr hq (c.trans he.symm)))
    have c3 : Conn J e w u := ReflTransGen.single ⟨f, fun c => hf (by rw [he, c]), G.symm hj⟩
    exact ((conn_symm G c1).trans c3).trans (conn_symm G c2)
  · obtain ⟨g, g1, j⟩ := F.edge hq
    exact ReflTransGen.single ⟨g, fun c => he (by rw [g1, c]), j⟩

theorem te_head (G : Gr J) (F : Forest J n rk P T) {v h : Nat} (hd : Hd (HeadE J P T) P v h) : TE J h v := by
  induction hd with
  | self _ => exact fun _ => ReflTransGen.refl
  | up h3 hp _ ih => exact fun e => (ih e).trans (te_par G F h3 hp e)

theorem te_head_eq (F : Forest J n rk P T) {u v h g : Nat} (h1 : Hd (HeadE J P T) P u h) (h2 : Hd (HeadE J P T) P v g)
    (hg : rk g ≤ rk h) (ht : TE J u v) : h = g := by
  obtain ⟨a1, a2⟩ := hd_anc h1
  have key : ∀ x, Conn J (T h).toNat u x → Anc P h x := by
    intro x hx
    induction hx with
    | refl => exact a1
    | tail _ hf ih =>
      obtain ⟨f, f1, f2⟩ := hf
      exact a2 f _ _ f2 (fun c => f1 (by omega)) ih
  have h3 := hd_above F h2 a2 (key v (ht _))
  rcases anc_rk F h3 with e | e
  · exact e
  · omega

/-- Two vertices are in the same component when their heads are equal. -/
theorem te_iff (G : Gr J) (F : Forest J n rk P T) {u v h g : Nat} (h1 : Hd (HeadE J P T) P u h)
    (h2 : Hd (HeadE J P T) P v g) : h = g ↔ TE J u v := by
  constructor
  · rintro rfl e
    exact (conn_symm G (te_head G F h1 e)).trans (te_head G F h2 e)
  · intro ht
    rcases Nat.le_total (rk g) (rk h) with hg | hg
    · exact te_head_eq F h1 h2 hg ht
    · exact (te_head_eq F h2 h1 hg (fun e => conn_symm G (ht e))).symm

/-! ### Biconnected components -/

/-- The walk along the tree. -/
theorem tree_walk (F : Forest J n rk P T) {a b : Nat} (h : Anc P a b) :
    ∃ l, Wk J a l b ∧ (l.map Prod.snd).Nodup ∧ (∀ p ∈ l, T p.2 = (p.1 : Int) ∧ Anc P a p.2 ∧ p.2 ≠ a ∧ Anc P p.2 b) ∧
      ∀ x, Anc P a x → x ≠ a → Anc P x b → x ∈ l.map Prod.snd := by
  induction h with
  | refl =>
    refine ⟨[], rfl, by simp, by simp, fun x h1 h2 h3 => absurd ?_ h2⟩
    rcases anc_rk F h1 with e | e
    · exact e.symm
    · have := anc_le F h3; omega
  | tail h hp ih =>
    rename_i x y
    obtain ⟨l, w, nd, h1, h2⟩ := ih
    obtain ⟨e, e1, j⟩ := F.edge hp
    have hlt := F.lt hp
    have hle := anc_le F h
    refine ⟨l ++ [(e, y)], wk_append.mpr ⟨x, w, j, rfl⟩, ?_, ?_, ?_⟩
    · rw [List.map_append]
      refine List.nodup_append.mpr ⟨nd, by simp, fun z hz z' hz' c => ?_⟩
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hz'
      obtain ⟨p, hpl, rfl⟩ := List.mem_map.mp hz
      have := anc_le F (h1 p hpl).2.2.2
      rw [c, hz'] at this
      omega
    · intro p hpl
      rcases List.mem_append.mp hpl with hpl | hpl
      · obtain ⟨k1, k2, k3, k4⟩ := h1 p hpl
        exact ⟨k1, k2, k3, k4.tail hp⟩
      · simp only [List.mem_singleton] at hpl
        subst hpl
        exact ⟨e1, h.tail hp, by rintro rfl; dsimp only at hlt hle; omega, ReflTransGen.refl⟩
    · intro z z1 z2 z3
      rw [List.map_append]
      by_cases hz : z = y
      · subst hz; simp
      · exact List.mem_append_left _ (h2 z z1 z2 (anc_par F z3 hp hz))

/-- The cycle of an edge outside the tree. -/
theorem fund (G : Gr J) (F : Forest J n rk P T) {f u w : Nat} (hj : J f u w) (hw : Anc P w u) (hne : w ≠ u)
    (hf : (f : Int) ≠ T u) : ∃ l x, Cyc J l x ∧ f ∈ l.map Prod.fst ∧
      ∀ x (e : Nat), Anc P w x → x ≠ w → Anc P x u → T x = e → e ∈ l.map Prod.fst := by
  obtain ⟨l, h1, h2, h3, h4⟩ := tree_walk F hw
  refine ⟨l ++ [(f, w)], w, ⟨by simp, wk_append.mpr ⟨u, h1, hj, rfl⟩, ?_, ?_⟩, by simp, ?_⟩
  · rw [List.map_append]
    refine List.nodup_append.mpr ⟨?_, by simp, ?_⟩
    · -- different vertices have different edges
      have : ((l.map Prod.snd).map (fun x => (T x).toNat)) = l.map Prod.fst := by
        rw [List.map_map]
        refine List.map_congr_left (fun p hp => ?_)
        have := (h3 p hp).1
        simp only [Function.comp_apply]
        omega
      rw [← this]
      refine List.Nodup.map_on ?_ h2
      intro x hx y hy hxy
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hy
      obtain ⟨a1, a2, a3, _⟩ := h3 p hp
      obtain ⟨b1, b2, b3, _⟩ := h3 q hq
      obtain ⟨r, hr⟩ := anc_parent a2 (Ne.symm a3)
      obtain ⟨s, hs⟩ := anc_parent b2 (Ne.symm b3)
      exact tree_inj G F hr hs (by omega)
    · intro e he e' he' c
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at he'
      subst c
      subst he'
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
      obtain ⟨a1, a2, a3, a4⟩ := h3 p hp
      obtain ⟨r, hr⟩ := anc_parent a2 (Ne.symm a3)
      obtain ⟨g, g1, g2⟩ := F.edge hr
      have : p.1 = g := by omega
      rw [← this] at g2
      rcases G.uniq g2 hj with ⟨_, h⟩ | ⟨h, _⟩
      · exact a3 h.symm
      · rw [h] at hf; exact hf a1.symm
  · rw [List.map_append]
    refine List.nodup_append.mpr ⟨h2, by simp, ?_⟩
    intro x hx y hy c
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hy
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact (h3 p hp).2.2.1 (c.trans hy)
  · intro x e x1 x2 x3 x4
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (h4 x x1 x2 x3)
    have := (h3 p hp).1
    have : e = p.1 := by omega
    rw [this, List.map_append]
    exact List.mem_append_left _ (List.mem_map_of_mem hp)

/-- `u` is the lower endpoint of the edge `e`, which is not a loop. -/
def Lower (J : Nat → Nat → Nat → Prop) (rk : Nat → Nat) (e u : Nat) : Prop := ∃ w, J e u w ∧ rk w < rk u

/-- The edges of a block are on cycles with the edge of its head. -/
theorem block_head (G : Gr J) (F : Forest J n rk P T) {v h : Nat} (hd : Hd (HeadB J P) P v h) {e f : Nat}
    (he : T v = e) (hf : T h = f) : e = f ∨ OnCyc J e f := by
  induction hd generalizing e with
  | self _ => left; omega
  | up h3 hp h4 ih =>
    rename_i p v h
    obtain ⟨a1, q, hq, _⟩ := hd_anc h4
    obtain ⟨r, hr⟩ : ∃ r, P r p := by
      by_cases c : h = p
      · exact ⟨q, c ▸ hq⟩
      · exact anc_parent a1 c
    obtain ⟨g, g1, _⟩ := F.edge hr
    obtain ⟨k, u, w, hj, hu, hw, hwp, hk⟩ := not_headB G F hp h3
    have hlt := F.lt hp
    have hle := anc_le F hw
    have hle2 := anc_le F hu
    obtain ⟨l, x, hc, _, hl⟩ := fund G F hj ((hw.tail hp).trans hu) (by rintro rfl; omega) hk
    have c1 : OnCyc J e g := ⟨l, x, hc, hl v e (hw.tail hp) (by rintro rfl; omega) hu he,
      hl p g hw (Ne.symm hwp) ((ReflTransGen.single hp).trans hu) g1⟩
    rcases ih g1 hf with e2 | h2
    · right; rw [← e2]; exact c1
    · exact Or.inr (onCyc_trans G c1 h2)

theorem edge_head (G : Gr J) (F : Forest J n rk P T) {e u h f : Nat} (hl : Lower J rk e u) (hd : Hd (HeadB J P) P u h)
    (hf : T h = f) : e = f ∨ OnCyc J e f := by
  obtain ⟨w, hj, hlt⟩ := hl
  have hw : Anc P w u := by
    rcases F.cmp hj with h | h
    · have := anc_le F h; omega
    · exact h
  have hne : w ≠ u := by rintro rfl; omega
  obtain ⟨p, hp⟩ := anc_parent hw hne
  obtain ⟨g, g1, _⟩ := F.edge hp
  have h2 := block_head G F hd g1 hf
  by_cases he : (e : Int) = T u
  · have : e = g := by omega
    subst this; exact h2
  · obtain ⟨l, x, hc, c1, c2⟩ := fund G F hj hw hne he
    have c3 : OnCyc J e g := ⟨l, x, hc, c1, c2 u g hw (Ne.symm hne) ReflTransGen.refl g1⟩
    rcases h2 with e2 | h2
    · right; rw [← e2]; exact c3
    · exact Or.inr (onCyc_trans G c3 h2)

/-- The way out of a block goes through the parent of the head. -/
theorem leave {h p : Nat} (hB : ∀ e u w, J e u w → Anc P h u → Anc P h w ∨ w = p) {l : List (Nat × Nat)} {a b : Nat}
    (hw : Wk J a l b) (ha : Anc P h a) (hb : ¬ Anc P h b) : p ∈ l.map Prod.snd := by
  induction l generalizing a with
  | nil => exact absurd ((show a = b from hw) ▸ ha) hb
  | cons q l ih =>
    rcases hB _ _ _ hw.1 ha with h | h
    · exact List.mem_cons_of_mem _ (ih hw.2 h)
    · rw [← h]; simp

theorem enter (G : Gr J) {h p : Nat} (hB : ∀ e u w, J e u w → Anc P h u → Anc P h w ∨ w = p) {l : List (Nat × Nat)}
    {a b : Nat} (hw : Wk J a l b) (ha : ¬ Anc P h a) (hb : Anc P h b) : a = p ∨ p ∈ l.map Prod.snd := by
  induction l generalizing a with
  | nil => exact absurd ((show a = b from hw) ▸ hb) ha
  | cons q l ih =>
    by_cases hq : Anc P h q.2
    · rcases hB _ _ _ (G.symm hw.1) hq with h | h
      · exact absurd h ha
      · exact Or.inl h
    · rcases ih hw.2 hq with h | h
      · right; rw [← h]; simp
      · exact Or.inr (List.mem_cons_of_mem _ h)

theorem same_head (G : Gr J) (F : Forest J n rk P T) {e f u v h g : Nat} (hu : Lower J rk e u) (hv : Lower J rk f v)
    (h1 : Hd (HeadB J P) P u h) (h2 : Hd (HeadB J P) P v g) (hle : rk g ≤ rk h) (hc : OnCyc J e f) : h = g := by
  obtain ⟨a1, p, hp, hB⟩ := hd_anc h1
  have hHB : HeadB J P h := ⟨p, hp, hB⟩
  obtain ⟨w, hj, _⟩ := hu
  obtain ⟨w', hj', hlt'⟩ := hv
  obtain ⟨l0, x0, hc0, he0, hf0⟩ := hc
  obtain ⟨l, hcl, hpm⟩ := cyc_rot hc0 (cyc_ends G hc0 he0 hj).1
  have hf : f ∈ l.map Prod.fst := (hpm.map Prod.fst).mem_iff.mpr hf0
  have hph : ¬ Anc P h p := fun c => by have := anc_le F c; have := F.lt hp; omega
  -- all vertices of the cycle
  have key : ∀ z ∈ l.map Prod.snd, Anc P h z ∨ z = p := by
    intro z hz
    by_contra hcon
    push_neg at hcon
    obtain ⟨l1, l2, e1, w1, w2, _⟩ := wk_split hcl.2.1 hz
    have k1 := leave hB w1 a1 hcon.1
    have k2 := (enter G hB w2 hcon.1 a1).resolve_left hcon.2
    have nd := hcl.2.2.2
    rw [e1, List.map_append] at nd
    exact (List.nodup_append.mp nd).2.2 p k1 p k2 rfl
  obtain ⟨m1, m2⟩ := cyc_ends G hcl hf hj'
  have hhv : Anc P h v := by
    rcases key v m1 with c | rfl
    · exact c
    · rcases key w' m2 with c | rfl
      · have := anc_le F c; have := F.lt hp; omega
      · omega
  rcases anc_rk F (hd_above F h2 hHB hhv) with c | c
  · exact c
  · omega

/-- Two edges (no loops) are in the same component when the heads of their lower endpoints are equal. -/
theorem same_iff (G : Gr J) (F : Forest J n rk P T) {e f u v h g : Nat} (hu : Lower J rk e u) (hv : Lower J rk f v)
    (h1 : Hd (HeadB J P) P u h) (h2 : Hd (HeadB J P) P v g) (hne : e ≠ f) : h = g ↔ OnCyc J e f := by
  constructor
  · rintro rfl
    obtain ⟨_, p, hp, _⟩ := hd_anc h1
    obtain ⟨t, t1, _⟩ := F.edge hp
    rcases edge_head G F hu h1 t1 with rfl | c1
    · rcases edge_head G F hv h2 t1 with rfl | c2
      · exact absurd rfl hne
      · exact onCyc_symm c2
    · rcases edge_head G F hv h2 t1 with rfl | c2
      · exact c1
      · exact onCyc_trans G c1 (onCyc_symm c2)
  · intro hc
    rcases Nat.le_total (rk g) (rk h) with hg | hg
    · exact same_head G F hu hv h1 h2 hg hc
    · exact (same_head G F hv hu h2 h1 hg (onCyc_symm hc)).symm

end Trees

end Proofs.Bicc
