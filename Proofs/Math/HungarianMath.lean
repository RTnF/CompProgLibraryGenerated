import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # The assignment problem by shortest augmenting paths

`A k j` is the cost of the row `k` in the column `j`, `u` and `v` are the potentials of the rows and the columns, and
`row j` is the row assigned to the column `j` (negative: none). -/

namespace Proofs.Math.Hun

/-- The rows `< i` are assigned, and the potentials prove that the assignment is optimal. -/
structure Pot (m : Nat) (A : Nat → Nat → Int) (i : Nat) (u v row : Nat → Int) : Prop where
  feas : ∀ k < i, ∀ j < m, u k + v j ≤ A k j
  vle : ∀ j < m, v j ≤ 0
  free : ∀ j < m, row j < 0 → v j = 0
  lt : ∀ j < m, 0 ≤ row j → (row j).toNat < i
  tight : ∀ j < m, 0 ≤ row j → u (row j).toNat + v j = A (row j).toNat j
  inj : ∀ j < m, ∀ l < m, 0 ≤ row j → row j = row l → j = l
  cov : ∀ k < i, ∃ j < m, row j = k

/-- How the distance `d j` was found: from the row `i`, or through the column `prev j` in `S`. -/
def Par (A : Nat → Nat → Int) (i : Nat) (u v row d prev : Nat → Int) (S : List Nat) (j : Nat) : Prop :=
  (prev j = -1 ∧ d j = A i j - v j) ∨
    ∃ s ∈ S, prev j = s ∧ d j = d s + (A (row s).toNat j - u (row s).toNat - v j)

def Good (P : List Nat → Nat → Prop) : List Nat → Prop
  | [] => True
  | s :: S => P S s ∧ Good P S

theorem Good.imp {P Q : List Nat → Nat → Prop} : ∀ {S : List Nat}, Good P S →
    (∀ T s, (∀ x ∈ T, x ∈ S) → s ∈ S → P T s → Q T s) → Good Q S
  | [], _, _ => trivial
  | s :: S, ⟨h1, h2⟩, h => ⟨h S s (fun x hx => List.mem_cons_of_mem _ hx) (List.mem_cons_self) h1,
      h2.imp (fun T t hT ht => h T t (fun x hx => List.mem_cons_of_mem _ (hT x hx)) (List.mem_cons_of_mem _ ht))⟩

theorem Good.split {P : List Nat → Nat → Prop} {s : Nat} : ∀ {S : List Nat}, Good P S → S.Nodup → s ∈ S →
    ∃ T, T.length < S.length ∧ (∀ x ∈ T, x ∈ S) ∧ s ∉ T ∧ T.Nodup ∧ P T s ∧ Good P T
  | [], _, _, h => absurd h (by simp)
  | t :: S, ⟨h1, h2⟩, hn, hs => by
    rw [List.nodup_cons] at hn
    rcases List.mem_cons.mp hs with rfl | hs
    · exact ⟨S, by simp, fun x hx => List.mem_cons_of_mem _ hx, hn.1, hn.2, h1, h2⟩
    · obtain ⟨T, g1, g2, g3⟩ := Good.split h2 hn.2 hs
      exact ⟨T, by simp; omega, fun x hx => List.mem_cons_of_mem _ (g2 x hx), g3⟩

/-- The search from the row `i`: the columns `S` (the latest first) are finished. -/
structure Dij (m : Nat) (A : Nat → Nat → Int) (i : Nat) (u v row d prev : Nat → Int) (S : List Nat) : Prop where
  nodup : S.Nodup
  mem : ∀ s ∈ S, s < m ∧ 0 ≤ row s
  d0 : ∀ j < m, d j ≤ A i j - v j
  d1 : ∀ s ∈ S, ∀ j < m, d j ≤ d s + (A (row s).toNat j - u (row s).toNat - v j)
  mono : ∀ s ∈ S, ∀ j < m, j ∉ S → d s ≤ d j
  good : Good (Par A i u v row d prev) S
  par : ∀ j < m, j ∉ S → Par A i u v row d prev S j

variable {m : Nat} {A : Nat → Nat → Int} {i : Nat} {u v row d prev : Nat → Int} {S : List Nat}

theorem dij_init (h1 : ∀ j < m, d j = A i j - v j) (h2 : ∀ j < m, prev j = -1) : Dij m A i u v row d prev [] :=
  ⟨List.nodup_nil, by simp, fun j hj => le_of_eq (h1 j hj), by simp, by simp, trivial,
    fun j hj _ => Or.inl ⟨h2 j hj, h1 j hj⟩⟩

theorem dij_len (hP : Pot m A i u v row) (h : Dij m A i u v row d prev S) : S.length ≤ i := by
  rw [← List.toFinset_card_of_nodup h.nodup]
  have := Finset.card_le_card_of_injOn (s := S.toFinset) (t := Finset.range i) (fun s => (row s).toNat)
    (fun s hs => by
      have hs := h.mem s (by simpa using hs)
      simpa using hP.lt s hs.1 hs.2)
    (fun s hs t ht hst => by
      have hs := h.mem s (by simpa using hs)
      have ht := h.mem t (by simpa using ht)
      have hst : (row s).toNat = (row t).toNat := hst
      exact hP.inj s hs.1 t ht.1 hs.2 (by omega))
  simpa using this

theorem dij_free (hP : Pot m A i u v row) (h : Dij m A i u v row d prev S) (him : i < m) : ∃ j < m, j ∉ S := by
  by_contra hc
  have hsub : Finset.range m ⊆ S.toFinset := fun j hj => by
    by_contra hj2
    exact hc ⟨j, by simpa using hj, by simpa using hj2⟩
  have := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup h.nodup, Finset.card_range] at this
  have := dij_len hP h
  omega

theorem dij_step (hP : Pot m A i u v row) (h : Dij m A i u v row d prev S) {c : Nat} (hc : c < m) (hcS : c ∉ S)
    (hmin : ∀ j < m, j ∉ S → d c ≤ d j) (hr : 0 ≤ row c) {d' prev' : Nat → Int}
    (hd : ∀ j < m, (j ∉ c :: S ∧ d c + A (row c).toNat j - u (row c).toNat - v j < d j ∧
        d' j = d c + A (row c).toNat j - u (row c).toNat - v j ∧ prev' j = c) ∨
      ((j ∈ c :: S ∨ d j ≤ d c + A (row c).toNat j - u (row c).toNat - v j) ∧ d' j = d j ∧ prev' j = prev j)) :
    Dij m A i u v row d' prev' (c :: S) := by
  have hred : ∀ j < m, 0 ≤ A (row c).toNat j - u (row c).toNat - v j := fun j hj => by
    have := hP.feas _ (hP.lt c hc hr) j hj; omega
  have hin : ∀ s ∈ c :: S, s < m := fun s hs => by
    rcases List.mem_cons.mp hs with rfl | hs
    · exact hc
    · exact (h.mem s hs).1
  have hd1 : ∀ s ∈ c :: S, d' s = d s ∧ prev' s = prev s := fun s hs => by
    rcases hd s (hin s hs) with ⟨g, _⟩ | ⟨_, g⟩
    · exact absurd hs g
    · exact g
  have hle : ∀ j < m, d' j ≤ d j := fun j hj => by
    rcases hd j hj with ⟨_, g1, g2, _⟩ | ⟨_, g, _⟩ <;> omega
  have hsc : ∀ s ∈ c :: S, d s ≤ d c := fun s hs => by
    rcases List.mem_cons.mp hs with rfl | hs
    · exact le_refl _
    · exact h.mono s hs c hc hcS
  have hcc := hd1 c List.mem_cons_self
  have hpar : ∀ T j, (∀ x ∈ T, x ∈ S) → d' j = d j → prev' j = prev j → Par A i u v row d prev T j →
      Par A i u v row d' prev' T j := by
    rintro T j hT e1 e2 (⟨g1, g2⟩ | ⟨s, g1, g2, g3⟩)
    · exact Or.inl ⟨by rw [e2, g1], by rw [e1, g2]⟩
    · exact Or.inr ⟨s, g1, by rw [e2, g2], by rw [e1, (hd1 s (List.mem_cons_of_mem _ (hT s g1))).1, g3]⟩
  refine ⟨List.nodup_cons.mpr ⟨hcS, h.nodup⟩, fun s hs => ?_, fun j hj => (hle j hj).trans (h.d0 j hj),
    fun s hs j hj => ?_, fun s hs j hj hjs => ?_, ⟨?_, ?_⟩, fun j hj hjs => ?_⟩
  · rcases List.mem_cons.mp hs with rfl | hs
    · exact ⟨hc, hr⟩
    · exact h.mem s hs
  · rw [(hd1 s hs).1]
    have h1 := hle j hj
    rcases List.mem_cons.mp hs with rfl | hs
    · rcases hd j hj with ⟨_, g1, g2, _⟩ | ⟨g | g, g2, _⟩
      · omega
      · have := hsc j g; have := hred j hj; omega
      · omega
    · have := h.d1 s hs j hj; omega
  · rw [(hd1 s hs).1]
    have h1 := hsc s hs
    have hj2 : j ∉ S := fun hx => hjs (List.mem_cons_of_mem _ hx)
    have := hmin j hj hj2
    have := hred j hj
    rcases hd j hj with ⟨_, g1, g2, _⟩ | ⟨_, g2, _⟩ <;> omega
  · exact hpar S c (fun x hx => hx) hcc.1 hcc.2 (h.par c hc hcS)
  · exact h.good.imp (fun T s hT hs hp => hpar T s hT (hd1 s (List.mem_cons_of_mem _ hs)).1
      (hd1 s (List.mem_cons_of_mem _ hs)).2 hp)
  · have hj2 : j ∉ S := fun hx => hjs (List.mem_cons_of_mem _ hx)
    rcases hd j hj with ⟨_, g1, g2, g3⟩ | ⟨_, g2, g3⟩
    · exact Or.inr ⟨c, List.mem_cons_self, g3, by rw [hcc.1]; omega⟩
    · rcases h.par j hj hj2 with ⟨p1, p2⟩ | ⟨s, p1, p2, p3⟩
      · exact Or.inl ⟨by rw [g3, p1], by rw [g2, p2]⟩
      · exact Or.inr ⟨s, List.mem_cons_of_mem _ p1, by rw [g3, p2],
          by rw [g2, (hd1 s (List.mem_cons_of_mem _ p1)).1, p3]⟩

/-- An edge of the augmenting path is tight. -/
def TPar (A : Nat → Nat → Int) (i : Nat) (u v row prev : Nat → Int) (S : List Nat) (j : Nat) : Prop :=
  (prev j = -1 ∧ u i + v j = A i j) ∨
    ∃ s ∈ S, prev j = s ∧ u (row s).toNat + v j = A (row s).toNat j

/-- While the rows are shifted along the path: the column `c` is open. -/
structure Aug (m : Nat) (A : Nat → Nat → Int) (i : Nat) (u v row prev : Nat → Int) (S : List Nat) (c : Nat) : Prop where
  feas : ∀ k < i + 1, ∀ j < m, u k + v j ≤ A k j
  vle : ∀ j < m, v j ≤ 0
  free : ∀ j < m, j ≠ c → row j < 0 → v j = 0
  lt : ∀ j < m, j ≠ c → 0 ≤ row j → (row j).toNat < i
  tight : ∀ j < m, j ≠ c → 0 ≤ row j → u (row j).toNat + v j = A (row j).toNat j
  inj : ∀ j < m, ∀ l < m, j ≠ c → l ≠ c → 0 ≤ row j → row j = row l → j = l
  cov : ∀ k < i, ∃ j < m, j ≠ c ∧ row j = k
  hc : c < m
  hcS : c ∉ S
  nodup : S.Nodup
  mem : ∀ s ∈ S, s < m ∧ 0 ≤ row s
  good : Good (TPar A i u v row prev) S
  par : TPar A i u v row prev S c

theorem aug_init (hP : Pot m A i u v row) (h : Dij m A i u v row d prev S) {c : Nat} (hc : c < m) (hcS : c ∉ S)
    (hmin : ∀ j < m, j ∉ S → d c ≤ d j) (hr : row c < 0) {u' v' : Nat → Int}
    (hv : ∀ j < m, v' j = if j ∈ S then v j - (d c - d j) else v j)
    (hu : ∀ s ∈ S, u' (row s).toNat = u (row s).toNat + (d c - d s)) (hui : u' i = d c)
    (huo : ∀ k < i, (∀ s ∈ S, (row s).toNat ≠ k) → u' k = u k) : Aug m A i u' v' row prev S c := by
  have hsc : ∀ s ∈ S, d s ≤ d c := fun s hs => h.mono s hs c hc hcS
  have hvS : ∀ s ∈ S, v' s = v s - (d c - d s) := fun s hs => by rw [hv s (h.mem s hs).1, if_pos hs]
  have hvo : ∀ j < m, j ∉ S → v' j = v j := fun j hj hs => by rw [hv j hj, if_neg hs]
  have hvle : ∀ j < m, v' j ≤ v j := fun j hj => by
    by_cases hs : j ∈ S
    · rw [hvS j hs]; have := hsc j hs; omega
    · rw [hvo j hj hs]
  have hv2 : ∀ j < m, d c + v' j ≤ d j + v j := fun j hj => by
    by_cases hs : j ∈ S
    · rw [hvS j hs]; omega
    · rw [hvo j hj hs]; have := hmin j hj hs; omega
  have hpar : ∀ T j, (∀ x ∈ T, x ∈ S) → j < m → d c + v' j = d j + v j → Par A i u v row d prev T j →
      TPar A i u' v' row prev T j := by
    rintro T j hT hj e (⟨g1, g2⟩ | ⟨s, g1, g2, g3⟩)
    · exact Or.inl ⟨g1, by rw [hui]; omega⟩
    · exact Or.inr ⟨s, g1, g2, by rw [hu s (hT s g1)]; omega⟩
  refine ⟨fun k hk j hj => ?_, fun j hj => (hvle j hj).trans (hP.vle j hj), fun j hj _ hrj => ?_,
    fun j hj _ => hP.lt j hj, fun j hj _ hrj => ?_, fun j hj l hl _ _ => hP.inj j hj l hl, fun k hk => ?_, hc, hcS,
    h.nodup, h.mem, h.good.imp (fun T s hT hs hp => hpar T s hT (h.mem s hs).1 (by rw [hvS s hs]; omega) hp),
    hpar S c (fun x hx => hx) hc (by rw [hvo c hc hcS]) (h.par c hc hcS)⟩
  · have h2 := hv2 j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
    · by_cases hs : ∃ s ∈ S, (row s).toNat = k
      · obtain ⟨s, hs, rfl⟩ := hs
        rw [hu s hs]
        have := h.d1 s hs j hj; omega
      · rw [huo k hk (fun s hs' e => hs ⟨s, hs', e⟩)]
        have := hP.feas k hk j hj
        have := hvle j hj; omega
    · rw [hui]; have := h.d0 j hj; omega
  · rw [hvo j hj (fun hs => by have := (h.mem j hs).2; omega)]; exact hP.free j hj hrj
  · by_cases hs : j ∈ S
    · rw [hu j hs, hvS j hs]; have := hP.tight j hj hrj; omega
    · rw [hvo j hj hs, huo _ (hP.lt j hj hrj), hP.tight j hj hrj]
      intro s hs' e
      have hm := h.mem s hs'
      exact hs (hP.inj s hm.1 j hj hm.2 (by omega) ▸ hs')
  · obtain ⟨j, hj, e⟩ := hP.cov k hk
    exact ⟨j, hj, by rintro rfl; omega, e⟩

theorem aug_prev {c : Nat} (h : Aug m A i u v row prev S c) (hp : 0 ≤ prev c) : ∃ s ∈ S, prev c = s ∧
    u (row s).toNat + v c = A (row s).toNat c := by
  rcases h.par with ⟨g, _⟩ | g
  · omega
  · exact g

theorem aug_step {c s : Nat} (h : Aug m A i u v row prev S c) (hs : s ∈ S)
    (ht : u (row s).toNat + v c = A (row s).toNat c) {row' : Nat → Int} (h1 : row' c = row s)
    (h2 : ∀ j < m, j ≠ c → row' j = row j) : ∃ T, T.length < S.length ∧ Aug m A i u v row' prev T s := by
  obtain ⟨T, g1, g2, g3, g4, g5, g6⟩ := h.good.split h.nodup hs
  have hsm := h.mem s hs
  have hsc : s ≠ c := fun e => h.hcS (e ▸ hs)
  have hT : ∀ x ∈ T, x < m ∧ row' x = row x := fun x hx => by
    have hx := g2 x hx
    exact ⟨(h.mem x hx).1, h2 x (h.mem x hx).1 (fun e => h.hcS (e ▸ hx))⟩
  have hpar : ∀ T' j, (∀ x ∈ T', x ∈ T) → TPar A i u v row prev T' j → TPar A i u v row' prev T' j := by
    rintro T' j hT' (g | ⟨x, p1, p2, p3⟩)
    · exact Or.inl g
    · exact Or.inr ⟨x, p1, p2, by rw [(hT x (hT' x p1)).2]; exact p3⟩
  refine ⟨T, g1, h.feas, h.vle, fun j hj hjs hr => ?_, fun j hj hjs hr => ?_, fun j hj hjs hr => ?_,
    fun j hj l hl hjs hls hr e => ?_, fun k hk => ?_, hsm.1, g3, g4,
    fun x hx => ⟨(hT x hx).1, by rw [(hT x hx).2]; exact (h.mem x (g2 x hx)).2⟩,
    g6.imp (fun T' x h' _ hp => hpar T' x h' hp), hpar T s (fun x hx => hx) g5⟩
  · by_cases hjc : j = c
    · subst hjc; rw [h1] at hr; omega
    · rw [h2 j hj hjc] at hr; exact h.free j hj hjc hr
  · by_cases hjc : j = c
    · subst hjc; rw [h1] at hr ⊢; exact h.lt s hsm.1 hsc hr
    · rw [h2 j hj hjc] at hr ⊢; exact h.lt j hj hjc hr
  · by_cases hjc : j = c
    · subst hjc; rw [h1]; exact ht
    · rw [h2 j hj hjc] at hr ⊢; exact h.tight j hj hjc hr
  · by_cases hjc : j = c <;> by_cases hlc : l = c
    · rw [hjc, hlc]
    · subst hjc
      rw [h1, h2 l hl hlc] at e
      rw [h1] at hr
      exact absurd (h.inj s hsm.1 l hl hsc hlc hr e).symm hls
    · subst hlc
      rw [h1, h2 j hj hjc] at e
      rw [h2 j hj hjc] at hr
      exact absurd (h.inj j hj s hsm.1 hjc hsc hr e) hjs
    · rw [h2 j hj hjc, h2 l hl hlc] at e
      rw [h2 j hj hjc] at hr
      exact h.inj j hj l hl hjc hlc hr e
  · obtain ⟨j, hj, hjc, e⟩ := h.cov k hk
    by_cases hjs : j = s
    · subst hjs; exact ⟨c, h.hc, fun e => hsc e.symm, by rw [h1, e]⟩
    · exact ⟨j, hj, hjs, by rw [h2 j hj hjc, e]⟩

theorem aug_done {c : Nat} (h : Aug m A i u v row prev S c) (hp : prev c < 0) {row' : Nat → Int} (h1 : row' c = i)
    (h2 : ∀ j < m, j ≠ c → row' j = row j) : Pot m A (i + 1) u v row' := by
  have ht : u i + v c = A i c := by
    rcases h.par with ⟨_, g⟩ | ⟨s, _, g, _⟩
    · exact g
    · omega
  refine ⟨h.feas, h.vle, fun j hj hr => ?_, fun j hj hr => ?_, fun j hj hr => ?_, fun j hj l hl hr e => ?_,
    fun k hk => ?_⟩
  · by_cases hjc : j = c
    · subst hjc; rw [h1] at hr; omega
    · rw [h2 j hj hjc] at hr; exact h.free j hj hjc hr
  · by_cases hjc : j = c
    · subst hjc; rw [h1]; simp
    · rw [h2 j hj hjc] at hr ⊢; have := h.lt j hj hjc hr; omega
  · by_cases hjc : j = c
    · subst hjc; rw [h1]; exact ht
    · rw [h2 j hj hjc] at hr ⊢; exact h.tight j hj hjc hr
  · by_cases hjc : j = c <;> by_cases hlc : l = c
    · rw [hjc, hlc]
    · subst hjc
      rw [h1, h2 l hl hlc] at e
      have := h.lt l hl hlc (by omega); omega
    · subst hlc
      rw [h1, h2 j hj hjc] at e
      rw [h2 j hj hjc] at hr
      have := h.lt j hj hjc hr; omega
    · rw [h2 j hj hjc, h2 l hl hlc] at e
      rw [h2 j hj hjc] at hr
      exact h.inj j hj l hl hjc hlc hr e
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
    · obtain ⟨j, hj, hjc, e⟩ := h.cov k hk
      exact ⟨j, hj, by rw [h2 j hj hjc, e]⟩
    · exact ⟨c, h.hc, h1⟩

/-- `to_` assigns different columns to the rows with the least total cost. -/
structure Opt (n m : Nat) (A : Nat → Nat → Int) (to_ : Nat → Nat) (cost : Int) : Prop where
  lt : ∀ k < n, to_ k < m
  inj : ∀ k < n, ∀ l < n, to_ k = to_ l → k = l
  eq : cost = ∑ k ∈ Finset.range n, A k (to_ k)
  le : ∀ f : Nat → Nat, (∀ k < n, f k < m) → (∀ k < n, ∀ l < n, f k = f l → k = l) →
    cost ≤ ∑ k ∈ Finset.range n, A k (f k)

theorem opt_done {n : Nat} (h : Pot m A n u v row) {to_ : Nat → Nat} (hto : ∀ j < m, 0 ≤ row j → to_ (row j).toNat = j) :
    Opt n m A to_ (∑ j ∈ Finset.range m, if 0 ≤ row j then A (row j).toNat j else 0) := by
  have h1 : ∀ k < n, to_ k < m ∧ row (to_ k) = k := fun k hk => by
    obtain ⟨j, hj, e⟩ := h.cov k hk
    have := hto j hj (by omega)
    rw [e, Int.toNat_natCast] at this
    rw [this]; exact ⟨hj, e⟩
  have hinj : ∀ k < n, ∀ l < n, to_ k = to_ l → k = l := fun k hk l hl e => by
    have e1 := (h1 k hk).2
    rw [e, (h1 l hl).2] at e1
    omega
  have hsum : ∀ f : Nat → Int, (∑ j ∈ Finset.range m, if 0 ≤ row j then f j else 0) =
      ∑ k ∈ Finset.range n, f (to_ k) := fun f => by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij' (fun j _ => (row j).toNat) (fun k _ => to_ k) ?_ ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
      exact h.lt j hj.1 hj.2
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
      exact ⟨(h1 k hk).1, by rw [(h1 k hk).2]; omega⟩
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj
      exact hto j hj.1 hj.2
    · intro k hk
      simp only [Finset.mem_range] at hk
      simp [(h1 k hk).2]
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj
      rw [hto j hj.1 hj.2]
  have hc : (∑ j ∈ Finset.range m, if 0 ≤ row j then A (row j).toNat j else 0) =
      ∑ k ∈ Finset.range n, A k (to_ k) := by
    rw [hsum (fun j => A (row j).toNat j)]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    rw [(h1 k (by simpa using hk)).2, Int.toNat_natCast]
  refine ⟨fun k hk => (h1 k hk).1, hinj, hc, fun f hf hfi => ?_⟩
  have e1 : (∑ k ∈ Finset.range n, A k (to_ k)) = ∑ k ∈ Finset.range n, u k + ∑ j ∈ Finset.range m, v j := by
    have : (∑ j ∈ Finset.range m, v j) = ∑ k ∈ Finset.range n, v (to_ k) := by
      rw [← hsum v]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      split
      · rfl
      · exact h.free j (by simpa using hj) (by omega)
    rw [this, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hk := h1 k (by simpa using hk)
    have := h.tight _ hk.1 (by rw [hk.2]; omega)
    rw [hk.2, Int.toNat_natCast] at this
    exact this.symm
  have e2 : ∑ j ∈ Finset.range m, v j ≤ ∑ k ∈ Finset.range n, v (f k) := by
    have hi : Set.InjOn f (Finset.range n : Set Nat) := fun k hk l hl e =>
      hfi k (by simpa using hk) l (by simpa using hl) e
    rw [← Finset.sum_image (f := v) hi]
    have hsub : (Finset.range n).image f ⊆ Finset.range m := fun j hj => by
      simp only [Finset.mem_image, Finset.mem_range] at hj ⊢
      obtain ⟨k, hk, rfl⟩ := hj
      exact hf k hk
    have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j => - v j) hsub
      (fun j hj _ => by have := h.vle j (by simpa using hj); omega)
    simp only [Finset.sum_neg_distrib] at this
    omega
  have e3 : ∑ k ∈ Finset.range n, (u k + v (f k)) ≤ ∑ k ∈ Finset.range n, A k (f k) :=
    Finset.sum_le_sum (fun k hk => h.feas k (by simpa using hk) _ (hf k (by simpa using hk)))
  rw [Finset.sum_add_distrib] at e3
  rw [hc, e1]
  omega

end Proofs.Math.Hun
