import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Minimum spanning forests (library/graph/kruskal.hpp)

A graph is a list `P` of vertex pairs (undirected edges). `Conn P x y`: `x` and `y` are joined by a path.
`Forest P`: `P` is built by adding edges that each join two vertices not yet connected (no edge closes a cycle).
`comps n P`: the number of connected components on the vertices `0 .. n-1`.

* `forest_length`: a forest on `0 .. n-1` has `n - comps n P` edges.
* `comps_anti`: more connections, fewer components.
-/

namespace Proofs.KruskalMath

/-- `x` and `y` are joined by a path of edges of `P` (in either direction). -/
inductive Conn (P : List (Nat × Nat)) : Nat → Nat → Prop
  | refl (x : Nat) : Conn P x x
  | step {x y z : Nat} : Conn P x y → ((y, z) ∈ P ∨ (z, y) ∈ P) → Conn P x z

namespace Conn
variable {P Q : List (Nat × Nat)}

theorem trans {x y z : Nat} (h1 : Conn P x y) (h2 : Conn P y z) : Conn P x z := by
  induction h2 with
  | refl => exact h1
  | step _ he ih => exact step ih he

theorem edge {x y : Nat} (h : (x, y) ∈ P ∨ (y, x) ∈ P) : Conn P x y := step (refl x) h

theorem symm {x y : Nat} (h : Conn P x y) : Conn P y x := by
  induction h with
  | refl => exact refl _
  | step _ he ih => exact trans (edge (Or.symm he)) ih

/-- If every edge of `P` is connected in `Q`, every path of `P` is. -/
theorem lift {x y : Nat} (h : Conn P x y) (hPQ : ∀ e ∈ P, Conn Q e.1 e.2) : Conn Q x y := by
  induction h with
  | refl => exact refl _
  | step _ he ih =>
    rcases he with he | he
    · exact trans ih (hPQ _ he)
    · exact trans ih (symm (hPQ _ he))

theorem mono {x y : Nat} (h : Conn P x y) (hPQ : ∀ e ∈ P, e ∈ Q) : Conn Q x y :=
  lift h (fun e he => edge (Or.inl (hPQ e he)))

theorem nil {x y : Nat} (h : Conn [] x y) : x = y := by
  induction h with
  | refl => rfl
  | step _ he _ => simp at he

/-- A path after adding `(u, v)`: a path of `P`, or one that crosses the new edge once. -/
theorem snoc_iff {u v x y : Nat} :
    Conn (P ++ [(u, v)]) x y ↔ Conn P x y ∨ (Conn P x u ∧ Conn P v y) ∨ (Conn P x v ∧ Conn P u y) := by
  constructor
  · intro h
    induction h with
    | refl => exact Or.inl (refl _)
    | @step y z _ he ih =>
      have he' : ((y, z) ∈ P ∨ (z, y) ∈ P) ∨ (y = u ∧ z = v) ∨ (y = v ∧ z = u) := by
        simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq] at he
        tauto
      rcases he' with he' | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (step h he')
        · exact Or.inr (Or.inl ⟨h1, step h2 he'⟩)
        · exact Or.inr (Or.inr ⟨h1, step h2 he'⟩)
      · rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr (Or.inl ⟨h, refl _⟩)
        · exact Or.inr (Or.inl ⟨h1, refl _⟩)
        · exact Or.inl h1
      · rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr (Or.inr ⟨h, refl _⟩)
        · exact Or.inl h1
        · exact Or.inr (Or.inr ⟨h1, refl _⟩)
  · have hm : ∀ {a b}, Conn P a b → Conn (P ++ [(u, v)]) a b := fun h => mono h (fun e he => by simp [he])
    have huv : Conn (P ++ [(u, v)]) u v := edge (Or.inl (by simp))
    rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact hm h
    · exact trans (trans (hm h1) huv) (hm h2)
    · exact trans (trans (hm h1) (symm huv)) (hm h2)

end Conn

/-- No edge closes a cycle: each edge joins two vertices that the earlier edges do not connect. -/
inductive Forest : List (Nat × Nat) → Prop
  | nil : Forest []
  | snoc {P : List (Nat × Nat)} {u v : Nat} : Forest P → ¬ Conn P u v → Forest (P ++ [(u, v)])

theorem Forest.filter {P : List (Nat × Nat)} (h : Forest P) (q : Nat × Nat → Bool) : Forest (P.filter q) := by
  induction h with
  | nil => exact Forest.nil
  | @snoc P u v _ hne ih =>
    rw [List.filter_append]
    by_cases hq : q (u, v)
    · simp only [List.filter_cons, hq, ite_true, List.filter_nil]
      exact Forest.snoc ih (fun hc => hne (Conn.mono hc (fun e he => (List.mem_filter.mp he).1)))
    · simp only [List.filter_cons, hq, List.filter_nil, Bool.false_eq_true, if_false, List.append_nil]
      exact ih

theorem Forest.sublist {P : List (Nat × Nat)} (h : Forest P) {Q : List (Nat × Nat)} (hQ : Q.Sublist P) : Forest Q := by
  induction h generalizing Q with
  | nil => rw [List.sublist_nil.mp hQ]; exact Forest.nil
  | @snoc P u v _ hne ih =>
    obtain ⟨r1, r2, rfl, h1, h2⟩ := List.sublist_append_iff.mp hQ
    rcases List.sublist_singleton.mp h2 with e | e
    · rw [e, List.append_nil]; exact ih h1
    · rw [e]
      exact Forest.snoc (ih h1) (fun hc => hne (Conn.mono hc (fun x hx => h1.subset hx)))

open Classical in
/-- The components on `0 .. n-1`, counted by their least vertex. -/
noncomputable def comps (n : Nat) (P : List (Nat × Nat)) : Nat :=
  ((List.range n).filter (fun x => decide (∀ y < x, ¬ Conn P x y))).length

/-- `x` is the least vertex of its component. -/
def Rep (P : List (Nat × Nat)) (x : Nat) : Prop := ∀ y < x, ¬ Conn P x y

open Classical in
theorem comps_eq (n : Nat) (P : List (Nat × Nat)) : comps n P = (List.range n).countP (fun x => decide (Rep P x)) := by
  unfold comps Rep; rw [List.countP_eq_length_filter]; congr; funext x; apply Bool.eq_iff_iff.mpr; simp

open Classical in
theorem comps_nil (n : Nat) : comps n [] = n := by
  rw [comps_eq, List.countP_eq_length.mpr]
  · simp
  · intro x _
    simp only [decide_eq_true_eq]
    intro y hy hc
    have := Conn.nil hc; omega

open Classical in
theorem comps_anti (n : Nat) {P Q : List (Nat × Nat)} (h : ∀ x y, Conn P x y → Conn Q x y) :
    comps n Q ≤ comps n P := by
  rw [comps_eq, comps_eq]
  apply List.countP_mono_left
  intro x _ hx
  simp only [decide_eq_true_eq] at hx ⊢
  exact fun y hy hc => hx y hy (h _ _ hc)

theorem exists_rep (P : List (Nat × Nat)) (x : Nat) : ∃ r, r ≤ x ∧ Conn P x r ∧ Rep P r := by
  classical
  have hex : ∃ r, Conn P x r := ⟨x, Conn.refl x⟩
  refine ⟨Nat.find hex, Nat.find_min' hex (Conn.refl x), Nat.find_spec hex, fun y hy hc => ?_⟩
  exact Nat.find_min hex hy (Conn.trans (Nat.find_spec hex) hc)

theorem rep_unique {P : List (Nat × Nat)} {a b : Nat} (ha : Rep P a) (hb : Rep P b) (h : Conn P a b) : a = b := by
  rcases Nat.lt_trichotomy a b with hab | hab | hab
  · exact absurd (Conn.symm h) (hb a hab)
  · exact hab
  · exact absurd h (ha b hab)

theorem countP_erase_one {l : List Nat} (hl : l.Nodup) {M : Nat} (hM : M ∈ l) (p q : Nat → Bool)
    (hp : p M = true) (hq : q M = false) (h : ∀ x ∈ l, x ≠ M → q x = p x) : l.countP q + 1 = l.countP p := by
  induction l with
  | nil => simp at hM
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    rw [List.countP_cons, List.countP_cons]
    by_cases ha : a = M
    · subst ha
      have ht : t.countP q = t.countP p := by
        apply List.countP_congr
        intro x hx
        have := h x (List.mem_cons_of_mem _ hx) (fun e => hl.1 (e ▸ hx))
        rw [this]
      simp [hp, hq, ht]
    · have hMt : M ∈ t := by
        rcases List.mem_cons.mp hM with e | e
        · exact absurd e.symm ha
        · exact e
      have := ih hl.2 hMt (fun x hx hxM => h x (List.mem_cons_of_mem _ hx) hxM)
      rw [h a List.mem_cons_self ha]
      omega

open Classical in
/-- Adding an edge between two components merges them: one component fewer. -/
theorem comps_snoc (n : Nat) (P : List (Nat × Nat)) {u v : Nat} (hu : u < n) (hv : v < n) (hne : ¬ Conn P u v) :
    comps n (P ++ [(u, v)]) + 1 = comps n P := by
  obtain ⟨a, hau, hua, ha⟩ := exists_rep P u
  obtain ⟨b, hbv, hvb, hb⟩ := exists_rep P v
  have hab : a ≠ b := fun e => hne (Conn.trans hua (Conn.trans (e ▸ Conn.refl a) (Conn.symm hvb)))
  have key : ∀ x, Rep (P ++ [(u, v)]) x ↔ Rep P x ∧ x ≠ max a b := by
    intro x
    constructor
    · intro hx
      refine ⟨fun y hy hc => hx y hy (Conn.snoc_iff.mpr (Or.inl hc)), fun hxM => ?_⟩
      -- the larger of `a`, `b` is connected to the smaller after the merge
      have hba : Conn (P ++ [(u, v)]) b a := Conn.snoc_iff.mpr (Or.inr (Or.inr ⟨Conn.symm hvb, hua⟩))
      rcases Nat.lt_or_gt_of_ne hab with hlt | hlt
      · rw [max_eq_right hlt.le] at hxM; subst hxM; exact hx a hlt hba
      · rw [max_eq_left hlt.le] at hxM; subst hxM; exact hx b hlt (Conn.symm hba)
    · rintro ⟨hx, hxM⟩ y hy hc
      rcases Conn.snoc_iff.mp hc with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hx y hy h
      · have hxa : x = a := rep_unique hx ha (Conn.trans h1 hua)
        subst hxa
        have hlt : x < b := by
          rcases Nat.lt_or_gt_of_ne hab with h' | h'
          · exact h'
          · exact absurd (max_eq_left h'.le).symm hxM
        exact hb y (by omega) (Conn.trans (Conn.symm hvb) h2)
      · have hxb : x = b := rep_unique hx hb (Conn.trans h1 hvb)
        subst hxb
        have hlt : x < a := by
          rcases Nat.lt_or_gt_of_ne hab with h' | h'
          · exact absurd (max_eq_right h'.le).symm hxM
          · exact h'
        exact ha y (by omega) (Conn.trans (Conn.symm hua) h2)
  rw [comps_eq, comps_eq]
  apply countP_erase_one List.nodup_range (M := max a b)
  · simp only [List.mem_range]; omega
  · simp only [decide_eq_true_eq]
    rcases le_total a b with h | h
    · rw [max_eq_right h]; exact hb
    · rw [max_eq_left h]; exact ha
  · simp only [decide_eq_false_iff_not, key]; simp
  · intro x _ hxM
    simp only [key, hxM, ne_eq, not_false_eq_true, and_true]

/-- A forest on `0 .. n-1` has `n - comps n P` edges. -/
theorem forest_length (n : Nat) {P : List (Nat × Nat)} (hF : Forest P) (hP : ∀ e ∈ P, e.1 < n ∧ e.2 < n) :
    P.length + comps n P = n := by
  induction hF with
  | nil => simp [comps_nil]
  | @snoc P u v hF hne ih =>
    have huv : u < n ∧ v < n := by simpa using hP (u, v) (by simp)
    have h1 := comps_snoc n P huv.1 huv.2 hne
    have h2 := ih (fun e he => hP e (by simp [he]))
    simp only [List.length_append, List.length_singleton]
    omega

section Sums

variable {T : Type} [LinearOrder T] [AddCommMonoid T] [IsOrderedAddMonoid T]

theorem exists_max (l : List T) (h : l ≠ []) : ∃ B ∈ l, ∀ x ∈ l, x ≤ B := by
  induction l with
  | nil => exact absurd rfl h
  | cons a t ih =>
    by_cases ht : t = []
    · subst ht; exact ⟨a, by simp, by simp⟩
    · obtain ⟨B, hB, hmax⟩ := ih ht
      rcases le_total a B with hab | hab
      · exact ⟨B, List.mem_cons_of_mem _ hB, by
          intro x hx; rcases List.mem_cons.mp hx with e | e
          · rw [e]; exact hab
          · exact hmax x e⟩
      · exact ⟨a, List.mem_cons_self, by
          intro x hx; rcases List.mem_cons.mp hx with e | e
          · rw [e]
          · exact le_trans (hmax x e) hab⟩

theorem countP_erase_le (l : List T) {A : T} (hA : A ∈ l) (w : T) :
    l.countP (fun x => decide (x ≤ w)) = (l.erase A).countP (fun x => decide (x ≤ w)) + (if A ≤ w then 1 else 0) := by
  have hp := List.perm_cons_erase hA
  rw [hp.countP_eq, List.countP_cons]
  by_cases h : A ≤ w <;> simp [h]

theorem countP_all (l : List T) (w : T) (h : ∀ x ∈ l, x ≤ w) : l.countP (fun x => decide (x ≤ w)) = l.length :=
  List.countP_eq_length.mpr (fun x hx => by simpa using h x hx)

/-- If, for every threshold, `a` has at least as many elements below it as `b`, then `sum a ≤ sum b`
(the `k`-th smallest of `a` is at most the `k`-th smallest of `b`). -/
theorem sum_le_of_count (n : Nat) (a b : List T) (ha : a.length = n) (hb : b.length = n)
    (h : ∀ w, b.countP (fun x => decide (x ≤ w)) ≤ a.countP (fun x => decide (x ≤ w))) : a.sum ≤ b.sum := by
  induction n generalizing a b with
  | zero => rw [List.length_eq_zero_iff.mp ha, List.length_eq_zero_iff.mp hb]
  | succ n ih =>
    obtain ⟨B, hB, hBmax⟩ := exists_max b (by intro e; rw [e] at hb; simp at hb)
    obtain ⟨A, hA, hAmax⟩ := exists_max a (by intro e; rw [e] at ha; simp at ha)
    have hAB : A ≤ B := by
      have h1 := h B
      rw [countP_all b B hBmax, hb] at h1
      have h2 : a.countP (fun x => decide (x ≤ B)) = a.length :=
        le_antisymm (List.countP_le_length) (by omega)
      have := List.countP_eq_length.mp h2 A hA
      simpa using this
    have hla : (a.erase A).length = n := by rw [List.length_erase_of_mem hA]; omega
    have hlb : (b.erase B).length = n := by rw [List.length_erase_of_mem hB]; omega
    have hrec := ih (a.erase A) (b.erase B) hla hlb (by
      intro w
      have ca := countP_erase_le a hA w
      have cb := countP_erase_le b hB w
      have hw := h w
      by_cases hBw : B ≤ w
      · have hAw : A ≤ w := le_trans hAB hBw
        rw [countP_all (b.erase B) w (fun x hx => le_trans (hBmax x (List.mem_of_mem_erase hx)) hBw),
          countP_all (a.erase A) w (fun x hx => le_trans (hAmax x (List.mem_of_mem_erase hx)) hAw), hla, hlb]
      · rw [if_neg hBw] at cb
        by_cases hAw : A ≤ w
        · rw [countP_all (a.erase A) w (fun x hx => le_trans (hAmax x (List.mem_of_mem_erase hx)) hAw), hla]
          rw [← hlb]; exact List.countP_le_length
        · rw [if_neg hAw] at ca
          omega)
    rw [(List.perm_cons_erase hA).sum_eq, (List.perm_cons_erase hB).sum_eq, List.sum_cons, List.sum_cons]
    exact add_le_add hAB hrec

end Sums

section MSF

variable {T : Type} [LinearOrder T] [AddCommMonoid T] [IsOrderedAddMonoid T]

/-- The edges `S` (indices below `m`; edge `i` joins `(ends i).1` and `(ends i).2`) form a spanning forest: no cycle,
and they connect the endpoints of every edge. -/
def SpanningForest (m : Nat) (ends : Nat → Nat × Nat) (S : List Nat) : Prop :=
  (∀ i ∈ S, i < m) ∧ Forest (S.map ends) ∧ ∀ i < m, Conn (S.map ends) (ends i).1 (ends i).2

/-- `K` is a spanning forest of minimum total cost. -/
def IsMSF (m : Nat) (ends : Nat → Nat × Nat) (cost : Nat → T) (K : List Nat) : Prop :=
  SpanningForest m ends K ∧ ∀ S, SpanningForest m ends S → (K.map cost).sum ≤ (S.map cost).sum

theorem countP_map_le (K : List Nat) (cost : Nat → T) (w : T) :
    (K.map cost).countP (fun x => decide (x ≤ w)) = (K.filter (fun j => decide (cost j ≤ w))).length := by
  rw [List.countP_map, List.countP_eq_length_filter]; rfl

/-- The cycle property gives optimality: if `K` is a forest and every edge `i` is spanned by the edges of `K` that
cost at most `cost i`, then `K` is a minimum spanning forest. -/
theorem msf_of_cycle (n m : Nat) (ends : Nat → Nat × Nat) (cost : Nat → T)
    (hends : ∀ i < m, (ends i).1 < n ∧ (ends i).2 < n) (K : List Nat) (hK : ∀ i ∈ K, i < m)
    (hF : Forest (K.map ends))
    (hcyc : ∀ i < m, Conn ((K.filter (fun j => decide (cost j ≤ cost i))).map ends) (ends i).1 (ends i).2) :
    IsMSF m ends cost K := by
  have hpairs : ∀ (S : List Nat), (∀ i ∈ S, i < m) → ∀ e ∈ S.map ends, e.1 < n ∧ e.2 < n := by
    intro S hS e he
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp he
    exact hends i (hS i hi)
  have hspan : ∀ i < m, Conn (K.map ends) (ends i).1 (ends i).2 := fun i hi =>
    Conn.mono (hcyc i hi) (fun e he => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp he
      exact List.mem_map.mpr ⟨j, (List.mem_filter.mp hj).1, rfl⟩)
  refine ⟨⟨hK, hF, hspan⟩, fun S ⟨hS, hSF, hSspan⟩ => ?_⟩
  -- every edge of one spanning forest is connected in the other
  have hlift : ∀ (A B : List Nat), (∀ i ∈ A, i < m) → (∀ i < m, Conn (B.map ends) (ends i).1 (ends i).2) →
      ∀ x y, Conn (A.map ends) x y → Conn (B.map ends) x y := by
    intro A B hA hB x y h
    exact Conn.lift h (fun e he => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp he
      exact hB i (hA i hi))
  have lK := forest_length n hF (hpairs K hK)
  have lS := forest_length n hSF (hpairs S hS)
  have cKS := comps_anti n (hlift K S hK hSspan)
  have cSK := comps_anti n (hlift S K hS hspan)
  simp only [List.length_map] at lK lS
  apply sum_le_of_count K.length
  · simp
  · simp; omega
  · intro w
    rw [countP_map_le, countP_map_le]
    have hsubK : ((K.filter (fun j => decide (cost j ≤ w))).map ends).Sublist (K.map ends) :=
      (List.filter_sublist).map ends
    have hsubS : ((S.filter (fun j => decide (cost j ≤ w))).map ends).Sublist (S.map ends) :=
      (List.filter_sublist).map ends
    have hfK := forest_length n (hF.sublist hsubK) (fun e he => hpairs K hK e (hsubK.subset he))
    have hfS := forest_length n (hSF.sublist hsubS) (fun e he => hpairs S hS e (hsubS.subset he))
    have hc := comps_anti n (P := (S.filter (fun j => decide (cost j ≤ w))).map ends)
      (Q := (K.filter (fun j => decide (cost j ≤ w))).map ends) (by
        intro x y h
        refine Conn.lift h (fun e he => ?_)
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp he
        obtain ⟨hiS, hiw⟩ := List.mem_filter.mp hi
        simp only [decide_eq_true_eq] at hiw
        exact Conn.mono (hcyc i (hS i hiS)) (fun e he => by
          obtain ⟨j, hj, rfl⟩ := List.mem_map.mp he
          obtain ⟨hjK, hjw⟩ := List.mem_filter.mp hj
          simp only [decide_eq_true_eq] at hjw
          exact List.mem_map.mpr ⟨j, List.mem_filter.mpr ⟨hjK, by simpa using le_trans hjw hiw⟩, rfl⟩))
    simp only [List.length_map] at hfK hfS
    omega

end MSF

end Proofs.KruskalMath
