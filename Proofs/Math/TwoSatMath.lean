import Proofs.Cpp.SccCsr

/-! # 2-SAT on the implication graph (library/graph/two_sat.hpp)

A clause `(i, f, j, g)` means `x_i = f ∨ x_j = g`. Vertex `2k` of the implication graph is the literal `x_k = false`,
`2k + 1` the literal `x_k = true`; every clause adds the arcs `¬(x_i = f) → (x_j = g)` and `¬(x_j = g) → (x_i = f)`.

* `path_sound`: an assignment satisfying every clause makes every arc, hence every path, preserve truth; so if
  `2k` and `2k + 1` reach each other no assignment exists (`unsat_of_scc`).
* `sat_of_order`: given a numbering `comp` that separates `2k` from `2k + 1` and does not decrease along arcs, the
  assignment `x_k = (comp (2k) < comp (2k + 1))` satisfies every clause.
-/

open Proofs.Cpp.SccCsr

namespace Proofs.TwoSatMath

/-- A clause `x_i = f ∨ x_j = g`. -/
structure Clause where
  i : Nat
  f : Bool
  j : Nat
  g : Bool

/-- The two arcs of a clause, in the order the C++ code adds them. -/
def arcs (c : Clause) : List (Int × Int) :=
  [((2 * c.i + (if c.f then 0 else 1) : Nat), (2 * c.j + (if c.g then 1 else 0) : Nat)),
   ((2 * c.j + (if c.g then 0 else 1) : Nat), (2 * c.i + (if c.f then 1 else 0) : Nat))]

/-- The edge list of the implication graph. -/
def edgesOf (cl : List Clause) : List (Int × Int) := cl.flatMap arcs

/-- The assignment satisfies every clause. -/
def Sat (σ : Nat → Bool) (cl : List Clause) : Prop := ∀ c ∈ cl, σ c.i = c.f ∨ σ c.j = c.g

/-- The truth of literal (vertex) `v`. -/
def lv (σ : Nat → Bool) (v : Nat) : Prop := σ (v / 2) = (v % 2 == 1)

theorem lv_lit (σ : Nat → Bool) (k : Nat) (b : Bool) : lv σ (2 * k + (if b then 1 else 0)) ↔ σ k = b := by
  unfold lv
  have h1 : (2 * k + 1) / 2 = k := by omega
  have h2 : (2 * k + 1) % 2 = 1 := by omega
  have h3 : (2 * k) / 2 = k := by omega
  have h4 : (2 * k) % 2 = 0 := by omega
  cases b <;> simp [h1, h2, h3, h4]

theorem lv_neg (σ : Nat → Bool) (k : Nat) (b : Bool) : lv σ (2 * k + (if b then 0 else 1)) ↔ σ k ≠ b := by
  unfold lv
  have h1 : (2 * k + 1) / 2 = k := by omega
  have h2 : (2 * k + 1) % 2 = 1 := by omega
  have h3 : (2 * k) / 2 = k := by omega
  have h4 : (2 * k) % 2 = 0 := by omega
  cases b <;> simp [h1, h2, h3, h4]

theorem arc_sound (σ : Nat → Bool) (cl : List Clause) (hs : Sat σ cl) {u w : Nat}
    (h : Adj (edgesOf cl).toArray u w) : lv σ u → lv σ w := by
  obtain ⟨e, he, heq⟩ := h
  simp only [List.size_toArray] at he
  have hm : (((u : Int), (w : Int))) ∈ edgesOf cl := by
    rw [← heq, getElem!_pos (edgesOf cl).toArray e (by simpa using he)]; simp
  unfold edgesOf at hm
  rw [List.mem_flatMap] at hm
  obtain ⟨c, hc, hm⟩ := hm
  have hsc := hs c hc
  unfold arcs at hm
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hm
  rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have e1 : u = 2 * c.i + (if c.f then 0 else 1) := by exact_mod_cast h1
    have e2 : w = 2 * c.j + (if c.g then 1 else 0) := by exact_mod_cast h2
    subst e1 e2
    rw [lv_neg, lv_lit]
    intro hne; exact hsc.resolve_left hne
  · have e1 : u = 2 * c.j + (if c.g then 0 else 1) := by exact_mod_cast h1
    have e2 : w = 2 * c.i + (if c.f then 1 else 0) := by exact_mod_cast h2
    subst e1 e2
    rw [lv_neg, lv_lit]
    intro hne; exact hsc.resolve_right hne

theorem path_sound (σ : Nat → Bool) (cl : List Clause) (hs : Sat σ cl) {u w : Nat}
    (h : Path (edgesOf cl).toArray u w) : lv σ u → lv σ w := by
  induction h with
  | refl => exact id
  | step e _ ih => exact fun hu => ih (arc_sound σ cl hs e hu)

theorem unsat_of_scc (cl : List Clause) (k : Nat) (h1 : Path (edgesOf cl).toArray (2 * k) (2 * k + 1))
    (h2 : Path (edgesOf cl).toArray (2 * k + 1) (2 * k)) : ¬ ∃ σ, Sat σ cl := by
  rintro ⟨σ, hs⟩
  have a := path_sound σ cl hs h1
  have b := path_sound σ cl hs h2
  have l0 := lv_lit σ k false
  have l1 := lv_lit σ k true
  simp at l0 l1
  cases hk : σ k
  · exact absurd (a (l0.mpr hk)) (by rw [l1]; simp [hk])
  · exact absurd (b (l1.mpr hk)) (by rw [l0]; simp [hk])

theorem sat_of_order (cl : List Clause) (comp : Nat → Nat)
    (hsep : ∀ c ∈ cl, comp (2 * c.i) ≠ comp (2 * c.i + 1) ∧ comp (2 * c.j) ≠ comp (2 * c.j + 1))
    (htopo : ∀ u w, Adj (edgesOf cl).toArray u w → comp u ≤ comp w) :
    Sat (fun k => decide (comp (2 * k) < comp (2 * k + 1))) cl := by
  intro c hc
  have hin : ∀ p ∈ arcs c, p ∈ edgesOf cl := fun p hp => List.mem_flatMap.mpr ⟨c, hc, hp⟩
  have hadj : ∀ u w : Nat, (((u : Int), (w : Int))) ∈ edgesOf cl → Adj (edgesOf cl).toArray u w := by
    intro u w hm
    obtain ⟨e, he, heq⟩ := List.getElem_of_mem hm
    exact ⟨e, by simpa using he, by rw [getElem!_pos _ e (by simpa using he)]; simpa using heq⟩
  have e1 := htopo _ _ (hadj (2 * c.i + (if c.f then 0 else 1)) (2 * c.j + (if c.g then 1 else 0)) (hin _ (by simp [arcs])))
  have e2 := htopo _ _ (hadj (2 * c.j + (if c.g then 0 else 1)) (2 * c.i + (if c.f then 1 else 0)) (hin _ (by simp [arcs])))
  obtain ⟨s1, s2⟩ := hsep c hc
  by_contra hno
  simp only [not_or] at hno
  obtain ⟨n1, n2⟩ := hno
  cases hf : c.f <;> cases hg : c.g <;> simp [hf, hg] at e1 e2 n1 n2 <;> omega

end Proofs.TwoSatMath
