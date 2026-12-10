import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Ring

/-! # The global minimum cut (the mathematics of `cp::global_min_cut`, Stoer and Wagner)

`mcut a V σ` is the weight between the two sides of `V` given by `σ`. `cut_of_phase`: the last vertex of a maximum
adjacency order is cut off by a cut that is the least among those separating it from the vertex before it. `St` and
`Cov` are the invariants of the algorithm. -/

namespace Proofs.Math.MinCut

/-- The total weight from the side `σ = true` to the side `σ = false` in `V`. -/
def mcut (a : Nat → Nat → Int) (V : Finset Nat) (σ : Nat → Bool) : Int :=
  ∑ x ∈ V, ∑ y ∈ V, if σ x = true ∧ σ y = false then a x y else 0

theorem mcut_congr {a a' : Nat → Nat → Int} {V : Finset Nat} {σ τ : Nat → Bool}
    (ha : ∀ x ∈ V, ∀ y ∈ V, x ≠ y → a x y = a' x y) (h : ∀ x ∈ V, σ x = τ x) : mcut a V σ = mcut a' V τ := by
  unfold mcut
  refine Finset.sum_congr rfl (fun x hx => Finset.sum_congr rfl (fun y hy => ?_))
  rw [h x hx, h y hy]
  by_cases c : x = y
  · subst c; cases τ x <;> simp
  · rw [ha x hx y hy c]

theorem mcut_succ {b : Nat → Nat → Int} {τ : Nat → Bool} {j : Nat} (hs : ∀ p < j, b p j = b j p) :
    mcut b (Finset.range (j + 1)) τ = mcut b (Finset.range j) τ +
      ∑ p ∈ Finset.range j, if τ p ≠ τ j then b p j else 0 := by
  unfold mcut
  rw [Finset.sum_range_succ]
  simp only [Finset.sum_range_succ]
  rw [Finset.sum_add_distrib]
  have e : ∀ p ∈ Finset.range j, (if τ p ≠ τ j then b p j else 0) =
      (if τ p = true ∧ τ j = false then b p j else 0) + (if τ j = true ∧ τ p = false then b j p else 0) := fun p hp => by
    rw [hs p (Finset.mem_range.mp hp)]
    cases τ p <;> cases τ j <;> simp
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib]
  have e2 : (if τ j = true ∧ τ j = false then b j j else 0) = 0 := by cases τ j <;> simp
  rw [e2]; ring

theorem phase {b : Nat → Nat → Int} {τ : Nat → Bool} {k : Nat} (hs : ∀ p < k, ∀ q < k, b p q = b q p)
    (h0 : ∀ p < k, ∀ q < k, 0 ≤ b p q)
    (hM : ∀ j u, j ≤ u → u < k → ∑ p ∈ Finset.range j, b p u ≤ ∑ p ∈ Finset.range j, b p j) :
    ∀ j u, j + 1 ≤ u → u < k → τ u ≠ τ j → ∑ p ∈ Finset.range (j + 1), b p u ≤
      mcut b (Finset.range (j + 1)) τ + ∑ p ∈ Finset.range (j + 1), if τ p ≠ τ u then b p u else 0 := by
  intro j
  induction j with
  | zero =>
    intro u h1 h2 h3
    rw [mcut_succ (by omega)]
    simp [mcut, h3.symm]
  | succ j ih =>
    intro u h1 h2 h3
    have hsum : ∀ i < k, 0 ≤ ∑ p ∈ Finset.range (j + 1), if τ p ≠ τ i then b p i else 0 := fun i hi =>
      Finset.sum_nonneg (fun p hp => by
        rw [Finset.mem_range] at hp
        split
        · exact h0 p (by omega) i hi
        · exact le_refl _)
    have hm := mcut_succ (b := b) (τ := τ) (j := j + 1) (fun p hp => hs p (by omega) _ (by omega))
    have hS := hsum (j + 1) (by omega)
    have hU := hsum u h2
    rw [Finset.sum_range_succ _ (j + 1), Finset.sum_range_succ _ (j + 1), if_pos h3.symm]
    by_cases c : τ (j + 1) = τ j
    · have := ih u (by omega) h2 (by rw [← c]; exact h3)
      omega
    · have h4 := ih (j + 1) (le_refl _) (by omega) c
      have h5 := hM (j + 1) u (by omega) h2
      omega

/-- The cut of the phase: `o 0, ..., o (k + 1)` is a maximum adjacency order of `V`. -/
theorem cut_of_phase {a : Nat → Nat → Int} {V : Finset Nat} {o : Nat → Nat} {k : Nat}
    (hV : V = (Finset.range (k + 2)).image o) (hinj : ∀ p < k + 2, ∀ q < k + 2, o p = o q → p = q)
    (hs : ∀ x ∈ V, ∀ y ∈ V, a x y = a y x) (h0 : ∀ x ∈ V, ∀ y ∈ V, 0 ≤ a x y)
    (hM : ∀ j u, j ≤ u → u < k + 2 → ∑ p ∈ Finset.range j, a (o p) (o u) ≤ ∑ p ∈ Finset.range j, a (o p) (o j)) :
    mcut a V (fun x => decide (x = o (k + 1))) = ∑ p ∈ Finset.range (k + 1), a (o p) (o (k + 1)) ∧
      ∀ σ : Nat → Bool, σ (o k) ≠ σ (o (k + 1)) →
        ∑ p ∈ Finset.range (k + 1), a (o p) (o (k + 1)) ≤ mcut a V σ := by
  have hmem : ∀ p < k + 2, o p ∈ V := fun p hp => by
    rw [hV]; exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr hp)
  have hinj' : Set.InjOn o (Finset.range (k + 2) : Finset Nat) := fun p hp q hq h =>
    hinj p (Finset.mem_range.mp hp) q (Finset.mem_range.mp hq) h
  have hcut : ∀ σ, mcut a V σ = mcut (fun p q => a (o p) (o q)) (Finset.range (k + 2)) (fun p => σ (o p)) := fun σ => by
    unfold mcut
    rw [hV, Finset.sum_image hinj']
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.sum_image hinj']
  have hsucc : ∀ τ, _ := fun τ => mcut_succ (b := fun p q => a (o p) (o q)) (τ := τ) (j := k + 1)
    (fun p hp => hs _ (hmem p (by omega)) _ (hmem _ (by omega)))
  constructor
  · rw [hcut, hsucc]
    have e1 : mcut (fun p q => a (o p) (o q)) (Finset.range (k + 1)) (fun p => decide (o p = o (k + 1))) = 0 := by
      unfold mcut
      refine Finset.sum_eq_zero (fun p hp => Finset.sum_eq_zero (fun q _ => ?_))
      rw [if_neg]
      rintro ⟨h, -⟩
      have := hinj p (by rw [Finset.mem_range] at hp; omega) (k + 1) (by omega) (of_decide_eq_true h)
      rw [Finset.mem_range] at hp; omega
    rw [e1, zero_add]
    refine Finset.sum_congr rfl (fun p hp => ?_)
    rw [Finset.mem_range] at hp
    have hne : o p ≠ o (k + 1) := fun h => by have := hinj p (by omega) (k + 1) (by omega) h; omega
    simp [hne]
  · intro σ hσ
    rw [hcut, hsucc]
    exact phase (b := fun p q => a (o p) (o q)) (τ := fun p => σ (o p)) (k := k + 2)
      (fun p hp q hq => hs _ (hmem p hp) _ (hmem q hq)) (fun p hp q hq => h0 _ (hmem p hp) _ (hmem q hq)) hM k (k + 1)
      (le_refl _) (by omega) hσ.symm

/-- `a'` is `a` after `t` is merged into `s`. -/
theorem mcut_merge {a a' : Nat → Nat → Int} {V : Finset Nat} {s t : Nat} {σ : Nat → Bool} (hs : s ∈ V) (ht : t ∈ V)
    (hst : s ≠ t) (hσ : σ s = σ t) (h1 : ∀ y ∈ V, y ≠ s → a' s y = a s y + a t y)
    (h2 : ∀ x ∈ V, x ≠ s → a' x s = a x s + a x t)
    (h3 : ∀ x ∈ V, ∀ y ∈ V, x ≠ s → y ≠ s → a' x y = a x y) : mcut a V σ = mcut a' (V.erase t) σ := by
  obtain ⟨U, hU, hsU, htU⟩ : ∃ U : Finset Nat, V = insert t (insert s U) ∧ s ∉ U ∧ t ∉ U :=
    ⟨(V.erase t).erase s, by
      rw [Finset.insert_erase (Finset.mem_erase.mpr ⟨hst, hs⟩), Finset.insert_erase ht], by simp, by simp⟩
  have htS : t ∉ insert s U := by
    rw [Finset.mem_insert]; rintro (h | h)
    · exact hst h.symm
    · exact htU h
  have hmU : ∀ x ∈ U, x ∈ V ∧ x ≠ s := fun x hx =>
    ⟨by rw [hU]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx), fun h => hsU (h ▸ hx)⟩
  rw [hU, Finset.erase_insert htS]
  unfold mcut
  simp only [Finset.sum_insert htS, Finset.sum_insert hsU, hσ]
  have z : ∀ c : Int, (if σ t = true ∧ σ t = false then c else 0) = 0 := fun c => by cases σ t <;> simp
  simp only [z, zero_add]
  have e1 : ∀ y ∈ U, (if σ t = true ∧ σ y = false then a' s y else 0) =
      (if σ t = true ∧ σ y = false then a t y else 0) + (if σ t = true ∧ σ y = false then a s y else 0) := fun y hy => by
    rw [h1 y (hmU y hy).1 (hmU y hy).2]; split <;> ring
  have e2 : ∀ x ∈ U, ((if σ x = true ∧ σ t = false then a' x s else 0) +
        ∑ y ∈ U, if σ x = true ∧ σ y = false then a' x y else 0) =
      ((if σ x = true ∧ σ t = false then a x t else 0) + ((if σ x = true ∧ σ t = false then a x s else 0) +
        ∑ y ∈ U, if σ x = true ∧ σ y = false then a x y else 0)) := fun x hx => by
    rw [h2 x (hmU x hx).1 (hmU x hx).2, Finset.sum_congr rfl (fun y hy => by
      rw [h3 x (hmU x hx).1 y (hmU y hy).1 (hmU x hx).2 (hmU y hy).2])]
    split <;> ring
  rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2]
  simp only [Finset.sum_add_distrib]
  ring

/-- The representatives of the groups. -/
def reps (n : Nat) (g : Nat → Nat) : Finset Nat := (Finset.range n).filter (fun x => g x = x)

/-- `g x` is the group of the vertex `x`, and `a` are the weights between the groups of a graph whose cuts have the
weights `W`. -/
structure St (n : Nat) (W : (Nat → Bool) → Int) (g : Nat → Nat) (a : Nat → Nat → Int) : Prop where
  lt : ∀ x < n, g x < n
  idem : ∀ x < n, g (g x) = g x
  sym : ∀ x < n, ∀ y < n, a x y = a y x
  nn : ∀ x < n, ∀ y < n, 0 ≤ a x y
  cut : ∀ σ, W (fun x => σ (g x)) = mcut a (reps n g) σ

/-- `σ` separates two vertices of a group. -/
def Sep (n : Nat) (g : Nat → Nat) (σ : Nat → Bool) : Prop := ∃ x < n, ∃ y < n, g x = g y ∧ σ x ≠ σ y

theorem mem_reps {n : Nat} {g : Nat → Nat} {x : Nat} : x ∈ reps n g ↔ x < n ∧ g x = x := by
  unfold reps; rw [Finset.mem_filter, Finset.mem_range]

variable {n : Nat} {W : (Nat → Bool) → Int} {g g' : Nat → Nat} {a a' : Nat → Nat → Int}

/-- A merge. -/
theorem st_merge (hW : ∀ σ τ : Nat → Bool, (∀ x < n, σ x = τ x) → W σ = W τ) (h : St n W g a) {s t : Nat}
    (hs : s ∈ reps n g) (ht : t ∈ reps n g) (hst : s ≠ t) (hg : ∀ x < n, g' x = if g x = t then s else g x)
    (ha : ∀ x < n, ∀ y < n, a' x y = if x ≠ y ∧ x = s then a s y + a t y else if x ≠ y ∧ y = s then a s x + a t x else a x y) :
    St n W g' a' ∧ reps n g' = (reps n g).erase t := by
  have hs' := mem_reps.mp hs
  have ht' := mem_reps.mp ht
  have hgs : g' s = s := by rw [hg s hs'.1, hs'.2, if_neg hst]
  have hr : reps n g' = (reps n g).erase t := by
    ext x
    rw [Finset.mem_erase, mem_reps, mem_reps]
    constructor
    · rintro ⟨h1, h2⟩
      rw [hg x h1] at h2
      split at h2
      · rename_i c
        rw [← h2, hs'.2] at c; exact absurd c hst
      · rename_i c
        exact ⟨fun e => c (by rw [e]; exact ht'.2), h1, h2⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h2, by rw [hg x h2, h3, if_neg h1]⟩
  have hidem : ∀ x < n, g' (g' x) = g' x := fun x hx => by
    by_cases c : g x = t
    · have : g' x = s := by rw [hg x hx, if_pos c]
      rw [this, hgs]
    · have e : g' x = g x := by rw [hg x hx, if_neg c]
      rw [e, hg _ (h.lt x hx), h.idem x hx, if_neg c]
  refine ⟨⟨fun x hx => ?_, hidem, fun x hx y hy => ?_, fun x hx y hy => ?_, fun σ => ?_⟩, hr⟩
  · rw [hg x hx]; split
    · exact hs'.1
    · exact h.lt x hx
  · rw [ha x hx y hy, ha y hy x hx]
    by_cases c : x = y
    · subst c; rfl
    · have c' : y ≠ x := fun e => c e.symm
      by_cases c1 : x = s
      · have c2 : y ≠ s := fun e => c (c1.trans e.symm)
        rw [if_pos ⟨c, c1⟩, if_neg (fun e => c2 e.2), if_pos ⟨c', c1⟩]
      · by_cases c2 : y = s
        · rw [if_neg (fun e => c1 e.2), if_pos ⟨c, c2⟩, if_pos ⟨c', c2⟩]
        · simp [c1, c2, h.sym x hx y hy]
  · rw [ha x hx y hy]
    split
    · have := h.nn s hs'.1 y hy; have := h.nn t ht'.1 y hy; omega
    · split
      · have := h.nn s hs'.1 x hx; have := h.nn t ht'.1 x hx; omega
      · exact h.nn x hx y hy
  · have e1 : W (fun x => σ (g' x)) = W (fun x => (fun y => if y = t then σ s else σ y) (g x)) := by
      refine hW _ _ (fun x hx => ?_)
      dsimp only
      rw [hg x hx]; split <;> rfl
    rw [e1]
    refine (h.cut (fun y => if y = t then σ s else σ y)).trans ?_
    rw [mcut_merge (a' := a') hs ht hst (by rw [if_neg hst, if_pos rfl]) ?_ ?_ ?_, hr]
    · refine mcut_congr (fun _ _ _ _ _ => rfl) (fun x hx => ?_)
      rw [if_neg (Finset.mem_erase.mp hx).1]
    · intro y hy hys
      rw [ha s hs'.1 y (mem_reps.mp hy).1, if_pos ⟨fun e => hys e.symm, rfl⟩]
    · intro x hx hxs
      have hxn := (mem_reps.mp hx).1
      rw [ha x hxn s hs'.1, if_neg (fun e => hxs e.2), if_pos ⟨hxs, rfl⟩, h.sym x hxn s hs'.1, h.sym x hxn t ht'.1]
    · intro x hx y hy hxs hys
      rw [ha x (mem_reps.mp hx).1 y (mem_reps.mp hy).1, if_neg (fun e => hxs e.2), if_neg (fun e => hys e.2)]

/-- The cuts separating the vertices merged by a phase. -/
theorem phase_cover (hW : ∀ σ τ : Nat → Bool, (∀ x < n, σ x = τ x) → W σ = W τ) (h : St n W g a) {o : Nat → Nat} {k : Nat}
    (hV : reps n g = (Finset.range (k + 2)).image o) (hinj : ∀ p < k + 2, ∀ q < k + 2, o p = o q → p = q)
    (hM : ∀ j u, j ≤ u → u < k + 2 → ∑ p ∈ Finset.range j, a (o p) (o u) ≤ ∑ p ∈ Finset.range j, a (o p) (o j))
    (hg : ∀ x < n, g' x = if g x = o (k + 1) then o k else g x) :
    W (fun x => decide (g x = o (k + 1))) = ∑ p ∈ Finset.range (k + 1), a (o p) (o (k + 1)) ∧
      ∀ σ, Sep n g' σ → Sep n g σ ∨ ∑ p ∈ Finset.range (k + 1), a (o p) (o (k + 1)) ≤ W σ := by
  obtain ⟨h1, h2⟩ := cut_of_phase hV hinj
    (fun x hx y hy => h.sym x (mem_reps.mp hx).1 y (mem_reps.mp hy).1)
    (fun x hx y hy => h.nn x (mem_reps.mp hx).1 y (mem_reps.mp hy).1) hM
  refine ⟨by rw [← h1]; exact h.cut (fun x => decide (x = o (k + 1))), fun σ hσ => ?_⟩
  by_cases c : Sep n g σ
  · exact Or.inl c
  · right
    have hc : ∀ x < n, σ x = σ (g x) := fun x hx => by
      by_contra hne
      exact c ⟨x, hx, g x, h.lt x hx, (h.idem x hx).symm, hne⟩
    rw [hW σ (fun x => σ (g x)) hc, h.cut]
    refine h2 σ (fun he => ?_)
    obtain ⟨x, hx, y, hy, e1, e2⟩ := hσ
    rw [hg x hx, hg y hy] at e1
    rw [hc x hx, hc y hy] at e2
    apply e2
    by_cases c1 : g x = o (k + 1)
    · by_cases c2 : g y = o (k + 1)
      · rw [c1, c2]
      · rw [if_pos c1, if_neg c2] at e1
        rw [c1, ← e1, he]
    · by_cases c2 : g y = o (k + 1)
      · rw [if_neg c1, if_pos c2] at e1
        rw [c2, e1, he]
      · rw [if_neg c1, if_neg c2] at e1
        rw [e1]

/-- An edge between `u` and `v` of weight `c` is added. -/
theorem mcut_add {V : Finset Nat} {u v : Nat} {c : Int} (hu : u ∈ V) (hv : v ∈ V) (huv : u ≠ v)
    (ha : ∀ x ∈ V, ∀ y ∈ V, a' x y = a x y + ((if x = u ∧ y = v then c else 0) + if x = v ∧ y = u then c else 0))
    (σ : Nat → Bool) : mcut a' V σ = mcut a V σ + if σ u ≠ σ v then c else 0 := by
  unfold mcut
  have e : ∀ x ∈ V, ∀ y ∈ V, (if σ x = true ∧ σ y = false then a' x y else 0) =
      (if σ x = true ∧ σ y = false then a x y else 0) +
        ((if x = u then (if y = v then (if σ u = true ∧ σ v = false then c else 0) else 0) else 0) +
          (if x = v then (if y = u then (if σ v = true ∧ σ u = false then c else 0) else 0) else 0)) := by
    intro x hx y hy
    rw [ha x hx y hy]
    by_cases h1 : x = u
    · subst h1
      by_cases h2 : y = v
      · subst h2; simp [huv]; split <;> simp
      · simp [h2, huv]
    · by_cases h3 : x = v
      · subst h3
        by_cases h2 : y = u
        · subst h2; simp [h1]; split <;> simp
        · simp [h1, h2]
      · simp [h1, h3]
  rw [Finset.sum_congr rfl (fun x hx => Finset.sum_congr rfl (fun y hy => e x hx y hy))]
  simp only [Finset.sum_add_distrib]
  congr 1
  have f : ∀ p q : Nat, p ∈ V → q ∈ V → ∀ d : Int,
      (∑ x ∈ V, ∑ y ∈ V, if x = p then (if y = q then d else 0) else 0) = d := by
    intro p q hp hq d
    rw [Finset.sum_eq_single p (fun x _ hx => by simp [hx]) (fun h => absurd hp h)]
    simp [hq]
  rw [f u v hu hv, f v u hv hu]
  cases σ u <;> cases σ v <;> simp

end Proofs.Math.MinCut
