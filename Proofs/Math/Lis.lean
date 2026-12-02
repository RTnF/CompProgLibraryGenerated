import Mathlib.Order.Basic
import Mathlib.Data.List.Basic

/-! # Longest increasing subsequences

For a sequence `v : Nat → T` over a linear order and a length `n`, an *increasing subsequence* is a list of indices
`i_0 < i_1 < … < i_{k-1} < n` with `v i_0 < v i_1 < … < v i_{k-1}` (`List.Pairwise (R v)`); an LIS is one of
maximal length (`IsLIS`).

* `f v i`: the length of the longest increasing subsequence ending at `i` (`f_ge`, `f_wit`, `chain_f`, `wit_f`);
* `g v n i`: the length of the longest one starting at `i < n` (`g_ge`, `g_wit`, `chain_g`, `wit_g`);
* `L v n`: the LIS length, the maximum of `f` (`len_le`, `isLIS_iff`);
* `Kept v n i`: `f i + g i = L + 1`. Index `i` is at position `j` of some LIS iff `Kept i` and `f i = j + 1`
  (`mem_lis_iff`); `kept_iff` is the recursion the backward pass of the algorithm decides `Kept` by.
-/

namespace Proofs.Math.Lis

variable {T : Type} [LinearOrder T]

/-- `i` may precede `j` in an increasing subsequence of `v`. -/
def R (v : Nat → T) (i j : Nat) : Prop := i < j ∧ v i < v j

theorem R_trans {v : Nat → T} {i j k : Nat} (h1 : R v i j) (h2 : R v j k) : R v i k :=
  ⟨Nat.lt_trans h1.1 h2.1, lt_trans h1.2 h2.2⟩

/-- The greatest `h j` over the `j ∈ l` with `p j` (`0` if there is none). -/
def best (p : Nat → Bool) (h : Nat → Nat) : List Nat → Nat
  | [] => 0
  | j :: js => if p j then max (h j) (best p h js) else best p h js

theorem best_ge {p : Nat → Bool} {h : Nat → Nat} {l : List Nat} {j : Nat} (hj : j ∈ l) (hp : p j = true) :
    h j ≤ best p h l := by
  induction l with
  | nil => simp at hj
  | cons x xs ih =>
    simp only [best]
    rcases List.mem_cons.mp hj with rfl | hm
    · simp only [hp, ite_true]; exact Nat.le_max_left _ _
    · split
      · exact Nat.le_trans (ih hm) (Nat.le_max_right _ _)
      · exact ih hm

theorem best_wit (p : Nat → Bool) (h : Nat → Nat) (l : List Nat) :
    best p h l = 0 ∨ ∃ j ∈ l, p j = true ∧ h j = best p h l := by
  induction l with
  | nil => simp [best]
  | cons x xs ih =>
    simp only [best]
    split
    · rcases Nat.le_total (h x) (best p h xs) with hle | hle
      · rw [Nat.max_eq_right hle]
        rcases ih with h0 | ⟨j, hj, hp, he⟩
        · right; exact ⟨x, by simp, ‹_›, by omega⟩
        · right; exact ⟨j, by simp [hj], hp, he⟩
      · rw [Nat.max_eq_left hle]; right; exact ⟨x, by simp, ‹_›, rfl⟩
    · rcases ih with h0 | ⟨j, hj, hp, he⟩
      · left; exact h0
      · right; exact ⟨j, by simp [hj], hp, he⟩

theorem best_congr (p : Nat → Bool) {h h' : Nat → Nat} (l : List Nat) (e : ∀ j ∈ l, h j = h' j) :
    best p h l = best p h' l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [best]
    rw [e x (by simp), ih (fun j hj => e j (by simp [hj]))]

/-! ## `f`: the longest increasing subsequence ending at `i` -/

/-- `f` with explicit fuel. -/
def fAux (v : Nat → T) : Nat → Nat → Nat
  | 0, _ => 1
  | k + 1, i => 1 + best (fun j => decide (v j < v i)) (fAux v k) (List.range i)

/-- The length of the longest increasing subsequence of `v` ending at `i`. -/
def f (v : Nat → T) (i : Nat) : Nat := fAux v i i

theorem fAux_succ (v : Nat → T) : ∀ k i, i ≤ k → fAux v (k + 1) i = fAux v k i := by
  intro k
  induction k with
  | zero => intro i hi; have : i = 0 := by omega
            subst this; simp [fAux, best]
  | succ k ih =>
    intro i hi
    simp only [fAux]
    congr 1
    exact best_congr _ _ (fun j hj => ih j (by have := List.mem_range.mp hj; omega))

theorem fAux_eq (v : Nat → T) (i : Nat) : ∀ k, i ≤ k → fAux v k i = f v i := by
  intro k hk
  induction k with
  | zero => have : i = 0 := by omega
            subst this; rfl
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hk with h | h
    · subst h; rfl
    · rw [fAux_succ v k i (by omega)]; exact ih (by omega)

theorem f_eq (v : Nat → T) (i : Nat) :
    f v i = 1 + best (fun j => decide (v j < v i)) (f v) (List.range i) := by
  cases i with
  | zero => simp [f, fAux, best]
  | succ i =>
    show fAux v (i + 1) (i + 1) = _
    simp only [fAux]
    congr 1
    exact best_congr _ _ (fun j hj => fAux_eq v j i (by have := List.mem_range.mp hj; omega))

theorem f_pos (v : Nat → T) (i : Nat) : 1 ≤ f v i := by rw [f_eq]; omega

theorem f_ge {v : Nat → T} {i j : Nat} (h : R v j i) : f v j + 1 ≤ f v i := by
  rw [f_eq v i]
  have := best_ge (p := fun j => decide (v j < v i)) (h := f v) (List.mem_range.mpr h.1) (by simp [h.2])
  omega

theorem f_wit {v : Nat → T} {i : Nat} (h : 2 ≤ f v i) : ∃ j, R v j i ∧ f v j + 1 = f v i := by
  rw [f_eq v i] at h ⊢
  rcases best_wit (fun j => decide (v j < v i)) (f v) (List.range i) with h0 | ⟨j, hj, hp, he⟩
  · omega
  · exact ⟨j, ⟨List.mem_range.mp hj, by simpa using hp⟩, by omega⟩

/-! ## `g`: the longest increasing subsequence starting at `i` (indices below `n`) -/

/-- `g` with explicit fuel. -/
def gAux (v : Nat → T) (n : Nat) : Nat → Nat → Nat
  | 0, _ => 1
  | k + 1, i => 1 + best (fun j => decide (i < j ∧ v i < v j)) (gAux v n k) (List.range n)

/-- The length of the longest increasing subsequence of `v` with indices below `n` starting at `i`. -/
def g (v : Nat → T) (n i : Nat) : Nat := gAux v n (n - i) i

theorem gAux_succ (v : Nat → T) (n : Nat) : ∀ k i, n - i ≤ k → gAux v n (k + 1) i = gAux v n k i := by
  intro k
  induction k with
  | zero =>
    intro i hi
    simp only [gAux]
    have : best (fun j => decide (i < j ∧ v i < v j)) (gAux v n 0) (List.range n) = 0 := by
      rcases best_wit (fun j => decide (i < j ∧ v i < v j)) (gAux v n 0) (List.range n) with h | ⟨j, hj, hp, _⟩
      · exact h
      · have := List.mem_range.mp hj; simp at hp; omega
    simp only [gAux] at this ⊢
    omega
  | succ k ih =>
    intro i hi
    simp only [gAux]
    congr 1
    apply best_congr'
    intro j hj hp
    simp at hp
    exact ih j (by omega)
where
  best_congr' {p : Nat → Bool} {h h' : Nat → Nat} {l : List Nat} (e : ∀ j ∈ l, p j = true → h j = h' j) :
      best p h l = best p h' l := by
    induction l with
    | nil => rfl
    | cons x xs ih =>
      simp only [best]
      split
      · rw [e x (by simp) ‹_›, ih (fun j hj => e j (by simp [hj]))]
      · exact ih (fun j hj => e j (by simp [hj]))

theorem gAux_eq (v : Nat → T) (n i : Nat) : ∀ k, n - i ≤ k → gAux v n k i = g v n i := by
  intro k hk
  induction k with
  | zero => have : n - i = 0 := by omega
            simp [g, this]
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hk with h | h
    · simp [g, ← h]
    · rw [gAux_succ v n k i (by omega)]; exact ih (by omega)

theorem g_eq (v : Nat → T) (n i : Nat) (hi : i < n) :
    g v n i = 1 + best (fun j => decide (i < j ∧ v i < v j)) (g v n) (List.range n) := by
  show gAux v n (n - i) i = _
  obtain ⟨k, hk⟩ : ∃ k, n - i = k + 1 := ⟨n - i - 1, by omega⟩
  rw [hk]
  simp only [gAux]
  congr 1
  apply gAux_succ.best_congr'
  intro j hj hp
  simp at hp
  exact gAux_eq v n j k (by omega)

theorem g_pos (v : Nat → T) (n i : Nat) : 1 ≤ g v n i := by
  by_cases hi : i < n
  · rw [g_eq v n i hi]; omega
  · simp [g, show n - i = 0 by omega, gAux]

theorem g_ge {v : Nat → T} {n i j : Nat} (hj : j < n) (h : R v i j) : g v n j + 1 ≤ g v n i := by
  rw [g_eq v n i (Nat.lt_trans h.1 hj)]
  have := best_ge (p := fun j => decide (i < j ∧ v i < v j)) (h := g v n) (List.mem_range.mpr hj) (by simp [h.1, h.2])
  omega

theorem g_wit {v : Nat → T} {n i : Nat} (hi : i < n) (h : 2 ≤ g v n i) :
    ∃ j, j < n ∧ R v i j ∧ g v n j + 1 = g v n i := by
  rw [g_eq v n i hi] at h ⊢
  rcases best_wit (fun j => decide (i < j ∧ v i < v j)) (g v n) (List.range n) with h0 | ⟨j, hj, hp, he⟩
  · omega
  · simp at hp
    exact ⟨j, List.mem_range.mp hj, hp, by omega⟩

/-! ## Increasing subsequences -/

theorem chain_f {v : Nat → T} : ∀ (k : Nat) (s : List Nat) (i : Nat), s.length = k → (s ++ [i]).Pairwise (R v) →
    s.length + 1 ≤ f v i := by
  intro k
  induction k with
  | zero => intro s i hk _; simp at hk; subst hk; simpa using f_pos v i
  | succ k ih =>
    intro s i hk hp
    have hne : s ≠ [] := by rintro rfl; simp at hk
    have hl : s.dropLast.length = k := by simp [hk]
    rw [← List.dropLast_append_getLast hne] at hp ⊢
    generalize s.getLast hne = x at hp ⊢
    generalize s.dropLast = s' at hp hl ⊢
    simp at hk ⊢
    rw [List.append_assoc, List.pairwise_append] at hp
    obtain ⟨h1, h2, h3⟩ := hp
    have hx : R v x i := (List.pairwise_cons.mp h2).1 i (by simp)
    have := ih s' x hl (List.pairwise_append.mpr ⟨h1, by simp, fun a ha b hb => h3 a ha b (by simp_all)⟩)
    have := f_ge hx
    omega

theorem chain_g {v : Nat → T} {n : Nat} :
    ∀ (s : List Nat) (i : Nat), (i :: s).Pairwise (R v) → (∀ x ∈ s, x < n) → s.length + 1 ≤ g v n i := by
  intro s
  induction s with
  | nil => intro i _ _; simpa using g_pos v n i
  | cons x s ih =>
    intro i hp hn
    have h1 := List.pairwise_cons.mp hp
    have := ih x h1.2 (fun y hy => hn y (by simp [hy]))
    have := g_ge (hn x (by simp)) (h1.1 x (by simp))
    simp; omega

theorem wit_f (v : Nat → T) : ∀ i, ∃ s : List Nat, (s ++ [i]).Pairwise (R v) ∧ s.length + 1 = f v i := by
  intro i
  induction i using Nat.strongRecOn with
  | _ i ih =>
    by_cases h : 2 ≤ f v i
    · obtain ⟨j, hj, he⟩ := f_wit h
      obtain ⟨s, hs, hl⟩ := ih j hj.1
      refine ⟨s ++ [j], ?_, by simp; omega⟩
      refine List.pairwise_append.mpr ⟨hs, by simp, fun a ha b hb => ?_⟩
      simp at hb; subst hb
      rcases List.mem_append.mp ha with ha | ha
      · exact R_trans ((List.pairwise_append.mp hs).2.2 a ha j (by simp)) hj
      · simp at ha; subst ha; exact hj
    · exact ⟨[], by simp, by have := f_pos v i; simp; omega⟩

theorem wit_g (v : Nat → T) (n : Nat) :
    ∀ i, i < n → ∃ s : List Nat, (i :: s).Pairwise (R v) ∧ (∀ x ∈ s, x < n) ∧ s.length + 1 = g v n i := by
  suffices H : ∀ d i, n - i = d → i < n →
      ∃ s : List Nat, (i :: s).Pairwise (R v) ∧ (∀ x ∈ s, x < n) ∧ s.length + 1 = g v n i from
    fun i hi => H _ i rfl hi
  intro d
  induction d using Nat.strongRecOn with
  | _ d ih =>
    intro i hd hi
    by_cases h : 2 ≤ g v n i
    · obtain ⟨j, hjn, hj, he⟩ := g_wit hi h
      obtain ⟨s, hs, hsn, hl⟩ := ih (n - j) (by have := hj.1; omega) j rfl hjn
      refine ⟨j :: s, ?_, ?_, by simp; omega⟩
      · refine List.pairwise_cons.mpr ⟨fun a ha => ?_, hs⟩
        rcases List.mem_cons.mp ha with rfl | ha
        · exact hj
        · exact R_trans hj ((List.pairwise_cons.mp hs).1 a ha)
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hjn
        · exact hsn x hx
    · exact ⟨[], by simp, by simp, by have := g_pos v n i; simp; omega⟩

/-! ## The LIS length -/

/-- The LIS length: the greatest `f i` over `i < n` (`0` for `n = 0`). -/
def L (v : Nat → T) (n : Nat) : Nat := best (fun _ => true) (f v) (List.range n)

theorem best_snoc (p : Nat → Bool) (h : Nat → Nat) (l : List Nat) (x : Nat) :
    best p h (l ++ [x]) = if p x then max (best p h l) (h x) else best p h l := by
  induction l with
  | nil => simp [best]
  | cons y ys ih =>
    simp only [List.cons_append, best, ih]
    split <;> split <;> simp [Nat.max_comm, Nat.max_left_comm]

@[simp] theorem L_zero (v : Nat → T) : L v 0 = 0 := rfl

theorem L_succ (v : Nat → T) (i : Nat) : L v (i + 1) = max (L v i) (f v i) := by
  simp [L, List.range_succ, best_snoc]

theorem f_le_self (v : Nat → T) (i : Nat) : f v i ≤ i + 1 := by
  induction i using Nat.strongRecOn with
  | _ i ih =>
    by_cases h : 2 ≤ f v i
    · obtain ⟨j, hj, he⟩ := f_wit h
      have := ih j hj.1; have := hj.1; omega
    · omega

theorem L_le (v : Nat → T) (n : Nat) : L v n ≤ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [L_succ]; have := f_le_self v n; omega

theorem L_mono (v : Nat → T) {m n : Nat} (h : m ≤ n) : L v m ≤ L v n := by
  induction n with
  | zero => have : m = 0 := by omega
            subst this; exact Nat.le_refl _
  | succ n ih =>
    rcases Nat.lt_or_eq_of_le h with h | h
    · rw [L_succ]; exact Nat.le_trans (ih (by omega)) (Nat.le_max_left _ _)
    · subst h; exact Nat.le_refl _

theorem f_le_L {v : Nat → T} {n i : Nat} (hi : i < n) : f v i ≤ L v n :=
  best_ge (List.mem_range.mpr hi) rfl

theorem L_wit (v : Nat → T) (n : Nat) : L v n = 0 ∨ ∃ i, i < n ∧ f v i = L v n := by
  rcases best_wit (fun _ => true) (f v) (List.range n) with h | ⟨i, hi, _, he⟩
  · exact Or.inl h
  · exact Or.inr ⟨i, List.mem_range.mp hi, he⟩

theorem len_le {v : Nat → T} {n : Nat} (s : List Nat) (hs : s.Pairwise (R v)) (hn : ∀ x ∈ s, x < n) :
    s.length ≤ L v n := by
  by_cases hne : s = []
  · subst hne; simp
  · have e := List.dropLast_append_getLast hne
    have h1 := chain_f _ s.dropLast (s.getLast hne) rfl (by rw [e]; exact hs)
    have h2 := f_le_L (v := v) (n := n) (hn _ (List.getLast_mem hne))
    have : s.dropLast.length + 1 = s.length := by simp; have := List.length_pos_of_ne_nil hne; omega
    omega

/-- Gluing the longest sequences ending and starting at `i`. -/
theorem glue {v : Nat → T} {n i : Nat} (hi : i < n) :
    ∃ s1 s2 : List Nat, (s1 ++ i :: s2).Pairwise (R v) ∧ (∀ x ∈ s1 ++ i :: s2, x < n) ∧
      s1.length + 1 = f v i ∧ s2.length + 1 = g v n i := by
  obtain ⟨s1, h1, l1⟩ := wit_f v i
  obtain ⟨s2, h2, n2, l2⟩ := wit_g v n i hi
  refine ⟨s1, s2, ?_, ?_, l1, l2⟩
  · have h1' := List.pairwise_append.mp h1
    refine List.pairwise_append.mpr ⟨h1'.1, h2, fun a ha b hb => ?_⟩
    have hai : R v a i := h1'.2.2 a ha i (by simp)
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hai
    · exact R_trans hai ((List.pairwise_cons.mp h2).1 b hb)
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact Nat.lt_trans ((List.pairwise_append.mp h1).2.2 x hx i (by simp)).1 hi
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact hi
      · exact n2 x hx

theorem fg_le {v : Nat → T} {n i : Nat} (hi : i < n) : f v i + g v n i ≤ L v n + 1 := by
  obtain ⟨s1, s2, hp, hn, l1, l2⟩ := glue (v := v) hi
  have := len_le _ hp hn
  simp at this; omega

/-- An LIS: an increasing subsequence of maximal length. -/
def IsLIS (v : Nat → T) (n : Nat) (s : List Nat) : Prop :=
  s.Pairwise (R v) ∧ (∀ x ∈ s, x < n) ∧
    ∀ t : List Nat, t.Pairwise (R v) → (∀ x ∈ t, x < n) → t.length ≤ s.length

theorem exists_long (v : Nat → T) (n : Nat) :
    ∃ s : List Nat, s.Pairwise (R v) ∧ (∀ x ∈ s, x < n) ∧ s.length = L v n := by
  rcases L_wit v n with h | ⟨i, hi, he⟩
  · exact ⟨[], by simp, by simp, by simp [h]⟩
  · obtain ⟨s1, s2, hp, hn, l1, _⟩ := glue (v := v) hi
    refine ⟨s1 ++ [i], ?_, ?_, ?_⟩
    · have hp' := List.pairwise_append.mp hp
      exact List.pairwise_append.mpr ⟨hp'.1, by simp, fun a ha b hb => by
        simp at hb; subst hb; exact hp'.2.2 a ha b (by simp)⟩
    · intro x hx; exact hn x (by simp at hx ⊢; rcases hx with h | h <;> simp [h])
    · simp; omega

theorem isLIS_iff (v : Nat → T) (n : Nat) (s : List Nat) :
    IsLIS v n s ↔ s.Pairwise (R v) ∧ (∀ x ∈ s, x < n) ∧ s.length = L v n := by
  constructor
  · rintro ⟨hp, hn, hm⟩
    obtain ⟨t, tp, tn, tl⟩ := exists_long v n
    exact ⟨hp, hn, Nat.le_antisymm (len_le s hp hn) (tl ▸ hm t tp tn)⟩
  · rintro ⟨hp, hn, hl⟩
    exact ⟨hp, hn, fun t tp tn => hl ▸ len_le t tp tn⟩

/-! ## The indices of the LIS -/

/-- Index `i` lies on some LIS. -/
def Kept (v : Nat → T) (n i : Nat) : Prop := i < n ∧ f v i + g v n i = L v n + 1

theorem mem_lis_iff (v : Nat → T) (n i j : Nat) :
    (∃ s : List Nat, IsLIS v n s ∧ s[j]? = some i) ↔ Kept v n i ∧ f v i = j + 1 := by
  constructor
  · rintro ⟨s, hs, hj⟩
    obtain ⟨hp, hn, hl⟩ := (isLIS_iff v n s).mp hs
    obtain ⟨hjl, rfl⟩ := List.getElem?_eq_some_iff.mp hj
    have e : s = s.take j ++ s[j] :: s.drop (j + 1) := by simp
    rw [e] at hp
    have hp' := List.pairwise_append.mp hp
    have hin : s[j] < n := hn _ (List.getElem_mem hjl)
    have c1 := chain_f _ (s.take j) s[j] rfl (List.pairwise_append.mpr ⟨hp'.1, by simp,
      fun a ha b hb => by simp at hb; subst hb; exact hp'.2.2 a ha _ (List.mem_cons_self ..)⟩)
    have c2 := chain_g (n := n) (s.drop (j + 1)) s[j] hp'.2.1
      (fun x hx => hn x (List.mem_of_mem_drop hx))
    have := fg_le (v := v) hin
    simp at c1 c2
    have : min j s.length = j := by omega
    rw [this] at c1
    exact ⟨⟨hin, by omega⟩, by have := g_pos v n s[j]; omega⟩
  · rintro ⟨⟨hi, hk⟩, hf⟩
    obtain ⟨s1, s2, hp, hn, l1, l2⟩ := glue (v := v) hi
    refine ⟨s1 ++ i :: s2, (isLIS_iff v n _).mpr ⟨hp, hn, by simp; omega⟩, ?_⟩
    rw [List.getElem?_append_right (by omega)]
    simp [show j - s1.length = 0 by omega]

theorem kept_le {v : Nat → T} {n i : Nat} (hk : Kept v n i) : f v i ≤ L v n := f_le_L hk.1

/-- The recursion of the backward pass: `i` lies on an LIS iff it ends one, or it precedes a later `j` on an LIS
one layer up. -/
theorem kept_iff {v : Nat → T} {n i : Nat} (hi : i < n) :
    Kept v n i ↔ f v i = L v n ∨ ∃ j, j < n ∧ R v i j ∧ Kept v n j ∧ f v j = f v i + 1 := by
  constructor
  · rintro ⟨_, hk⟩
    by_cases hL : f v i = L v n
    · exact Or.inl hL
    · right
      have := f_le_L (v := v) hi
      obtain ⟨j, hjn, hj, he⟩ := g_wit (v := v) hi (by omega)
      have h1 := f_ge hj
      have h2 := fg_le (v := v) hjn
      exact ⟨j, hjn, hj, ⟨hjn, by omega⟩, by omega⟩
  · rintro (h | ⟨j, hjn, hj, ⟨_, hk⟩, he⟩)
    · refine ⟨hi, ?_⟩
      have := g_pos v n i
      have := fg_le (v := v) (n := n) hi
      omega
    · refine ⟨hi, ?_⟩
      have := g_ge hjn hj
      have := fg_le (v := v) hi
      omega

/-- Along a layer the values do not increase. -/
theorem layer_antitone {v : Nat → T} {i j : Nat} (hij : i < j) (he : f v i = f v j) : v j ≤ v i := by
  by_contra h
  have := f_ge (v := v) ⟨hij, lt_of_not_ge h⟩
  omega

end Proofs.Math.Lis
