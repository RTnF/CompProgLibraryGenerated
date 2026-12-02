import Proofs.Cpp.Lib.Basic
import Proofs.Math.Lis

/-! # The loop invariants of `lis` (library/array/lis.hpp)

The four loops of `cp.lis` keep, for the values `V a j = a[j]!`:

* `Fwd` (forward pass over a prefix of length `i`): `tail` has the LIS length of the prefix, `tail[k]` is the least
  last value of an increasing subsequence of length `k + 1` in the prefix (`wit`, `low`), so `tail` is increasing
  (`Fwd.lt`) and the binary search finds `f i - 1` (`Fwd.f_eq`); `layer[j] = f j - 1`.
* `Bwd` (backward pass over the indices `≥ b`): `layer[j]` is `f j - 1` for the indices on an LIS and `-1` for the
  others, `cnt[k]` counts the processed indices of layer `k` on an LIS and `tail[k]` is their greatest value; the test
  of the loop decides `Kept` by `kept_iff` (`Bwd.decide`).
* `Fill` (last pass over the indices `≥ b`): `cnt[k]` counts the indices `< b` of layer `k` on an LIS, the entries of
  `cand[k]` from position `cnt[k]` on are those of the sorted list `S a k`.
-/

open Proofs.Cpp Proofs.Math.Lis

namespace Proofs.Cpp.Lis

variable {T : Type} [LinearOrder T] [Inhabited T]

/-- The values of the vector as a sequence. -/
def V (a : Array T) : Nat → T := fun j => a[j]!

/-! ## Array reads -/

omit [LinearOrder T] in
theorem push_get_lt (v : Array T) (x : T) {k : Nat} (h : k < v.size) : (v.push x)[k]! = v[k]! := by
  rw [getElem!_pos (v.push x) k (by simp; omega), getElem!_pos v k h]; simp [Array.getElem_push, h]

omit [LinearOrder T] in
theorem push_get_size (v : Array T) (x : T) : (v.push x)[v.size]! = x := by
  rw [getElem!_pos (v.push x) v.size (by simp)]; simp

theorem set_get {α : Type} [Inhabited α] (v : Array α) (i : Nat) (x : α) (k : Nat) (hi : i < v.size) :
    (set v (i : Int) x)[k]! = if k = i then x else v[k]! := by
  rw [getElemBang_set v i x k (by simpa using hi)]; simp

/-! ## Forward pass -/

/-- The invariant of the forward pass after the prefix of length `i`. -/
structure Fwd (a : Array T) (i : Nat) (tail : Array T) (layer : Array Int) : Prop where
  lsize : layer.size = a.size
  tsize : tail.size = L (V a) i
  layer_eq : ∀ j < i, layer[j]! = (f (V a) j : Int) - 1
  wit : ∀ k < tail.size, ∃ j < i, f (V a) j = k + 1 ∧ V a j = tail[k]!
  low : ∀ k < tail.size, ∀ j < i, f (V a) j = k + 1 → tail[k]! ≤ V a j

theorem fwd_init (a : Array T) : Fwd a 0 (List.toArray []) (Array.replicate a.size 0) :=
  ⟨by simp, by simp [L, best], fun j hj => by omega, fun k hk => by simp at hk, fun k hk => by simp at hk⟩

theorem Fwd.adj {a : Array T} {i : Nat} {tail : Array T} {layer : Array Int} (h : Fwd a i tail layer) {k : Nat}
    (hk : k + 1 < tail.size) : tail[k]! < tail[k + 1]! := by
  obtain ⟨j, hj, hf, hv⟩ := h.wit (k + 1) hk
  obtain ⟨j', hR, hf'⟩ := f_wit (v := V a) (i := j) (by omega)
  have := h.low k (by omega) j' (by have := hR.1; omega) (by omega)
  rw [← hv]
  exact lt_of_le_of_lt this hR.2

theorem Fwd.lt {a : Array T} {i : Nat} {tail : Array T} {layer : Array Int} (h : Fwd a i tail layer) {k k' : Nat}
    (hk : k < k') (hk' : k' < tail.size) : tail[k]! < tail[k']! := by
  induction k' with
  | zero => omega
  | succ k' ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h1 | h1
    · exact lt_trans (ih h1 (by omega)) (h.adj hk')
    · subst h1; exact h.adj hk'

theorem Fwd.le {a : Array T} {i : Nat} {tail : Array T} {layer : Array Int} (h : Fwd a i tail layer) {k k' : Nat}
    (hk : k ≤ k') (hk' : k' < tail.size) : tail[k]! ≤ tail[k']! := by
  rcases Nat.lt_or_eq_of_le hk with h1 | h1
  · exact le_of_lt (h.lt h1 hk')
  · subst h1; exact le_refl _

/-- The position the search finds is `f i - 1`. -/
theorem Fwd.f_eq {a : Array T} {i : Nat} {tail : Array T} {layer : Array Int} (h : Fwd a i tail layer) (k0 : Nat)
    (hk0 : k0 ≤ tail.size) (hlt : ∀ k < k0, tail[k]! < V a i) (hge : k0 < tail.size → ¬ tail[k0]! < V a i) :
    f (V a) i = k0 + 1 := by
  apply Nat.le_antisymm
  · by_contra hc
    obtain ⟨j, hR, hf⟩ := f_wit (v := V a) (i := i) (by omega)
    have hjL := f_le_L (v := V a) (n := i) hR.1
    rw [← h.tsize] at hjL
    have hlow := h.low (f (V a) j - 1) (by omega) j hR.1 (by omega)
    have hk0' : k0 < tail.size := by omega
    exact hge hk0' (lt_of_le_of_lt (h.le (by omega) (by omega)) (lt_of_le_of_lt hlow hR.2))
  · rcases Nat.eq_zero_or_pos k0 with h0 | h0
    · subst h0; exact f_pos _ _
    · obtain ⟨j, hj, hf, hv⟩ := h.wit (k0 - 1) (by omega)
      have := f_ge (v := V a) (i := i) (j := j) ⟨hj, by rw [hv]; exact hlt _ (by omega)⟩
      omega

theorem Fwd.push {a : Array T} {i : Nat} {tail : Array T} {layer : Array Int} (h : Fwd a i tail layer)
    (hi : i < a.size) (hlt : ∀ k < tail.size, tail[k]! < V a i) :
    Fwd a (i + 1) (tail.push (V a i)) (set layer (i : Int) (tail.size : Int)) := by
  have hf := h.f_eq tail.size (le_refl _) hlt (fun h => absurd h (lt_irrefl _))
  have hLs := h.tsize
  refine ⟨by simp [h.lsize], ?_, ?_, ?_, ?_⟩
  · simp [L_succ, ← h.tsize, hf]
  · intro j hj
    rw [set_get _ _ _ _ (by rw [h.lsize]; exact hi)]
    split
    · subst j; rw [hf]; push_cast; ring
    · exact h.layer_eq j (by omega)
  · intro k hk
    simp at hk
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hk | hk
    · obtain ⟨j, hj, hf', hv⟩ := h.wit k hk
      exact ⟨j, by omega, hf', by rw [hv, push_get_lt _ _ hk]⟩
    · subst hk; exact ⟨i, by omega, hf, by rw [push_get_size]⟩
  · intro k hk j hj hfj
    simp at hk
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hk | hk
    · rw [push_get_lt _ _ hk]
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hj | hj
      · exact h.low k hk j hj hfj
      · subst hj; omega
    · subst hk
      rw [push_get_size]
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hj | hj
      · have := f_le_L (v := V a) hj; omega
      · subst hj; exact le_refl _

theorem Fwd.replace {a : Array T} {i : Nat} {tail : Array T} {layer : Array Int} (h : Fwd a i tail layer)
    (hi : i < a.size) (k0 : Nat) (hk0 : k0 < tail.size) (hlt : ∀ k < k0, tail[k]! < V a i)
    (hge : ¬ tail[k0]! < V a i) :
    Fwd a (i + 1) (set tail (k0 : Int) (V a i)) (set layer (i : Int) (k0 : Int)) := by
  have hf := h.f_eq k0 (le_of_lt hk0) hlt (fun _ => hge)
  refine ⟨by simp [h.lsize], ?_, ?_, ?_, ?_⟩
  · simp [L_succ, ← h.tsize, hf]; omega
  · intro j hj
    rw [set_get _ _ _ _ (by rw [h.lsize]; exact hi)]
    split
    · subst j; rw [hf]; push_cast; ring
    · exact h.layer_eq j (by omega)
  · intro k hk
    simp at hk
    rw [set_get _ _ _ _ hk0]
    split
    · subst k; exact ⟨i, by omega, hf, rfl⟩
    · obtain ⟨j, hj, hf', hv⟩ := h.wit k hk
      exact ⟨j, by omega, hf', hv⟩
  · intro k hk j hj hfj
    simp at hk
    rw [set_get _ _ _ _ hk0]
    split
    · subst k
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hj | hj
      · exact le_trans (le_of_not_gt hge) (h.low k0 hk0 j hj hfj)
      · subst hj; exact le_refl _
    · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hj | hj
      · exact h.low k hk j hj hfj
      · subst hj; omega

/-! ## Backward pass -/

instance (v : Nat → T) (n i : Nat) : Decidable (Kept v n i) := by unfold Kept; infer_instance

/-- Index `j` is on an LIS at position `k`. -/
def P (a : Array T) (k j : Nat) : Bool := decide (Kept (V a) a.size j) && decide (f (V a) j = k + 1)

/-- The number of the indices `j ≥ b` on an LIS at position `k`. -/
def cntFrom (a : Array T) (b k : Nat) : Nat := ((List.range a.size).filter (fun j => decide (b ≤ j) && P a k j)).length

/-- The indices on an LIS at position `k`, in increasing order. -/
def S (a : Array T) (k : Nat) : List Nat := (List.range a.size).filter (P a k)

theorem cntFrom_step (a : Array T) (i k : Nat) (hi : i < a.size) :
    cntFrom a i k = cntFrom a (i + 1) k + (if P a k i then 1 else 0) := by
  unfold cntFrom
  generalize a.size = n at hi ⊢
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.filter_append]
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with h | h
    · have := ih h
      simp only [List.length_append, List.filter_cons, List.filter_nil]
      rw [this]
      have h1 : decide (i ≤ n) = true := by simp; omega
      have h2 : decide (i + 1 ≤ n) = true := by simp; omega
      simp only [h1, h2, Bool.true_and]
      split <;> split <;> simp_all
    · subst h
      have e1 : ((List.range i).filter (fun j => decide (i ≤ j) && P a k j)) = [] :=
        List.filter_eq_nil_iff.mpr (fun j hj => by simp at hj; simp; omega)
      have e2 : ((List.range i).filter (fun j => decide (i + 1 ≤ j) && P a k j)) = [] :=
        List.filter_eq_nil_iff.mpr (fun j hj => by simp at hj; simp; omega)
      rw [e1, e2]
      simp only [List.filter_cons, List.filter_nil]
      split <;> simp_all

theorem cntFrom_size (a : Array T) (k : Nat) : cntFrom a a.size k = 0 := by
  unfold cntFrom
  simp only [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro j hj; simp at hj; simp; omega

theorem cntFrom_zero (a : Array T) (k : Nat) : cntFrom a 0 k = (S a k).length := by
  simp [cntFrom, S]

theorem cntFrom_pos (a : Array T) {b k j : Nat} (hb : b ≤ j) (hj : j < a.size) (hp : P a k j = true) :
    0 < cntFrom a b k := by
  unfold cntFrom
  apply List.length_pos_of_mem (a := j)
  simp [hb, hj, hp]

/-- The invariant of the backward pass after the indices `≥ b`. -/
structure Bwd (a : Array T) (b : Nat) (tail : Array T) (layer cnt : Array Int) : Prop where
  lsize : layer.size = a.size
  tsize : tail.size = L (V a) a.size
  csize : cnt.size = L (V a) a.size
  low_eq : ∀ j < b, layer[j]! = (f (V a) j : Int) - 1
  high_eq : ∀ j, b ≤ j → j < a.size → layer[j]! = if Kept (V a) a.size j then (f (V a) j : Int) - 1 else -1
  cnt_eq : ∀ k < cnt.size, cnt[k]! = (cntFrom a b k : Int)
  top_wit : ∀ k < cnt.size, 0 < cnt[k]! →
    ∃ j, b ≤ j ∧ j < a.size ∧ Kept (V a) a.size j ∧ f (V a) j = k + 1 ∧ V a j = tail[k]!
  top_ge : ∀ k < cnt.size, ∀ j, b ≤ j → j < a.size → Kept (V a) a.size j → f (V a) j = k + 1 → V a j ≤ tail[k]!

theorem bwd_init {a : Array T} {tail : Array T} {layer : Array Int} (h : Fwd a a.size tail layer) :
    Bwd a a.size tail layer (Array.replicate (L (V a) a.size) 0) := by
  refine ⟨h.lsize, h.tsize, by simp, h.layer_eq, fun j h1 h2 => by omega, ?_, ?_, fun k _ j h1 h2 => by omega⟩
  · intro k hk; simp at hk; rw [cntFrom_size]; simp [hk]
  · intro k hk h0; simp at hk; simp [hk] at h0

theorem P_iff (a : Array T) (k j : Nat) : P a k j = true ↔ Kept (V a) a.size j ∧ f (V a) j = k + 1 := by
  simp [P]

/-- The test of the backward pass decides whether `i` lies on an LIS. -/
theorem Bwd.decide {a : Array T} {i : Nat} {tail : Array T} {layer cnt : Array Int} (h : Bwd a (i + 1) tail layer cnt)
    (hi : i < a.size) :
    (f (V a) i = L (V a) a.size ∨ (0 < cnt[f (V a) i]! ∧ V a i < tail[f (V a) i]!)) ↔ Kept (V a) a.size i := by
  rw [kept_iff hi]
  have hfL := f_le_L (v := V a) hi
  constructor
  · rintro (h1 | ⟨h1, h2⟩)
    · exact Or.inl h1
    · by_cases hL : f (V a) i = L (V a) a.size
      · exact Or.inl hL
      · right
        obtain ⟨j, hj, hjn, hk, hf, hv⟩ := h.top_wit (f (V a) i) (by rw [h.csize]; omega) h1
        exact ⟨j, hjn, ⟨by omega, by rw [hv]; exact h2⟩, hk, hf⟩
  · rintro (h1 | ⟨j, hjn, hR, hk, hf⟩)
    · exact Or.inl h1
    · right
      have := kept_le hk
      have hc := h.cnt_eq (f (V a) i) (by rw [h.csize]; omega)
      have hp := cntFrom_pos a (b := i + 1) (k := f (V a) i) (j := j) hR.1 hjn ((P_iff a _ _).mpr ⟨hk, hf⟩)
      refine ⟨by rw [hc]; omega, lt_of_lt_of_le hR.2 (h.top_ge _ (by rw [h.csize]; omega) j hR.1 hjn hk hf)⟩

theorem Bwd.keep {a : Array T} {i : Nat} {tail : Array T} {layer cnt : Array Int} (h : Bwd a (i + 1) tail layer cnt)
    (hi : i < a.size) (hk : Kept (V a) a.size i) :
    Bwd a i (set tail ((f (V a) i - 1 : Nat) : Int) (V a i)) layer
      (set cnt ((f (V a) i - 1 : Nat) : Int) (cnt[f (V a) i - 1]! + 1)) := by
  have hf1 := f_pos (V a) i
  have hfL := kept_le hk
  have hk0 : f (V a) i - 1 < cnt.size := by rw [h.csize]; omega
  have hk0' : f (V a) i - 1 < tail.size := by rw [h.tsize]; omega
  refine ⟨h.lsize, by simp [h.tsize], by simp [h.csize], fun j hj => h.low_eq j (by omega), ?_, ?_, ?_, ?_⟩
  · intro j h1 h2
    rcases Nat.lt_or_eq_of_le h1 with h1 | h1
    · exact h.high_eq j h1 h2
    · subst h1; rw [h.low_eq i (by omega)]; simp [hk]
  · intro k hk'
    simp only [size_set] at hk'
    rw [set_get _ _ _ _ hk0, cntFrom_step a i k hi]
    by_cases e : k = f (V a) i - 1
    · subst e
      rw [h.cnt_eq _ hk0]
      have : P a (f (V a) i - 1) i = true := (P_iff a _ _).mpr ⟨hk, by omega⟩
      simp [this]
    · rw [if_neg e, h.cnt_eq k hk']
      have : P a k i = false := by
        cases hP : P a k i
        · rfl
        · have := ((P_iff a _ _).mp hP).2; omega
      simp [this]
  · intro k hk' hpos
    simp only [size_set] at hk' hpos
    rw [set_get _ _ _ _ hk0] at hpos
    rw [set_get _ _ _ _ hk0']
    by_cases e : k = f (V a) i - 1
    · subst e; simp only [if_true]; exact ⟨i, le_refl _, hi, hk, by omega, rfl⟩
    · rw [if_neg e] at hpos ⊢
      obtain ⟨j, hj, hjn, hkj, hfj, hv⟩ := h.top_wit k hk' hpos
      exact ⟨j, by omega, hjn, hkj, hfj, hv⟩
  · intro k hk' j h1 h2 hkj hfj
    simp only [size_set] at hk'
    rw [set_get _ _ _ _ hk0']
    by_cases e : k = f (V a) i - 1
    · subst e; simp only [if_true]
      rcases Nat.lt_or_eq_of_le h1 with h1 | h1
      · exact layer_antitone h1 (by omega)
      · subst h1; exact le_refl _
    · rw [if_neg e]
      rcases Nat.lt_or_eq_of_le h1 with h1 | h1
      · exact h.top_ge k hk' j h1 h2 hkj hfj
      · subst h1; omega

theorem Bwd.drop {a : Array T} {i : Nat} {tail : Array T} {layer cnt : Array Int} (h : Bwd a (i + 1) tail layer cnt)
    (hi : i < a.size) (hk : ¬ Kept (V a) a.size i) :
    Bwd a i tail (set layer (i : Int) (-1)) cnt := by
  have hP : ∀ k, P a k i = false := fun k => by
    cases hP : P a k i
    · rfl
    · exact absurd ((P_iff a _ _).mp hP).1 hk
  have hil : i < layer.size := by rw [h.lsize]; exact hi
  refine ⟨by simp [h.lsize], h.tsize, h.csize, fun j hj => ?_, ?_, ?_, ?_, ?_⟩
  · rw [set_get _ _ _ _ hil, if_neg (by omega)]; exact h.low_eq j (by omega)
  · intro j h1 h2
    rw [set_get _ _ _ _ hil]
    rcases Nat.lt_or_eq_of_le h1 with h1 | h1
    · rw [if_neg (by omega)]; exact h.high_eq j h1 h2
    · subst h1; simp [hk]
  · intro k hk'
    rw [cntFrom_step a i k hi, h.cnt_eq k hk', hP]; simp
  · intro k hk' hpos
    obtain ⟨j, hj, hjn, hkj, hfj, hv⟩ := h.top_wit k hk' hpos
    exact ⟨j, by omega, hjn, hkj, hfj, hv⟩
  · intro k hk' j h1 h2 hkj hfj
    rcases Nat.lt_or_eq_of_le h1 with h1 | h1
    · exact h.top_ge k hk' j h1 h2 hkj hfj
    · subst h1; exact absurd hkj hk

/-! ## The rows of the result -/

omit [LinearOrder T] [Inhabited T] in
theorem resize_size {α : Type} (v : Array α) (t : Int) (x : α) : (resize v t x).size = t.toNat := by
  unfold resize; split <;> simp <;> omega

/-- The rows `< m` have their final sizes, the others are empty. -/
def Rows (a : Array T) (m : Nat) (cand : Array (Array Int)) : Prop :=
  cand.size = L (V a) a.size ∧ ∀ k < L (V a) a.size, cand[k]!.size = if k < m then (S a k).length else 0

theorem rows_init (a : Array T) : Rows a 0 (Array.replicate (L (V a) a.size) (List.toArray [])) := by
  refine ⟨by simp, fun k hk => ?_⟩
  rw [getElem!_pos _ k (by simpa using hk)]; simp

theorem Rows.step {a : Array T} {m : Nat} {cand : Array (Array Int)} (h : Rows a m cand) (hm : m < L (V a) a.size) :
    Rows a (m + 1) (set cand (m : Int) (resize cand[m]! ((S a m).length : Int) 0)) := by
  refine ⟨by simp [h.1], fun k hk => ?_⟩
  rw [set_get _ _ _ _ (by rw [h.1]; exact hm)]
  split
  · subst k; simp [resize_size]
  · rw [h.2 k hk]
    by_cases e : k < m
    · simp [e, show k < m + 1 by omega]
    · simp [e, show ¬ k < m + 1 by omega]

/-- `Σ_{k < K} |S a k|` is at most `n`: the rows are disjoint. -/
theorem sum_S_le (a : Array T) (K : Nat) : ((List.range K).map (fun k => (S a k).length)).sum ≤ a.size := by
  suffices H : ∀ l : List Nat, ((List.range K).map (fun k => (l.filter (P a k)).length)).sum ≤ l.length by
    simpa [S] using H (List.range a.size)
  intro l
  induction l with
  | nil => simp
  | cons x l ih =>
    have e : ∀ k, ((x :: l).filter (P a k)).length = (l.filter (P a k)).length + (if P a k x then 1 else 0) := by
      intro k; simp only [List.filter_cons]; split <;> simp_all
    simp only [e]
    have one : ((List.range K).map (fun k => if P a k x then 1 else 0)).sum ≤ 1 := by
      have : ∀ K, ((List.range K).map (fun k => if P a k x then 1 else 0)).sum =
          if Kept (V a) a.size x ∧ 1 ≤ f (V a) x ∧ f (V a) x ≤ K then 1 else 0 := by
        intro K
        induction K with
        | zero => simp; omega
        | succ K ihK =>
          rw [List.range_succ, List.map_append, List.sum_append, ihK]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, P_iff]
          by_cases hk : Kept (V a) a.size x <;> simp only [hk, true_and, false_and] <;> split_ifs <;> simp_all <;> omega
      rw [this]; split <;> omega
    rw [List.sum_map_add]
    simp; omega

/-! ## Last pass -/

/-- The invariant of the last pass after the indices `≥ b`. -/
structure Fill (a : Array T) (b : Nat) (cnt : Array Int) (cand : Array (Array Int)) : Prop where
  csize : cnt.size = L (V a) a.size
  dsize : cand.size = L (V a) a.size
  cnt_eq : ∀ k < L (V a) a.size, cnt[k]! = (((List.range b).filter (P a k)).length : Int)
  row_size : ∀ k < L (V a) a.size, cand[k]!.size = (S a k).length
  row_eq : ∀ k < L (V a) a.size, ∀ p, ((List.range b).filter (P a k)).length ≤ p → p < (S a k).length →
    cand[k]![p]! = ((S a k)[p]! : Int)

theorem fill_init {a : Array T} {tail : Array T} {layer cnt : Array Int} {cand : Array (Array Int)}
    (hb : Bwd a 0 tail layer cnt) (hr : Rows a (L (V a) a.size) cand) : Fill a a.size cnt cand := by
  refine ⟨hb.csize, hr.1, fun k hk => ?_, fun k hk => ?_, fun k hk p h1 h2 => ?_⟩
  · rw [hb.cnt_eq k (by rw [hb.csize]; exact hk), cntFrom_zero]; rfl
  · rw [hr.2 k hk, if_pos hk]
  · exfalso; simp only [S] at h2; omega

theorem S_at (a : Array T) {k i : Nat} (hi : i < a.size) (hp : P a k i = true) :
    ((List.range i).filter (P a k)).length < (S a k).length ∧
      (S a k)[((List.range i).filter (P a k)).length]! = i := by
  unfold S
  have e : List.range a.size = List.range i ++ i :: (List.range (a.size - i - 1)).map (i + 1 + ·) := by
    rw [show a.size = (i + 1) + (a.size - i - 1) by omega, List.range_add, List.range_succ]
    simp only [show i + 1 + (a.size - i - 1) - i - 1 = a.size - i - 1 by omega]
    simp only [List.append_assoc, List.singleton_append]
  rw [e, List.filter_append, List.filter_cons, if_pos hp]
  refine ⟨by simp, ?_⟩
  rw [getElem!_pos _ _ (by simp)]
  simp

theorem Fill.step {a : Array T} {i : Nat} {cnt : Array Int} {cand : Array (Array Int)} (h : Fill a (i + 1) cnt cand)
    (hi : i < a.size) (k0 : Nat) (hk0 : P a k0 i = true) :
    Fill a i (set cnt (k0 : Int) (cnt[k0]! - 1))
      (set cand (k0 : Int) (set cand[k0]! ((set cnt (k0 : Int) (cnt[k0]! - 1))[k0]!) (i : Int))) := by
  have hk0L : k0 < L (V a) a.size := by
    have := (P_iff a _ _).mp hk0; have := kept_le this.1; omega
  have hcs : k0 < cnt.size := by rw [h.csize]; exact hk0L
  have hds : k0 < cand.size := by rw [h.dsize]; exact hk0L
  have eP : ∀ k, ((List.range (i + 1)).filter (P a k)).length =
      ((List.range i).filter (P a k)).length + (if P a k i then 1 else 0) := by
    intro k; rw [List.range_succ, List.filter_append]; simp only [List.filter_cons, List.filter_nil]
    split <;> simp
  have hPk : ∀ k, P a k i = true → k = k0 := by
    intro k hk; have := ((P_iff a _ _).mp hk).2; have := ((P_iff a _ _).mp hk0).2; omega
  have hc0 : (set cnt (k0 : Int) (cnt[k0]! - 1))[k0]! = (((List.range i).filter (P a k0)).length : Int) := by
    rw [set_get _ _ _ _ hcs, if_pos rfl, h.cnt_eq k0 hk0L, eP, if_pos hk0]; push_cast; ring
  obtain ⟨hlt, hat⟩ := S_at a hi hk0
  refine ⟨by simp [h.csize], by simp [h.dsize], fun k hk => ?_, fun k hk => ?_, fun k hk p h1 h2 => ?_⟩
  · rw [set_get _ _ _ _ hcs]
    split
    · subst k; rw [h.cnt_eq _ hk, eP, if_pos hk0]; push_cast; ring
    · rw [h.cnt_eq k hk, eP]
      have : P a k i = false := by cases e : P a k i; rfl; exact absurd (hPk k e) ‹_›
      simp [this]
  · rw [set_get _ _ _ _ hds]
    split
    · subst k; simp [h.row_size _ hk]
    · exact h.row_size k hk
  · rw [set_get _ _ _ _ hds]
    split
    · subst k
      rw [hc0]
      have hsz : ((List.range i).filter (P a k0)).length < cand[k0]!.size := by rw [h.row_size _ hk]; exact hlt
      rw [getElemBang_set _ _ _ _ (by simpa using hsz)]
      simp only [Int.toNat_natCast]
      split
      · rename_i e; rw [e, hat]
      · exact h.row_eq k0 hk p (by rw [eP, if_pos hk0]; omega) h2
    · have : P a k i = false := by cases e : P a k i; rfl; exact absurd (hPk k e) ‹_›
      exact h.row_eq k hk p (by rw [eP, this]; simpa using h1) h2

theorem Fill.skip {a : Array T} {i : Nat} {cnt : Array Int} {cand : Array (Array Int)} (h : Fill a (i + 1) cnt cand)
    (hk : ¬ Kept (V a) a.size i) : Fill a i cnt cand := by
  have hP : ∀ k, P a k i = false := fun k => by
    cases hP : P a k i
    · rfl
    · exact absurd ((P_iff a _ _).mp hP).1 hk
  have eP : ∀ k, ((List.range (i + 1)).filter (P a k)).length = ((List.range i).filter (P a k)).length := by
    intro k; rw [List.range_succ, List.filter_append]; simp [hP]
  exact ⟨h.csize, h.dsize, fun k hk => by rw [h.cnt_eq k hk, eP], h.row_size,
    fun k hk p h1 h2 => h.row_eq k hk p (by rw [eP]; exact h1) h2⟩

theorem Fill.final {a : Array T} {cnt : Array Int} {cand : Array (Array Int)} (h : Fill a 0 cnt cand) :
    ∀ k < L (V a) a.size, cand[k]!.toList = (S a k).map (fun j : Nat => (j : Int)) := by
  intro k hk
  apply List.ext_getElem
  · simp [h.row_size k hk]
  · intro p h1 h2
    have h2' : p < (S a k).length := by simpa using h2
    have := h.row_eq k hk p (by simp) h2'
    rw [getElem!_pos _ p (by simpa using h1), getElem!_pos (S a k) p h2'] at this
    simp [this]

end Proofs.Cpp.Lis
