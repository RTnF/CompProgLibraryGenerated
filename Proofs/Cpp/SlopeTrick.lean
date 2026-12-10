import Proofs.Cpp.Gen.SlopeTrick
import Proofs.Cpp.Lib.Basic
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.Abel

/-! # Slope trick (library/array/slope_trick.hpp)

`F S` is the function that the object `S` represents: the minimum, plus `max (l - x) 0` for the breakpoints `l` on the
left, plus `max (x - r) 0` for those on the right. `WF`: every left breakpoint is at most every right one. The
operations change `F` as they say; `MinOver` states the minima over a range. -/

open Std.Do Proofs.Cpp Proofs.Cpp.Gen

namespace Proofs.Cpp.SlopeTrick

variable {T : Type} [AddCommGroup T] [LinearOrder T] [IsOrderedAddMonoid T] [Inhabited T]

/-- The positive part. -/
def pp (y : T) : T := max y 0

theorem pp_nonneg (y : T) : 0 ≤ pp y := le_max_right _ _

theorem pp_zero {y : T} : pp y = 0 ↔ y ≤ 0 := max_eq_right_iff

theorem pp_mono {y w : T} (h : y ≤ w) : pp y ≤ pp w := max_le_max h (le_refl _)

theorem pp_swap (x a : T) : pp (x - a) = pp (a - x) + (x - a) := by
  unfold pp
  rcases le_total x a with h | h
  · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]; abel
  · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]; abel

/-- The sum over the left breakpoints `e + s`. -/
def sumL (L : List T) (s x : T) : T := (L.map (fun e => pp (e + s - x))).sum
/-- The sum over the right breakpoints `e + s`. -/
def sumR (L : List T) (s x : T) : T := (L.map (fun e => pp (x - (e + s)))).sum

/-- The function. -/
def F (S : cp.SlopeTrick T) (x : T) : T := S.value_ + sumL S.left_ S.shift_left_ x + sumR S.right_ S.shift_right_ x

def WF (S : cp.SlopeTrick T) : Prop :=
  ∀ l ∈ S.left_, ∀ r ∈ S.right_, l + S.shift_left_ ≤ r + S.shift_right_

/-- The number of breakpoints. -/
def size (S : cp.SlopeTrick T) : Nat := S.left_.length + S.right_.length

/-- `g x` is the minimum of `f` over the `y` with `R x y`. -/
def MinOver (R : T → T → Prop) (f g : T → T) : Prop := ∀ x, (∃ y, R x y ∧ f y = g x) ∧ ∀ y, R x y → g x ≤ f y

theorem sum_nonneg' (L : List T) (f : T → T) (h : ∀ e, 0 ≤ f e) : 0 ≤ (L.map f).sum := by
  induction L with
  | nil => simp
  | cons e L ih => rw [List.map_cons, List.sum_cons]; exact add_nonneg (h e) ih

theorem sum_zero' (L : List T) (f : T → T) (h : ∀ e, 0 ≤ f e) : (L.map f).sum = 0 ↔ ∀ e ∈ L, f e = 0 := by
  induction L with
  | nil => simp
  | cons e L ih =>
    rw [List.map_cons, List.sum_cons, add_eq_zero_iff_of_nonneg (h e) (sum_nonneg' L f h), ih]
    simp

theorem sum_le' (L : List T) (f g : T → T) (h : ∀ e ∈ L, f e ≤ g e) : (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons e L ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
    exact add_le_add (h e (by simp)) (ih (fun e he => h e (by simp [he])))

theorem sumL_nonneg (L : List T) (s x : T) : 0 ≤ sumL L s x := sum_nonneg' L _ (fun _ => pp_nonneg _)
theorem sumR_nonneg (L : List T) (s x : T) : 0 ≤ sumR L s x := sum_nonneg' L _ (fun _ => pp_nonneg _)

theorem sumL_zero (L : List T) (s x : T) : sumL L s x = 0 ↔ ∀ e ∈ L, e + s ≤ x := by
  unfold sumL
  rw [sum_zero' L _ (fun _ => pp_nonneg _)]
  exact forall₂_congr (fun e _ => by rw [pp_zero, sub_nonpos])

theorem sumR_zero (L : List T) (s x : T) : sumR L s x = 0 ↔ ∀ e ∈ L, x ≤ e + s := by
  unfold sumR
  rw [sum_zero' L _ (fun _ => pp_nonneg _)]
  exact forall₂_congr (fun e _ => by rw [pp_zero, sub_nonpos])

theorem sumL_perm {L M : List T} (h : L.Perm M) (s x : T) : sumL L s x = sumL M s x := (h.map _).sum_eq
theorem sumR_perm {L M : List T} (h : L.Perm M) (s x : T) : sumR L s x = sumR M s x := (h.map _).sum_eq

theorem sumL_snoc (L : List T) (e s x : T) : sumL (L ++ [e]) s x = sumL L s x + pp (e + s - x) := by simp [sumL]
theorem sumR_snoc (L : List T) (e s x : T) : sumR (L ++ [e]) s x = sumR L s x + pp (x - (e + s)) := by simp [sumR]
theorem sumL_cons (L : List T) (e s x : T) : sumL (e :: L) s x = pp (e + s - x) + sumL L s x := by simp [sumL]
theorem sumR_cons (L : List T) (e s x : T) : sumR (e :: L) s x = pp (x - (e + s)) + sumR L s x := by simp [sumR]

/-! ## The heaps -/

/-- `std::less`. -/
abbrev lt' (a b : T) : Bool := decide (a < b)
abbrev gt' (a b : T) : Bool := lt' b a

theorem top_pop (comp : T → T → Bool) (hc : comp = (fun a b : T => lt' a b) ∨ comp = (fun a b : T => gt' a b)) (q : List T)
    (hq : q ≠ []) :
    ∃ x, pqBest comp q = some x ∧ q.Perm (x :: q.eraseIdx (pqBestIdx comp q)) ∧ ∀ y ∈ q, comp x y = false := by
  obtain ⟨x, h1, h2, h3⟩ := pqBest_spec comp
    (by rcases hc with rfl | rfl <;> simp)
    (by
      rcases hc with rfl | rfl <;> intro a b c <;> simp only [decide_eq_true_eq]
      · exact lt_trans
      · exact fun h1 h2 => lt_trans h2 h1) q hq
  refine ⟨x, h2, ?_, h3⟩
  obtain ⟨hlt, e⟩ := List.getElem?_eq_some_iff.mp h1
  rw [← e]
  exact (List.getElem_cons_eraseIdx_perm hlt).symm

theorem push_spec (q : List T) (x : T) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ pqPush q x ⦃⇓ r c => ⌜r = q ++ [x] ∧ c = t0 + Nat.log2 (q.length + 1) + 1⌝⦄ := by
  mvcgen [pqPush]
  all_goals simp_all
  all_goals omega

theorem top_spec (comp : T → T → Bool) (q : List T) (x : T) (h : pqBest comp q = some x) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ pqTop comp q ⦃⇓ r c => ⌜r = x ∧ c = t0 + 1⌝⦄ := by
  unfold pqTop
  rw [h]
  mvcgen
  all_goals simp_all

theorem pop_spec (comp : T → T → Bool) (q : List T) (hq : q ≠ []) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ pqPop comp q
    ⦃⇓ r c => ⌜r = q.eraseIdx (pqBestIdx comp q) ∧ c = t0 + Nat.log2 q.length + 1⌝⦄ := by
  unfold pqPop
  rw [if_neg (by simpa using hq)]
  mvcgen
  all_goals simp_all
  all_goals omega

/-! ## The operations on the function -/

theorem plus_pure {v sl sr a t : T} {L R L' : List T} (hW : ∀ l ∈ L, ∀ r ∈ R, l + sl ≤ r + sr)
    (hp : (L ++ [a - sl]).Perm (t :: L')) (ht : ∀ z ∈ L ++ [a - sl], z ≤ t) :
    (∀ l ∈ L', ∀ r ∈ R ++ [t + sl - sr], l + sl ≤ r + sr) ∧
    ∀ x, v + (t + sl - a) + sumL L' sl x + sumR (R ++ [t + sl - sr]) sr x =
      v + sumL L sl x + sumR R sr x + pp (x - a) := by
  constructor
  · intro l hl r hr
    have hl2 : l ∈ L ++ [a - sl] := hp.mem_iff.mpr (by simp [hl])
    rcases List.mem_append.mp hr with hr | hr
    · -- the moved breakpoint is at least `l`
      by_cases hc : l ∈ L
      · exact hW l hc r hr
      · have hla : l = a - sl := by
          rcases List.mem_append.mp hl2 with h | h
          · exact absurd h hc
          · simpa using h
        -- `l` is the new one, so `t` is an old one and `l ≤ t`
        have htL : t ∈ L := by
          by_contra hn
          have ht2 : t ∈ L ++ [a - sl] := hp.mem_iff.mpr (by simp)
          have hta : t = a - sl := by
            rcases List.mem_append.mp ht2 with h | h
            · exact absurd h hn
            · simpa using h
          have h1 : (L ++ [a - sl]).count (a - sl) = (t :: L').count (a - sl) := hp.count_eq _
          have h2 : L.count (a - sl) = 0 := List.count_eq_zero.mpr (by rw [← hla]; exact hc)
          have h3 : 0 < L'.count (a - sl) := List.count_pos_iff.mpr (by rw [← hla]; exact hl)
          rw [List.count_append, h2, hta] at h1
          simp at h1
          omega
        exact (add_le_add (ht l hl2) (le_refl sl)).trans (hW t htL r hr)
    · have hr : r = t + sl - sr := by simpa using hr
      rw [hr, sub_add_cancel]
      exact add_le_add (ht l hl2) (le_refl sl)
  · intro x
    have e := sumL_perm hp sl x
    rw [sumL_snoc, sumL_cons, sub_add_cancel] at e
    rw [sumR_snoc, sub_add_cancel, pp_swap x (t + sl), pp_swap x a]
    have e2 : sumL L' sl x = sumL L sl x + pp (a - x) - pp (t + sl - x) := by rw [e]; abel
    rw [e2]
    abel

theorem minus_pure {v sl sr a t : T} {L R R' : List T} (hW : ∀ l ∈ L, ∀ r ∈ R, l + sl ≤ r + sr)
    (hp : (R ++ [a - sr]).Perm (t :: R')) (ht : ∀ z ∈ R ++ [a - sr], t ≤ z) :
    (∀ l ∈ L ++ [t + sr - sl], ∀ r ∈ R', l + sl ≤ r + sr) ∧
    ∀ x, v + (a - (t + sr)) + sumL (L ++ [t + sr - sl]) sl x + sumR R' sr x =
      v + sumL L sl x + sumR R sr x + pp (a - x) := by
  constructor
  · intro l hl r hr
    have hr2 : r ∈ R ++ [a - sr] := hp.mem_iff.mpr (by simp [hr])
    rcases List.mem_append.mp hl with hl | hl
    · by_cases hc : r ∈ R
      · exact hW l hl r hc
      · have hra : r = a - sr := by
          rcases List.mem_append.mp hr2 with h | h
          · exact absurd h hc
          · simpa using h
        have htR : t ∈ R := by
          by_contra hn
          have ht2 : t ∈ R ++ [a - sr] := hp.mem_iff.mpr (by simp)
          have hta : t = a - sr := by
            rcases List.mem_append.mp ht2 with h | h
            · exact absurd h hn
            · simpa using h
          have h1 : (R ++ [a - sr]).count (a - sr) = (t :: R').count (a - sr) := hp.count_eq _
          have h2 : R.count (a - sr) = 0 := List.count_eq_zero.mpr (by rw [← hra]; exact hc)
          have h3 : 0 < R'.count (a - sr) := List.count_pos_iff.mpr (by rw [← hra]; exact hr)
          rw [List.count_append, h2, hta] at h1
          simp at h1
          omega
        exact (hW l hl t htR).trans (add_le_add (ht r hr2) (le_refl sr))
    · have hl : l = t + sr - sl := by simpa using hl
      rw [hl, sub_add_cancel]
      exact add_le_add (ht r hr2) (le_refl sr)
  · intro x
    have e := sumR_perm hp sr x
    rw [sumR_snoc, sumR_cons, sub_add_cancel] at e
    rw [sumL_snoc, sub_add_cancel, pp_swap a x, pp_swap (t + sr) x]
    have e2 : sumR R' sr x = sumR R sr x + pp (x - a) - pp (x - (t + sr)) := by rw [e]; abel
    rw [e2]
    abel

/-- A point between the left and the right breakpoints. -/
theorem middle {S : cp.SlopeTrick T} (hW : WF S) :
    ∃ c, (∀ l ∈ S.left_, l + S.shift_left_ ≤ c) ∧ ∀ r ∈ S.right_, c ≤ r + S.shift_right_ := by
  by_cases h1 : S.left_ = []
  · by_cases h2 : S.right_ = []
    · exact ⟨0, by simp [h1], by simp [h2]⟩
    · obtain ⟨m, hm, hp, hb⟩ := top_pop (fun a b : T => gt' a b) (Or.inr rfl) S.right_ h2
      exact ⟨m + S.shift_right_, by simp [h1], fun r hr => add_le_add (by simpa using hb r hr) (le_refl _)⟩
  · obtain ⟨m, hm, hp, hb⟩ := top_pop (fun a b : T => lt' a b) (Or.inl rfl) S.left_ h1
    exact ⟨m + S.shift_left_, fun l hl => add_le_add (by simpa using hb l hl) (le_refl _),
      fun r hr => hW m (hp.mem_iff.mpr (by simp)) r hr⟩

/-- `min()` is a lower bound, attained exactly between the left and the right breakpoints. -/
theorem min_iff (S : cp.SlopeTrick T) (x : T) : S.value_ ≤ F S x ∧
    (F S x = S.value_ ↔ (∀ l ∈ S.left_, l + S.shift_left_ ≤ x) ∧ ∀ r ∈ S.right_, x ≤ r + S.shift_right_) := by
  have h1 := sumL_nonneg S.left_ S.shift_left_ x
  have h2 := sumR_nonneg S.right_ S.shift_right_ x
  unfold F
  rw [add_assoc]
  refine ⟨le_add_of_nonneg_right (add_nonneg h1 h2), ?_⟩
  rw [add_eq_left, add_eq_zero_iff_of_nonneg h1 h2, sumL_zero, sumR_zero]

/-- The minimum over a window, for any change of the two sums that a point of the window attains. -/
theorem slide_pure {S : cp.SlopeTrick T} (hW : WF S) {a b : T} (hab : a ≤ b) :
    MinOver (fun x y => x - b ≤ y ∧ y ≤ x - a) (F S)
      (fun x => S.value_ + sumL S.left_ (S.shift_left_ + a) x + sumR S.right_ (S.shift_right_ + b) x) := by
  intro x
  obtain ⟨c, hc1, hc2⟩ := middle hW
  have hxab : x - b ≤ x - a := sub_le_sub_left hab x
  have hz : ∀ {e s y w : T}, (y ≤ w ∨ (e + s ≤ y ∧ e + s ≤ w)) → (w ≤ y ∨ (e + s ≤ y ∧ e + s ≤ w)) →
      pp (e + s - y) = pp (e + s - w) := by
    intro e s y w h1 h2
    rcases h1 with h1 | ⟨h1, h3⟩
    · rcases h2 with h2 | ⟨h2, h3⟩
      · rw [le_antisymm h1 h2]
      · rw [pp_zero.mpr (sub_nonpos.mpr h2), pp_zero.mpr (sub_nonpos.mpr h3)]
    · rw [pp_zero.mpr (sub_nonpos.mpr h1), pp_zero.mpr (sub_nonpos.mpr h3)]
  have hz2 : ∀ {e s y w : T}, (y ≤ w ∨ (y ≤ e + s ∧ w ≤ e + s)) → (w ≤ y ∨ (y ≤ e + s ∧ w ≤ e + s)) →
      pp (y - (e + s)) = pp (w - (e + s)) := by
    intro e s y w h1 h2
    rcases h1 with h1 | ⟨h1, h3⟩
    · rcases h2 with h2 | ⟨h2, h3⟩
      · rw [le_antisymm h1 h2]
      · rw [pp_zero.mpr (sub_nonpos.mpr h2), pp_zero.mpr (sub_nonpos.mpr h3)]
    · rw [pp_zero.mpr (sub_nonpos.mpr h1), pp_zero.mpr (sub_nonpos.mpr h3)]
  have eL : sumL S.left_ (S.shift_left_ + a) x = sumL S.left_ S.shift_left_ (x - a) := by
    unfold sumL; congr 1; refine List.map_congr_left (fun e _ => ?_); congr 1; abel
  have eR : sumR S.right_ (S.shift_right_ + b) x = sumR S.right_ S.shift_right_ (x - b) := by
    unfold sumR; congr 1; refine List.map_congr_left (fun e _ => ?_); congr 1; abel
  simp only [eL, eR]
  constructor
  · -- the point of the window nearest to `c`
    refine ⟨max (x - b) (min c (x - a)), ⟨le_max_left _ _, max_le hxab (min_le_right _ _)⟩, ?_⟩
    unfold F
    have gL : sumL S.left_ S.shift_left_ (max (x - b) (min c (x - a))) = sumL S.left_ S.shift_left_ (x - a) := by
      unfold sumL; congr 1
      refine List.map_congr_left (fun e he => ?_)
      have := hc1 e he
      rcases le_total c (x - a) with h | h
      · rw [min_eq_left h]
        exact hz (Or.inr ⟨this.trans (le_max_right _ _), this.trans h⟩)
          (Or.inr ⟨this.trans (le_max_right _ _), this.trans h⟩)
      · rw [min_eq_right h, max_eq_right hxab]
    have gR : sumR S.right_ S.shift_right_ (max (x - b) (min c (x - a))) = sumR S.right_ S.shift_right_ (x - b) := by
      unfold sumR; congr 1
      refine List.map_congr_left (fun e he => ?_)
      have := hc2 e he
      rcases le_total (min c (x - a)) (x - b) with h | h
      · rw [max_eq_left h]
      · rw [max_eq_right h]
        have g := (min_le_left c (x - a)).trans this
        exact hz2 (Or.inr ⟨g, h.trans g⟩) (Or.inr ⟨g, h.trans g⟩)
    rw [gL, gR]
  · rintro y ⟨h1, h2⟩
    unfold F
    refine add_le_add (add_le_add (le_refl _) ?_) ?_
    · exact sum_le' _ _ _ (fun e _ => pp_mono (sub_le_sub_left h2 _))
    · exact sum_le' _ _ _ (fun e _ => pp_mono (sub_le_sub_right h1 _))

theorem clear_right_pure {S : cp.SlopeTrick T} (hW : WF S) :
    MinOver (fun x y => y ≤ x) (F S) (fun x => S.value_ + sumL S.left_ S.shift_left_ x) := by
  intro x
  obtain ⟨c, hc1, hc2⟩ := middle hW
  constructor
  · refine ⟨min c x, min_le_right _ _, ?_⟩
    unfold F
    rw [(sumR_zero _ _ _).mpr (fun e he => (min_le_left _ _).trans (hc2 e he)), add_zero]
    congr 1
    rcases le_total c x with h | h
    · rw [min_eq_left h, (sumL_zero _ _ _).mpr hc1, (sumL_zero _ _ _).mpr (fun e he => (hc1 e he).trans h)]
    · rw [min_eq_right h]
  · intro y hy
    unfold F
    refine (add_le_add (le_refl _) ?_).trans (le_add_of_nonneg_right (sumR_nonneg _ _ _))
    exact sum_le' _ _ _ (fun e _ => pp_mono (sub_le_sub_left hy _))

theorem clear_left_pure {S : cp.SlopeTrick T} (hW : WF S) :
    MinOver (fun x y => x ≤ y) (F S) (fun x => S.value_ + sumR S.right_ S.shift_right_ x) := by
  intro x
  obtain ⟨c, hc1, hc2⟩ := middle hW
  constructor
  · refine ⟨max c x, le_max_right _ _, ?_⟩
    unfold F
    rw [(sumL_zero _ _ _).mpr (fun e he => (hc1 e he).trans (le_max_left _ _)), add_zero]
    congr 1
    rcases le_total c x with h | h
    · rw [max_eq_right h]
    · rw [max_eq_left h, (sumR_zero _ _ _).mpr hc2, (sumR_zero _ _ _).mpr (fun e he => h.trans (hc2 e he))]
  · intro y hy
    unfold F
    rw [add_right_comm]
    refine (add_le_add (le_refl _) ?_).trans (le_add_of_nonneg_right (sumL_nonneg _ _ _))
    exact sum_le' _ _ _ (fun e _ => pp_mono (sub_le_sub_right hy _))

/-! ## The member functions -/

theorem init_spec (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ (cp.SlopeTrick.init : M (cp.SlopeTrick T))
    ⦃⇓ S c => ⌜WF S ∧ (∀ x, F S x = 0) ∧ size S = 0 ∧ c = t0 + 1⌝⦄ := by
  mvcgen [cp.SlopeTrick.init]
  refine ⟨fun l hl => absurd hl (by simp +zetaDelta), fun x => by simp +zetaDelta [F, sumL, sumR], rfl, by omega⟩

/-- `min()`: the minimum of the function. -/
theorem min_spec {S : cp.SlopeTrick T} (hW : WF S) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.SlopeTrick.min_ S
    ⦃⇓ r c => ⌜(∀ x, r ≤ F S x) ∧ (∃ x, F S x = r) ∧ c = t0 + 1⌝⦄ := by
  mvcgen [cp.SlopeTrick.min_]
  obtain ⟨m, h1, h2⟩ := middle hW
  exact ⟨fun x => (min_iff S x).1, ⟨m, (min_iff S m).2.mpr ⟨h1, h2⟩⟩, by omega⟩

/-- `argmin_left()`: the largest left breakpoint. -/
theorem argmin_left_spec (S : cp.SlopeTrick T) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.SlopeTrick.argmin_left S
    ⦃⇓ r c => ⌜(∀ x, (∀ l ∈ S.left_, l + S.shift_left_ ≤ x) ↔ ∀ m, r = some m → m ≤ x) ∧ c ≤ t0 + 2⌝⦄ := by
  by_cases hq : S.left_ = []
  · mvcgen [cp.SlopeTrick.argmin_left]
    all_goals simp_all +zetaDelta
    all_goals omega
  · obtain ⟨m, hm, hp, hb⟩ := top_pop (fun a b : T => lt' a b) (Or.inl rfl) S.left_ hq
    have ht := top_spec _ _ _ hm
    mvcgen [cp.SlopeTrick.argmin_left, ht]
    · rename_i h
      exact absurd (by simpa using h) hq
    · rename_i r s1 h1
      obtain ⟨rfl, hc⟩ := h1
      clear ht
      refine ⟨fun x => ?_, by omega⟩
      simp only [Option.some.injEq, forall_eq']
      exact ⟨fun h => h _ (hp.mem_iff.mpr (by simp)), fun h l hl =>
        (add_le_add (by simpa using hb l hl) (le_refl _)).trans h⟩

/-- `argmin_right()`: the smallest right breakpoint. -/
theorem argmin_right_spec (S : cp.SlopeTrick T) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.SlopeTrick.argmin_right S
    ⦃⇓ r c => ⌜(∀ x, (∀ l ∈ S.right_, x ≤ l + S.shift_right_) ↔ ∀ m, r = some m → x ≤ m) ∧ c ≤ t0 + 2⌝⦄ := by
  by_cases hq : S.right_ = []
  · mvcgen [cp.SlopeTrick.argmin_right]
    all_goals simp_all +zetaDelta
    all_goals omega
  · obtain ⟨m, hm, hp, hb⟩ := top_pop (fun a b : T => gt' a b) (Or.inr rfl) S.right_ hq
    have ht := top_spec _ _ _ hm
    mvcgen [cp.SlopeTrick.argmin_right, ht]
    · rename_i h
      exact absurd (by simpa using h) hq
    · rename_i r s1 h1
      obtain ⟨rfl, hc⟩ := h1
      clear ht
      refine ⟨fun x => ?_, by omega⟩
      simp only [Option.some.injEq, forall_eq']
      exact ⟨fun h => h _ (hp.mem_iff.mpr (by simp)), fun h l hl =>
        h.trans (add_le_add (by simpa using hb l hl) (le_refl _))⟩

/-- `add_plus(a)`. -/
theorem add_plus_spec {S : cp.SlopeTrick T} (hW : WF S) (a : T) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.SlopeTrick.add_plus S a
    ⦃⇓ r c => ⌜WF r ∧ (∀ x, F r x = F S x + max (x - a) 0) ∧ size r = size S + 1 ∧
      c ≤ t0 + 5 + 3 * Nat.log2 (size S + 1)⌝⦄ := by
  obtain ⟨m, hm, hp, hb⟩ := top_pop (fun a b : T => lt' a b) (Or.inl rfl) (S.left_ ++ [a - S.shift_left_]) (by simp)
  have h1 := push_spec (T := T)
  have h2 : ∀ q : List T, q = S.left_ ++ [a - S.shift_left_] → ∀ t0 : Nat,
      ⦃fun c => ⌜c = t0⌝⦄ pqTop (fun a b : T => lt' a b) q ⦃⇓ r c => ⌜r = m ∧ c = t0 + 1⌝⦄ :=
    fun q hq t0 => by rw [hq]; exact top_spec _ _ _ hm t0
  have h3 : ∀ q : List T, q = S.left_ ++ [a - S.shift_left_] → ∀ t0 : Nat,
      ⦃fun c => ⌜c = t0⌝⦄ pqPop (fun a b : T => lt' a b) q
      ⦃⇓ r c => ⌜(r = (S.left_ ++ [a - S.shift_left_]).eraseIdx (pqBestIdx (fun a b : T => lt' a b) (S.left_ ++ [a - S.shift_left_]))) ∧
        c = t0 + Nat.log2 (S.left_.length + 1) + 1⌝⦄ :=
    fun q hq t0 => by rw [hq]; simpa using pop_spec (fun a b : T => lt' a b) (S.left_ ++ [a - S.shift_left_]) (by simp) t0
  mvcgen [cp.SlopeTrick.add_plus, h1, h2, h3]
  case vc1.a =>
    rename_i s0 h0 v0 sl sr L R q1 s1 e1
    exact e1.1
  case vc2.a =>
    rename_i s0 h0 v0 sl sr L R q1 s1 e1 r2 t s2 e2
    exact e1.1
  case vc3.post.success.post.success.post.success.post.success =>
    rename_i s0 h0 v0 sl sr L R q1 s1 e1 r2 t s2 e2 q3 v3 s3 e3 q4 s4 e4
    obtain ⟨g1, c1⟩ := e1
    obtain ⟨g2, c2⟩ := e2
    obtain ⟨g3, c3⟩ := e3
    obtain ⟨g4, c4⟩ := e4
    have hlen := hp.length_eq
    simp only [List.length_append, List.length_cons, List.length_nil] at hlen
    rw [← g3] at hp hlen
    have ht : t = m + S.shift_left_ := congrArg (· + S.shift_left_) g2
    have hq4 : q4 = S.right_ ++ [m + S.shift_left_ - S.shift_right_] := by rw [g4, ht]
    obtain ⟨w1, w2⟩ := plus_pure (v := S.value_) hW hp (fun z hz => by simpa using hb z hz)
    have l1 := log2_mono2 (S.left_.length + 1) (size S + 1) (by unfold size; omega)
    have l2 := log2_mono2 (S.right_.length + 1) (size S + 1) (by unfold size; omega)
    rw [← hq4] at w1 w2
    refine ⟨w1, fun x => ?_, ?_, ?_⟩
    · have h5 := w2 x
      rw [← ht] at h5
      exact h5
    · have h4 : q4.length = S.right_.length + 1 := by rw [hq4]; simp
      unfold size
      dsimp only
      omega
    · have hL : S.left_.length = L.length := rfl
      have hR : S.right_.length = R.length := rfl
      rw [hL] at *
      rw [hR] at *
      omega

/-- `add_minus(a)`. -/
theorem add_minus_spec {S : cp.SlopeTrick T} (hW : WF S) (a : T) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.SlopeTrick.add_minus S a
    ⦃⇓ r c => ⌜WF r ∧ (∀ x, F r x = F S x + max (a - x) 0) ∧ size r = size S + 1 ∧
      c ≤ t0 + 5 + 3 * Nat.log2 (size S + 1)⌝⦄ := by
  obtain ⟨m, hm, hp, hb⟩ := top_pop (fun a b : T => gt' a b) (Or.inr rfl) (S.right_ ++ [a - S.shift_right_]) (by simp)
  have h1 := push_spec (T := T)
  have h2 : ∀ q : List T, q = S.right_ ++ [a - S.shift_right_] → ∀ t0 : Nat,
      ⦃fun c => ⌜c = t0⌝⦄ pqTop (fun a b : T => gt' a b) q ⦃⇓ r c => ⌜r = m ∧ c = t0 + 1⌝⦄ :=
    fun q hq t0 => by rw [hq]; exact top_spec _ _ _ hm t0
  have h3 : ∀ q : List T, q = S.right_ ++ [a - S.shift_right_] → ∀ t0 : Nat,
      ⦃fun c => ⌜c = t0⌝⦄ pqPop (fun a b : T => gt' a b) q
      ⦃⇓ r c => ⌜(r = (S.right_ ++ [a - S.shift_right_]).eraseIdx (pqBestIdx (fun a b : T => gt' a b) (S.right_ ++ [a - S.shift_right_]))) ∧
        c = t0 + Nat.log2 (S.right_.length + 1) + 1⌝⦄ :=
    fun q hq t0 => by rw [hq]; simpa using pop_spec (fun a b : T => gt' a b) (S.right_ ++ [a - S.shift_right_]) (by simp) t0
  mvcgen [cp.SlopeTrick.add_minus, h1, h2, h3]
  case vc1.a =>
    rename_i s0 h0 v0 sl sr L R q1 s1 e1
    exact e1.1
  case vc2.a =>
    rename_i s0 h0 v0 sl sr L R q1 s1 e1 r2 t s2 e2
    exact e1.1
  case vc3.post.success.post.success.post.success.post.success =>
    rename_i s0 h0 v0 sl sr L R q1 s1 e1 r2 t s2 e2 q3 v3 s3 e3 q4 s4 e4
    obtain ⟨g1, c1⟩ := e1
    obtain ⟨g2, c2⟩ := e2
    obtain ⟨g3, c3⟩ := e3
    obtain ⟨g4, c4⟩ := e4
    have hlen := hp.length_eq
    simp only [List.length_append, List.length_cons, List.length_nil] at hlen
    rw [← g3] at hp hlen
    have ht : t = m + S.shift_right_ := congrArg (· + S.shift_right_) g2
    have hq4 : q4 = S.left_ ++ [m + S.shift_right_ - S.shift_left_] := by rw [g4, ht]
    obtain ⟨w1, w2⟩ := minus_pure (v := S.value_) hW hp (fun z hz => by simpa using hb z hz)
    have l1 := log2_mono2 (S.left_.length + 1) (size S + 1) (by unfold size; omega)
    have l2 := log2_mono2 (S.right_.length + 1) (size S + 1) (by unfold size; omega)
    rw [← hq4] at w1 w2
    refine ⟨w1, fun x => ?_, ?_, ?_⟩
    · have h5 := w2 x
      rw [← ht] at h5
      exact h5
    · have h4 : q4.length = S.left_.length + 1 := by rw [hq4]; simp
      unfold size
      dsimp only
      omega
    · have hL : S.left_.length = L.length := rfl
      have hR : S.right_.length = R.length := rfl
      rw [hL] at *
      rw [hR] at *
      omega

/-- `add_abs(a)`. -/
theorem add_abs_spec {S : cp.SlopeTrick T} (hW : WF S) (a : T) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.SlopeTrick.add_abs S a
    ⦃⇓ r c => ⌜WF r ∧ (∀ x, F r x = F S x + |x - a|) ∧ size r = size S + 2 ∧
      c ≤ t0 + 11 + 6 * Nat.log2 (size S + 2)⌝⦄ := by
  have h1 := fun (S : cp.SlopeTrick T) (hW : WF S) t0 => add_plus_spec hW a t0
  have h2 := fun (S : cp.SlopeTrick T) (hW : WF S) t0 => add_minus_spec hW a t0
  mvcgen [cp.SlopeTrick.add_abs, h1, h2]
  case vc2.hW =>
    rename_i s0 h0 v0 sl sr L R r1 v1 sl1 sr1 L1 R1 s1 e1
    exact e1.1
  case vc3.post.success.post.success =>
    rename_i s0 h0 v0 sl sr L R r1 v1 sl1 sr1 L1 R1 s1 e1 r2 v2 sl2 sr2 L2 R2 s2 e2
    obtain ⟨-, g1, g2, g3⟩ := e1
    obtain ⟨k0, k1, k2, k3⟩ := e2
    replace g1 : ∀ x, F r1 x = F S x + max (x - a) 0 := g1
    replace k1 : ∀ x, F r2 x = F r1 x + max (a - x) 0 := k1
    replace g2 : size r1 = size S + 1 := g2
    replace k2 : size r2 = size r1 + 1 := k2
    replace g3 : s1 ≤ s0 + 1 + 5 + 3 * Nat.log2 (size S + 1) := g3
    replace k3 : s2 ≤ s1 + 5 + 3 * Nat.log2 (size r1 + 1) := k3
    have l1 := log2_mono2 (size S + 1) (size S + 2) (by omega)
    rw [g2] at k3 k2
    rw [show size S + 1 + 1 = size S + 2 from rfl] at k3
    refine ⟨k0, fun x => ?_, k2, by omega⟩
    show F r2 x = _
    rw [k1, g1, add_assoc]
    congr 1
    rcases le_total x a with h | h
    · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h), zero_add, abs_of_nonpos (sub_nonpos.mpr h),
        neg_sub]
    · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h), add_zero, abs_of_nonneg (sub_nonneg.mpr h)]

/-- `add_all(a)`. -/
theorem add_all_spec {S : cp.SlopeTrick T} (hW : WF S) (a : T) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.SlopeTrick.add_all S a
    ⦃⇓ r c => ⌜WF r ∧ (∀ x, F r x = F S x + a) ∧ size r = size S ∧ c = t0 + 1⌝⦄ := by
  mvcgen [cp.SlopeTrick.add_all]
  exact ⟨hW, fun x => by show S.value_ + a + _ + _ = S.value_ + _ + _ + a; abel, rfl, by omega⟩

/-- `clear_right()`: the minimum over `y ≤ x`. -/
theorem clear_right_spec {S : cp.SlopeTrick T} (hW : WF S) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.SlopeTrick.clear_right S
    ⦃⇓ r c => ⌜WF r ∧ MinOver (fun x y => y ≤ x) (F S) (F r) ∧ size r ≤ size S ∧ c = t0 + 1⌝⦄ := by
  mvcgen [cp.SlopeTrick.clear_right]
  refine ⟨fun l hl r hr => absurd hr (by simp +zetaDelta), ?_, by simp +zetaDelta [size], by omega⟩
  have h := clear_right_pure hW
  convert h using 2 with x
  simp +zetaDelta [F, sumR]

/-- `clear_left()`: the minimum over `y ≥ x`. -/
theorem clear_left_spec {S : cp.SlopeTrick T} (hW : WF S) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.SlopeTrick.clear_left S
    ⦃⇓ r c => ⌜WF r ∧ MinOver (fun x y => x ≤ y) (F S) (F r) ∧ size r ≤ size S ∧ c = t0 + 1⌝⦄ := by
  mvcgen [cp.SlopeTrick.clear_left]
  refine ⟨fun l hl r hr => absurd hl (by simp +zetaDelta), ?_, by simp +zetaDelta [size], by omega⟩
  have h := clear_left_pure hW
  convert h using 2 with x
  simp +zetaDelta [F, sumL]

/-- `shift(a)`: the graph moves by `a` to the right. -/
theorem shift_spec {S : cp.SlopeTrick T} (hW : WF S) (a : T) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.SlopeTrick.shift S a
    ⦃⇓ r c => ⌜WF r ∧ (∀ x, F r x = F S (x - a)) ∧ size r = size S ∧ c = t0 + 1⌝⦄ := by
  mvcgen [cp.SlopeTrick.shift]
  refine ⟨fun l hl r hr => ?_, fun x => ?_, rfl, by omega⟩
  · have := add_le_add (hW l hl r hr) (le_refl a)
    rwa [add_assoc, add_assoc] at this
  · show S.value_ + sumL S.left_ (S.shift_left_ + a) x + sumR S.right_ (S.shift_right_ + a) x = F S (x - a)
    unfold F sumL sumR
    congr 1
    · congr 2; refine List.map_congr_left (fun e _ => ?_); congr 1; abel
    · congr 1; refine List.map_congr_left (fun e _ => ?_); congr 1; abel

/-- `slide(a, b)`: the minimum over the window `[x - b, x - a]`. -/
theorem slide_spec {S : cp.SlopeTrick T} (hW : WF S) (a b : T) (hab : a ≤ b) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.SlopeTrick.slide S a b
    ⦃⇓ r c => ⌜WF r ∧ MinOver (fun x y => x - b ≤ y ∧ y ≤ x - a) (F S) (F r) ∧ size r = size S ∧ c = t0 + 1⌝⦄ := by
  mvcgen [cp.SlopeTrick.slide]
  refine ⟨fun l hl r hr => ?_, slide_pure hW hab, rfl, by omega⟩
  have := add_le_add (hW l hl r hr) hab
  rwa [add_assoc, add_assoc] at this

end Proofs.Cpp.SlopeTrick
