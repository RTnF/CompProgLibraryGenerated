import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Proofs.Math.OfflineConnectivityMath

/-! # The area of the union of rectangles

The segment tree of the sweep (`len_root`), the nodes of an interval (`covered_iff`), the covered length
(`length_eq`) and one step of the sweep (`area_step`). -/

namespace Proofs.Math.Rect

open Finset

/-- The value that `len v` must have. -/
def val (N : Nat) (cnt tot len : Nat → Int) (v : Nat) : Int :=
  if 0 < cnt v then tot v else if N ≤ v then 0 else len (2 * v) + len (2 * v + 1)

/-- The values of the nodes are right, except the ones in `E`. -/
def Good (N : Nat) (tot : Nat → Int) (E : Nat → Prop) (cnt len : Nat → Int) : Prop :=
  ∀ v, 1 ≤ v → v < 2 * N → ¬ E v → len v = val N cnt tot len v

/-- How many times the node `v` is put at a level. -/
def pm (s t v : Nat) : Int :=
  (if s / 2 ≠ t / 2 ∧ s % 2 = 0 ∧ v = s + 1 then 1 else 0) +
    (if s / 2 ≠ t / 2 ∧ t % 2 = 1 ∧ v = t - 1 then 1 else 0)

/-- How many times the node `v` is put at the first `k` levels. -/
def mult (S T k v : Nat) : Int := ∑ j ∈ range k, pm (S / 2 ^ j) (T / 2 ^ j) v

theorem pm_nonneg (s t v : Nat) : 0 ≤ pm s t v := by unfold pm; split <;> split <;> omega

theorem mult_nonneg (S T k v : Nat) : 0 ≤ mult S T k v := sum_nonneg fun _ _ => pm_nonneg _ _ _

/-- A leaf between two leaves is under a node that is put, and only such ones. -/
theorem covered_iff {H S T p : Nat} (hS : 2 ^ H ≤ S ∧ S < 2 ^ (H + 1)) (hT : 2 ^ H ≤ T ∧ T < 2 ^ (H + 1))
    (hST : S < T) (hp : 2 ^ H ≤ p ∧ p < 2 ^ (H + 1)) :
    (∃ i ≤ H, 0 < mult S T H (p / 2 ^ i)) ↔ S < p ∧ p < T := by
  have top : ∀ q, 2 ^ H ≤ q ∧ q < 2 ^ (H + 1) → q / 2 ^ H = 1 := fun q hq =>
    Nat.div_eq_of_lt_le (by omega) (by rw [pow_succ] at hq; omega)
  constructor
  · rintro ⟨i, hi, hm⟩
    obtain ⟨j, hj, hpm⟩ := exists_lt_of_sum_lt (s := range H) (f := fun _ => (0 : Int)) (by simpa [mult] using hm)
    rw [mem_range] at hj
    have hd : ∀ q, 2 ^ H ≤ q ∧ q < 2 ^ (H + 1) → 2 ^ (H - j) ≤ q / 2 ^ j ∧ q / 2 ^ j < 2 ^ (H - j + 1) := by
      intro q hq
      have e1 : 2 ^ H = 2 ^ (H - j) * 2 ^ j := by rw [← pow_add]; congr 1; omega
      have e2 : 2 ^ (H + 1) = 2 ^ (H - j + 1) * 2 ^ j := by rw [← pow_add]; congr 1; omega
      exact ⟨(Nat.le_div_iff_mul_le (Nat.two_pow_pos j)).mpr (e1 ▸ hq.1),
        (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos j)).mpr (e2 ▸ hq.2)⟩
    have hs := hd S hS
    have ht := hd T hT
    have hle : S / 2 ^ j ≤ T / 2 ^ j := Nat.div_le_div_right hST.le
    have hpow : 2 ^ (H - j) = 2 * 2 ^ (H - j - 1) := by rw [← pow_succ']; congr 1; omega
    have hpow1 : 2 ^ (H - j + 1) = 2 * 2 ^ (H - j) := pow_succ' ..
    have hv : (2 ^ (H - j) ≤ p / 2 ^ i ∧ p / 2 ^ i < 2 ^ (H - j + 1)) ∧ S / 2 ^ j < p / 2 ^ i ∧ p / 2 ^ i < T / 2 ^ j := by
      unfold pm at hpm
      split at hpm <;> split at hpm <;> omega
    have hij : i = j := by
      refine Proofs.Math.OfflineConnectivity.level_eq hp (s' := p / 2 ^ i * 2 ^ j) ⟨?_, ?_⟩ rfl
        (Nat.mul_div_cancel _ (Nat.two_pow_pos j)) hi hj.le
      · rw [show 2 ^ H = 2 ^ (H - j) * 2 ^ j by rw [← pow_add]; congr 1; omega]
        exact Nat.mul_le_mul_right _ hv.1.1
      · rw [show 2 ^ (H + 1) = 2 ^ (H - j + 1) * 2 ^ j by rw [← pow_add]; congr 1; omega]
        exact Nat.mul_lt_mul_of_pos_right hv.1.2 (Nat.two_pow_pos j)
    subst hij
    refine ⟨?_, ?_⟩ <;> by_contra hc
    · have := Nat.div_le_div_right (c := 2 ^ i) (Nat.le_of_not_lt hc); omega
    · have := Nat.div_le_div_right (c := 2 ^ i) (Nat.le_of_not_lt hc); omega
  · intro h
    by_contra hc
    have : ∀ k ≤ H, S / 2 ^ k < p / 2 ^ k ∧ p / 2 ^ k < T / 2 ^ k := by
      intro k
      induction k with
      | zero => intro _; simpa using h
      | succ k ih =>
        intro hk
        have ih := ih (by omega)
        have h0 : pm (S / 2 ^ k) (T / 2 ^ k) (p / 2 ^ k) ≤ 0 := by
          by_contra h1
          refine hc ⟨k, by omega, lt_of_lt_of_le (not_le.mp h1) ?_⟩
          exact single_le_sum (f := fun j => pm (S / 2 ^ j) (T / 2 ^ j) (p / 2 ^ k)) (fun _ _ => pm_nonneg _ _ _)
            (mem_range.mpr (by omega))
        rw [pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
        generalize S / 2 ^ k = s at ih h0 ⊢
        generalize T / 2 ^ k = t at ih h0 ⊢
        generalize p / 2 ^ k = q at ih h0 ⊢
        clear hc hS hT hp h top
        unfold pm at h0
        split at h0 <;> split at h0 <;> omega
    have := this H (le_refl _)
    rw [top S hS, top p hp] at this
    omega

theorem good_fix {N : Nat} {tot cnt len len' : Nat → Int} {E : Nat → Prop} (h : Good N tot E cnt len) {v : Nat}
    (hv : 1 ≤ v) (he : len' v = val N cnt tot len v) (hne : ∀ u, u ≠ v → u < 2 * N → len' u = len u) :
    Good N tot (fun u => (E u ∧ u ≠ v) ∨ u = v / 2) cnt len' := by
  intro u hu huN hE
  by_cases c : u = v
  · subst c
    rw [he]; unfold val
    split
    · rfl
    split
    · rfl
    · rw [hne _ (by omega) (by omega), hne _ (by omega) (by omega)]
  · rw [hne u c huN, h u hu huN (fun e => hE (Or.inl ⟨e, c⟩))]
    unfold val
    split
    · rfl
    split
    · rfl
    · have h2 : u ≠ v / 2 := fun e => hE (Or.inr e)
      rw [hne _ (by omega) (by omega), hne _ (by omega) (by omega)]

theorem good_put {N : Nat} {tot cnt cnt' len : Nat → Int} {E : Nat → Prop} (h : Good N tot E cnt len) {v : Nat}
    (hne : ∀ u, u ≠ v → u < 2 * N → cnt' u = cnt u) : Good N tot (fun u => E u ∨ u = v) cnt' len := by
  intro u hu huN hE
  rw [h u hu huN (fun e => hE (Or.inl e))]
  unfold val
  rw [hne u (fun e => hE (Or.inr e)) huN]

theorem good_mono {N : Nat} {tot cnt len : Nat → Int} {E E' : Nat → Prop} (h : Good N tot E cnt len)
    (hE : ∀ v, E v → E' v) : Good N tot E' cnt len := fun v h1 h2 h3 => h v h1 h2 fun e => h3 (hE v e)

theorem sum_split (f : Nat → Int) (h v : Nat) : ∑ p ∈ Ico (v * 2 ^ (h + 1)) ((v + 1) * 2 ^ (h + 1)), f p =
    ∑ p ∈ Ico (2 * v * 2 ^ h) ((2 * v + 1) * 2 ^ h), f p +
      ∑ p ∈ Ico ((2 * v + 1) * 2 ^ h) ((2 * v + 1 + 1) * 2 ^ h), f p := by
  rw [sum_Ico_consecutive _ (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_right _ (by omega))]
  congr 1
  rw [pow_succ]
  congr 1 <;> ring

theorem tot_eq {H : Nat} {tot : Nat → Int}
    (ht : ∀ v, 1 ≤ v → v < 2 ^ H → tot v = tot (2 * v) + tot (2 * v + 1)) (h : Nat) :
    ∀ v, 1 ≤ v → v * 2 ^ h < 2 ^ (H + 1) → tot v = ∑ p ∈ Ico (v * 2 ^ h) ((v + 1) * 2 ^ h), tot p := by
  induction h with
  | zero => intro v _ _; simp
  | succ h ih =>
    intro v hv hvH
    have e : v * 2 ^ (h + 1) = 2 * v * 2 ^ h := by rw [pow_succ]; ring
    have h1 := Nat.two_pow_pos h
    have hN : 2 ^ (H + 1) = 2 * 2 ^ H := pow_succ' ..
    have hv2 : v < 2 ^ H := by nlinarith
    have h3 : (2 * v + 1) * 2 ^ h < 2 ^ (H + 1) := by
      rw [e] at hvH
      have hle : h ≤ H := by
        by_contra hc
        have : 2 ^ (H + 1) ≤ 2 ^ h := Nat.pow_le_pow_right (by omega) (by omega)
        nlinarith
      have e2 : 2 ^ (H + 1) = 2 * 2 ^ (H - h) * 2 ^ h := by rw [mul_assoc, ← pow_add, ← pow_succ']; congr 1; omega
      rw [e2] at hvH ⊢
      have := lt_of_mul_lt_mul_right hvH (Nat.zero_le _)
      exact Nat.mul_lt_mul_of_pos_right (by omega) h1
    rw [ht v hv hv2, sum_split, ih (2 * v) (by omega) (by rwa [e] at hvH), ih (2 * v + 1) (by omega) h3]

/-- The root of a tree of right values is the total length of the leaves under a node with an interval. -/
theorem len_node {H : Nat} {tot cnt len : Nat → Int}
    (ht : ∀ v, 1 ≤ v → v < 2 ^ H → tot v = tot (2 * v) + tot (2 * v + 1))
    (hg : Good (2 ^ H) tot (fun _ => False) cnt len) (h : Nat) (hh : h ≤ H) :
    ∀ v, 2 ^ (H - h) ≤ v → v < 2 ^ (H - h + 1) →
      len v = ∑ p ∈ Ico (v * 2 ^ h) ((v + 1) * 2 ^ h), if ∃ i ≤ h, 0 < cnt (p / 2 ^ i) then tot p else 0 := by
  classical
  induction h with
  | zero =>
    intro v h1 h2
    simp only [Nat.sub_zero] at h1 h2
    have := hg v (le_trans Nat.one_le_two_pow h1) (by rwa [pow_succ'] at h2) id
    rw [this]; unfold val
    simp [h1]
  | succ h ih =>
    intro v h1 h2
    have e0 : H - h = H - (h + 1) + 1 := by omega
    have e1 : 2 ^ (H - h) = 2 * 2 ^ (H - (h + 1)) := by rw [e0, pow_succ']
    have e2 : 2 ^ (H - h + 1) = 2 * 2 ^ (H - (h + 1) + 1) := by rw [e0, pow_succ']
    have ih := ih (by omega)
    have hv1 : 1 ≤ v := le_trans Nat.one_le_two_pow h1
    have hvN : v < 2 ^ H := lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by omega) (by omega))
    have hdiv : ∀ p ∈ Ico (v * 2 ^ (h + 1)) ((v + 1) * 2 ^ (h + 1)), p / 2 ^ (h + 1) = v := fun p hp => by
      rw [mem_Ico] at hp
      exact Nat.div_eq_of_lt_le hp.1 hp.2
    rw [hg v hv1 (by omega) id]
    unfold val
    split
    · rename_i hc
      rw [tot_eq ht (h + 1) v hv1 ?_]
      · refine sum_congr rfl fun p hp => ?_
        rw [ite_eq_left ⟨h + 1, le_refl _, by rwa [hdiv p hp]⟩]
      · calc v * 2 ^ (h + 1) < 2 ^ (H - (h + 1) + 1) * 2 ^ (h + 1) := Nat.mul_lt_mul_of_pos_right h2 (Nat.two_pow_pos _)
          _ = 2 ^ (H + 1) := by rw [← pow_add]; congr 1; omega
    · rename_i hc
      rw [ite_eq_right (by omega), ih (2 * v) (by omega) (by omega), ih (2 * v + 1) (by omega) (by omega), ← sum_split]
      refine sum_congr rfl fun p hp => ?_
      have : (∃ i ≤ h, 0 < cnt (p / 2 ^ i)) ↔ ∃ i ≤ h + 1, 0 < cnt (p / 2 ^ i) := by
        constructor
        · rintro ⟨i, hi, h⟩; exact ⟨i, by omega, h⟩
        · rintro ⟨i, hi, h'⟩
          rcases Nat.lt_or_ge h i with c | c
          · have : i = h + 1 := by omega
            subst this
            rw [hdiv p hp] at h'
            exact absurd h' hc
          · exact ⟨i, c, h'⟩
      simp only [this]

/-- The total length of the intervals between consecutive coordinates is the number of the integers in them. -/
theorem length_eq {m : Nat} {y : Nat → Int} (hy : ∀ a b, a ≤ b → b < m → y a ≤ y b) (n : Nat) (A : Nat → Prop)
    (l r : Nat → Nat) (hlr : ∀ i < n, r i < m) (hle : ∀ i < n, l i ≤ r i) [DecidablePred A] :
    (∑ k ∈ range (m - 1), if ∃ i < n, A i ∧ l i ≤ k ∧ k < r i then y (k + 1) - y k else 0) =
      (((range n).filter A).biUnion fun i => Ico (y (l i)) (y (r i))).card := by
  classical
  rw [← sum_filter]
  have hd : (((range n).filter A).biUnion fun i => Ico (y (l i)) (y (r i))) =
      ((range (m - 1)).filter fun k => ∃ i < n, A i ∧ l i ≤ k ∧ k < r i).biUnion fun k => Ico (y k) (y (k + 1)) := by
    ext Y
    simp only [mem_biUnion, mem_filter, mem_range, mem_Ico]
    constructor
    · rintro ⟨i, ⟨hi, hA⟩, h1, h2⟩
      have key : ∀ d, l i ≤ d → Y < y d → ∃ k, l i ≤ k ∧ k < d ∧ y k ≤ Y ∧ Y < y (k + 1) := by
        intro d hd
        induction d, hd using Nat.le_induction with
        | base => intro h; omega
        | succ d hd ih =>
          intro h
          by_cases c : Y < y d
          · obtain ⟨k, a, b, c⟩ := ih c
            exact ⟨k, a, by omega, c⟩
          · exact ⟨d, hd, by omega, by omega, h⟩
      obtain ⟨k, a, b, c⟩ := key (r i) (hle i hi) h2
      have := hlr i hi
      exact ⟨k, ⟨by omega, i, hi, hA, a, b⟩, c⟩
    · rintro ⟨k, ⟨hk, i, hi, hA, a, b⟩, c1, c2⟩
      have := hlr i hi
      exact ⟨i, ⟨hi, hA⟩, le_trans (hy _ _ a (by omega)) c1, lt_of_lt_of_le c2 (hy _ _ b this)⟩
  rw [hd, card_biUnion]
  · rw [Nat.cast_sum]
    refine sum_congr rfl fun k hk => ?_
    simp only [mem_filter, mem_range] at hk
    have := hy k (k + 1) (by omega) (by omega)
    rw [Int.card_Ico]; omega
  · intro a ha b hb hab
    simp only [coe_filter, Set.mem_ofPred_eq, mem_range] at ha hb
    rw [Function.onFun, Finset.disjoint_left]
    intro Y h1 h2
    rw [mem_Ico] at h1 h2
    rcases Nat.lt_or_ge a b with c | c
    · have := hy (a + 1) b (by omega) (by omega); omega
    · have := hy (b + 1) a (by omega) (by omega); omega

/-- The unit cells of the rectangles. -/
def cells (n : Nat) (x1 y1 x2 y2 : Nat → Int) : Finset (Int × Int) :=
  (range n).biUnion fun i => Ico (x1 i) (x2 i) ×ˢ Ico (y1 i) (y2 i)

/-- One step of the sweep. -/
theorem area_step {n : Nat} {x1 y1 x2 y2 : Nat → Int} {b b' : Int} (hb : b ≤ b') (A : Nat → Prop) [DecidablePred A]
    (hA : ∀ X, b ≤ X → X < b' → ∀ i < n, (A i ↔ x1 i ≤ X ∧ X < x2 i)) :
    ((((cells n x1 y1 x2 y2).filter fun p => p.1 < b').card : Nat) : Int) =
      ((cells n x1 y1 x2 y2).filter fun p => p.1 < b).card +
        (b' - b) * (((range n).filter A).biUnion fun i => Ico (y1 i) (y2 i)).card := by
  classical
  have e : ((cells n x1 y1 x2 y2).filter fun p => p.1 < b') =
      ((cells n x1 y1 x2 y2).filter fun p => p.1 < b) ∪
        Ico b b' ×ˢ (((range n).filter A).biUnion fun i => Ico (y1 i) (y2 i)) := by
    ext ⟨X, Y⟩
    simp only [cells, mem_filter, mem_biUnion, mem_range, mem_union, mem_product, mem_Ico]
    constructor
    · rintro ⟨⟨i, hi, h1, h2⟩, h3⟩
      by_cases c : X < b
      · exact Or.inl ⟨⟨i, hi, h1, h2⟩, c⟩
      · exact Or.inr ⟨⟨by omega, h3⟩, i, ⟨hi, (hA X (by omega) h3 i hi).mpr h1⟩, h2⟩
    · rintro (⟨h, h1⟩ | ⟨⟨h1, h2⟩, i, ⟨hi, h3⟩, h4⟩)
      · exact ⟨h, by omega⟩
      · exact ⟨⟨i, hi, (hA X h1 h2 i hi).mp h3, h4⟩, h2⟩
  rw [e, card_union_of_disjoint, card_product, Int.card_Ico]
  · push_cast
    rw [Int.toNat_of_nonneg (by omega)]
  · rw [Finset.disjoint_left]
    rintro ⟨X, Y⟩ h1 h2
    simp only [mem_filter, mem_product, mem_Ico] at h1 h2
    omega

end Proofs.Math.Rect
