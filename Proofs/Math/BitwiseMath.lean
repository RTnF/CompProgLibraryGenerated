import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring

open Finset

namespace Proofs.BitwiseMath

variable {R : Type} [CommRing R]

/-- Bit `i` of `S` is active for a pass in direction `up` (subset: `up = false`, the bit is set). -/
def act (up : Bool) (i S : Nat) : Bool := S.testBit i != up

/-- One pass of the subset (`up = false`) or superset (`up = true`) transform with coefficient `c`. -/
def passG (up : Bool) (c : R) (i : Nat) (f : Nat → R) (S : Nat) : R :=
  if act up i S then f S + c * f (S ^^^ 2 ^ i) else f S

/-- One pass of the Walsh–Hadamard transform. -/
def passW (i : Nat) (f : Nat → R) (S : Nat) : R :=
  if S.testBit i then f (S ^^^ 2 ^ i) - f S else f S + f (S ^^^ 2 ^ i)

/-- The passes for bits `0 .. m - 1`. -/
def iter (P : Nat → (Nat → R) → Nat → R) : Nat → (Nat → R) → Nat → R
  | 0, f => f
  | m + 1, f => P m (iter P m f)

theorem testBit_xor_pow (S i j : Nat) : (S ^^^ 2 ^ i).testBit j = (S.testBit j != decide (i = j)) := by
  rw [Nat.testBit_xor, Nat.testBit_two_pow]

theorem xor_pow_xor_pow (S i : Nat) : S ^^^ 2 ^ i ^^^ 2 ^ i = S := by
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

theorem xor_pow_comm (S i j : Nat) : S ^^^ 2 ^ i ^^^ 2 ^ j = S ^^^ 2 ^ j ^^^ 2 ^ i := by
  rw [Nat.xor_assoc, Nat.xor_comm (2 ^ i), ← Nat.xor_assoc]

theorem xor_pow_lt {S i k : Nat} (hS : S < 2 ^ k) (hi : i < k) : S ^^^ 2 ^ i < 2 ^ k :=
  Nat.xor_lt_two_pow hS (Nat.pow_lt_pow_right (by norm_num) hi)

/-! Passes on different bits commute; each pass is undone by its inverse. -/

theorem passG_comm (up up' : Bool) (c d : R) {i j : Nat} (hij : i ≠ j) (f : Nat → R) :
    passG up c i (passG up' d j f) = passG up' d j (passG up c i f) := by
  funext S
  have h1 : act up' j (S ^^^ 2 ^ i) = act up' j S := by simp [act, testBit_xor_pow, hij]
  have h2 : act up i (S ^^^ 2 ^ j) = act up i S := by simp [act, testBit_xor_pow, Ne.symm hij]
  unfold passG
  rw [h1, h2, xor_pow_comm S j i]
  split_ifs <;> ring

theorem passW_comm {i j : Nat} (hij : i ≠ j) (f : Nat → R) : passW i (passW j f) = passW j (passW i f) := by
  funext S
  have h1 : (S ^^^ 2 ^ i).testBit j = S.testBit j := by simp [testBit_xor_pow, hij]
  have h2 : (S ^^^ 2 ^ j).testBit i = S.testBit i := by simp [testBit_xor_pow, Ne.symm hij]
  unfold passW
  rw [h1, h2, xor_pow_comm S j i]
  split_ifs <;> ring

theorem passG_inv (up : Bool) (i : Nat) (f : Nat → R) : passG up (-1) i (passG up 1 i f) = f := by
  funext S
  have h : act up i (S ^^^ 2 ^ i) = !act up i S := by
    simp only [act, testBit_xor_pow, decide_true]; cases S.testBit i <;> cases up <;> rfl
  unfold passG
  rw [h, xor_pow_xor_pow]
  cases act up i S <;> simp

theorem passW_twice (i : Nat) (f : Nat → R) : passW i (passW i f) = fun S => 2 * f S := by
  funext S
  have h : (S ^^^ 2 ^ i).testBit i = !S.testBit i := by simp [testBit_xor_pow]
  unfold passW
  rw [h, xor_pow_xor_pow]
  cases S.testBit i <;> simp <;> ring

theorem passW_smul (i : Nat) (a : R) (f : Nat → R) : passW i (fun S => a * f S) = fun S => a * passW i f S := by
  funext S; unfold passW; split_ifs <;> ring

theorem iter_comm (P : Nat → (Nat → R) → Nat → R) (Q : (Nat → R) → Nat → R) (m : Nat)
    (hc : ∀ i < m, ∀ f, P i (Q f) = Q (P i f)) (f : Nat → R) : iter P m (Q f) = Q (iter P m f) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [iter]
    rw [ih (fun i hi g => hc i (by omega) g), hc m (by omega)]

theorem iter_passG_inv (up : Bool) (m : Nat) (f : Nat → R) :
    iter (passG up (-1)) m (iter (passG up 1) m f) = f := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih =>
    show passG up (-1) m (iter (passG up (-1)) m (passG up 1 m (iter (passG up 1) m f))) = f
    rw [iter_comm _ (passG up 1 m) m (fun i hi g => passG_comm up up (-1) 1 (by omega) g), ih, passG_inv]

theorem iter_passW_twice (m : Nat) (f : Nat → R) :
    iter passW m (iter passW m f) = fun S => 2 ^ m * f S := by
  induction m generalizing f with
  | zero => funext S; simp [iter]
  | succ m ih =>
    show passW m (iter passW m (passW m (iter passW m f))) = _
    rw [iter_comm _ (passW m) m (fun i hi g => passW_comm (by omega) g), ih,
      passW_smul m (2 ^ m) f, passW_smul m (2 ^ m) (passW m f), passW_twice]
    funext S; ring


/-! Closed forms after the passes for bits `0 .. i - 1`. -/

/-- `T` may differ from `S` below bit `i` only where `S` is active. -/
def legal (up : Bool) (i S T : Nat) : Prop := ∀ j < i, T.testBit j ≠ S.testBit j → act up j S = true

instance (up : Bool) (i S T : Nat) : Decidable (legal up i S T) := by unfold legal; infer_instance

/-- The number of bits below `i` where `S` and `T` differ. -/
def dcount (i S T : Nat) : Nat := ((range i).filter (fun j => T.testBit j ≠ S.testBit j)).card

theorem shr_eq_iff (S T i : Nat) : T >>> i = S >>> i ↔ ∀ j, i ≤ j → T.testBit j = S.testBit j := by
  constructor
  · intro h j hj
    have := congrArg (fun x => x.testBit (j - i)) h
    simp only [Nat.testBit_shiftRight] at this
    rwa [Nat.add_sub_cancel' hj] at this
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    simp only [Nat.testBit_shiftRight]
    exact h (i + j) (by omega)

/-- `T` and `S` agree at bit `i` and above. -/
def agr (i S T : Nat) : Prop := ∀ j, i ≤ j → T.testBit j = S.testBit j

instance (i S T : Nat) : Decidable (agr i S T) := decidable_of_iff _ (shr_eq_iff S T i)

/-- The subset / superset transform with coefficient `c` after the passes for bits below `i`. -/
def G (up : Bool) (c : R) (N i : Nat) (f : Nat → R) (S : Nat) : R :=
  ∑ T ∈ range N, if legal up i S T ∧ agr i S T then c ^ dcount i S T * f T else 0

theorem dcount_succ (i S T : Nat) :
    dcount (i + 1) S T = dcount i S T + if T.testBit i ≠ S.testBit i then 1 else 0 := by
  unfold dcount
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rfl

theorem dcount_congr {i S S' : Nat} (T : Nat) (h : ∀ j < i, S'.testBit j = S.testBit j) :
    dcount i S' T = dcount i S T := by
  unfold dcount
  congr 1
  exact Finset.filter_congr fun j hj => by rw [h j (mem_range.1 hj)]

/-- The summand of `G`. -/
def gterm (up : Bool) (c : R) (i : Nat) (f : Nat → R) (S T : Nat) : R :=
  if legal up i S T ∧ agr i S T then c ^ dcount i S T * f T else 0

theorem gterm_step (up : Bool) (c : R) (i : Nat) (f : Nat → R) (S T : Nat) :
    gterm up c (i + 1) f S T =
      if act up i S then gterm up c i f S T + c * gterm up c i f (S ^^^ 2 ^ i) T else gterm up c i f S T := by
  have hb : ∀ j, j ≠ i → (S ^^^ 2 ^ i).testBit j = S.testBit j := fun j hj => by
    simp [testBit_xor_pow, Ne.symm hj]
  have hbi : (S ^^^ 2 ^ i).testBit i = !S.testBit i := by simp [testBit_xor_pow]
  have hact : ∀ j, j ≠ i → act up j (S ^^^ 2 ^ i) = act up j S := fun j hj => by simp [act, hb j hj]
  unfold gterm
  simp only [dcount_succ]
  by_cases hA : act up i S = true
  · rw [if_pos hA]
    by_cases hT : T.testBit i = S.testBit i
    · -- T agrees with S at bit i
      have e1 : (legal up (i + 1) S T ∧ agr (i + 1) S T) ↔
          (legal up i S T ∧ agr i S T) := by
        unfold agr
        constructor
        · rintro ⟨l, a⟩
          exact ⟨fun j hj => l j (by omega), fun j hj => by
            rcases Nat.eq_or_lt_of_le hj with e | e
            · subst e; exact hT
            · exact a j e⟩
        · rintro ⟨l, a⟩
          exact ⟨fun j hj hne => by
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with e | e
            · exact l j e hne
            · subst e; exact absurd hT hne, fun j hj => a j (by omega)⟩
      have e2 : ¬ (legal up i (S ^^^ 2 ^ i) T ∧ agr i (S ^^^ 2 ^ i) T) := by
        unfold agr
        rintro ⟨-, a⟩
        have := a i (le_refl _)
        rw [hbi, hT] at this
        cases S.testBit i <;> simp at this
      rw [if_congr e1 rfl rfl, if_neg e2]
      simp only [hT, ne_eq, not_true_eq_false, if_false, add_zero, mul_zero]
    · -- T differs from S at bit i
      have hT' : T.testBit i = (S ^^^ 2 ^ i).testBit i := by
        rw [hbi]; cases h1 : T.testBit i <;> cases h2 : S.testBit i <;> simp_all
      have e1 : ¬ (legal up i S T ∧ agr i S T) := fun ⟨_, a⟩ => hT (a i (le_refl _))
      have e2 : (legal up (i + 1) S T ∧ agr (i + 1) S T) ↔
          (legal up i (S ^^^ 2 ^ i) T ∧ agr i (S ^^^ 2 ^ i) T) := by
        unfold agr
        constructor
        · rintro ⟨l, a⟩
          refine ⟨fun j hj hne => ?_, fun j hj => ?_⟩
          · rw [hact j (by omega)]; rw [hb j (by omega)] at hne; exact l j (by omega) hne
          · rcases Nat.eq_or_lt_of_le hj with e | e
            · subst e; exact hT'
            · rw [hb j (by omega)]; exact a j e
        · rintro ⟨l, a⟩
          refine ⟨fun j hj hne => ?_, fun j hj => ?_⟩
          · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with e | e
            · have := l j e (by rwa [hb j (by omega)])
              rwa [hact j (by omega)] at this
            · subst e; exact hA
          · rw [← hb j (by omega)]; exact a j (by omega)
      have hd : dcount i S T = dcount i (S ^^^ 2 ^ i) T := (dcount_congr T fun j hj => hb j (by omega)).symm
      rw [if_neg e1, zero_add, if_congr e2 rfl rfl, if_pos hT, hd]
      split_ifs <;> ring
  · rw [if_neg hA]
    have e1 : (legal up (i + 1) S T ∧ agr (i + 1) S T) ↔
        (legal up i S T ∧ agr i S T) := by
      unfold agr
      constructor
      · rintro ⟨l, a⟩
        have hT : T.testBit i = S.testBit i := by
          by_contra hne; exact hA (l i (by omega) hne)
        exact ⟨fun j hj => l j (by omega), fun j hj => by
          rcases Nat.eq_or_lt_of_le hj with e | e
          · subst e; exact hT
          · exact a j e⟩
      · rintro ⟨l, a⟩
        exact ⟨fun j hj hne => by
          rcases Nat.lt_succ_iff_lt_or_eq.1 hj with e | e
          · exact l j e hne
          · subst e; exact absurd (a j (le_refl _)) hne, fun j hj => a j (by omega)⟩
    rw [if_congr e1 rfl rfl]
    split_ifs with h h'
    all_goals first | rfl | simp | exact absurd (h.2 i (le_refl _)) h'

theorem G_step (up : Bool) (c : R) (N i : Nat) (f : Nat → R) (S : Nat) :
    G up c N (i + 1) f S = passG up c i (G up c N i f) S := by
  unfold G passG
  simp only [← gterm.eq_def] at *
  simp only [gterm_step]
  split_ifs
  · rw [Finset.sum_add_distrib, Finset.mul_sum]
  · rfl


theorem G_zero (up : Bool) (c : R) {N : Nat} (f : Nat → R) {S : Nat} (hS : S < N) : G up c N 0 f S = f S := by
  unfold G
  rw [Finset.sum_eq_single S]
  · have : legal up 0 S S ∧ agr 0 S S := ⟨fun j hj => absurd hj (by omega), fun j _ => rfl⟩
    rw [if_pos this]; simp [dcount]
  · intro T _ hT
    rw [if_neg]
    rintro ⟨-, a⟩
    exact hT (Nat.eq_of_testBit_eq fun j => a j (Nat.zero_le _))
  · intro h; exact absurd (mem_range.2 hS) h

theorem passG_congr (up : Bool) (c : R) {k i : Nat} (hi : i < k) {f g : Nat → R}
    (h : ∀ U < 2 ^ k, f U = g U) {S : Nat} (hS : S < 2 ^ k) : passG up c i f S = passG up c i g S := by
  unfold passG; rw [h S hS, h _ (xor_pow_lt hS hi)]

theorem G_eq_iter (up : Bool) (c : R) {k : Nat} (f : Nat → R) {i : Nat} (hi : i ≤ k) {S : Nat}
    (hS : S < 2 ^ k) : G up c (2 ^ k) i f S = iter (passG up c) i f S := by
  induction i generalizing S with
  | zero => exact G_zero up c f hS
  | succ i ih =>
    rw [G_step]; simp only [iter]
    exact passG_congr up c (by omega) (fun U hU => ih (by omega) hU) hS

theorem agr_of_lt {k S T : Nat} (hS : S < 2 ^ k) (hT : T < 2 ^ k) : agr k S T := fun j hj => by
  rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hT (Nat.pow_le_pow_right (by norm_num) hj)),
    Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hS (Nat.pow_le_pow_right (by norm_num) hj))]

theorem G_full (up : Bool) (c : R) {k : Nat} (f : Nat → R) {S : Nat} (hS : S < 2 ^ k) :
    G up c (2 ^ k) k f S = ∑ T ∈ range (2 ^ k), if legal up k S T then c ^ dcount k S T * f T else 0 :=
  Finset.sum_congr rfl fun T hT => by
    rw [if_congr (and_iff_left (agr_of_lt hS (mem_range.1 hT))) rfl rfl]

theorem legal_sub_iff {k S T : Nat} (hS : S < 2 ^ k) (hT : T < 2 ^ k) : legal false k S T ↔ T &&& S = T := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.testBit_land]
    by_cases hj : j < k
    · by_cases e : T.testBit j = S.testBit j
      · rw [e]; simp
      · have := h j hj e; simp only [act] at this
        cases h1 : S.testBit j <;> simp_all
    · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hT (Nat.pow_le_pow_right (by norm_num) (by omega)))]; simp
  · intro h j _ hne
    have := congrArg (fun x => x.testBit j) h
    simp only [Nat.testBit_land] at this
    simp only [act]
    cases h1 : T.testBit j <;> cases h2 : S.testBit j <;> simp_all

theorem legal_sup_iff {k S T : Nat} (hS : S < 2 ^ k) (hT : T < 2 ^ k) : legal true k S T ↔ S &&& T = S := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.testBit_land]
    by_cases hj : j < k
    · by_cases e : T.testBit j = S.testBit j
      · rw [e]; simp
      · have := h j hj e; simp only [act] at this
        cases h1 : S.testBit j <;> simp_all
    · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hS (Nat.pow_le_pow_right (by norm_num) (by omega)))]; simp
  · intro h j _ hne
    have := congrArg (fun x => x.testBit j) h
    simp only [Nat.testBit_land] at this
    simp only [act]
    cases h1 : T.testBit j <;> cases h2 : S.testBit j <;> simp_all


/-! The Walsh–Hadamard transform. -/

/-- The number of bits below `i` set in both `S` and `T`. -/
def acount (i S T : Nat) : Nat := ((range i).filter (fun j => S.testBit j && T.testBit j)).card

/-- The summand of the Walsh–Hadamard transform after the passes for bits below `i`. -/
def hterm (i : Nat) (f : Nat → R) (S T : Nat) : R := if agr i S T then (-1) ^ acount i S T * f T else 0

/-- The Walsh–Hadamard transform after the passes for bits below `i`. -/
def H (N i : Nat) (f : Nat → R) (S : Nat) : R := ∑ T ∈ range N, hterm i f S T

theorem acount_succ (i S T : Nat) :
    acount (i + 1) S T = acount i S T + if (S.testBit i && T.testBit i) = true then 1 else 0 := by
  unfold acount
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rfl

theorem acount_flip (i S T : Nat) : acount i (S ^^^ 2 ^ i) T = acount i S T := by
  unfold acount
  congr 1
  exact Finset.filter_congr fun j hj => by
    have : j ≠ i := by have := mem_range.1 hj; omega
    simp [testBit_xor_pow, Ne.symm this]

theorem agr_succ_same {i S T : Nat} (h : T.testBit i = S.testBit i) : agr (i + 1) S T ↔ agr i S T := by
  unfold agr
  constructor
  · intro a j hj
    rcases Nat.eq_or_lt_of_le hj with e | e
    · subst e; exact h
    · exact a j e
  · intro a j hj; exact a j (by omega)

theorem agr_succ_flip {i S T : Nat} (h : T.testBit i ≠ S.testBit i) : agr (i + 1) S T ↔ agr i (S ^^^ 2 ^ i) T := by
  unfold agr
  constructor
  · intro a j hj
    rcases Nat.eq_or_lt_of_le hj with e | e
    · subst e; rw [testBit_xor_pow]; cases h1 : T.testBit i <;> cases h2 : S.testBit i <;> simp_all
    · rw [testBit_xor_pow]; simp [a j e, show i ≠ j by omega]
  · intro a j hj
    have := a j (by omega)
    rw [testBit_xor_pow] at this; simpa [show i ≠ j by omega] using this

theorem agr_fail {i S T : Nat} (h : T.testBit i ≠ S.testBit i) : ¬ agr i S T := fun a => h (a i (le_refl _))

theorem hterm_step (i : Nat) (f : Nat → R) (S T : Nat) :
    hterm (i + 1) f S T = if S.testBit i then hterm i f (S ^^^ 2 ^ i) T - hterm i f S T
      else hterm i f S T + hterm i f (S ^^^ 2 ^ i) T := by
  have hbi : (S ^^^ 2 ^ i).testBit i = !S.testBit i := by simp [testBit_xor_pow]
  unfold hterm
  rw [acount_succ, acount_flip]
  by_cases hT : T.testBit i = S.testBit i
  · have hf : T.testBit i ≠ (S ^^^ 2 ^ i).testBit i := by rw [hbi, hT]; cases S.testBit i <;> simp
    rw [if_congr (agr_succ_same hT) rfl rfl, if_neg (agr_fail hf)]
    cases hs : S.testBit i
    · simp [hT, hs]
    · simp only [hT, hs, Bool.and_self, if_true, if_false, pow_succ]
      split_ifs <;> ring
  · have hf : T.testBit i = (S ^^^ 2 ^ i).testBit i := by
      rw [hbi]; cases h1 : T.testBit i <;> cases h2 : S.testBit i <;> simp_all
    rw [if_congr (agr_succ_flip hT) rfl rfl, if_neg (agr_fail hT)]
    have : (S.testBit i && T.testBit i) = false := by
      cases h1 : T.testBit i <;> cases h2 : S.testBit i <;> simp_all
    rw [this]
    cases S.testBit i <;> simp

theorem H_step (N i : Nat) (f : Nat → R) (S : Nat) : H N (i + 1) f S = passW i (H N i f) S := by
  unfold H passW
  simp only [hterm_step]
  split_ifs
  · rw [Finset.sum_sub_distrib]
  · rw [Finset.sum_add_distrib]

theorem H_zero {N : Nat} (f : Nat → R) {S : Nat} (hS : S < N) : H N 0 f S = f S := by
  unfold H hterm
  rw [Finset.sum_eq_single S]
  · rw [if_pos (show agr 0 S S from fun j _ => rfl)]; simp [acount]
  · intro T _ hT
    rw [if_neg]
    intro a
    exact hT (Nat.eq_of_testBit_eq fun j => a j (Nat.zero_le _))
  · intro h; exact absurd (mem_range.2 hS) h

theorem passW_congr {k i : Nat} (hi : i < k) {f g : Nat → R}
    (h : ∀ U < 2 ^ k, f U = g U) {S : Nat} (hS : S < 2 ^ k) : passW i f S = passW i g S := by
  unfold passW; rw [h S hS, h _ (xor_pow_lt hS hi)]

theorem H_eq_iter {k : Nat} (f : Nat → R) {i : Nat} (hi : i ≤ k) {S : Nat} (hS : S < 2 ^ k) :
    H (2 ^ k) i f S = iter passW i f S := by
  induction i generalizing S with
  | zero => exact H_zero f hS
  | succ i ih =>
    rw [H_step]; simp only [iter]
    exact passW_congr (by omega) (fun U hU => ih (by omega) hU) hS

theorem H_full {k : Nat} (f : Nat → R) {S : Nat} (hS : S < 2 ^ k) :
    H (2 ^ k) k f S = ∑ T ∈ range (2 ^ k), (-1) ^ acount k S T * f T :=
  Finset.sum_congr rfl fun T hT => by
    unfold hterm; rw [if_pos (agr_of_lt hS (mem_range.1 hT))]


/-! Convolutions. -/

/-- `conv op f g T = sum of f U * g V over U, V < N with op U V = T`. -/
def conv (N : Nat) (op : Nat → Nat → Nat) (f g : Nat → R) (T : Nat) : R :=
  ∑ U ∈ range N, ∑ V ∈ range N, if op U V = T then f U * g V else 0

/-- A transform with a multiplicative kernel turns the convolution into the pointwise product. -/
theorem transform_conv (N : Nat) (w : Nat → R) (op : Nat → Nat → Nat)
    (hop : ∀ U V, U < N → V < N → op U V < N) (hw : ∀ U V, U < N → V < N → w (op U V) = w U * w V)
    (f g : Nat → R) :
    ∑ T ∈ range N, w T * conv N op f g T = (∑ U ∈ range N, w U * f U) * ∑ V ∈ range N, w V * g V := by
  rw [Finset.sum_mul_sum]
  unfold conv
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun U hU => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun V hV => ?_
  rw [Finset.sum_eq_single (op U V)]
  · rw [if_pos rfl, hw U V (mem_range.1 hU) (mem_range.1 hV)]; ring
  · intro T _ hT; rw [if_neg (Ne.symm hT), mul_zero]
  · intro h; exact absurd (mem_range.2 (hop U V (mem_range.1 hU) (mem_range.1 hV))) h

theorem iter_congr {k : Nat} (P : Nat → (Nat → R) → Nat → R)
    (hP : ∀ i < k, ∀ f g : Nat → R, (∀ U < 2 ^ k, f U = g U) → ∀ S < 2 ^ k, P i f S = P i g S)
    {f g : Nat → R} (h : ∀ U < 2 ^ k, f U = g U) {i : Nat} (hi : i ≤ k) : ∀ S < 2 ^ k, iter P i f S = iter P i g S := by
  induction i with
  | zero => exact h
  | succ i ih => exact hP i (by omega) _ _ (ih (by omega))

theorem lt_of_testBit {k U : Nat} (h : ∀ j, k ≤ j → U.testBit j = false) : U < 2 ^ k := by
  by_contra hc
  have h1 : 2 ^ k ≤ U := by omega
  have hU0 : U ≠ 0 := by have := Nat.two_pow_pos k; omega
  have := Nat.testBit_log2 hU0
  rw [h _ (Nat.le_log2 hU0 |>.2 h1)] at this
  exact absurd this (by simp)

theorem testBit_high {k U j : Nat} (hU : U < 2 ^ k) (hj : k ≤ j) : U.testBit j = false :=
  Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hU (Nat.pow_le_pow_right (by norm_num) hj))

theorem or_lt {k U V : Nat} (hU : U < 2 ^ k) (hV : V < 2 ^ k) : U ||| V < 2 ^ k :=
  lt_of_testBit fun j hj => by rw [Nat.testBit_or, testBit_high hU hj, testBit_high hV hj]; rfl

theorem and_lt {k U V : Nat} (hU : U < 2 ^ k) : U &&& V < 2 ^ k :=
  lt_of_testBit fun j hj => by rw [Nat.testBit_land, testBit_high hU hj]; rfl

theorem xor_lt {k U V : Nat} (hU : U < 2 ^ k) (hV : V < 2 ^ k) : U ^^^ V < 2 ^ k :=
  lt_of_testBit fun j hj => by rw [Nat.testBit_xor, testBit_high hU hj, testBit_high hV hj]; rfl

theorem sub_or (S U V : Nat) : ((U ||| V) &&& S = U ||| V) ↔ (U &&& S = U ∧ V &&& S = V) := by
  constructor
  · intro h
    have hb := fun j => congrArg (fun x => x.testBit j) h
    simp only [Nat.testBit_land, Nat.testBit_or] at hb
    refine ⟨Nat.eq_of_testBit_eq fun j => ?_, Nat.eq_of_testBit_eq fun j => ?_⟩ <;>
    · have := hb j; rw [Nat.testBit_land]
      cases h1 : U.testBit j <;> cases h2 : V.testBit j <;> cases h3 : S.testBit j <;> simp_all
  · rintro ⟨h1, h2⟩
    apply Nat.eq_of_testBit_eq; intro j
    have a := congrArg (fun x => x.testBit j) h1
    have b := congrArg (fun x => x.testBit j) h2
    simp only [Nat.testBit_land, Nat.testBit_or] at a b ⊢
    cases e1 : U.testBit j <;> cases e2 : V.testBit j <;> cases e3 : S.testBit j <;> simp_all

theorem sup_and (S U V : Nat) : (S &&& (U &&& V) = S) ↔ (S &&& U = S ∧ S &&& V = S) := by
  constructor
  · intro h
    have hb := fun j => congrArg (fun x => x.testBit j) h
    simp only [Nat.testBit_land] at hb
    refine ⟨Nat.eq_of_testBit_eq fun j => ?_, Nat.eq_of_testBit_eq fun j => ?_⟩ <;>
    · have := hb j; rw [Nat.testBit_land]
      cases h1 : U.testBit j <;> cases h2 : V.testBit j <;> cases h3 : S.testBit j <;> simp_all
  · rintro ⟨h1, h2⟩
    apply Nat.eq_of_testBit_eq; intro j
    have a := congrArg (fun x => x.testBit j) h1
    have b := congrArg (fun x => x.testBit j) h2
    simp only [Nat.testBit_land] at a b ⊢
    cases e1 : U.testBit j <;> cases e2 : V.testBit j <;> cases e3 : S.testBit j <;> simp_all

theorem neg_one_pow_acount_xor (k S U V : Nat) :
    ((-1 : R) ^ acount k S (U ^^^ V)) = (-1) ^ acount k S U * (-1) ^ acount k S V := by
  induction k with
  | zero => simp [acount]
  | succ k ih =>
    rw [acount_succ, acount_succ, acount_succ, pow_add, pow_add, pow_add, ih, Nat.testBit_xor]
    cases S.testBit k <;> cases U.testBit k <;> cases V.testBit k <;> simp


/-! The transforms in closed form, and the convolutions they compute. -/

/-- Subset sums with coefficient `c` per removed bit. -/
def subSum (k : Nat) (c : R) (f : Nat → R) (S : Nat) : R :=
  ∑ T ∈ range (2 ^ k), if T &&& S = T then c ^ dcount k S T * f T else 0

/-- Superset sums with coefficient `c` per added bit. -/
def supSum (k : Nat) (c : R) (f : Nat → R) (S : Nat) : R :=
  ∑ T ∈ range (2 ^ k), if S &&& T = S then c ^ dcount k S T * f T else 0

/-- The Walsh–Hadamard transform. -/
def wht (k : Nat) (f : Nat → R) (S : Nat) : R := ∑ T ∈ range (2 ^ k), (-1) ^ acount k S T * f T

theorem G_sub (c : R) {k : Nat} (f : Nat → R) {S : Nat} (hS : S < 2 ^ k) :
    G false c (2 ^ k) k f S = subSum k c f S := by
  rw [G_full false c f hS]
  exact Finset.sum_congr rfl fun T hT => by rw [if_congr (legal_sub_iff hS (mem_range.1 hT)) rfl rfl]

theorem G_sup (c : R) {k : Nat} (f : Nat → R) {S : Nat} (hS : S < 2 ^ k) :
    G true c (2 ^ k) k f S = supSum k c f S := by
  rw [G_full true c f hS]
  exact Finset.sum_congr rfl fun T hT => by rw [if_congr (legal_sup_iff hS (mem_range.1 hT)) rfl rfl]

theorem H_wht {k : Nat} (f : Nat → R) {S : Nat} (hS : S < 2 ^ k) : H (2 ^ k) k f S = wht k f S :=
  H_full f hS

theorem subSum_one (k : Nat) (f : Nat → R) (S : Nat) :
    subSum k 1 f S = ∑ T ∈ range (2 ^ k), (if T &&& S = T then (1 : R) else 0) * f T :=
  Finset.sum_congr rfl fun T _ => by split_ifs <;> simp

theorem supSum_one (k : Nat) (f : Nat → R) (S : Nat) :
    supSum k 1 f S = ∑ T ∈ range (2 ^ k), (if S &&& T = S then (1 : R) else 0) * f T :=
  Finset.sum_congr rfl fun T _ => by split_ifs <;> simp

theorem subSum_conv {k : Nat} (f g : Nat → R) (S : Nat) :
    subSum k 1 (conv (2 ^ k) (· ||| ·) f g) S = subSum k 1 f S * subSum k 1 g S := by
  rw [subSum_one, subSum_one, subSum_one]
  refine transform_conv _ _ _ (fun U V hU hV => or_lt hU hV) (fun U V _ _ => ?_) f g
  simp only [sub_or]
  split_ifs <;> simp_all

theorem supSum_conv {k : Nat} (f g : Nat → R) (S : Nat) :
    supSum k 1 (conv (2 ^ k) (· &&& ·) f g) S = supSum k 1 f S * supSum k 1 g S := by
  rw [supSum_one, supSum_one, supSum_one]
  refine transform_conv _ _ _ (fun U V hU _ => and_lt hU) (fun U V _ _ => ?_) f g
  simp only [sup_and]
  split_ifs <;> simp_all

theorem wht_conv {k : Nat} (f g : Nat → R) (S : Nat) :
    wht k (conv (2 ^ k) (· ^^^ ·) f g) S = wht k f S * wht k g S :=
  transform_conv _ _ _ (fun U V hU hV => xor_lt hU hV) (fun U V _ _ => neg_one_pow_acount_xor k S U V) f g

theorem passG_congr' (up : Bool) (c : R) {k : Nat} :
    ∀ i < k, ∀ f g : Nat → R, (∀ U < 2 ^ k, f U = g U) → ∀ S < 2 ^ k, passG up c i f S = passG up c i g S :=
  fun _ hi _ _ h _ hS => passG_congr up c hi h hS

theorem passW_congr' {k : Nat} :
    ∀ i < k, ∀ f g : Nat → R, (∀ U < 2 ^ k, f U = g U) → ∀ S < 2 ^ k, passW i f S = passW i g S :=
  fun _ hi _ _ h _ hS => passW_congr hi h hS

/-- Subset sums with coefficient `-1` invert subset sums. -/
theorem subSum_inv {k : Nat} {f p : Nat → R} (hp : ∀ U < 2 ^ k, p U = subSum k 1 f U) {S : Nat} (hS : S < 2 ^ k) :
    subSum k (-1) p S = f S := by
  rw [← G_sub _ _ hS, G_eq_iter _ _ _ (le_refl k) hS,
    iter_congr _ (passG_congr' false (-1)) (g := iter (passG false 1) k f)
      (fun U hU => by rw [hp U hU, ← G_sub _ _ hU, G_eq_iter _ _ _ (le_refl k) hU]) (le_refl k) S hS,
    iter_passG_inv]

theorem supSum_inv {k : Nat} {f p : Nat → R} (hp : ∀ U < 2 ^ k, p U = supSum k 1 f U) {S : Nat} (hS : S < 2 ^ k) :
    supSum k (-1) p S = f S := by
  rw [← G_sup _ _ hS, G_eq_iter _ _ _ (le_refl k) hS,
    iter_congr _ (passG_congr' true (-1)) (g := iter (passG true 1) k f)
      (fun U hU => by rw [hp U hU, ← G_sup _ _ hU, G_eq_iter _ _ _ (le_refl k) hU]) (le_refl k) S hS,
    iter_passG_inv]

/-- The Walsh–Hadamard transform applied twice multiplies by `2^k`. -/
theorem wht_twice {k : Nat} {f p : Nat → R} (hp : ∀ U < 2 ^ k, p U = wht k f U) {S : Nat} (hS : S < 2 ^ k) :
    wht k p S = 2 ^ k * f S := by
  rw [← H_wht _ hS, H_eq_iter _ (le_refl k) hS,
    iter_congr _ passW_congr' (g := iter passW k f)
      (fun U hU => by rw [hp U hU, ← H_wht _ hU, H_eq_iter _ (le_refl k) hU]) (le_refl k) S hS,
    iter_passW_twice]

end Proofs.BitwiseMath
