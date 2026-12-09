import Mathlib.Data.List.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Wavelet matrix: stable partitions by one bit, the slices they map a range to, and the counts behind the range
queries. Values are integers in `[0, 2^B)`. -/

namespace Proofs.WaveletMath

/-- `slice S l r` is `S[l, r)`. -/
def slice (S : List Int) (l r : Nat) : List Int := (S.drop l).take (r - l)

/-- The number of elements among the first `i` that satisfy `q`. -/
def rank (q : Int → Bool) (S : List Int) (i : Nat) : Nat := (S.take i).countP q

theorem slice_length (S : List Int) (l r : Nat) (h : r ≤ S.length) : (slice S l r).length = r - l := by
  simp [slice]; omega

theorem take_split (S : List Int) {l r : Nat} (h : l ≤ r) : S.take r = S.take l ++ slice S l r := by
  unfold slice
  conv_lhs => rw [show r = l + (r - l) by omega, List.take_add]

theorem rank_le (q : Int → Bool) (S : List Int) {l r : Nat} (h : l ≤ r) : rank q S l ≤ rank q S r := by
  unfold rank; rw [take_split S h, List.countP_append]; omega

theorem rank_le_self (q : Int → Bool) (S : List Int) (i : Nat) : rank q S i ≤ i := by
  unfold rank
  have := List.countP_le_length (p := q) (l := S.take i)
  rw [List.length_take] at this; omega

theorem rank_le_count (q : Int → Bool) (S : List Int) (r : Nat) : rank q S r ≤ S.countP q := by
  unfold rank
  conv_rhs => rw [← List.take_append_drop r S]
  rw [List.countP_append]; omega

/-- The first `rank r` kept elements are the kept elements of the first `r`. -/
theorem take_filter (q : Int → Bool) (S : List Int) (r : Nat) :
    (S.filter q).take (rank q S r) = (S.take r).filter q := by
  have e : S.filter q = (S.take r).filter q ++ (S.drop r).filter q := by
    rw [← List.filter_append, List.take_append_drop]
  rw [e]
  unfold rank
  rw [List.countP_eq_length_filter]
  exact List.take_left' rfl

theorem slice_filter (q : Int → Bool) (S : List Int) {l r : Nat} (h : l ≤ r) :
    slice (S.filter q) (rank q S l) (rank q S r) = (slice S l r).filter q := by
  have e1 : slice (S.filter q) (rank q S l) (rank q S r) =
      ((S.filter q).take (rank q S r)).drop (rank q S l) := by
    unfold slice; rw [List.drop_take]
  rw [e1, take_filter, take_split S h, List.filter_append]
  unfold rank
  rw [List.countP_eq_length_filter, List.drop_left']
  rfl

theorem slice_append_left (F G : List Int) {a b : Nat} (h : b ≤ F.length) : slice (F ++ G) a b = slice F a b := by
  unfold slice
  rw [List.drop_append, List.take_append]
  have : List.take (b - a - (List.drop a F).length) (List.drop (a - F.length) G) = [] := by
    apply List.take_eq_nil_iff.mpr; left; simp; omega
  rw [this, List.append_nil]

theorem slice_append_right (F G : List Int) (a b : Nat) :
    slice (F ++ G) (F.length + a) (F.length + b) = slice G a b := by
  unfold slice
  rw [show F.length + b - (F.length + a) = b - a by omega, List.drop_append,
    List.drop_eq_nil_of_le (by omega), List.nil_append, show F.length + a - F.length = a by omega]

/-- The rank of the complement predicate. -/
theorem rank_not (q : Int → Bool) (S : List Int) (i : Nat) :
    rank (fun v => !q v) S i = (S.take i).length - rank q S i := by
  unfold rank
  have := List.length_eq_countP_add_countP q (l := S.take i)
  have e : (S.take i).countP (fun v => !q v) = (S.take i).countP (fun a => ¬ q a = true) := by
    apply List.countP_congr; intro x _; simp
  rw [e]; omega

/-- A stable partition by `q` maps `S[l, r)` to the slices of its kept and dropped elements. -/
theorem part_slices (q : Int → Bool) (S : List Int) {l r : Nat} (h1 : l ≤ r) (h2 : r ≤ S.length) :
    slice (S.filter q ++ S.filter (fun v => !q v)) (rank q S l) (rank q S r) = (slice S l r).filter q ∧
    slice (S.filter q ++ S.filter (fun v => !q v)) (S.countP q + (l - rank q S l)) (S.countP q + (r - rank q S r)) =
      (slice S l r).filter (fun v => !q v) := by
  constructor
  · rw [slice_append_left _ _ (by rw [← List.countP_eq_length_filter]; exact rank_le_count q S r)]
    exact slice_filter q S h1
  · have hl := rank_not q S l
    have hr := rank_not q S r
    rw [List.length_take, Nat.min_eq_left (by omega)] at hl
    rw [List.length_take, Nat.min_eq_left h2] at hr
    rw [List.countP_eq_length_filter, ← hl, ← hr, slice_append_right]
    exact slice_filter _ S h1

/-! Bits -/

/-- `v / 2^d`. -/
def sh (d : Nat) (v : Int) : Int := v / 2 ^ d

/-- Bit `d` of `v` is 0. -/
def z (d : Nat) (v : Int) : Bool := decide (v / 2 ^ d % 2 = 0)

theorem sh_succ (d : Nat) (v : Int) : sh (d + 1) v = sh d v / 2 := by
  unfold sh
  rw [Int.pow_succ, Int.ediv_ediv_of_nonneg (by positivity)]

theorem sh_zero (v : Int) : sh 0 v = v := by simp [sh]

theorem sh_top {B : Nat} {v : Int} (h0 : 0 ≤ v) (h1 : v < 2 ^ B) : sh B v = 0 :=
  Int.ediv_eq_zero_of_lt h0 h1

theorem z_iff (d : Nat) (v : Int) : z d v = true ↔ sh d v % 2 = 0 := by simp [z, sh]

/-- The stable partition of level `d`: elements whose bit `d` is 0 first. -/
def part (d : Nat) (S : List Int) : List Int := S.filter (z d) ++ S.filter (fun v => !z d v)

/-- The sequence after `k` levels `B - 1, …, B - k`. -/
def lv (B : Nat) (a : List Int) : Nat → List Int
  | 0 => a
  | k + 1 => part (B - 1 - k) (lv B a k)

theorem part_perm (d : Nat) (S : List Int) : (part d S).Perm S := by
  unfold part
  have := List.filter_append_perm (z d) S
  exact this

theorem lv_perm (B : Nat) (a : List Int) : ∀ k, (lv B a k).Perm a
  | 0 => List.Perm.refl a
  | k + 1 => (part_perm _ _).trans (lv_perm B a k)

theorem lv_length (B : Nat) (a : List Int) (k : Nat) : (lv B a k).length = a.length := (lv_perm B a k).length_eq

/-! Range filters -/

section
variable (d : Nat) (A : List Int)

/-- Within the elements whose top bits (above `d`) are `p`, those with bit `d` zero are the ones whose bits from `d`
up are `2p`. -/
theorem filter_zero (p : Int) :
    (A.filter (fun v => decide (sh (d + 1) v = p))).filter (z d) = A.filter (fun v => decide (sh d v = 2 * p)) := by
  rw [List.filter_filter]
  apply List.filter_congr
  intro v _
  have h := sh_succ d v
  simp only [z]
  rw [show v / 2 ^ d = sh d v from rfl, h]
  generalize sh d v = t
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem filter_one (p : Int) :
    (A.filter (fun v => decide (sh (d + 1) v = p))).filter (fun v => !z d v) =
      A.filter (fun v => decide (sh d v = 2 * p + 1)) := by
  rw [List.filter_filter]
  apply List.filter_congr
  intro v _
  have h := sh_succ d v
  simp only [z]
  rw [show v / 2 ^ d = sh d v from rfl, h]
  generalize sh d v = t
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  omega

/-- Counting the elements below `x` from the top bits down. -/
theorem countP_less_step (x : Int) :
    A.countP (fun v => decide (sh d v < sh d x)) =
      A.countP (fun v => decide (sh (d + 1) v < sh (d + 1) x)) +
        (if sh d x % 2 = 1 then A.countP (fun v => decide (sh d v = 2 * sh (d + 1) x)) else 0) := by
  have hx := sh_succ d x
  rw [hx]
  generalize sh d x = X
  induction A with
  | nil => simp
  | cons v A ih =>
    simp only [List.countP_cons]
    rw [ih]
    have h := sh_succ d v
    rw [h]
    generalize sh d v = t
    split_ifs <;> simp_all <;> omega
end

theorem countP_lt_even (d : Nat) (A : List Int) (P : Int) :
    A.countP (fun v => decide (sh d v < 2 * P)) = A.countP (fun v => decide (sh (d + 1) v < P)) := by
  apply List.countP_congr
  intro v _
  have h := sh_succ d v
  rw [h]
  generalize sh d v = t
  simp only [decide_eq_true_eq]
  omega

theorem countP_lt_odd (d : Nat) (A : List Int) (P : Int) :
    A.countP (fun v => decide (sh d v < 2 * P + 1)) =
      A.countP (fun v => decide (sh (d + 1) v < P)) + A.countP (fun v => decide (sh d v = 2 * P)) := by
  induction A with
  | nil => simp
  | cons v A ih =>
    simp only [List.countP_cons]
    rw [ih]
    have h := sh_succ d v
    rw [h]
    generalize sh d v = t
    split_ifs <;> simp_all <;> omega

/-- One level of a query: the slice of the elements whose bits above `d` are `P` splits into the slices of those
whose bits from `d` up are `2P` and `2P + 1`. -/
theorem level_step (d : Nat) (S A : List Int) (P : Int) (l r : Nat) (h1 : l ≤ r) (h2 : r ≤ S.length)
    (hs : slice S l r = A.filter (fun v => decide (sh (d + 1) v = P))) :
    rank (z d) S l ≤ rank (z d) S r ∧ rank (z d) S r ≤ S.countP (z d) ∧ S.countP (z d) ≤ S.length ∧
    S.countP (z d) + (r - rank (z d) S r) ≤ S.length ∧ l - rank (z d) S l ≤ r - rank (z d) S r ∧
    rank (z d) S r - rank (z d) S l = A.countP (fun v => decide (sh d v = 2 * P)) ∧
    slice (part d S) (rank (z d) S l) (rank (z d) S r) = A.filter (fun v => decide (sh d v = 2 * P)) ∧
    slice (part d S) (S.countP (z d) + (l - rank (z d) S l)) (S.countP (z d) + (r - rank (z d) S r)) =
      A.filter (fun v => decide (sh d v = 2 * P + 1)) := by
  obtain ⟨p1, p2⟩ := part_slices (z d) S h1 h2
  have hle := rank_le (z d) S h1
  have hc := rank_le_count (z d) S r
  have hcS : S.countP (z d) ≤ S.length := List.countP_le_length
  have hnl := rank_not (z d) S l
  have hnr := rank_not (z d) S r
  rw [List.length_take, Nat.min_eq_left (by omega)] at hnl
  rw [List.length_take, Nat.min_eq_left h2] at hnr
  have hnle := rank_le (fun v => !z d v) S h1
  have hnc := rank_le_count (fun v => !z d v) S r
  have htot := List.length_eq_countP_add_countP (z d) (l := S)
  have e : S.countP (fun v => !z d v) = S.countP (fun a => ¬ z d a = true) := by
    apply List.countP_congr; intro x _; simp
  have hdiff : rank (z d) S r - rank (z d) S l = (slice S l r).countP (z d) := by
    unfold rank; rw [take_split S h1, List.countP_append]; omega
  rw [hs] at p1 p2 hdiff
  rw [filter_zero] at p1
  rw [filter_one] at p2
  refine ⟨hle, hc, hcS, by omega, by omega, ?_, p1, p2⟩
  rw [hdiff, List.countP_eq_length_filter, filter_zero, List.countP_eq_length_filter]

theorem rank_succ (q : Int → Bool) (S : List Int) (i : Nat) (hi : i < S.length) :
    rank q S (i + 1) = rank q S i + (if q S[i] then 1 else 0) := by
  unfold rank
  rw [List.take_succ_eq_append_getElem hi, List.countP_append]
  simp [List.countP_cons]

theorem filter_take_succ (q : Int → Bool) (S : List Int) (i : Nat) (hi : i < S.length) :
    (S.take (i + 1)).filter q = (S.take i).filter q ++ (if q S[i] then [S[i]] else []) := by
  rw [List.take_succ_eq_append_getElem hi, List.filter_append]
  simp only [List.filter_cons, List.filter_nil]

theorem rank_eq_length (q : Int → Bool) (S : List Int) (i : Nat) : rank q S i = ((S.take i).filter q).length := by
  unfold rank; rw [List.countP_eq_length_filter]

theorem part_length (d : Nat) (S : List Int) : (part d S).length = S.length := (part_perm d S).length_eq

end Proofs.WaveletMath
