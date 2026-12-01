import Proofs.Cpp.Gen.GeometryPolygon
import Proofs.Cpp.Lib.Basic
import Proofs.Cpp.Geometry.Line
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # `area`, `in_polygon` (library/geometry/polygon.hpp)

`area(s)` is minus half the sum of `(y_{i+1} + y_i)(x_{i+1} - x_i)` around the polygon (indices mod `n`), converted
to `T`: for exact rationals the shoelace formula `½ Σ cross(s_i, s_{i+1})` (positive for counter-clockwise
vertices), for `long long` that value truncated toward zero. `in_polygon(p, poly)` is the parity of the even-odd
crossing count with the vertical ray down from `p` (the edges' x ranges shifted left by `EPS`). Both take `O(n)`
ticks. -/

open Std.Do Proofs.Cpp Proofs.Cpp.Gen Proofs.Cpp.GeometryVector Proofs.Cpp.GeometryLine

namespace Proofs.Cpp.GeometryPolygon

variable {T : Type}

/-- The next index around a polygon of `n` vertices. -/
def nxt (n i : Nat) : Nat := if i = n - 1 then 0 else i + 1

/-- The `i`-th term `(y_{i+1} + y_i)(x_{i+1} - x_i)`, in `long double`. -/
def areaTerm [Inhabited T] [Add T] [Sub T] [Mul T] [Cpp.ToReal T] (s : Array (cp.Vec2 T)) (i : Nat) : Rat :=
  Cpp.ToReal.toReal ((s[nxt s.size i]!.y + s[i]!.y) * (s[nxt s.size i]!.x - s[i]!.x))

def areaSum [Inhabited T] [Add T] [Sub T] [Mul T] [Cpp.ToReal T] (s : Array (cp.Vec2 T)) : Rat :=
  ∑ i ∈ Finset.range s.size, areaTerm s i

theorem area_spec [Inhabited T] [Add T] [Sub T] [Mul T] [Cpp.FromReal T] [Cpp.ToReal T] (s : Array (cp.Vec2 T))
    (t : Nat) :
    ⦃fun k => ⌜k = t⌝⦄ cp.area s
    ⦃⇓ r k => ⌜r = (Cpp.FromReal.fromReal (-(areaSum s) / 2) : T) ∧ k = t + 1 + s.size⌝⦄ := by
  mvcgen [cp.area]
  case inv1 =>
    exact ⇓⟨xs, ret⟩ k => ⌜ret = ∑ i ∈ Finset.range xs.prefix.length, areaTerm s i ∧ k = t + 1 + xs.prefix.length⌝
  case vc1.step =>
    rename_i _ _ _ _ pref cur _ hs b k hinv _ _
    obtain ⟨hb, hk⟩ := hinv
    dsimp only at hb hk ⊢
    have hc := range_cursor hs
    have hp := range_prefix_length hs
    simp +zetaDelta only [Cpp.size, sub_zero, zero_add, Int.toNat_natCast] at hc hp ⊢
    subst hc
    simp only [List.length_append, List.length_singleton]
    refine ⟨?_, by omega⟩
    rw [Finset.sum_range_succ, ← hb]
    congr 1
    unfold areaTerm nxt
    simp only [Cpp.get_eq, Int.toNat_natCast]
    by_cases h1 : pref.length = s.size - 1
    · rw [if_pos (by simp; omega), if_pos h1]; rfl
    · rw [if_neg (by simp; omega), if_neg h1]
      simp only [show ((pref.length : Int) + 1).toNat = pref.length + 1 by omega]
  case vc2.pre => rename_i h _ _; exact ⟨by simp +zetaDelta, by simp; omega⟩
  case vc3.post.success =>
    rename_i _ _ _ _ r k hinv
    obtain ⟨hr, hk⟩ := hinv
    dsimp only at hr hk
    simp +zetaDelta only [Cpp.size, range_length, sub_zero, Int.toNat_natCast] at hr hk
    rw [hr]
    exact ⟨by unfold areaSum; norm_num, hk⟩
  all_goals trivial

/-- Summing a function of the next index around the polygon is summing it (a rotation of the indices). -/
theorem sum_nxt (n : Nat) (f : Nat → Rat) : ∑ i ∈ Finset.range n, f (nxt n i) = ∑ i ∈ Finset.range n, f i := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Finset.sum_range_succ, Finset.sum_range_succ' (fun i => f i)]
    have e : ∀ i ∈ Finset.range m, f (nxt (m + 1) i) = f (i + 1) := by
      intro i hi
      have := Finset.mem_range.1 hi
      unfold nxt; rw [if_neg (by omega)]
    rw [Finset.sum_congr rfl e]
    unfold nxt; rw [if_pos (by omega)]

/-- For exact rationals `area` is the shoelace formula `½ Σ cross(s_i, s_{i+1})`. -/
theorem shoelace (s : Array (cp.Vec2 Rat)) :
    -(areaSum s) / 2 = (∑ i ∈ Finset.range s.size,
      (s[i]!.x * s[nxt s.size i]!.y - s[nxt s.size i]!.x * s[i]!.y)) / 2 := by
  unfold areaSum areaTerm
  show -(∑ i ∈ Finset.range s.size, ((s[nxt s.size i]!.y + s[i]!.y) * (s[nxt s.size i]!.x - s[i]!.x))) / 2 = _
  have h1 := sum_nxt s.size (fun i => s[i]!.y * s[i]!.x)
  have e : ∀ i ∈ Finset.range s.size,
      (s[nxt s.size i]!.y + s[i]!.y) * (s[nxt s.size i]!.x - s[i]!.x) =
        (s[nxt s.size i]!.y * s[nxt s.size i]!.x - s[i]!.y * s[i]!.x)
          - (s[i]!.x * s[nxt s.size i]!.y - s[nxt s.size i]!.x * s[i]!.y) := by
    intro i _; ring
  rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, Finset.sum_sub_distrib, h1]
  ring

/-- Edge `i → i+1` crosses the vertical ray down from `p` (the even-odd rule; x ranges shifted left by `EPS`). -/
def crosses (p : cp.Vec2 Rat) (poly : Array (cp.Vec2 Rat)) (i : Nat) : Prop :=
  let a := poly[i]!
  let b := poly[nxt poly.size i]!
  signVal (a.x - b.x) ≠ 0 ∧
    ((a.x - cp.EPS < p.x ∧ p.x < b.x - cp.EPS) ∨ (b.x - cp.EPS < p.x ∧ p.x < a.x - cp.EPS)) ∧
    lineY ⟨a, b⟩ p.x < p.y

instance (p : cp.Vec2 Rat) (poly : Array (cp.Vec2 Rat)) (i : Nat) : Decidable (crosses p poly i) := by
  unfold crosses; infer_instance

def crossCount (p : cp.Vec2 Rat) (poly : Array (cp.Vec2 Rat)) (m : Nat) : Nat :=
  ((Finset.range m).filter (fun i => crosses p poly i)).card

theorem crossCount_succ (p : cp.Vec2 Rat) (poly : Array (cp.Vec2 Rat)) (m : Nat) :
    crossCount p poly (m + 1) = crossCount p poly m + (if crosses p poly m then 1 else 0) := by
  unfold crossCount
  rw [Finset.range_add_one, Finset.filter_insert]
  split
  · rw [Finset.card_insert_of_notMem (by simp)]
  · simp

theorem get_next {α : Type} [Inhabited α] (v : Array α) (L : Nat) (hL : L < v.size) :
    Cpp.get v (if decide ((L : Int) + 1 = (v.size : Int)) = true then 0 else (L : Int) + 1) = v[nxt v.size L]! := by
  unfold nxt
  by_cases h : L = v.size - 1
  · rw [if_pos (by simp; omega), if_pos h]; rfl
  · rw [if_neg (by simp; omega), if_neg h, Cpp.get_eq]
    simp only [show ((L : Int) + 1).toNat = L + 1 by omega]

theorem idx_next {α : Type} (v : Array α) (L : Nat) (hL : L < v.size) :
    (if (L : Int) + 1 = Cpp.size v then (0 : Int) else (L : Int) + 1).toNat = nxt v.size L := by
  unfold nxt Cpp.size
  by_cases h : L = v.size - 1
  · rw [if_pos (by omega), if_pos h]; rfl
  · rw [if_neg (by omega), if_neg h]; omega

theorem toReal_rat (x : Rat) : Cpp.ToReal.toReal x = x := rfl

theorem in_polygon_spec (p : cp.Vec2 Rat) (poly : Array (cp.Vec2 Rat)) (t : Nat) :
    ⦃fun k => ⌜k = t⌝⦄ cp.in_polygon p poly
    ⦃⇓ r k => ⌜r = decide (crossCount p poly poly.size % 2 = 1) ∧ k ≤ t + 1 + 12 * poly.size⌝⦄ := by
  mvcgen [cp.in_polygon, sign_spec, GeometryLine.init_spec, find_point_spec]
  case inv1 =>
    exact ⇓⟨xs, cnt⟩ k => ⌜cnt = (crossCount p poly xs.prefix.length : Int) ∧ k ≤ t + 1 + 12 * xs.prefix.length⌝
  case vc1.step.post.success.isTrue =>
    rename_i _ _ pref cur _ hs b k hinv _ r hr0 k1 hr
    obtain ⟨hb, hk⟩ := hinv
    dsimp only at hb hk ⊢
    have hc := range_cursor hs
    have hp := range_prefix_length hs
    simp +zetaDelta only [Cpp.size, sub_zero, zero_add, Int.toNat_natCast] at hc hp ⊢
    subst hc
    obtain ⟨rfl, rfl⟩ := hr
    simp +zetaDelta only [decide_eq_true_eq, Cpp.get_eq, Int.toNat_natCast, idx_next poly _ hp] at hr0 ⊢
    simp only [List.length_append, List.length_singleton, crossCount_succ]
    refine ⟨?_, by omega⟩
    rw [if_neg (fun h => h.1 hr0)]; simpa using hb
  case vc2.hpq =>
    rename_i _ _ pref cur _ hs b k hinv _ r hr0 _ hrange k1 hr
    have hc := range_cursor hs
    have hp := range_prefix_length hs
    simp +zetaDelta only [Cpp.size, sub_zero, zero_add, Int.toNat_natCast] at hc hp
    subst hc
    obtain ⟨rfl, _⟩ := hr
    simp +zetaDelta only [decide_eq_true_eq, Cpp.get_eq, Int.toNat_natCast, idx_next poly _ hp, toReal_rat,
      Bool.and_eq_true, Bool.or_eq_true, decide_eq_false_iff_not, Bool.not_eq_true] at *
    unfold eqVal; simp [hr0]
  case vc3.hv =>
    rename_i _ _ pref cur _ hs b k hinv _ r hr0 _ hrange k1 hr ln k2 hln
    have hc := range_cursor hs
    have hp := range_prefix_length hs
    simp +zetaDelta only [Cpp.size, sub_zero, zero_add, Int.toNat_natCast] at hc hp
    subst hc
    obtain ⟨rfl, _⟩ := hr
    obtain ⟨rfl, _⟩ := hln
    simp +zetaDelta only [decide_eq_true_eq, Cpp.get_eq, Int.toNat_natCast, idx_next poly _ hp, toReal_rat,
      Bool.and_eq_true, Bool.or_eq_true, decide_eq_false_iff_not, Bool.not_eq_true] at *
    exact hr0
  case vc4.step.post.success.isFalse.isTrue.post.success.post.success.isTrue =>
    rename_i _ _ pref cur _ hs b k hinv _ r hr0 _ hrange k1 hr ln k2 hln y k3 hy hlt _
    obtain ⟨hb, hk⟩ := hinv
    dsimp only at hb hk ⊢
    have hc := range_cursor hs
    have hp := range_prefix_length hs
    simp +zetaDelta only [Cpp.size, sub_zero, zero_add, Int.toNat_natCast] at hc hp ⊢
    subst hc
    obtain ⟨rfl, hk1⟩ := hr
    obtain ⟨rfl, hk2⟩ := hln
    obtain ⟨rfl, hk3⟩ := hy
    simp +zetaDelta only [decide_eq_true_eq, Cpp.get_eq, Int.toNat_natCast, idx_next poly _ hp, toReal_rat,
      Bool.and_eq_true, Bool.or_eq_true, decide_eq_false_iff_not, Bool.not_eq_true] at *
    simp only [List.length_append, List.length_singleton, crossCount_succ]
    refine ⟨?_, by omega⟩
    have hr' : (poly[pref.length]!.x - cp.EPS < p.x ∧ p.x < poly[nxt poly.size pref.length]!.x - cp.EPS) ∨
        (poly[nxt poly.size pref.length]!.x - cp.EPS < p.x ∧ p.x < poly[pref.length]!.x - cp.EPS) := by
      rcases hrange with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨of_decide_eq_true h1, h2⟩
      · exact Or.inr ⟨h1, of_decide_eq_true h2⟩
    rw [if_pos ⟨hr0, hr', hlt⟩, hb]; push_cast; ring
  case vc5.step.post.success.isFalse.isTrue.post.success.post.success.isFalse =>
    rename_i _ _ pref cur _ hs b k hinv _ r hr0 _ hrange k1 hr ln k2 hln y k3 hy hlt
    obtain ⟨hb, hk⟩ := hinv
    dsimp only at hb hk ⊢
    have hc := range_cursor hs
    have hp := range_prefix_length hs
    simp +zetaDelta only [Cpp.size, sub_zero, zero_add, Int.toNat_natCast] at hc hp ⊢
    subst hc
    obtain ⟨rfl, hk1⟩ := hr
    obtain ⟨rfl, hk2⟩ := hln
    obtain ⟨rfl, hk3⟩ := hy
    simp +zetaDelta only [decide_eq_true_eq, Cpp.get_eq, Int.toNat_natCast, idx_next poly _ hp, toReal_rat,
      Bool.and_eq_true, Bool.or_eq_true, decide_eq_false_iff_not, Bool.not_eq_true] at *
    simp only [List.length_append, List.length_singleton, crossCount_succ]
    refine ⟨?_, by omega⟩
    rw [if_neg (fun h => hlt h.2.2), hb]; simp
  case vc7.step.post.success.isFalse.isFalse.isFalse =>
    rename_i _ _ pref cur _ hs b k hinv _ r hr0 _ hrange k1 hr _
    obtain ⟨hb, hk⟩ := hinv
    dsimp only at hb hk ⊢
    have hc := range_cursor hs
    have hp := range_prefix_length hs
    simp +zetaDelta only [Cpp.size, sub_zero, zero_add, Int.toNat_natCast] at hc hp ⊢
    subst hc
    obtain ⟨rfl, hk1⟩ := hr
    simp +zetaDelta only [decide_eq_true_eq, Cpp.get_eq, Int.toNat_natCast, idx_next poly _ hp, toReal_rat,
      Bool.and_eq_true, Bool.or_eq_true, decide_eq_false_iff_not, Bool.not_eq_true] at *
    simp only [List.length_append, List.length_singleton, crossCount_succ]
    refine ⟨?_, by omega⟩
    rw [if_neg (fun h => hrange (by
      rcases h.2.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨decide_eq_true h1, h2⟩
      · exact Or.inr ⟨h1, decide_eq_true h2⟩)), hb]; simp
  case vc8.pre => simp [crossCount]; omega
  case vc9.post.success =>
    rename_i _ _ r k hinv
    obtain ⟨hr, hk⟩ := hinv
    dsimp only at hr hk
    simp +zetaDelta only [Cpp.size, range_length, sub_zero, Int.toNat_natCast] at hr hk
    refine ⟨?_, hk⟩
    rw [hr]
    have : Cpp.land ((crossCount p poly poly.size : Nat) : Int) 1 = ((crossCount p poly poly.size % 2 : Nat) : Int) := by
      simp [Cpp.land]
    rw [this]
    have h2 := Nat.mod_lt (crossCount p poly poly.size) (show 0 < 2 by norm_num)
    by_cases h : crossCount p poly poly.size % 2 = 1 <;> simp [h] <;> omega
  all_goals trivial

/-! ## Every `T` (for integers the slope uses C++'s truncating division) -/

/-- Edge `i → i+1` crosses the vertical ray down from `p` (the even-odd rule; x ranges shifted left by `EPS`). -/
def crossesT [Inhabited T] [Add T] [Sub T] [Mul T] [Div T] [LT T] [Cpp.ToReal T] (p : cp.Vec2 T)
    (poly : Array (cp.Vec2 T)) (i : Nat) : Prop :=
  let a := poly[i]!
  let b := poly[nxt poly.size i]!
  signVal (a.x - b.x) ≠ 0 ∧
    ((Cpp.ToReal.toReal a.x - cp.EPS < Cpp.ToReal.toReal p.x ∧ Cpp.ToReal.toReal p.x < Cpp.ToReal.toReal b.x - cp.EPS) ∨
      (Cpp.ToReal.toReal b.x - cp.EPS < Cpp.ToReal.toReal p.x ∧ Cpp.ToReal.toReal p.x < Cpp.ToReal.toReal a.x - cp.EPS)) ∧
    lineYT ⟨a, b⟩ p.x < p.y

instance [Inhabited T] [Add T] [Sub T] [Mul T] [Div T] [LT T] [DecidableLT T] [Cpp.ToReal T] (p : cp.Vec2 T)
    (poly : Array (cp.Vec2 T)) (i : Nat) : Decidable (crossesT p poly i) := by
  unfold crossesT; infer_instance

def crossCountT [Inhabited T] [Add T] [Sub T] [Mul T] [Div T] [LT T] [DecidableLT T] [Cpp.ToReal T]
    (p : cp.Vec2 T) (poly : Array (cp.Vec2 T)) (m : Nat) : Nat :=
  ((Finset.range m).filter (fun i => crossesT p poly i)).card

theorem crossCountT_succ [Inhabited T] [Add T] [Sub T] [Mul T] [Div T] [LT T] [DecidableLT T] [Cpp.ToReal T]
    (p : cp.Vec2 T) (poly : Array (cp.Vec2 T)) (m : Nat) :
    crossCountT p poly (m + 1) = crossCountT p poly m + (if crossesT p poly m then 1 else 0) := by
  unfold crossCountT
  rw [Finset.range_add_one, Finset.filter_insert]
  split
  · rw [Finset.card_insert_of_notMem (by simp)]
  · simp

theorem in_polygon_specT [Inhabited T] [Add T] [Sub T] [Mul T] [Div T] [LT T] [DecidableLT T] [Cpp.ToReal T]
    (p : cp.Vec2 T) (poly : Array (cp.Vec2 T)) (t : Nat) :
    ⦃fun k => ⌜k = t⌝⦄ cp.in_polygon p poly
    ⦃⇓ r k => ⌜r = decide (crossCountT p poly poly.size % 2 = 1) ∧ k ≤ t + 1 + 12 * poly.size⌝⦄ := by
  mvcgen [cp.in_polygon, sign_spec, GeometryLine.init_spec, find_point_specT]
  case inv1 =>
    exact ⇓⟨xs, cnt⟩ k => ⌜cnt = (crossCountT p poly xs.prefix.length : Int) ∧ k ≤ t + 1 + 12 * xs.prefix.length⌝
  case vc1.step.post.success.isTrue =>
    rename_i _ _ pref cur _ hs b k hinv _ r hr0 k1 hr
    obtain ⟨hb, hk⟩ := hinv
    dsimp only at hb hk ⊢
    have hc := range_cursor hs
    have hp := range_prefix_length hs
    simp +zetaDelta only [Cpp.size, sub_zero, zero_add, Int.toNat_natCast] at hc hp ⊢
    subst hc
    obtain ⟨rfl, rfl⟩ := hr
    simp +zetaDelta only [decide_eq_true_eq, Cpp.get_eq, Int.toNat_natCast, idx_next poly _ hp] at hr0 ⊢
    simp only [List.length_append, List.length_singleton, crossCountT_succ]
    refine ⟨?_, by omega⟩
    rw [if_neg (fun h => h.1 hr0)]; simpa using hb
  case vc2.hpq =>
    rename_i _ _ pref cur _ hs b k hinv _ r hr0 _ hrange k1 hr
    have hc := range_cursor hs
    have hp := range_prefix_length hs
    simp +zetaDelta only [Cpp.size, sub_zero, zero_add, Int.toNat_natCast] at hc hp
    subst hc
    obtain ⟨rfl, _⟩ := hr
    simp +zetaDelta only [decide_eq_true_eq, Cpp.get_eq, Int.toNat_natCast, idx_next poly _ hp,
      Bool.and_eq_true, Bool.or_eq_true, decide_eq_false_iff_not, Bool.not_eq_true] at *
    unfold eqVal; simp [hr0]
  case vc3.hv =>
    rename_i _ _ pref cur _ hs b k hinv _ r hr0 _ hrange k1 hr ln k2 hln
    have hc := range_cursor hs
    have hp := range_prefix_length hs
    simp +zetaDelta only [Cpp.size, sub_zero, zero_add, Int.toNat_natCast] at hc hp
    subst hc
    obtain ⟨rfl, _⟩ := hr
    obtain ⟨rfl, _⟩ := hln
    simp +zetaDelta only [decide_eq_true_eq, Cpp.get_eq, Int.toNat_natCast, idx_next poly _ hp,
      Bool.and_eq_true, Bool.or_eq_true, decide_eq_false_iff_not, Bool.not_eq_true] at *
    exact hr0
  case vc4.step.post.success.isFalse.isTrue.post.success.post.success.isTrue =>
    rename_i _ _ pref cur _ hs b k hinv _ r hr0 _ hrange k1 hr ln k2 hln y k3 hy hlt _
    obtain ⟨hb, hk⟩ := hinv
    dsimp only at hb hk ⊢
    have hc := range_cursor hs
    have hp := range_prefix_length hs
    simp +zetaDelta only [Cpp.size, sub_zero, zero_add, Int.toNat_natCast] at hc hp ⊢
    subst hc
    obtain ⟨rfl, hk1⟩ := hr
    obtain ⟨rfl, hk2⟩ := hln
    obtain ⟨rfl, hk3⟩ := hy
    simp +zetaDelta only [decide_eq_true_eq, Cpp.get_eq, Int.toNat_natCast, idx_next poly _ hp,
      Bool.and_eq_true, Bool.or_eq_true, decide_eq_false_iff_not, Bool.not_eq_true] at *
    simp only [List.length_append, List.length_singleton, crossCountT_succ]
    refine ⟨?_, by omega⟩
    have hr' : (Cpp.ToReal.toReal poly[pref.length]!.x - cp.EPS < Cpp.ToReal.toReal p.x ∧
          Cpp.ToReal.toReal p.x < Cpp.ToReal.toReal poly[nxt poly.size pref.length]!.x - cp.EPS) ∨
        (Cpp.ToReal.toReal poly[nxt poly.size pref.length]!.x - cp.EPS < Cpp.ToReal.toReal p.x ∧
          Cpp.ToReal.toReal p.x < Cpp.ToReal.toReal poly[pref.length]!.x - cp.EPS) := by
      rcases hrange with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨of_decide_eq_true h1, h2⟩
      · exact Or.inr ⟨h1, of_decide_eq_true h2⟩
    rw [if_pos ⟨hr0, hr', hlt⟩, hb]; push_cast; ring
  case vc5.step.post.success.isFalse.isTrue.post.success.post.success.isFalse =>
    rename_i _ _ pref cur _ hs b k hinv _ r hr0 _ hrange k1 hr ln k2 hln y k3 hy hlt
    obtain ⟨hb, hk⟩ := hinv
    dsimp only at hb hk ⊢
    have hc := range_cursor hs
    have hp := range_prefix_length hs
    simp +zetaDelta only [Cpp.size, sub_zero, zero_add, Int.toNat_natCast] at hc hp ⊢
    subst hc
    obtain ⟨rfl, hk1⟩ := hr
    obtain ⟨rfl, hk2⟩ := hln
    obtain ⟨rfl, hk3⟩ := hy
    simp +zetaDelta only [decide_eq_true_eq, Cpp.get_eq, Int.toNat_natCast, idx_next poly _ hp,
      Bool.and_eq_true, Bool.or_eq_true, decide_eq_false_iff_not, Bool.not_eq_true] at *
    simp only [List.length_append, List.length_singleton, crossCountT_succ]
    refine ⟨?_, by omega⟩
    rw [if_neg (fun h => hlt h.2.2), hb]; simp
  case vc7.step.post.success.isFalse.isFalse.isFalse =>
    rename_i _ _ pref cur _ hs b k hinv _ r hr0 _ hrange k1 hr _
    obtain ⟨hb, hk⟩ := hinv
    dsimp only at hb hk ⊢
    have hc := range_cursor hs
    have hp := range_prefix_length hs
    simp +zetaDelta only [Cpp.size, sub_zero, zero_add, Int.toNat_natCast] at hc hp ⊢
    subst hc
    obtain ⟨rfl, hk1⟩ := hr
    simp +zetaDelta only [decide_eq_true_eq, Cpp.get_eq, Int.toNat_natCast, idx_next poly _ hp,
      Bool.and_eq_true, Bool.or_eq_true, decide_eq_false_iff_not, Bool.not_eq_true] at *
    simp only [List.length_append, List.length_singleton, crossCountT_succ]
    refine ⟨?_, by omega⟩
    rw [if_neg (fun h => hrange (by
      rcases h.2.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨decide_eq_true h1, h2⟩
      · exact Or.inr ⟨h1, decide_eq_true h2⟩)), hb]; simp
  case vc8.pre => simp [crossCountT]; omega
  case vc9.post.success =>
    rename_i _ _ r k hinv
    obtain ⟨hr, hk⟩ := hinv
    dsimp only at hr hk
    simp +zetaDelta only [Cpp.size, range_length, sub_zero, Int.toNat_natCast] at hr hk
    refine ⟨?_, hk⟩
    rw [hr]
    have : Cpp.land ((crossCountT p poly poly.size : Nat) : Int) 1 = ((crossCountT p poly poly.size % 2 : Nat) : Int) := by
      simp [Cpp.land]
    rw [this]
    have h2 := Nat.mod_lt (crossCountT p poly poly.size) (show 0 < 2 by norm_num)
    by_cases h : crossCountT p poly poly.size % 2 = 1 <;> simp [h] <;> omega
  all_goals trivial

end Proofs.Cpp.GeometryPolygon
