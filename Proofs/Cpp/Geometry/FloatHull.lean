import Proofs.Cpp.Geometry.Hull
import Proofs.Cpp.Geometry.Float

/-! # `convex_hull` on `long double` points with integer coordinates

When every coordinate is an integer of absolute value at most `2^30`, every `long double` operation of
`convex_hull` (differences, products, the cross product) is exact: the result is the convex hull (`HullOf`) of the
integer points, as for `long long`. -/

open Std.Do Proofs.Cpp Proofs.Cpp.Gen Proofs.Cpp.Vector Proofs.ConvexHull Proofs.Cpp.GeometryHullT
  Proofs.Cpp.GeometryHull Proofs.Cpp.GeometryFloat

namespace Proofs.Cpp.GeometryFloatHull

/-- A `long double` holding an integer of absolute value at most `2^30`. -/
def SmallInt (q : Rat) : Prop := q = ((⌊q⌋ : Int) : Rat) ∧ |⌊q⌋| ≤ 2 ^ 30

def VL (a : cp.Vec2 LD) : Prop := SmallInt a.x.v ∧ SmallInt a.y.v

/-- The integer point of a `long double` point with integer coordinates. -/
def toPL (a : cp.Vec2 LD) : P := (⌊a.x.v⌋, ⌊a.y.v⌋)

theorem sub_exact (x y : LD) (hx : SmallInt x.v) (hy : SmallInt y.v) :
    (x - y).v = ((⌊x.v⌋ - ⌊y.v⌋ : Int) : Rat) := by
  rw [LD.sub_v, hx.1, hy.1, Int.floor_intCast, Int.floor_intCast, ← Int.cast_sub, roundLD_int]
  have := hx.2; have := hy.2
  rw [abs_lt]; constructor <;> [skip; skip] <;> (rw [abs_le] at *; omega)

theorem mul_exact (a b : LD) (m n : Int) (ha : a.v = m) (hb : b.v = n) (hm : |m| ≤ 2 ^ 31) (hn : |n| ≤ 2 ^ 31) :
    (a * b).v = ((m * n : Int) : Rat) := by
  rw [LD.mul_v, ha, hb, ← Int.cast_mul, roundLD_int]
  rw [abs_mul]
  calc |m| * |n| ≤ 2 ^ 31 * 2 ^ 31 := mul_le_mul hm hn (abs_nonneg _) (by positivity)
    _ < 2 ^ 64 := by norm_num

theorem sub_exact' (a b : LD) (m n : Int) (ha : a.v = m) (hb : b.v = n) (hm : |m| ≤ 2 ^ 62) (hn : |n| ≤ 2 ^ 62) :
    (a - b).v = ((m - n : Int) : Rat) := by
  rw [LD.sub_v, ha, hb, ← Int.cast_sub, roundLD_int]
  rw [abs_lt]; rw [abs_le] at hm hn; constructor <;> omega

/-- On valid points the orientation test of `convex_hull` is the integer one. -/
theorem hpred_ld (strict : Bool) (A B X : cp.Vec2 LD) (hA : VL A) (hB : VL B) (hX : VL X) :
    decide (signVal ((A.x - B.x) * (X.y - A.y) - (A.y - B.y) * (X.x - A.x)) ≤ -1 + (if strict = true then 1 else 0)) =
      popCond strict (cr (sub (toPL A) (toPL B)) (sub (toPL X) (toPL A))) := by
  have b1 := hA.1.2; have b2 := hA.2.2; have b3 := hB.1.2; have b4 := hB.2.2; have b5 := hX.1.2; have b6 := hX.2.2
  have d1 := sub_exact A.x B.x hA.1 hB.1
  have d2 := sub_exact X.y A.y hX.2 hA.2
  have d3 := sub_exact A.y B.y hA.2 hB.2
  have d4 := sub_exact X.x A.x hX.1 hA.1
  have e1 := mul_exact _ _ _ _ d1 d2 (by rw [abs_le] at *; constructor <;> omega) (by rw [abs_le] at *; constructor <;> omega)
  have e2 := mul_exact _ _ _ _ d3 d4 (by rw [abs_le] at *; constructor <;> omega) (by rw [abs_le] at *; constructor <;> omega)
  have hb1 : |(⌊A.x.v⌋ - ⌊B.x.v⌋) * (⌊X.y.v⌋ - ⌊A.y.v⌋)| ≤ 2 ^ 62 := by
    rw [abs_mul]
    have u : |⌊A.x.v⌋ - ⌊B.x.v⌋| ≤ 2 ^ 31 := by rw [abs_le] at *; constructor <;> omega
    have v : |⌊X.y.v⌋ - ⌊A.y.v⌋| ≤ 2 ^ 31 := by rw [abs_le] at *; constructor <;> omega
    calc _ ≤ (2 : Int) ^ 31 * 2 ^ 31 := mul_le_mul u v (abs_nonneg _) (by positivity)
      _ = 2 ^ 62 := by norm_num
  have hb2 : |(⌊A.y.v⌋ - ⌊B.y.v⌋) * (⌊X.x.v⌋ - ⌊A.x.v⌋)| ≤ 2 ^ 62 := by
    rw [abs_mul]
    have u : |⌊A.y.v⌋ - ⌊B.y.v⌋| ≤ 2 ^ 31 := by rw [abs_le] at *; constructor <;> omega
    have v : |⌊X.x.v⌋ - ⌊A.x.v⌋| ≤ 2 ^ 31 := by rw [abs_le] at *; constructor <;> omega
    calc _ ≤ (2 : Int) ^ 31 * 2 ^ 31 := mul_le_mul u v (abs_nonneg _) (by positivity)
      _ = 2 ^ 62 := by norm_num
  have e3 := sub_exact' _ _ _ _ e1 e2 hb1 hb2
  rw [signVal_ld, e3, ← check_iff]
  congr 2

theorem runBool_compare_x_T {T : Type} [Sub T] [LT T] [DecidableLT T] [Cpp.ToReal T] (a b : cp.Vec2 T) :
    Cpp.runBool (cp.Vec2.compare_x a b) = xLt a b := by
  obtain ⟨r, c, hrun, hr, _⟩ := run_of_triple (compare_x_spec a b 0)
  unfold Cpp.runBool
  rw [hrun, hr]

def ofP (u : P) : cp.Vec2 Int := ⟨u.1, u.2⟩

theorem xLt_ld_int (a b : cp.Vec2 LD) (ha : VL a) (hb : VL b) : xLt a b = xLt (ofP (toPL a)) (ofP (toPL b)) := by
  unfold xLt
  rw [signVal_ld, sub_exact a.x b.x ha.1 hb.1]
  have hy : decide (a.y < b.y) = decide (⌊a.y.v⌋ < ⌊b.y.v⌋) := by
    apply decide_eq_decide.2
    rw [LD.lt_iff, ha.2.1, hb.2.1, Int.floor_intCast, Int.floor_intCast]; exact Int.cast_lt
  have hx : decide (a.x < b.x) = decide (⌊a.x.v⌋ < ⌊b.x.v⌋) := by
    apply decide_eq_decide.2
    rw [LD.lt_iff, ha.1.1, hb.1.1, Int.floor_intCast, Int.floor_intCast]; exact Int.cast_lt
  rw [hy, hx]
  simp only [ofP, toPL]
  congr 1

/-- The sorted valid points are in lexicographic order of their integer points. -/
theorem sorted_le_ld (p : Array (cp.Vec2 LD)) (hV : ∀ a ∈ p.toList, VL a) :
    List.Pairwise le ((sortedPts p).toList.map toPL) := by
  let s : P → P → Bool := fun u v => !Cpp.runBool (cp.Vec2.compare_x (ofP v) (ofP u))
  have hs : ∀ u v, s u v = true ↔ le u v := by
    intro u v
    have := le_toP (ofP u) (ofP v)
    simp only [s]
    simpa [toP, ofP] using this
  have hmap : (sortedPts p).toList.map toPL = (p.toList.map toPL).mergeSort s := by
    simp only [sortedPts, List.toList_toArray]
    apply List.map_mergeSort
    intro a ha b hb
    simp only [s]
    rw [runBool_compare_x_T, runBool_compare_x_T, xLt_ld_int b a (hV b hb) (hV a ha)]
  rw [hmap]
  have htot : ∀ u v, (s u v || s v u) = true := by
    intro u v
    rcases le_total' u v with h | h
    · rw [← hs] at h; simp [h]
    · rw [← hs] at h; simp [h]
  have htrans : ∀ u v w, s u v = true → s v w = true → s u w = true := by
    intro u v w h1 h2; rw [hs] at *; exact le_trans' _ _ _ h1 h2
  exact (List.pairwise_mergeSort htrans htot _).imp (fun {u v} h => (hs u v).1 h)

theorem sorted_perm_ld (p : Array (cp.Vec2 LD)) : ((sortedPts p).toList.map toPL).Perm (p.toList.map toPL) := by
  simp only [sortedPts, List.toList_toArray]
  exact (List.mergeSort_perm _ _).map toPL

/-- The generic execution theorem on valid `long double` points. -/
theorem convex_hull_ld_chain (p : Array (cp.Vec2 LD)) (strict : Bool) (hn : 3 ≤ p.size) (hsz : p.size < 2 ^ 31)
    (hV : ∀ a ∈ p.toList, VL a) (t : Nat) :
    ⦃fun k => ⌜k = t⌝⦄ cp.convex_hull p strict
    ⦃⇓ r k => ⌜r.2 = sortedPts p ∧ r.1.toList.map toPL = hullList strict (r.2.toList.map toPL) ∧
      k ≤ t + sortCost p.size + 60 * p.size + 20⌝⦄ :=
  GeometryHullT.convex_hull_spec toPL VL p strict hn hsz hV (hpred_ld strict) t

/-- `convex_hull(p, strict)` on `long double` points with integer coordinates of absolute value at most `2^30`:
every operation is exact and the result is the convex hull (`HullOf`) of the integer points (distinct points for
`!strict`), in `O(n log n)`. -/
theorem convex_hull_ld_spec (p : Array (cp.Vec2 LD)) (strict : Bool) (hn : 3 ≤ p.size) (hsz : p.size < 2 ^ 31)
    (hV : ∀ a ∈ p.toList, VL a) (hd : strict = false → (p.toList.map toPL).Nodup) (t : Nat) :
    ⦃fun k => ⌜k = t⌝⦄ cp.convex_hull p strict
    ⦃⇓ r k => ⌜r.2 = sortedPts p ∧ HullOf strict (p.toList.map toPL) (r.1.toList.map toPL) ∧
      k ≤ t + sortCost p.size + 60 * p.size + 20⌝⦄ := by
  mvcgen [convex_hull_ld_chain]
  case vc1.post.success =>
    rename_i r k k0 hk0
    intro h1 h2 h3
    refine ⟨h1, ?_, by omega⟩
    rw [h2, h1]
    exact hull_of strict _ _ (sorted_le_ld p hV) (fun hsf => (sorted_perm_ld p).nodup_iff.2 (hd hsf))
      (by simp [sortedPts_size]; omega) (sorted_perm_ld p)
  all_goals (intros; first | assumption | (apply hV; assumption))

/-! ## Any `long double` points: the exact hull when every decision has its margin

With rational coordinates, multiplying by a common denominator `D` of all coordinates gives integer points with the
same orientations. When every orientation test of three input points is decided as on the exact values (the exact
cross product is `0` or beyond `EPS`, and farther than its rounding bound from `±EPS`), and every x comparison too, the
result is the convex hull of the input points (scaled by `D`). Without such margins a rounded orientation test can make
the result non-convex. -/

theorem prod_pos_nat : ∀ l : List Nat, (∀ x ∈ l, 0 < x) → 0 < l.prod
  | [], _ => by simp
  | x :: l, h => by
    simp only [List.prod_cons]
    exact Nat.mul_pos (h x (by simp)) (prod_pos_nat l (fun y hy => h y (by simp [hy])))

/-- A common denominator of all coordinates. -/
def denom (p : Array (cp.Vec2 LD)) : Nat := (p.toList.map (fun a => a.x.v.den * a.y.v.den)).prod

/-- The point scaled by `D` (an integer point when `D` is a multiple of the denominators). -/
def scaled (D : Nat) (a : cp.Vec2 LD) : P := (⌊a.x.v * D⌋, ⌊a.y.v * D⌋)

theorem denom_dvd (p : Array (cp.Vec2 LD)) (a : cp.Vec2 LD) (ha : a ∈ p.toList) :
    a.x.v.den ∣ denom p ∧ a.y.v.den ∣ denom p := by
  have h : a.x.v.den * a.y.v.den ∣ denom p := List.dvd_prod (List.mem_map_of_mem ha)
  exact ⟨Nat.dvd_trans (Nat.dvd_mul_right _ _) h, Nat.dvd_trans (Nat.dvd_mul_left _ _) h⟩

theorem floor_scaled (q : Rat) (D : Nat) (h : q.den ∣ D) : ((⌊q * D⌋ : Int) : Rat) = q * D := by
  obtain ⟨m, rfl⟩ := h
  have : q * ((q.den * m : Nat) : Rat) = ((q.num * m : Int) : Rat) := by
    push_cast
    rw [← mul_assoc, Rat.mul_den_eq_num]
  rw [this, Int.floor_intCast]

/-- The exact cross product of the differences of three points. -/
def crossQ (A B X : cp.Vec2 LD) : Rat := (A.x.v - B.x.v) * (X.y.v - A.y.v) - (A.y.v - B.y.v) * (X.x.v - A.x.v)

def crossTAV (A B X : cp.Vec2 LD) : AV :=
  (((ex A.x).sub (ex B.x)).mul ((ex X.y).sub (ex A.y))).sub (((ex A.y).sub (ex B.y)).mul ((ex X.x).sub (ex A.x)))

theorem crossT_tracks (A B X : cp.Vec2 LD) :
    Tracks ((A.x - B.x) * (X.y - A.y) - (A.y - B.y) * (X.x - A.x)) (crossTAV A B X) :=
  (((Tracks.leaf _).sub (Tracks.leaf _)).mul ((Tracks.leaf _).sub (Tracks.leaf _))).sub
    (((Tracks.leaf _).sub (Tracks.leaf _)).mul ((Tracks.leaf _).sub (Tracks.leaf _)))

/-- The margins of the decisions of `convex_hull` on the input points. -/
def HullMargins (p : Array (cp.Vec2 LD)) : Prop :=
  (∀ A ∈ p.toList, ∀ B ∈ p.toList, ∀ X ∈ p.toList,
    (crossQ A B X = 0 ∨ cp.EPS < |crossQ A B X|) ∧
    (crossTAV A B X).err < |crossQ A B X - cp.EPS| ∧ (crossTAV A B X).err < |crossQ A B X + cp.EPS|) ∧
  (∀ a ∈ p.toList, ∀ b ∈ p.toList,
    (a.x.v = b.x.v ∨ cp.EPS < |a.x.v - b.x.v|) ∧
    (diffAV a.x b.x).err < |a.x.v - b.x.v - cp.EPS| ∧ (diffAV a.x b.x).err < |a.x.v - b.x.v + cp.EPS|)

theorem signVal_rat_of_margin (c : Rat) (h : c = 0 ∨ cp.EPS < |c|) :
    (signVal c = 0 ↔ c = 0) ∧ (signVal c = 1 ↔ 0 < c) ∧ (signVal c = -1 ↔ c < 0) := by
  have he := eps_bounds.1
  unfold signVal; simp only [Cpp.ToReal.toReal, id]
  rcases h with rfl | h
  · simp [show ¬ cp.EPS < 0 by linarith, show ¬ (0 : Rat) > cp.EPS by linarith]
  · rcases lt_or_ge c 0 with hc | hc
    · rw [abs_of_neg hc] at h
      rw [if_neg (by linarith), if_pos (by linarith)]
      constructor <;> [skip; constructor] <;> constructor <;> intro <;> first | omega | linarith | rfl
    · rw [abs_of_nonneg hc] at h
      rw [if_pos (by linarith)]
      constructor <;> [skip; constructor] <;> constructor <;> intro <;> first | omega | linarith | rfl

theorem hpred_margin (p : Array (cp.Vec2 LD)) (hM : HullMargins p) (strict : Bool) (A B X : cp.Vec2 LD)
    (hA : A ∈ p.toList) (hB : B ∈ p.toList) (hX : X ∈ p.toList) :
    decide (signVal ((A.x - B.x) * (X.y - A.y) - (A.y - B.y) * (X.x - A.x)) ≤ -1 + (if strict = true then 1 else 0)) =
      popCond strict (cr (sub (scaled (denom p) A) (scaled (denom p) B)) (sub (scaled (denom p) X) (scaled (denom p) A))) := by
  obtain ⟨m0, m1, m2⟩ := hM.1 A hA B hB X hX
  rw [signVal_of_approx _ _ _ (crossT_tracks A B X) m1 m2, show (crossTAV A B X).val = crossQ A B X from rfl]
  set D := denom p
  have hcr : ((cr (sub (scaled D A) (scaled D B)) (sub (scaled D X) (scaled D A)) : Int) : Rat) =
      (D : Rat) ^ 2 * crossQ A B X := by
    have fx := fun a (ha : a ∈ p.toList) => floor_scaled a.x.v D (denom_dvd p a ha).1
    have fy := fun a (ha : a ∈ p.toList) => floor_scaled a.y.v D (denom_dvd p a ha).2
    simp only [cr, sub, scaled]; push_cast
    rw [fx A hA, fx B hB, fx X hX, fy A hA, fy B hB, fy X hX]
    unfold crossQ; ring
  have hD : (0 : Rat) < (D : Rat) ^ 2 := by
    have : 0 < D := prod_pos_nat _ (fun x hx => by
      obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx; exact Nat.mul_pos a.x.v.den_pos a.y.v.den_pos)
    positivity
  obtain ⟨s0, s1, s2⟩ := signVal_rat_of_margin _ m0
  have key : (crossQ A B X ≤ 0 ↔ cr (sub (scaled D A) (scaled D B)) (sub (scaled D X) (scaled D A)) ≤ 0) ∧
      (crossQ A B X < 0 ↔ cr (sub (scaled D A) (scaled D B)) (sub (scaled D X) (scaled D A)) < 0) := by
    constructor
    · rw [← Int.cast_nonpos (R := Rat), hcr]
      constructor
      · intro h; nlinarith
      · intro h; by_contra hc; push Not at hc; nlinarith
    · rw [← Int.cast_lt_zero (R := Rat), hcr]
      constructor
      · intro h; nlinarith
      · intro h; by_contra hc; push Not at hc; nlinarith
  have hcases := signVal_cases (crossQ A B X)
  unfold popCond
  cases strict
  · simp only [Bool.false_eq_true, if_false, add_zero]
    apply decide_eq_decide.2
    rw [← key.2]
    rcases hcases with h | h | h
    · rw [h]; exact ⟨fun _ => s2.1 h, fun _ => le_refl _⟩
    · rw [h]; constructor
      · intro h'; omega
      · intro h'; rw [s0.1 h] at h'; exact absurd h' (lt_irrefl _)
    · rw [h]; constructor
      · intro h'; omega
      · intro h'; have := s1.1 h; linarith
  · simp only [if_true]
    apply decide_eq_decide.2
    rw [← key.1]
    rcases hcases with h | h | h
    · rw [h]; exact ⟨fun _ => le_of_lt (s2.1 h), fun _ => by omega⟩
    · rw [h]; exact ⟨fun _ => le_of_eq (s0.1 h), fun _ => by omega⟩
    · rw [h]; constructor
      · intro h'; omega
      · intro h'; have := s1.1 h; linarith

theorem xLt_margin (p : Array (cp.Vec2 LD)) (hM : HullMargins p) (a b : cp.Vec2 LD) (ha : a ∈ p.toList)
    (hb : b ∈ p.toList) :
    xLt a b = xLt (ofP (scaled (denom p) a)) (ofP (scaled (denom p) b)) := by
  obtain ⟨m0, m1, m2⟩ := hM.2 a ha b hb
  set D := denom p
  have hD : (0 : Rat) < (D : Rat) := by
    have : 0 < D := prod_pos_nat _ (fun x hx => by
      obtain ⟨c, -, rfl⟩ := List.mem_map.1 hx; exact Nat.mul_pos c.x.v.den_pos c.y.v.den_pos)
    exact_mod_cast this
  have fx := fun c (hc : c ∈ p.toList) => floor_scaled c.x.v D (denom_dvd p c hc).1
  have fy := fun c (hc : c ∈ p.toList) => floor_scaled c.y.v D (denom_dvd p c hc).2
  unfold xLt
  rw [signVal_of_approx _ _ _ (diff_tracks a.x b.x) m1 m2, show (diffAV a.x b.x).val = a.x.v - b.x.v from rfl]
  simp only [ofP, scaled, signVal_int]
  have hxe : ((⌊a.x.v * D⌋ - ⌊b.x.v * D⌋ : Int) : Rat) = (a.x.v - b.x.v) * D := by
    push_cast; rw [fx a ha, fx b hb]; ring
  obtain ⟨s0, -, -⟩ := signVal_rat_of_margin _ (by
    rcases m0 with h | h
    · left; exact sub_eq_zero.2 h
    · right; exact h)
  have hz : (signVal (a.x.v - b.x.v) = 0) ↔ ((⌊a.x.v * D⌋ - ⌊b.x.v * D⌋).sign = 0) := by
    rw [s0, Int.sign_eq_zero_iff_zero]
    constructor
    · intro h; have : ((⌊a.x.v * D⌋ - ⌊b.x.v * D⌋ : Int) : Rat) = 0 := by rw [hxe, h, zero_mul]
      exact_mod_cast this
    · intro h; have : ((⌊a.x.v * D⌋ - ⌊b.x.v * D⌋ : Int) : Rat) = 0 := by rw [h]; simp
      rw [hxe] at this; rcases mul_eq_zero.1 this with h1 | h1; exact h1; linarith
  have hy : decide (a.y < b.y) = decide (⌊a.y.v * D⌋ < ⌊b.y.v * D⌋) := by
    apply decide_eq_decide.2
    rw [LD.lt_iff, ← Int.cast_lt (R := Rat), fy a ha, fy b hb]
    constructor <;> intro h <;> nlinarith
  have hx : decide (a.x < b.x) = decide (⌊a.x.v * D⌋ < ⌊b.x.v * D⌋) := by
    apply decide_eq_decide.2
    rw [LD.lt_iff, ← Int.cast_lt (R := Rat), fx a ha, fx b hb]
    constructor <;> intro h <;> nlinarith
  by_cases h0 : signVal (a.x.v - b.x.v) = 0
  · simp only [h0, hz.1 h0, if_true, hy]; rfl
  · have h1 : ¬ (⌊a.x.v * D⌋ - ⌊b.x.v * D⌋).sign = 0 := fun h => h0 (hz.2 h)
    simp only [h0, h1, if_false, hx]; rfl

theorem sorted_le_margin (p : Array (cp.Vec2 LD)) (hM : HullMargins p) :
    List.Pairwise le ((sortedPts p).toList.map (scaled (denom p))) := by
  let s : P → P → Bool := fun u v => !Cpp.runBool (cp.Vec2.compare_x (ofP v) (ofP u))
  have hs : ∀ u v, s u v = true ↔ le u v := by
    intro u v
    have := le_toP (ofP u) (ofP v)
    simp only [s]
    simpa [toP, ofP] using this
  have hmap : (sortedPts p).toList.map (scaled (denom p)) = (p.toList.map (scaled (denom p))).mergeSort s := by
    simp only [sortedPts, List.toList_toArray]
    apply List.map_mergeSort
    intro a ha b hb
    simp only [s]
    rw [runBool_compare_x_T, runBool_compare_x_T, xLt_margin p hM b a hb ha]
  rw [hmap]
  have htot : ∀ u v, (s u v || s v u) = true := by
    intro u v
    rcases le_total' u v with h | h
    · rw [← hs] at h; simp [h]
    · rw [← hs] at h; simp [h]
  have htrans : ∀ u v w, s u v = true → s v w = true → s u w = true := by
    intro u v w h1 h2; rw [hs] at *; exact le_trans' _ _ _ h1 h2
  exact (List.pairwise_mergeSort htrans htot _).imp (fun {u v} h => (hs u v).1 h)

theorem convex_hull_margin_chain (p : Array (cp.Vec2 LD)) (strict : Bool) (hn : 3 ≤ p.size) (hsz : p.size < 2 ^ 31)
    (hM : HullMargins p) (t : Nat) :
    ⦃fun k => ⌜k = t⌝⦄ cp.convex_hull p strict
    ⦃⇓ r k => ⌜r.2 = sortedPts p ∧
      r.1.toList.map (scaled (denom p)) = hullList strict (r.2.toList.map (scaled (denom p))) ∧
      k ≤ t + sortCost p.size + 60 * p.size + 20⌝⦄ :=
  GeometryHullT.convex_hull_spec (scaled (denom p)) (fun a => a ∈ p.toList) p strict hn hsz (fun _ h => h)
    (fun A B X hA hB hX => hpred_margin p hM strict A B X hA hB hX) t

/-- `convex_hull(p, strict)` on any `long double` points whose decisions all have their margins: the result is the
convex hull of the input points (their exact values scaled by the common denominator; distinct points for
`!strict`). -/
theorem convex_hull_margin_spec (p : Array (cp.Vec2 LD)) (strict : Bool) (hn : 3 ≤ p.size) (hsz : p.size < 2 ^ 31)
    (hM : HullMargins p) (hd : strict = false → (p.toList.map (scaled (denom p))).Nodup) (t : Nat) :
    ⦃fun k => ⌜k = t⌝⦄ cp.convex_hull p strict
    ⦃⇓ r k => ⌜r.2 = sortedPts p ∧ HullOf strict (p.toList.map (scaled (denom p))) (r.1.toList.map (scaled (denom p))) ∧
      k ≤ t + sortCost p.size + 60 * p.size + 20⌝⦄ := by
  mvcgen [convex_hull_margin_chain]
  case vc1.post.success =>
    rename_i r k k0 hk0
    intro h1 h2 h3
    refine ⟨h1, ?_, by omega⟩
    have hperm : ((sortedPts p).toList.map (scaled (denom p))).Perm (p.toList.map (scaled (denom p))) := by
      simp only [sortedPts, List.toList_toArray]; exact (List.mergeSort_perm _ _).map _
    rw [h2, h1]
    exact hull_of strict _ _ (sorted_le_margin p hM) (fun hsf => hperm.nodup_iff.2 (hd hsf))
      (by simp [sortedPts_size]; omega) hperm
  all_goals (intros; assumption)

end Proofs.Cpp.GeometryFloatHull
