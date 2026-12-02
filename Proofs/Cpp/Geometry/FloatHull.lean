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

end Proofs.Cpp.GeometryFloatHull
