import Proofs.Cpp.Geometry.HullT

/-! # `convex_hull` (library/geometry/polygon.hpp) on `long long` points

The generic execution theorem (`Proofs/Cpp/Geometry/HullT.lean`) with `f = toP` and every point valid: the C++
orientation test on integers is `popCond` of the integer cross product. -/

open Std.Do Proofs.Cpp Proofs.Cpp.Gen Proofs.Cpp.Vector Proofs.ConvexHull Proofs.Cpp.GeometryHullT

namespace Proofs.Cpp.GeometryHull

def toP (v : cp.Vec2 Int) : P := (v.x, v.y)

theorem check_iff (strict : Bool) (c : Int) :
    decide (signVal c ≤ -1 + (if strict = true then 1 else 0)) = popCond strict c := by
  rw [signVal_int]
  unfold popCond
  cases strict <;> simp only [if_true, if_false, Bool.false_eq_true] <;>
    rcases lt_trichotomy c 0 with h | h | h <;>
    simp [Int.sign_eq_neg_one_of_neg, Int.sign_eq_one_of_pos, h] <;> omega

theorem toP_sub_cross (A B X : cp.Vec2 Int) :
    (A.x - B.x) * (X.y - A.y) - (A.y - B.y) * (X.x - A.x) = cr (sub (toP A) (toP B)) (sub (toP X) (toP A)) := by
  simp [toP, cr, sub]

/-- `convex_hull` on `long long` points computes the monotone chain of the sorted points. -/
theorem convex_hull_spec (p : Array (cp.Vec2 Int)) (strict : Bool) (hn : 3 ≤ p.size) (hsz : p.size < 2 ^ 31)
    (t : Nat) :
    ⦃fun k => ⌜k = t⌝⦄ cp.convex_hull p strict
    ⦃⇓ r k => ⌜r.2 = sortedPts p ∧ r.1.toList.map toP = hullList strict (r.2.toList.map toP) ∧
      k ≤ t + sortCost p.size + 60 * p.size + 20⌝⦄ :=
  GeometryHullT.convex_hull_spec toP (fun _ => True) p strict hn hsz (fun _ _ => trivial)
    (fun A B X _ _ _ => by rw [check_iff, toP_sub_cross]) t

/-! ## The strict hull on integer points -/

theorem runBool_compare_x (a b : cp.Vec2 Int) : Cpp.runBool (cp.Vec2.compare_x a b) = xLt a b := by
  obtain ⟨r, c, hrun, hr, _⟩ := run_of_triple (compare_x_spec a b 0)
  unfold Cpp.runBool
  rw [hrun, hr]

theorem le_toP (a b : cp.Vec2 Int) : (!Cpp.runBool (cp.Vec2.compare_x b a)) = true ↔ le (toP a) (toP b) := by
  rw [runBool_compare_x, xLt_int]
  unfold le lexNN lexPos sub toP
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_or, not_and, not_lt, Prod.ext_iff, Prod.mk.injEq]
  constructor
  · intro ⟨h1, h2⟩
    by_cases hx : a.x = b.x
    · have := h2 hx.symm
      rcases lt_or_eq_of_le this with h | h
      · left; right; constructor <;> omega
      · right; constructor <;> omega
    · left; left; omega
  · rintro ((h | ⟨h, h'⟩) | ⟨h, h'⟩) <;> constructor <;> intros <;> omega

/-- The sorted points are in lexicographic order. -/
theorem sorted_le (p : Array (cp.Vec2 Int)) : List.Pairwise le ((sortedPts p).toList.map toP) := by
  have htot : ∀ a b : cp.Vec2 Int, ((!Cpp.runBool (cp.Vec2.compare_x b a)) || (!Cpp.runBool (cp.Vec2.compare_x a b))) := by
    intro a b
    rcases le_total' (toP a) (toP b) with h | h
    · rw [← le_toP] at h; simp [h]
    · rw [← le_toP] at h; simp [h]
  have htrans : ∀ a b c : cp.Vec2 Int, (!Cpp.runBool (cp.Vec2.compare_x b a)) = true →
      (!Cpp.runBool (cp.Vec2.compare_x c b)) = true → (!Cpp.runBool (cp.Vec2.compare_x c a)) = true := by
    intro a b c h1 h2
    rw [le_toP] at h1 h2 ⊢; exact le_trans' _ _ _ h1 h2
  have hs := List.pairwise_mergeSort htrans htot p.toList
  simp only [sortedPts, List.toList_toArray]
  rw [List.pairwise_map]
  exact hs.imp (fun {a b} h => (le_toP a b).1 h)

theorem sorted_perm (p : Array (cp.Vec2 Int)) : ((sortedPts p).toList.map toP).Perm (p.toList.map toP) := by
  simp only [sortedPts, List.toList_toArray]
  exact (List.mergeSort_perm _ _).map toP

/-- `convex_hull(p, strict)` on `long long` points: the input is sorted lexicographically in place and the result is
the convex hull of the points (`HullOf`: strictly convex for `strict`; for `!strict`, with distinct points, convex with
the collinear boundary points kept), in `O(n log n)`. -/
theorem convex_hull_hull_spec (p : Array (cp.Vec2 Int)) (strict : Bool) (hn : 3 ≤ p.size) (hsz : p.size < 2 ^ 31)
    (hd : strict = false → (p.toList.map toP).Nodup) (t : Nat) :
    ⦃fun k => ⌜k = t⌝⦄ cp.convex_hull p strict
    ⦃⇓ r k => ⌜r.2 = sortedPts p ∧ HullOf strict (p.toList.map toP) (r.1.toList.map toP) ∧
      k ≤ t + sortCost p.size + 60 * p.size + 20⌝⦄ := by
  mvcgen [convex_hull_spec]
  case vc1.post.success =>
    rename_i r k k0 hk0
    intro h1 h2 h3
    refine ⟨h1, ?_, by omega⟩
    rw [h2, h1]
    exact hull_of strict _ _ (sorted_le p) (fun hsf => (sorted_perm p).nodup_iff.2 (hd hsf))
      (by simp [sortedPts_size]; omega) (sorted_perm p)
  all_goals (intros; assumption)

end Proofs.Cpp.GeometryHull
