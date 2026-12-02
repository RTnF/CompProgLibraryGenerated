import Proofs.Cpp.Gen.Polygon
import Proofs.Cpp.Geometry.Hull
import Proofs.Cpp.Geometry.FloatHull

/-! # `convex_hull`, `area`, `in_polygon` (library/geometry/polygon.hpp)

The public theorems (proofs in `Proofs/Cpp/Geometry/{Polygon,Hull}.lean`, `Proofs/Math/ConvexHull.lean`):
`convex_hull` on `long long` points sorts the input lexicographically and returns its convex hull (`HullOf`; the
non-strict hull needs distinct points), in `O(n log n)`; for every `T` it computes the monotone chain `hullList`.
`area` is minus half the sum around the polygon (the shoelace formula for exact rationals), `in_polygon` the parity of
the even-odd crossing count. -/

namespace Proofs.Cpp.Polygon.Spec

alias convex_hull := Proofs.Cpp.GeometryHull.convex_hull_hull_spec
alias convex_hull_chain := Proofs.Cpp.GeometryHull.convex_hull_spec
alias area := Proofs.Cpp.Polygon.area_spec
alias area_shoelace := Proofs.Cpp.Polygon.shoelace
alias in_polygon := Proofs.Cpp.Polygon.in_polygon_specT
alias in_polygon_rat := Proofs.Cpp.Polygon.in_polygon_spec

alias convex_hull_generic := Proofs.Cpp.GeometryHullT.convex_hull_spec
alias area_acc_err := Proofs.Cpp.Polygon.areaAcc_err
alias area_err := Proofs.Cpp.Polygon.area_err
-- long double
alias convex_hull_ld := Proofs.Cpp.GeometryFloatHull.convex_hull_ld_spec
alias convex_hull_ld_margin := Proofs.Cpp.GeometryFloatHull.convex_hull_margin_spec
alias area_ld_err := Proofs.Cpp.GeometryFloat.area_ld_err
alias in_polygon_ld_edge := Proofs.Cpp.GeometryFloat.crosses_ld
alias in_polygon_ld := Proofs.Cpp.GeometryFloat.crossCount_ld

end Proofs.Cpp.Polygon.Spec
