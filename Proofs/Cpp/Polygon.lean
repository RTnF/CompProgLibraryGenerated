import Proofs.Cpp.Gen.Polygon
import Proofs.Cpp.Geometry.Hull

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

end Proofs.Cpp.Polygon.Spec
