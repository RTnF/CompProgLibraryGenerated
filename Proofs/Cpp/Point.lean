import Proofs.Cpp.Gen.Point
import Proofs.Cpp.Geometry.Point

/-! # `Point<T>` and `Point3<T>` (library/geometry/point.hpp)

The public theorems (proofs in `Proofs/Cpp/Geometry/Point.lean`): every member's value for every `T`, and on
`long long` points with a consistent quadrant field, `operator<` is a strict total order (the order by the argument in
`(-π, π]`, then lexicographic on a ray), as `std::sort` requires. -/

namespace Proofs.Cpp.Point.Spec

alias init_default := Proofs.Cpp.Point.init_0_spec
alias init := Proofs.Cpp.Point.init_spec
alias setX := Proofs.Cpp.Point.setX_spec
alias setY := Proofs.Cpp.Point.setY_spec
alias setQuadrant := Proofs.Cpp.Point.setQuadrant_spec
alias op_lt := Proofs.Cpp.Point.op_lt_spec
alias point3_init := Proofs.Cpp.Point.point3_init_spec
alias wf_mk := Proofs.Cpp.Point.wf_mk
alias lt_iff := Proofs.Cpp.Point.ptLt_iff
alias lt_irrefl := Proofs.Cpp.Point.ptLt_irrefl
alias lt_trans := Proofs.Cpp.Point.ptLt_trans
alias lt_total := Proofs.Cpp.Point.ptLt_total
alias lt_asymm := Proofs.Cpp.Point.ptLt_asymm

end Proofs.Cpp.Point.Spec
