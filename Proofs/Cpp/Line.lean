import Proofs.Cpp.Gen.Line
import Proofs.Cpp.Geometry.Line
import Proofs.Cpp.Geometry.Float

/-! # `Line<T>` and the intersections (library/geometry/line.hpp)

The public theorems (proofs in `Proofs/Cpp/Geometry/Line.lean`): for every `T` the computed formulas (`...T`; for
integers with C++'s truncating division), their meaning on exact rationals: the parameters of the common point, the common point of the lines and of the segments, the point of the line
above `x`. -/

namespace Proofs.Cpp.Line.Spec

alias init := Proofs.Cpp.Line.init_spec
alias vector_intersection := Proofs.Cpp.Line.vector_intersection_specT
alias line_intersection := Proofs.Cpp.Line.line_intersection_specT
alias segment_intersection := Proofs.Cpp.Line.segment_intersection_specT
alias find_point := Proofs.Cpp.Line.find_point_specT
-- exact rationals: the geometric meaning
alias vector_intersection_rat := Proofs.Cpp.Line.vector_intersection_spec
alias params_meet := Proofs.Cpp.Line.params_meet
alias line_intersection_rat := Proofs.Cpp.Line.line_intersection_spec
alias meet_on_both := Proofs.Cpp.Line.meet_on_both
alias segment_intersection_rat := Proofs.Cpp.Line.segment_intersection_spec
alias find_point_rat := Proofs.Cpp.Line.find_point_spec
alias find_point_on_line := Proofs.Cpp.Line.lineY_on

-- long double: the computed values track the exact ones (rounding error bounds)
alias parallel_ld := Proofs.Cpp.GeometryFloat.parallel_ld
alias vector_intersection_ld := Proofs.Cpp.GeometryFloat.params_tracks
alias vector_intersection_ld_val := Proofs.Cpp.GeometryFloat.paramsAV_val
alias line_intersection_ld := Proofs.Cpp.GeometryFloat.meet_tracks
alias line_intersection_ld_val := Proofs.Cpp.GeometryFloat.meetAV_val
alias find_point_ld := Proofs.Cpp.GeometryFloat.lineY_tracks
alias find_point_ld_val := Proofs.Cpp.GeometryFloat.lineYAV_val

end Proofs.Cpp.Line.Spec
