import Proofs.Cpp.Gen.Vector
import Proofs.Cpp.Geometry.Vector
import Proofs.Cpp.Geometry.Float

/-! # `Vec2<T>` and `sign` (library/geometry/vector.hpp)

The public theorems, one per function (proofs in `Proofs/Cpp/Geometry/Vector.lean`). Every `T` with exact arithmetic:
`long double` rounds each operation to 64 significant bits (`roundLD`, error at most `2^-64` relative); for
`T = long double` (`LD`) the results track the exact values within proved bounds and the `sign` decisions are exact
under a margin (`*_ld`, `*_tracks`). On
`long long` (`Int`): `sign` is the sign, `==` is equality, `compare_x` is the lexicographic order. -/

namespace Proofs.Cpp.Vector.Spec

alias sign := Proofs.Cpp.Vector.sign_spec
alias sign_int := Proofs.Cpp.Vector.signVal_int
alias init_default := Proofs.Cpp.Vector.init_0_spec
alias init := Proofs.Cpp.Vector.init_spec
alias op_add := Proofs.Cpp.Vector.op_add_spec
alias op_sub := Proofs.Cpp.Vector.op_sub_spec
alias op_mul_scalar := Proofs.Cpp.Vector.op_mul_T_spec
alias op_div_scalar := Proofs.Cpp.Vector.op_div_T_spec
alias op_mul_complex := Proofs.Cpp.Vector.op_mul_Vec2_spec
alias op_div_complex := Proofs.Cpp.Vector.op_div_Vec2_spec
alias op_eq := Proofs.Cpp.Vector.op_eq_spec
alias op_eq_int := Proofs.Cpp.Vector.eqVal_int
alias op_ne := Proofs.Cpp.Vector.op_ne_spec
alias arg_zone := Proofs.Cpp.Vector.arg_zone_spec
alias cross := Proofs.Cpp.Vector.cross_spec
alias compare_arg := Proofs.Cpp.Vector.compare_arg_spec
alias compare_x := Proofs.Cpp.Vector.compare_x_spec
alias compare_x_int := Proofs.Cpp.Vector.xLt_int

-- long double: EPS, rounding error bounds and decisions under a margin
alias eps_bounds := Proofs.Cpp.Vector.eps_bounds
alias round_err := Proofs.Cpp.roundLD_err
alias round_int := Proofs.Cpp.roundLD_int
alias sign_of_approx := Proofs.Cpp.GeometryFloat.signVal_of_approx
alias cross_ld := Proofs.Cpp.GeometryFloat.cross_tracks
alias cross_ld_err := Proofs.Cpp.GeometryFloat.crossAV_err
alias compare_arg_ld := Proofs.Cpp.GeometryFloat.argLt_ld
alias op_eq_ld := Proofs.Cpp.GeometryFloat.eqVal_ld
alias compare_x_ld := Proofs.Cpp.GeometryFloat.xLt_ld
alias op_add_ld := Proofs.Cpp.GeometryFloat.op_add_tracks
alias op_sub_ld := Proofs.Cpp.GeometryFloat.op_sub_tracks
alias op_mul_scalar_ld := Proofs.Cpp.GeometryFloat.op_mul_T_tracks
alias op_div_scalar_ld := Proofs.Cpp.GeometryFloat.op_div_T_tracks
alias op_mul_complex_ld := Proofs.Cpp.GeometryFloat.op_mul_Vec2_tracks
alias op_div_complex_ld := Proofs.Cpp.GeometryFloat.op_div_Vec2_tracks

end Proofs.Cpp.Vector.Spec
