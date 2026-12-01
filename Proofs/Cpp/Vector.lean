import Proofs.Cpp.Gen.Vector
import Proofs.Cpp.Geometry.Vector

/-! # `Vec2<T>` and `sign` (library/geometry/vector.hpp)

The public theorems, one per function (proofs in `Proofs/Cpp/Geometry/Vector.lean`). Every `T` with exact arithmetic:
`long double` is modelled by rationals, its rounding error is not part of the theorems (docs/trust_policy.md). On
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

end Proofs.Cpp.Vector.Spec
