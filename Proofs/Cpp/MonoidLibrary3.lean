import Proofs.Cpp.Gen.MonoidLibrary3
import Proofs.Cpp.Library3.Monoid

/-! # `cp::library3::MonoidMul` (library/algebraic_structure/monoid_library3.hpp)

The public theorems (proofs in `Proofs/Cpp/Library3/Monoid.lean`): every member's value for every `T`, and the monoid
laws on a commutative ring. -/

namespace Proofs.Cpp.MonoidLibrary3.Spec

alias init := Proofs.Cpp.MonoidLibrary3.init_spec
alias init_default := Proofs.Cpp.MonoidLibrary3.init_default_spec
alias e := Proofs.Cpp.MonoidLibrary3.e_spec
alias op := Proofs.Cpp.MonoidLibrary3.op_spec
alias laws := Proofs.Cpp.MonoidLibrary3.monoid_laws

alias op_float := Proofs.Cpp.MonoidLibrary3.op_float

end Proofs.Cpp.MonoidLibrary3.Spec
