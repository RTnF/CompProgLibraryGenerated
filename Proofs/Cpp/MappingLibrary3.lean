import Proofs.Cpp.Gen.MappingLibrary3
import Proofs.Cpp.Library3.Mapping

/-! # `cp::library3::Affine` (library/algebraic_structure/mapping_library3.hpp)

The public theorems (proofs in `Proofs/Cpp/Library3/Mapping.lean`): every member's value for every `T` (and `U`),
`apply` is `a x + b` on a commutative ring, and the maps form a monoid under `compose` with inverses on a field. -/

namespace Proofs.Cpp.MappingLibrary3.Spec

alias init := Proofs.Cpp.MappingLibrary3.init_spec
alias init_default := Proofs.Cpp.MappingLibrary3.init_default_spec
alias ide := Proofs.Cpp.MappingLibrary3.ide_spec
alias compose := Proofs.Cpp.MappingLibrary3.compose_spec
alias inv := Proofs.Cpp.MappingLibrary3.inv_spec
alias apply := Proofs.Cpp.MappingLibrary3.apply_spec
alias apply_ring := Proofs.Cpp.MappingLibrary3.apply_ring
alias laws := Proofs.Cpp.MappingLibrary3.affine_laws

alias apply_float := Proofs.Cpp.MappingLibrary3.apply_float
alias compose_float := Proofs.Cpp.MappingLibrary3.compose_float

end Proofs.Cpp.MappingLibrary3.Spec
