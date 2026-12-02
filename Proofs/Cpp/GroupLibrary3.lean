import Proofs.Cpp.Gen.GroupLibrary3
import Proofs.Cpp.Library3.Group

/-! # `cp::library3::GroupSum`, `GroupAffine` (library/algebraic_structure/group_library3.hpp)

The public theorems (proofs in `Proofs/Cpp/Library3/Group.lean`): every member's value for every `T`, the group laws
of `GroupSum` on a commutative ring and of `GroupAffine` (the composition of affine maps) on a field. -/

namespace Proofs.Cpp.GroupLibrary3.Spec

alias sum_init := Proofs.Cpp.GroupLibrary3.sum_init_spec
alias sum_init_default := Proofs.Cpp.GroupLibrary3.sum_init_default_spec
alias sum_e := Proofs.Cpp.GroupLibrary3.sum_e_spec
alias sum_op := Proofs.Cpp.GroupLibrary3.sum_op_spec
alias sum_inv := Proofs.Cpp.GroupLibrary3.sum_inv_spec
alias sum_group := Proofs.Cpp.GroupLibrary3.sum_group
alias affine_init := Proofs.Cpp.GroupLibrary3.affine_init_spec
alias affine_init_default := Proofs.Cpp.GroupLibrary3.affine_init_default_spec
alias affine_e := Proofs.Cpp.GroupLibrary3.affine_e_spec
alias affine_op := Proofs.Cpp.GroupLibrary3.affine_op_spec
alias affine_inv := Proofs.Cpp.GroupLibrary3.affine_inv_spec
alias affine_group := Proofs.Cpp.GroupLibrary3.affine_group

alias sum_op_float := Proofs.Cpp.GroupLibrary3.sum_op_float
alias sum_inv_float := Proofs.Cpp.GroupLibrary3.sum_inv_float
alias affine_op_float := Proofs.Cpp.GroupLibrary3.affine_op_float
alias affine_inv_float := Proofs.Cpp.GroupLibrary3.affine_inv_float

end Proofs.Cpp.GroupLibrary3.Spec
