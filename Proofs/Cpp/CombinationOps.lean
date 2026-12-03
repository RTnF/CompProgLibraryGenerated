import Proofs.Cpp.Convolution.ModIntOps

/-! # `cp::ModInt<m>` as the `mint` of library/modint/combination.hpp

Besides the operators of `Proofs.Cpp.Convolution.ModIntOps`, `Combination` uses the literal `0` (`ModInt(int)`) and
`operator/`. -/

namespace Proofs.Cpp
open Proofs.Cpp.Gen

variable {m : UInt32} [Cpp.TemplateConstraint ((2 : UInt32) ≤ m)]

instance : Zero (cp.ModInt m) := ⟨((0 : Int) : cp.ModInt m)⟩
instance : Div (cp.ModInt m) := ⟨fun a b => valueOf (cp.op_div_ModInt_ModInt a b)⟩

end Proofs.Cpp
