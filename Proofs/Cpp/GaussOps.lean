import Proofs.Cpp.CombinationOps

/-! # `cp::ModInt<m>` as the field `T` of library/number/gauss.hpp

Besides the operators of `Proofs.Cpp.CombinationOps`, `gauss.hpp` uses unary `operator-` (`ModInt(m - x)`) and
`operator==` (equal representatives `x`). -/

namespace Proofs.Cpp
open Proofs.Cpp.Gen

variable {m : UInt32} [Cpp.TemplateConstraint ((2 : UInt32) ≤ m)]

instance : Neg (cp.ModInt m) := ⟨fun a => ⟨(m - a.x) % m⟩⟩

instance : DecidableEq (cp.ModInt m) := fun a b =>
  decidable_of_iff (a.x = b.x) (by cases a; cases b; simp)

end Proofs.Cpp
