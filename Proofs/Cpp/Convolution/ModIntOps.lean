import Proofs.Cpp.Gen.Modint
import Proofs.Cpp.Lib.DependentOperations

/-! # `cp::ModInt<m>` as the `mint` of library/fps/convolution.hpp

The generic functions of convolution.hpp use `mint` through its operators, its constructors from integers and the
members `mod()`, `get()`, `pow(e)` and `inv()` (TOML `dependent_members`). For `mint = cp::ModInt<m>` every instance
is the translated member or operator of `cp::ModInt` (library/modint/modint.hpp): the members directly, the pure
operators by the value their translation returns (`valueOf`; the translations always return). -/

namespace Proofs.Cpp
open Proofs.Cpp.Gen

/-- The value a computation returns (`default` if it fails). -/
def valueOf {α : Type} [Inhabited α] (x : Cpp.M α) : α :=
  match x.run 0 with
  | some (r, _) => r
  | none => default

section
variable {m : UInt32} [Cpp.TemplateConstraint ((2 : UInt32) ≤ m)]

instance : Add (cp.ModInt m) := ⟨fun a b => valueOf (cp.op_add_ModInt_ModInt a b)⟩
instance : Sub (cp.ModInt m) := ⟨fun a b => valueOf (cp.op_sub_ModInt_ModInt a b)⟩
instance : Mul (cp.ModInt m) := ⟨fun a b => valueOf (cp.op_mul_ModInt_ModInt a b)⟩

/-- `ModInt(x)` for an unsigned `x` (the translation converts `unsigned long long` values through `Nat`). -/
instance : NatCast (cp.ModInt m) :=
  ⟨fun k => valueOf (cp.ModInt.init_U (U := UInt64) (m := m) (cppTypeTraits_U := ⟨false, false⟩)
    (cppConstraint_00fbffdcfdc5401e := ⟨by decide⟩) (UInt64.ofNat k))⟩

/-- `ModInt(x)` for a signed `x` (C++ `%` on signed integers truncates: `Int.tmod`). -/
instance : IntCast (cp.ModInt m) :=
  ⟨fun k => letI : Mod Int := ⟨Int.tmod⟩
    valueOf (cp.ModInt.init_T (T := Int) (m := m) (cppTypeTraits_T := ⟨true, false⟩)
      (cppConstraint_e44101b193a9f1ec := ⟨by decide⟩) k)⟩

/-- The literal `1` (`ModInt(int)`). -/
instance : One (cp.ModInt m) := ⟨((1 : Int) : cp.ModInt m)⟩

instance : Cpp.Conv Int (cp.ModInt m) := ⟨fun k => (k : cp.ModInt m)⟩

instance : Cpp.StaticCall "mod" (cp.ModInt m) UInt32 := ⟨cp.ModInt.mod (m := m)⟩
instance : Cpp.Method0 "get" (cp.ModInt m) UInt32 := ⟨cp.ModInt.get_⟩
instance : Cpp.Method0 "inv" (cp.ModInt m) (cp.ModInt m) := ⟨cp.ModInt.inv⟩
/-- `x.pow(e)` with an `unsigned int` argument: converted to the `std::int64_t` parameter (a value below `2^32`). -/
instance : Cpp.Method1 "pow" (cp.ModInt m) UInt32 (cp.ModInt m) := ⟨fun a e => cp.ModInt.pow a (e.toNat : Int)⟩

end

end Proofs.Cpp
