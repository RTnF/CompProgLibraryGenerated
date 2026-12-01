import Proofs.Cpp.Prelude

/-! # Floating-point values (docs/trust_policy.md, section 2)

The translation models `float`, `double` and `long double` by exact rationals (`Rat`): the theorems state the
results of exact arithmetic, and the rounding error of a floating-point instance is not part of them (the component's
documentation records it as unproven). Comparisons and conversions that are exact in C++ — an integer of at most 64
bits converted to `long double` (64-bit significand), a comparison of such values — are modelled exactly.

`Cpp.ToReal T` is C++'s conversion of an arithmetic `T` to the floating type of a mixed expression (`T x` compared
with a `long double`, say), and `Cpp.FromReal T` the conversion back (to an integer: truncation toward zero). -/

namespace Proofs.Cpp

/-- The conversion of a value of an arithmetic type to a floating-point type. -/
class ToReal (α : Type) where
  toReal : α → Rat

/-- The conversion of a floating-point value to an arithmetic type. -/
class FromReal (α : Type) where
  fromReal : Rat → α

/-- `(long long)x` for a floating `x`: truncation toward zero (undefined in C++ when out of range). -/
def realTrunc (q : Rat) : Int := q.num.tdiv q.den

instance : ToReal Int := ⟨fun x => (x : Rat)⟩
instance : ToReal Rat := ⟨id⟩
instance : FromReal Int := ⟨realTrunc⟩
instance : FromReal Rat := ⟨id⟩

theorem realTrunc_intCast (n : Int) : realTrunc (n : Rat) = n := by
  simp [realTrunc]

end Proofs.Cpp
