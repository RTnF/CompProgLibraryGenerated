import Proofs.Cpp.Prelude

/-! # Floating-point values (docs/trust_policy.md, section 2)

The translation models `long double` (x87 extended precision, 64-bit significand) by rationals (`Rat`) with the
hardware's rounding: every `+ - * /` on `long double` and every floating literal is rounded to the nearest value with
64 significant bits, ties to even (`roundLD`; the exponent range is a precondition). Comparisons, negation and the
conversion of a 64-bit integer to `long double` are exact. `float` and `double` are not translated yet.

`Cpp.ToReal T` is C++'s conversion of an arithmetic `T` to `long double` in a mixed expression (`T x` compared with a
`long double`, say), and `Cpp.FromReal T` the conversion back (to an integer: truncation toward zero). -/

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

/-! ## Floating-point rounding

An operation on a floating type with a `p`-bit significand returns the exact result rounded to the nearest value with
`p` significant bits, ties to even (`long double`, x87 extended precision: `p = 64`). The exponent is unbounded here: that the values stay inside the
exponent range (no overflow, no subnormals) is a stated precondition, as for the integer types. -/

/-- `2 ^ z` for an integer `z`. -/
def pow2 (z : Int) : Rat := if 0 ≤ z then ((2 ^ z.toNat : Nat) : Rat) else 1 / ((2 ^ (-z).toNat : Nat) : Rat)

/-- `⌊log₂ a⌋` for `a > 0`. -/
def log2Floor (a : Rat) : Int :=
  let k := (a.num.toNat.log2 : Int) - (a.den.log2 : Int)
  if pow2 k ≤ a then k else k - 1

/-- Rounding to the nearest integer, ties to even. -/
def roundEven (m : Rat) : Int :=
  let f := m.floor
  if m - f < 1 / 2 then f else if m - f > 1 / 2 then f + 1 else if f % 2 = 0 then f else f + 1

/-- The value with `p` significant bits nearest to `q` (ties to even, unbounded exponent): `float` is `p = 24`,
`double` `p = 53`, `long double` (x87) `p = 64`. -/
def roundP (p : Nat) (q : Rat) : Rat :=
  if q = 0 then 0 else
    let a := if q < 0 then -q else q
    let e := log2Floor a - ((p - 1 : Nat) : Int)
    let n := roundEven (a / pow2 e)
    (if q < 0 then -1 else 1) * ((n : Rat) * pow2 e)

/-- The `long double` nearest to `q` (64 significant bits). -/
def roundLD (q : Rat) : Rat := roundP 64 q

/-- A floating type with a `p`-bit significand (`float` 24, `double` 53, `long double` 64), finite values. -/
structure Flt (p : Nat) where
  v : Rat
  deriving DecidableEq, Inhabited

namespace Flt

variable {p : Nat}

instance : Zero (Flt p) := ⟨⟨0⟩⟩
instance : One (Flt p) := ⟨⟨1⟩⟩
instance : Add (Flt p) := ⟨fun a b => ⟨roundP p (a.v + b.v)⟩⟩
instance : Sub (Flt p) := ⟨fun a b => ⟨roundP p (a.v - b.v)⟩⟩
instance : Mul (Flt p) := ⟨fun a b => ⟨roundP p (a.v * b.v)⟩⟩
instance : Div (Flt p) := ⟨fun a b => ⟨roundP p (a.v / b.v)⟩⟩
instance : Neg (Flt p) := ⟨fun a => ⟨-a.v⟩⟩
instance : LT (Flt p) := ⟨fun a b => a.v < b.v⟩
instance : LE (Flt p) := ⟨fun a b => a.v ≤ b.v⟩
instance (a b : Flt p) : Decidable (a < b) := inferInstanceAs (Decidable (a.v < b.v))
instance (a b : Flt p) : Decidable (a ≤ b) := inferInstanceAs (Decidable (a.v ≤ b.v))

@[simp] theorem zero_v : (0 : Flt p).v = 0 := rfl
@[simp] theorem one_v : (1 : Flt p).v = 1 := rfl
@[simp] theorem add_v (a b : Flt p) : (a + b).v = roundP p (a.v + b.v) := rfl
@[simp] theorem sub_v (a b : Flt p) : (a - b).v = roundP p (a.v - b.v) := rfl
@[simp] theorem mul_v (a b : Flt p) : (a * b).v = roundP p (a.v * b.v) := rfl
@[simp] theorem div_v (a b : Flt p) : (a / b).v = roundP p (a.v / b.v) := rfl
@[simp] theorem neg_v (a : Flt p) : (-a).v = -a.v := rfl
@[simp] theorem lt_iff (a b : Flt p) : a < b ↔ a.v < b.v := Iff.rfl

end Flt

end Proofs.Cpp
