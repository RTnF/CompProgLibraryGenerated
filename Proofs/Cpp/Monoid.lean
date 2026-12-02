import Proofs.Cpp.Lib.Real
import Proofs.Cpp.Gen.Monoid
import Proofs.Cpp.Lib.MonoidMath

namespace Proofs.Cpp.Monoid
open Proofs.Cpp.Gen MonoidMath
theorem mul_construct {T : Type} (x : T) (t : Nat) :
  (cp.MonoidMul.init_T x).run t = some ((⟨x⟩ : cp.MonoidMul T), t + 1) := by rfl

theorem mul_e {T : Type} [One T] (t : Nat) :
  (cp.MonoidMul.e (T := T)).run t = some ((⟨(1 : T)⟩ : cp.MonoidMul T), t + 2) := by
  rfl

theorem mul_init_0 {T : Type} [One T] (t : Nat) :
  (cp.MonoidMul.init_0 (T := T)).run t = some ((⟨(1 : T)⟩ : cp.MonoidMul T), t + 3) := by
  rfl

theorem mul_hidden {T : Type} [Mul T] (x y : T) (t : Nat) :
  (cp.op_MonoidMul_MonoidMul_hidden (⟨x⟩ : cp.MonoidMul T) ⟨y⟩).run t =
    some ((⟨mulOp x y⟩ : cp.MonoidMul T), t + 2) := by rfl

theorem mul_qualified {T : Type} [Mul T] (x y : T) (t : Nat) :
  (cp.op_MonoidMul_MonoidMul_qualified (⟨x⟩ : cp.MonoidMul T) ⟨y⟩).run t =
    some ((⟨mulOp x y⟩ : cp.MonoidMul T), t + 2) := by rfl

theorem max_construct {T : Type} (x : T) (t : Nat) :
  (cp.MonoidMax.init_T x).run t = some ((⟨x⟩ : cp.MonoidMax T), t + 1) := by rfl

theorem max_e {T : Type} [NumericTraits "T" T] (t : Nat) :
  (cp.MonoidMax.e (T := T)).run t = some ((⟨(maxIdentity (T := T))⟩ : cp.MonoidMax T), t + 2) := by
  cases hf : NumericTraits.isFloatingPoint (tag := "T") (α := T) <;>
    simp [cp.MonoidMax.e, cp.MonoidMax.init_T, Cpp.tick,
      StateT.run, modify, maxIdentity, hf] <;> rfl

theorem max_init_0 {T : Type} [NumericTraits "T" T] (t : Nat) :
  (cp.MonoidMax.init_0 (T := T)).run t = some ((⟨(maxIdentity (T := T))⟩ : cp.MonoidMax T), t + 3) := by
  cases hf : NumericTraits.isFloatingPoint (tag := "T") (α := T) <;>
    simp [cp.MonoidMax.init_0, cp.MonoidMax.e, cp.MonoidMax.init_T, Cpp.tick,
      StateT.run, modify, maxIdentity, hf] <;> rfl

theorem max_hidden {T : Type} [Max T] (x y : T) (t : Nat) :
  (cp.op_MonoidMax_MonoidMax_hidden (⟨x⟩ : cp.MonoidMax T) ⟨y⟩).run t =
    some ((⟨maxOp x y⟩ : cp.MonoidMax T), t + 2) := by rfl

theorem max_qualified {T : Type} [Max T] (x y : T) (t : Nat) :
  (cp.op_MonoidMax_MonoidMax_qualified (⟨x⟩ : cp.MonoidMax T) ⟨y⟩).run t =
    some ((⟨maxOp x y⟩ : cp.MonoidMax T), t + 2) := by rfl

theorem min_construct {T : Type} (x : T) (t : Nat) :
  (cp.MonoidMin.init_T x).run t = some ((⟨x⟩ : cp.MonoidMin T), t + 1) := by rfl

theorem min_e {T : Type} [NumericTraits "T" T] (t : Nat) :
  (cp.MonoidMin.e (T := T)).run t = some ((⟨(minIdentity (T := T))⟩ : cp.MonoidMin T), t + 2) := by
  cases hf : NumericTraits.isFloatingPoint (tag := "T") (α := T) <;>
    simp [cp.MonoidMin.e, cp.MonoidMin.init_T, Cpp.tick,
      StateT.run, modify, minIdentity, hf] <;> rfl

theorem min_init_0 {T : Type} [NumericTraits "T" T] (t : Nat) :
  (cp.MonoidMin.init_0 (T := T)).run t = some ((⟨(minIdentity (T := T))⟩ : cp.MonoidMin T), t + 3) := by
  cases hf : NumericTraits.isFloatingPoint (tag := "T") (α := T) <;>
    simp [cp.MonoidMin.init_0, cp.MonoidMin.e, cp.MonoidMin.init_T, Cpp.tick,
      StateT.run, modify, minIdentity, hf] <;> rfl

theorem min_hidden {T : Type} [Min T] (x y : T) (t : Nat) :
  (cp.op_MonoidMin_MonoidMin_hidden (⟨x⟩ : cp.MonoidMin T) ⟨y⟩).run t =
    some ((⟨minOp x y⟩ : cp.MonoidMin T), t + 2) := by rfl

theorem min_qualified {T : Type} [Min T] (x y : T) (t : Nat) :
  (cp.op_MonoidMin_MonoidMin_qualified (⟨x⟩ : cp.MonoidMin T) ⟨y⟩).run t =
    some ((⟨minOp x y⟩ : cp.MonoidMin T), t + 2) := by rfl

theorem model_mul_associative {T : Type} [Semigroup T] (x y z : T) :
    mulOp (mulOp x y) z = mulOp x (mulOp y z) := by
  exact MonoidMath.mul_associative x y z

theorem model_mul_identity {T : Type} [MulOneClass T] (x : T) :
    mulOp 1 x = x ∧ mulOp x 1 = x := by
  exact MonoidMath.mul_identity x

theorem model_max_associative {T : Type} [LinearOrder T] (x y z : T) :
    maxOp (maxOp x y) z = maxOp x (maxOp y z) := by
  exact MonoidMath.max_associative x y z

theorem model_min_associative {T : Type} [LinearOrder T] (x y z : T) :
    minOp (minOp x y) z = minOp x (minOp y z) := by
  exact MonoidMath.min_associative x y z

theorem model_max_identity {T : Type} [LinearOrder T] [NumericTraits "T" T]
    (x : T) (hx : maxIdentity ≤ x) :
    maxOp maxIdentity x = x ∧ maxOp x maxIdentity = x := by
  exact MonoidMath.max_identity x hx

theorem model_min_identity {T : Type} [LinearOrder T] [NumericTraits "T" T]
    (x : T) (hx : x ≤ minIdentity) :
    minOp minIdentity x = x ∧ minOp x minIdentity = x := by
  exact MonoidMath.min_identity x hx

theorem model_max_value {T : Type} [LinearOrder T] (x y : T) :
    (maxOp x y = x ∨ maxOp x y = y) ∧ x ≤ maxOp x y ∧ y ≤ maxOp x y := by
  exact MonoidMath.max_value x y

theorem model_min_value {T : Type} [LinearOrder T] (x y : T) :
    (minOp x y = x ∨ minOp x y = y) ∧ minOp x y ≤ x ∧ minOp x y ≤ y := by
  exact MonoidMath.min_value x y

theorem model_max_bounds {T : Type} [LinearOrder T] (lo hi x y : T)
    (hx : lo ≤ x ∧ x ≤ hi) (hy : lo ≤ y ∧ y ≤ hi) :
    lo ≤ maxOp x y ∧ maxOp x y ≤ hi := by
  exact MonoidMath.max_bounds lo hi x y hx hy

theorem model_min_bounds {T : Type} [LinearOrder T] (lo hi x y : T)
    (hx : lo ≤ x ∧ x ≤ hi) (hy : lo ≤ y ∧ y ≤ hi) :
    lo ≤ minOp x y ∧ minOp x y ≤ hi := by
  exact MonoidMath.min_bounds lo hi x y hx hy

theorem model_frame_cells {T : Type} (frame : Frame T) : frame.values.length ≤ 4 := by
  exact MonoidMath.frame_cells frame

theorem model_all_operations_space {T : Type} (frame : Frame T) (calleeCells : Nat)
    (hc : calleeCells ≤ 4) : peakCells frame calleeCells ≤ 8 := by
  exact MonoidMath.all_operations_space frame calleeCells hc

end Proofs.Cpp.Monoid

/-! # Floating types

On a floating type with a `p`-bit significand (`Flt p`: `float` 24, `double` 53, `long double` 64; finite values, the
exponent range is a precondition; `Proofs/Cpp/Lib/LongDouble.lean`) each `+ - * /` rounds to the nearest value
(`roundP`, checked against the hardware by `tests/test_round_model.py`). The theorems above hold for `T = Flt p`;
here: the rounding error of each operation and the deviation from the laws. -/

open Proofs.Cpp

namespace Proofs.Cpp.Monoid

open MonoidMath

variable {p : Nat}

/-! ## `MonoidMul` on a floating type

`op` is the floating multiplication: the product rounded to `p` significant bits; its relative error is at most
`2^-p` (`Proofs.Cpp.roundP_err`), and the deviation from associativity is bounded as for `GroupMul`
(`Proofs.Cpp.Group.mul_assoc_err`). -/

theorem mul_float_op (x y : Flt p) : (x * y).v = roundP p (x.v * y.v) := rfl

/-! ## `MonoidMax` / `MonoidMin` with infinities -/

/-- A floating value without NaN: `-∞`, a finite value, or `+∞` (the finite values are the rationals of the
format). `max`/`min` are exact. -/
inductive XF where
  | negInf
  | fin (q : Rat)
  | posInf
  deriving DecidableEq

namespace XF

def le : XF → XF → Prop
  | negInf, _ => True
  | fin _, negInf => False
  | fin a, fin b => a ≤ b
  | fin _, posInf => True
  | posInf, posInf => True
  | posInf, _ => False

instance : LE XF := ⟨le⟩

instance decLe (a b : XF) : Decidable (a ≤ b) := by
  cases a <;> cases b <;> simp only [LE.le, le] <;> infer_instance

instance : LinearOrder XF where
  le := le
  le_refl a := by cases a <;> simp [le]
  le_trans a b c := by cases a <;> cases b <;> cases c <;> simp [le] <;> exact Rat.le_trans
  le_antisymm a b := by
    cases a <;> cases b <;> simp [le]
    intro h1 h2; exact Rat.le_antisymm h1 h2
  le_total a b := by cases a <;> cases b <;> simp [le]; exact Rat.le_total
  toDecidableLE := decLe

end XF

/-- `numeric_limits` of a floating type with infinities (`has_infinity`): the identity of `MonoidMax` is `-∞`, of
`MonoidMin` `+∞`. The finite extremes are the format's largest value `big`. -/
@[instance_reducible] def floatTraits (tag : String) (big : Rat) : NumericTraits tag XF where
  isFloatingPoint := true
  hasInfinity := true
  minimum := XF.fin (1 / big)
  maximum := XF.fin big
  lowest := XF.fin (-big)
  infinity := XF.posInf
  negativeInfinity := XF.negInf

/-- On a floating type with infinities `e()` of `MonoidMax` is `-∞` and an identity for every value (no NaN). -/
theorem max_float_identity (big : Rat) (x : XF) :
    maxOp (@maxIdentity XF (floatTraits "T" big)) x = x ∧ maxOp x (@maxIdentity XF (floatTraits "T" big)) = x := by
  let _ := floatTraits "T" big
  exact MonoidMath.max_identity x (show XF.negInf ≤ x by cases x <;> trivial)

theorem min_float_identity (big : Rat) (x : XF) :
    minOp (@minIdentity XF (floatTraits "T" big)) x = x ∧ minOp x (@minIdentity XF (floatTraits "T" big)) = x := by
  let _ := floatTraits "T" big
  exact MonoidMath.min_identity x (show x ≤ XF.posInf by cases x <;> trivial)

end Proofs.Cpp.Monoid
