import Proofs.Cpp.Lib.RoundLD

/-! # `long double` as a template argument

`LD` is `long double` for a class or function template `T`: a rational value, and `+ - * /` round the exact result
to the nearest `long double` (`roundLD`); negation, comparisons and conversions to `long double` are exact. The error
calculus `Approx x' x e` (`|x' - x| ≤ e`) bounds the result of a rounded expression against the exact one. -/

namespace Proofs.Cpp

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

/-- `long double` (x87: 64-bit significand); its conversion to `long double` is the identity. -/
abbrev LD := Flt 64

instance : ToReal LD := ⟨Flt.v⟩
instance : FromReal LD := ⟨fun q => ⟨q⟩⟩

namespace LD
@[simp] theorem add_v (a b : LD) : (a + b).v = roundLD (a.v + b.v) := rfl
@[simp] theorem sub_v (a b : LD) : (a - b).v = roundLD (a.v - b.v) := rfl
@[simp] theorem mul_v (a b : LD) : (a * b).v = roundLD (a.v * b.v) := rfl
@[simp] theorem div_v (a b : LD) : (a / b).v = roundLD (a.v / b.v) := rfl
@[simp] theorem neg_v (a : LD) : (-a).v = -a.v := rfl
@[simp] theorem lt_iff (a b : LD) : a < b ↔ a.v < b.v := Iff.rfl
@[simp] theorem toReal_v (a : LD) : Cpp.ToReal.toReal a = a.v := rfl
end LD

/-- The unit roundoff `2^-p` of a `p`-bit significand. -/
def uP (p : Nat) : Rat := 1 / 2 ^ p

theorem uP_nonneg (p : Nat) : 0 ≤ uP p := by unfold uP; positivity

/-- The unit roundoff of `long double`. -/
abbrev uLD : Rat := uP 64

theorem uLD_nonneg : 0 ≤ uLD := uP_nonneg 64

/-- `x'` approximates `x` within `e`. -/
def Approx (x' x e : Rat) : Prop := |x' - x| ≤ e

theorem Approx.exact (x : Rat) : Approx x x 0 := by simp [Approx]

theorem Approx.nonneg {x' x e : Rat} (h : Approx x' x e) : 0 ≤ e := le_trans (abs_nonneg _) h

theorem Approx.mono {x' x e f : Rat} (h : Approx x' x e) (hf : e ≤ f) : Approx x' x f := le_trans h hf

theorem Approx.abs_le {x' x e : Rat} (h : Approx x' x e) : |x'| ≤ |x| + e := by
  unfold Approx at h
  calc |x'| = |(x' - x) + x| := by ring_nf
    _ ≤ |x' - x| + |x| := abs_add_le _ _
    _ ≤ _ := by linarith

theorem Approx.rndP {p : Nat} (hp : 1 ≤ p) {y x e : Rat} (h : Approx y x e) :
    Approx (roundP p y) x (e + uP p * (|x| + e)) := by
  have hr := roundP_err p hp y
  have hy := h.abs_le
  unfold Approx at *
  calc |roundP p y - x| = |(roundP p y - y) + (y - x)| := by ring_nf
    _ ≤ |roundP p y - y| + |y - x| := abs_add_le _ _
    _ ≤ uP p * (|x| + e) + e := by
        gcongr
        calc |roundP p y - y| ≤ |y| / 2 ^ p := hr
          _ = uP p * |y| := by unfold uP; ring
          _ ≤ uP p * (|x| + e) := by gcongr; exact uP_nonneg p
    _ = _ := by ring

theorem Approx.round {y x e : Rat} (h : Approx y x e) : Approx (roundLD y) x (e + uLD * (|x| + e)) :=
  Approx.rndP (p := 64) (by norm_num) h

theorem Approx.add {x' x ex y' y ey : Rat} (hx : Approx x' x ex) (hy : Approx y' y ey) :
    Approx (x' + y') (x + y) (ex + ey) := by
  unfold Approx at *
  calc |x' + y' - (x + y)| = |(x' - x) + (y' - y)| := by ring_nf
    _ ≤ _ := le_trans (abs_add_le _ _) (by linarith)

theorem Approx.sub {x' x ex y' y ey : Rat} (hx : Approx x' x ex) (hy : Approx y' y ey) :
    Approx (x' - y') (x - y) (ex + ey) := by
  unfold Approx at *
  calc |x' - y' - (x - y)| = |(x' - x) - (y' - y)| := by ring_nf
    _ ≤ |x' - x| + |y' - y| := abs_sub _ _
    _ ≤ _ := by linarith

theorem Approx.neg {x' x e : Rat} (h : Approx x' x e) : Approx (-x') (-x) e := by
  unfold Approx at *; rw [show -x' - -x = -(x' - x) by ring, abs_neg]; exact h

theorem Approx.mul {x' x ex y' y ey : Rat} (hx : Approx x' x ex) (hy : Approx y' y ey) :
    Approx (x' * y') (x * y) (|x| * ey + |y| * ex + ex * ey) := by
  have hex := hx.nonneg
  have hey := hy.nonneg
  unfold Approx at *
  calc |x' * y' - x * y| = |x * (y' - y) + y * (x' - x) + (x' - x) * (y' - y)| := by ring_nf
    _ ≤ |x * (y' - y)| + |y * (x' - x)| + |(x' - x) * (y' - y)| := abs_add_three _ _ _
    _ = |x| * |y' - y| + |y| * |x' - x| + |x' - x| * |y' - y| := by rw [abs_mul, abs_mul, abs_mul]
    _ ≤ _ := by gcongr

/-- A quotient whose divisor is bounded away from 0: `|y| > ey`. -/
theorem Approx.div {x' x ex y' y ey : Rat} (hx : Approx x' x ex) (hy : Approx y' y ey) (hd : ey < |y|) :
    Approx (x' / y') (x / y) ((|x| * ey + |y| * ex) / (|y| * (|y| - ey))) := by
  have hex := hx.nonneg
  have hey := hy.nonneg
  have hy0 : 0 < |y| := lt_of_le_of_lt hey hd
  have hy' : |y| - ey ≤ |y'| := by
    have : |y| ≤ |y'| + |y' - y| := by
      calc |y| = |y' - (y' - y)| := by ring_nf
        _ ≤ |y'| + |y' - y| := abs_sub _ _
    unfold Approx at hy; linarith
  have hy'0 : 0 < |y'| := lt_of_lt_of_le (by linarith) hy'
  have hyne : y ≠ 0 := abs_pos.1 hy0
  have hy'ne : y' ≠ 0 := abs_pos.1 hy'0
  unfold Approx at *
  rw [div_sub_div _ _ hy'ne hyne, abs_div, abs_mul]
  have hnum : |x' * y - y' * x| ≤ |x| * ey + |y| * ex := by
    calc |x' * y - y' * x| = |y * (x' - x) - x * (y' - y)| := by ring_nf
      _ ≤ |y * (x' - x)| + |x * (y' - y)| := abs_sub _ _
      _ = |y| * |x' - x| + |x| * |y' - y| := by rw [abs_mul, abs_mul]
      _ ≤ |y| * ex + |x| * ey := by gcongr
      _ = _ := by ring
  rw [div_le_div_iff₀ (by positivity) (by nlinarith)]
  have hN : 0 ≤ |x| * ey + |y| * ex := by nlinarith [abs_nonneg x, abs_nonneg y]
  calc |x' * y - y' * x| * (|y| * (|y| - ey)) ≤ (|x| * ey + |y| * ex) * (|y| * (|y| - ey)) := by
        apply mul_le_mul_of_nonneg_right hnum; nlinarith
    _ ≤ (|x| * ey + |y| * ex) * (|y'| * |y|) := by
        apply mul_le_mul_of_nonneg_left _ hN
        rw [mul_comm |y'|]; exact mul_le_mul_of_nonneg_left hy' hy0.le

/-! ## The `long double` operations on approximate operands -/

/-- The error bounds of a rounded `+ - * /` on operands `x' ≈ x` (within `ex`) and `y' ≈ y` (within `ey`). -/
def eAdd (x ex y ey : Rat) : Rat := ex + ey + uLD * (|x + y| + (ex + ey))
def eSub (x ex y ey : Rat) : Rat := ex + ey + uLD * (|x - y| + (ex + ey))
def eMul (x ex y ey : Rat) : Rat :=
  (|x| * ey + |y| * ex + ex * ey) + uLD * (|x * y| + (|x| * ey + |y| * ex + ex * ey))
def eDiv (x ex y ey : Rat) : Rat :=
  (|x| * ey + |y| * ex) / (|y| * (|y| - ey)) + uLD * (|x / y| + (|x| * ey + |y| * ex) / (|y| * (|y| - ey)))

namespace LD

theorem add_ap {a b : LD} {x ex y ey : Rat} (ha : Approx a.v x ex) (hb : Approx b.v y ey) :
    Approx (a + b).v (x + y) (eAdd x ex y ey) := by
  have := (ha.add hb).round; simpa [eAdd, roundLD] using this

theorem sub_ap {a b : LD} {x ex y ey : Rat} (ha : Approx a.v x ex) (hb : Approx b.v y ey) :
    Approx (a - b).v (x - y) (eSub x ex y ey) := by
  have := (ha.sub hb).round; simpa [eSub, roundLD] using this

theorem mul_ap {a b : LD} {x ex y ey : Rat} (ha : Approx a.v x ex) (hb : Approx b.v y ey) :
    Approx (a * b).v (x * y) (eMul x ex y ey) := by
  have := (ha.mul hb).round; simpa [eMul, roundLD] using this

theorem div_ap {a b : LD} {x ex y ey : Rat} (ha : Approx a.v x ex) (hb : Approx b.v y ey) (hd : ey < |y|) :
    Approx (a / b).v (x / y) (eDiv x ex y ey) := by
  have := (ha.div hb hd).round; simpa [eDiv, roundLD] using this

theorem neg_ap {a : LD} {x e : Rat} (ha : Approx a.v x e) : Approx (-a).v (-x) e := by
  simpa using ha.neg

theorem self_ap (a : LD) : Approx a.v a.v 0 := Approx.exact _

end LD

/-! ## Tracking a rounded expression

An `AV` is an exact value with an error bound. Evaluating the C++ expression on `AV`s (the same operations, exact
values, propagated bounds) gives the exact result and the error bound of the `long double` evaluation. -/

structure AV where
  val : Rat
  err : Rat

namespace AV

def ex (q : Rat) : AV := ⟨q, 0⟩
def add (x y : AV) : AV := ⟨x.val + y.val, eAdd x.val x.err y.val y.err⟩
def sub (x y : AV) : AV := ⟨x.val - y.val, eSub x.val x.err y.val y.err⟩
def mul (x y : AV) : AV := ⟨x.val * y.val, eMul x.val x.err y.val y.err⟩
def div (x y : AV) : AV := ⟨x.val / y.val, eDiv x.val x.err y.val y.err⟩
def neg (x : AV) : AV := ⟨-x.val, x.err⟩

end AV

/-- The `long double` value `a` is the exact value of `x` within its bound. -/
def Tracks (a : LD) (x : AV) : Prop := Approx a.v x.val x.err

namespace Tracks

theorem leaf (a : LD) : Tracks a (AV.ex a.v) := Approx.exact _
theorem add {a b : LD} {x y : AV} (ha : Tracks a x) (hb : Tracks b y) : Tracks (a + b) (x.add y) := LD.add_ap ha hb
theorem sub {a b : LD} {x y : AV} (ha : Tracks a x) (hb : Tracks b y) : Tracks (a - b) (x.sub y) := LD.sub_ap ha hb
theorem mul {a b : LD} {x y : AV} (ha : Tracks a x) (hb : Tracks b y) : Tracks (a * b) (x.mul y) := LD.mul_ap ha hb
theorem div {a b : LD} {x y : AV} (ha : Tracks a x) (hb : Tracks b y) (hd : y.err < |y.val|) :
    Tracks (a / b) (x.div y) := LD.div_ap ha hb hd
theorem neg {a : LD} {x : AV} (ha : Tracks a x) : Tracks (-a) x.neg := LD.neg_ap ha

end Tracks

/-! ## Any precision: one rounded operation on approximate operands -/

namespace Flt

variable {p : Nat}

theorem add_ap (hp : 1 ≤ p) {a b : Flt p} {x ex y ey : Rat} (ha : Approx a.v x ex) (hb : Approx b.v y ey) :
    Approx (a + b).v (x + y) (ex + ey + uP p * (|x + y| + (ex + ey))) := (ha.add hb).rndP hp

theorem sub_ap (hp : 1 ≤ p) {a b : Flt p} {x ex y ey : Rat} (ha : Approx a.v x ex) (hb : Approx b.v y ey) :
    Approx (a - b).v (x - y) (ex + ey + uP p * (|x - y| + (ex + ey))) := (ha.sub hb).rndP hp

theorem mul_ap (hp : 1 ≤ p) {a b : Flt p} {x ex y ey : Rat} (ha : Approx a.v x ex) (hb : Approx b.v y ey) :
    Approx (a * b).v (x * y)
      ((|x| * ey + |y| * ex + ex * ey) + uP p * (|x * y| + (|x| * ey + |y| * ex + ex * ey))) := (ha.mul hb).rndP hp

theorem div_ap (hp : 1 ≤ p) {a b : Flt p} {x ex y ey : Rat} (ha : Approx a.v x ex) (hb : Approx b.v y ey)
    (hd : ey < |y|) :
    Approx (a / b).v (x / y) ((|x| * ey + |y| * ex) / (|y| * (|y| - ey)) +
      uP p * (|x / y| + (|x| * ey + |y| * ex) / (|y| * (|y| - ey)))) := (ha.div hb hd).rndP hp

/-- One rounded operation on exact operands: within `2^-p` of the exact result, relatively. -/
theorem add_err (hp : 1 ≤ p) (a b : Flt p) : Approx (a + b).v (a.v + b.v) (uP p * |a.v + b.v|) := by
  have := add_ap hp (Approx.exact a.v) (Approx.exact b.v); simpa using this

theorem sub_err (hp : 1 ≤ p) (a b : Flt p) : Approx (a - b).v (a.v - b.v) (uP p * |a.v - b.v|) := by
  have := sub_ap hp (Approx.exact a.v) (Approx.exact b.v); simpa using this

theorem mul_err (hp : 1 ≤ p) (a b : Flt p) : Approx (a * b).v (a.v * b.v) (uP p * |a.v * b.v|) := by
  have := mul_ap hp (Approx.exact a.v) (Approx.exact b.v); simpa using this

theorem div_err (hp : 1 ≤ p) (a b : Flt p) (hb : b.v ≠ 0) : Approx (a / b).v (a.v / b.v) (uP p * |a.v / b.v|) := by
  have := div_ap hp (Approx.exact a.v) (Approx.exact b.v) (by simpa using abs_pos.2 hb); simpa using this

end Flt

end Proofs.Cpp
