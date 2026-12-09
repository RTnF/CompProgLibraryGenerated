import Proofs.Cpp.Lib.RoundLD
/-
Binary64 (IEC 60559 double) values and operations for the translated `double` code (docs/translation.md,
docs/trust_policy.md). Finite values are rationals (the two zeros and all NaN payloads are identified),
rounding is to nearest, ties to even, with subnormals and signed overflow. `std::nextafter`, `std::isfinite`
and the comparisons are exact; `log`, `sqrt`, `cos` are left abstract (`F64.Libm`) and specified by
error bounds where they are used.
-/

namespace Proofs.Cpp

/-! ### Rounding -/

inductive RoundedBinary64 where
  | finite (value : Rat)
  | negInf
  | posInf
  deriving DecidableEq, Repr

def minNormal64 : Rat := 1 / 2 ^ 1022

def minSubnormal64 : Rat := 1 / 2 ^ 1074

def maxFinite64 : Rat := (2 ^ 53 - 1) * 2 ^ 971

/-- Round a finite exact result to binary64 in the nearest, ties-to-even mode.
Zero is represented by its rational value. The two overflow results retain their signs. -/
def roundBinary64 (q : Rat) : RoundedBinary64 :=
  if |q| < minNormal64 then
    .finite ((roundEven (q / minSubnormal64) : Rat) * minSubnormal64)
  else
    let rounded := roundP 53 q
    if rounded < -maxFinite64 then .negInf
    else if maxFinite64 < rounded then .posInf
    else .finite rounded

theorem lattice_round_error (q step : Rat) (positive : 0 < step) :
    |(roundEven (q / step) : Rat) * step - q| ≤ step / 2 := by
  have reexpressed : (roundEven (q / step) : Rat) * step - q =
      ((roundEven (q / step) : Rat) - q / step) * step := by
    rw [sub_mul, div_mul_cancel₀ _ positive.ne']
  rw [reexpressed, abs_mul, abs_of_pos positive]
  exact (mul_le_mul_of_nonneg_right (roundEven_err (q / step)) positive.le).trans_eq (by ring)

theorem roundBinary64_underflow (q : Rat) (small : |q| < minNormal64) :
    roundBinary64 q = .finite ((roundEven (q / minSubnormal64) : Rat) * minSubnormal64) := by
  simp [roundBinary64, small]

theorem roundBinary64_regular (q : Rat) (normal : minNormal64 ≤ |q|)
    (lower : -maxFinite64 ≤ roundP 53 q) (upper : roundP 53 q ≤ maxFinite64) :
    roundBinary64 q = .finite (roundP 53 q) := by
  simp [roundBinary64, not_lt.mpr normal, not_lt.mpr lower, not_lt.mpr upper]

theorem roundBinary64_overflow_positive (q : Rat) (normal : minNormal64 ≤ |q|)
    (upper : maxFinite64 < roundP 53 q) :
    roundBinary64 q = .posInf := by
  have limitPositive : 0 ≤ maxFinite64 := by
    unfold maxFinite64
    apply mul_nonneg
    · norm_num
    · positivity
  have lower : ¬ roundP 53 q < -maxFinite64 := by linarith
  simp [roundBinary64, not_lt.mpr normal, lower, upper]

theorem roundBinary64_overflow_negative (q : Rat) (normal : minNormal64 ≤ |q|)
    (lower : roundP 53 q < -maxFinite64) :
    roundBinary64 q = .negInf := by
  simp [roundBinary64, not_lt.mpr normal, lower]

theorem roundBinary64_finite_error {q v : Rat} (valid : roundBinary64 q = .finite v) :
    |v - q| ≤ max (|q| / 2 ^ 53) (minSubnormal64 / 2) := by
  unfold roundBinary64 at valid
  split at valid
  · cases valid
    exact (lattice_round_error q minSubnormal64 (by unfold minSubnormal64; positivity)).trans (le_max_right _ _)
  · dsimp only at valid
    split at valid
    · cases valid
    · split at valid
      · cases valid
      · cases valid
        exact (roundP_err 53 (by decide) q).trans (le_max_left _ _)

/-! ### AdjacentBinary64 -/

def fractionCount : Nat := 2 ^ 52

def infinityMagnitude : Nat := 2047 * fractionCount

def magnitudeExponent (bits : Nat) : Nat := bits / fractionCount

def magnitudeMantissa (bits : Nat) : Nat :=
  (if magnitudeExponent bits = 0 then 0 else fractionCount) + bits % fractionCount

def magnitudeScale (exponent : Nat) : Int := (max 1 exponent : Int) - 1075

def magnitudeValue (bits : Nat) : Rat :=
  (magnitudeMantissa bits : Rat) * pow2 (magnitudeScale (magnitudeExponent bits))

private theorem fractionPositive : 0 < fractionCount := Nat.pow_pos (by decide)

private theorem mantissaBound (bits : Nat) : magnitudeMantissa bits < 2 * fractionCount := by
  have bound := Nat.mod_lt bits fractionPositive
  unfold magnitudeMantissa
  split <;> omega

private theorem scaleMono {a b : Int} (le : a ≤ b) : pow2 a ≤ pow2 b := by
  rw [pow2_eq, pow2_eq]
  exact zpow_le_zpow_right₀ (by norm_num) le

theorem magnitudeValue_strict : StrictMono magnitudeValue := by
  intro a b less
  have order : magnitudeExponent a ≤ magnitudeExponent b := Nat.div_le_div_right less.le
  unfold magnitudeValue
  by_cases same : magnitudeExponent a = magnitudeExponent b
  · rw [same]
    apply mul_lt_mul_of_pos_right _ (pow2_pos _)
    have rema := Nat.mod_add_div a fractionCount
    have remb := Nat.mod_add_div b fractionCount
    change a / fractionCount = b / fractionCount at same
    have modLess : a % fractionCount < b % fractionCount := by
      rw [same] at rema
      omega
    exact_mod_cast (show magnitudeMantissa a < magnitudeMantissa b by
      unfold magnitudeMantissa
      rw [show magnitudeExponent a = magnitudeExponent b from same]
      omega)
  · have exponentLess : magnitudeExponent a < magnitudeExponent b := lt_of_le_of_ne order same
    have mantissaB : fractionCount ≤ magnitudeMantissa b := by
      unfold magnitudeMantissa
      rw [if_neg (by omega)]
      omega
    by_cases subnormalA : magnitudeExponent a = 0
    · have scaleLe : magnitudeScale (magnitudeExponent a) ≤ magnitudeScale (magnitudeExponent b) := by
        unfold magnitudeScale
        rw [subnormalA]
        omega
      have mantissaA : magnitudeMantissa a < fractionCount := by
        unfold magnitudeMantissa
        simp only [subnormalA, if_true, zero_add]
        exact Nat.mod_lt _ fractionPositive
      calc
        (magnitudeMantissa a : Rat) * pow2 (magnitudeScale (magnitudeExponent a)) <
          (fractionCount : Rat) * pow2 (magnitudeScale (magnitudeExponent a)) :=
            mul_lt_mul_of_pos_right (by exact_mod_cast mantissaA) (pow2_pos _)
        _ ≤ (fractionCount : Rat) * pow2 (magnitudeScale (magnitudeExponent b)) :=
            mul_le_mul_of_nonneg_left (scaleMono scaleLe) (by positivity)
        _ ≤ (magnitudeMantissa b : Rat) * pow2 (magnitudeScale (magnitudeExponent b)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast mantissaB) (pow2_pos _).le
    · have scaleLe : magnitudeScale (magnitudeExponent a) + 1 ≤ magnitudeScale (magnitudeExponent b) := by
        unfold magnitudeScale
        omega
      calc
        (magnitudeMantissa a : Rat) * pow2 (magnitudeScale (magnitudeExponent a)) <
          (2 * (fractionCount : Rat)) * pow2 (magnitudeScale (magnitudeExponent a)) :=
            mul_lt_mul_of_pos_right (by exact_mod_cast mantissaBound a) (pow2_pos _)
        _ = (fractionCount : Rat) * pow2 (magnitudeScale (magnitudeExponent a) + 1) := by
            rw [pow2_succ]
            ring
        _ ≤ (fractionCount : Rat) * pow2 (magnitudeScale (magnitudeExponent b)) :=
            mul_le_mul_of_nonneg_left (scaleMono scaleLe) (by positivity)
        _ ≤ (magnitudeMantissa b : Rat) * pow2 (magnitudeScale (magnitudeExponent b)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast mantissaB) (pow2_pos _).le

theorem magnitudeValue_zero : magnitudeValue 0 = 0 := by
  unfold magnitudeValue magnitudeMantissa magnitudeExponent
  simp

/-- A finite encoding with a single representation for zero. -/
def representable64 (q : Rat) : Prop :=
  ∃ magnitude < infinityMagnitude, q = magnitudeValue magnitude ∨ q = -magnitudeValue magnitude

theorem magnitudeValue_nonnegative (bits : Nat) : 0 ≤ magnitudeValue bits := by
  calc 0 = magnitudeValue 0 := magnitudeValue_zero.symm
    _ ≤ magnitudeValue bits := magnitudeValue_strict.monotone (Nat.zero_le _)

/-- For every positive binary64 encoding, the preceding encoding is the greatest
representable value strictly below it. -/
theorem positive_predecessor {bits : Nat} (positive : 0 < bits) (finite : bits < infinityMagnitude) :
    representable64 (magnitudeValue (bits - 1)) ∧
    magnitudeValue (bits - 1) < magnitudeValue bits ∧
    ∀ q, representable64 q → q < magnitudeValue bits → q ≤ magnitudeValue (bits - 1) := by
  refine ⟨⟨bits - 1, by omega, Or.inl rfl⟩, magnitudeValue_strict (by omega), ?_⟩
  intro q ⟨m, _, direction⟩ less
  rcases direction with equal | equal
  · rw [equal] at less ⊢
    have h := magnitudeValue_strict.lt_iff_lt.mp less
    exact magnitudeValue_strict.monotone (by omega)
  · rw [equal]
    have h := magnitudeValue_nonnegative m
    have h' := magnitudeValue_nonnegative (bits - 1)
    linarith

/-- Below negative zero, the predecessor is the smallest negative subnormal. -/
theorem zero_predecessor (oneFinite : 1 < infinityMagnitude) :
    representable64 (-magnitudeValue 1) ∧ -magnitudeValue 1 < 0 ∧
    ∀ q, representable64 q → q < 0 → q ≤ -magnitudeValue 1 := by
  have onePositive : 0 < magnitudeValue 1 := by
    rw [← magnitudeValue_zero]
    exact magnitudeValue_strict (by decide)
  refine ⟨⟨1, oneFinite, Or.inr rfl⟩, neg_neg_of_pos onePositive, ?_⟩
  intro q ⟨m, _, direction⟩ less
  rcases direction with equal | equal
  · rw [equal] at less
    exact (not_lt_of_ge (magnitudeValue_nonnegative m) less).elim
  · have oneLe : 1 ≤ m := by
      by_contra! small
      rw [equal, show m = 0 by omega, magnitudeValue_zero, neg_zero] at less
      exact (lt_irrefl _ less)
    rw [equal]
    exact neg_le_neg (magnitudeValue_strict.monotone oneLe)

theorem negative_predecessor {bits : Nat} (finiteNext : bits + 1 < infinityMagnitude) :
    representable64 (-magnitudeValue (bits + 1)) ∧
    -magnitudeValue (bits + 1) < -magnitudeValue bits ∧
    ∀ q, representable64 q → q < -magnitudeValue bits → q ≤ -magnitudeValue (bits + 1) := by
  refine ⟨⟨bits + 1, finiteNext, Or.inr rfl⟩, neg_lt_neg (magnitudeValue_strict (by omega)), ?_⟩
  intro q ⟨m, _, direction⟩ less
  rcases direction with equal | equal
  · rw [equal] at less
    have h := magnitudeValue_nonnegative m
    have h' := magnitudeValue_nonnegative bits
    linarith
  · rw [equal] at less ⊢
    have h := magnitudeValue_strict.lt_iff_lt.mp (neg_lt_neg_iff.mp less)
    exact neg_le_neg (magnitudeValue_strict.monotone (by omega))

/-! ### Binary64Gap -/

private theorem quotient_remainder_succ (n radix : Nat) (pos : 0 < radix) :
    let e := n / radix
    let m := n % radix
    ((n + 1) / radix = e ∧ (n + 1) % radix = m + 1) ∨
      ((n + 1) / radix = e + 1 ∧ (n + 1) % radix = 0 ∧ m + 1 = radix) := by
  let e := n / radix
  let m := n % radix
  change ((n + 1) / radix = e ∧ (n + 1) % radix = m + 1) ∨
    ((n + 1) / radix = e + 1 ∧ (n + 1) % radix = 0 ∧ m + 1 = radix)
  have atN : m + radix * e = n := Nat.mod_add_div n radix
  have next : n + 1 = radix * e + (m + 1) := by
    calc n + 1 = (m + radix * e) + 1 := congrArg (· + 1) atN.symm
      _ = _ := by ac_rfl
  by_cases internal : m + 1 < radix
  · left
    rw [next, Nat.mul_add_div pos, Nat.div_eq_of_lt internal, add_zero,
      Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt internal]
    exact ⟨rfl, rfl⟩
  · have top : m + 1 = radix := le_antisymm (Nat.mod_lt n pos) (Nat.le_of_not_gt internal)
    have nextBoundary : n + 1 = radix * (e + 1) := by rw [next, top, Nat.mul_add, Nat.mul_one]
    right
    rw [nextBoundary, Nat.mul_comm radix (e + 1), Nat.mul_div_cancel _ pos, Nat.mul_mod_left]
    exact ⟨rfl, rfl, top⟩

private theorem next_magnitudeScale (e : Nat) (h : e ≠ 0) :
    magnitudeScale (e + 1) = magnitudeScale e + 1 := by
  have h1 : 1 ≤ e := Nat.pos_of_ne_zero h
  have h2 : 1 ≤ e + 1 := h1.trans (Nat.le_succ e)
  unfold magnitudeScale
  rw [max_eq_right (show (1 : Int) ≤ (e : Int) by exact_mod_cast h1),
    max_eq_right (show (1 : Int) ≤ ((e + 1 : Nat) : Int) by exact_mod_cast h2),
    Nat.cast_add, Nat.cast_one]
  omega

private theorem magnitude_formula (n : Nat) :
    magnitudeValue n =
      ((if magnitudeExponent n = 0 then 0 else (fractionCount : Rat)) + (n % fractionCount : Nat)) *
        pow2 (magnitudeScale (magnitudeExponent n)) := by
  unfold magnitudeValue magnitudeMantissa
  rw [Nat.cast_add]
  split <;> simp

theorem magnitudeValue_gap (n : Nat) :
    magnitudeValue (n + 1) - magnitudeValue n = pow2 (magnitudeScale (magnitudeExponent n)) := by
  obtain hs | hs := quotient_remainder_succ n fractionCount (by decide)
  · obtain ⟨he', hm⟩ := hs
    have he : magnitudeExponent (n + 1) = magnitudeExponent n := he'
    rw [magnitude_formula (n + 1), magnitude_formula n, he, hm, Nat.cast_add, Nat.cast_one]
    ring
  · obtain ⟨he', hm, top⟩ := hs
    have he : magnitudeExponent (n + 1) = magnitudeExponent n + 1 := he'
    have h : ((n % fractionCount : Nat) : Rat) + 1 = fractionCount := by exact_mod_cast top
    rw [magnitude_formula (n + 1), magnitude_formula n, he, hm]
    simp only [Nat.add_one_ne_zero, ite_false, Nat.cast_zero, add_zero]
    generalize magnitudeExponent n = e
    by_cases hz : e = 0
    · subst e
      rw [show magnitudeScale (0 + 1) = magnitudeScale 0 by decide]
      simp only [ite_true, zero_add]
      rw [← sub_mul, ← h]
      ring
    · rw [next_magnitudeScale e hz, pow2_succ, ite_eq_right hz]
      set spacing := pow2 (magnitudeScale e)
      calc (fractionCount : Rat) * (2 * spacing) -
            ((fractionCount : Rat) + (n % fractionCount : Nat)) * spacing =
          ((fractionCount : Rat) - (n % fractionCount : Nat)) * spacing := by ring
        _ = spacing := by rw [← h]; ring

/-! ### FiniteInterval -/

structure Predecessor64 (high pred : Rat) : Prop where
  finite : representable64 pred
  strictlyBelow : pred < high
  greatest : ∀ q, representable64 q → q < high → q ≤ pred

theorem finite_predecessor_exists {low high : Rat}
    (leftFinite : representable64 low) (rightFinite : representable64 high) (ordered : low < high) :
    ∃ pred, Predecessor64 high pred := by
  obtain ⟨b, hb, sign⟩ := rightFinite
  have oneFinite : 1 < infinityMagnitude := by decide
  rcases sign with pos | neg
  · rw [pos] at ordered ⊢
    by_cases zero : b = 0
    · subst b
      rw [magnitudeValue_zero]
      have ⟨h1, h2, h3⟩ := zero_predecessor oneFinite
      exact ⟨_, h1, h2, h3⟩
    · have ⟨h1, h2, h3⟩ := positive_predecessor (Nat.pos_of_ne_zero zero) hb
      exact ⟨_, h1, h2, h3⟩
  · rw [neg] at ordered ⊢
    have finiteNext : b + 1 < infinityMagnitude := by
      obtain ⟨a, ha, sign⟩ := leftFinite
      rcases sign with lpos | lneg
      · rw [lpos] at ordered
        have h1 := magnitudeValue_nonnegative a
        have h2 := magnitudeValue_nonnegative b
        linarith
      · rw [lneg] at ordered
        have hab := magnitudeValue_strict.lt_iff_lt.mp (neg_lt_neg_iff.mp ordered)
        omega
    have ⟨h1, h2, h3⟩ := negative_predecessor finiteNext
    exact ⟨_, h1, h2, h3⟩

theorem Predecessor64.unique {high a b : Rat} (first : Predecessor64 high a) (second : Predecessor64 high b) :
    a = b :=
  le_antisymm (second.greatest a first.finite first.strictlyBelow)
    (first.greatest b second.finite second.strictlyBelow)

/-! ### MagnitudeSearch -/

/-- Search an interval in the increasing enumeration of nonnegative finite values.
The upper end is excluded. -/
def magnitudeFloor (x : Rat) (lo hi : Nat) : Nat :=
  if narrow : lo + 1 < hi then
    let middle := (hi + lo) / 2
    if magnitudeValue middle ≤ x then magnitudeFloor x middle hi
    else magnitudeFloor x lo middle
  else lo
termination_by hi - lo
decreasing_by all_goals simp_wf <;> omega

theorem magnitudeFloor_spec (x : Rat) (lo hi : Nat)
    (interval : lo < hi) (lower : magnitudeValue lo ≤ x) (upper : x < magnitudeValue hi) :
    let found := magnitudeFloor x lo hi
    lo ≤ found ∧ found < hi ∧ magnitudeValue found ≤ x ∧ x < magnitudeValue (found + 1) := by
  rw [magnitudeFloor]
  split
  next narrow =>
    let middle := (hi + lo) / 2
    have ml : lo < middle := by dsimp [middle]; omega
    have mh : middle < hi := by dsimp [middle]; omega
    change let found :=
      if magnitudeValue middle ≤ x then magnitudeFloor x middle hi else magnitudeFloor x lo middle
      lo ≤ found ∧ found < hi ∧ magnitudeValue found ≤ x ∧ x < magnitudeValue (found + 1)
    split
    next h =>
      obtain ⟨h1, h2, h3, h4⟩ := magnitudeFloor_spec x middle hi mh h upper
      exact ⟨ml.le.trans h1, h2, h3, h4⟩
    next h =>
      obtain ⟨h1, h2, h3, h4⟩ := magnitudeFloor_spec x lo middle ml lower (lt_of_not_ge h)
      exact ⟨h1, h2.trans mh, h3, h4⟩
  next narrow =>
    have one : hi = lo + 1 := by omega
    exact ⟨le_rfl, interval, lower, one ▸ upper⟩
termination_by hi - lo
decreasing_by all_goals omega

theorem magnitudeFloor_exact {n : Nat} (valid : n < infinityMagnitude) :
    magnitudeFloor (magnitudeValue n) 0 infinityMagnitude = n := by
  have pos : 0 < infinityMagnitude := (Nat.zero_le n).trans_lt valid
  obtain ⟨_, _, lower, upper⟩ := magnitudeFloor_spec (magnitudeValue n) 0 infinityMagnitude pos
    (magnitudeValue_strict.monotone (Nat.zero_le n)) (magnitudeValue_strict valid)
  exact Nat.le_antisymm (magnitudeValue_strict.le_iff_le.mp lower)
    (Nat.lt_succ_iff.mp (magnitudeValue_strict.lt_iff_lt.mp upper))

/-- Return the next finite value below a finite input if it exists. -/
def nextDown (x : Rat) : Option Rat :=
  if x = 0 then some (-magnitudeValue 1)
  else if 0 < x then
    let bits := magnitudeFloor x 0 infinityMagnitude
    some (magnitudeValue (bits - 1))
  else
    let bits := magnitudeFloor (-x) 0 infinityMagnitude
    if bits + 1 < infinityMagnitude then some (-magnitudeValue (bits + 1)) else none

theorem nextDown_spec {lo hi : Rat} (low : representable64 lo) (high : representable64 hi)
    (ordered : lo < hi) :
    ∃ pred, nextDown hi = some pred ∧ Predecessor64 hi pred := by
  obtain ⟨bits, valid, direction⟩ := high
  by_cases zero : hi = 0
  · subst hi
    obtain ⟨a, b, c⟩ := zero_predecessor (by decide)
    exact ⟨_, by simp [nextDown], a, b, c⟩
  · rcases direction with pos | neg
    · have bitPos : 0 < bits := by
        by_contra! h
        rw [pos, show bits = 0 by omega, magnitudeValue_zero] at zero
        exact zero rfl
      have result := positive_predecessor bitPos valid
      refine ⟨magnitudeValue (bits - 1), ?_, ?_⟩
      · have valPositive : 0 < hi := by
          rw [pos, ← magnitudeValue_zero]
          exact magnitudeValue_strict bitPos
        unfold nextDown
        rw [if_neg zero, if_pos valPositive, pos, magnitudeFloor_exact valid]
      · rw [pos]
        exact ⟨result.1, result.2.1, result.2.2⟩
    · have valNonpositive : ¬ 0 < hi := by
        rw [neg]
        linarith [magnitudeValue_nonnegative bits]
      have finiteNext : bits + 1 < infinityMagnitude := by
        obtain ⟨m, mValid, sign⟩ := low
        rcases sign with positive | negative
        · rw [positive, neg] at ordered
          linarith [magnitudeValue_nonnegative m, magnitudeValue_nonnegative bits]
        · rw [negative, neg] at ordered
          have := magnitudeValue_strict.lt_iff_lt.mp (neg_lt_neg_iff.mp ordered)
          omega
      obtain ⟨a, b, c⟩ := negative_predecessor finiteNext
      refine ⟨_, ?_, by rw [neg]; exact ⟨a, b, c⟩⟩
      have arg : -hi = magnitudeValue bits := by rw [neg, neg_neg]
      simp [nextDown, zero, valNonpositive, arg, magnitudeFloor_exact valid, finiteNext]

/-! ### FloatOps -/

/-- Binary64 values observed numerically, identifying the two zeros and all NaN payloads. -/
inductive F64 where
  | finite (value : Rat)
  | negInf
  | posInf
  | nan
  deriving Repr, DecidableEq

namespace F64

def round (value : Rat) : F64 :=
  match roundBinary64 value with
  | .finite x => .finite x
  | .negInf => .negInf
  | .posInf => .posInf

def finiteValue : F64 → Bool
  | .finite _ => true
  | _ => false

def negate : F64 → F64
  | .finite x => .finite (-x)
  | .negInf => .posInf
  | .posInf => .negInf
  | .nan => .nan

def add : F64 → F64 → F64
  | .nan, _ | _, .nan => .nan
  | .negInf, .posInf | .posInf, .negInf => .nan
  | .negInf, _ | _, .negInf => .negInf
  | .posInf, _ | _, .posInf => .posInf
  | .finite x, .finite y => round (x + y)

def sub (x y : F64) : F64 := add x (negate y)

private def withSign (negative : Bool) : F64 := if negative then .negInf else .posInf

private def negative : F64 → Bool
  | .finite x => decide (x < 0)
  | .negInf => true
  | _ => false

def mul : F64 → F64 → F64
  | .nan, _ | _, .nan => .nan
  | .finite x, .finite y => round (x * y)
  | .finite x, y => if x = 0 then .nan else withSign ((decide (x < 0)) != (negative y))
  | x, .finite y => if y = 0 then .nan else withSign ((negative x) != decide (y < 0))
  | x, y => withSign (negative x != negative y)

/-- Division on the fragment with a finite, positive denominator. -/
def divPositive (x y : F64) : F64 :=
  match y with
  | .finite q =>
    if 0 < q then
      match x with
      | .finite p => round (p / q)
      | value => value
    else .nan
  | _ => .nan

def less : F64 → F64 → Bool
  | .nan, _ | _, .nan => false
  | .negInf, .negInf | .posInf, .posInf => false
  | .negInf, _ | _, .posInf => true
  | .posInf, _ | _, .negInf => false
  | .finite x, .finite y => decide (x < y)

def equal : F64 → F64 → Bool
  | .nan, _ | _, .nan => false
  | x, y => decide (x = y)

def lessEqual (x y : F64) : Bool := less x y || equal x y

def down : F64 → F64
  | .finite x => match nextDown x with
    | some y => .finite y
    | none => .negInf
  | .posInf => .finite maxFinite64
  | .negInf => .negInf
  | .nan => .nan

def nextAfter (x y : F64) : F64 :=
  if less y x then down x
  else if less x y then negate (down (negate x))
  else if equal x y then y
  else .nan

/-- Specifications can quantify over the scalar libm implementation independently
of the rounding and branching model. -/
class Libm where
  log : F64 → F64
  sqrt : F64 → F64
  cos : F64 → F64

end F64

/-! ### RoundingLimits -/

private theorem roundEven_le_int {q : Rat} {z : Int} (bound : q ≤ z) :
    roundEven q ≤ z := by
  have lo := Int.floor_le q
  have f : ⌊q⌋ ≤ z := by exact_mod_cast lo.trans bound
  by_cases same : ⌊q⌋ = z
  · have equal : q = (z : Rat) := by rw [same] at lo; exact le_antisymm bound lo
    rw [equal, roundEven_int]
  · have below : ⌊q⌋ + 1 ≤ z := by omega
    change q.floor + 1 ≤ z at below
    dsimp only [roundEven]
    split_ifs <;> omega

private theorem roundEven_nonnegative {q : Rat} (h : 0 ≤ q) : 0 ≤ roundEven q := by
  have f : 0 ≤ ⌊q⌋ := Int.floor_nonneg.mpr h
  change 0 ≤ q.floor at f
  dsimp only [roundEven]
  split_ifs <;> omega

private theorem pow2_strict : StrictMono pow2 := by
  intro a b hab
  rw [pow2_eq, pow2_eq]
  exact zpow_lt_zpow_right₀ (by norm_num) hab

theorem pow2_div_integer {a b : Int} (h : b ≤ a) :
    pow2 a / pow2 b = ((2 ^ (a - b).toNat : Nat) : Rat) := by
  rw [pow2_eq, pow2_eq, ← zpow_sub₀ (by norm_num)]
  rw [show a - b = ((a - b).toNat : Int) from (Int.toNat_of_nonneg (sub_nonneg.mpr h)).symm]
  rw [zpow_natCast]
  norm_cast

theorem roundP_53_pow_limit {q : Rat} {power : Int} (nonnegative : 0 ≤ q) (bound : q ≤ pow2 power) :
    0 ≤ roundP 53 q ∧ roundP 53 q ≤ pow2 power := by
  by_cases zero : q = 0
  · simp [zero, roundP, (pow2_pos _).le]
  have hz : 0 < q := lt_of_le_of_ne nonnegative (Ne.symm zero)
  have floorBound : log2Floor q ≤ power :=
    pow2_strict.le_iff_le.mp ((log2Floor_le q hz).trans bound)
  let e := log2Floor q - 52
  have eBound : e ≤ power := by dsimp [e]; omega
  have e0 : 0 < pow2 e := pow2_pos _
  have exactRound : roundP 53 q = (roundEven (q / pow2 e) : Rat) * pow2 e := by
    unfold roundP
    rw [if_neg zero]
    simp only [if_neg (not_lt_of_ge nonnegative), one_mul]
    rfl
  rw [exactRound]
  refine ⟨mul_nonneg (by exact_mod_cast roundEven_nonnegative (div_nonneg nonnegative e0.le)) e0.le, ?_⟩
  have via := div_le_div_of_nonneg_right bound e0.le
  rw [pow2_div_integer eBound] at via
  let m : Int := (2 ^ (power - e).toNat : Nat)
  have r : roundEven (q / pow2 e) ≤ m := roundEven_le_int (by exact_mod_cast via)
  apply (le_div_iff₀ e0).mp
  calc (roundEven (q / pow2 e) : Rat) ≤ m := by exact_mod_cast r
    _ = pow2 power / pow2 e := by rw [pow2_div_integer eBound]; norm_cast

theorem roundF64_nonnegative_pow_limit {q : Rat} {power : Int}
    (nonnegative : 0 ≤ q) (bound : q ≤ pow2 power)
    (normal : minNormal64 ≤ pow2 power) (finiteBound : pow2 power ≤ maxFinite64) :
    ∃ value, F64.round q = .finite value ∧ 0 ≤ value ∧ value ≤ pow2 power := by
  have max0 : 0 ≤ maxFinite64 := (pow2_pos power).le.trans finiteBound
  by_cases small : |q| < minNormal64
  · let step := minSubnormal64
    have step0 : 0 < step := by unfold step minSubnormal64; positivity
    let m : Int := 2 ^ 52
    have threshold : minNormal64 = (m : Rat) * step := by
      simp only [m, step, minNormal64, minSubnormal64, Int.cast_pow, Int.cast_ofNat]
      rw [show (2 : Rat) ^ 1074 = 2 ^ 1022 * 2 ^ 52 by rw [← pow_add]]
      field_simp
    have divBound : q / step ≤ (m : Rat) :=
      (div_le_iff₀ step0).mpr (by rw [← threshold]; simpa [abs_of_nonneg nonnegative] using small.le)
    let index := roundEven (q / step)
    refine ⟨(index : Rat) * step, ?_, ?_, ?_⟩
    · simp [F64.round, roundBinary64_underflow q small, step, index]
    · exact mul_nonneg (by exact_mod_cast roundEven_nonnegative (div_nonneg nonnegative step0.le)) step0.le
    · have h := mul_le_mul_of_nonneg_right (show (index : Rat) ≤ m by exact_mod_cast roundEven_le_int divBound) step0.le
      exact (h.trans_eq threshold.symm).trans normal
  · obtain ⟨lo, hi⟩ := roundP_53_pow_limit nonnegative bound
    have within := hi.trans finiteBound
    refine ⟨roundP 53 q, ?_, lo, hi⟩
    have lower : -maxFinite64 ≤ roundP 53 q := (neg_nonpos.mpr max0).trans lo
    simp [F64.round, roundBinary64_regular q (le_of_not_gt small) lower within]


theorem roundP_negate (q : Rat) : roundP 53 (-q) = -roundP 53 q := by
  rcases lt_trichotomy q 0 with negative | zero | positive
  · have hn : -q ≠ 0 := by linarith
    have hq : q ≠ 0 := negative.ne
    have hp : ¬ -q < 0 := by linarith
    simp [roundP, hn, hq, hp, negative]
  · simp [zero, roundP]
  · have hn : -q ≠ 0 := by linarith
    have hq : q ≠ 0 := positive.ne'
    have hp : -q < 0 := by linarith
    simp [roundP, hn, hq, hp, not_lt_of_ge positive.le]

theorem maxFinite_positive : 0 < maxFinite64 := by
  unfold maxFinite64
  exact mul_pos (by norm_num) (by positivity)

theorem maxFinite_as_grid :
    maxFinite64 = ((2 ^ 53 - 1 : Nat) : Rat) * pow2 971 := by
  unfold maxFinite64
  rw [pow2_eq, show (971 : Int) = (971 : Nat) by rfl, zpow_natCast]
  norm_num

private theorem maxFinite_below_power : maxFinite64 < pow2 1024 := by
  rw [maxFinite_as_grid, pow2_eq, pow2_eq, show (1024 : Int) = (1024 : Nat) by rfl,
    show (971 : Int) = (971 : Nat) by rfl, zpow_natCast, zpow_natCast]
  rw [show (2 : Rat) ^ 1024 = 2 ^ 53 * 2 ^ 971 by rw [← pow_add]]
  exact mul_lt_mul_of_pos_right (by norm_num) (by positivity)

private theorem roundP_bounded_by_max {q : Rat} (q0 : 0 ≤ q) (upper : q ≤ maxFinite64) :
    0 ≤ roundP 53 q ∧ roundP 53 q ≤ maxFinite64 := by
  by_cases zero : q = 0
  · simp [zero, roundP, maxFinite_positive.le]
  have hq : 0 < q := lt_of_le_of_ne q0 (Ne.symm zero)
  have logBound : log2Floor q < 1024 :=
    pow2_strict.lt_iff_lt.mp (((log2Floor_le q hq).trans upper).trans_lt maxFinite_below_power)
  let e := log2Floor q - 52
  have eBound : e ≤ 971 := by dsimp [e]; omega
  have e0 : 0 < pow2 e := pow2_pos _
  have exactRound : roundP 53 q = (roundEven (q / pow2 e) : Rat) * pow2 e := by
    unfold roundP
    rw [if_neg zero]
    simp only [if_neg (not_lt_of_ge q0), one_mul]
    rfl
  rw [exactRound]
  refine ⟨mul_nonneg (by exact_mod_cast roundEven_nonnegative (div_nonneg q0 e0.le)) e0.le, ?_⟩
  let m : Int := ((2 ^ 53 - 1) * 2 ^ (971 - e).toNat : Nat)
  have grid : maxFinite64 / pow2 e = (m : Rat) := by
    rw [maxFinite_as_grid, mul_div_assoc, pow2_div_integer eBound]
    simp [m]
  have r : roundEven (q / pow2 e) ≤ m := roundEven_le_int (by
    rw [← grid]
    exact div_le_div_of_nonneg_right upper e0.le)
  apply (le_div_iff₀ e0).mp
  rw [grid]
  exact_mod_cast r

theorem roundF64_in_bounds {q : Rat} (inRange : |q| ≤ maxFinite64) :
    ∃ v, F64.round q = .finite v ∧ |v| ≤ maxFinite64 := by
  have max0 := maxFinite_positive.le
  by_cases small : |q| < minNormal64
  · let step := minSubnormal64
    have e0 : 0 < step := by dsimp [step, minSubnormal64]; positivity
    have vBound := lattice_round_error q step e0
    let v := (roundEven (q / step) : Rat) * step
    have tri := abs_sub_le v q 0
    rw [sub_zero, sub_zero] at tri
    refine ⟨v, by simp [F64.round, roundBinary64_underflow q small, v, step], ?_⟩
    have rhs : step / 2 + minNormal64 ≤ maxFinite64 := by
      have tiny1 : step ≤ 1 := by
        dsimp [step, minSubnormal64]
        apply (div_le_iff₀ (by positivity)).2
        simpa only [one_mul] using (one_le_pow₀ (by decide : (1 : Rat) ≤ 2) (n := 1074))
      have tiny2 : minNormal64 ≤ 1 := by
        unfold minNormal64
        apply (div_le_iff₀ (by positivity)).2
        simpa only [one_mul] using (one_le_pow₀ (by decide : (1 : Rat) ≤ 2) (n := 1022))
      have huge : (2 : Rat) ≤ maxFinite64 := by
        unfold maxFinite64
        have mf : (2 : Rat) ≤ 2 ^ 53 - 1 := by norm_num
        have p1 : (1 : Rat) ≤ 2 ^ 971 := one_le_pow₀ (by decide)
        simpa only [mul_one] using mul_le_mul mf p1 (by norm_num) ((by norm_num : (0 : Rat) ≤ 2).trans mf)
      linarith
    linarith
  · have result : |roundP 53 q| ≤ maxFinite64 := by
      by_cases sign : 0 ≤ q
      · rw [abs_of_nonneg sign] at inRange
        obtain ⟨lo, hi⟩ := roundP_bounded_by_max sign inRange
        rwa [abs_of_nonneg lo]
      · rw [abs_of_neg (lt_of_not_ge sign)] at inRange
        obtain ⟨lo, hi⟩ := roundP_bounded_by_max (by linarith : 0 ≤ -q) inRange
        rw [roundP_negate] at lo hi
        rwa [abs_of_nonpos (by linarith : roundP 53 q ≤ 0)]
    obtain ⟨low, high⟩ := abs_le.mp result
    exact ⟨roundP 53 q, by simp [F64.round, roundBinary64_regular q (le_of_not_gt small) low high], result⟩

theorem F64_round_finite_iff {q v : Rat} :
    F64.round q = .finite v ↔ roundBinary64 q = .finite v := by
  unfold F64.round
  cases roundBinary64 q <;> simp

theorem roundF64_finite_nonnegative {q v : Rat} (hq : 0 ≤ q) (h : F64.round q = .finite v) :
    0 ≤ v := by
  have rounded := F64_round_finite_iff.mp h
  unfold roundBinary64 at rounded
  split at rounded
  · cases rounded
    have p : 0 ≤ minSubnormal64 := by unfold minSubnormal64; positivity
    have n := roundEven_nonnegative (div_nonneg hq p)
    exact mul_nonneg (by exact_mod_cast n) p
  · dsimp only at rounded
    split at rounded
    · cases rounded
    · split at rounded
      · cases rounded
      · cases rounded
        by_cases zero : q = 0
        · simp [zero, roundP]
        · have hp := lt_of_le_of_ne hq (Ne.symm zero)
          exact (roundP_53_pow_limit hq (lt_log2Floor q hp).le).1

theorem roundF64_finite_nonpositive {q v : Rat} (hq : q ≤ 0) (h : F64.round q = .finite v) :
    v ≤ 0 := by
  have rounded := F64_round_finite_iff.mp h
  unfold roundBinary64 at rounded
  split at rounded
  · cases rounded
    have p : 0 ≤ minSubnormal64 := by unfold minSubnormal64; positivity
    have nonpos : roundEven (q / minSubnormal64) ≤ 0 :=
      roundEven_le_int (by simpa using div_nonpos_of_nonpos_of_nonneg hq p)
    exact mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast nonpos) p
  · dsimp only at rounded
    split at rounded
    · cases rounded
    · split at rounded
      · cases rounded
      · cases rounded
        have h' : 0 ≤ -q := neg_nonneg.mpr hq
        by_cases zero : q = 0
        · simp [zero, roundP]
        · have hp : 0 < -q := by by_contra! hn; exact zero (by linarith)
          have bound := (roundP_53_pow_limit h' (lt_log2Floor (-q) hp).le).1
          rwa [roundP_negate, neg_nonneg] at bound

end Proofs.Cpp
