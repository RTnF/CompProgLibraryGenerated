import Proofs.Cpp.Gen.Xorshift
import Proofs.Cpp.XorshiftNormal

/-! # `xorshift` (library/random/xorshift.hpp)

The 64 bit Xorshift step `x ^= x << 7; x ^= x >> 9` on `UInt64` (wrapping as in C++), and the draws built on
it. `double` is the binary64 model of `Proofs/Cpp/Lib/Binary64.lean`.

* `init_spec`, `get_spec`: the state and one step.
* `Spec.get_int`, `Spec.get_ll` (proved in `Proofs/Cpp/XorshiftInterval.lean`): for `mi < ma` in the type,
  `mi + draw mod (ma - mi)`, in `[mi, ma)`, one step, 2 ticks.
* `Spec.unit`: `get_double()` is `unitDouble draw`, in `[0, 1)` (`Spec.unit_range`), with
  `|unitDouble w - w / 2^64| ≤ 2^-51` (`Spec.unit_error`).
* `Spec.interval`, `Spec.interval_error`: for finite `lo < hi`, `get_double(lo, hi)` is finite, in
  `[lo, hi)`, and within `max (intervalError64 lo hi) (hi - pred hi)` of `lo + (draw / 2^64) (hi - lo)`;
  `interval_fallback` gives the original formula on every other input.
* `Spec.normal_error`: for a nonzero state, under `NormalLibmAccuracy` (the accuracy of `log` and `cos`
  on the reached arguments, and the correctly rounded `sqrt`), `get_normal()` is finite and within `10^-6` of
  the Box-Muller value of the two exact draws; `Spec.normal_zero`: `+∞` for state 0 under the IEC 60559
  special values. The accuracy of `log` and `cos` is a hypothesis: the C++ standard and the glibc manual do
  not guarantee it (docs/xorshift.md).
* Every method takes O(1) ticks: `get` 1, `get_int`/`get_ll` 2, `get_double()` 3, `get_double(lo, hi)` at most 7
  on every input (`draw_time`), `get_normal` 8 for every state and every `F64.Libm` (`Spec.normal`). -/

open Std.Do Proofs.Cpp Proofs.Cpp.Gen

namespace Proofs.Cpp.Xorshift

/-- The state after one step. -/
def xnext (s : UInt64) : UInt64 :=
  let x := s ^^^ (s <<< 7)
  x ^^^ (x >>> 9)

theorem xnext_eq_nextWord : xnext = nextWord := rfl

/-- The state 0 is a fixed point (a full period needs a nonzero seed). -/
theorem xnext_zero : xnext 0 = 0 := by decide

/-- Every nonzero state stays nonzero. -/
theorem xnext_ne_zero {s : UInt64} (nonzero : s ≠ 0) : xnext s ≠ 0 := nextWord_ne_zero nonzero

/-- `Xor64(s)` holds the state `s`; one step. -/
theorem init_spec (s : UInt64) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.Xor64.init s ⦃⇓ r c => ⌜r.s = s ∧ c = t0 + 1⌝⦄ := by
  mvcgen [cp.Xor64.init]
  simp_all

/-- `get()` advances the state to `xnext s` and returns it; one step. -/
theorem get_spec (g : cp.Xor64) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.Xor64.get_ g ⦃⇓ r c => ⌜r.1 = xnext g.s ∧ r.2.s = xnext g.s ∧ c = t0 + 1⌝⦄ := by
  mvcgen [cp.Xor64.get_]
  simp_all +zetaDelta [xnext]

/-- `get_double(lo, hi)` outside finite `lo < hi` (an empty or reversed range, an infinity or a NaN) keeps the
original `lo + unit * (hi - lo)`; one step. -/
theorem interval_fallback (self : cp.Xor64) (t : Nat) (lo hi : F64)
    (outside : F64.less lo hi = false ∨ F64.finiteValue lo = false ∨ F64.finiteValue hi = false) :
    ⦃fun c => ⌜c = t⌝⦄ cp.Xor64.get_double_real_real self lo hi
    ⦃⇓ out c => ⌜out.1 = F64.add lo (F64.mul (rawUnit64 (nextWord self.s)) (F64.sub hi lo)) ∧
      out.2.s = nextWord self.s ∧ c ≤ t + 5⌝⦄ := by
  rcases outside with h | h | h <;>
    simp only [cp.Xor64.get_double_real_real, h, Bool.not_false, Bool.true_or, Bool.or_true,
      ite_true, Bool.false_eq_true, ite_false] <;>
    mvcgen [generated_rounded] <;> (try simp +zetaDelta at *) <;>
    (obtain ⟨unitEq, state, ticks⟩ := ‹_ = rawUnit64 (nextWord self.s) ∧ _ = nextWord self.s ∧ _ = _›
     exact ⟨by rw [unitEq], state, by omega⟩)

/-- `get_double(lo, hi)` stops within 7 ticks on every input and advances the state by one step. -/
theorem draw_time (self : cp.Xor64) (t : Nat) (lo hi : F64) :
    ⦃fun c => ⌜c = t⌝⦄ cp.Xor64.get_double_real_real self lo hi
    ⦃⇓ out c => ⌜out.2.s = nextWord self.s ∧ c ≤ t + 7⌝⦄ := by
  mvcgen [cp.Xor64.get_double_real_real, generated_rounded]
  all_goals simp +zetaDelta at *
  all_goals obtain ⟨unitEq, state, ticks⟩ :=
    ‹_ = rawUnit64 (nextWord self.s) ∧ _ = nextWord self.s ∧ _ = _›
  all_goals exact ⟨state, by omega⟩

/-! The public theorems proved in `Proofs/Cpp/XorshiftInterval.lean` and `Proofs/Cpp/XorshiftNormal.lean`. -/
namespace Spec

alias get_int := Proofs.Cpp.Xorshift.get_int_spec
alias get_ll := Proofs.Cpp.Xorshift.get_ll_spec
alias unit := Proofs.Cpp.Xorshift.generated_unit
alias unit_range := Proofs.Cpp.Xorshift.unitDouble_range
alias unit_error := Proofs.Cpp.Xorshift.unitDouble_error
alias interval := Proofs.Cpp.Xorshift.generated_interval
alias interval_error := Proofs.Cpp.Xorshift.generated_interval_error
alias normal := Proofs.Cpp.Xorshift.generated_normal
alias normal_error := Proofs.Cpp.Xorshift.generated_normal_error
alias normal_zero := Proofs.Cpp.Xorshift.generated_normal_zero

end Spec

end Proofs.Cpp.Xorshift
