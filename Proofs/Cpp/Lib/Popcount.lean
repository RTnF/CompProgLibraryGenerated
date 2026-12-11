import Proofs.Cpp.Prelude

namespace Proofs.Cpp

/-- `std::popcount`: the number of the one bits of an unsigned word of the width. -/
def popcount : Nat → Nat → Nat
  | 0, _ => 0
  | width + 1, n => n % 2 + popcount width (n / 2)

theorem popcount_le (width n : Nat) : popcount width n ≤ width := by
  induction width generalizing n with
  | zero => simp [popcount]
  | succ width ih =>
    have := ih (n / 2)
    simp only [popcount]
    omega

end Proofs.Cpp
