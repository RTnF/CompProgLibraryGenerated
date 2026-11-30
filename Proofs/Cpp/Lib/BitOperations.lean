import Proofs.Cpp.Prelude

namespace Proofs.Cpp

/-- The number of consecutive low zero bits in an unsigned word, bounded by its width. -/
def countrZero : Nat → Nat → Nat
  | 0, _ => 0
  | width + 1, n => if n % 2 = 0 then 1 + countrZero width (n / 2) else 0

theorem countrZero_spec (width n : Nat) :
    countrZero width n ≤ width ∧ 2 ^ countrZero width n ∣ n ∧
      (countrZero width n < width → ¬ 2 ^ (countrZero width n + 1) ∣ n) := by
  induction width generalizing n with
  | zero => simp [countrZero]
  | succ width ih =>
    by_cases he : n % 2 = 0
    · have hn : n = 2 * (n / 2) := by omega
      obtain ⟨hle, hd, hmax⟩ := ih (n / 2)
      simp only [countrZero, ite_eq_left he]
      refine ⟨by omega, ?_, fun hlt hd' => hmax (by omega) ?_⟩
      · rw [Nat.add_comm 1, Nat.pow_succ']
        have hd' := Nat.mul_dvd_mul_left 2 hd
        rwa [← hn] at hd'
      · rw [Nat.add_comm 1, Nat.pow_succ'] at hd'
        apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2)
        simpa only [← hn] using hd'
    · simp [countrZero, he, Nat.dvd_iff_mod_eq_zero, Nat.mod_one]

/-- `std::bit_ceil`: the least power of two not below `n` (`1` for `0`). C++ requires the result to be representable;
the model is the mathematical value and the components state that bound as a precondition. -/
def bitCeil (n : Nat) : Nat := if n ≤ 1 then 1 else 2 ^ (Nat.log2 (n - 1) + 1)

theorem bitCeil_spec (n : Nat) : n ≤ bitCeil n ∧ (∃ k, bitCeil n = 2 ^ k) ∧ (1 ≤ n → bitCeil n < 2 * n) := by
  unfold bitCeil
  split
  · exact ⟨by omega, ⟨0, rfl⟩, fun _ => by omega⟩
  · rename_i h
    have h1 := Nat.lt_log2_self (n := n - 1)
    have h2 : 2 ^ Nat.log2 (n - 1) ≤ n - 1 := Nat.log2_self_le (by omega)
    refine ⟨by rw [Nat.pow_succ]; omega, ⟨_, rfl⟩, fun _ => by rw [Nat.pow_succ]; omega⟩

end Proofs.Cpp
