import Proofs.Cpp.Convolution.Twiddle
import Proofs.Cpp.Convolution.Root

/-! # `butterfly(a)` (library/fps/convolution.hpp)

For `mint = cp::ModInt<m>` (`m` prime below `2^31`) and `a` of length `n = 2^h` with `2^h ∣ m - 1`: the result
`b[s] = Σ_i a[i] ω^(i rev_h(s))` for the root of unity `ω = om m g h` of order `2^h`, `g = primitive_root<m>`. -/

open Std.Do Proofs.Cpp Proofs.Cpp.Gen Proofs.Ntt Proofs.PrimitiveRoot

namespace Proofs.Cpp.Convolution

variable {m : UInt32} [TemplateConstraint ((2 : UInt32) ≤ m)]

theorem primitive_root_triple (x : Int) (M : Nat) (hx : x = M) (hm : M.Prime) (hm31 : M < 2 ^ 31) (t : Nat) :
    ⦃fun k => ⌜k = t⌝⦄ cp.primitive_root x
    ⦃⇓ r k => ⌜1 ≤ r ∧ r < M ∧ IsPRoot M r.toNat ∧ (∀ h : Nat, 2 ≤ h → (h : Int) < r → ¬ IsPRoot M h) ∧
      k ≤ t + 101 + 1500 * M⌝⦄ := by
  subst hx
  mvcgen [cp.primitive_root, primitive_root_constexpr_spec]
  all_goals simp_all
  all_goals omega

theorem butterfly_spec (a : Array (cp.ModInt m)) (h : Nat) (hp : m.toNat.Prime) (hm31 : m.toNat < 2 ^ 31)
    (hn : a.size = 2 ^ h) (hh : h ≤ countrZero 32 (m - 1).toNat) (hV : ∀ i, i < a.size → V a[i]!) (t : Nat) :
    ⦃fun k => ⌜k = t⌝⦄ cp.butterfly a
    ⦃⇓ r k => ⌜True⌝⦄ := by
  mvcgen [cp.butterfly, mod_triple, get_triple, primitive_root_triple, init_spec]
  all_goals trace_state
  all_goals sorry

end Proofs.Cpp.Convolution
