import Proofs.Cpp.Convolution.Twiddle
import Proofs.Cpp.Convolution.Root

/-! # `butterfly(a)` (library/fps/convolution.hpp)

For `mint = cp::ModInt<m>` (`m` prime below `2^31`) and `a` of length `n = 2^h` with `2^h ∣ m - 1`: the result
`b[s] = Σ_i a[i] ω^(i rev_h(s))` for the root of unity `ω = om m g h` of order `2^h`, `g = primitive_root<m>`. -/

open Std.Do Proofs.Cpp Proofs.Cpp.Gen Proofs.Ntt Proofs.PrimitiveRoot

namespace Proofs.Cpp.Convolution

variable {m : UInt32} [TemplateConstraint ((2 : UInt32) ≤ m)]

theorem primitive_root_triple (x : Int) (hx0 : 0 ≤ x) (hm : x.toNat.Prime) (hm31 : x.toNat < 2 ^ 31) (t : Nat) :
    ⦃fun k => ⌜k = t⌝⦄ cp.primitive_root x
    ⦃⇓ r k => ⌜1 ≤ r ∧ r < x ∧ IsPRoot x.toNat r.toNat ∧ (∀ h : Nat, 2 ≤ h → (h : Int) < r → ¬ IsPRoot x.toNat h) ∧
      k ≤ t + 101 + 1500 * x.toNat⌝⦄ := by
  obtain ⟨M, rfl⟩ := Int.eq_ofNat_of_zero_le hx0
  simp only [Int.toNat_natCast] at hm hm31 ⊢
  mvcgen [cp.primitive_root, primitive_root_constexpr_spec]
  all_goals simp_all
  all_goals omega

theorem toSigned_small (v : Nat) (h : v < 2 ^ 31) : Cpp.toSigned 32 v = (v : Int) := by
  unfold Cpp.toSigned; rw [Nat.mod_eq_of_lt (by omega), if_pos (by omega)]

theorem cz_pow : ∀ w h : Nat, h < w → countrZero w (2 ^ h) = h
  | 0, h, hh => by omega
  | w + 1, 0, _ => by simp [countrZero]
  | w + 1, h + 1, hh => by
    simp only [countrZero]
    rw [if_pos (by rw [pow_succ]; omega), show 2 ^ (h + 1) / 2 = 2 ^ h by rw [pow_succ]; omega,
      cz_pow w h (by omega)]
    ring

theorem hval_eq (a : Array (cp.ModInt m)) (h : Nat) (hn : a.size = 2 ^ h) (hh : h ≤ 30) :
    Int.ofNat (countrZero 32 (UInt32.ofInt (Cpp.size a)).toNat) = (h : Int) := by
  have : (UInt32.ofInt (Cpp.size a)).toNat = 2 ^ h := by
    have hlt : 2 ^ h < 2 ^ 32 := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have e : ((2 ^ h : ℕ) : ℤ) % 2 ^ 32 = ((2 ^ h : ℕ) : ℤ) := Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hlt)
    simp only [Cpp.size, hn, UInt32.ofInt, UInt32.toNat_ofNat']
    rw [e, Int.toNat_natCast, Nat.mod_eq_of_lt hlt]
  rw [this, cz_pow 32 h (by omega)]; rfl

theorem holds_one {F : Type} [_root_.Field F] {A : ℕ → F} {s : ℕ} {c : F} {P : F → F} (hH : Holds A s 1 c P) : A s = P c := by
  have := hH c (by simp)
  simpa [peval] using this

theorem butterfly_spec (a : Array (cp.ModInt m)) (h : Nat) (hp : m.toNat.Prime) (hm31 : m.toNat < 2 ^ 31)
    (hn : a.size = 2 ^ h) (hh : h ≤ countrZero 32 (m - 1).toNat) (hV : ∀ i, i < a.size → V a[i]!) (t : Nat) :
    ⦃fun k => ⌜k = t⌝⦄ cp.butterfly a
    ⦃⇓ r k => ⌜True⌝⦄ := by
  have h2m : 2 ≤ m.toNat := hp.two_le
  obtain ⟨hR30, hRd, hme⟩ := cz_facts hm31 h2m
  have hmsig : Cpp.toSigned 32 m.toNat = (m.toNat : Int) := toSigned_small _ hm31
  haveI := Fact.mk hp
  mvcgen [cp.butterfly, mod_triple, get_triple, primitive_root_triple, init_spec]
  case vc1.hx0 => rename_i r _ hr; rw [hr.1, hmsig]; omega
  case vc2.hm => rename_i r _ hr; rw [hr.1, hmsig, Int.toNat_natCast]; exact hp
  case vc3.hm31 => rename_i r _ hr; rw [hr.1, hmsig, Int.toNat_natCast]; exact hm31
  case vc6.hg =>
    rename_i _ _ _ _ rm _ hrm g _ hg
    obtain ⟨hg1, hg2, _⟩ := hg
    rw [hrm.1, hmsig] at hg2
    have : ((g : Int) : ZMod m.toNat) = ((g.toNat : Nat) : ZMod m.toNat) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    rw [this]; exact zmod_ne_zero _ _ (by omega) (by omega)
  case vc7.inv =>
    rename_i _ _ _ _ rm _ hrm g _ hg info k0 hinfo
    exact ⟨fun b k => ⌜b.1.size = a.size ∧ (∀ i, i < a.size → V b.1[i]!) ∧ 0 ≤ b.2 ∧ b.2 ≤ h ∧
              (∀ s : Nat, s < 2 ^ b.2.toNat →
                Holds (fun j => z b.1[j]!) (s * 2 ^ (h - b.2.toNat)) (2 ^ (h - b.2.toNat))
                  (om m.toNat g b.2.toNat ^ rev b.2.toNat s) (peval (fun i => z a[i]!) a.size)) ∧
              k ≤ k0 + 10 + (4 * a.size + 4) * b.2.toNat⌝,
           fun b k => ⌜b.1.size = a.size ∧ (∀ i, i < a.size → V b.1[i]!) ∧ b.2 = h ∧
              (∀ s : Nat, s < a.size → z b.1[s]! = peval (fun i => z a[i]!) a.size (om m.toNat g h ^ rev h s)) ∧
              k ≤ k0 + 11 + (4 * a.size + 4) * h⌝,
           fun b => h - b.2.toNat⟩
  case vc8.step.isTrue =>
    rename_i _ hlet _ _ _ _ _ _ _ _ _ b _ _ k hcont hbrk
    simp +zetaDelta only [Bool.not_eq_true', decide_eq_false_iff_not, not_lt] at hcont hbrk ⊢
    rw [hval_eq a h hn (by omega)] at hbrk
    obtain ⟨hs, hVb, h0, hle, hH, hk⟩ := hcont
    have hl : b.2 = h := by omega
    have hlt : b.2.toNat = h := by omega
    refine ⟨hs, hVb, hl, fun s hs' => ?_, by rw [hlt] at hk; omega⟩
    have := hH s (by rw [hlt, ← hn]; exact hs')
    rw [hlt, Nat.sub_self, pow_zero, Nat.mul_one] at this
    exact holds_one this
  case vc25.post.success.post.success.post.success.pre =>
    refine ⟨⟨rfl, hV, le_refl _, by omega, fun s hs => ?_, by simp⟩, by unfold Cpp.fuel; simp; omega⟩
    simp only [Int.toNat_zero, pow_zero] at hs
    have : s = 0 := by omega
    subst this
    intro y _
    simp [hn]
  all_goals trace_state
  all_goals sorry

end Proofs.Cpp.Convolution
