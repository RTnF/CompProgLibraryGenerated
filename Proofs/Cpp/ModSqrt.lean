import Proofs.Cpp.Gen.ModSqrt
import Proofs.Cpp.DiscreteLog
import Proofs.Cpp.EulerianTrail
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Finite.Basic

/-! # `mod_sqrt` (library/number_theory/mod_sqrt.hpp)

The square roots modulo a prime `P` by the algorithm of Tonelli and Shanks. The loops keep, in `ZMod P`,
`r ^ 2 = a t`, `t ^ (2 ^ e) = 1` and `c ^ (2 ^ e) = -1` (`step_mul`, `step_keep`); at `e = 0` this is `r ^ 2 = a`. -/

open Std.Do Proofs.Cpp Proofs.Cpp.Gen Proofs.Cpp.DiscreteLog

namespace Proofs.Cpp.ModSqrt

/-! ## The mathematics -/

section
variable {P : Nat} [hP : Fact P.Prime]

theorem odd_half (h2 : P ≠ 2) : 2 * ((P - 1) / 2) = P - 1 ∧ 1 ≤ (P - 1) / 2 := by
  have h := hP.out.eq_two_or_odd
  have := hP.out.two_le
  omega

/-- `x ^ ((P - 1) / 2)` is `1` or `-1`. -/
theorem half_sq (h2 : P ≠ 2) {x : ZMod P} (hx : x ≠ 0) : x ^ ((P - 1) / 2) * x ^ ((P - 1) / 2) = 1 := by
  rw [← pow_add, ← two_mul, (odd_half h2).1]
  exact ZMod.pow_card_sub_one_eq_one hx

theorem half_neg (h2 : P ≠ 2) {x : ZMod P} (hx : x ≠ 0) (h : x ^ ((P - 1) / 2) ≠ 1) : x ^ ((P - 1) / 2) = -1 :=
  (mul_self_eq_one_iff.mp (half_sq h2 hx)).resolve_left h

/-- Only the elements with `a ^ ((P - 1) / 2) = 1` are squares. -/
theorem no_root (h2 : P ≠ 2) {a x : ZMod P} (ha : a ≠ 0) (h : a ^ ((P - 1) / 2) ≠ 1) : x * x ≠ a := by
  rintro rfl
  have hx : x ≠ 0 := fun h => ha (by rw [h, mul_zero])
  apply h
  rw [mul_pow]
  exact half_sq h2 hx

/-- `g` is a quadratic nonresidue of `P` (Euler's criterion). -/
def Nonres (P g : Nat) : Prop := (g : ZMod P) ≠ 0 ∧ (g : ZMod P) ^ ((P - 1) / 2) ≠ 1

theorem exists_nonres (h2 : P ≠ 2) : ∃ g, Nonres P g := by
  classical
  by_contra hall
  have hz : ∀ z : ZMod P, z ≠ 0 → z ^ ((P - 1) / 2) = 1 := fun z hz => by
    by_contra h
    exact hall ⟨z.val, by unfold Nonres; rw [ZMod.natCast_zmod_val]; exact ⟨hz, h⟩⟩
  obtain ⟨o1, o2⟩ := odd_half (P := P) h2
  have hsub : (Finset.univ.erase (0 : ZMod P)) ⊆ (Polynomial.nthRoots ((P - 1) / 2) (1 : ZMod P)).toFinset := by
    intro z hz'
    rw [Multiset.mem_toFinset, Polynomial.mem_nthRoots (by omega)]
    exact hz z (Finset.ne_of_mem_erase hz')
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card] at h1
  have h3 := Multiset.toFinset_card_le (Polynomial.nthRoots ((P - 1) / 2) (1 : ZMod P))
  have h4 := Polynomial.card_nthRoots ((P - 1) / 2) (1 : ZMod P)
  omega

theorem nonres_ge {g : Nat} (h : Nonres P g) : 2 ≤ g := by
  by_contra hlt
  rcases (by omega : g = 0 ∨ g = 1) with rfl | rfl
  · exact h.1 (by simp)
  · exact h.2 (by simp)

/-! ### The main loop -/

variable {a r t c : ZMod P} {e : Nat}

/-- `r ^ 2 = a t`, `t ^ (2 ^ e) = 1`, `c ^ (2 ^ e) = -1`. -/
def Inv (a r t c : ZMod P) (e : Nat) : Prop := r * r = a * t ∧ t ^ 2 ^ e = 1 ∧ c ^ 2 ^ e = -1

theorem step_keep (h : Inv a r t c (e + 1)) (hu : t ^ 2 ^ e = 1) : Inv a r t (c * c) e := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, hu, ?_⟩
  rw [← sq, ← pow_mul, ← pow_succ']
  exact h3

theorem step_mul (h : Inv a r t c (e + 1)) (hu : t ^ 2 ^ e ≠ 1) : Inv a (r * c) (t * (c * c)) (c * c) e := by
  obtain ⟨h1, h2, h3⟩ := h
  have hc : (c * c) ^ 2 ^ e = -1 := by
    rw [← sq, ← pow_mul, ← pow_succ']
    exact h3
  have hu' : t ^ 2 ^ e = -1 := by
    have : t ^ 2 ^ e * t ^ 2 ^ e = 1 := by rw [← sq, ← pow_mul, ← pow_succ]; exact h2
    exact (mul_self_eq_one_iff.mp this).resolve_left hu
  refine ⟨?_, ?_, hc⟩
  · calc r * c * (r * c) = r * r * (c * c) := by ring
      _ = a * (t * (c * c)) := by rw [h1]; ring
  · rw [mul_pow, hu', hc]; ring

theorem inv_start (h2 : P ≠ 2) {z : ZMod P} {q : Nat} (hq : q * 2 ^ e = (P - 1) / 2) (hodd : q % 2 = 1)
    (ha : a ^ ((P - 1) / 2) = 1) (hz : z ≠ 0) (hz1 : z ^ ((P - 1) / 2) ≠ 1) :
    Inv a (a ^ ((q + 1) / 2)) (a ^ q) (z ^ q) e := by
  refine ⟨?_, by rw [← pow_mul, hq, ha], by rw [← pow_mul, hq]; exact half_neg h2 hz hz1⟩
  rw [← pow_add, ← pow_succ']
  congr 1
  omega

/-! ### Residues -/

theorem cast_mod (x : Int) : ((x % (P : Int) : Int) : ZMod P) = (x : ZMod P) := ZMod.intCast_mod x P

theorem cast_inj {x y : Int} (hx : 0 ≤ x) (hx' : x < P) (hy : 0 ≤ y) (hy' : y < P) (h : (x : ZMod P) = (y : ZMod P)) : x = y := by
  have := (ZMod.intCast_eq_intCast_iff x y P).mp h
  unfold Int.ModEq at this
  rwa [Int.emod_eq_of_lt hx hx', Int.emod_eq_of_lt hy hy'] at this

theorem cast_one {x : Int} (hx : 0 ≤ x) (hx' : x < P) : x = 1 ↔ (x : ZMod P) = 1 := by
  have := hP.out.two_le
  constructor
  · rintro rfl; simp
  · intro h
    exact cast_inj hx hx' (by omega) (by omega) (by rw [h]; simp)

/-- `x` is a residue, of the class `y`. -/
def Is (x : Int) (y : ZMod P) : Prop := 0 ≤ x ∧ x < P ∧ (x : ZMod P) = y

theorem is_mod {x : Int} : Is (x % (P : Int)) (x : ZMod P) := by
  have := hP.out.pos
  exact ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega), cast_mod x⟩

theorem is_mul {x y : Int} {X Y : ZMod P} (hx : Is x X) (hy : Is y Y) : Is (Cpp.mod (x * y) (P : Int)) (X * Y) := by
  rw [mod_eq _ _ (mul_nonneg hx.1 hy.1)]
  have := is_mod (P := P) (x := x * y)
  rwa [Int.cast_mul, hx.2.2, hy.2.2] at this

/-- The result of `mod_sqrt`. -/
def Res (P : Nat) (a : Int) : Option Int → Prop
  | some x => 0 ≤ x ∧ x < P ∧ x * x % P = a % P
  | none => ∀ x : Int, x * x % P ≠ a % P

end


/-! ## The program -/

theorem pow_spec0 (x e m : Int) (hx : 0 ≤ x) (he : 0 ≤ e) (he2 : e < 2 ^ 62) (hm : 1 ≤ m) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.mod_sqrt_pow x e m
    ⦃⇓ r c => ⌜r = x ^ e.toNat % m ∧ c = t0 + 2 + bitWidth e.toNat⌝⦄ := by
  mvcgen [cp.mod_sqrt_pow]
  case inv =>
    exact ⟨fun ⟨e', r, b⟩ c => ⌜0 ≤ e' ∧ 0 ≤ r ∧ r < m ∧ 0 ≤ b ∧ r * b ^ e'.toNat % m = x ^ e.toNat % m ∧
        c + bitWidth e'.toNat = t0 + 1 + bitWidth e.toNat⌝,
      fun ⟨_, r, _⟩ c => ⌜r = x ^ e.toNat % m ∧ c = t0 + 2 + bitWidth e.toNat⌝,
      fun ⟨e', _, _⟩ => e'.toNat⟩
  case vc2.step.isTrue =>
    rename_i b0 _ _ _ _ s hinv hg
    rcases b0 with ⟨e', r, b⟩
    simp +zetaDelta only at *
    obtain ⟨h1, h2, h2', h3, h4, h5⟩ := hinv
    have : e' = 0 := by simp at hg; omega
    subst this
    simp at h4 h5
    refine ⟨?_, by omega⟩
    rw [← h4, Int.emod_eq_of_lt h2 h2']
  case vc5.pre =>
    rename_i s0 h0 r0
    simp +zetaDelta only [fuel, mod_eq 1 m (by omega)]
    refine ⟨⟨he, Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega), hx, ?_, by omega⟩, by omega⟩
    rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod, one_mul]
  case vc3.step.isFalse.isTrue =>
    rename_i b0 _ _ _ _ s hinv hg jp hp _ _ _
    clear jp
    rcases b0 with ⟨e', r, b⟩
    simp +zetaDelta only at *
    obtain ⟨h1, h2, h2', h3, h4, h5⟩ := hinv
    have hpos : 0 < e' := by simp at hg; omega
    have key := step_eq r b m e'.toNat
    have hbw := bitWidth_div_two e'.toNat (by omega)
    have hd : (e' / 2).toNat = e'.toNat / 2 := by omega
    try simp only [fuel]
    have hp' : e'.toNat % 2 = 1 := by simp only [decide_eq_true_eq] at hp; rw [mod_eq _ _ h1] at hp; omega
    rw [if_pos hp'] at key
    rw [mod_eq _ _ (by positivity), mod_eq _ _ (by positivity), div_eq _ _ h1, hd]
    refine ⟨⟨by omega, Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega),
      Int.emod_nonneg _ (by omega), by rw [key, h4], by omega⟩, by omega⟩
  case vc4.step.isFalse.isFalse =>
    rename_i b0 _ _ _ _ s hinv hg jp hp _ _
    clear jp
    rcases b0 with ⟨e', r, b⟩
    simp +zetaDelta only at *
    obtain ⟨h1, h2, h2', h3, h4, h5⟩ := hinv
    have hpos : 0 < e' := by simp at hg; omega
    have key := step_eq r b m e'.toNat
    have hbw := bitWidth_div_two e'.toNat (by omega)
    have hd : (e' / 2).toNat = e'.toNat / 2 := by omega
    try simp only [fuel]
    have hp' : ¬ e'.toNat % 2 = 1 := by simp only [decide_eq_true_eq] at hp; rw [mod_eq _ _ h1] at hp; omega
    rw [if_neg hp'] at key
    rw [mod_eq _ _ (by positivity), div_eq _ _ h1, hd]
    refine ⟨⟨by omega, h2, h2', Int.emod_nonneg _ (by omega), by rw [key, h4], by omega⟩, by omega⟩
  case vc6.post.success =>
    rename_i r0 _ _ _ hd
    rcases r0 with ⟨e', r, b⟩
    exact hd

section
variable {P : Nat} [hP : Fact P.Prime]

theorem pow_spec (x e : Int) (hx : 0 ≤ x ∧ x < P) (he : 0 ≤ e) (he2 : e ≤ P) (hm : P < 2 ^ 31) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.mod_sqrt_pow x e (P : Int)
    ⦃⇓ r c => ⌜Is r ((x : ZMod P) ^ e.toNat) ∧ c ≤ t0 + 2 + bitWidth P⌝⦄ := by
  have h := pow_spec0 x e P hx.1 he (by omega) (by have := hP.out.pos; omega) t0
  obtain ⟨r, c, e1, h1, h2⟩ := run_of_triple h
  refine triple_of_run r c e1 ⟨?_, ?_⟩
  · rw [h1]
    have := is_mod (P := P) (x := x ^ e.toNat)
    rwa [Int.cast_pow] at this
  · have := bitWidth_mono (show e.toNat ≤ P by omega)
    omega

theorem norm_spec (a : Int) :
    let x := Cpp.mod (Cpp.mod a (P : Int) + P) P
    (0 ≤ x ∧ x < P) ∧ x = a % P ∧ ((x : Int) : ZMod P) = (a : ZMod P) := by
  intro x
  have hp := hP.out.pos
  have e : x = a % P := by
    have h1 : -(P : Int) < Cpp.mod a (P : Int) := Int.lt_tmod_of_pos a (by omega)
    show Cpp.mod (Cpp.mod a (P : Int) + P) P = _
    rw [mod_eq _ _ (by omega), Int.add_emod_right]
    show a.tmod P % P = _
    rw [Int.tmod_def, Int.sub_mul_emod_self_left]
  rw [e]
  exact ⟨⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩, rfl, cast_mod a⟩

theorem cast_ne {x : Int} (hx : 0 ≤ x ∧ x < P) (h0 : x ≠ 0) : (x : ZMod P) ≠ 0 := fun h =>
  h0 (cast_inj hx.1 hx.2 (le_refl _) (by have := hP.out.pos; omega) (by rw [h]; simp))

theorem mod_sqrt_spec (a : Int) (hm : P < 2 ^ 31) (g : Nat) (hg : P ≠ 2 → Nonres P g ∧ g < P) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.mod_sqrt a (P : Int)
    ⦃⇓ r c => ⌜Res P a r ∧ c ≤ t0 + (g + 6) * (bitWidth P + 3) + (bitWidth P + 2) * (bitWidth P + 2)⌝⦄ := by
  have hpow := fun (x e : Int) h1 h2 h3 => pow_spec (P := P) x e h1 h2 h3 hm
  mvcgen [cp.mod_sqrt, hpow]
  case inv1 =>
    rename_i s0 h0' pp aa hc hh r1 hne s1 hr1 rq q e s2 hI2 z s3 hI3 c0 s4 hc0 r0 s5 hr0 tt s6 htt b ew j1 cw j2 rw' tw s7 hI hq e2
    exact ⇓⟨xs, u⟩ c => ⌜Is u ((tw : ZMod P) ^ 2 ^ xs.prefix.length) ∧ c = s7 + 1 + xs.prefix.length⌝
  case vc1.isTrue =>
    rename_i s0 h0' pp aa hc
    obtain ⟨hab, hak, han⟩ : (0 ≤ aa ∧ aa < P) ∧ aa = a % P ∧ ((aa : Int) : ZMod P) = (a : ZMod P) := norm_spec a
    refine ⟨⟨hab.1, hab.2, ?_⟩, by have := Nat.mul_pos (show 0 < g + 6 by omega) (show 0 < bitWidth P + 3 by omega); omega⟩
    rw [← hak]
    have hP := hP.out.two_le
    rcases Bool.or_eq_true _ _ |>.mp hc with h | h
    · have : aa = 0 := of_decide_eq_true h
      rw [this]; simp
    · have hp2 : (P : Int) = 2 := of_decide_eq_true h
      have : aa = 0 ∨ aa = 1 := by omega
      rcases this with h | h <;> rw [h, hp2] <;> rfl
  case vc2.h1 =>
    rename_i s0 h0' pp aa hc hh
    obtain ⟨hab, hak, han⟩ : (0 ≤ aa ∧ aa < P) ∧ aa = a % P ∧ ((aa : Int) : ZMod P) = (a : ZMod P) := norm_spec a
    exact hab
  case vc3.h2 =>
    rename_i s0 h0' pp aa hc hh
    obtain ⟨hab, hak, han⟩ : (0 ≤ aa ∧ aa < P) ∧ aa = a % P ∧ ((aa : Int) : ZMod P) = (a : ZMod P) := norm_spec a
    have hP2 : P ≠ 2 := fun h => hc (by simp +zetaDelta [h])
    have ha0 : aa ≠ 0 := fun h => hc (by simp [h])
    have haz : (aa : ZMod P) ≠ 0 := cast_ne hab ha0
    obtain ⟨o1, o2⟩ := odd_half (P := P) hP2
    obtain ⟨hg1, hg2⟩ := hg hP2
    have hg0 := nonres_ge hg1
    have hhh : hh = (((P - 1) / 2 : Nat) : Int) := by
      show Cpp.div ((P : Int) - 1) 2 = _
      rw [div_eq _ _ (by omega)]; omega
    have hht : hh.toNat = (P - 1) / 2 := by omega
    omega
  case vc4.h3 =>
    rename_i s0 h0' pp aa hc hh
    obtain ⟨hab, hak, han⟩ : (0 ≤ aa ∧ aa < P) ∧ aa = a % P ∧ ((aa : Int) : ZMod P) = (a : ZMod P) := norm_spec a
    have hP2 : P ≠ 2 := fun h => hc (by simp +zetaDelta [h])
    have ha0 : aa ≠ 0 := fun h => hc (by simp [h])
    have haz : (aa : ZMod P) ≠ 0 := cast_ne hab ha0
    obtain ⟨o1, o2⟩ := odd_half (P := P) hP2
    obtain ⟨hg1, hg2⟩ := hg hP2
    have hg0 := nonres_ge hg1
    have hhh : hh = (((P - 1) / 2 : Nat) : Int) := by
      show Cpp.div ((P : Int) - 1) 2 = _
      rw [div_eq _ _ (by omega)]; omega
    have hht : hh.toNat = (P - 1) / 2 := by omega
    omega
  case vc5.isFalse.post.success.isTrue =>
    rename_i s0 h0' pp aa hc hh r1 hne s1 hr1
    obtain ⟨hab, hak, han⟩ : (0 ≤ aa ∧ aa < P) ∧ aa = a % P ∧ ((aa : Int) : ZMod P) = (a : ZMod P) := norm_spec a
    have hP2 : P ≠ 2 := fun h => hc (by simp +zetaDelta [h])
    have ha0 : aa ≠ 0 := fun h => hc (by simp [h])
    have haz : (aa : ZMod P) ≠ 0 := cast_ne hab ha0
    obtain ⟨o1, o2⟩ := odd_half (P := P) hP2
    obtain ⟨hg1, hg2⟩ := hg hP2
    have hg0 := nonres_ge hg1
    have hhh : hh = (((P - 1) / 2 : Nat) : Int) := by
      show Cpp.div ((P : Int) - 1) 2 = _
      rw [div_eq _ _ (by omega)]; omega
    have hht : hh.toNat = (P - 1) / 2 := by omega
    obtain ⟨hr1, hcr1⟩ := hr1
    have hr1e : r1 ≠ 1 := of_decide_eq_true hne
    have hbig : 2 + bitWidth P + 1 ≤ (g + 6) * (bitWidth P + 3) := by
      have : 1 * (bitWidth P + 3) ≤ (g + 6) * (bitWidth P + 3) := Nat.mul_le_mul_right _ (by omega)
      omega
    refine ⟨fun x hx => ?_, by omega⟩
    refine no_root hP2 haz (x := (x : ZMod P)) (fun h => hr1e ((cast_one hr1.1 hr1.2.1).mpr ?_)) ?_
    · rw [hr1.2.2, hht, h]
    · rw [← hak] at hx
      have h1 := cast_mod (P := P) (x * x)
      rw [hx, Int.cast_mul] at h1
      exact h1.symm
  case vc6.inv =>
    rename_i s0 h0' pp aa hc hh r1 hne s1 hr1
    exact ⟨fun ⟨q, e⟩ c => ⌜0 < q ∧ 0 ≤ e ∧ q.toNat * 2 ^ e.toNat = (P - 1) / 2 ∧
        e.toNat + bitWidth q.toNat ≤ bitWidth P ∧ c ≤ s1 + e.toNat⌝,
      fun ⟨q, e⟩ c => ⌜0 < q ∧ 0 ≤ e ∧ q.toNat * 2 ^ e.toNat = (P - 1) / 2 ∧ q.toNat % 2 = 1 ∧
        e.toNat ≤ bitWidth P ∧ c ≤ s1 + e.toNat + 1⌝,
      fun ⟨q, e⟩ => q.toNat⟩
  case vc7.step.isTrue =>
    rename_i s0 h0' pp aa hc hh r1 hne s1 hr1 b qw ew s2 hI hq
    obtain ⟨w1, w2, w3, w4, w5⟩ := hI
    have w1 : 0 < qw := w1
    have w2 : 0 ≤ ew := w2
    have w3 : qw.toNat * 2 ^ ew.toNat = (P - 1) / 2 := w3
    have w4 : ew.toNat + bitWidth qw.toNat ≤ bitWidth P := w4
    have w5 : s2 ≤ s1 + ew.toNat := w5
    have hm2 := mod_eq qw 2 w1.le
    have : ¬ Cpp.mod qw 2 = 0 := fun h => by simp [h] at hq
    rw [hm2] at this
    exact ⟨w1, w2, w3, by omega, by omega, by omega⟩
  case vc8.step.isFalse =>
    rename_i s0 h0' pp aa hc hh r1 hne s1 hr1 b qw ew s2 hI hq q2 e2
    obtain ⟨w1, w2, w3, w4, w5⟩ := hI
    have w1 : 0 < qw := w1
    have w2 : 0 ≤ ew := w2
    have w3 : qw.toNat * 2 ^ ew.toNat = (P - 1) / 2 := w3
    have w4 : ew.toNat + bitWidth qw.toNat ≤ bitWidth P := w4
    have w5 : s2 ≤ s1 + ew.toNat := w5
    have hm2 := mod_eq qw 2 w1.le
    have : Cpp.mod qw 2 = 0 := by by_contra h; exact hq (by simp [h])
    rw [hm2] at this
    have hq2 : q2 = qw / 2 := div_eq _ _ w1.le
    have hqn : q2.toNat = qw.toNat / 2 := by omega
    have hen : e2.toNat = ew.toNat + 1 := by show (ew + 1).toNat = _; omega
    have hbw := bitWidth_div_two qw.toNat (by omega)
    show (0 < q2 ∧ 0 ≤ e2 ∧ q2.toNat * 2 ^ e2.toNat = (P - 1) / 2 ∧ e2.toNat + bitWidth q2.toNat ≤ bitWidth P ∧
      s2 + 1 ≤ s1 + e2.toNat) ∧ q2.toNat < qw.toNat
    rw [hen, hqn]
    refine ⟨⟨by omega, by show 0 ≤ ew + 1; omega, ?_, by omega, by omega⟩, by omega⟩
    rw [← w3, Nat.pow_succ, Nat.mul_comm (2 ^ ew.toNat) 2, ← Nat.mul_assoc]
    congr 1
    omega
  case vc9.isFalse.post.success.isFalse.pre =>
    rename_i s0 h0' pp aa hc hh r1 hne s1 hr1
    obtain ⟨hab, hak, han⟩ : (0 ≤ aa ∧ aa < P) ∧ aa = a % P ∧ ((aa : Int) : ZMod P) = (a : ZMod P) := norm_spec a
    have hP2 : P ≠ 2 := fun h => hc (by simp +zetaDelta [h])
    have ha0 : aa ≠ 0 := fun h => hc (by simp [h])
    have haz : (aa : ZMod P) ≠ 0 := cast_ne hab ha0
    obtain ⟨o1, o2⟩ := odd_half (P := P) hP2
    obtain ⟨hg1, hg2⟩ := hg hP2
    have hg0 := nonres_ge hg1
    have hhh : hh = (((P - 1) / 2 : Nat) : Int) := by
      show Cpp.div ((P : Int) - 1) 2 = _
      rw [div_eq _ _ (by omega)]; omega
    have hht : hh.toNat = (P - 1) / 2 := by omega
    obtain ⟨hr1, hcr1⟩ := hr1
    have hr1e : r1 = 1 := by by_contra h; exact hne (decide_eq_true h)
    have ha1 : (aa : ZMod P) ^ ((P - 1) / 2) = 1 := by
      rw [← hht, ← hr1.2.2, hr1e]; simp
    refine ⟨⟨by omega, le_refl _, by rw [hht]; simp, ?_, by simp⟩, by show hh.toNat < fuel; simp only [fuel]; omega⟩
    have := bitWidth_mono (show hh.toNat ≤ P by omega)
    simpa using this
  case vc10.inv =>
    rename_i s0 h0' pp aa hc hh r1 hne s1 hr1 rq q e s2 hI2
    exact ⟨fun z c => ⌜2 ≤ z ∧ z ≤ g ∧ c + (g - z.toNat) * (bitWidth P + 3) ≤ s2 + g * (bitWidth P + 3)⌝,
      fun z c => ⌜2 ≤ z ∧ z ≤ g ∧ (z : ZMod P) ^ ((P - 1) / 2) ≠ 1 ∧ c ≤ s2 + (g + 1) * (bitWidth P + 3)⌝,
      fun z => g - z.toNat⟩
  case vc11.h1 =>
    rename_i s0 h0' pp aa hc hh r1 hne s1 hr1 rq q e s2 hI2 z s3 hI3
    obtain ⟨hab, hak, han⟩ : (0 ≤ aa ∧ aa < P) ∧ aa = a % P ∧ ((aa : Int) : ZMod P) = (a : ZMod P) := norm_spec a
    have hP2 : P ≠ 2 := fun h => hc (by simp +zetaDelta [h])
    have ha0 : aa ≠ 0 := fun h => hc (by simp [h])
    have haz : (aa : ZMod P) ≠ 0 := cast_ne hab ha0
    obtain ⟨o1, o2⟩ := odd_half (P := P) hP2
    obtain ⟨hg1, hg2⟩ := hg hP2
    have hg0 := nonres_ge hg1
    have hhh : hh = (((P - 1) / 2 : Nat) : Int) := by
      show Cpp.div ((P : Int) - 1) 2 = _
      rw [div_eq _ _ (by omega)]; omega
    have hht : hh.toNat = (P - 1) / 2 := by omega
    obtain ⟨hr1, hcr1⟩ := hr1
    have hr1e : r1 = 1 := by by_contra h; exact hne (decide_eq_true h)
    have ha1 : (aa : ZMod P) ^ ((P - 1) / 2) = 1 := by
      rw [← hht, ← hr1.2.2, hr1e]; simp
    obtain ⟨i1, i2, i3, i4, i5, i6⟩ := hI2
    have i1 : 0 < q := i1
    have i2 : 0 ≤ e := i2
    have i3 : q.toNat * 2 ^ e.toNat = (P - 1) / 2 := i3
    have i4 : q.toNat % 2 = 1 := i4
    have i5 : e.toNat ≤ bitWidth P := i5
    have i6 : s2 ≤ s1 + e.toNat + 1 := i6
    have hqP : q.toNat ≤ (P - 1) / 2 := by rw [← i3]; exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
    obtain ⟨z1, z2, z3⟩ := hI3
    have zb : 0 ≤ z ∧ z < P := by omega
    exact zb
  case vc12.h2 =>
    rename_i s0 h0' pp aa hc hh r1 hne s1 hr1 rq q e s2 hI2 z s3 hI3
    obtain ⟨hab, hak, han⟩ : (0 ≤ aa ∧ aa < P) ∧ aa = a % P ∧ ((aa : Int) : ZMod P) = (a : ZMod P) := norm_spec a
    have hP2 : P ≠ 2 := fun h => hc (by simp +zetaDelta [h])
    have ha0 : aa ≠ 0 := fun h => hc (by simp [h])
    have haz : (aa : ZMod P) ≠ 0 := cast_ne hab ha0
    obtain ⟨o1, o2⟩ := odd_half (P := P) hP2
    obtain ⟨hg1, hg2⟩ := hg hP2
    have hg0 := nonres_ge hg1
    have hhh : hh = (((P - 1) / 2 : Nat) : Int) := by
      show Cpp.div ((P : Int) - 1) 2 = _
      rw [div_eq _ _ (by omega)]; omega
    have hht : hh.toNat = (P - 1) / 2 := by omega
    omega
  case vc13.h3 =>
    rename_i s0 h0' pp aa hc hh r1 hne s1 hr1 rq q e s2 hI2 z s3 hI3
    obtain ⟨hab, hak, han⟩ : (0 ≤ aa ∧ aa < P) ∧ aa = a % P ∧ ((aa : Int) : ZMod P) = (a : ZMod P) := norm_spec a
    have hP2 : P ≠ 2 := fun h => hc (by simp +zetaDelta [h])
    have ha0 : aa ≠ 0 := fun h => hc (by simp [h])
    have haz : (aa : ZMod P) ≠ 0 := cast_ne hab ha0
    obtain ⟨o1, o2⟩ := odd_half (P := P) hP2
    obtain ⟨hg1, hg2⟩ := hg hP2
    have hg0 := nonres_ge hg1
    have hhh : hh = (((P - 1) / 2 : Nat) : Int) := by
      show Cpp.div ((P : Int) - 1) 2 = _
      rw [div_eq _ _ (by omega)]; omega
    have hht : hh.toNat = (P - 1) / 2 := by omega
    omega
  case vc14.step.post.success.isTrue =>
    rename_i s0 h0' pp aa hc hh r1 hne s1 hr1 rq q e s2 hI2 z s3 hI3 r4 ht s4 hr4
    obtain ⟨hab, hak, han⟩ : (0 ≤ aa ∧ aa < P) ∧ aa = a % P ∧ ((aa : Int) : ZMod P) = (a : ZMod P) := norm_spec a
    have hP2 : P ≠ 2 := fun h => hc (by simp +zetaDelta [h])
    have ha0 : aa ≠ 0 := fun h => hc (by simp [h])
    have haz : (aa : ZMod P) ≠ 0 := cast_ne hab ha0
    obtain ⟨o1, o2⟩ := odd_half (P := P) hP2
    obtain ⟨hg1, hg2⟩ := hg hP2
    have hg0 := nonres_ge hg1
    have hhh : hh = (((P - 1) / 2 : Nat) : Int) := by
      show Cpp.div ((P : Int) - 1) 2 = _
      rw [div_eq _ _ (by omega)]; omega
    have hht : hh.toNat = (P - 1) / 2 := by omega
    obtain ⟨hr1, hcr1⟩ := hr1
    have hr1e : r1 = 1 := by by_contra h; exact hne (decide_eq_true h)
    have ha1 : (aa : ZMod P) ^ ((P - 1) / 2) = 1 := by
      rw [← hht, ← hr1.2.2, hr1e]; simp
    obtain ⟨i1, i2, i3, i4, i5, i6⟩ := hI2
    have i1 : 0 < q := i1
    have i2 : 0 ≤ e := i2
    have i3 : q.toNat * 2 ^ e.toNat = (P - 1) / 2 := i3
    have i4 : q.toNat % 2 = 1 := i4
    have i5 : e.toNat ≤ bitWidth P := i5
    have i6 : s2 ≤ s1 + e.toNat + 1 := i6
    have hqP : q.toNat ≤ (P - 1) / 2 := by rw [← i3]; exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
    obtain ⟨z1, z2, z3⟩ := hI3
    have zb : 0 ≤ z ∧ z < P := by omega
    obtain ⟨hr4, hc4⟩ := hr4
    rw [hht] at hr4
    have hz1 := cast_one (P := P) hr4.1 hr4.2.1
    rw [hr4.2.2] at hz1
    have ht : ¬ r4 = 1 := fun h => by simp [h] at ht
    refine ⟨z1, z2, fun h => ht (hz1.mpr h), ?_⟩
    rw [Nat.add_mul]; omega
  case vc15.step.post.success.isFalse =>
    rename_i s0 h0' pp aa hc hh r1 hne s1 hr1 rq q e s2 hI2 z s3 hI3 r4 ht zn s4 hr4
    obtain ⟨hab, hak, han⟩ : (0 ≤ aa ∧ aa < P) ∧ aa = a % P ∧ ((aa : Int) : ZMod P) = (a : ZMod P) := norm_spec a
    have hP2 : P ≠ 2 := fun h => hc (by simp +zetaDelta [h])
    have ha0 : aa ≠ 0 := fun h => hc (by simp [h])
    have haz : (aa : ZMod P) ≠ 0 := cast_ne hab ha0
    obtain ⟨o1, o2⟩ := odd_half (P := P) hP2
    obtain ⟨hg1, hg2⟩ := hg hP2
    have hg0 := nonres_ge hg1
    have hhh : hh = (((P - 1) / 2 : Nat) : Int) := by
      show Cpp.div ((P : Int) - 1) 2 = _
      rw [div_eq _ _ (by omega)]; omega
    have hht : hh.toNat = (P - 1) / 2 := by omega
    obtain ⟨hr1, hcr1⟩ := hr1
    have hr1e : r1 = 1 := by by_contra h; exact hne (decide_eq_true h)
    have ha1 : (aa : ZMod P) ^ ((P - 1) / 2) = 1 := by
      rw [← hht, ← hr1.2.2, hr1e]; simp
    obtain ⟨i1, i2, i3, i4, i5, i6⟩ := hI2
    have i1 : 0 < q := i1
    have i2 : 0 ≤ e := i2
    have i3 : q.toNat * 2 ^ e.toNat = (P - 1) / 2 := i3
    have i4 : q.toNat % 2 = 1 := i4
    have i5 : e.toNat ≤ bitWidth P := i5
    have i6 : s2 ≤ s1 + e.toNat + 1 := i6
    have hqP : q.toNat ≤ (P - 1) / 2 := by rw [← i3]; exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
    obtain ⟨z1, z2, z3⟩ := hI3
    have zb : 0 ≤ z ∧ z < P := by omega
    obtain ⟨hr4, hc4⟩ := hr4
    rw [hht] at hr4
    have hz1 := cast_one (P := P) hr4.1 hr4.2.1
    rw [hr4.2.2] at hz1
    have ht : r4 = 1 := by by_contra h; exact ht (by simp [h])
    have hne : z ≠ (g : Int) := fun h => hg1.2 (by
      have := hz1.mp ht
      rwa [h, Int.cast_natCast] at this)
    have e1 : g - z.toNat = (g - zn.toNat) + 1 := by show g - z.toNat = (g - (z + 1).toNat) + 1; omega
    show (2 ≤ zn ∧ zn ≤ g ∧ s4 + (g - zn.toNat) * (bitWidth P + 3) ≤ s2 + g * (bitWidth P + 3)) ∧ g - zn.toNat < g - z.toNat
    rw [e1, Nat.add_mul, Nat.one_mul] at z3
    refine ⟨⟨by show 2 ≤ z + 1; omega, by show z + 1 ≤ g; omega, by omega⟩, by omega⟩
  case vc16.isFalse.post.success.isFalse.post.success.pre =>
    rename_i s0 h0' pp aa hc hh r1 hne s1 hr1 rq q e s2 hI2
    obtain ⟨hab, hak, han⟩ : (0 ≤ aa ∧ aa < P) ∧ aa = a % P ∧ ((aa : Int) : ZMod P) = (a : ZMod P) := norm_spec a
    have hP2 : P ≠ 2 := fun h => hc (by simp +zetaDelta [h])
    have ha0 : aa ≠ 0 := fun h => hc (by simp [h])
    have haz : (aa : ZMod P) ≠ 0 := cast_ne hab ha0
    obtain ⟨o1, o2⟩ := odd_half (P := P) hP2
    obtain ⟨hg1, hg2⟩ := hg hP2
    have hg0 := nonres_ge hg1
    refine ⟨⟨le_refl _, by omega, ?_⟩, by show g - _ < fuel; simp only [fuel]; omega⟩
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _
  case vc17.h1 =>
    rename_i s0 h0' pp aa hc hh r1 hne s1 hr1 rq q e s2 hI2 z s3 hI3
    obtain ⟨hab, hak, han⟩ : (0 ≤ aa ∧ aa < P) ∧ aa = a % P ∧ ((aa : Int) : ZMod P) = (a : ZMod P) := norm_spec a
    have hP2 : P ≠ 2 := fun h => hc (by simp +zetaDelta [h])
    have ha0 : aa ≠ 0 := fun h => hc (by simp [h])
    have haz : (aa : ZMod P) ≠ 0 := cast_ne hab ha0
    obtain ⟨o1, o2⟩ := odd_half (P := P) hP2
    obtain ⟨hg1, hg2⟩ := hg hP2
    have hg0 := nonres_ge hg1
    have hhh : hh = (((P - 1) / 2 : Nat) : Int) := by
      show Cpp.div ((P : Int) - 1) 2 = _
      rw [div_eq _ _ (by omega)]; omega
    have hht : hh.toNat = (P - 1) / 2 := by omega
    obtain ⟨hr1, hcr1⟩ := hr1
    have hr1e : r1 = 1 := by by_contra h; exact hne (decide_eq_true h)
    have ha1 : (aa : ZMod P) ^ ((P - 1) / 2) = 1 := by
      rw [← hht, ← hr1.2.2, hr1e]; simp
    obtain ⟨i1, i2, i3, i4, i5, i6⟩ := hI2
    have i1 : 0 < q := i1
    have i2 : 0 ≤ e := i2
    have i3 : q.toNat * 2 ^ e.toNat = (P - 1) / 2 := i3
    have i4 : q.toNat % 2 = 1 := i4
    have i5 : e.toNat ≤ bitWidth P := i5
    have i6 : s2 ≤ s1 + e.toNat + 1 := i6
    have hqP : q.toNat ≤ (P - 1) / 2 := by rw [← i3]; exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
    obtain ⟨z1, z2, z3, z4⟩ := hI3
    have zb : 0 ≤ z ∧ z < P := by omega
    have zz : (z : ZMod P) ≠ 0 := cast_ne zb (by omega)
    exact zb
  case vc18.h2 =>
    rename_i s0 h0' pp aa hc hh r1 hne s1 hr1 rq q e s2 hI2 z s3 hI3
    obtain ⟨hab, hak, han⟩ : (0 ≤ aa ∧ aa < P) ∧ aa = a % P ∧ ((aa : Int) : ZMod P) = (a : ZMod P) := norm_spec a
    have hP2 : P ≠ 2 := fun h => hc (by simp +zetaDelta [h])
    have ha0 : aa ≠ 0 := fun h => hc (by simp [h])
    have haz : (aa : ZMod P) ≠ 0 := cast_ne hab ha0
    obtain ⟨o1, o2⟩ := odd_half (P := P) hP2
    obtain ⟨hg1, hg2⟩ := hg hP2
    have hg0 := nonres_ge hg1
    have hhh : hh = (((P - 1) / 2 : Nat) : Int) := by
      show Cpp.div ((P : Int) - 1) 2 = _
      rw [div_eq _ _ (by omega)]; omega
    have hht : hh.toNat = (P - 1) / 2 := by omega
    obtain ⟨hr1, hcr1⟩ := hr1
    have hr1e : r1 = 1 := by by_contra h; exact hne (decide_eq_true h)
    have ha1 : (aa : ZMod P) ^ ((P - 1) / 2) = 1 := by
      rw [← hht, ← hr1.2.2, hr1e]; simp
    obtain ⟨i1, i2, i3, i4, i5, i6⟩ := hI2
    have i1 : 0 < q := i1
    have i2 : 0 ≤ e := i2
    have i3 : q.toNat * 2 ^ e.toNat = (P - 1) / 2 := i3
    have i4 : q.toNat % 2 = 1 := i4
    have i5 : e.toNat ≤ bitWidth P := i5
    have i6 : s2 ≤ s1 + e.toNat + 1 := i6
    have hqP : q.toNat ≤ (P - 1) / 2 := by rw [← i3]; exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
    omega
  case vc19.h3 =>
    rename_i s0 h0' pp aa hc hh r1 hne s1 hr1 rq q e s2 hI2 z s3 hI3
    obtain ⟨hab, hak, han⟩ : (0 ≤ aa ∧ aa < P) ∧ aa = a % P ∧ ((aa : Int) : ZMod P) = (a : ZMod P) := norm_spec a
    have hP2 : P ≠ 2 := fun h => hc (by simp +zetaDelta [h])
    have ha0 : aa ≠ 0 := fun h => hc (by simp [h])
    have haz : (aa : ZMod P) ≠ 0 := cast_ne hab ha0
    obtain ⟨o1, o2⟩ := odd_half (P := P) hP2
    obtain ⟨hg1, hg2⟩ := hg hP2
    have hg0 := nonres_ge hg1
    have hhh : hh = (((P - 1) / 2 : Nat) : Int) := by
      show Cpp.div ((P : Int) - 1) 2 = _
      rw [div_eq _ _ (by omega)]; omega
    have hht : hh.toNat = (P - 1) / 2 := by omega
    obtain ⟨hr1, hcr1⟩ := hr1
    have hr1e : r1 = 1 := by by_contra h; exact hne (decide_eq_true h)
    have ha1 : (aa : ZMod P) ^ ((P - 1) / 2) = 1 := by
      rw [← hht, ← hr1.2.2, hr1e]; simp
    obtain ⟨i1, i2, i3, i4, i5, i6⟩ := hI2
    have i1 : 0 < q := i1
    have i2 : 0 ≤ e := i2
    have i3 : q.toNat * 2 ^ e.toNat = (P - 1) / 2 := i3
    have i4 : q.toNat % 2 = 1 := i4
    have i5 : e.toNat ≤ bitWidth P := i5
    have i6 : s2 ≤ s1 + e.toNat + 1 := i6
    have hqP : q.toNat ≤ (P - 1) / 2 := by rw [← i3]; exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
    omega
  case vc20.h1 =>
    rename_i s0 h0' pp aa hc hh r1 hne s1 hr1 rq q e s2 hI2 z s3 hI3 c0 s4 hc0
    obtain ⟨hab, hak, han⟩ : (0 ≤ aa ∧ aa < P) ∧ aa = a % P ∧ ((aa : Int) : ZMod P) = (a : ZMod P) := norm_spec a
    exact hab
  case vc21.h2 =>
    rename_i s0 h0' pp aa hc hh r1 hne s1 hr1 rq q e s2 hI2 z s3 hI3 c0 s4 hc0
    obtain ⟨hab, hak, han⟩ : (0 ≤ aa ∧ aa < P) ∧ aa = a % P ∧ ((aa : Int) : ZMod P) = (a : ZMod P) := norm_spec a
    have hP2 : P ≠ 2 := fun h => hc (by simp +zetaDelta [h])
    have ha0 : aa ≠ 0 := fun h => hc (by simp [h])
    have haz : (aa : ZMod P) ≠ 0 := cast_ne hab ha0
    obtain ⟨o1, o2⟩ := odd_half (P := P) hP2
    obtain ⟨hg1, hg2⟩ := hg hP2
    have hg0 := nonres_ge hg1
    have hhh : hh = (((P - 1) / 2 : Nat) : Int) := by
      show Cpp.div ((P : Int) - 1) 2 = _
      rw [div_eq _ _ (by omega)]; omega
    have hht : hh.toNat = (P - 1) / 2 := by omega
    obtain ⟨hr1, hcr1⟩ := hr1
    have hr1e : r1 = 1 := by by_contra h; exact hne (decide_eq_true h)
    have ha1 : (aa : ZMod P) ^ ((P - 1) / 2) = 1 := by
      rw [← hht, ← hr1.2.2, hr1e]; simp
    obtain ⟨i1, i2, i3, i4, i5, i6⟩ := hI2
    have i1 : 0 < q := i1
    have i2 : 0 ≤ e := i2
    have i3 : q.toNat * 2 ^ e.toNat = (P - 1) / 2 := i3
    have i4 : q.toNat % 2 = 1 := i4
    have i5 : e.toNat ≤ bitWidth P := i5
    have i6 : s2 ≤ s1 + e.toNat + 1 := i6
    have hqP : q.toNat ≤ (P - 1) / 2 := by rw [← i3]; exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
    have hdiv : Cpp.div (q + 1) 2 = (q + 1) / 2 := div_eq _ _ (by omega)
    omega
  case vc22.h3 =>
    rename_i s0 h0' pp aa hc hh r1 hne s1 hr1 rq q e s2 hI2 z s3 hI3 c0 s4 hc0
    obtain ⟨hab, hak, han⟩ : (0 ≤ aa ∧ aa < P) ∧ aa = a % P ∧ ((aa : Int) : ZMod P) = (a : ZMod P) := norm_spec a
    have hP2 : P ≠ 2 := fun h => hc (by simp +zetaDelta [h])
    have ha0 : aa ≠ 0 := fun h => hc (by simp [h])
    have haz : (aa : ZMod P) ≠ 0 := cast_ne hab ha0
    obtain ⟨o1, o2⟩ := odd_half (P := P) hP2
    obtain ⟨hg1, hg2⟩ := hg hP2
    have hg0 := nonres_ge hg1
    have hhh : hh = (((P - 1) / 2 : Nat) : Int) := by
      show Cpp.div ((P : Int) - 1) 2 = _
      rw [div_eq _ _ (by omega)]; omega
    have hht : hh.toNat = (P - 1) / 2 := by omega
    obtain ⟨hr1, hcr1⟩ := hr1
    have hr1e : r1 = 1 := by by_contra h; exact hne (decide_eq_true h)
    have ha1 : (aa : ZMod P) ^ ((P - 1) / 2) = 1 := by
      rw [← hht, ← hr1.2.2, hr1e]; simp
    obtain ⟨i1, i2, i3, i4, i5, i6⟩ := hI2
    have i1 : 0 < q := i1
    have i2 : 0 ≤ e := i2
    have i3 : q.toNat * 2 ^ e.toNat = (P - 1) / 2 := i3
    have i4 : q.toNat % 2 = 1 := i4
    have i5 : e.toNat ≤ bitWidth P := i5
    have i6 : s2 ≤ s1 + e.toNat + 1 := i6
    have hqP : q.toNat ≤ (P - 1) / 2 := by rw [← i3]; exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
    have hdiv : Cpp.div (q + 1) 2 = (q + 1) / 2 := div_eq _ _ (by omega)
    omega
  case vc23.h1 =>
    rename_i s0 h0' pp aa hc hh r1 hne s1 hr1 rq q e s2 hI2 z s3 hI3 c0 s4 hc0 r0 s5 hr0
    obtain ⟨hab, hak, han⟩ : (0 ≤ aa ∧ aa < P) ∧ aa = a % P ∧ ((aa : Int) : ZMod P) = (a : ZMod P) := norm_spec a
    exact hab
  case vc24.h2 =>
    rename_i s0 h0' pp aa hc hh r1 hne s1 hr1 rq q e s2 hI2 z s3 hI3 c0 s4 hc0 r0 s5 hr0
    obtain ⟨hab, hak, han⟩ : (0 ≤ aa ∧ aa < P) ∧ aa = a % P ∧ ((aa : Int) : ZMod P) = (a : ZMod P) := norm_spec a
    have hP2 : P ≠ 2 := fun h => hc (by simp +zetaDelta [h])
    have ha0 : aa ≠ 0 := fun h => hc (by simp [h])
    have haz : (aa : ZMod P) ≠ 0 := cast_ne hab ha0
    obtain ⟨o1, o2⟩ := odd_half (P := P) hP2
    obtain ⟨hg1, hg2⟩ := hg hP2
    have hg0 := nonres_ge hg1
    have hhh : hh = (((P - 1) / 2 : Nat) : Int) := by
      show Cpp.div ((P : Int) - 1) 2 = _
      rw [div_eq _ _ (by omega)]; omega
    have hht : hh.toNat = (P - 1) / 2 := by omega
    obtain ⟨hr1, hcr1⟩ := hr1
    have hr1e : r1 = 1 := by by_contra h; exact hne (decide_eq_true h)
    have ha1 : (aa : ZMod P) ^ ((P - 1) / 2) = 1 := by
      rw [← hht, ← hr1.2.2, hr1e]; simp
    obtain ⟨i1, i2, i3, i4, i5, i6⟩ := hI2
    have i1 : 0 < q := i1
    have i2 : 0 ≤ e := i2
    have i3 : q.toNat * 2 ^ e.toNat = (P - 1) / 2 := i3
    have i4 : q.toNat % 2 = 1 := i4
    have i5 : e.toNat ≤ bitWidth P := i5
    have i6 : s2 ≤ s1 + e.toNat + 1 := i6
    have hqP : q.toNat ≤ (P - 1) / 2 := by rw [← i3]; exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
    omega
  case vc25.h3 =>
    rename_i s0 h0' pp aa hc hh r1 hne s1 hr1 rq q e s2 hI2 z s3 hI3 c0 s4 hc0 r0 s5 hr0
    obtain ⟨hab, hak, han⟩ : (0 ≤ aa ∧ aa < P) ∧ aa = a % P ∧ ((aa : Int) : ZMod P) = (a : ZMod P) := norm_spec a
    have hP2 : P ≠ 2 := fun h => hc (by simp +zetaDelta [h])
    have ha0 : aa ≠ 0 := fun h => hc (by simp [h])
    have haz : (aa : ZMod P) ≠ 0 := cast_ne hab ha0
    obtain ⟨o1, o2⟩ := odd_half (P := P) hP2
    obtain ⟨hg1, hg2⟩ := hg hP2
    have hg0 := nonres_ge hg1
    have hhh : hh = (((P - 1) / 2 : Nat) : Int) := by
      show Cpp.div ((P : Int) - 1) 2 = _
      rw [div_eq _ _ (by omega)]; omega
    have hht : hh.toNat = (P - 1) / 2 := by omega
    obtain ⟨hr1, hcr1⟩ := hr1
    have hr1e : r1 = 1 := by by_contra h; exact hne (decide_eq_true h)
    have ha1 : (aa : ZMod P) ^ ((P - 1) / 2) = 1 := by
      rw [← hht, ← hr1.2.2, hr1e]; simp
    obtain ⟨i1, i2, i3, i4, i5, i6⟩ := hI2
    have i1 : 0 < q := i1
    have i2 : 0 ≤ e := i2
    have i3 : q.toNat * 2 ^ e.toNat = (P - 1) / 2 := i3
    have i4 : q.toNat % 2 = 1 := i4
    have i5 : e.toNat ≤ bitWidth P := i5
    have i6 : s2 ≤ s1 + e.toNat + 1 := i6
    have hqP : q.toNat ≤ (P - 1) / 2 := by rw [← i3]; exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
    omega
  case vc26.inv =>
    rename_i s0 h0' pp aa hc hh r1 hne s1 hr1 rq q e s2 hI2 z s3 hI3 c0 s4 hc0 r0 s5 hr0 tt s6 htt
    exact ⟨fun ⟨e', c', r', t'⟩ c => ⌜0 ≤ e' ∧ (0 ≤ c' ∧ c' < P) ∧ (0 ≤ r' ∧ r' < P) ∧ (0 ≤ t' ∧ t' < P) ∧
        Inv (aa : ZMod P) (r' : ZMod P) (t' : ZMod P) (c' : ZMod P) e'.toNat ∧
        c + e'.toNat * (e'.toNat + 1) ≤ s6 + e.toNat * (e.toNat + 1)⌝,
      fun ⟨e', c', r', t'⟩ c => ⌜(0 ≤ r' ∧ r' < P) ∧ (r' : ZMod P) * (r' : ZMod P) = (aa : ZMod P) ∧
        c ≤ s6 + e.toNat * (e.toNat + 1) + 1⌝,
      fun ⟨e', c', r', t'⟩ => e'.toNat⟩
  case vc27.step.isTrue =>
    rename_i s0 h0' pp aa hc hh r1 hne s1 hr1 rq q e s2 hI2 z s3 hI3 c0 s4 hc0 r0 s5 hr0 tt s6 htt b ew j1 cw j2 rw' tw s7 hI hq
    obtain ⟨hab, hak, han⟩ : (0 ≤ aa ∧ aa < P) ∧ aa = a % P ∧ ((aa : Int) : ZMod P) = (a : ZMod P) := norm_spec a
    have hP2 : P ≠ 2 := fun h => hc (by simp +zetaDelta [h])
    have ha0 : aa ≠ 0 := fun h => hc (by simp [h])
    have haz : (aa : ZMod P) ≠ 0 := cast_ne hab ha0
    obtain ⟨o1, o2⟩ := odd_half (P := P) hP2
    obtain ⟨hg1, hg2⟩ := hg hP2
    have hg0 := nonres_ge hg1
    have hhh : hh = (((P - 1) / 2 : Nat) : Int) := by
      show Cpp.div ((P : Int) - 1) 2 = _
      rw [div_eq _ _ (by omega)]; omega
    have hht : hh.toNat = (P - 1) / 2 := by omega
    obtain ⟨hr1, hcr1⟩ := hr1
    have hr1e : r1 = 1 := by by_contra h; exact hne (decide_eq_true h)
    have ha1 : (aa : ZMod P) ^ ((P - 1) / 2) = 1 := by
      rw [← hht, ← hr1.2.2, hr1e]; simp
    obtain ⟨i1, i2, i3, i4, i5, i6⟩ := hI2
    have i1 : 0 < q := i1
    have i2 : 0 ≤ e := i2
    have i3 : q.toNat * 2 ^ e.toNat = (P - 1) / 2 := i3
    have i4 : q.toNat % 2 = 1 := i4
    have i5 : e.toNat ≤ bitWidth P := i5
    have i6 : s2 ≤ s1 + e.toNat + 1 := i6
    have hqP : q.toNat ≤ (P - 1) / 2 := by rw [← i3]; exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
    obtain ⟨z1, z2, z3, z4⟩ := hI3
    have zb : 0 ≤ z ∧ z < P := by omega
    have zz : (z : ZMod P) ≠ 0 := cast_ne zb (by omega)
    obtain ⟨w1, w2, w3, w4, w5, w6⟩ := hI
    have w1 : 0 ≤ ew := w1
    have w2 : 0 ≤ cw ∧ cw < P := w2
    have w3 : 0 ≤ rw' ∧ rw' < P := w3
    have w4 : 0 ≤ tw ∧ tw < P := w4
    have w5 : Inv (aa : ZMod P) (rw' : ZMod P) (tw : ZMod P) (cw : ZMod P) ew.toNat := w5
    have w6 : s7 + ew.toNat * (ew.toNat + 1) ≤ s6 + e.toNat * (e.toNat + 1) := w6
    have h0 : ew = 0 := by
      have : ¬ 0 < ew := fun h => by simp [h] at hq
      omega
    rw [h0] at w5
    obtain ⟨k1, k2, -⟩ := w5
    simp only [Int.toNat_zero, Nat.pow_zero, pow_one] at k2
    rw [k2, mul_one] at k1
    exact ⟨w3, k1, by omega⟩
  case vc28.step =>
    rename_i s0 h0' pp aa hc hh r1 hne s1 hr1 rq q e s2 hI2 z s3 hI3 c0 s4 hc0 r0 s5 hr0 tt s6 htt b ew j1 cw j2 rw' tw s7 hI hq e2 pref cur suff hr b2 s8 hJ u2
    obtain ⟨j1, j2⟩ := hJ
    dsimp only at j1 j2
    simp only [List.length_append, List.length_singleton]
    refine ⟨?_, by omega⟩
    have := is_mul j1 j1
    rw [← pow_add, ← two_mul, ← pow_succ'] at this
    exact this
  case vc29.step.isFalse.pre =>
    rename_i s0 h0' pp aa hc hh r1 hne s1 hr1 rq q e s2 hI2 z s3 hI3 c0 s4 hc0 r0 s5 hr0 tt s6 htt b ew j1 cw j2 rw' tw s7 hI hq e2
    have w4 : 0 ≤ tw ∧ tw < P := hI.2.2.2.1
    refine ⟨⟨w4.1, w4.2, by simp⟩, by simp⟩
  case vc30.step.isFalse.post.success.isTrue =>
    rename_i s0 h0' pp aa hc hh r1 hne s1 hr1 rq q e s2 hI2 z s3 hI3 c0 s4 hc0 r0 s5 hr0 tt s6 htt b ew j1 cw j2 rw' tw s7 hI hq e2 u3 c2 jp hu r3 t3 s8 hJ
    obtain ⟨hab, hak, han⟩ : (0 ≤ aa ∧ aa < P) ∧ aa = a % P ∧ ((aa : Int) : ZMod P) = (a : ZMod P) := norm_spec a
    have hP2 : P ≠ 2 := fun h => hc (by simp +zetaDelta [h])
    have ha0 : aa ≠ 0 := fun h => hc (by simp [h])
    have haz : (aa : ZMod P) ≠ 0 := cast_ne hab ha0
    obtain ⟨o1, o2⟩ := odd_half (P := P) hP2
    obtain ⟨hg1, hg2⟩ := hg hP2
    have hg0 := nonres_ge hg1
    have hhh : hh = (((P - 1) / 2 : Nat) : Int) := by
      show Cpp.div ((P : Int) - 1) 2 = _
      rw [div_eq _ _ (by omega)]; omega
    have hht : hh.toNat = (P - 1) / 2 := by omega
    obtain ⟨hr1, hcr1⟩ := hr1
    have hr1e : r1 = 1 := by by_contra h; exact hne (decide_eq_true h)
    have ha1 : (aa : ZMod P) ^ ((P - 1) / 2) = 1 := by
      rw [← hht, ← hr1.2.2, hr1e]; simp
    obtain ⟨i1, i2, i3, i4, i5, i6⟩ := hI2
    have i1 : 0 < q := i1
    have i2 : 0 ≤ e := i2
    have i3 : q.toNat * 2 ^ e.toNat = (P - 1) / 2 := i3
    have i4 : q.toNat % 2 = 1 := i4
    have i5 : e.toNat ≤ bitWidth P := i5
    have i6 : s2 ≤ s1 + e.toNat + 1 := i6
    have hqP : q.toNat ≤ (P - 1) / 2 := by rw [← i3]; exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
    obtain ⟨z1, z2, z3, z4⟩ := hI3
    have zb : 0 ≤ z ∧ z < P := by omega
    have zz : (z : ZMod P) ≠ 0 := cast_ne zb (by omega)
    obtain ⟨w1, w2, w3, w4, w5, w6⟩ := hI
    have w1 : 0 ≤ ew := w1
    have w2 : 0 ≤ cw ∧ cw < P := w2
    have w3 : 0 ≤ rw' ∧ rw' < P := w3
    have w4 : 0 ≤ tw ∧ tw < P := w4
    have w5 : Inv (aa : ZMod P) (rw' : ZMod P) (tw : ZMod P) (cw : ZMod P) ew.toNat := w5
    have w6 : s7 + ew.toNat * (ew.toNat + 1) ≤ s6 + e.toNat * (e.toNat + 1) := w6
    have hpos : 0 < ew := by by_contra h; exact hq (by simp [h])
    have hes : ew.toNat = e2.toNat + 1 := by show ew.toNat = (ew - 1).toNat + 1; omega
    have he2 : 0 ≤ e2 := by show 0 ≤ ew - 1; omega
    obtain ⟨j1, j2⟩ := hJ
    dsimp only at j1 j2
    have hl : (range 0 e2).length = e2.toNat := by rw [range_length]; omega
    rw [hl] at j1 j2
    have hc2 : Is c2 ((cw : ZMod P) * (cw : ZMod P)) := is_mul ⟨w2.1, w2.2, rfl⟩ ⟨w2.1, w2.2, rfl⟩
    rw [hes] at w5 w6
    have hsq : (e2.toNat + 1) * (e2.toNat + 1 + 1) = e2.toNat * (e2.toNat + 1) + 2 * (e2.toNat + 1) := by ring
    have hu1 := cast_one (P := P) j1.1 j1.2.1
    rw [j1.2.2] at hu1
    have hu : u3 ≠ 1 := of_decide_eq_true hu
    have hi := step_mul w5 (fun h => hu (hu1.mpr h))
    have hr3 : Is r3 ((rw' : ZMod P) * (cw : ZMod P)) := is_mul ⟨w3.1, w3.2, rfl⟩ ⟨w2.1, w2.2, rfl⟩
    have ht3 : Is t3 ((tw : ZMod P) * ((cw : ZMod P) * (cw : ZMod P))) := is_mul ⟨w4.1, w4.2, rfl⟩ hc2
    rw [← hc2.2.2] at hi ht3
    rw [← hr3.2.2, ← ht3.2.2] at hi
    show (0 ≤ e2 ∧ (0 ≤ c2 ∧ c2 < P) ∧ (0 ≤ r3 ∧ r3 < P) ∧ (0 ≤ t3 ∧ t3 < P) ∧
      Inv (aa : ZMod P) (r3 : ZMod P) (t3 : ZMod P) (c2 : ZMod P) e2.toNat ∧
      s8 + e2.toNat * (e2.toNat + 1) ≤ s6 + e.toNat * (e.toNat + 1)) ∧ e2.toNat < ew.toNat
    exact ⟨⟨he2, ⟨hc2.1, hc2.2.1⟩, ⟨hr3.1, hr3.2.1⟩, ⟨ht3.1, ht3.2.1⟩, hi, by omega⟩, by omega⟩
  case vc31.step.isFalse.post.success.isFalse =>
    rename_i s0 h0' pp aa hc hh r1 hne s1 hr1 rq q e s2 hI2 z s3 hI3 c0 s4 hc0 r0 s5 hr0 tt s6 htt b ew j1 cw j2 rw' tw s7 hI hq e2 u3 c2 jp hu s8 hJ
    obtain ⟨hab, hak, han⟩ : (0 ≤ aa ∧ aa < P) ∧ aa = a % P ∧ ((aa : Int) : ZMod P) = (a : ZMod P) := norm_spec a
    have hP2 : P ≠ 2 := fun h => hc (by simp +zetaDelta [h])
    have ha0 : aa ≠ 0 := fun h => hc (by simp [h])
    have haz : (aa : ZMod P) ≠ 0 := cast_ne hab ha0
    obtain ⟨o1, o2⟩ := odd_half (P := P) hP2
    obtain ⟨hg1, hg2⟩ := hg hP2
    have hg0 := nonres_ge hg1
    have hhh : hh = (((P - 1) / 2 : Nat) : Int) := by
      show Cpp.div ((P : Int) - 1) 2 = _
      rw [div_eq _ _ (by omega)]; omega
    have hht : hh.toNat = (P - 1) / 2 := by omega
    obtain ⟨hr1, hcr1⟩ := hr1
    have hr1e : r1 = 1 := by by_contra h; exact hne (decide_eq_true h)
    have ha1 : (aa : ZMod P) ^ ((P - 1) / 2) = 1 := by
      rw [← hht, ← hr1.2.2, hr1e]; simp
    obtain ⟨i1, i2, i3, i4, i5, i6⟩ := hI2
    have i1 : 0 < q := i1
    have i2 : 0 ≤ e := i2
    have i3 : q.toNat * 2 ^ e.toNat = (P - 1) / 2 := i3
    have i4 : q.toNat % 2 = 1 := i4
    have i5 : e.toNat ≤ bitWidth P := i5
    have i6 : s2 ≤ s1 + e.toNat + 1 := i6
    have hqP : q.toNat ≤ (P - 1) / 2 := by rw [← i3]; exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
    obtain ⟨z1, z2, z3, z4⟩ := hI3
    have zb : 0 ≤ z ∧ z < P := by omega
    have zz : (z : ZMod P) ≠ 0 := cast_ne zb (by omega)
    obtain ⟨w1, w2, w3, w4, w5, w6⟩ := hI
    have w1 : 0 ≤ ew := w1
    have w2 : 0 ≤ cw ∧ cw < P := w2
    have w3 : 0 ≤ rw' ∧ rw' < P := w3
    have w4 : 0 ≤ tw ∧ tw < P := w4
    have w5 : Inv (aa : ZMod P) (rw' : ZMod P) (tw : ZMod P) (cw : ZMod P) ew.toNat := w5
    have w6 : s7 + ew.toNat * (ew.toNat + 1) ≤ s6 + e.toNat * (e.toNat + 1) := w6
    have hpos : 0 < ew := by by_contra h; exact hq (by simp [h])
    have hes : ew.toNat = e2.toNat + 1 := by show ew.toNat = (ew - 1).toNat + 1; omega
    have he2 : 0 ≤ e2 := by show 0 ≤ ew - 1; omega
    obtain ⟨j1, j2⟩ := hJ
    dsimp only at j1 j2
    have hl : (range 0 e2).length = e2.toNat := by rw [range_length]; omega
    rw [hl] at j1 j2
    have hc2 : Is c2 ((cw : ZMod P) * (cw : ZMod P)) := is_mul ⟨w2.1, w2.2, rfl⟩ ⟨w2.1, w2.2, rfl⟩
    rw [hes] at w5 w6
    have hsq : (e2.toNat + 1) * (e2.toNat + 1 + 1) = e2.toNat * (e2.toNat + 1) + 2 * (e2.toNat + 1) := by ring
    have hu1 := cast_one (P := P) j1.1 j1.2.1
    rw [j1.2.2] at hu1
    have hu : u3 = 1 := by by_contra h; exact hu (decide_eq_true h)
    have hi := step_keep w5 (hu1.mp hu)
    rw [← hc2.2.2] at hi
    show (0 ≤ e2 ∧ (0 ≤ c2 ∧ c2 < P) ∧ (0 ≤ rw' ∧ rw' < P) ∧ (0 ≤ tw ∧ tw < P) ∧
      Inv (aa : ZMod P) (rw' : ZMod P) (tw : ZMod P) (c2 : ZMod P) e2.toNat ∧
      s8 + e2.toNat * (e2.toNat + 1) ≤ s6 + e.toNat * (e.toNat + 1)) ∧ e2.toNat < ew.toNat
    exact ⟨⟨he2, ⟨hc2.1, hc2.2.1⟩, w3, w4, hi, by omega⟩, by omega⟩
  case vc33.isFalse.post.success.isFalse.post.success.post.success.post.success.post.success.post.success.pre =>
    rename_i s0 h0' pp aa hc hh r1 hne s1 hr1 rq q e s2 hI2 z s3 hI3 c0 s4 hc0 r0 s5 hr0 tt s6 htt
    obtain ⟨hab, hak, han⟩ : (0 ≤ aa ∧ aa < P) ∧ aa = a % P ∧ ((aa : Int) : ZMod P) = (a : ZMod P) := norm_spec a
    have hP2 : P ≠ 2 := fun h => hc (by simp +zetaDelta [h])
    have ha0 : aa ≠ 0 := fun h => hc (by simp [h])
    have haz : (aa : ZMod P) ≠ 0 := cast_ne hab ha0
    obtain ⟨o1, o2⟩ := odd_half (P := P) hP2
    obtain ⟨hg1, hg2⟩ := hg hP2
    have hg0 := nonres_ge hg1
    have hhh : hh = (((P - 1) / 2 : Nat) : Int) := by
      show Cpp.div ((P : Int) - 1) 2 = _
      rw [div_eq _ _ (by omega)]; omega
    have hht : hh.toNat = (P - 1) / 2 := by omega
    obtain ⟨hr1, hcr1⟩ := hr1
    have hr1e : r1 = 1 := by by_contra h; exact hne (decide_eq_true h)
    have ha1 : (aa : ZMod P) ^ ((P - 1) / 2) = 1 := by
      rw [← hht, ← hr1.2.2, hr1e]; simp
    obtain ⟨i1, i2, i3, i4, i5, i6⟩ := hI2
    have i1 : 0 < q := i1
    have i2 : 0 ≤ e := i2
    have i3 : q.toNat * 2 ^ e.toNat = (P - 1) / 2 := i3
    have i4 : q.toNat % 2 = 1 := i4
    have i5 : e.toNat ≤ bitWidth P := i5
    have i6 : s2 ≤ s1 + e.toNat + 1 := i6
    have hqP : q.toNat ≤ (P - 1) / 2 := by rw [← i3]; exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
    obtain ⟨z1, z2, z3, z4⟩ := hI3
    have zb : 0 ≤ z ∧ z < P := by omega
    have zz : (z : ZMod P) ≠ 0 := cast_ne zb (by omega)
    have hdiv : Cpp.div (q + 1) 2 = (q + 1) / 2 := div_eq _ _ (by omega)
    obtain ⟨hc0, kc⟩ := hc0
    obtain ⟨hr0, kr⟩ := hr0
    obtain ⟨htt, kt⟩ := htt
    rw [hdiv, show ((q + 1) / 2).toNat = (q.toNat + 1) / 2 by omega] at hr0
    have hi := inv_start hP2 i3 i4 ha1 zz z3
    rw [← hc0.2.2, ← hr0.2.2, ← htt.2.2] at hi
    refine ⟨⟨i2, ⟨hc0.1, hc0.2.1⟩, ⟨hr0.1, hr0.2.1⟩, ⟨htt.1, htt.2.1⟩, hi, le_refl _⟩, ?_⟩
    show e.toNat < fuel
    have : bitWidth P ≤ 31 := bitWidth_lt_pow P 31 hm
    simp only [fuel]; omega
  case vc34.isFalse.post.success.isFalse.post.success.post.success.post.success.post.success.post.success.post.success =>
    rename_i s0 h0' pp aa hc hh r1 hne s1 hr1 rq q e s2 hI2 z s3 hI3 c0 s4 hc0 r0 s5 hr0 tt s6 htt rr j1 j2 rres s7 hI
    obtain ⟨hab, hak, han⟩ : (0 ≤ aa ∧ aa < P) ∧ aa = a % P ∧ ((aa : Int) : ZMod P) = (a : ZMod P) := norm_spec a
    have hP2 : P ≠ 2 := fun h => hc (by simp +zetaDelta [h])
    have ha0 : aa ≠ 0 := fun h => hc (by simp [h])
    have haz : (aa : ZMod P) ≠ 0 := cast_ne hab ha0
    obtain ⟨o1, o2⟩ := odd_half (P := P) hP2
    obtain ⟨hg1, hg2⟩ := hg hP2
    have hg0 := nonres_ge hg1
    have hhh : hh = (((P - 1) / 2 : Nat) : Int) := by
      show Cpp.div ((P : Int) - 1) 2 = _
      rw [div_eq _ _ (by omega)]; omega
    have hht : hh.toNat = (P - 1) / 2 := by omega
    obtain ⟨hr1, hcr1⟩ := hr1
    have hr1e : r1 = 1 := by by_contra h; exact hne (decide_eq_true h)
    have ha1 : (aa : ZMod P) ^ ((P - 1) / 2) = 1 := by
      rw [← hht, ← hr1.2.2, hr1e]; simp
    obtain ⟨i1, i2, i3, i4, i5, i6⟩ := hI2
    have i1 : 0 < q := i1
    have i2 : 0 ≤ e := i2
    have i3 : q.toNat * 2 ^ e.toNat = (P - 1) / 2 := i3
    have i4 : q.toNat % 2 = 1 := i4
    have i5 : e.toNat ≤ bitWidth P := i5
    have i6 : s2 ≤ s1 + e.toNat + 1 := i6
    have hqP : q.toNat ≤ (P - 1) / 2 := by rw [← i3]; exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
    obtain ⟨z1, z2, z3, z4⟩ := hI3
    have zb : 0 ≤ z ∧ z < P := by omega
    have zz : (z : ZMod P) ≠ 0 := cast_ne zb (by omega)
    obtain ⟨k1, k2, k3⟩ := hI
    have k1 : 0 ≤ rres ∧ rres < P := k1
    have k2 : (rres : ZMod P) * (rres : ZMod P) = (aa : ZMod P) := k2
    refine ⟨⟨k1.1, k1.2, ?_⟩, ?_⟩
    · rw [han, ← Int.cast_mul] at k2
      exact (ZMod.intCast_eq_intCast_iff _ _ P).mp k2
    · have c1 := hc0.2
      have c2 := hr0.2
      have c3 := htt.2
      have e1 : e.toNat * (e.toNat + 1) ≤ bitWidth P * (bitWidth P + 1) := Nat.mul_le_mul i5 (by omega)
      have e2 : (g + 6) * (bitWidth P + 3) + (bitWidth P + 2) * (bitWidth P + 2) =
        (g + 1) * (bitWidth P + 3) + bitWidth P * (bitWidth P + 1) + 8 * bitWidth P + 19 := by ring
      omega
  all_goals simp

/-- `mod_sqrt(a, p)` for a prime `p < 2 ^ 31`: the result is a square root, or there is none. The number of steps is
bounded by any quadratic nonresidue `g` of `p` (the smallest one is found by the search). -/
theorem mod_sqrt_correct (a : Int) (hm : P < 2 ^ 31) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.mod_sqrt a (P : Int)
    ⦃⇓ r c => ⌜Res P a r ∧ ∀ g, (P ≠ 2 → Nonres P g) →
      c ≤ t0 + (g + 6) * (bitWidth P + 3) + (bitWidth P + 2) * (bitWidth P + 2)⌝⦄ := by
  classical
  by_cases h2 : P = 2
  · obtain ⟨r, c, e, h1, -⟩ := run_of_triple (mod_sqrt_spec a hm 0 (fun h => absurd h2 h) t0)
    refine triple_of_run r c e ⟨h1, fun g _ => ?_⟩
    obtain ⟨r', c', e', -, h3⟩ := run_of_triple (mod_sqrt_spec a hm g (fun h => absurd h2 h) t0)
    rw [e] at e'
    obtain ⟨-, rfl⟩ : r = r' ∧ c = c' := by simpa using e'
    exact h3
  · have hex := exists_nonres (P := P) h2
    have hmod : ∀ g, Nonres P g → Nonres P (g % P) := fun g hg => by
      unfold Nonres at hg ⊢
      rwa [ZMod.natCast_mod]
    have hlt : Nat.find hex < P :=
      lt_of_le_of_lt (Nat.find_min' hex (hmod _ (Nat.find_spec hex))) (Nat.mod_lt _ hP.out.pos)
    obtain ⟨r, c, e, h1, h3⟩ := run_of_triple (mod_sqrt_spec a hm (Nat.find hex) (fun _ => ⟨Nat.find_spec hex, hlt⟩) t0)
    refine triple_of_run r c e ⟨h1, fun g hg => h3.trans ?_⟩
    have := Nat.find_min' hex (hg h2)
    exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _) _

end

end Proofs.Cpp.ModSqrt
