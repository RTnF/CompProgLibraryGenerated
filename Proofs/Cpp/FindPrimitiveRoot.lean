import Proofs.Cpp.Gen.FindPrimitiveRoot
import Proofs.Cpp.Factorize
import Proofs.Math.PrimitiveRoot
import Proofs.Cpp.EulerianTrail
import Proofs.Cpp.MinimumArborescence

/-! # `find_primitive_root` (library/number_theory/find_primitive_root.hpp)

`Check` is the test of a candidate by the factors of `p - 1` (`check_iff`), and `find_primitive_root_spec`: the result
is the least primitive root. -/

open Std.Do Proofs.Cpp Proofs.Cpp.Gen Proofs.PrimitiveRoot Proofs.Cpp.Factorize
open Proofs.Cpp.EulerianTrail (range_at)

namespace Proofs.Cpp.FindPrimitiveRoot

theorem mul_spec (x y p : UInt64) (hp : 0 < p.toNat) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.mul_mod_u128 x y p ⦃⇓ r c => ⌜r.toNat = x.toNat * y.toNat % p.toNat ∧ c = t0 + 1⌝⦄ := by
  mvcgen [cp.mul_mod_u128]
  rename_i t ht
  refine ⟨?_, by omega⟩
  have hlt : x.toNat * y.toNat % p.toNat < 2 ^ 64 := by
    have := Nat.mod_lt (x.toNat * y.toNat) hp; have := p.toNat_lt; omega
  rw [show (x.toNat : Int) * y.toNat = ((x.toNat * y.toNat : Nat) : Int) by simp, mod_toInt, ofNat_ofInt _ hlt]

theorem pw_odd (P B E M : Nat) (he : E % 2 = 1) : P * B % M * (B * B % M) ^ (E / 2) % M = P * B ^ E % M :=
  Proofs.Cpp.IsPrime.pw_odd P B E M he

theorem pow_spec (x y p : UInt64) (hp : 2 ≤ p.toNat) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.pow_mod_u128 x y p
    ⦃⇓ r c => ⌜r.toNat = x.toNat ^ y.toNat % p.toNat ∧ c ≤ t0 + 2 + 3 * bitWidth y.toNat⌝⦄ := by
  mvcgen [cp.pow_mod_u128, mul_spec]
  case inv =>
    exact ⟨fun st c => ⌜st.2.1.toNat < p.toNat ∧ st.2.1.toNat * st.2.2.toNat ^ st.1.toNat % p.toNat = x.toNat ^ y.toNat % p.toNat ∧
        c + 3 * bitWidth st.1.toNat ≤ t0 + 1 + 3 * bitWidth y.toNat⌝,
      fun st c => ⌜st.2.1.toNat = x.toNat ^ y.toNat % p.toNat ∧ c ≤ t0 + 2 + 3 * bitWidth y.toNat⌝,
      fun st => st.1.toNat⟩
  case vc2.step.isTrue =>
    rename_i s0 h0 st e rb r b s hI hc
    obtain ⟨h1, h2, h3⟩ := hI
    have hc : e = 0 := by simpa using hc
    have hc : st.1 = 0 := hc
    rw [hc] at h2 h3
    simp only [UInt64.toNat_zero, Nat.pow_zero, Nat.mul_one, Nat.mod_eq_of_lt h1] at h2
    exact ⟨h2, by omega⟩
  case vc3.hp => omega
  case vc4.hp => omega
  case vc6.hp => omega
  case vc5.step.isFalse.isTrue.post.success.post.success =>
    rename_i s0 h0 st e rb r b s hI hc jp ho r1 s1 h1 r2 e2 s2 h2
    obtain ⟨g1, g2, g3⟩ := hI
    have hc : ¬ e = 0 := by simpa using hc
    have ho := congrArg UInt64.toNat (of_decide_eq_true ho)
    simp only [UInt64.toNat_mod, UInt64.toNat_ofNat, UInt64.toNat_one] at ho
    have ho : e.toNat % 2 = 1 := by simpa using ho
    obtain ⟨bw, lt⟩ := Proofs.Cpp.IsPrime.bw_y _ hc
    have he2 : e2.toNat = e.toNat / 2 := by show (e / 2).toNat = _; simp
    obtain ⟨q1, q2⟩ := h1
    obtain ⟨q3, q4⟩ := h2
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · show r1.toNat < _
      rw [q1]; exact Nat.mod_lt _ (by omega)
    · show r1.toNat * r2.toNat ^ e2.toNat % _ = _
      rw [q1, q3, he2, pw_odd _ _ _ _ ho]; exact g2
    · have g3 : s + 3 * bitWidth e.toNat ≤ _ := g3
      show s2 + 3 * bitWidth e2.toNat ≤ _
      rw [he2]; omega
    · show e2.toNat < e.toNat
      omega
  case vc7.step.isFalse.isFalse.post.success =>
    rename_i s0 h0 st e rb r b s hI hc jp ho r2 e2 s2 h2
    obtain ⟨g1, g2, g3⟩ := hI
    have hc : ¬ e = 0 := by simpa using hc
    have ho : ¬ e.toNat % 2 = 1 := fun h => ho (decide_eq_true (UInt64.toNat_inj.mp (by simpa using h)))
    obtain ⟨bw, lt⟩ := Proofs.Cpp.IsPrime.bw_y _ hc
    have he2 : e2.toNat = e.toNat / 2 := by show (e / 2).toNat = _; simp
    obtain ⟨q3, q4⟩ := h2
    refine ⟨⟨g1, ?_, ?_⟩, ?_⟩
    · show r.toNat * r2.toNat ^ e2.toNat % _ = _
      rw [q3, he2, Proofs.Cpp.IsPrime.pw_even _ _ _ _ ho]; exact g2
    · have g3 : s + 3 * bitWidth e.toNat ≤ _ := g3
      show s2 + 3 * bitWidth e2.toNat ≤ _
      rw [he2]; omega
    · show e2.toNat < e.toNat
      omega
  case vc8.pre =>
    rename_i s0 h0
    refine ⟨⟨by show (1 : UInt64).toNat < _; simp; omega, by simp, by show s0 + 1 + 3 * bitWidth y.toNat ≤ _; omega⟩, ?_⟩
    have := y.toNat_lt
    show y.toNat < fuel
    simp only [fuel]; omega
  case vc9.post.success =>
    rename_i s0 h0 r st rest s hI
    exact hI
  all_goals first | exact ExceptConds.entails_false | simp

/-- `g` passes the test of every factor. -/
def Check (g p : Nat) (f : Array UInt64) : Prop := ∀ i < f.size, g ^ ((p - 1) / f[i]!.toNat) % p ≠ 1

theorem pred_toNat {p : UInt64} (hp : 2 ≤ p.toNat) : (p - 1).toNat = p.toNat - 1 := by
  rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simp; omega)]; simp

theorem check_spec (g p : UInt64) (f : Array UInt64) (hp : 2 ≤ p.toNat) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.is_primitive_root g p f
    ⦃⇓ r c => ⌜(r = true ↔ Check g.toNat p.toNat f) ∧ c ≤ t0 + 1 + (3 + 3 * bitWidth p.toNat) * f.size⌝⦄ := by
  have hP := fun x y => pow_spec x y p hp
  have hbw : ∀ q : UInt64, bitWidth ((p - 1) / q).toNat ≤ bitWidth p.toNat := fun q => bitWidth_mono (by
    rw [UInt64.toNat_div, pred_toNat hp]
    have := Nat.div_le_self (p.toNat - 1) q.toNat
    omega)
  have hsz : size f = (f.size : Int) := rfl
  have step : ∀ {a b : Nat}, a < b → (3 + 3 * bitWidth p.toNat) * a + (3 + 3 * bitWidth p.toNat) ≤ (3 + 3 * bitWidth p.toNat) * b :=
    fun {a b} h => by
      have := Nat.mul_le_mul_left (3 + 3 * bitWidth p.toNat) (show a + 1 ≤ b by omega)
      rwa [Nat.mul_add, Nat.mul_one] at this
  mvcgen [cp.is_primitive_root, hP]
  case inv1 =>
    exact ⇓⟨xs, ret, _⟩ c => ⌜c ≤ t0 + 1 + (3 + 3 * bitWidth p.toNat) * f.size ∧ (xs.suffix ≠ [] → ret = none) ∧
      (ret = none → c ≤ t0 + 1 + (3 + 3 * bitWidth p.toNat) * xs.prefix.length ∧
        ∀ i < xs.prefix.length, g.toNat ^ ((p.toNat - 1) / f[i]!.toNat) % p.toNat ≠ 1) ∧
      (∀ x, ret = some x → x = false ∧ ¬ Check g.toNat p.toNat f)⌝
  case vc1.step.post.success.isTrue =>
    rename_i s0 h0 k pref cur suff hr b s hI r he s2 hq
    obtain ⟨g1, g2, g3, g4⟩ := hI
    obtain ⟨g5, g6⟩ := g3 (g2 (by simp))
    obtain ⟨rfl, hl⟩ := range_at hr
    rw [show k = (f.size : Int) from rfl, Int.toNat_natCast] at hl
    obtain ⟨q1, q2⟩ := hq
    have he : r = 1 := of_decide_eq_true he
    rw [he, UInt64.toNat_div, pred_toNat hp, get_eq, Int.toNat_natCast] at q1
    have hb := hbw (get f (pref.length : Int))
    have hs := step hl
    dsimp only at g5
    refine ⟨by omega, fun h => absurd rfl h, fun h => by simp at h, fun x hx => ⟨by simpa using hx.symm, fun hC => ?_⟩⟩
    exact hC _ hl q1.symm
  case vc2.step.post.success.isFalse =>
    rename_i s0 h0 k pref cur suff hr b s hI r he s2 hq
    obtain ⟨g1, g2, g3, g4⟩ := hI
    obtain ⟨g5, g6⟩ := g3 (g2 (by simp))
    obtain ⟨rfl, hl⟩ := range_at hr
    rw [show k = (f.size : Int) from rfl, Int.toNat_natCast] at hl
    obtain ⟨q1, q2⟩ := hq
    have he : ¬ r = 1 := fun h => he (decide_eq_true h)
    rw [UInt64.toNat_div, pred_toNat hp, get_eq, Int.toNat_natCast] at q1
    have hb := hbw (get f (pref.length : Int))
    have hs := step hl
    dsimp only at g5 g6
    simp only [List.length_append, List.length_singleton]
    refine ⟨by omega, fun _ => by trivial, fun _ => ⟨by rw [Nat.mul_add, Nat.mul_one]; omega, fun i hi => ?_⟩, fun x hx => by simp at hx⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with c | rfl
    · exact g6 i c
    · rw [← q1]
      exact fun h => he (UInt64.toNat_inj.mp (by simpa using h))
  case vc3.pre =>
    rename_i s0 h0 k
    exact ⟨by omega, fun _ => by trivial, fun _ => ⟨by simp; omega, fun i hi => absurd hi (by simp)⟩, fun x hx => by simp at hx⟩
  case vc4.post.success.h_1 =>
    rename_i s0 h0 k r a hx s hI
    obtain ⟨g1, g2, g3, g4⟩ := hI
    obtain ⟨e, h⟩ := g4 a hx
    rw [e]
    exact ⟨by simp [h], g1⟩
  case vc5.post.success.h_2 =>
    rename_i s0 h0 k r hx s hI
    obtain ⟨g1, g2, g3, g4⟩ := hI
    obtain ⟨g5, g6⟩ := g3 hx
    have hl : (range 0 k).length = f.size := by rw [range_length]; show ((f.size : Int) - 0).toNat = _; omega
    dsimp only at g6
    rw [hl] at g6
    exact ⟨⟨fun _ => g6, fun _ => trivial⟩, g1⟩
  all_goals first | exact ExceptConds.entails_false | simp

/-! ## The factors -/

theorem mem_dvd {f : Array UInt64} {i : Nat} (hi : i < f.size) : f[i]!.toNat ∣ prodL f := by
  unfold prodL
  rw [getElem!_pos f i hi]
  exact List.dvd_prod (List.mem_map_of_mem (by simp))

theorem prime_mem {f : Array UInt64} {q : Nat} (hq : q.Prime) (hf : ∀ x ∈ f.toList, x.toNat.Prime) (h : q ∣ prodL f) :
    ∃ i < f.size, f[i]!.toNat = q := by
  unfold prodL at h
  obtain ⟨a, ha, hd⟩ := (Prime.dvd_prod_iff hq.prime).mp h
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
  obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp hx
  refine ⟨i, by simpa using hi, ?_⟩
  rw [getElem!_pos f i (by simpa using hi), (Nat.prime_dvd_prime_iff_eq hq (hf x hx)).mp hd, ← e]
  simp

theorem pow_one_iff {p g e : Nat} (hp : 2 ≤ p) : g ^ e % p = 1 ↔ (g : ZMod p) ^ e = 1 := by
  have h := ZMod.natCast_eq_natCast_iff' (g ^ e) 1 p
  push_cast at h
  rw [h, Nat.mod_eq_of_lt (show 1 < p by omega)]

/-- A primitive root passes the tests. -/
theorem check_of {p g : Nat} {f : Array UInt64} (hp : p.Prime) (hf : Good f) (hm : prodL f = p - 1) (h : IsPRoot p g) :
    Check g p f := by
  intro i hi he
  rw [pow_one_iff hp.two_le] at he
  have hd := orderOf_dvd_of_pow_eq_one he
  unfold IsPRoot at h
  rw [h] at hd
  have h2 := (hf (f[i]!) (by rw [getElem!_pos f i hi]; simp)).1
  have h1 : 0 < p - 1 := by have := hp.two_le; omega
  have h3 : f[i]!.toNat ∣ p - 1 := hm ▸ mem_dvd hi
  have hlt : (p - 1) / f[i]!.toNat < p - 1 := Nat.div_lt_self h1 (by omega)
  have hpos : 0 < (p - 1) / f[i]!.toNat := Nat.div_pos (Nat.le_of_dvd h1 h3) (by omega)
  exact absurd (Nat.le_of_dvd hpos hd) (by omega)

/-- With the prime factors the test decides. -/
theorem check_iff {p g : Nat} {f : Array UInt64} (hp : p.Prime) (hf : Good f) (hm : prodL f = p - 1) (hW : W) (h1 : 1 ≤ g)
    (h2 : g < p) : Check g p f ↔ IsPRoot p g := by
  refine ⟨fun h => ?_, check_of hp hf hm⟩
  rw [proot_iff p g hp (zmod_ne_zero p g h1 h2)]
  intro q hq hd
  obtain ⟨i, hi, e⟩ := prime_mem hq (fun x hx => Nat.prime_def.2 ((hf x hx).2 hW)) (hm ▸ hd)
  have := h i hi
  rw [e, Ne, pow_one_iff hp.two_le] at this
  exact this

/-- The result is the least primitive root of the prime `p` (`W`: the hypothesis of `is_prime`). A candidate is tested
in `O(log(p)^2)` steps, and `r` candidates are tested. -/
theorem find_primitive_root_spec (p : UInt64) (hp : p.toNat.Prime) (h63 : p.toNat < 2 ^ 63) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.find_primitive_root p
    ⦃⇓ r c => ⌜1 ≤ r.toNat ∧ r.toNat < p.toNat ∧
      (W → IsPRoot p.toNat r.toNat ∧ ∀ g, 1 ≤ g → g < r.toNat → ¬ IsPRoot p.toNat g) ∧
      c ≤ t0 + Kc * (p.toNat - 1) + 602 + r.toNat * (2 + 3 * (bitWidth p.toNat + 1) * bitWidth p.toNat)⌝⦄ := by
  have h2 := hp.two_le
  have hpt := pred_toNat h2
  have hF := fun h => factorize_spec (p - 1) h
  have hC := fun g f => check_spec g p f h2
  obtain ⟨G, hG1, hG2, hG⟩ := exists_proot _ hp
  have hcost : ∀ {f : Array UInt64} {A B : Prop}, (prodL f = (p - 1).toNat ∧ Good f ∧ A ∧ B) →
      (3 + 3 * bitWidth p.toNat) * f.size ≤ 3 * (bitWidth p.toNat + 1) * bitWidth p.toNat := fun {f A B} h => by
    have h3 := pow_le_prod f.toList (fun x hx => (h.2.1 x hx).1)
    rw [show (f.toList.map UInt64.toNat).prod = p.toNat - 1 from h.1.trans hpt, Array.length_toList] at h3
    have h4 := lt_bitWidth (show 2 ^ f.size ≤ p.toNat by omega)
    rw [show 3 + 3 * bitWidth p.toNat = 3 * (bitWidth p.toNat + 1) by omega]
    exact Nat.mul_le_mul_left _ (le_of_lt h4)
  mvcgen [cp.find_primitive_root, hF, hC]
  case vc1.h => omega
  case vc2.inv =>
    rename_i s0 h0 f s hf
    exact ⟨fun g c => ⌜1 ≤ g.toNat ∧ g.toNat ≤ G ∧ (∀ x, 1 ≤ x → x < g.toNat → ¬ Check x p.toNat f) ∧
        c + (2 + 3 * (bitWidth p.toNat + 1) * bitWidth p.toNat) ≤
          s + g.toNat * (2 + 3 * (bitWidth p.toNat + 1) * bitWidth p.toNat)⌝,
      fun g c => ⌜1 ≤ g.toNat ∧ g.toNat ≤ G ∧ (∀ x, 1 ≤ x → x < g.toNat → ¬ Check x p.toNat f) ∧ Check g.toNat p.toNat f ∧
        c ≤ s + g.toNat * (2 + 3 * (bitWidth p.toNat + 1) * bitWidth p.toNat)⌝,
      fun g => p.toNat - g.toNat⟩
  case vc3.step.post.success.isTrue =>
    rename_i s0 h0 f s1 hf g s2 hI r hr s3 hq
    obtain ⟨g1, g2, g3, g4⟩ := hI
    have hr : r = true := by simpa using hr
    have hd := hcost hf
    exact ⟨g1, g2, g3, hq.1.mp hr, by have := hq.2; omega⟩
  case vc4.step.post.success.isFalse =>
    rename_i s0 h0 f s1 hf g s2 hI r hr g' s3 hq
    obtain ⟨g1, g2, g3, g4⟩ := hI
    have hr : ¬ r = true := by simpa using hr
    have hd := hcost hf
    have hno : ¬ Check g.toNat p.toNat f := fun h => hr (hq.1.mpr h)
    have hne : g.toNat ≠ G := fun e => hno (e ▸ check_of hp hf.2.1 (hf.1.trans hpt) hG)
    have hg' : g'.toNat = g.toNat + 1 := by
      show (g + 1).toNat = _
      rw [UInt64.toNat_add]
      simp only [UInt64.toNat_one]
      exact Nat.mod_eq_of_lt (by omega)
    refine ⟨⟨by omega, by omega, fun x hx1 hx2 => ?_, ?_⟩, by
      show p.toNat - g'.toNat < p.toNat - g.toNat
      omega⟩
    · rw [hg'] at hx2
      rcases Nat.lt_succ_iff_lt_or_eq.mp hx2 with c | rfl
      · exact g3 x hx1 c
      · exact hno
    · rw [hg', Nat.add_mul, Nat.one_mul]
      have := hq.2
      omega
  case vc5.post.success.pre =>
    rename_i s0 h0 f s1 hf
    refine ⟨⟨by simp, by simpa using hG1, fun x hx1 hx2 => ?_, by simp⟩, ?_⟩
    · have : (1 : UInt64).toNat = 1 := by simp
      omega
    · simp only [fuel]; omega
  case vc6.post.success.post.success =>
    rename_i s0 h0 f s1 hf r s2 hI
    obtain ⟨g1, g2, g3, g4, g5⟩ := hI
    have hm : prodL f = p.toNat - 1 := hf.1.trans hpt
    have hc := hf.2.2.2
    rw [hpt] at hc
    refine ⟨g1, by omega, fun hW => ⟨(check_iff hp hf.2.1 hm hW g1 (by omega)).mp g4, fun g a b h =>
      g3 g a b (check_of hp hf.2.1 hm h)⟩, by omega⟩
  all_goals first | exact ExceptConds.entails_false | simp

end Proofs.Cpp.FindPrimitiveRoot
