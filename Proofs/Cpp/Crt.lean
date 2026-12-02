import Proofs.Cpp.Gen.Crt
import Proofs.Cpp.InvGcd
import Proofs.Math.CrtMath

/-! # `crt` (library/number_theory/crt.hpp)

`crt_spec`: for `r.size = m.size = n`, moduli `m[j] ≥ 1` and `lcm(m) < 2^63`, `crt(r, m)` returns `(0, 0)` when the
system `x ≡ r[j] (mod m[j])` (`j < n`) has no solution, and otherwise `(y, z)` with `z = lcm(m)`, `0 ≤ y < z` and the
solutions exactly the `x ≡ y (mod z)`; in at most `1 + n (8 + 2 bitWidth lcm(m))` steps. The loop keeps `Good`: the
system of the first `i` congruences is `x ≡ r0 (mod m0)` with `m0` their lcm. The merge step is `Proofs.CrtMath`. -/

open Std.Do Proofs.Cpp Proofs.Cpp.Gen Proofs.CrtMath

namespace Proofs.Cpp.Crt

/-- The lcm of the first `i` moduli. -/
def lcmP (m : Array Int) : Nat → Nat
  | 0 => 1
  | i + 1 => Nat.lcm (lcmP m i) (m[i]!).toNat

/-- `x` solves the first `i` congruences. -/
def Sol (r m : Array Int) (i : Nat) (x : Int) : Prop := ∀ j < i, m[j]! ∣ x - r[j]!

/-- The first `i` congruences are `x ≡ r0 (mod m0)`, `m0` their lcm and `0 ≤ r0 < m0`. -/
def Good (r m : Array Int) (i : Nat) (r0 m0 : Int) : Prop :=
  m0 = (lcmP m i : Int) ∧ 0 ≤ r0 ∧ r0 < m0 ∧ ∀ x, Sol r m i x ↔ m0 ∣ x - r0

theorem lcmP_pos (m : Array Int) (hm : ∀ j < m.size, 0 < m[j]!) : ∀ i, i ≤ m.size → 0 < lcmP m i := by
  intro i
  induction i with
  | zero => intro _; simp [lcmP]
  | succ i ih =>
    intro hi
    simp only [lcmP]
    exact Nat.lcm_pos (ih (by omega)) (by have := hm i (by omega); omega)

theorem lcmP_dvd (m : Array Int) : ∀ i k, i ≤ k → lcmP m i ∣ lcmP m k := by
  intro i k hik
  induction k with
  | zero => have : i = 0 := by omega
            subst this; exact Nat.dvd_refl _
  | succ k ih =>
    rcases Nat.lt_or_eq_of_le hik with h | h
    · exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_lcm_left _ _)
    · subst h; exact Nat.dvd_refl _

theorem lcmP_le (m : Array Int) (hm : ∀ j < m.size, 0 < m[j]!) {i k : Nat} (hik : i ≤ k) (hk : k ≤ m.size) :
    lcmP m i ≤ lcmP m k :=
  Nat.le_of_dvd (lcmP_pos m hm k hk) (lcmP_dvd m i k hik)

theorem mi_le (m : Array Int) (hm : ∀ j < m.size, 0 < m[j]!) {i : Nat} (hi : i < m.size) :
    m[i]! ≤ (lcmP m (i + 1) : Int) := by
  have h1 := hm i hi
  have := Nat.le_of_dvd (lcmP_pos m hm (i + 1) (by omega)) (Nat.dvd_lcm_right (lcmP m i) (m[i]!).toNat)
  simp only [lcmP] at this ⊢
  omega

theorem good_init (r m : Array Int) : Good r m 0 0 1 :=
  ⟨by simp [lcmP], le_refl _, by omega, fun x => ⟨fun _ => Int.one_dvd _, fun _ j hj => by omega⟩⟩

/-- Adding the congruence `i`, reduced modulo `m[i]`. -/
theorem sol_succ {r m : Array Int} {i : Nat} {r0 m0 : Int} (h : Good r m i r0 m0) (x : Int) :
    Sol r m (i + 1) x ↔ Both r0 m0 (r[i]! % m[i]!) m[i]! x := by
  have hred : m[i]! ∣ x - r[i]! ↔ m[i]! ∣ x - r[i]! % m[i]! := by
    have e : x - r[i]! % m[i]! = (x - r[i]!) + m[i]! * (r[i]! / m[i]!) := by
      have := Int.emod_add_mul_ediv r[i]! m[i]!; linarith
    rw [e]; exact (Int.dvd_add_left (Int.dvd_mul_right _ _)).symm
  constructor
  · intro hs
    exact ⟨(h.2.2.2 x).mp (fun j hj => hs j (by omega)), hred.mp (hs i (by omega))⟩
  · rintro ⟨h1, h2⟩ j hj
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hj | hj
    · exact (h.2.2.2 x).mpr h1 j hj
    · subst hj; exact hred.mpr h2

theorem nosol {r m : Array Int} {i n : Nat} {r0 m0 : Int} (h : Good r m i r0 m0) (hin : i < n) {A B C D : Int}
    (hsw : ∀ x, Both A B C D x ↔ Both r0 m0 (r[i]! % m[i]!) m[i]! x) (hno : ∀ x, ¬ Both A B C D x) :
    ∀ x, ¬ Sol r m n x := fun x hs =>
  hno x ((hsw x).mpr ((sol_succ h x).mp (fun j hj => hs j (by omega))))

/-- The merge of the larger modulus `B` with the smaller `D` (after the swap). -/
theorem step {r m : Array Int} {i n : Nat} {r0 m0 : Int} (h : Good r m i r0 m0) (hin : i < n) (hn : n ≤ m.size)
    (hm : ∀ j < m.size, 0 < m[j]!) {A B C D : Int}
    (hsw : (A = r0 ∧ B = m0 ∧ C = r[i]! % m[i]! ∧ D = m[i]!) ∨ (A = r[i]! % m[i]! ∧ B = m[i]! ∧ C = r0 ∧ D = m0))
    (hDB : D ≤ B) :
    0 < D ∧ 0 < B ∧ B ≤ (lcmP m (i + 1) : Int) ∧ D ≤ (lcmP m (i + 1) : Int) ∧
    (B.tmod D = 0 → (A.tmod D ≠ C → ∀ x, ¬ Sol r m n x) ∧ (A.tmod D = C → Good r m (i + 1) A B)) ∧
    (B.tmod D ≠ 0 → ∀ g im : Int, g = (Nat.gcd D.toNat (B % D).toNat : Int) → D ∣ im * B - g →
      ((C - A).tmod g ≠ 0 → ∀ x, ¬ Sol r m n x) ∧
      ((C - A).tmod g = 0 →
        let u1 := D.tdiv g
        let x := ((C - A).tdiv g).tmod u1 * im |>.tmod u1
        let r1 := A + x * B
        Good r m (i + 1) (if r1 < 0 then r1 + B * u1 else r1) (B * u1))) := by
  obtain ⟨hm0, hr0, hr0', hsol⟩ := h
  have him : 0 < m[i]! := hm i (by omega)
  have hm0p : 0 < m0 := by rw [hm0]; have := lcmP_pos m hm i (by omega); omega
  have hr1 : 0 ≤ r[i]! % m[i]! := Int.emod_nonneg _ (by omega)
  have hr1' : r[i]! % m[i]! < m[i]! := Int.emod_lt_of_pos _ him
  have hL : lcmP m (i + 1) = Nat.lcm (lcmP m i) (m[i]!).toNat := rfl
  have hm0L : m0 ≤ (lcmP m (i + 1) : Int) := by
    rw [hm0]; have := lcmP_le m hm (show i ≤ i + 1 by omega) (by omega); omega
  have hmiL := mi_le m hm (i := i) (by omega)
  -- the lcm of the swapped pair is the lcm of the prefix
  have hlcm : (Int.lcm B D : Int) = (lcmP m (i + 1) : Int) := by
    rw [hL]
    have e1 : (lcmP m i : Nat) = m0.natAbs := by omega
    have e2 : (m[i]!).toNat = (m[i]!).natAbs := by omega
    rcases hsw with ⟨-, rfl, -, rfl⟩ | ⟨-, rfl, -, rfl⟩
    · simp only [Int.lcm, e1, e2]
    · simp only [Int.lcm, e1, e2, Nat.lcm_comm]
  have hboth : ∀ x, Both A B C D x ↔ Sol r m (i + 1) x := by
    intro x
    rw [sol_succ ⟨hm0, hr0, hr0', hsol⟩ x]
    rcases hsw with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · exact Iff.rfl
    · exact both_comm _ _ _ _ x
  have hsol_n : ∀ x, Sol r m n x → Both A B C D x := fun x hs => (hboth x).mpr (fun j hj => hs j (by omega))
  have hDp : 0 < D := by rcases hsw with ⟨-, -, -, rfl⟩ | ⟨-, -, -, rfl⟩ <;> omega
  have hBp : 0 < B := by omega
  have hA : 0 ≤ A ∧ A < B := by rcases hsw with ⟨rfl, rfl, -, -⟩ | ⟨rfl, rfl, -, -⟩ <;> omega
  have hC : 0 ≤ C ∧ C < D := by rcases hsw with ⟨-, -, rfl, rfl⟩ | ⟨-, -, rfl, rfl⟩ <;> omega
  have hBL : B ≤ (lcmP m (i + 1) : Int) := by rcases hsw with ⟨-, rfl, -, -⟩ | ⟨-, rfl, -, -⟩ <;> omega
  refine ⟨hDp, hBp, hBL, by omega, fun hd => ?_, fun hd g im hg hgi => ?_⟩
  · have hdvd : D ∣ B := Int.dvd_of_tmod_eq_zero hd
    obtain ⟨e, ok, bad⟩ := merge_dvd A B C D hDp hBp hA.1 hC.1 hC.2 hdvd
    refine ⟨fun hne x hs => bad hne x (hsol_n x hs), fun he => ⟨by rw [← hlcm, e], hA.1, hA.2, fun x => ?_⟩⟩
    rw [← hboth x]; exact ok he x
  · have hgg : g = (Int.gcd B D : Int) := by
      rw [hg]
      obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_lt hBp)
      obtain ⟨d, rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_lt hDp)
      rw [show ((b : Int) % (d : Int)) = ((b % d : Nat) : Int) by push_cast; rfl]
      simp only [Int.toNat_natCast, Int.gcd_natCast_natCast]
      rw [Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm]
    subst hgg
    have hD : ¬ D ∣ B := fun h => hd (Int.tmod_eq_zero_of_dvd h)
    obtain ⟨bad, ok⟩ := merge_gen A B C D im hDp hBp hA.1 hA.2 hC.1 hC.2 hgi
    refine ⟨fun hne x hs => bad hne x (hsol_n x hs), fun he => ?_⟩
    obtain ⟨e, l, u, hs⟩ := ok he
    intro u1 x r1
    refine ⟨by rw [e, hlcm], l, u, fun y => ?_⟩
    rw [← hboth y]
    refine (hs y).trans ⟨fun h => Int.dvd_trans ?_ h, fun h => Int.dvd_trans ?_ h⟩
    · rw [e]
    · rw [e]

theorem gcdCost_le (a b : Nat) : gcdCost a b ≤ 2 + bitWidth a + bitWidth b := by
  unfold gcdCost
  split
  · omega
  · rename_i hb
    by_cases ha : a = 0
    · subst ha; simp [hb]
    · have h1 : a < 2 ^ bitWidth a := by unfold bitWidth; simp [ha]; exact Nat.lt_log2_self
      have h2 : b < 2 ^ bitWidth b := by unfold bitWidth; simp [hb]; exact Nat.lt_log2_self
      have h3 : a * b < 2 ^ (bitWidth a + bitWidth b) := by
        rw [Nat.pow_add]; exact Nat.mul_lt_mul'' h1 h2
      have := (Nat.log2_lt (Nat.mul_ne_zero ha hb)).mpr h3
      split <;> omega

/-- The cost bound of one iteration. -/
def K (m : Array Int) : Nat := 8 + 2 * bitWidth (lcmP m m.size)

set_option maxHeartbeats 1000000 in
theorem crt_spec (r m : Array Int) (hsz : m.size = r.size) (hm : ∀ j < m.size, 0 < m[j]!)
    (hL : lcmP m m.size < 2 ^ 63) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.crt r m
    ⦃⇓ x c => ⌜((x = (0, 0) ∧ ∀ y, ¬ Sol r m r.size y) ∨
        (x.2 = (lcmP m r.size : Int) ∧ 0 ≤ x.1 ∧ x.1 < x.2 ∧ ∀ y, Sol r m r.size y ↔ x.2 ∣ y - x.1)) ∧
      c ≤ t0 + 1 + r.size * K m⌝⦄ := by
  mvcgen [cp.crt, Proofs.Cpp.SafeMod.safe_mod_spec, Proofs.Cpp.InvGcd.inv_gcd_spec]
  case inv1 =>
    exact ⇓⟨xs, (ret, r0, m0)⟩ c => ⌜((ret = none ∧ Good r m xs.prefix.length r0 m0) ∨
      (ret = some (0, 0) ∧ xs.suffix = [] ∧ ∀ y, ¬ Sol r m r.size y)) ∧ c ≤ t0 + 1 + xs.prefix.length * K m⌝
  case vc1.hm =>
    rename_i s0 h0 n0 pref cur suff hr b bs r0 m0 s hinv
    have hcur := range_cursor hr
    have hlen := range_prefix_length hr
    simp only [n0, size] at hcur hlen
    simp only [get, show cur.toNat = pref.length by omega]
    exact hm _ (by omega)
  case vc2.step.isTrue.isTrue.isTrue =>
    rename_i s0 h0 n0 pref cur suff hr b bs r0 m0 s hinv r1 m1 jp hsw hdv hne
    have hcur := range_cursor hr
    have hlen := range_prefix_length hr
    simp only [n0, size] at hcur hlen
    have hcn : cur.toNat = pref.length := by omega
    simp at hinv
    obtain ⟨hg, hc⟩ := hinv
    have st := step hg.2 (n := r.size) (by omega) (by omega) hm (A := r1) (B := m1) (C := r0) (D := m0)
      (Or.inr ⟨by simp [r1, get, hcn], by simp [m1, get, hcn], rfl, rfl⟩) (by simp at hsw; omega)
    obtain ⟨hD, hB, hBL, hDL, hdvd, _⟩ := st
    have hno := (hdvd (of_decide_eq_true hdv)).1 (of_decide_eq_true hne)
    simp
    refine ⟨hno, ?_⟩
    have : (pref.length + 1) * K m ≤ r.size * K m := Nat.mul_le_mul_right _ (by omega)
    have : (pref.length + 1) * K m = pref.length * K m + K m := by rw [Nat.add_mul, Nat.one_mul]
    have : 8 ≤ K m := by unfold K; omega
    simp only [range_length, n0, size, Int.sub_zero, Int.toNat_natCast]
    omega
  case vc3.step.isTrue.isTrue.isFalse =>
    rename_i s0 h0 n0 pref cur suff hr b bs r0 m0 s hinv r1 m1 jp hsw hdv hne
    have hcur := range_cursor hr
    have hlen := range_prefix_length hr
    simp only [n0, size] at hcur hlen
    have hcn : cur.toNat = pref.length := by omega
    simp at hinv
    obtain ⟨hg, hc⟩ := hinv
    have hK : 8 ≤ K m := by unfold K; omega
    have hKdef : K m = 8 + 2 * bitWidth (lcmP m m.size) := rfl
    have hKs : (pref.length + 1) * K m = pref.length * K m + K m := by rw [Nat.add_mul, Nat.one_mul]
    have hKn : (pref.length + 1) * K m ≤ r.size * K m := Nat.mul_le_mul_right _ (by omega)
    have hLi : lcmP m (pref.length + 1) ≤ lcmP m m.size := lcmP_le m hm (by omega) (by omega)
    have st := step hg.2 (n := r.size) (by omega) (by omega) hm (A := r1) (B := m1) (C := r0) (D := m0)
      (Or.inr ⟨by simp [r1, get, hcn], by simp [m1, get, hcn], rfl, rfl⟩) (by simp at hsw; omega)
    obtain ⟨hD, hB, hBL, hDL, hdvd, _⟩ := st
    have hgood := (hdvd (of_decide_eq_true hdv)).2 (by by_contra h; exact hne (decide_eq_true h))
    simp
    exact ⟨hgood, by omega⟩
  case vc4.hb =>
    rename_i s0 h0 n0 pref cur suff hr b bs r0 m0 s hinv r1 m1 jp hsw hndv
    have hcur := range_cursor hr
    have hlen := range_prefix_length hr
    simp only [n0, size] at hcur hlen
    have hcn : cur.toNat = pref.length := by omega
    simp at hinv
    obtain ⟨hg, hc⟩ := hinv
    have hK : 8 ≤ K m := by unfold K; omega
    have hKdef : K m = 8 + 2 * bitWidth (lcmP m m.size) := rfl
    have hKs : (pref.length + 1) * K m = pref.length * K m + K m := by rw [Nat.add_mul, Nat.one_mul]
    have hKn : (pref.length + 1) * K m ≤ r.size * K m := Nat.mul_le_mul_right _ (by omega)
    have hLi : lcmP m (pref.length + 1) ≤ lcmP m m.size := lcmP_le m hm (by omega) (by omega)
    have st := step hg.2 (n := r.size) (by omega) (by omega) hm (A := r1) (B := m1) (C := r0) (D := m0)
      (Or.inr ⟨by simp [r1, get, hcn], by simp [m1, get, hcn], rfl, rfl⟩) (by simp at hsw; omega)
    exact st.1
  case vc5.hb' =>
    rename_i s0 h0 n0 pref cur suff hr b bs r0 m0 s hinv r1 m1 jp hsw hndv
    have hcur := range_cursor hr
    have hlen := range_prefix_length hr
    simp only [n0, size] at hcur hlen
    have hcn : cur.toNat = pref.length := by omega
    simp at hinv
    obtain ⟨hg, hc⟩ := hinv
    have hK : 8 ≤ K m := by unfold K; omega
    have hKdef : K m = 8 + 2 * bitWidth (lcmP m m.size) := rfl
    have hKs : (pref.length + 1) * K m = pref.length * K m + K m := by rw [Nat.add_mul, Nat.one_mul]
    have hKn : (pref.length + 1) * K m ≤ r.size * K m := Nat.mul_le_mul_right _ (by omega)
    have hLi : lcmP m (pref.length + 1) ≤ lcmP m m.size := lcmP_le m hm (by omega) (by omega)
    have st := step hg.2 (n := r.size) (by omega) (by omega) hm (A := r1) (B := m1) (C := r0) (D := m0)
      (Or.inr ⟨by simp [r1, get, hcn], by simp [m1, get, hcn], rfl, rfl⟩) (by simp at hsw; omega)
    have := st.2.2.2.1
    omega
  case vc6.step.isTrue.isFalse.post.success.isTrue =>
    rename_i s0 h0 n0 pref cur suff hr b bs r0 m0 s hinv r1 m1 jp hsw hndv gr g im u1 hne s' hspec
    have hcur := range_cursor hr
    have hlen := range_prefix_length hr
    simp only [n0, size] at hcur hlen
    have hcn : cur.toNat = pref.length := by omega
    simp at hinv
    obtain ⟨hg, hc⟩ := hinv
    have hK : 8 ≤ K m := by unfold K; omega
    have hKdef : K m = 8 + 2 * bitWidth (lcmP m m.size) := rfl
    have hKs : (pref.length + 1) * K m = pref.length * K m + K m := by rw [Nat.add_mul, Nat.one_mul]
    have hKn : (pref.length + 1) * K m ≤ r.size * K m := Nat.mul_le_mul_right _ (by omega)
    have hLi : lcmP m (pref.length + 1) ≤ lcmP m m.size := lcmP_le m hm (by omega) (by omega)
    have st := step hg.2 (n := r.size) (by omega) (by omega) hm (A := r1) (B := m1) (C := r0) (D := m0)
      (Or.inr ⟨by simp [r1, get, hcn], by simp [m1, get, hcn], rfl, rfl⟩) (by simp at hsw; omega)
    obtain ⟨hD, hB, hBL, hDL, _, hgen⟩ := st
    obtain ⟨hs1, -, -, hs4, hs5⟩ := hspec
    have hres := hgen (fun h => hndv (decide_eq_true h)) gr.1 gr.2 hs1 hs4
    have hgc := gcdCost_le m0.toNat (m1 % m0).toNat
    have hb1 := bitWidth_mono (show m0.toNat ≤ lcmP m m.size by omega)
    have hb2 := bitWidth_mono (show (m1 % m0).toNat ≤ lcmP m m.size by
      have := Int.emod_lt_of_pos m1 hD; have := Int.emod_nonneg m1 (by omega : m0 ≠ 0); omega)
    have hno := hres.1 (of_decide_eq_true hne)
    simp
    refine ⟨hno, ?_⟩
    simp only [range_length, n0, size, Int.sub_zero, Int.toNat_natCast]
    omega
  case vc7.step.isTrue.isFalse.post.success.isFalse.isTrue =>
    rename_i s0 h0 n0 pref cur suff hr b bs r0 m0 s hinv r1 m1 jp hsw hndv gr g im u1 hne x r0' m0' hneg r0'' s' hspec
    have hcur := range_cursor hr
    have hlen := range_prefix_length hr
    simp only [n0, size] at hcur hlen
    have hcn : cur.toNat = pref.length := by omega
    simp at hinv
    obtain ⟨hg, hc⟩ := hinv
    have hK : 8 ≤ K m := by unfold K; omega
    have hKdef : K m = 8 + 2 * bitWidth (lcmP m m.size) := rfl
    have hKs : (pref.length + 1) * K m = pref.length * K m + K m := by rw [Nat.add_mul, Nat.one_mul]
    have hKn : (pref.length + 1) * K m ≤ r.size * K m := Nat.mul_le_mul_right _ (by omega)
    have hLi : lcmP m (pref.length + 1) ≤ lcmP m m.size := lcmP_le m hm (by omega) (by omega)
    have st := step hg.2 (n := r.size) (by omega) (by omega) hm (A := r1) (B := m1) (C := r0) (D := m0)
      (Or.inr ⟨by simp [r1, get, hcn], by simp [m1, get, hcn], rfl, rfl⟩) (by simp at hsw; omega)
    obtain ⟨hD, hB, hBL, hDL, _, hgen⟩ := st
    obtain ⟨hs1, -, -, hs4, hs5⟩ := hspec
    have hres := hgen (fun h => hndv (decide_eq_true h)) gr.1 gr.2 hs1 hs4
    have hgc := gcdCost_le m0.toNat (m1 % m0).toNat
    have hb1 := bitWidth_mono (show m0.toNat ≤ lcmP m m.size by omega)
    have hb2 := bitWidth_mono (show (m1 % m0).toNat ≤ lcmP m m.size by
      have := Int.emod_lt_of_pos m1 hD; have := Int.emod_nonneg m1 (by omega : m0 ≠ 0); omega)
    have hgood := hres.2 (by by_contra h; exact hne (decide_eq_true h))
    simp
    refine ⟨?_, by omega⟩
    have hn := of_decide_eq_true hneg
    simp only [r0'', r0', m0', x, u1, g, im, div, mod] at hn ⊢
    dsimp only at hgood
    rw [if_pos hn] at hgood
    exact hgood
  case vc8.step.isTrue.isFalse.post.success.isFalse.isFalse =>
    rename_i s0 h0 n0 pref cur suff hr b bs r0 m0 s hinv r1 m1 jp hsw hndv gr g im u1 hne x r0' m0' hneg s' hspec
    have hcur := range_cursor hr
    have hlen := range_prefix_length hr
    simp only [n0, size] at hcur hlen
    have hcn : cur.toNat = pref.length := by omega
    simp at hinv
    obtain ⟨hg, hc⟩ := hinv
    have hK : 8 ≤ K m := by unfold K; omega
    have hKdef : K m = 8 + 2 * bitWidth (lcmP m m.size) := rfl
    have hKs : (pref.length + 1) * K m = pref.length * K m + K m := by rw [Nat.add_mul, Nat.one_mul]
    have hKn : (pref.length + 1) * K m ≤ r.size * K m := Nat.mul_le_mul_right _ (by omega)
    have hLi : lcmP m (pref.length + 1) ≤ lcmP m m.size := lcmP_le m hm (by omega) (by omega)
    have st := step hg.2 (n := r.size) (by omega) (by omega) hm (A := r1) (B := m1) (C := r0) (D := m0)
      (Or.inr ⟨by simp [r1, get, hcn], by simp [m1, get, hcn], rfl, rfl⟩) (by simp at hsw; omega)
    obtain ⟨hD, hB, hBL, hDL, _, hgen⟩ := st
    obtain ⟨hs1, -, -, hs4, hs5⟩ := hspec
    have hres := hgen (fun h => hndv (decide_eq_true h)) gr.1 gr.2 hs1 hs4
    have hgc := gcdCost_le m0.toNat (m1 % m0).toNat
    have hb1 := bitWidth_mono (show m0.toNat ≤ lcmP m m.size by omega)
    have hb2 := bitWidth_mono (show (m1 % m0).toNat ≤ lcmP m m.size by
      have := Int.emod_lt_of_pos m1 hD; have := Int.emod_nonneg m1 (by omega : m0 ≠ 0); omega)
    have hgood := hres.2 (by by_contra h; exact hne (decide_eq_true h))
    simp
    refine ⟨?_, by omega⟩
    have hn : ¬ _ := fun h => hneg (decide_eq_true h)
    simp only [r0', m0', x, u1, g, im, div, mod] at hn ⊢
    dsimp only at hgood
    rw [if_neg hn] at hgood
    exact hgood
  case vc9.step.isFalse.isTrue.isTrue =>
    rename_i s0 h0 n0 pref cur suff hr b bs r0 m0 s hinv r1 m1 jp hsw hdv hne
    have hcur := range_cursor hr
    have hlen := range_prefix_length hr
    simp only [n0, size] at hcur hlen
    have hcn : cur.toNat = pref.length := by omega
    simp at hinv
    obtain ⟨hg, hc⟩ := hinv
    have hK : 8 ≤ K m := by unfold K; omega
    have hKdef : K m = 8 + 2 * bitWidth (lcmP m m.size) := rfl
    have hKs : (pref.length + 1) * K m = pref.length * K m + K m := by rw [Nat.add_mul, Nat.one_mul]
    have hKn : (pref.length + 1) * K m ≤ r.size * K m := Nat.mul_le_mul_right _ (by omega)
    have hLi : lcmP m (pref.length + 1) ≤ lcmP m m.size := lcmP_le m hm (by omega) (by omega)
    have st := step hg.2 (n := r.size) (by omega) (by omega) hm (A := r0) (B := m0) (C := r1) (D := m1)
      (Or.inl ⟨rfl, rfl, by simp [r1, get, hcn], by simp [m1, get, hcn]⟩) (by simp at hsw; omega)
    obtain ⟨hD, hB, hBL, hDL, hdvd, _⟩ := st
    have hno := (hdvd (of_decide_eq_true hdv)).1 (of_decide_eq_true hne)
    simp
    refine ⟨hno, ?_⟩
    simp only [range_length, n0, size, Int.sub_zero, Int.toNat_natCast]
    omega
  case vc10.step.isFalse.isTrue.isFalse =>
    rename_i s0 h0 n0 pref cur suff hr b bs r0 m0 s hinv r1 m1 jp hsw hdv hne
    have hcur := range_cursor hr
    have hlen := range_prefix_length hr
    simp only [n0, size] at hcur hlen
    have hcn : cur.toNat = pref.length := by omega
    simp at hinv
    obtain ⟨hg, hc⟩ := hinv
    have hK : 8 ≤ K m := by unfold K; omega
    have hKdef : K m = 8 + 2 * bitWidth (lcmP m m.size) := rfl
    have hKs : (pref.length + 1) * K m = pref.length * K m + K m := by rw [Nat.add_mul, Nat.one_mul]
    have hKn : (pref.length + 1) * K m ≤ r.size * K m := Nat.mul_le_mul_right _ (by omega)
    have hLi : lcmP m (pref.length + 1) ≤ lcmP m m.size := lcmP_le m hm (by omega) (by omega)
    have st := step hg.2 (n := r.size) (by omega) (by omega) hm (A := r0) (B := m0) (C := r1) (D := m1)
      (Or.inl ⟨rfl, rfl, by simp [r1, get, hcn], by simp [m1, get, hcn]⟩) (by simp at hsw; omega)
    obtain ⟨hD, hB, hBL, hDL, hdvd, _⟩ := st
    have hgood := (hdvd (of_decide_eq_true hdv)).2 (by by_contra h; exact hne (decide_eq_true h))
    simp
    exact ⟨hgood, by omega⟩
  case vc11.hb =>
    rename_i s0 h0 n0 pref cur suff hr b bs r0 m0 s hinv r1 m1 jp hsw hndv
    have hcur := range_cursor hr
    have hlen := range_prefix_length hr
    simp only [n0, size] at hcur hlen
    have hcn : cur.toNat = pref.length := by omega
    simp at hinv
    obtain ⟨hg, hc⟩ := hinv
    have hK : 8 ≤ K m := by unfold K; omega
    have hKdef : K m = 8 + 2 * bitWidth (lcmP m m.size) := rfl
    have hKs : (pref.length + 1) * K m = pref.length * K m + K m := by rw [Nat.add_mul, Nat.one_mul]
    have hKn : (pref.length + 1) * K m ≤ r.size * K m := Nat.mul_le_mul_right _ (by omega)
    have hLi : lcmP m (pref.length + 1) ≤ lcmP m m.size := lcmP_le m hm (by omega) (by omega)
    have st := step hg.2 (n := r.size) (by omega) (by omega) hm (A := r0) (B := m0) (C := r1) (D := m1)
      (Or.inl ⟨rfl, rfl, by simp [r1, get, hcn], by simp [m1, get, hcn]⟩) (by simp at hsw; omega)
    exact st.1
  case vc12.hb' =>
    rename_i s0 h0 n0 pref cur suff hr b bs r0 m0 s hinv r1 m1 jp hsw hndv
    have hcur := range_cursor hr
    have hlen := range_prefix_length hr
    simp only [n0, size] at hcur hlen
    have hcn : cur.toNat = pref.length := by omega
    simp at hinv
    obtain ⟨hg, hc⟩ := hinv
    have hK : 8 ≤ K m := by unfold K; omega
    have hKdef : K m = 8 + 2 * bitWidth (lcmP m m.size) := rfl
    have hKs : (pref.length + 1) * K m = pref.length * K m + K m := by rw [Nat.add_mul, Nat.one_mul]
    have hKn : (pref.length + 1) * K m ≤ r.size * K m := Nat.mul_le_mul_right _ (by omega)
    have hLi : lcmP m (pref.length + 1) ≤ lcmP m m.size := lcmP_le m hm (by omega) (by omega)
    have st := step hg.2 (n := r.size) (by omega) (by omega) hm (A := r0) (B := m0) (C := r1) (D := m1)
      (Or.inl ⟨rfl, rfl, by simp [r1, get, hcn], by simp [m1, get, hcn]⟩) (by simp at hsw; omega)
    have := st.2.2.2.1
    omega
  case vc13.step.isFalse.isFalse.post.success.isTrue =>
    rename_i s0 h0 n0 pref cur suff hr b bs r0 m0 s hinv r1 m1 jp hsw hndv gr g im u1 hne s' hspec
    have hcur := range_cursor hr
    have hlen := range_prefix_length hr
    simp only [n0, size] at hcur hlen
    have hcn : cur.toNat = pref.length := by omega
    simp at hinv
    obtain ⟨hg, hc⟩ := hinv
    have hK : 8 ≤ K m := by unfold K; omega
    have hKdef : K m = 8 + 2 * bitWidth (lcmP m m.size) := rfl
    have hKs : (pref.length + 1) * K m = pref.length * K m + K m := by rw [Nat.add_mul, Nat.one_mul]
    have hKn : (pref.length + 1) * K m ≤ r.size * K m := Nat.mul_le_mul_right _ (by omega)
    have hLi : lcmP m (pref.length + 1) ≤ lcmP m m.size := lcmP_le m hm (by omega) (by omega)
    have st := step hg.2 (n := r.size) (by omega) (by omega) hm (A := r0) (B := m0) (C := r1) (D := m1)
      (Or.inl ⟨rfl, rfl, by simp [r1, get, hcn], by simp [m1, get, hcn]⟩) (by simp at hsw; omega)
    obtain ⟨hD, hB, hBL, hDL, _, hgen⟩ := st
    obtain ⟨hs1, -, -, hs4, hs5⟩ := hspec
    have hres := hgen (fun h => hndv (decide_eq_true h)) gr.1 gr.2 hs1 hs4
    have hgc := gcdCost_le m1.toNat (m0 % m1).toNat
    have hb1 := bitWidth_mono (show m1.toNat ≤ lcmP m m.size by omega)
    have hb2 := bitWidth_mono (show (m0 % m1).toNat ≤ lcmP m m.size by
      have := Int.emod_lt_of_pos m0 hD; have := Int.emod_nonneg m0 (by omega : m1 ≠ 0); omega)
    have hno := hres.1 (of_decide_eq_true hne)
    simp
    refine ⟨hno, ?_⟩
    simp only [range_length, n0, size, Int.sub_zero, Int.toNat_natCast]
    omega
  case vc14.step.isFalse.isFalse.post.success.isFalse.isTrue =>
    rename_i s0 h0 n0 pref cur suff hr b bs r0 m0 s hinv r1 m1 jp hsw hndv gr g im u1 hne x r0' m0' hneg r0'' s' hspec
    have hcur := range_cursor hr
    have hlen := range_prefix_length hr
    simp only [n0, size] at hcur hlen
    have hcn : cur.toNat = pref.length := by omega
    simp at hinv
    obtain ⟨hg, hc⟩ := hinv
    have hK : 8 ≤ K m := by unfold K; omega
    have hKdef : K m = 8 + 2 * bitWidth (lcmP m m.size) := rfl
    have hKs : (pref.length + 1) * K m = pref.length * K m + K m := by rw [Nat.add_mul, Nat.one_mul]
    have hKn : (pref.length + 1) * K m ≤ r.size * K m := Nat.mul_le_mul_right _ (by omega)
    have hLi : lcmP m (pref.length + 1) ≤ lcmP m m.size := lcmP_le m hm (by omega) (by omega)
    have st := step hg.2 (n := r.size) (by omega) (by omega) hm (A := r0) (B := m0) (C := r1) (D := m1)
      (Or.inl ⟨rfl, rfl, by simp [r1, get, hcn], by simp [m1, get, hcn]⟩) (by simp at hsw; omega)
    obtain ⟨hD, hB, hBL, hDL, _, hgen⟩ := st
    obtain ⟨hs1, -, -, hs4, hs5⟩ := hspec
    have hres := hgen (fun h => hndv (decide_eq_true h)) gr.1 gr.2 hs1 hs4
    have hgc := gcdCost_le m1.toNat (m0 % m1).toNat
    have hb1 := bitWidth_mono (show m1.toNat ≤ lcmP m m.size by omega)
    have hb2 := bitWidth_mono (show (m0 % m1).toNat ≤ lcmP m m.size by
      have := Int.emod_lt_of_pos m0 hD; have := Int.emod_nonneg m0 (by omega : m1 ≠ 0); omega)
    have hgood := hres.2 (by by_contra h; exact hne (decide_eq_true h))
    simp
    refine ⟨?_, by omega⟩
    have hn := of_decide_eq_true hneg
    simp only [r0'', r0', m0', x, u1, g, im, div, mod] at hn ⊢
    dsimp only at hgood
    rw [if_pos hn] at hgood
    exact hgood
  case vc15.step.isFalse.isFalse.post.success.isFalse.isFalse =>
    rename_i s0 h0 n0 pref cur suff hr b bs r0 m0 s hinv r1 m1 jp hsw hndv gr g im u1 hne x r0' m0' hneg s' hspec
    have hcur := range_cursor hr
    have hlen := range_prefix_length hr
    simp only [n0, size] at hcur hlen
    have hcn : cur.toNat = pref.length := by omega
    simp at hinv
    obtain ⟨hg, hc⟩ := hinv
    have hK : 8 ≤ K m := by unfold K; omega
    have hKdef : K m = 8 + 2 * bitWidth (lcmP m m.size) := rfl
    have hKs : (pref.length + 1) * K m = pref.length * K m + K m := by rw [Nat.add_mul, Nat.one_mul]
    have hKn : (pref.length + 1) * K m ≤ r.size * K m := Nat.mul_le_mul_right _ (by omega)
    have hLi : lcmP m (pref.length + 1) ≤ lcmP m m.size := lcmP_le m hm (by omega) (by omega)
    have st := step hg.2 (n := r.size) (by omega) (by omega) hm (A := r0) (B := m0) (C := r1) (D := m1)
      (Or.inl ⟨rfl, rfl, by simp [r1, get, hcn], by simp [m1, get, hcn]⟩) (by simp at hsw; omega)
    obtain ⟨hD, hB, hBL, hDL, _, hgen⟩ := st
    obtain ⟨hs1, -, -, hs4, hs5⟩ := hspec
    have hres := hgen (fun h => hndv (decide_eq_true h)) gr.1 gr.2 hs1 hs4
    have hgc := gcdCost_le m1.toNat (m0 % m1).toNat
    have hb1 := bitWidth_mono (show m1.toNat ≤ lcmP m m.size by omega)
    have hb2 := bitWidth_mono (show (m0 % m1).toNat ≤ lcmP m m.size by
      have := Int.emod_lt_of_pos m0 hD; have := Int.emod_nonneg m0 (by omega : m1 ≠ 0); omega)
    have hgood := hres.2 (by by_contra h; exact hne (decide_eq_true h))
    simp
    refine ⟨?_, by omega⟩
    have hn : ¬ _ := fun h => hneg (decide_eq_true h)
    simp only [r0', m0', x, u1, g, im, div, mod] at hn ⊢
    dsimp only at hgood
    rw [if_neg hn] at hgood
    exact hgood
  case vc16.pre =>
    simp
    exact ⟨good_init r m, by omega⟩
  case vc17.post.success.h_1 =>
    rename_i s0 h0 n0 rr ret bs r0 m0 a hx s hinv
    simp [range_length, n0, size] at hinv
    obtain ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, hc⟩ := hinv
    · simp [ret, h1] at hx
    · simp [ret, h1] at hx
      subst hx
      exact ⟨Or.inl ⟨rfl, h2⟩, hc⟩
  case vc18.post.success.h_2 =>
    rename_i s0 h0 n0 rr ret bs r0 m0 hx s hinv
    simp [range_length, n0, size] at hinv
    obtain ⟨⟨h1, hg⟩ | ⟨h1, h2⟩, hc⟩ := hinv
    · obtain ⟨e, l, u, hs⟩ := hg
      exact ⟨Or.inr ⟨e, l, u, hs⟩, hc⟩
    · simp [ret, h1] at hx
  all_goals simp

end Proofs.Cpp.Crt
