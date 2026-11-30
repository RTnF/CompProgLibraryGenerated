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

theorem om_one (M : Nat) [Fact M.Prime] (g : Int) (hg : (g : ZMod M) ≠ 0) (hpr : IsPRoot M g.toNat)
    (hg0 : 0 ≤ g) (hodd : M % 2 = 1) : om M g 1 = -1 := by
  have hgz : (g : ZMod M) = ((g.toNat : Nat) : ZMod M) := by rw [← Int.cast_natCast, Int.toNat_of_nonneg hg0]
  have h2 := (Fact.out : M.Prime).two_le
  have hsq : om M g 1 * om M g 1 = 1 := by
    unfold om; rw [← pow_add, show (M - 1) / 2 ^ 1 + (M - 1) / 2 ^ 1 = M - 1 by omega]
    exact ZMod.pow_card_sub_one_eq_one hg
  have hne : om M g 1 ≠ 1 := by
    intro h1
    unfold om at h1
    rw [hgz] at h1
    have hd := orderOf_dvd_of_pow_eq_one h1
    unfold IsPRoot at hpr; rw [hpr] at hd
    have := Nat.le_of_dvd (by omega) hd
    omega
  have : (om M g 1 - 1) * (om M g 1 + 1) = 0 := by ring_nf; rw [sq, hsq]; ring
  rcases mul_eq_zero.1 this with h | h
  · exact absurd (sub_eq_zero.1 h) hne
  · exact eq_neg_of_add_eq_zero_left h

/-- The values after a radix-2 stage at level `L` (blocks of `2p`, twiddle `d s` for block `s`). -/
def new2 {F : Type} [_root_.Field F] (O : ℕ → F) (p : ℕ) (d : ℕ → F) (j : ℕ) : F :=
  if j % (2 * p) < p then O (j / (2 * p) * (2 * p) + j % (2 * p)) + d (j / (2 * p)) * O (j / (2 * p) * (2 * p) + p + j % (2 * p))
  else O (j / (2 * p) * (2 * p) + (j % (2 * p) - p)) - d (j / (2 * p)) * O (j / (2 * p) * (2 * p) + j % (2 * p))

/-- A whole radix-2 stage: from level `L` to level `L + 1`. -/
theorem stage2 (M : Nat) [Fact M.Prime] (g : Int) (hg : (g : ZMod M) ≠ 0) (R L p : Nat) (hR : 2 ^ R ∣ M - 1)
    (hL : L + 1 ≤ R) (hm1 : om M g 1 = -1) (hp : 0 < p) (O A : ℕ → ZMod M) (P : ZMod M → ZMod M)
    (hO : ∀ s, s < 2 ^ L → Holds O (s * (2 * p)) (2 * p) (om M g L ^ rev L s) P)
    (hA : ∀ j, j < 2 ^ L * (2 * p) → A j = new2 O p (fun s => om M g (L + 1) ^ rev L s) j) :
    ∀ s, s < 2 ^ (L + 1) → Holds A (s * p) p (om M g (L + 1) ^ rev (L + 1) s) P := by
  intro s hs
  have hd : ∀ t, om M g (L + 1) ^ rev L t * om M g (L + 1) ^ rev L t = om M g L ^ rev L t := by
    intro t; rw [← mul_pow, om_sq M g L R hR hL]
  have hneg : om M g (L + 1) ^ 2 ^ L = -1 := by
    rw [om_pow M g (L + 1) L R hR hL (by omega), show L + 1 - L = 1 by omega, hm1]
  obtain ⟨t, rfl | rfl⟩ : ∃ t, s = 2 * t ∨ s = 2 * t + 1 := ⟨s / 2, by omega⟩
  all_goals
    have ht : t < 2 ^ L := by rw [pow_succ] at hs; omega
    have hpos : ∀ i, i < p → t * (2 * p) + i < 2 ^ L * (2 * p) := fun i hi => by
      have : (t + 1) * (2 * p) ≤ 2 ^ L * (2 * p) := Nat.mul_le_mul_right _ (by omega)
      nlinarith
    have hpos2 : ∀ i, i < p → t * (2 * p) + p + i < 2 ^ L * (2 * p) := fun i hi => by
      have : (t + 1) * (2 * p) ≤ 2 ^ L * (2 * p) := Nat.mul_le_mul_right _ (by omega)
      nlinarith
    have hdiv1 : ∀ i, i < p → (t * (2 * p) + i) / (2 * p) = t ∧ (t * (2 * p) + i) % (2 * p) = i := fun i hi =>
      ⟨by rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega)]; simp,
       by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]⟩
    have hdiv2 : ∀ i, i < p → (t * (2 * p) + p + i) / (2 * p) = t ∧ (t * (2 * p) + p + i) % (2 * p) = p + i :=
      fun i hi => ⟨by rw [show t * (2 * p) + p + i = (p + i) + t * (2 * p) by ring, Nat.add_mul_div_right _ _ (by omega),
        Nat.div_eq_of_lt (by omega)]; simp,
       by rw [show t * (2 * p) + p + i = (p + i) + t * (2 * p) by ring, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt (by omega)]⟩
    have hst := step2 (a := O) (a' := A) (base := t * (2 * p)) (q := p) (hd t)
      (by rw [show p + p = 2 * p by ring]; exact hO t ht)
      (fun i hi => by
        rw [hA _ (hpos i hi), new2, (hdiv1 i hi).1, (hdiv1 i hi).2, if_pos hi])
      (fun i hi => by
        rw [hA _ (hpos2 i hi), new2, (hdiv2 i hi).1, (hdiv2 i hi).2, if_neg (by omega),
          show p + i - p = i by omega, show t * (2 * p) + (p + i) = t * (2 * p) + p + i by ring])
  · rw [show 2 * t * p = t * (2 * p) by ring, rev_two_mul]; exact hst.1
  · rw [show (2 * t + 1) * p = t * (2 * p) + p by ring, rev_two_mul_add_one, pow_add, hneg, neg_one_mul]
    exact hst.2

/-- The values after a radix-4 stage (blocks of `4p`, twiddle `d s`, `im` a square root of `-1`). -/
def new4 {F : Type} [_root_.Field F] (O : ℕ → F) (p : ℕ) (d : ℕ → F) (im : F) (j : ℕ) : F :=
  let b := j / (4 * p) * (4 * p)
  let i := j % (4 * p) % p
  let e := d (j / (4 * p))
  let a0 := O (b + i)
  let a1 := O (b + p + i)
  let a2 := O (b + 2 * p + i)
  let a3 := O (b + 3 * p + i)
  if j % (4 * p) / p = 0 then a0 + e ^ 2 * a2 + e * a1 + e ^ 3 * a3
  else if j % (4 * p) / p = 1 then a0 + e ^ 2 * a2 - (e * a1 + e ^ 3 * a3)
  else if j % (4 * p) / p = 2 then a0 - e ^ 2 * a2 + (e * a1 - e ^ 3 * a3) * im
  else a0 - e ^ 2 * a2 - (e * a1 - e ^ 3 * a3) * im

theorem rev_four (L t k : Nat) (hk : k < 4) : rev (L + 2) (4 * t + k) = rev L t + (k % 2) * 2 ^ (L + 1) + (k / 2) * 2 ^ L := by
  show (4 * t + k) % 2 * 2 ^ (L + 1) + ((4 * t + k) / 2 % 2 * 2 ^ L + rev L ((4 * t + k) / 2 / 2)) = _
  rw [show (4 * t + k) % 2 = k % 2 by omega, show (4 * t + k) / 2 % 2 = k / 2 by omega,
    show (4 * t + k) / 2 / 2 = t by omega]
  ring

/-- A whole radix-4 stage: from level `L` to level `L + 2`. -/
theorem stage4 (M : Nat) [Fact M.Prime] (g : Int) (hg : (g : ZMod M) ≠ 0) (R L p : Nat) (hR : 2 ^ R ∣ M - 1)
    (hL : L + 2 ≤ R) (hm1 : om M g 1 = -1) (hp : 0 < p) (O A : ℕ → ZMod M) (P : ZMod M → ZMod M)
    (hO : ∀ s, s < 2 ^ L → Holds O (s * (4 * p)) (4 * p) (om M g L ^ rev L s) P)
    (hA : ∀ j, j < 2 ^ L * (4 * p) → A j = new4 O p (fun s => om M g (L + 2) ^ rev L s) (om M g 2) j) :
    ∀ s, s < 2 ^ (L + 2) → Holds A (s * p) p (om M g (L + 2) ^ rev (L + 2) s) P := by
  intro s hs
  have him : om M g 2 * om M g 2 = -1 := by rw [om_sq M g 1 R hR (by omega), hm1]
  have hr4 : ∀ t, (om M g (L + 2) ^ rev L t) ^ 4 = om M g L ^ rev L t := by
    intro t
    rw [← pow_mul, mul_comm, pow_mul, show (4 : Nat) = 2 ^ 2 by norm_num,
      om_pow M g (L + 2) 2 R hR hL (by omega), show L + 2 - 2 = L by omega]
  have hneg : om M g (L + 2) ^ 2 ^ (L + 1) = -1 := by
    rw [om_pow M g (L + 2) (L + 1) R hR hL (by omega), show L + 2 - (L + 1) = 1 by omega, hm1]
  have him2 : om M g (L + 2) ^ 2 ^ L = om M g 2 := by
    rw [om_pow M g (L + 2) L R hR hL (by omega), show L + 2 - L = 2 by omega]
  obtain ⟨t, k, hk, rfl⟩ : ∃ t k, k < 4 ∧ s = 4 * t + k := ⟨s / 4, s % 4, by omega, by omega⟩
  have ht : t < 2 ^ L := by
    have : 2 ^ (L + 2) = 4 * 2 ^ L := by rw [pow_add]; ring
    omega
  have hb : ∀ q i, q < 4 → i < p → t * (4 * p) + q * p + i < 2 ^ L * (4 * p) := fun q i hq hi => by
    have : (t + 1) * (4 * p) ≤ 2 ^ L * (4 * p) := Nat.mul_le_mul_right _ (by omega)
    have : q * p + i < 4 * p := by nlinarith
    nlinarith
  have hdm : ∀ q i, q < 4 → i < p → (t * (4 * p) + q * p + i) / (4 * p) = t ∧
      (t * (4 * p) + q * p + i) % (4 * p) % p = i ∧ (t * (4 * p) + q * p + i) % (4 * p) / p = q := by
    intro q i hq hi
    have hlt : q * p + i < 4 * p := by nlinarith
    have e : t * (4 * p) + q * p + i = (q * p + i) + t * (4 * p) := by ring
    refine ⟨?_, ?_, ?_⟩
    · rw [e, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hlt]; simp
    · rw [e, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt, Nat.add_comm, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt hi]
    · rw [e, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt, Nat.add_comm, Nat.add_mul_div_right _ _ hp,
        Nat.div_eq_of_lt hi, Nat.zero_add]
  have hval : ∀ q i, q < 4 → i < p → A (t * (4 * p) + q * p + i) =
      new4 O p (fun s => om M g (L + 2) ^ rev L s) (om M g 2) (t * (4 * p) + q * p + i) :=
    fun q i hq hi => hA _ (hb q i hq hi)
  have hst := step4 (a := O) (a' := A) (base := t * (4 * p)) (q := p) (hr4 t) him (hO t ht)
    (fun i hi => by
      have := hval 0 i (by norm_num) hi; rw [Nat.zero_mul, Nat.add_zero] at this
      rw [this, new4]; have hd := hdm 0 i (by norm_num) hi; rw [Nat.zero_mul, Nat.add_zero] at hd
      simp only [hd.1, hd.2.1, hd.2.2]; simp; try ring_nf)
    (fun i hi => by
      have := hval 1 i (by norm_num) hi; rw [Nat.one_mul] at this
      rw [this, new4]; have hd := hdm 1 i (by norm_num) hi; rw [Nat.one_mul] at hd
      simp only [hd.1, hd.2.1, hd.2.2]; simp; try ring_nf)
    (fun i hi => by
      rw [hval 2 i (by norm_num) hi, new4]; have hd := hdm 2 i (by norm_num) hi
      simp only [hd.1, hd.2.1, hd.2.2]; simp; try ring_nf)
    (fun i hi => by
      rw [hval 3 i (by norm_num) hi, new4]; have hd := hdm 3 i (by norm_num) hi
      simp only [hd.1, hd.2.1, hd.2.2]; simp; try ring_nf)
  rw [rev_four L t k hk]
  interval_cases k
  · rw [show (4 * t + 0) * p = t * (4 * p) by ring, show rev L t + 0 % 2 * 2 ^ (L + 1) + 0 / 2 * 2 ^ L = rev L t by simp]
    exact hst.1
  · rw [show (4 * t + 1) * p = t * (4 * p) + p by ring,
      show rev L t + 1 % 2 * 2 ^ (L + 1) + 1 / 2 * 2 ^ L = rev L t + 2 ^ (L + 1) by simp, pow_add, hneg, mul_neg_one]
    exact hst.2.1
  · rw [show (4 * t + 2) * p = t * (4 * p) + 2 * p by ring,
      show rev L t + 2 % 2 * 2 ^ (L + 1) + 2 / 2 * 2 ^ L = rev L t + 2 ^ L by simp, pow_add, him2]
    exact hst.2.2.1
  · rw [show (4 * t + 3) * p = t * (4 * p) + 3 * p by ring,
      show rev L t + 3 % 2 * 2 ^ (L + 1) + 3 / 2 * 2 ^ L = rev L t + 2 ^ (L + 1) + 2 ^ L by simp,
      pow_add, pow_add, hneg, him2]
    have := hst.2.2.2
    rwa [show -(om M g (L + 2) ^ rev L t * om M g 2) = om M g (L + 2) ^ rev L t * -1 * om M g 2 by ring] at this

theorem u64_mul (a b : UInt64) (h : a.toNat * b.toNat < 2 ^ 64) : (a * b).toNat = a.toNat * b.toNat := by
  rw [UInt64.toNat_mul, Nat.mod_eq_of_lt h]

theorem u64_add (a b : UInt64) (h : a.toNat + b.toNat < 2 ^ 64) : (a + b).toNat = a.toNat + b.toNat := by
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt h]

theorem u64_sub (a b : UInt64) (h : b.toNat ≤ a.toNat) : (a - b).toNat = a.toNat - b.toNat :=
  UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr h)

/-- The lazy reductions of the radix-4 butterfly: words below `m < 2^31`, sums of up to four products below
`2^64`; each stored value is the residue of the corresponding field expression. -/
theorem lazy4 (x0 x1 x2 x3 r r2 r3 im : cp.ModInt m) (h0 : V x0) (h1 : V x1) (h2 : V x2) (h3 : V x3)
    (hr : V r) (hr2 : V r2) (hr3 : V r3) (him : V im) (hM : m.toNat < 2 ^ 31) :
    let mod2 : UInt64 := 1 * m.toUInt64 * m.toUInt64
    let a0 : UInt64 := 1 * x0.x.toUInt64
    let a1 : UInt64 := 1 * x1.x.toUInt64 * r.x.toUInt64
    let a2 : UInt64 := 1 * x2.x.toUInt64 * r2.x.toUInt64
    let a3 : UInt64 := 1 * x3.x.toUInt64 * r3.x.toUInt64
    let t : cp.ModInt m := (((a1 + mod2 - a3).toNat : Nat) : cp.ModInt m)
    let b : UInt64 := 1 * t.x.toUInt64 * im.x.toUInt64
    let na2 : UInt64 := mod2 - a2
    (V (((a0 + a2 + a1 + a3).toNat : Nat) : cp.ModInt m) ∧
      z (((a0 + a2 + a1 + a3).toNat : Nat) : cp.ModInt m) = z x0 + z r2 * z x2 + z r * z x1 + z r3 * z x3) ∧
    (V (((a0 + a2 + (2 * mod2 - (a1 + a3))).toNat : Nat) : cp.ModInt m) ∧
      z (((a0 + a2 + (2 * mod2 - (a1 + a3))).toNat : Nat) : cp.ModInt m) =
        z x0 + z r2 * z x2 - (z r * z x1 + z r3 * z x3)) ∧
    (V (((a0 + na2 + b).toNat : Nat) : cp.ModInt m) ∧
      z (((a0 + na2 + b).toNat : Nat) : cp.ModInt m) = z x0 - z r2 * z x2 + (z r * z x1 - z r3 * z x3) * z im) ∧
    (V (((a0 + na2 + (mod2 - b)).toNat : Nat) : cp.ModInt m) ∧
      z (((a0 + na2 + (mod2 - b)).toNat : Nat) : cp.ModInt m) =
        z x0 - z r2 * z x2 - (z r * z x1 - z r3 * z x3) * z im) := by
  intro mod2 a0 a1 a2 a3 t b na2
  unfold V at *
  have hw : ∀ w : UInt32, w.toUInt64.toNat = w.toNat := fun w => UInt32.toNat_toUInt64 w
  have hMM : m.toNat * m.toNat < 2 ^ 62 := by
    calc m.toNat * m.toNat < 2 ^ 31 * 2 ^ 31 := Nat.mul_lt_mul'' hM hM
      _ = 2 ^ 62 := by norm_num
  have hprod : ∀ u v : Nat, u < m.toNat → v < m.toNat → u * v < m.toNat * m.toNat := fun u v hu hv => Nat.mul_lt_mul'' hu hv
  have emod2 : mod2.toNat = m.toNat * m.toNat := by
    show (1 * m.toUInt64 * m.toUInt64).toNat = _
    rw [u64_mul _ _ (by rw [u64_mul _ _ (by simp [hw]; omega)]; simp [hw]; omega), u64_mul _ _ (by simp [hw]; omega)]
    simp [hw]
  have ea0 : a0.toNat = x0.x.toNat := by show (1 * x0.x.toUInt64).toNat = _; rw [u64_mul _ _ (by simp [hw]; omega)]; simp [hw]
  have emul : ∀ u v : cp.ModInt m, u.x.toNat < m.toNat → v.x.toNat < m.toNat →
      (1 * u.x.toUInt64 * v.x.toUInt64).toNat = u.x.toNat * v.x.toNat := by
    intro u v hu hv
    rw [u64_mul _ _ (by rw [u64_mul _ _ (by simp [hw]; omega)]; simp [hw]; have := hprod _ _ hu hv; omega),
      u64_mul _ _ (by simp [hw]; omega)]
    simp [hw]
  have ea1 : a1.toNat = x1.x.toNat * r.x.toNat := emul x1 r h1 hr
  have ea2 : a2.toNat = x2.x.toNat * r2.x.toNat := emul x2 r2 h2 hr2
  have ea3 : a3.toNat = x3.x.toNat * r3.x.toNat := emul x3 r3 h3 hr3
  have b1 := hprod _ _ h1 hr
  have b2 := hprod _ _ h2 hr2
  have b3 := hprod _ _ h3 hr3
  -- t
  have et : (a1 + mod2 - a3).toNat = x1.x.toNat * r.x.toNat + m.toNat * m.toNat - x3.x.toNat * r3.x.toNat := by
    rw [u64_sub _ _ (by rw [u64_add _ _ (by omega)]; omega), u64_add _ _ (by omega), ea1, emod2, ea3]
  obtain ⟨hVt, hzt⟩ := natCast_spec (m := m) ((a1 + mod2 - a3).toNat) (UInt64.toNat_lt _)
  have eb : b.toNat = t.x.toNat * im.x.toNat := emul t im hVt him
  have bb := hprod _ _ hVt him
  have ena2 : na2.toNat = m.toNat * m.toNat - x2.x.toNat * r2.x.toNat := by
    show (mod2 - a2).toNat = _; rw [u64_sub _ _ (by omega), emod2, ea2]
  have hna2 : na2.toNat ≤ m.toNat * m.toNat := by rw [ena2]; omega
  have hbM : b.toNat < m.toNat * m.toNat := by rw [eb]; exact bb
  have ha0 : a0.toNat < m.toNat := by rw [ea0]; exact h0
  have hzx : ∀ u : cp.ModInt m, z u = (u.x.toNat : ZMod m.toNat) := fun u => rfl
  have hMz : ((m.toNat : Nat) : ZMod m.toNat) = 0 := ZMod.natCast_self m.toNat
  have zt : z t = z r * z x1 - z r3 * z x3 := by
    rw [hzt, et, Nat.cast_sub (by omega)]; push_cast; rw [hMz, hzx, hzx, hzx, hzx]; ring
  have zb : ((b.toNat : Nat) : ZMod m.toNat) = (z r * z x1 - z r3 * z x3) * z im := by
    rw [eb]; push_cast; rw [← hzx, ← hzx, zt]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have e : (a0 + a2 + a1 + a3).toNat = x0.x.toNat + x2.x.toNat * r2.x.toNat + x1.x.toNat * r.x.toNat +
        x3.x.toNat * r3.x.toNat := by
      rw [u64_add _ _ (by rw [u64_add _ _ (by rw [u64_add _ _ (by omega)]; omega), u64_add _ _ (by omega)]; omega),
        u64_add _ _ (by rw [u64_add _ _ (by omega)]; omega), u64_add _ _ (by omega), ea0, ea1, ea2, ea3]
    obtain ⟨hV, hz⟩ := natCast_spec (m := m) _ (UInt64.toNat_lt (a0 + a2 + a1 + a3))
    refine ⟨hV, ?_⟩; rw [hz, e]; push_cast; simp only [hzx]; ring
  · have e2m : ((2 : UInt64) * mod2).toNat = 2 * (m.toNat * m.toNat) := by
      rw [u64_mul _ _ (by simp; omega), emod2]; simp
    have e : (a0 + a2 + (2 * mod2 - (a1 + a3))).toNat = x0.x.toNat + x2.x.toNat * r2.x.toNat +
        (2 * (m.toNat * m.toNat) - (x1.x.toNat * r.x.toNat + x3.x.toNat * r3.x.toNat)) := by
      rw [u64_add _ _ (by rw [u64_add _ _ (by omega), u64_sub _ _ (by rw [u64_add _ _ (by omega)]; omega),
          u64_add _ _ (by omega)]; omega),
        u64_add _ _ (by omega), u64_sub _ _ (by rw [u64_add _ _ (by omega)]; omega), u64_add _ _ (by omega),
        ea0, ea1, ea2, ea3, e2m]
    obtain ⟨hV, hz⟩ := natCast_spec (m := m) _ (UInt64.toNat_lt (a0 + a2 + (2 * mod2 - (a1 + a3))))
    refine ⟨hV, ?_⟩; rw [hz, e, Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; rw [hMz]
    simp only [hzx]; ring
  · have e : (a0 + na2 + b).toNat = x0.x.toNat + (m.toNat * m.toNat - x2.x.toNat * r2.x.toNat) + b.toNat := by
      rw [u64_add _ _ (by rw [u64_add _ _ (by omega)]; omega), u64_add _ _ (by omega)]
      rw [ea0, ena2]
    obtain ⟨hV, hz⟩ := natCast_spec (m := m) _ (UInt64.toNat_lt (a0 + na2 + b))
    refine ⟨hV, ?_⟩; rw [hz, e, Nat.cast_add, zb, Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; rw [hMz]
    simp only [hzx]; ring
  · have e : (a0 + na2 + (mod2 - b)).toNat = x0.x.toNat + (m.toNat * m.toNat - x2.x.toNat * r2.x.toNat) +
        (m.toNat * m.toNat - b.toNat) := by
      have hs : (mod2 - b).toNat = m.toNat * m.toNat - b.toNat := by rw [u64_sub _ _ (by omega), emod2]
      rw [u64_add _ _ (by rw [u64_add _ _ (by omega), hs]; omega), u64_add _ _ (by omega), hs, ea0, ena2]
    obtain ⟨hV, hz⟩ := natCast_spec (m := m) _ (UInt64.toNat_lt (a0 + na2 + (mod2 - b)))
    refine ⟨hV, ?_⟩
    rw [hz, e, Nat.cast_add, Nat.cast_sub (show b.toNat ≤ m.toNat * m.toNat by omega), zb, Nat.cast_add,
      Nat.cast_sub (by omega)]
    push_cast; rw [hMz]; simp only [hzx]; ring

theorem new4_at {F : Type} [_root_.Field F] (O : ℕ → F) (P : ℕ) (d : ℕ → F) (im : F) (c q i : ℕ) (hP : 0 < P)
    (hq : q < 4) (hi : i < P) :
    new4 O P d im (c * (4 * P) + q * P + i) =
      let a0 := O (c * (4 * P) + i)
      let a1 := O (c * (4 * P) + P + i)
      let a2 := O (c * (4 * P) + 2 * P + i)
      let a3 := O (c * (4 * P) + 3 * P + i)
      let e := d c
      if q = 0 then a0 + e ^ 2 * a2 + e * a1 + e ^ 3 * a3
      else if q = 1 then a0 + e ^ 2 * a2 - (e * a1 + e ^ 3 * a3)
      else if q = 2 then a0 - e ^ 2 * a2 + (e * a1 - e ^ 3 * a3) * im
      else a0 - e ^ 2 * a2 - (e * a1 - e ^ 3 * a3) * im := by
  have hlt : q * P + i < 4 * P := by nlinarith
  have e : c * (4 * P) + q * P + i = (q * P + i) + c * (4 * P) := by ring
  have h1 : (c * (4 * P) + q * P + i) / (4 * P) = c := by
    rw [e, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hlt]; simp
  have h2 : (c * (4 * P) + q * P + i) % (4 * P) % P = i := by
    rw [e, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt, Nat.add_comm, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt hi]
  have h3 : (c * (4 * P) + q * P + i) % (4 * P) / P = q := by
    rw [e, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt, Nat.add_comm, Nat.add_mul_div_right _ _ hP,
      Nat.div_eq_of_lt hi, Nat.zero_add]
  unfold new4
  simp only [h1, h2, h3]

theorem block_mem (B P i j : Nat) (hP0 : 0 < P) (h1 : B ≤ j) (h2 : j < B + 4 * P) (h3 : (j - B) % P = i) :
    j = B + i ∨ j = B + P + i ∨ j = B + 2 * P + i ∨ j = B + 3 * P + i := by
  have hq : (j - B) / P < 4 := by rw [Nat.div_lt_iff_lt_mul hP0]; omega
  have hd := Nat.div_add_mod (j - B) P
  rw [h3] at hd
  obtain ⟨q, hqd⟩ : ∃ q, q = (j - B) / P := ⟨_, rfl⟩
  rw [← hqd] at hd hq
  rcases (show q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 by omega) with rfl | rfl | rfl | rfl <;> omega

set_option maxHeartbeats 1000000 in
theorem butterfly_spec [hfp : Fact m.toNat.Prime] (a : Array (cp.ModInt m)) (h : Nat) (hm31 : m.toNat < 2 ^ 31)
    (hn : a.size = 2 ^ h) (hh : h ≤ countrZero 32 (m - 1).toNat) (hV : ∀ i, i < a.size → V a[i]!) (t : Nat) :
    ⦃fun k => ⌜k = t⌝⦄ cp.butterfly a
    ⦃⇓ r k => ⌜r.size = a.size ∧ (∀ i, i < a.size → V r[i]!) ∧
      ∃ g : Int, 1 ≤ g ∧ g < m.toNat ∧ IsPRoot m.toNat g.toNat ∧ (∀ h' : Nat, 2 ≤ h' → (h' : Int) < g → ¬ IsPRoot m.toNat h') ∧
        (∀ s, s < a.size → z r[s]! = peval (fun i => z a[i]!) a.size (om m.toNat g h ^ rev h s)) ∧
        k ≤ t + 3115 + 1500 * m.toNat + (4 * a.size + 4) * h⌝⦄ := by
  have hp : m.toNat.Prime := hfp.out
  have h2m : 2 ≤ m.toNat := hp.two_le
  obtain ⟨hR30, hRd, hme⟩ := cz_facts hm31 h2m
  have hmsig : Cpp.toSigned 32 m.toNat = (m.toNat : Int) := toSigned_small _ hm31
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
  case inv1 =>
    rename_i g _ _ _ _ _ bo _ _ k1 _ _ _ _
    exact ⇓⟨xs, st⟩ k => ⌜st.1.size = a.size ∧ (∀ i, i < a.size → V st.1[i]!) ∧ V st.2 ∧
      (xs.prefix.length < 2 ^ bo.2.toNat → z st.2 = om m.toNat g (bo.2.toNat + 1) ^ rev bo.2.toNat xs.prefix.length) ∧
      (∀ j, j < a.size → z st.1[j]! = if j < 2 * xs.prefix.length then
        new2 (fun j => z bo.1[j]!) 1 (fun s => om m.toNat g (bo.2.toNat + 1) ^ rev bo.2.toNat s) j else z bo.1[j]!) ∧
      k ≤ k1 + 1 + 3 * xs.prefix.length⌝
  case inv2 =>
    rename_i g _ _ _ _ _ bo _ _ _ _ _ _ _ pref _ _ _ _ _ _ k2 _ _
    exact ⇓⟨xs, arr⟩ k => ⌜arr.size = a.size ∧ (∀ i, i < a.size → V arr[i]!) ∧
      (∀ j, j < a.size → z arr[j]! = if j < 2 * pref.length ∨ (j < 2 * pref.length + 2 ∧ 1 ≤ xs.prefix.length) then
        new2 (fun j => z bo.1[j]!) 1 (fun s => om m.toNat g (bo.2.toNat + 1) ^ rev bo.2.toNat s) j else z bo.1[j]!) ∧
      k ≤ k2 + 1 + xs.prefix.length⌝
  case vc14.step.isFalse.isTrue.pre =>
    rename_i g _ hg info _ hinfo bo _ _ k1 hcont hlt h21 _
    obtain ⟨hs, hVb, _, _, _, _⟩ := hcont
    refine ⟨hs, hVb, one_spec.1, fun _ => by simp [rev_zero, one_spec.2], fun j hj => by simp +zetaDelta, by simp⟩
  case vc10.step.pre =>
    rename_i g _ _ _ _ _ bo _ _ _ _ _ _ _ pref _ _ _ mid _ _ k2 hmid _
    obtain ⟨hs, hVb, _, _, hval, _⟩ := hmid
    refine ⟨hs, hVb, fun j hj => ?_, by simp⟩
    rw [hval j hj]
    simp
  case vc9.step =>
    rename_i g _ hg info _ hinfo bo _ _ k1 hcont hlt h21 _ pref1 cur1 suff1 hsplit1 mid _ _ k2 hmid _ pref cur suff
      hsplit arr k hinv _ _ _ _
    simp +zetaDelta only [decide_eq_true_eq] at hlt h21 hinv hmid hsplit hsplit1 ⊢
    have hv := hval_eq a h hn (by omega)
    simp only [hv] at hlt h21 hsplit
    obtain ⟨hs, hVb, h0, hle, hH, hk1⟩ := hcont
    obtain ⟨hsm, hVm, hVr, hrot, hvalm, hkm⟩ := hmid
    obtain ⟨hsa, hVa, hvala, hka⟩ := hinv
    have hL1 : bo.2.toNat + 1 = h := by omega
    have hp1 : Cpp.shl 1 ((h : Int) - bo.2 - 1) = 1 := by unfold Cpp.shl; rw [show ((h : Int) - bo.2 - 1).toNat = 0 by omega]; rfl
    rw [hp1] at hsplit
    have hc0 := range_cursor hsplit
    have hpl0 := range_prefix_length hsplit
    have hpref : pref.length = 0 := by omega
    have hcur : cur = 0 := by omega
    have hc1 := range_cursor hsplit1
    have hpl1 := range_prefix_length hsplit1
    simp only [Cpp.shl, one_mul, sub_zero, Int.toNat_pow_of_nonneg] at hpl1
    have hcl : pref1.length < 2 ^ bo.2.toNat := by
      have : ((2 : Int) ^ bo.2.toNat).toNat = 2 ^ bo.2.toNat := by rw [Int.toNat_pow_of_nonneg (by norm_num)]; rfl
      omega
    have hoff : Cpp.shl cur1 ((h : Int) - bo.2) = ((2 * pref1.length : Nat) : Int) := by
      unfold Cpp.shl; rw [show ((h : Int) - bo.2).toNat = 1 by omega, hc1]; push_cast; ring
    subst hcur
    obtain rfl : pref = [] := List.length_eq_zero_iff.1 hpref
    simp only [hv, hp1, hoff, zero_add, List.length_append, List.length_singleton, List.length_nil]
    have hn2 : 2 * pref1.length + 1 < a.size := by
      rw [hn, ← hL1, pow_succ]; omega
    set c := pref1.length with hcdef
    have hg0 : get arr ((2 * c : Nat) : Int) = arr[2 * c]! := by rw [get_eq, Int.toNat_natCast]
    have hg1 : get arr ((2 * c : Nat) + 1 : Int) = arr[2 * c + 1]! := by
      rw [get_eq, show (((2 * c : Nat) : Int) + 1).toNat = 2 * c + 1 by omega]
    rw [hg0, hg1]
    have hO0 : z arr[2 * c]! = z bo.1[2 * c]! := by rw [hvala _ (by omega), if_neg (by omega)]
    have hO1 : z arr[2 * c + 1]! = z bo.1[2 * c + 1]! := by rw [hvala _ (by omega), if_neg (by omega)]
    have hzr := hrot hcl
    obtain ⟨hVm1, hzm1⟩ := mul_spec arr[2 * c + 1]! mid.2
    obtain ⟨hVp, hzp⟩ := add_spec arr[2 * c]! (arr[2 * c + 1]! * mid.2) (hVa _ (by omega)) hVm1
    obtain ⟨hVs, hzs⟩ := sub_spec arr[2 * c]! (arr[2 * c + 1]! * mid.2) (hVa _ (by omega)) hVm1
    have hsz1 : (((2 * c : Nat) : Int)).toNat < arr.size := by rw [Int.toNat_natCast, hsa]; omega
    have hsz2 : (((2 * c : Nat) : Int) + 1).toNat < (Cpp.set arr ((2 * c : Nat) : Int)
        (arr[2 * c]! + arr[2 * c + 1]! * mid.2)).size := by simp [hsa]; omega
    refine ⟨by simp [hsa], fun i hi => ?_, fun j hj => ?_, by omega⟩
    · rw [getElemBang_set _ _ _ _ hsz2, getElemBang_set _ _ _ _ hsz1]
      split
      · exact hVs
      · split
        · exact hVp
        · exact hVa i hi
    · rw [getElemBang_set _ _ _ _ hsz2, getElemBang_set _ _ _ _ hsz1]
      have hd2 : (2 * c) / 2 = c := by omega
      split
      · rename_i hj1
        have hj' : j = 2 * c + 1 := by omega
        subst hj'
        rw [if_pos (Or.inr ⟨by omega, le_refl _⟩), new2, hzs, hO0, hzm1, hO1, hzr]
        simp only [show (2 * c + 1) % (2 * 1) = 1 by omega, show (2 * c + 1) / (2 * 1) = c by omega]
        simp
        ring
      · split
        · rename_i hj1 hj2
          have hj' : j = 2 * c := by omega
          subst hj'
          rw [if_pos (Or.inr ⟨by omega, le_refl _⟩), new2, hzp, hO0, hzm1, hO1, hzr]
          simp only [show 2 * c % (2 * 1) = 0 by omega, show 2 * c / (2 * 1) = c by omega]
          simp
          ring
        · rename_i hj1 hj2
          rw [hvala j hj]
          by_cases hjc : j < 2 * c
          · rw [if_pos (Or.inl hjc), if_pos (Or.inl hjc)]
          · rw [if_neg (by omega), if_neg (by omega)]
  case vc11.step.post.success.isTrue =>
    rename_i rm _ hrm g _ hg info _ hinfo bo _ _ k1 hcont hlt h21 _ pref cur suff hsplit mid _ _ k2 hmid _ r hne k hpost _
    simp +zetaDelta only [decide_eq_true_eq] at hlt h21 hpost hmid hsplit hcont ⊢
    have hv := hval_eq a h hn (by omega)
    simp only [hv] at hlt h21 hsplit
    obtain ⟨hs, hVb, h0, hle, hH, hk1⟩ := hcont
    obtain ⟨hsm, hVm, hVr, hrot, hvalm, hkm⟩ := hmid
    obtain ⟨hsa, hVa, hvala, hka⟩ := hpost
    have hL1 : bo.2.toNat + 1 = h := by omega
    have hp1 : Cpp.shl 1 ((h : Int) - bo.2 - 1) = 1 := by
      unfold Cpp.shl; rw [show ((h : Int) - bo.2 - 1).toNat = 0 by omega]; rfl
    have hc1 := range_cursor hsplit
    have hpl1 := range_prefix_length hsplit
    have h2L : ((Cpp.shl 1 bo.2 - 0).toNat) = 2 ^ bo.2.toNat := by
      unfold Cpp.shl; rw [one_mul, sub_zero, Int.toNat_pow_of_nonneg (by norm_num)]; rfl
    rw [h2L] at hpl1
    simp only [hv, hp1] at hvala hka
    simp only [range_length, Int.toNat_one] at hvala hka
    try simp only [Int.toNat_one, List.length_append, List.length_singleton]
    obtain ⟨hg1, hg2, hpr, _⟩ := hg
    have hcn : cur + 1 ≠ Cpp.shl 1 bo.2 := by simpa using hne
    have hclt : pref.length + 1 < 2 ^ bo.2.toNat := by
      unfold Cpp.shl at hcn
      have : ((2 : Int) ^ bo.2.toNat) = ((2 ^ bo.2.toNat : Nat) : Int) := by push_cast; rfl
      omega
    obtain ⟨_, hk⟩ := rev_succ bo.2.toNat pref.length hclt
    have hctz := ctz_not cur (by omega) (by
      have : 2 ^ bo.2.toNat ≤ 2 ^ 30 := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega)
    rw [hctz, hc1] at *
    simp only [zero_add, Int.toNat_natCast] at *
    have hkR : tz1 pref.length < countrZero 32 (m - 1).toNat - 1 := by omega
    obtain ⟨hVq, hzq, _, _⟩ := hinfo.1.rate2 (tz1 pref.length) hkR
    have hgz : ((g : Int) : ZMod m.toNat) ≠ 0 := by
      have : ((g : Int) : ZMod m.toNat) = ((g.toNat : Nat) : ZMod m.toNat) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
      rw [this]; rw [hrm.1, hmsig] at hg2; exact zmod_ne_zero _ _ (by omega) (by omega)
    have h10 : (1 - 0 : Int).toNat = 1 := rfl
    rw [h10] at hvala hka
    rw [get_natCast]
    obtain ⟨hVmq, hzmq⟩ := mul_spec mid.2 info.rate2[tz1 pref.length]!
    refine ⟨hsa, hVa, hVmq, fun hc => ?_, fun j hj => ?_, by omega⟩
    · rw [hzmq, hrot (by omega), hzq]
      have := twiddle_succ m.toNat g hgz (countrZero 32 (m - 1).toNat) bo.2.toNat pref.length 1 hRd
        (by omega) hc
      rw [this]
    · rw [hvala j hj]
      by_cases hjc : j < 2 * (pref.length + 1)
      · rw [if_pos (by omega), if_pos hjc]
      · rw [if_neg (by omega), if_neg hjc]
  case vc12.step.post.success.isFalse =>
    rename_i rm _ hrm g _ hg info _ hinfo bo _ _ k1 hcont hlt h21 _ pref cur suff hsplit mid _ _ k2 hmid _ r hne k hpost
    simp +zetaDelta only [decide_eq_true_eq] at hlt h21 hpost hmid hsplit hcont ⊢
    have hv := hval_eq a h hn (by omega)
    simp only [hv] at hlt h21 hsplit
    obtain ⟨hs, hVb, h0, hle, hH, hk1⟩ := hcont
    obtain ⟨hsm, hVm, hVr, hrot, hvalm, hkm⟩ := hmid
    obtain ⟨hsa, hVa, hvala, hka⟩ := hpost
    have hL1 : bo.2.toNat + 1 = h := by omega
    have hp1 : Cpp.shl 1 ((h : Int) - bo.2 - 1) = 1 := by
      unfold Cpp.shl; rw [show ((h : Int) - bo.2 - 1).toNat = 0 by omega]; rfl
    have hc1 := range_cursor hsplit
    have hpl1 := range_prefix_length hsplit
    have h2L : ((Cpp.shl 1 bo.2 - 0).toNat) = 2 ^ bo.2.toNat := by
      unfold Cpp.shl; rw [one_mul, sub_zero, Int.toNat_pow_of_nonneg (by norm_num)]; rfl
    rw [h2L] at hpl1
    simp only [hv, hp1] at hvala hka
    simp only [range_length, Int.toNat_one] at hvala hka
    try simp only [Int.toNat_one, List.length_append, List.length_singleton]
    have h10 : (1 - 0 : Int).toNat = 1 := rfl
    rw [h10] at hvala hka
    have hcn : cur + 1 = Cpp.shl 1 bo.2 := by simpa using hne
    have hceq : pref.length + 1 = 2 ^ bo.2.toNat := by
      unfold Cpp.shl at hcn
      have : ((2 : Int) ^ bo.2.toNat) = ((2 ^ bo.2.toNat : Nat) : Int) := by push_cast; rfl
      omega
    refine ⟨hsa, hVa, hVr, fun hc => by omega, fun j hj => ?_, by omega⟩
    rw [hvala j hj]
    by_cases hjc : j < 2 * (pref.length + 1)
    · rw [if_pos (by omega), if_pos hjc]
    · rw [if_neg (by omega), if_neg hjc]
  case vc13.step.post.except => trivial
  case vc16.step.isFalse.isTrue.post.except => trivial
  case vc15.step.isFalse.isTrue.post.success =>
    rename_i rm _ hrm g _ hg info _ hinfo bo _ _ k1 hcont hlt h21 _ r _ _ k hpost
    simp +zetaDelta only [decide_eq_true_eq] at hlt h21 hpost hcont ⊢
    have hv := hval_eq a h hn (by omega)
    simp only [hv] at hlt h21
    obtain ⟨hs, hVb, h0, hle, hH, hk1⟩ := hcont
    obtain ⟨hsa, hVa, hVr, _, hvala, hka⟩ := hpost
    have hL1 : bo.2.toNat + 1 = h := by omega
    have h2L : ((Cpp.shl 1 bo.2 - 0).toNat) = 2 ^ bo.2.toNat := by
      unfold Cpp.shl; rw [one_mul, sub_zero, Int.toNat_pow_of_nonneg (by norm_num)]; rfl
    simp only [range_length, h2L] at hvala hka
    obtain ⟨hg1, hg2, hpr, _⟩ := hg
    rw [hrm.1, hmsig] at hg2 hpr
    simp only [Int.toNat_natCast] at hpr
    have hgz : ((g : Int) : ZMod m.toNat) ≠ 0 := by
      have : ((g : Int) : ZMod m.toNat) = ((g.toNat : Nat) : ZMod m.toNat) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
      rw [this]; exact zmod_ne_zero _ _ (by omega) (by omega)
    have hodd : m.toNat % 2 = 1 := by
      rcases hp.eq_two_or_odd with h' | h'
      · exfalso; have : countrZero 32 (m - 1).toNat = 0 := by rw [hme, h']; rfl
        omega
      · exact h'
    have hm1 := om_one m.toNat g hgz hpr (by omega) hodd
    have hst := stage2 m.toNat g hgz (countrZero 32 (m - 1).toNat) bo.2.toNat 1 hRd (by omega) hm1 (by norm_num)
      (fun j => z bo.1[j]!) (fun j => z r.1[j]!) (peval (fun i => z a[i]!) a.size)
      (fun s hs' => by
        have := hH s hs'
        rwa [show h - bo.2.toNat = 1 by omega, pow_one] at this)
      (fun j hj => by
        have hjn : j < a.size := by rw [hn, ← hL1, pow_succ]; omega
        rw [hvala j hjn, if_pos (by omega)])
    have hlen : (bo.2 + 1).toNat = bo.2.toNat + 1 := by omega
    refine ⟨⟨hsa, hVa, by omega, by omega, fun s hs' => ?_, ?_⟩, by omega⟩
    · rw [hlen] at hs' ⊢
      rw [show h - (bo.2.toNat + 1) = 0 by omega, pow_zero]
      simpa using hst s hs'
    · rw [hlen]
      have : 2 ^ bo.2.toNat ≤ a.size := by rw [hn, ← hL1, pow_succ]; omega
      nlinarith
  case inv3 =>
    rename_i g _ _ _ _ _ bo _ _ k1 _ _ _ _ _
    exact ⇓⟨xs, st⟩ k => ⌜st.1.size = a.size ∧ (∀ i, i < a.size → V st.1[i]!) ∧ V st.2 ∧
      (xs.prefix.length < 2 ^ bo.2.toNat → z st.2 = om m.toNat g (bo.2.toNat + 2) ^ rev bo.2.toNat xs.prefix.length) ∧
      (∀ j, j < a.size → z st.1[j]! = if j < xs.prefix.length * (4 * 2 ^ (h - bo.2.toNat - 2)) then
        new4 (fun j => z bo.1[j]!) (2 ^ (h - bo.2.toNat - 2))
          (fun s => om m.toNat g (bo.2.toNat + 2) ^ rev bo.2.toNat s) (om m.toNat g 2) j else z bo.1[j]!) ∧
      k ≤ k1 + 1 + xs.prefix.length * (12 * 2 ^ (h - bo.2.toNat - 2) + 3)⌝
  case inv4 =>
    rename_i g _ _ _ _ _ bo _ _ _ _ _ _ _ _ pref _ _ _ _ _ _ k2 _ _ _ _
    exact ⇓⟨xs, arr⟩ k => ⌜arr.size = a.size ∧ (∀ i, i < a.size → V arr[i]!) ∧
      (∀ j, j < a.size → z arr[j]! = if j < pref.length * (4 * 2 ^ (h - bo.2.toNat - 2)) ∨
          (pref.length * (4 * 2 ^ (h - bo.2.toNat - 2)) ≤ j ∧ j < (pref.length + 1) * (4 * 2 ^ (h - bo.2.toNat - 2)) ∧
            (j - pref.length * (4 * 2 ^ (h - bo.2.toNat - 2))) % 2 ^ (h - bo.2.toNat - 2) < xs.prefix.length) then
        new4 (fun j => z bo.1[j]!) (2 ^ (h - bo.2.toNat - 2))
          (fun s => om m.toNat g (bo.2.toNat + 2) ^ rev bo.2.toNat s) (om m.toNat g 2) j else z bo.1[j]!) ∧
      k ≤ k2 + 1 + 12 * xs.prefix.length⌝
  case vc22.step.isFalse.isFalse.pre =>
    rename_i g _ hg info _ hinfo bo _ _ k1 hcont hlt h21 _ _
    obtain ⟨hs, hVb, _, _, _, _⟩ := hcont
    refine ⟨hs, hVb, one_spec.1, fun _ => by simp [rev_zero, one_spec.2], fun j hj => by simp +zetaDelta, by simp⟩
  case vc18.step.pre =>
    rename_i g _ _ _ _ _ bo _ _ _ _ _ _ _ _ pref _ _ _ mid _ _ k2 hmid _ _ _
    obtain ⟨hs, hVb, _, _, hval, _⟩ := hmid
    refine ⟨hs, hVb, fun j hj => ?_, by simp⟩
    rw [hval j hj]
    by_cases hjc : j < pref.length * (4 * 2 ^ (h - bo.2.toNat - 2))
    · rw [if_pos hjc, if_pos (Or.inl hjc)]
    · rw [if_neg hjc, if_neg (by simp; omega)]
  case vc21.step.post.except => trivial
  case vc24.step.isFalse.isFalse.post.except => trivial
  case vc19.step.post.success.isTrue =>
    rename_i rm _ hrm g _ hg info _ hinfo bo _ _ k1 hcont hlt h21 _ _ pref cur suff hsplit mid _ _ k2 hmid _ _ _ r hne k
      hpost _
    simp +zetaDelta only [decide_eq_true_eq, Bool.not_eq_true, decide_eq_false_iff_not] at hlt h21 hpost hmid hsplit hcont ⊢
    have hv := hval_eq a h hn (by omega)
    simp only [hv] at hlt h21 hsplit
    obtain ⟨hs, hVb, h0, hle, hH, hk1⟩ := hcont
    obtain ⟨hsm, hVm, hVr, hrot, hvalm, hkm⟩ := hmid
    obtain ⟨hsa, hVa, hvala, hka⟩ := hpost
    have hL2 : bo.2.toNat + 2 ≤ h := by simp only [Bool.not_eq_false', decide_eq_true_eq] at hlt; omega
    set P := 2 ^ (h - bo.2.toNat - 2) with hPdef
    have hP0 : 0 < P := by positivity
    have hpP : Cpp.shl 1 ((h : Int) - bo.2 - 2) = (P : Int) := by
      unfold Cpp.shl; rw [one_mul, show ((h : Int) - bo.2 - 2).toNat = h - bo.2.toNat - 2 by omega]; push_cast; rfl
    have hc1 := range_cursor hsplit
    have hpl1 := range_prefix_length hsplit
    have h2L : ((Cpp.shl 1 bo.2 - 0).toNat) = 2 ^ bo.2.toNat := by
      unfold Cpp.shl; rw [one_mul, sub_zero, Int.toNat_pow_of_nonneg (by norm_num)]; rfl
    rw [h2L] at hpl1
    simp only [hv, hpP] at hvala hka
    simp only [range_length, sub_zero, Int.toNat_natCast] at hvala hka
    try simp only [Int.toNat_one, List.length_append, List.length_singleton]
    have hvals : ∀ j, j < a.size → z r[j]! = if j < (pref.length + 1) * (4 * P) then
        new4 (fun j => z bo.1[j]!) P (fun s => om m.toNat g (bo.2.toNat + 2) ^ rev bo.2.toNat s) (om m.toNat g 2) j
        else z bo.1[j]! := by
      intro j hj
      rw [hvala j hj]
      by_cases hjc : j < (pref.length + 1) * (4 * P)
      · rw [if_pos hjc, if_pos (by
          by_cases hj1 : j < pref.length * (4 * P)
          · exact Or.inl hj1
          · exact Or.inr ⟨by omega, hjc, Nat.mod_lt _ hP0⟩)]
      · rw [if_neg hjc, if_neg (by
          intro hc; rcases hc with hc | ⟨_, hc, _⟩
          · have : pref.length * (4 * P) ≤ (pref.length + 1) * (4 * P) := Nat.mul_le_mul_right _ (by omega)
            omega
          · omega)]
    obtain ⟨hg1, hg2, hpr, _⟩ := hg
    have hcn : cur + 1 ≠ Cpp.shl 1 bo.2 := by simpa using hne
    have hclt : pref.length + 1 < 2 ^ bo.2.toNat := by
      unfold Cpp.shl at hcn
      have : ((2 : Int) ^ bo.2.toNat) = ((2 ^ bo.2.toNat : Nat) : Int) := by push_cast; rfl
      omega
    obtain ⟨_, hk⟩ := rev_succ bo.2.toNat pref.length hclt
    have hctz := ctz_not cur (by omega) (by
      have : 2 ^ bo.2.toNat ≤ 2 ^ 30 := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega)
    rw [hctz, hc1] at *
    simp only [zero_add, Int.toNat_natCast] at *
    have hkR : tz1 pref.length < countrZero 32 (m - 1).toNat - 2 := by omega
    obtain ⟨hVq, hzq, _, _⟩ := hinfo.1.rate3 (tz1 pref.length) hkR
    have hgz : ((g : Int) : ZMod m.toNat) ≠ 0 := by
      have : ((g : Int) : ZMod m.toNat) = ((g.toNat : Nat) : ZMod m.toNat) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
      rw [this]; rw [hrm.1, hmsig] at hg2; exact zmod_ne_zero _ _ (by omega) (by omega)
    rw [get_natCast]
    obtain ⟨hVmq, hzmq⟩ := mul_spec mid.2 info.rate3[tz1 pref.length]!
    refine ⟨hsa, hVa, hVmq, fun hc => ?_, hvals, ?_⟩
    · rw [hzmq, hrot (by omega), hzq]
      have := twiddle_succ m.toNat g hgz (countrZero 32 (m - 1).toNat) bo.2.toNat pref.length 2 hRd
        (by omega) hc
      rw [this]
    · have e : (pref.length + 1) * (12 * P + 3) = pref.length * (12 * P + 3) + (12 * P + 3) := by ring
      omega
  case vc20.step.post.success.isFalse =>
    rename_i rm _ hrm g _ hg info _ hinfo bo _ _ k1 hcont hlt h21 _ _ pref cur suff hsplit mid _ _ k2 hmid _ _ _ r hne k
      hpost
    simp +zetaDelta only [decide_eq_true_eq, Bool.not_eq_true, decide_eq_false_iff_not] at hlt h21 hpost hmid hsplit hcont ⊢
    have hv := hval_eq a h hn (by omega)
    simp only [hv] at hlt h21 hsplit
    obtain ⟨hs, hVb, h0, hle, hH, hk1⟩ := hcont
    obtain ⟨hsm, hVm, hVr, hrot, hvalm, hkm⟩ := hmid
    obtain ⟨hsa, hVa, hvala, hka⟩ := hpost
    have hL2 : bo.2.toNat + 2 ≤ h := by simp only [Bool.not_eq_false', decide_eq_true_eq] at hlt; omega
    set P := 2 ^ (h - bo.2.toNat - 2) with hPdef
    have hP0 : 0 < P := by positivity
    have hpP : Cpp.shl 1 ((h : Int) - bo.2 - 2) = (P : Int) := by
      unfold Cpp.shl; rw [one_mul, show ((h : Int) - bo.2 - 2).toNat = h - bo.2.toNat - 2 by omega]; push_cast; rfl
    have hc1 := range_cursor hsplit
    have hpl1 := range_prefix_length hsplit
    have h2L : ((Cpp.shl 1 bo.2 - 0).toNat) = 2 ^ bo.2.toNat := by
      unfold Cpp.shl; rw [one_mul, sub_zero, Int.toNat_pow_of_nonneg (by norm_num)]; rfl
    rw [h2L] at hpl1
    simp only [hv, hpP] at hvala hka
    simp only [range_length, sub_zero, Int.toNat_natCast] at hvala hka
    try simp only [Int.toNat_one, List.length_append, List.length_singleton]
    have hvals : ∀ j, j < a.size → z r[j]! = if j < (pref.length + 1) * (4 * P) then
        new4 (fun j => z bo.1[j]!) P (fun s => om m.toNat g (bo.2.toNat + 2) ^ rev bo.2.toNat s) (om m.toNat g 2) j
        else z bo.1[j]! := by
      intro j hj
      rw [hvala j hj]
      by_cases hjc : j < (pref.length + 1) * (4 * P)
      · rw [if_pos hjc, if_pos (by
          by_cases hj1 : j < pref.length * (4 * P)
          · exact Or.inl hj1
          · exact Or.inr ⟨by omega, hjc, Nat.mod_lt _ hP0⟩)]
      · rw [if_neg hjc, if_neg (by
          intro hc; rcases hc with hc | ⟨_, hc, _⟩
          · have : pref.length * (4 * P) ≤ (pref.length + 1) * (4 * P) := Nat.mul_le_mul_right _ (by omega)
            omega
          · omega)]
    have hcn : cur + 1 = Cpp.shl 1 bo.2 := by simpa using hne
    have hceq : pref.length + 1 = 2 ^ bo.2.toNat := by
      unfold Cpp.shl at hcn
      have : ((2 : Int) ^ bo.2.toNat) = ((2 ^ bo.2.toNat : Nat) : Int) := by push_cast; rfl
      omega
    have e : (pref.length + 1) * (12 * P + 3) = pref.length * (12 * P + 3) + (12 * P + 3) := by ring
    refine ⟨hsa, hVa, hVr, fun hc => by omega, hvals, by omega⟩
  case vc23.step.isFalse.isFalse.post.success =>
    rename_i rm _ hrm g _ hg info _ hinfo bo _ _ k1 hcont hlt h21 _ _ r _ _ k hpost
    simp +zetaDelta only [decide_eq_true_eq, Bool.not_eq_true, decide_eq_false_iff_not] at hlt h21 hpost hcont ⊢
    have hv := hval_eq a h hn (by omega)
    simp only [hv] at hlt h21
    obtain ⟨hs, hVb, h0, hle, hH, hk1⟩ := hcont
    obtain ⟨hsa, hVa, hVr, _, hvala, hka⟩ := hpost
    have hL2 : bo.2.toNat + 2 ≤ h := by simp only [Bool.not_eq_false', decide_eq_true_eq] at hlt; omega
    set P := 2 ^ (h - bo.2.toNat - 2) with hPdef
    have hP0 : 0 < P := by positivity
    have h2L : ((Cpp.shl 1 bo.2 - 0).toNat) = 2 ^ bo.2.toNat := by
      unfold Cpp.shl; rw [one_mul, sub_zero, Int.toNat_pow_of_nonneg (by norm_num)]; rfl
    simp only [range_length, h2L] at hvala hka
    have hnP : a.size = 2 ^ bo.2.toNat * (4 * P) := by
      rw [hn, hPdef, show (4 : Nat) = 2 ^ 2 by norm_num, ← pow_add, ← pow_add]; congr 1; omega
    obtain ⟨hg1, hg2, hpr, _⟩ := hg
    rw [hrm.1, hmsig] at hg2 hpr
    simp only [Int.toNat_natCast] at hpr
    have hgz : ((g : Int) : ZMod m.toNat) ≠ 0 := by
      have : ((g : Int) : ZMod m.toNat) = ((g.toNat : Nat) : ZMod m.toNat) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
      rw [this]; exact zmod_ne_zero _ _ (by omega) (by omega)
    have hodd : m.toNat % 2 = 1 := by
      rcases hp.eq_two_or_odd with h' | h'
      · exfalso; have : countrZero 32 (m - 1).toNat = 0 := by rw [hme, h']; rfl
        omega
      · exact h'
    have hm1 := om_one m.toNat g hgz hpr (by omega) hodd
    have hst := stage4 m.toNat g hgz (countrZero 32 (m - 1).toNat) bo.2.toNat P hRd (by omega) hm1 hP0
      (fun j => z bo.1[j]!) (fun j => z r.1[j]!) (peval (fun i => z a[i]!) a.size)
      (fun s hs' => by
        have := hH s hs'
        rwa [show 2 ^ (h - bo.2.toNat) = 4 * P by
          rw [hPdef, show (4 : Nat) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega] at this)
      (fun j hj => by
        rw [hvala j (by omega), if_pos hj])
    have hlen : (bo.2 + 2).toNat = bo.2.toNat + 2 := by omega
    refine ⟨⟨hsa, hVa, by omega, by omega, fun s hs' => ?_, ?_⟩, by omega⟩
    · rw [hlen] at hs' ⊢
      rw [show 2 ^ (h - (bo.2.toNat + 2)) = P by rw [hPdef]; congr 1]
      exact hst s hs'
    · rw [hlen]
      have e1 : 2 ^ bo.2.toNat * (12 * P + 3) = 12 * (2 ^ bo.2.toNat * P) + 3 * 2 ^ bo.2.toNat := by ring
      have e2 : 2 ^ bo.2.toNat * (4 * P) = 4 * (2 ^ bo.2.toNat * P) := by ring
      have e3 : 2 ^ bo.2.toNat ≤ 2 ^ bo.2.toNat * P := Nat.le_mul_of_pos_right _ hP0
      have e4 : (4 * a.size + 4) * (bo.2.toNat + 2) = (4 * a.size + 4) * bo.2.toNat + 2 * (4 * a.size + 4) := by ring
      omega
  case vc17.step.post.success.post.success.post.success.post.success.post.success.post.success.post.success.post.success.post.success.post.success.post.success =>
    rename_i rm _ hrm g _ hg info _ hinfo bo _ _ k1 hcont hlt h21 _ _ pref1 cur1 suff1 hsplit1 mid _ _ k2 hmid _ _ _ pref cur suff hsplit arr k hinv q10 t10 e10 q9 _ t9 e9 q8 _ t8 e8 q7 t7 e7 q6 _ t6 e6 q5 t5 e5 q4 _ t4 e4 q3 t3 e3 q2 _ t2 e2 q1 t1 e1 q0 _ _ _ _ _ _ t0 e0
    simp +zetaDelta only [decide_eq_true_eq, Bool.not_eq_true, decide_eq_false_iff_not] at hlt h21 hinv hmid hsplit hsplit1 hcont ⊢
    have hv := hval_eq a h hn (by omega)
    simp only [hv] at hlt h21 hsplit hsplit1 ⊢
    obtain ⟨hs, hVb, h0, hle, hH, hk1⟩ := hcont
    obtain ⟨hsm, hVm, hVr, hrot, hvalm, hkm⟩ := hmid
    obtain ⟨hsa, hVa, hvala, hka⟩ := hinv
    have hL2 : bo.2.toNat + 2 ≤ h := by simp only [Bool.not_eq_false', decide_eq_true_eq] at hlt; omega
    obtain ⟨hg1, hg2, hpr, _⟩ := hg
    obtain ⟨hrm1, _⟩ := hrm
    subst rm
    obtain ⟨f10, g10⟩ := e10; subst q10
    obtain ⟨f9, g9⟩ := e9; subst q9
    obtain ⟨f8, g8⟩ := e8; subst q8
    obtain ⟨f7, g7⟩ := e7; subst q7
    obtain ⟨f6, g6⟩ := e6; subst q6
    obtain ⟨f5, g5⟩ := e5; subst q5
    obtain ⟨f4, g4⟩ := e4; subst q4
    obtain ⟨f3, g3⟩ := e3; subst q3
    obtain ⟨f2, g2⟩ := e2; subst q2
    obtain ⟨f1, g1⟩ := e1; subst q1
    obtain ⟨f0, g0⟩ := e0; subst q0
    simp +zetaDelta only at hsplit hsplit1 ⊢
    simp only [hv] at hsplit hsplit1 ⊢
    obtain ⟨P, hPdef⟩ : ∃ P, P = 2 ^ (h - bo.2.toNat - 2) := ⟨_, rfl⟩
    rw [← hPdef] at hvala
    have hP0 : 0 < P := by rw [hPdef]; positivity
    have hpP : Cpp.shl 1 ((h : Int) - bo.2 - 2) = (P : Int) := by
      unfold Cpp.shl; rw [one_mul, show ((h : Int) - bo.2 - 2).toNat = h - bo.2.toNat - 2 by omega, hPdef]; push_cast; rfl
    have h4P : 2 ^ (h - bo.2.toNat) = 4 * P := by
      rw [hPdef, show (4 : Nat) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
    have hc1 := range_cursor hsplit1
    have hpl1 := range_prefix_length hsplit1
    have hc0 := range_cursor hsplit
    have hpl0 := range_prefix_length hsplit
    simp only [hpP, sub_zero, Int.toNat_natCast, zero_add] at hpl0 hc0 hc1
    have h2L : ((Cpp.shl 1 bo.2 - 0).toNat) = 2 ^ bo.2.toNat := by
      unfold Cpp.shl; rw [one_mul, sub_zero, Int.toNat_pow_of_nonneg (by norm_num)]; rfl
    rw [h2L] at hpl1
    have hoff : Cpp.shl cur1 ((h : Int) - bo.2) = ((pref1.length * (4 * P) : Nat) : Int) := by
      have h4Pi : (2 : Int) ^ (h - bo.2.toNat) = 4 * (P : Int) := by exact_mod_cast h4P
      unfold Cpp.shl; rw [show ((h : Int) - bo.2).toNat = h - bo.2.toNat by omega, h4Pi, hc1]; push_cast; ring
    have hblk : (pref1.length + 1) * (4 * P) ≤ a.size := by
      rw [hn, show h = bo.2.toNat + 2 + (h - bo.2.toNat - 2) by omega, pow_add, pow_add, ← hPdef]
      have : pref1.length + 1 ≤ 2 ^ bo.2.toNat := by omega
      calc (pref1.length + 1) * (4 * P) ≤ 2 ^ bo.2.toNat * (4 * P) := Nat.mul_le_mul_right _ this
        _ = 2 ^ bo.2.toNat * 2 ^ 2 * P := by ring
    rw [← hPdef]
    simp only [hpP, hoff, hc0]
    obtain ⟨B, hB⟩ : ∃ B, B = pref1.length * (4 * P) := ⟨_, rfl⟩
    have hblk' : B + 4 * P ≤ a.size := by
      have := hblk; rw [show (pref1.length + 1) * (4 * P) = pref1.length * (4 * P) + 4 * P by ring] at this; omega
    rw [← hB]
    have e3 : (pref.length : Int) + (B : Int) + 3 * (P : Int) = ((B + 3 * P + pref.length : Nat) : Int) := by push_cast; ring
    have e2 : (pref.length : Int) + (B : Int) + 2 * (P : Int) = ((B + 2 * P + pref.length : Nat) : Int) := by push_cast; ring
    have e1' : (pref.length : Int) + (B : Int) + 1 * (P : Int) = ((B + P + pref.length : Nat) : Int) := by push_cast; ring
    have e1 : (pref.length : Int) + (B : Int) + (P : Int) = ((B + P + pref.length : Nat) : Int) := by push_cast; ring
    have e0 : (pref.length : Int) + (B : Int) = ((B + pref.length : Nat) : Int) := by push_cast; ring
    rw [e3, e2, e1', e1, e0]
    simp only [get_natCast]
    have hroot2 := hinfo.1.root 2 (by omega)
    have him2 : get info.root 2 = info.root[2]! := rfl
    rw [him2]
    have hRc : pref1.length < 2 ^ bo.2.toNat := by omega
    obtain ⟨hVr2, hzr2⟩ := mul_spec mid.2 mid.2
    obtain ⟨hVr3, hzr3⟩ := mul_spec (mid.2 * mid.2) mid.2
    have hlt3 : B + 3 * P + pref.length < a.size := by
      omega
    have L4 := lazy4 arr[B + pref.length]! arr[B + P + pref.length]! arr[B + 2 * P + pref.length]!
      arr[B + 3 * P + pref.length]! mid.2 (mid.2 * mid.2) (mid.2 * mid.2 * mid.2) info.root[2]!
      (hVa _ (by omega)) (hVa _ (by omega)) (hVa _ (by omega)) (hVa _ (by omega)) hVr hVr2 hVr3 hroot2.1 hm31
    simp only at L4
    obtain ⟨⟨hV0, hz0⟩, ⟨hV1, hz1⟩, ⟨hV2, hz2⟩, ⟨hV3, hz3⟩⟩ := L4
    have hiP : pref.length < P := by omega
    have hzrot : z mid.2 = om m.toNat g (bo.2.toNat + 2) ^ rev bo.2.toNat pref1.length := hrot hRc
    have hz2' : z (mid.2 * mid.2) = (om m.toNat g (bo.2.toNat + 2) ^ rev bo.2.toNat pref1.length) ^ 2 := by
      rw [hzr2, hzrot, sq]
    have hz3' : z (mid.2 * mid.2 * mid.2) = (om m.toNat g (bo.2.toNat + 2) ^ rev bo.2.toNat pref1.length) ^ 3 := by
      rw [hzr3, hz2', hzrot]; ring
    have hunp : ∀ q, q < 4 → z arr[B + q * P + pref.length]! = z bo.1[B + q * P + pref.length]! := by
      intro q hq
      have hqP : q * P ≤ 3 * P := Nat.mul_le_mul_right _ (by omega)
      rw [hvala _ (by omega), if_neg]
      rintro (h' | ⟨_, _, h'⟩)
      · rw [hB] at h'; omega
      · rw [← hB, show B + q * P + pref.length - B = q * P + pref.length by omega,
          Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hiP] at h'
        omega
    have u0 := hunp 0 (by norm_num)
    have u1 := hunp 1 (by norm_num)
    have u2 := hunp 2 (by norm_num)
    have u3 := hunp 3 (by norm_num)
    simp only [Nat.zero_mul, Nat.add_zero, Nat.one_mul] at u0 u1
    have gs : ∀ (v : Array (cp.ModInt m)) (n : Nat) (w : cp.ModInt m) (j : Nat), n < v.size →
        (Cpp.set v (n : Int) w)[j]! = if j = n then w else v[j]! := by
      intro v n w j hn'; rw [getElemBang_set _ _ _ _ (by simpa using hn')]; simp
    have hmem := fun j => block_mem B P pref.length j hP0
    have hO0 := u0; have hO1 := u1; have hO2 := u2; have hO3 := u3
    have hroot : z info.root[2]! = om m.toNat g 2 := hroot2.2.1
    simp only [List.length_append, List.length_singleton]
    refine ⟨by simp [hsa], fun i hi => ?_, fun j hj => ?_, by omega⟩
    · rw [gs _ _ _ _ (by simp [hsa]; omega), gs _ _ _ _ (by simp [hsa]; omega), gs _ _ _ _ (by simp [hsa]; omega),
        gs _ _ _ _ (by simp [hsa]; omega)]
      split_ifs
      · exact hV3
      · exact hV2
      · exact hV1
      · exact hV0
      · exact hVa i hi
    · rw [gs _ _ _ _ (by simp [hsa]; omega), gs _ _ _ _ (by simp [hsa]; omega), gs _ _ _ _ (by simp [hsa]; omega),
        gs _ _ _ _ (by simp [hsa]; omega)]
      have hc4 : (pref1.length + 1) * (4 * P) = B + 4 * P := by rw [hB]; ring
      rw [hc4]
      have hcond : ∀ q, q < 4 → (B + q * P + pref.length < B ∨
          B ≤ B + q * P + pref.length ∧ B + q * P + pref.length < B + 4 * P ∧
          (B + q * P + pref.length - B) % P < pref.length + 1) := by
        intro q hq
        right
        have hqP : q * P ≤ 3 * P := Nat.mul_le_mul_right _ (by omega)
        refine ⟨by omega, by omega, ?_⟩
        rw [show B + q * P + pref.length - B = q * P + pref.length by omega, Nat.mul_comm, Nat.mul_add_mod,
          Nat.mod_eq_of_lt hiP]
        omega
      have hBq : B = pref1.length * (4 * P) := hB
      have key : ∀ q, q < 4 → new4 (fun j => z bo.1[j]!) P (fun s => om m.toNat g (bo.2.toNat + 2) ^ rev bo.2.toNat s)
          (om m.toNat g 2) (B + q * P + pref.length) =
          let a0 := z bo.1[B + pref.length]!
          let a1 := z bo.1[B + P + pref.length]!
          let a2 := z bo.1[B + 2 * P + pref.length]!
          let a3 := z bo.1[B + 3 * P + pref.length]!
          let e := om m.toNat g (bo.2.toNat + 2) ^ rev bo.2.toNat pref1.length
          if q = 0 then a0 + e ^ 2 * a2 + e * a1 + e ^ 3 * a3
          else if q = 1 then a0 + e ^ 2 * a2 - (e * a1 + e ^ 3 * a3)
          else if q = 2 then a0 - e ^ 2 * a2 + (e * a1 - e ^ 3 * a3) * om m.toNat g 2
          else a0 - e ^ 2 * a2 - (e * a1 - e ^ 3 * a3) * om m.toNat g 2 := by
        intro q hq; rw [hBq]; exact new4_at _ P _ _ pref1.length q pref.length hP0 hq hiP
      by_cases h3 : j = B + 3 * P + pref.length
      · rw [if_pos h3]; subst h3
        rw [if_pos (hcond 3 (by norm_num)), key 3 (by norm_num)]
        simp only
        rw [hz3, hz2', hz3', hzrot, hroot, hO0, hO1, hO2, hO3]
        simp
      rw [if_neg h3]
      by_cases h2 : j = B + 2 * P + pref.length
      · rw [if_pos h2]; subst h2
        rw [if_pos (hcond 2 (by norm_num)), key 2 (by norm_num)]
        simp only
        rw [hz2, hz2', hz3', hzrot, hroot, hO0, hO1, hO2, hO3]
        simp
      rw [if_neg h2]
      by_cases h1 : j = B + P + pref.length
      · rw [if_pos h1]; subst h1
        have hc := hcond 1 (by norm_num); rw [Nat.one_mul] at hc
        have hk := key 1 (by norm_num); rw [Nat.one_mul] at hk
        rw [if_pos hc, hk]
        simp only
        rw [hz1, hz2', hz3', hzrot, hO0, hO1, hO2, hO3]
        simp
      rw [if_neg h1]
      by_cases h0 : j = B + pref.length
      · rw [if_pos h0]; subst h0
        have hc := hcond 0 (by norm_num); rw [Nat.zero_mul, Nat.add_zero] at hc
        have hk := key 0 (by norm_num); simp only [Nat.zero_mul, Nat.add_zero] at hk
        rw [if_pos hc, hk]
        try simp only
        rw [hz0, hz2', hz3', hzrot, hO0, hO1, hO2, hO3]
        simp
      rw [if_neg h0, hvala j hj, ← hBq, hc4]
      have hiff : (j < B ∨ B ≤ j ∧ j < B + 4 * P ∧ (j - B) % P < pref.length) ↔
          (j < B ∨ B ≤ j ∧ j < B + 4 * P ∧ (j - B) % P < pref.length + 1) := by
        constructor
        · rintro (h' | ⟨h1', h2', h3'⟩)
          · exact Or.inl h'
          · exact Or.inr ⟨h1', h2', by omega⟩
        · rintro (h' | ⟨h1', h2', h3'⟩)
          · exact Or.inl h'
          · refine Or.inr ⟨h1', h2', ?_⟩
            by_contra hc
            rcases hmem j h1' h2' (by omega) with e' | e' | e' | e'
            · exact h0 e'
            · exact h1 e'
            · exact h2 e'
            · exact h3 e'
      by_cases hc : (j < B ∨ B ≤ j ∧ j < B + 4 * P ∧ (j - B) % P < pref.length)
      · rw [if_pos hc, if_pos (hiff.1 hc)]
      · rw [if_neg hc, if_neg (fun h' => hc (hiff.2 h'))]
  case vc26.post.success.post.success.post.success.post.success =>
    rename_i k0 hk0 _ _ rm k3 hrm g k2 hg info k1 hinfo r _ k hdone
    obtain ⟨hs, hVr, _, hval, hk⟩ := hdone
    obtain ⟨hrm1, hk3⟩ := hrm
    obtain ⟨hg1, hg2, hpr, hmin, hk2⟩ := hg
    rw [hrm1, hmsig] at hg2 hpr hmin hk2
    simp only [Int.toNat_natCast] at hpr hmin hk2
    refine ⟨hs, hVr, g, hg1, hg2, hpr, hmin, hval, ?_⟩
    have := hinfo.2
    omega

end Proofs.Cpp.Convolution
