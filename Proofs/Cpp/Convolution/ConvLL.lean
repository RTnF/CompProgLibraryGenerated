import Proofs.Cpp.Convolution.Conv
import Proofs.Cpp.Convolution.Primes
import Proofs.Cpp.InvGcd
import Proofs.Cpp.SafeMod

/-! # `convolution_ll`: three NTTs and the CRT reconstruction of the 64-bit result -/

open Std.Do Proofs.Cpp Proofs.Cpp.Gen Proofs.Ntt Proofs.PrimitiveRoot

namespace Proofs.Cpp.Convolution

/-- The integer convolution `Σ a[i] b[k - i]`. -/
def iconv (a b : Array Int) (k : ℕ) : Int :=
  ∑ i ∈ Finset.range a.size, if i ≤ k ∧ k - i < b.size then a[i]! * b[k - i]! else 0

instance tc_p1 : TemplateConstraint ((2 : UInt32) ≤ 754974721) := ⟨by decide⟩
instance tc_p2 : TemplateConstraint ((2 : UInt32) ≤ 167772161) := ⟨by decide⟩
instance tc_p3 : TemplateConstraint ((2 : UInt32) ≤ 469762049) := ⟨by decide⟩

instance fact_p1 : Fact (754974721 : UInt32).toNat.Prime := ⟨by rw [show ((754974721 : UInt32).toNat) = 754974721 from rfl]; exact prime_754974721⟩
instance fact_p2 : Fact (167772161 : UInt32).toNat.Prime := ⟨by rw [show ((167772161 : UInt32).toNat) = 167772161 from rfl]; exact prime_167772161⟩
instance fact_p3 : Fact (469762049 : UInt32).toNat.Prime := ⟨by rw [show ((469762049 : UInt32).toNat) = 469762049 from rfl]; exact prime_469762049⟩

theorem conv_int_V {m : UInt32} [TemplateConstraint ((2 : UInt32) ≤ m)] (x : Int) :
    V (Cpp.Conv.conv x : cp.ModInt m) := (intCast_spec x).1

theorem vv_p1 (a b : Array Int)
    (hdiv : 1 ≤ a.size → 1 ≤ b.size → Cpp.bitCeil (a.size + b.size - 1) ∣ (754974721 : UInt32).toNat - 1) (t : Nat) :
    ⦃fun k => ⌜k = t⌝⦄ cp.convolution_vec_vec (mod := 754974721) (T := Int) a b
    ⦃⇓ r k => ⌜r.size = (if a.size = 0 ∨ b.size = 0 then 0 else a.size + b.size - 1) ∧
      (∀ k', k' < r.size → r[k']! = (((conv (fun i => z (Cpp.Conv.conv a[i]! : cp.ModInt 754974721))
        (fun j => z (Cpp.Conv.conv b[j]! : cp.ModInt 754974721)) a.size b.size k').val : Nat) : Int)) ∧
      k ≤ t + 30000 + 4500 * (754974721 : UInt32).toNat + 3 * ((4 * Cpp.bitCeil (a.size + b.size - 1) + 4) *
        Nat.log2 (Cpp.bitCeil (a.size + b.size - 1))) + 5 * Cpp.bitCeil (a.size + b.size - 1) +
        70 * (a.size + b.size + 1)⌝⦄ :=
  convolution_vec_vec_spec a b (by decide) conv_int_V hdiv t

theorem vv_p2 (a b : Array Int)
    (hdiv : 1 ≤ a.size → 1 ≤ b.size → Cpp.bitCeil (a.size + b.size - 1) ∣ (167772161 : UInt32).toNat - 1) (t : Nat) :
    ⦃fun k => ⌜k = t⌝⦄ cp.convolution_vec_vec (mod := 167772161) (T := Int) a b
    ⦃⇓ r k => ⌜r.size = (if a.size = 0 ∨ b.size = 0 then 0 else a.size + b.size - 1) ∧
      (∀ k', k' < r.size → r[k']! = (((conv (fun i => z (Cpp.Conv.conv a[i]! : cp.ModInt 167772161))
        (fun j => z (Cpp.Conv.conv b[j]! : cp.ModInt 167772161)) a.size b.size k').val : Nat) : Int)) ∧
      k ≤ t + 30000 + 4500 * (167772161 : UInt32).toNat + 3 * ((4 * Cpp.bitCeil (a.size + b.size - 1) + 4) *
        Nat.log2 (Cpp.bitCeil (a.size + b.size - 1))) + 5 * Cpp.bitCeil (a.size + b.size - 1) +
        70 * (a.size + b.size + 1)⌝⦄ :=
  convolution_vec_vec_spec a b (by decide) conv_int_V hdiv t

theorem vv_p3 (a b : Array Int)
    (hdiv : 1 ≤ a.size → 1 ≤ b.size → Cpp.bitCeil (a.size + b.size - 1) ∣ (469762049 : UInt32).toNat - 1) (t : Nat) :
    ⦃fun k => ⌜k = t⌝⦄ cp.convolution_vec_vec (mod := 469762049) (T := Int) a b
    ⦃⇓ r k => ⌜r.size = (if a.size = 0 ∨ b.size = 0 then 0 else a.size + b.size - 1) ∧
      (∀ k', k' < r.size → r[k']! = (((conv (fun i => z (Cpp.Conv.conv a[i]! : cp.ModInt 469762049))
        (fun j => z (Cpp.Conv.conv b[j]! : cp.ModInt 469762049)) a.size b.size k').val : Nat) : Int)) ∧
      k ≤ t + 30000 + 4500 * (469762049 : UInt32).toNat + 3 * ((4 * Cpp.bitCeil (a.size + b.size - 1) + 4) *
        Nat.log2 (Cpp.bitCeil (a.size + b.size - 1))) + 5 * Cpp.bitCeil (a.size + b.size - 1) +
        70 * (a.size + b.size + 1)⌝⦄ :=
  convolution_vec_vec_spec a b (by decide) conv_int_V hdiv t

/-! ## Facts about the three NTT calls -/

/-- The residues of the integer convolution: `convolution<mod>(a, b)[k] = iconv a b k mod p`. -/
theorem conv_val_iconv {m : UInt32} [TemplateConstraint ((2 : UInt32) ≤ m)] [Fact m.toNat.Prime]
    (a b : Array Int) (k : ℕ) :
    (((conv (fun i => z (Cpp.Conv.conv a[i]! : cp.ModInt m)) (fun j => z (Cpp.Conv.conv b[j]! : cp.ModInt m))
      a.size b.size k).val : Nat) : Int) = iconv a b k % (m.toNat : Int) := by
  have e : conv (fun i => z (Cpp.Conv.conv a[i]! : cp.ModInt m)) (fun j => z (Cpp.Conv.conv b[j]! : cp.ModInt m))
      a.size b.size k = ((iconv a b k : Int) : ZMod m.toNat) := by
    unfold conv iconv
    push_cast
    apply Finset.sum_congr rfl
    intro i _
    split
    · exact congrArg₂ (· * ·) (intCast_spec (m := m) _).2 (intCast_spec (m := m) _).2
    · rfl
  rw [e, ZMod.val_intCast]

/-- `bit_ceil(N)` divides `p - 1` for the three moduli when `N ≤ 2^24`. -/
theorem bitCeil_dvd (N : Nat) (hN : N ≤ 2 ^ 24) (c : Nat) : Cpp.bitCeil N ∣ 2 ^ 24 * c := by
  obtain ⟨_, ⟨k, hk⟩, hlt⟩ := Cpp.bitCeil_spec N
  rw [hk]
  apply Dvd.dvd.mul_right
  apply pow_dvd_pow
  rcases Nat.eq_zero_or_pos N with h0 | h0
  · subst h0
    have : Cpp.bitCeil 0 = 1 := by unfold Cpp.bitCeil; simp
    rw [this] at hk
    have : 2 ^ k = 2 ^ 0 := by omega
    have := Nat.pow_right_injective (le_refl 2) this
    omega
  · have h2 : 2 ^ k < 2 ^ 25 := by have := hlt h0; omega
    have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 h2
    omega

theorem gcdCost_le (a b : Nat) (ha : a < 2 ^ 30) (hb : b < 2 ^ 30) : gcdCost a b ≤ 62 := by
  unfold gcdCost
  split
  · omega
  · rename_i hb0
    have hab : a * b < 2 ^ 60 := by
      have := Nat.mul_lt_mul'' ha hb
      simpa [← pow_add] using this
    have : Nat.log2 (a * b) < 60 := by
      rcases Nat.eq_zero_or_pos (a * b) with h | h
      · rw [h]; simp [Nat.log2_zero]
      · exact (Nat.log2_lt (by omega)).2 hab
    split <;> omega

/-! ## The CRT reconstruction of one coefficient -/

/-- ACL's `offset[diff % 5]` as a multiple of `M1M2M3`. -/
def offK (d : Int) : Int := if d % 5 ≤ 1 then 0 else d % 5 - 1

theorem offset_table (k q : Int) (hk : 0 ≤ k ∧ k < 4)
    (hlo : k * (754974721 * 167772161 * 469762049) - 2 ^ 64 < q * 2 ^ 64)
    (hhi : q * 2 ^ 64 < k * (754974721 * 167772161 * 469762049) + 2 ^ 64) :
    offK ((q * 2 ^ 64 - k * (754974721 * 167772161 * 469762049)) % 754974721) = k := by
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl
  · have : q = 0 := by omega
    subst this; decide
  · have : q = 3225600 ∨ q = 3225601 := by omega
    rcases this with rfl | rfl <;> decide
  · have : q = 6451200 ∨ q = 6451201 := by omega
    rcases this with rfl | rfl <;> decide
  · have : q = 9676800 ∨ q = 9676801 := by omega
    rcases this with rfl | rfl <;> decide

theorem toSigned_emod (r : Int) (hr : -2 ^ 63 ≤ r ∧ r < 2 ^ 63) : Cpp.toSigned 64 (r % 2 ^ 64).toNat = r := by
  unfold Cpp.toSigned
  have h0 : 0 ≤ r % 2 ^ 64 := Int.emod_nonneg _ (by norm_num)
  have h1 : r % 2 ^ 64 < 2 ^ 64 := Int.emod_lt_of_pos _ (by norm_num)
  have hn : (((r % 2 ^ 64).toNat % 2 ^ 64 : Nat) : Int) = r % 2 ^ 64 := by
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  split
  · rename_i h; rw [hn]; omega
  · rename_i h; rw [hn]; push_cast; omega

/-- `toSigned 64 v` differs from `v` by a multiple of `2^64` and lies in `[-2^63, 2^63)`. -/
theorem toSigned_repr (v : Int) (hv : 0 ≤ v) : ∃ q : Int, Cpp.toSigned 64 (v % 2 ^ 64).toNat = v - q * 2 ^ 64 ∧
    -2 ^ 63 ≤ Cpp.toSigned 64 (v % 2 ^ 64).toNat ∧ Cpp.toSigned 64 (v % 2 ^ 64).toNat < 2 ^ 63 := by
  unfold Cpp.toSigned
  have h0 : 0 ≤ v % 2 ^ 64 := Int.emod_nonneg _ (by norm_num)
  have h1 : v % 2 ^ 64 < 2 ^ 64 := Int.emod_lt_of_pos _ (by norm_num)
  have hn : (((v % 2 ^ 64).toNat % 2 ^ 64 : Nat) : Int) = v % 2 ^ 64 := by
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hd := Int.emod_add_mul_ediv v (2 ^ 64)
  generalize v % 2 ^ 64 = w at *
  generalize v / 2 ^ 64 = u at *
  split
  · rename_i h; rw [hn]; refine ⟨u, by linear_combination hd, by omega, by omega⟩
  · rename_i h; rw [hn]; push_cast; refine ⟨u + 1, by linear_combination hd, by omega, by omega⟩

/-- ACL's correction `diff` (made nonnegative) is `(r - xs) mod p`. -/
theorem diff_emod (p r xs : Int) (hp : 0 < p) :
    (if r % p - xs % p < 0 then r % p - xs % p + p else r % p - xs % p) = (r - xs) % p := by
  have h0 := Int.emod_nonneg r (by omega : p ≠ 0)
  have h1 := Int.emod_lt_of_pos r hp
  have h2 := Int.emod_nonneg xs (by omega : p ≠ 0)
  have h3 := Int.emod_lt_of_pos xs hp
  rw [Int.sub_emod]
  generalize r % p = a at *
  generalize xs % p = b at *
  split
  · rename_i h
    rw [← Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
  · rename_i h
    rw [Int.emod_eq_of_lt (by omega) (by omega)]

/-- The CRT sum lies in `[0, 3 p1 p2 p3)`. -/
theorem crt_bounds (p1 p2 p3 t1 t2 t3 : Int) (h1 : 0 ≤ t1 ∧ t1 < p1) (h2 : 0 ≤ t2 ∧ t2 < p2) (h3 : 0 ≤ t3 ∧ t3 < p3)
    (hp1 : 0 < p1) (hp2 : 0 < p2) (hp3 : 0 < p3) :
    0 ≤ t1 * (p2 * p3) + t2 * (p1 * p3) + t3 * (p1 * p2) ∧
      t1 * (p2 * p3) + t2 * (p1 * p3) + t3 * (p1 * p2) < 3 * (p1 * p2 * p3) := by
  have a1 : t1 * (p2 * p3) < p1 * (p2 * p3) := Int.mul_lt_mul_of_pos_right h1.2 (by positivity)
  have a2 : t2 * (p1 * p3) < p2 * (p1 * p3) := Int.mul_lt_mul_of_pos_right h2.2 (by positivity)
  have a3 : t3 * (p1 * p2) < p3 * (p1 * p2) := Int.mul_lt_mul_of_pos_right h3.2 (by positivity)
  have b1 : 0 ≤ t1 * (p2 * p3) := Int.mul_nonneg h1.1 (by positivity)
  have b2 : 0 ≤ t2 * (p1 * p3) := Int.mul_nonneg h2.1 (by positivity)
  have b3 : 0 ≤ t3 * (p1 * p2) := Int.mul_nonneg h3.1 (by positivity)
  constructor
  · linarith
  · nlinarith

/-- The CRT sum is congruent to `r` modulo `p` when `p` divides the other two terms and `i * N ≡ 1`. -/
theorem crt_mod (p N A B r i t1 t2 t3 : Int) (hi : p ∣ i * N - 1) (ht1 : t1 = r % p * i % p) (hA : p ∣ A) (hB : p ∣ B) :
    p ∣ t1 * N + t2 * A + t3 * B - r := by
  have h1 : t1 ≡ r * i [ZMOD p] := by
    rw [ht1]; exact (Int.mod_modEq _ _).trans ((Int.mod_modEq r p).mul_right i)
  have h2 : i * N ≡ 1 [ZMOD p] := (Int.modEq_iff_dvd.2 hi).symm
  have h3 : t1 * N + t2 * A + t3 * B ≡ r [ZMOD p] := by
    have hA0 : t2 * A ≡ 0 [ZMOD p] := (Int.modEq_zero_iff_dvd).2 (dvd_mul_of_dvd_right hA _)
    have hB0 : t3 * B ≡ 0 [ZMOD p] := (Int.modEq_zero_iff_dvd).2 (dvd_mul_of_dvd_right hB _)
    calc t1 * N + t2 * A + t3 * B ≡ r * i * N + 0 + 0 [ZMOD p] := ((h1.mul_right N).add hA0).add hB0
      _ = r * (i * N) := by ring
      _ ≡ r * 1 [ZMOD p] := h2.mul_left r
      _ = r := by ring
  exact (Int.modEq_iff_dvd.1 h3.symm)

theorem crt_core (r : Int) (hr : -2 ^ 63 ≤ r ∧ r < 2 ^ 63) (i1 i2 i3 : Int)
    (hi1 : 0 ≤ i1 ∧ i1 < 754974721) (hi2 : 0 ≤ i2 ∧ i2 < 167772161) (hi3 : 0 ≤ i3 ∧ i3 < 469762049)
    (hd1 : (754974721 : Int) ∣ i1 * (167772161 * 469762049) - 1)
    (hd2 : (167772161 : Int) ∣ i2 * (754974721 * 469762049) - 1)
    (hd3 : (469762049 : Int) ∣ i3 * (754974721 * 167772161) - 1) :
    let X := (r % 754974721 * i1 % 754974721) * (167772161 * 469762049) +
      (r % 167772161 * i2 % 167772161) * (754974721 * 469762049) +
      (r % 469762049 * i3 % 469762049) * (754974721 * 167772161)
    let xs := Cpp.toSigned 64 (X % 2 ^ 64).toNat
    let d0 := r % 754974721 - xs % 754974721
    let D := if d0 < 0 then d0 + 754974721 else d0
    Cpp.toSigned 64 ((X % 2 ^ 64 + 2 ^ 64 - (offK D * (754974721 * 167772161 * 469762049)) % 2 ^ 64) % 2 ^ 64).toNat = r := by
  intro X xs d0 D
  -- residues
  set c1 := r % 754974721 with hc1
  set c2 := r % 167772161 with hc2
  set c3 := r % 469762049 with hc3
  have hc1b : 0 ≤ c1 ∧ c1 < 754974721 := ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩
  have hc2b : 0 ≤ c2 ∧ c2 < 167772161 := ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩
  have hc3b : 0 ≤ c3 ∧ c3 < 469762049 := ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩
  set t1 := c1 * i1 % 754974721 with ht1
  set t2 := c2 * i2 % 167772161 with ht2
  set t3 := c3 * i3 % 469762049 with ht3
  have ht1b : 0 ≤ t1 ∧ t1 < 754974721 := ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩
  have ht2b : 0 ≤ t2 ∧ t2 < 167772161 := ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩
  have ht3b : 0 ≤ t3 ∧ t3 < 469762049 := ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩
  -- X ≡ r modulo each prime, hence modulo their product
  have m1 : (754974721 : Int) ∣ X - r :=
    crt_mod _ _ _ _ r i1 t1 t2 t3 hd1 rfl ⟨469762049, by norm_num⟩ ⟨167772161, by norm_num⟩
  have m2 : (167772161 : Int) ∣ X - r := by
    have := crt_mod 167772161 (754974721 * 469762049) (167772161 * 469762049) (754974721 * 167772161) r i2 t2 t1 t3
      hd2 rfl ⟨469762049, by norm_num⟩ ⟨754974721, by norm_num⟩
    have e : X - r = t2 * (754974721 * 469762049) + t1 * (167772161 * 469762049) + t3 * (754974721 * 167772161) - r := by
      simp only [X]; ring
    rw [e]; exact this
  have m3 : (469762049 : Int) ∣ X - r := by
    have := crt_mod 469762049 (754974721 * 167772161) (167772161 * 469762049) (754974721 * 469762049) r i3 t3 t1 t2
      hd3 rfl ⟨167772161, by norm_num⟩ ⟨754974721, by norm_num⟩
    have e : X - r = t3 * (754974721 * 167772161) + t1 * (167772161 * 469762049) + t2 * (754974721 * 469762049) - r := by
      simp only [X]; ring
    rw [e]; exact this
  have mM : (754974721 * 167772161 * 469762049 : Int) ∣ X - r := by
    have c12 : IsCoprime (754974721 : Int) 167772161 := by
      rw [Int.isCoprime_iff_gcd_eq_one]; rfl
    have c123 : IsCoprime (754974721 * 167772161 : Int) 469762049 := by
      rw [Int.isCoprime_iff_gcd_eq_one]; rfl
    exact c123.mul_dvd (c12.mul_dvd m1 m2) m3
  obtain ⟨k, hk⟩ := mM
  obtain ⟨hX0, hX3⟩ := crt_bounds 754974721 167772161 469762049 t1 t2 t3 ht1b ht2b ht3b
    (by norm_num) (by norm_num) (by norm_num)
  generalize hMdef : (754974721 * 167772161 * 469762049 : Int) = M at hk hX3 ⊢
  have hM : M = 754974721 * 167772161 * 469762049 := hMdef.symm
  have hXe : X = r + M * k := by linarith
  have hMpos : (2 : Int) ^ 64 < M := by rw [hM]; norm_num
  have hkb : 0 ≤ k ∧ k < 4 := by
    constructor
    · by_contra hc; push_neg at hc
      have : M * k ≤ -M := by nlinarith
      have : (2 : Int) ^ 63 < M := by linarith [show (2 : Int) ^ 63 < 2 ^ 64 by norm_num]
      linarith
    · by_contra hc; push_neg at hc
      have : 4 * M ≤ M * k := by nlinarith
      linarith [show (2 : Int) ^ 63 < M by linarith [show (2 : Int) ^ 63 < 2 ^ 64 by norm_num]]
  -- the signed reading of X mod 2^64
  obtain ⟨q, hq, hxs1, hxs2⟩ := toSigned_repr X hX0
  have hxs : xs = X - q * 2 ^ 64 := hq
  have hrx : r - xs = q * 2 ^ 64 - k * M := by rw [hxs, hXe]; ring
  have hD : D = (q * 2 ^ 64 - k * M) % 754974721 := by
    rw [← hrx]; exact diff_emod 754974721 r xs (by norm_num)
  have hoff : offK D = k := by
    rw [hD, hM]; exact offset_table k q hkb (by rw [← hM]; linarith) (by rw [← hM]; linarith)
  rw [hoff]
  have e : (X % 2 ^ 64 + 2 ^ 64 - k * M % 2 ^ 64) % 2 ^ 64 = r % 2 ^ 64 := by
    have : r = X - k * M := by rw [hXe]; ring
    rw [this]
    generalize (2 : Int) ^ 64 = B
    rw [show X % B + B - k * M % B = (X % B - k * M % B) + B by ring, Int.add_emod_right, ← Int.sub_emod]
  rw [e]
  exact toSigned_emod r hr

theorem ofInt_toNat64 (c : Int) : (UInt64.ofInt c).toNat = (c % 2 ^ 64).toNat := by
  simp [UInt64.ofInt]; omega

/-- One CRT term `UInt64.ofInt c * UInt64.ofInt i % P * N` without wrap-around. -/
theorem term_toNat (P N : UInt64) (p n : Nat) (hP : P.toNat = p) (hN : N.toNat = n) (c i : Int)
    (hc : 0 ≤ c ∧ c < p) (hi : 0 ≤ i ∧ i < p) (hp : p < 2 ^ 30) (hn : n < 2 ^ 64) :
    (UInt64.ofInt c * UInt64.ofInt i % P * N).toNat = (c * i % p * n % 2 ^ 64).toNat := by
  rw [UInt64.toNat_mul, UInt64.toNat_mod, UInt64.toNat_mul, ofInt_toNat64, ofInt_toNat64, hP, hN]
  have hc' : c % 2 ^ 64 = c := Int.emod_eq_of_lt hc.1 (by omega)
  have hi' : i % 2 ^ 64 = i := Int.emod_eq_of_lt hi.1 (by omega)
  rw [hc', hi']
  have hci : c.toNat * i.toNat < 2 ^ 60 := by
    have := Nat.mul_lt_mul'' (show c.toNat < 2 ^ 30 by omega) (show i.toNat < 2 ^ 30 by omega)
    simpa [← pow_add] using this
  rw [Nat.mod_eq_of_lt (a := c.toNat * i.toNat) (by omega)]
  have e : c * i = ((c.toNat * i.toNat : Nat) : Int) := by push_cast; rw [Int.toNat_of_nonneg hc.1, Int.toNat_of_nonneg hi.1]
  rw [e]
  have : ((c.toNat * i.toNat : Nat) : Int) % p = ((c.toNat * i.toNat % p : Nat) : Int) := by push_cast; rfl
  rw [this]
  have : ((c.toNat * i.toNat % p : Nat) : Int) * n % 2 ^ 64 = ((c.toNat * i.toNat % p * n % 2 ^ 64 : Nat) : Int) := by
    push_cast; rfl
  rw [this, Int.toNat_natCast]

theorem sum3_mod (A1 A2 A3 : Int) (h1 : 0 ≤ A1) (h2 : 0 ≤ A2) (h3 : 0 ≤ A3) :
    ((((0 + (A1 % 2 ^ 64).toNat) % 2 ^ 64 + (A2 % 2 ^ 64).toNat) % 2 ^ 64 + (A3 % 2 ^ 64).toNat) % 2 ^ 64 : Nat) =
      ((A1 + A2 + A3) % 2 ^ 64).toNat := by
  have e1 := Int.emod_nonneg A1 (by norm_num : (2 : Int) ^ 64 ≠ 0)
  have e2 := Int.emod_nonneg A2 (by norm_num : (2 : Int) ^ 64 ≠ 0)
  have e3 := Int.emod_nonneg A3 (by norm_num : (2 : Int) ^ 64 ≠ 0)
  have e4 := Int.emod_nonneg (A1 + A2 + A3) (by norm_num : (2 : Int) ^ 64 ≠ 0)
  zify
  rw [Int.toNat_of_nonneg e1, Int.toNat_of_nonneg e2, Int.toNat_of_nonneg e3, Int.toNat_of_nonneg e4]
  omega

theorem emod_bounds (r : Int) (p : Nat) (hp : 0 < p) : 0 ≤ r % (p : Int) ∧ r % (p : Int) < (p : Int) :=
  ⟨Int.emod_nonneg r (by omega), Int.emod_lt_of_pos r (by omega)⟩

theorem toSigned_small64 (v : Nat) (h : v < 2 ^ 63) : Cpp.toSigned 64 v = (v : Int) := by
  unfold Cpp.toSigned; rw [Nat.mod_eq_of_lt (by omega), if_pos (by omega)]

theorem sub_toNat64 (x g : UInt64) (X G : Int) (hx : x.toNat = (X % 2 ^ 64).toNat) (hg : g.toNat = (G % 2 ^ 64).toNat) :
    (x - g).toNat = ((X % 2 ^ 64 + 2 ^ 64 - G % 2 ^ 64) % 2 ^ 64).toNat := by
  rw [UInt64.toNat_sub, hx, hg]
  have e1 := Int.emod_nonneg X (by norm_num : (2 : Int) ^ 64 ≠ 0)
  have e2 := Int.emod_lt_of_pos X (by norm_num : (0 : Int) < 2 ^ 64)
  have e3 := Int.emod_nonneg G (by norm_num : (2 : Int) ^ 64 ≠ 0)
  have e4 := Int.emod_lt_of_pos G (by norm_num : (0 : Int) < 2 ^ 64)
  have e5 := Int.emod_nonneg (X % 2 ^ 64 + 2 ^ 64 - G % 2 ^ 64) (by norm_num : (2 : Int) ^ 64 ≠ 0)
  zify [show (G % 2 ^ 64).toNat ≤ 2 ^ 64 by omega]
  rw [Int.toNat_of_nonneg e1, Int.toNat_of_nonneg e3, Int.toNat_of_nonneg e5]
  omega

/-- `offset[d % 5]` for `0 ≤ d`: `offK d` copies of `M1M2M3` (mod 2^64). -/
theorem off_get (P1 P2 P3 : UInt64) (hP1 : P1.toNat = 754974721) (hP2 : P2.toNat = 167772161)
    (hP3 : P3.toNat = 469762049) (d : Int) (hd : 0 ≤ d) :
    (Cpp.get (List.toArray [0, 0, P1 * P2 * P3, 2 * (P1 * P2 * P3), 3 * (P1 * P2 * P3)] : Array UInt64) (Cpp.mod d 5)).toNat =
      (offK d * (754974721 * 167772161 * 469762049) % 2 ^ 64).toNat := by
  have hM : (P1 * P2 * P3).toNat = 754974721 * 167772161 * 469762049 % 2 ^ 64 := by
    rw [UInt64.toNat_mul, UInt64.toNat_mul, hP1, hP2, hP3]
  rw [Cpp.mod, Int.tmod_eq_emod_of_nonneg hd]
  rw [Cpp.get_eq]
  unfold offK
  have h5 : d % 5 = 0 ∨ d % 5 = 1 ∨ d % 5 = 2 ∨ d % 5 = 3 ∨ d % 5 = 4 := by omega
  rcases h5 with h | h | h | h | h <;> rw [h]
  · rfl
  · rfl
  · simp only [show ((2 : Int)).toNat = 2 from rfl]; simp [hM]
  · simp only [show ((3 : Int)).toNat = 3 from rfl]; simp [UInt64.toNat_mul, hM]
  · simp only [show ((4 : Int)).toNat = 4 from rfl]; simp [UInt64.toNat_mul, hM]

theorem neg_fix (d0 : Int) (P1 : UInt64) (hP1 : P1.toNat = 754974721) (hb : -754974721 < d0 ∧ d0 < 0) :
    Cpp.toSigned 64 (UInt64.ofInt d0 + P1).toNat = d0 + 754974721 := by
  rw [UInt64.toNat_add, ofInt_toNat64, hP1]
  have e : d0 % 2 ^ 64 = d0 + 2 ^ 64 := by omega
  have e2 : ((d0 + 2 ^ 64).toNat + (754974721 : Nat)) % 2 ^ 64 = (d0 + 754974721).toNat := by omega
  rw [e, e2]
  rw [toSigned_small64 _ (by omega)]
  omega

/-- The loop body of `convolution_ll` returns `r`, in both branches of `if (diff < 0)`. -/
theorem ll_value (P1 P2 P3 : UInt64) (hP1 : P1.toNat = 754974721) (hP2 : P2.toNat = 167772161)
    (hP3 : P3.toNat = 469762049) (r : Int) (hr : -2 ^ 63 ≤ r ∧ r < 2 ^ 63) (i1 i2 i3 : Int)
    (hi1 : 0 ≤ i1 ∧ i1 < 754974721) (hi2 : 0 ≤ i2 ∧ i2 < 167772161) (hi3 : 0 ≤ i3 ∧ i3 < 469762049)
    (hd1 : (754974721 : Int) ∣ i1 * (167772161 * 469762049) - 1)
    (hd2 : (167772161 : Int) ∣ i2 * (754974721 * 469762049) - 1)
    (hd3 : (469762049 : Int) ∣ i3 * (754974721 * 167772161) - 1) :
    let x := 0 + UInt64.ofInt (r % 754974721) * UInt64.ofInt i1 % P1 * (P2 * P3) +
      UInt64.ofInt (r % 167772161) * UInt64.ofInt i2 % P2 * (P1 * P3) +
      UInt64.ofInt (r % 469762049) * UInt64.ofInt i3 % P3 * (P1 * P2)
    let d0 := r % 754974721 - Cpp.toSigned 64 x.toNat % Cpp.toSigned 64 P1.toNat
    let off : Array UInt64 := List.toArray [0, 0, P1 * P2 * P3, 2 * (P1 * P2 * P3), 3 * (P1 * P2 * P3)]
    (d0 < 0 → Cpp.toSigned 64 (x - Cpp.get off (Cpp.mod (Cpp.toSigned 64 (UInt64.ofInt d0 + P1).toNat) 5)).toNat = r) ∧
    (¬ d0 < 0 → Cpp.toSigned 64 (x - Cpp.get off (Cpp.mod d0 5)).toNat = r) := by
  intro x d0 off
  have core := crt_core r hr i1 i2 i3 hi1 hi2 hi3 hd1 hd2 hd3
  simp only at core
  set X := (r % 754974721 * i1 % 754974721) * (167772161 * 469762049) +
      (r % 167772161 * i2 % 167772161) * (754974721 * 469762049) +
      (r % 469762049 * i3 % 469762049) * (754974721 * 167772161) with hXdef
  -- x.toNat
  have hm23 : (P2 * P3).toNat = 167772161 * 469762049 := by rw [UInt64.toNat_mul, hP2, hP3]
  have hm13 : (P1 * P3).toNat = 754974721 * 469762049 := by rw [UInt64.toNat_mul, hP1, hP3]
  have hm12 : (P1 * P2).toNat = 754974721 * 167772161 := by rw [UInt64.toNat_mul, hP1, hP2]
  have T1 := term_toNat P1 (P2 * P3) 754974721 (167772161 * 469762049) hP1 hm23 (r % 754974721) i1
    (emod_bounds r 754974721 (by norm_num)) hi1 (by norm_num) (by norm_num)
  have T2 := term_toNat P2 (P1 * P3) 167772161 (754974721 * 469762049) hP2 hm13 (r % 167772161) i2
    (emod_bounds r 167772161 (by norm_num)) hi2 (by norm_num) (by norm_num)
  have T3 := term_toNat P3 (P1 * P2) 469762049 (754974721 * 167772161) hP3 hm12 (r % 469762049) i3
    (emod_bounds r 469762049 (by norm_num)) hi3 (by norm_num) (by norm_num)
  have hx : x.toNat = (X % 2 ^ 64).toNat := by
    simp only [x, UInt64.toNat_add, UInt64.toNat_zero, T1, T2, T3]
    rw [sum3_mod _ _ _ ?_ ?_ ?_]
    · congr 2
    all_goals exact Int.mul_nonneg (Int.emod_nonneg _ (by norm_num)) (by positivity)
  have hp1s : Cpp.toSigned 64 P1.toNat = 754974721 := by rw [hP1]; exact toSigned_small64 _ (by norm_num)
  set xs := Cpp.toSigned 64 (X % 2 ^ 64).toNat with hxsdef
  have hd0 : d0 = r % 754974721 - xs % 754974721 := by simp only [d0, hx, hp1s, hxsdef]
  have hr1 := emod_bounds r 754974721 (by norm_num)
  have hx1 := emod_bounds xs 754974721 (by norm_num)
  push_cast at hr1 hx1
  clear_value d0 xs X
  have fin : ∀ D : Int, 0 ≤ D → D = (if r % 754974721 - xs % 754974721 < 0 then
        r % 754974721 - xs % 754974721 + 754974721 else r % 754974721 - xs % 754974721) →
      Cpp.toSigned 64 (x - Cpp.get off (Cpp.mod D 5)).toNat = r := by
    intro D hD0 hD
    rw [sub_toNat64 x _ X _ hx (off_get P1 P2 P3 hP1 hP2 hP3 D hD0), hD]
    exact core
  clear core T1 T2 T3 hx hm23 hm13 hm12 hxsdef hXdef
  clear_value x off
  clear hd1 hd2 hd3
  constructor
  · intro hneg
    have hb : -754974721 < d0 ∧ d0 < 0 := by omega
    rw [neg_fix d0 P1 hP1 hb]
    exact fin _ (by omega) (by rw [if_pos (by omega)]; omega)
  · intro hnn
    exact fin _ (by omega) (by rw [if_neg (by omega)]; omega)

/-- `convolution_ll` with the three moduli as parameters: the `mvcgen` proof of the model with the literal moduli
in its `let`s makes the kernel unfold the 64-bit literals digit by digit; the parametric copy avoids it. -/
def ll_param (P1 P2 P3 : UInt64) [Cpp.TemplateConstraint ((2 : UInt32) ≤ (167772161 : UInt32))] [Cpp.TemplateConstraint ((2 : UInt32) ≤ (469762049 : UInt32))] [Cpp.TemplateConstraint ((2 : UInt32) ≤ (754974721 : UInt32))] [Inhabited (cp.ModInt (167772161 : UInt32))] [Inhabited (cp.ModInt (469762049 : UInt32))] [Inhabited (cp.ModInt (754974721 : UInt32))] [Inhabited Int] [One (cp.ModInt (167772161 : UInt32))] [One (cp.ModInt (469762049 : UInt32))] [One (cp.ModInt (754974721 : UInt32))] [NatCast (cp.ModInt (167772161 : UInt32))] [NatCast (cp.ModInt (469762049 : UInt32))] [NatCast (cp.ModInt (754974721 : UInt32))] [NatCast Int] [IntCast (cp.ModInt (167772161 : UInt32))] [IntCast (cp.ModInt (469762049 : UInt32))] [IntCast (cp.ModInt (754974721 : UInt32))] [Add (cp.ModInt (167772161 : UInt32))] [Add (cp.ModInt (469762049 : UInt32))] [Add (cp.ModInt (754974721 : UInt32))] [Sub (cp.ModInt (167772161 : UInt32))] [Sub (cp.ModInt (469762049 : UInt32))] [Sub (cp.ModInt (754974721 : UInt32))] [Mul (cp.ModInt (167772161 : UInt32))] [Mul (cp.ModInt (469762049 : UInt32))] [Mul (cp.ModInt (754974721 : UInt32))] [Cpp.Conv Int (cp.ModInt (167772161 : UInt32))] [Cpp.Conv Int (cp.ModInt (469762049 : UInt32))] [Cpp.Conv Int (cp.ModInt (754974721 : UInt32))] [Cpp.Method0 "get" (cp.ModInt (167772161 : UInt32)) UInt32] [Cpp.Method0 "get" (cp.ModInt (469762049 : UInt32)) UInt32] [Cpp.Method0 "get" (cp.ModInt (754974721 : UInt32)) UInt32] [Cpp.Method0 "inv" (cp.ModInt (167772161 : UInt32)) (cp.ModInt (167772161 : UInt32))] [Cpp.Method0 "inv" (cp.ModInt (469762049 : UInt32)) (cp.ModInt (469762049 : UInt32))] [Cpp.Method0 "inv" (cp.ModInt (754974721 : UInt32)) (cp.ModInt (754974721 : UInt32))] [Cpp.Method1 "pow" (cp.ModInt (167772161 : UInt32)) UInt32 (cp.ModInt (167772161 : UInt32))] [Cpp.Method1 "pow" (cp.ModInt (469762049 : UInt32)) UInt32 (cp.ModInt (469762049 : UInt32))] [Cpp.Method1 "pow" (cp.ModInt (754974721 : UInt32)) UInt32 (cp.ModInt (754974721 : UInt32))] [Cpp.StaticCall "mod" (cp.ModInt (167772161 : UInt32)) UInt32] [Cpp.StaticCall "mod" (cp.ModInt (469762049 : UInt32)) UInt32] [Cpp.StaticCall "mod" (cp.ModInt (754974721 : UInt32)) UInt32] (a : (Array Int)) (b : (Array Int)) : Cpp.M (Array Int) := do
  Cpp.tick
  let mut a := a
  let mut b := b
  let mut n : Int := (Cpp.size a)
  let mut m : Int := (Cpp.size b)
  if ((!(decide (n ≠ 0))) || (!(decide (m ≠ 0)))) then
    return ([] : List Int).toArray
  let mut MOD1 : UInt64 := P1
  let mut MOD2 : UInt64 := P2
  let mut MOD3 : UInt64 := P3
  let mut M2M3 : UInt64 := (MOD2 * MOD3)
  let mut M1M3 : UInt64 := (MOD1 * MOD3)
  let mut M1M2 : UInt64 := (MOD1 * MOD2)
  let mut M1M2M3 : UInt64 := ((MOD1 * MOD2) * MOD3)
  let t1 ← cp.inv_gcd (Cpp.toSigned 64 (MOD2 * MOD3).toNat) (Cpp.toSigned 64 MOD1.toNat)
  let mut i1 : UInt64 := (UInt64.ofInt t1.2)
  let t2 ← cp.inv_gcd (Cpp.toSigned 64 (MOD1 * MOD3).toNat) (Cpp.toSigned 64 MOD2.toNat)
  let mut i2 : UInt64 := (UInt64.ofInt t2.2)
  let t3 ← cp.inv_gcd (Cpp.toSigned 64 (MOD1 * MOD2).toNat) (Cpp.toSigned 64 MOD3.toNat)
  let mut i3 : UInt64 := (UInt64.ofInt t3.2)
  let mut MAX_AB_BIT : Int := 24
  Cpp.check (decide (((n + m) - 1) ≤ (Cpp.shl 1 MAX_AB_BIT)))
  let t4 ← cp.convolution_vec_vec (mod := (754974721 : UInt32)) a b
  let mut c1 : (Array Int) := t4
  let t5 ← cp.convolution_vec_vec (mod := (167772161 : UInt32)) a b
  let mut c2 : (Array Int) := t5
  let t6 ← cp.convolution_vec_vec (mod := (469762049 : UInt32)) a b
  let mut c3 : (Array Int) := t6
  let t7 := ((n + m) - 1)
  Cpp.tickN t7.toNat
  let mut c : (Array Int) := (Cpp.replicate t7 (0 : Int))
  for i in (Cpp.range 0 ((n + m) - 1)) do
    Cpp.tick
    let mut x : UInt64 := (0 : UInt64)
    x := (x + ((((UInt64.ofInt (Cpp.get c1 i)) * i1) % MOD1) * M2M3))
    x := (x + ((((UInt64.ofInt (Cpp.get c2 i)) * i2) % MOD2) * M1M3))
    x := (x + ((((UInt64.ofInt (Cpp.get c3 i)) * i3) % MOD3) * M1M2))
    let t8 ← cp.safe_mod (Cpp.toSigned 64 x.toNat) (Cpp.toSigned 64 MOD1.toNat)
    let mut diff : Int := ((Cpp.get c1 i) - t8)
    if (decide (diff < 0)) then
      diff := (Cpp.toSigned 64 ((UInt64.ofInt diff) + MOD1).toNat)
    let mut offset : (Array UInt64) := ([(0 : UInt64), (0 : UInt64), M1M2M3, ((2 : UInt64) * M1M2M3), ((3 : UInt64) * M1M2M3)] : List UInt64).toArray
    x := (x - (Cpp.get offset (Cpp.mod diff 5)))
    c := (Cpp.set c i (Cpp.toSigned 64 x.toNat))
  let t9 := c
  Cpp.tickN t9.size
  return t9

theorem ll_param_eq (a b : Array Int) : cp.convolution_ll a b = ll_param 754974721 167772161 469762049 a b := rfl

theorem ll_param_spec (P1 P2 P3 : UInt64) (hP1 : P1.toNat = 754974721) (hP2 : P2.toNat = 167772161)
    (hP3 : P3.toNat = 469762049) (a b : Array Int) (hN : 1 ≤ a.size → 1 ≤ b.size → a.size + b.size - 1 ≤ 2 ^ 24)
    (hfit : ∀ k, k < a.size + b.size - 1 → -2 ^ 63 ≤ iconv a b k ∧ iconv a b k < 2 ^ 63) (t : Nat) :
    ⦃fun k => ⌜k = t⌝⦄ ll_param P1 P2 P3 a b
    ⦃⇓ r k => ⌜r.size = (if a.size = 0 ∨ b.size = 0 then 0 else a.size + b.size - 1) ∧
      (∀ k', k' < r.size → r[k']! = iconv a b k') ∧
      k ≤ t + 100000 + 4500 * 1392508931 + 9 * ((4 * Cpp.bitCeil (a.size + b.size - 1) + 4) *
        Nat.log2 (Cpp.bitCeil (a.size + b.size - 1))) + 15 * Cpp.bitCeil (a.size + b.size - 1) +
        215 * (a.size + b.size + 1)⌝⦄ := by
  have hs1 : Cpp.toSigned 64 P1.toNat = 754974721 := by rw [hP1]; exact toSigned_small64 _ (by norm_num)
  have hs2 : Cpp.toSigned 64 P2.toNat = 167772161 := by rw [hP2]; exact toSigned_small64 _ (by norm_num)
  have hs3 : Cpp.toSigned 64 P3.toNat = 469762049 := by rw [hP3]; exact toSigned_small64 _ (by norm_num)
  have hs23 : Cpp.toSigned 64 (P2 * P3).toNat = 167772161 * 469762049 := by
    rw [UInt64.toNat_mul, hP2, hP3]; exact toSigned_small64 _ (by norm_num)
  have hs13 : Cpp.toSigned 64 (P1 * P3).toNat = 754974721 * 469762049 := by
    rw [UInt64.toNat_mul, hP1, hP3]; exact toSigned_small64 _ (by norm_num)
  have hs12 : Cpp.toSigned 64 (P1 * P2).toNat = 754974721 * 167772161 := by
    rw [UInt64.toNat_mul, hP1, hP2]; exact toSigned_small64 _ (by norm_num)
  mvcgen [ll_param, InvGcd.inv_gcd_spec, vv_p1, vv_p2, vv_p3]
  case inv1 =>
    rename_i _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ K3 _ _
    exact ⇓⟨xs, arr⟩ k => ⌜arr.size = a.size + b.size - 1 ∧
      (∀ j, j < a.size + b.size - 1 → arr[j]! = if j < xs.prefix.length then iconv a b j else 0) ∧
      k ≤ K3 + (a.size + b.size - 1) + 2 * xs.prefix.length⌝
  case vc1.isTrue =>
    rename_i k0 hk0 _ _ hemp
    simp +zetaDelta only [Cpp.size, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_not,
      Int.natCast_eq_zero] at hemp
    have hc : a.size = 0 ∨ b.size = 0 := hemp
    simp only [List.size_toArray, List.length_nil, if_pos hc]
    refine ⟨trivial, fun i hi => absurd hi (by simp), by omega⟩
  case vc2.hb => rw [hs1]; norm_num
  case vc3.hb' => rw [hs1]; norm_num
  case vc4.hb => rw [hs2]; norm_num
  case vc5.hb' => rw [hs2]; norm_num
  case vc6.hb => rw [hs3]; norm_num
  case vc7.hb' => rw [hs3]; norm_num
  case vc11.hm => rw [hs1]; norm_num
  case vc8.hdiv =>
    intro ha hb
    rw [show (754974721 : UInt32).toNat - 1 = 2 ^ 24 * 45 from rfl]
    exact bitCeil_dvd _ (hN ha hb) 45
  case vc9.hdiv =>
    intro ha hb
    rw [show (167772161 : UInt32).toNat - 1 = 2 ^ 24 * 10 from rfl]
    exact bitCeil_dvd _ (hN ha hb) 10
  case vc10.hdiv =>
    intro ha hb
    rw [show (469762049 : UInt32).toNat - 1 = 2 ^ 24 * 28 from rfl]
    exact bitCeil_dvd _ (hN ha hb) 28
  case vc12.step.isTrue =>
    rename_i _ _ _ _ hne M23 M13 M12 M123 g1 i1v _ hg1 g2 i2v _ hg2 g3 i3v _ hg3 hchk c1 _ hc1 c2 _ hc2 c3 _ K3 hc3 _ pref cur _ hs arr k hinv x3v x2v x1v d1v _ hneg dv offv xv cv
    obtain ⟨hsz, hv, hk⟩ := hinv
    dsimp only at hsz hv hk ⊢
    have htk : k + 1 + 1 ≤ K3 + (a.size + b.size - 1) + 2 * (pref.length + 1) := by omega
    clear hk
    obtain ⟨ha1, hb1⟩ := nonempty_of a b hne
    have hcur := range_cursor hs
    have hpl := range_prefix_length hs
    simp +zetaDelta only [Cpp.size, sub_zero, zero_add] at hcur hpl
    have hL : pref.length < a.size + b.size - 1 := by omega
    have hcurL : cur.toNat = pref.length := by omega
    have hN1 : ¬(a.size = 0 ∨ b.size = 0) := by omega
    obtain ⟨hs1', hv1, _⟩ := hc1
    obtain ⟨hs2', hv2, _⟩ := hc2
    obtain ⟨hs3', hv3, _⟩ := hc3
    rw [if_neg hN1] at hs1' hs2' hs3'
    have hget1 : Cpp.get c1 cur = iconv a b pref.length % 754974721 := by
      rw [Cpp.get_eq, hcurL, hv1 _ (by omega), conv_val_iconv]; rfl
    have hget2 : Cpp.get c2 cur = iconv a b pref.length % 167772161 := by
      rw [Cpp.get_eq, hcurL, hv2 _ (by omega), conv_val_iconv]; rfl
    have hget3 : Cpp.get c3 cur = iconv a b pref.length % 469762049 := by
      rw [Cpp.get_eq, hcurL, hv3 _ (by omega), conv_val_iconv]; rfl
    obtain ⟨hg1e, hg1a, hg1b, hg1d, _⟩ := hg1
    obtain ⟨hg2e, hg2a, hg2b, hg2d, _⟩ := hg2
    obtain ⟨hg3e, hg3a, hg3b, hg3d, _⟩ := hg3
    simp only [hs1, hs23] at hg1e hg1b hg1d
    simp only [hs2, hs13] at hg2e hg2b hg2d
    simp only [hs3, hs12] at hg3e hg3b hg3d
    have e1 : g1.1 = 1 := by rw [hg1e]; rfl
    have e2 : g2.1 = 1 := by rw [hg2e]; rfl
    have e3 : g3.1 = 1 := by rw [hg3e]; rfl
    rw [e1] at hg1b hg1d
    rw [e2] at hg2b hg2d
    rw [e3] at hg3b hg3d
    have key := ll_value P1 P2 P3 hP1 hP2 hP3 (iconv a b pref.length) (hfit _ hL) g1.2 g2.2 g3.2
      ⟨hg1a, by simpa using hg1b⟩ ⟨hg2a, by simpa using hg2b⟩ ⟨hg3a, by simpa using hg3b⟩ hg1d hg2d hg3d
    simp only at key
    have hval : Cpp.toSigned 64 xv.toNat = iconv a b pref.length := by
      simp only [xv, offv, dv, d1v, x1v, x2v, x3v, M23, M13, M12, M123, i1v, i2v, i3v, hget1, hget2, hget3] at hneg ⊢
      exact key.1 (by simpa using hneg)
    obtain ⟨r1, r2⟩ := fill_step arr (fun j => iconv a b j) _ _ hL hsz hv
    simp only [List.length_append, List.length_singleton, cv]
    rw [show cur = ((pref.length : Nat) : Int) by omega, hval]
    exact ⟨r1, r2, htk⟩
  case vc13.step.isFalse =>
    rename_i _ _ _ _ hne M23 M13 M12 M123 g1 i1v _ hg1 g2 i2v _ hg2 g3 i3v _ hg3 hchk c1 _ hc1 c2 _ hc2 c3 _ K3 hc3 _ pref cur _ hs arr k hinv x3v x2v x1v d1v _ hneg offv xv cv
    obtain ⟨hsz, hv, hk⟩ := hinv
    dsimp only at hsz hv hk ⊢
    have htk : k + 1 + 1 ≤ K3 + (a.size + b.size - 1) + 2 * (pref.length + 1) := by omega
    clear hk
    obtain ⟨ha1, hb1⟩ := nonempty_of a b hne
    have hcur := range_cursor hs
    have hpl := range_prefix_length hs
    simp +zetaDelta only [Cpp.size, sub_zero, zero_add] at hcur hpl
    have hL : pref.length < a.size + b.size - 1 := by omega
    have hcurL : cur.toNat = pref.length := by omega
    have hN1 : ¬(a.size = 0 ∨ b.size = 0) := by omega
    obtain ⟨hs1', hv1, _⟩ := hc1
    obtain ⟨hs2', hv2, _⟩ := hc2
    obtain ⟨hs3', hv3, _⟩ := hc3
    rw [if_neg hN1] at hs1' hs2' hs3'
    have hget1 : Cpp.get c1 cur = iconv a b pref.length % 754974721 := by
      rw [Cpp.get_eq, hcurL, hv1 _ (by omega), conv_val_iconv]; rfl
    have hget2 : Cpp.get c2 cur = iconv a b pref.length % 167772161 := by
      rw [Cpp.get_eq, hcurL, hv2 _ (by omega), conv_val_iconv]; rfl
    have hget3 : Cpp.get c3 cur = iconv a b pref.length % 469762049 := by
      rw [Cpp.get_eq, hcurL, hv3 _ (by omega), conv_val_iconv]; rfl
    obtain ⟨hg1e, hg1a, hg1b, hg1d, _⟩ := hg1
    obtain ⟨hg2e, hg2a, hg2b, hg2d, _⟩ := hg2
    obtain ⟨hg3e, hg3a, hg3b, hg3d, _⟩ := hg3
    simp only [hs1, hs23] at hg1e hg1b hg1d
    simp only [hs2, hs13] at hg2e hg2b hg2d
    simp only [hs3, hs12] at hg3e hg3b hg3d
    have e1 : g1.1 = 1 := by rw [hg1e]; rfl
    have e2 : g2.1 = 1 := by rw [hg2e]; rfl
    have e3 : g3.1 = 1 := by rw [hg3e]; rfl
    rw [e1] at hg1b hg1d
    rw [e2] at hg2b hg2d
    rw [e3] at hg3b hg3d
    have key := ll_value P1 P2 P3 hP1 hP2 hP3 (iconv a b pref.length) (hfit _ hL) g1.2 g2.2 g3.2
      ⟨hg1a, by simpa using hg1b⟩ ⟨hg2a, by simpa using hg2b⟩ ⟨hg3a, by simpa using hg3b⟩ hg1d hg2d hg3d
    simp only at key
    have hval : Cpp.toSigned 64 xv.toNat = iconv a b pref.length := by
      simp only [xv, offv, d1v, x1v, x2v, x3v, M23, M13, M12, M123, i1v, i2v, i3v, hget1, hget2, hget3] at hneg ⊢
      exact key.2 (by simpa using hneg)
    obtain ⟨r1, r2⟩ := fill_step arr (fun j => iconv a b j) _ _ hL hsz hv
    simp only [List.length_append, List.length_singleton, cv]
    rw [show cur = ((pref.length : Nat) : Int) by omega, hval]
    exact ⟨r1, r2, htk⟩
  case vc14.isFalse.post.success.post.success.post.success.isTrue.post.success.post.success.post.success.pre =>
    rename_i _ _ _ _ hne _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hchk _ _ _ _ _ _ _ _ K3 _ cv
    obtain ⟨ha1, hb1⟩ := nonempty_of a b hne
    simp +zetaDelta only [Cpp.size]
    rw [show (a.size : Int) + (b.size : Int) - 1 = ((a.size + b.size - 1 : Nat) : Int) by omega]
    refine ⟨by simp [Cpp.replicate], fun j hj => ?_, by simp⟩
    simp only [Cpp.replicate, Int.toNat_natCast, getElem!_def, Array.getElem?_replicate, if_pos hj]
    simp
  case vc15.isFalse.post.success.post.success.post.success.isTrue.post.success.post.success.post.success.post.success =>
    rename_i k0 hk0 _ _ hne _ _ _ _ g1 _ kg1 hg1 g2 _ kg2 hg2 g3 _ kg3 hg3 hchk c1 kc1 hc1 c2 kc2 hc2 c3 _ K3 hc3 _ res kf hres
    obtain ⟨ha1, hb1⟩ := nonempty_of a b hne
    have hN1 : ¬(a.size = 0 ∨ b.size = 0) := by omega
    obtain ⟨hsr, hvr, hkr⟩ := hres
    dsimp only at hsr hvr hkr
    simp +zetaDelta only [Cpp.size, range_length, sub_zero] at hvr hkr
    have e : ((a.size : Int) + (b.size : Int) - 1).toNat = a.size + b.size - 1 := by omega
    rw [e] at hvr hkr
    rw [if_neg hN1]
    refine ⟨hsr, fun k' hk' => by rw [hsr] at hk'; rw [hvr k' hk', if_pos hk'], ?_⟩
    have t1 := hg1.2.2.2.2
    have t2 := hg2.2.2.2.2
    have t3 := hg3.2.2.2.2
    have u1 := hc1.2.2
    have u2 := hc2.2.2
    have u3 := hc3.2.2
    clear hg1 hg2 hg3 hc1 hc2 hc3 hvr
    simp only [hs1, hs2, hs3, hs23, hs13, hs12] at t1 t2 t3
    have q1 := gcdCost_le (754974721 : Int).toNat ((167772161 * 469762049 : Int) % 754974721).toNat (by norm_num) (by omega)
    have q2 := gcdCost_le (167772161 : Int).toNat ((754974721 * 469762049 : Int) % 167772161).toNat (by norm_num) (by omega)
    have q3 := gcdCost_le (469762049 : Int).toNat ((754974721 * 167772161 : Int) % 469762049).toNat (by norm_num) (by omega)
    have w1 : UInt32.toNat 754974721 = 754974721 := rfl
    have w2 : UInt32.toNat 167772161 = 167772161 := rfl
    have w3 : UInt32.toNat 469762049 = 469762049 := rfl
    rw [w1] at u1
    rw [w2] at u2
    rw [w3] at u3
    rw [hsr]
    omega
  case vc17.isFalse.post.success.post.success.post.success.isFalse =>
    rename_i _ _ _ _ hne _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hchk
    exfalso
    obtain ⟨ha1, hb1⟩ := nonempty_of a b hne
    have := hN ha1 hb1
    apply hchk
    simp +zetaDelta only [Cpp.size, decide_eq_true_eq]
    unfold Cpp.shl
    norm_num
    omega
  all_goals trivial

theorem convolution_ll_spec (a b : Array Int) (hN : 1 ≤ a.size → 1 ≤ b.size → a.size + b.size - 1 ≤ 2 ^ 24)
    (hfit : ∀ k, k < a.size + b.size - 1 → -2 ^ 63 ≤ iconv a b k ∧ iconv a b k < 2 ^ 63) (t : Nat) :
    ⦃fun k => ⌜k = t⌝⦄ cp.convolution_ll a b
    ⦃⇓ r k => ⌜r.size = (if a.size = 0 ∨ b.size = 0 then 0 else a.size + b.size - 1) ∧
      (∀ k', k' < r.size → r[k']! = iconv a b k') ∧
      k ≤ t + 100000 + 4500 * 1392508931 + 9 * ((4 * Cpp.bitCeil (a.size + b.size - 1) + 4) *
        Nat.log2 (Cpp.bitCeil (a.size + b.size - 1))) + 15 * Cpp.bitCeil (a.size + b.size - 1) +
        215 * (a.size + b.size + 1)⌝⦄ := by
  rw [ll_param_eq]
  exact ll_param_spec _ _ _ rfl rfl rfl a b hN hfit t

end Proofs.Cpp.Convolution
