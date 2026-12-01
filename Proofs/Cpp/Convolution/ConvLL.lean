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

set_option maxHeartbeats 400000 in
theorem ll_param_spec (P1 P2 P3 : UInt64) (hP1 : P1.toNat = 754974721) (hP2 : P2.toNat = 167772161)
    (hP3 : P3.toNat = 469762049) (a b : Array Int) (hN : 1 ≤ a.size → 1 ≤ b.size → a.size + b.size - 1 ≤ 2 ^ 24)
    (hfit : ∀ k, k < a.size + b.size - 1 → -2 ^ 63 ≤ iconv a b k ∧ iconv a b k < 2 ^ 63) (t : Nat) :
    ⦃fun k => ⌜k = t⌝⦄ ll_param P1 P2 P3 a b
    ⦃⇓ r k => ⌜r.size = (if a.size = 0 ∨ b.size = 0 then 0 else a.size + b.size - 1) ∧
      (∀ k', k' < r.size → r[k']! = iconv a b k')⌝⦄ := by
  mvcgen [ll_param, InvGcd.inv_gcd_spec, vv_p1, vv_p2, vv_p3]
  all_goals trace_state
  all_goals sorry

theorem convolution_ll_spec (a b : Array Int) (hN : 1 ≤ a.size → 1 ≤ b.size → a.size + b.size - 1 ≤ 2 ^ 24)
    (hfit : ∀ k, k < a.size + b.size - 1 → -2 ^ 63 ≤ iconv a b k ∧ iconv a b k < 2 ^ 63) (t : Nat) :
    ⦃fun k => ⌜k = t⌝⦄ cp.convolution_ll a b
    ⦃⇓ r k => ⌜r.size = (if a.size = 0 ∨ b.size = 0 then 0 else a.size + b.size - 1) ∧
      (∀ k', k' < r.size → r[k']! = iconv a b k')⌝⦄ := by
  sorry

end Proofs.Cpp.Convolution
