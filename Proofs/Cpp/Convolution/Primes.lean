import Mathlib.Data.Nat.Prime.Defs
import Proofs.Cpp.Lib.PrimeCertificate

/-! # The three NTT moduli of `convolution_ll` are prime (balanced trial-division certificates) -/

namespace Proofs.Cpp.Convolution

open Proofs.Cpp.PrimeCertificate

theorem prime_of_isPrime (p : Nat) (h : Proofs.Fermat.IsPrime p) : p.Prime := Nat.prime_def.2 h

theorem prime_754974721 : (754974721 : Nat).Prime := by
  apply prime_of_isPrime
  apply prime_of_oddChecks 754974721 14 (by decide) (by decide) (by decide)
  decide

theorem prime_167772161 : (167772161 : Nat).Prime := by
  apply prime_of_isPrime
  apply prime_of_oddChecks 167772161 13 (by decide) (by decide) (by decide)
  decide

theorem prime_469762049 : (469762049 : Nat).Prime := by
  apply prime_of_isPrime
  apply prime_of_oddChecks 469762049 14 (by decide) (by decide) (by decide)
  decide

end Proofs.Cpp.Convolution
