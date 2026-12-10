import Proofs.Cpp.Prelude

/-! # `std::map` with the default comparison (docs/translation.md)

A map is the list of its (key, value) pairs in increasing order of the key. An iterator is a position in the list
(`Int`); the end iterator is the length. -/

namespace Proofs.Cpp

abbrev OMap (K V : Type) := List (K × V)

def omapLookupCost (n : Nat) : Nat := 1 + Nat.log2 (n + 1)

/-- `m.end()`. -/
def omapEnd {K V : Type} (m : OMap K V) : Int := (m.length : Int)

/-- `m.upper_bound(k)`: the first position whose key is greater than `k`. -/
def omapUpper {K V : Type} (less : K → K → Bool) (m : OMap K V) (k : K) : M Int := do
  tickN (omapLookupCost m.length)
  return ((m.findIdx (fun p => less k p.1) : Nat) : Int)

/-- `m.lower_bound(k)`: the first position whose key is not less than `k`. -/
def omapLower {K V : Type} (less : K → K → Bool) (m : OMap K V) (k : K) : M Int := do
  tickN (omapLookupCost m.length)
  return ((m.findIdx (fun p => !(less p.1 k)) : Nat) : Int)

/-- `it->first`. -/
def omapFirst {K V : Type} [Inhabited K] [Inhabited V] (m : OMap K V) (it : Int) : K := (m[it.toNat]!).1

/-- `it->second`. -/
def omapSecond {K V : Type} [Inhabited K] [Inhabited V] (m : OMap K V) (it : Int) : V := (m[it.toNat]!).2

/-- `it = m.erase(it)`: the following element moves to the same position. -/
def omapErase {K V : Type} (m : OMap K V) (it : Int) : M (OMap K V) := do
  tick
  return m.eraseIdx it.toNat

def omapPut {K V : Type} (less : K → K → Bool) (k : K) (v : V) : OMap K V → OMap K V
  | [] => [(k, v)]
  | p :: m =>
    if less k p.1 then (k, v) :: p :: m
    else if less p.1 k then p :: omapPut less k v m
    else (p.1, v) :: m

/-- `m[k] = v`. -/
def omapSet {K V : Type} (less : K → K → Bool) (m : OMap K V) (k : K) (v : V) : M (OMap K V) := do
  tickN (omapLookupCost m.length)
  return omapPut less k v m

end Proofs.Cpp
