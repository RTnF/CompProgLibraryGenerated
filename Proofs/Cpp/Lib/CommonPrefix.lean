import Proofs.Cpp.Lib.Basic

/-! Common prefixes of suffixes, with the bounds needed for array access. -/

open Proofs.Cpp

namespace Proofs.Cpp.CommonPrefix

variable {T : Type} [Inhabited T]

def Matches (s : Array T) (i j h : Int) : Prop :=
  0 ≤ i ∧ 0 ≤ j ∧ 0 ≤ h ∧ i + h ≤ size s ∧ j + h ≤ size s ∧
    ∀ k, 0 ≤ k → k < h → get s (i + k) = get s (j + k)

def Longest (s : Array T) (i j h : Int) : Prop :=
  Matches s i j h ∧
    (i + h = size s ∨ j + h = size s ∨ get s (i + h) ≠ get s (j + h))

theorem get_set_at {z : Array Int} {i x : Int} (hi0 : 0 ≤ i) (hin : i < size z) :
    get (set z i x) i = x := by
  have hi : i.toNat < z.size := by unfold size at hin; omega
  simpa [get] using getElemBang_set z i x i.toNat hi

theorem get_set_other {z : Array Int} {i j x : Int}
    (hi : 0 ≤ i) (hin : i < size z) (hj : 0 ≤ j) (hne : j ≠ i) :
    get (set z i x) j = get z j := by
  have hi' : i.toNat < z.size := by unfold size at hin; omega
  have : j.toNat ≠ i.toNat := by omega
  simpa [get, this] using getElemBang_set z i x j.toNat hi'

theorem Matches.zero (s : Array T) {i j : Int}
    (hi : 0 ≤ i) (hj : 0 ≤ j) (hi' : i ≤ size s) (hj' : j ≤ size s) :
    Matches s i j 0 := by
  refine ⟨hi, hj, by omega, by omega, by omega, ?_⟩
  intro k hk hk'
  omega

theorem Matches.extend {s : Array T} {i j h : Int} (hm : Matches s i j h)
    (hi : i + h < size s) (hj : j + h < size s)
    (he : get s (i + h) = get s (j + h)) :
    Matches s i j (h + 1) := by
  rcases hm with ⟨h0i, h0j, h0h, _, _, hEq⟩
  refine ⟨h0i, h0j, by omega, by omega, by omega, ?_⟩
  intro k hk hk'
  by_cases hkh : k < h
  · exact hEq k hk hkh
  · rwa [show k = h by omega]

theorem Longest.upper {s : Array T} {i j h k : Int}
    (hl : Longest s i j h) (hm : Matches s i j k) : k ≤ h := by
  rcases hl with ⟨⟨_, _, hh, _, _, _⟩, he⟩
  rcases hm with ⟨_, _, _, hi, hj, heq⟩
  by_contra! hlt
  rcases he with e | e | e
  · omega
  · omega
  · exact e (heq h hh hlt)

theorem array_ext_int {a b : Array Int} (hs : size a = size b)
    (he : ∀ i, 0 ≤ i → i < size b → get a i = get b i) : a = b := by
  have hsz : a.size = b.size := by simpa [size] using hs
  apply Array.ext hsz
  intro k ha hb
  have := he (k : Int) (by omega) (by simpa [size] using hb)
  simpa [get, getElem!_pos, ha, hb] using this

end Proofs.Cpp.CommonPrefix
