import Proofs.Cpp.SuffixArray.Order
import Proofs.Cpp.LcpArray

open Proofs.Cpp Proofs.Cpp.SuffixOrder

namespace Proofs.Cpp.SuffixArray

open Proofs.Cpp.LcpArray (Inverse)

theorem rank_lt_iff {s sa rank : Array Int} {i j : Int} (valid : Valid s sa)
    (inv : Inverse sa rank (size s)) (hi : 0 ≤ i) (hin : i < size s) (hj : 0 ≤ j) (hjn : j < size s) :
    get rank i < get rank j ↔ SuffixLT s i j := by
  constructor
  · intro hr
    obtain ⟨hri, _, e⟩ := inv.lookup valid hi hin
    obtain ⟨_, hrj, f⟩ := inv.lookup valid hj hjn
    have h := valid.sorted _ _ hri hr hrj
    simpa [e, f] using h
  · exact LcpArray.Valid.rank_order valid inv hi hin hj hjn

theorem rank_of_L_predecessor {s sa rank : Array Int} {i : Int}
    (valid : Valid s sa) (inv : Inverse sa rank (size s))
    (hi : 0 ≤ i) (hin : i + 1 < size s) (hL : ¬IsS s i) :
    get rank (i + 1) < get rank i :=
  (rank_lt_iff valid inv (by omega) hin hi (by omega)).mpr (L_decreases hi hin hL)

theorem rank_of_S_predecessor {s sa rank : Array Int} {i : Int}
    (valid : Valid s sa) (inv : Inverse sa rank (size s))
    (hi : 0 ≤ i) (hin : i + 1 < size s) (hS : IsS s i) :
    get rank i < get rank (i + 1) := by
  apply (rank_lt_iff valid inv hi (by omega) (by omega) hin).mpr
  exact hS.resolve_left (by omega)

theorem equal_symbols_induce_order {s sa rank : Array Int} {i j : Int}
    (valid : Valid s sa) (inv : Inverse sa rank (size s))
    (hi : 0 ≤ i) (hin : i + 1 < size s) (hj : 0 ≤ j) (hjn : j + 1 < size s)
    (hsame : get s i = get s j) :
    get rank i < get rank j ↔ get rank (i + 1) < get rank (j + 1) := by
  rw [rank_lt_iff valid inv hi (by omega) hj (by omega),
      rank_lt_iff valid inv (by omega) hin (by omega) hjn]
  exact ⟨fun h => h.shift (by omega) hsame, suffix_prepend hi hj hsame⟩

theorem first_symbol_mono {s : Array Int} {i j : Int}
    (hi : i < size s) (horder : SuffixLT s i j) :
    get s i ≤ get s j := by
  obtain ⟨k, hm, he⟩ := horder
  have hk := hm.2.2.1
  by_cases e : k = 0
  · subst k
    simp only [add_zero] at he
    rcases he with ⟨h, _⟩ | ⟨_, _, h⟩
    · omega
    · exact le_of_lt h
  · have he' := hm.2.2.2.2.2 0 (by omega) (by omega)
    simpa only [add_zero] using le_of_eq he'

theorem first_type_mono {s : Array Int} {i j : Int}
    (hi : 0 ≤ i) (hin : i < size s) (hj : 0 ≤ j) (hjn : j < size s)
    (hp : ∀ i, 0 ≤ i → i < size s - 1 → 0 < get s i)
    (hz : get s (size s - 1) = 0)
    (hsame : get s i = get s j) (horder : SuffixLT s i j) :
    IsS s i → IsS s j := by
  intro hS
  by_contra! hL
  exact horder.asymm (L_before_S hj hjn hi hin hp hz hsame.symm hL hS)

end Proofs.Cpp.SuffixArray
