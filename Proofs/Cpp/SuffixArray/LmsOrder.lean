import Proofs.Cpp.SuffixArray.Lms
import Proofs.Cpp.SuffixArray.BucketOrder
import Proofs.Cpp.SuffixArray.Reduction

open Proofs.Cpp Proofs.Cpp.CommonPrefix Proofs.Cpp.SuffixOrder

namespace Proofs.Cpp.SuffixArray

theorem same_lms_types {s : Array Int} {a ae b be : Int} (heq : SameLMS s a ae b be)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hae : ae < size s) (hbe : be < size s)
    (has : IsS s ae) (hbs : IsS s be)
    (hp : ∀ i, 0 ≤ i → i < size s - 1 → 0 < get s i)
    (hz : get s (size s - 1) = 0) :
    ∀ k, 0 ≤ k → k ≤ ae - a → (IsS s (a + k) ↔ IsS s (b + k)) := by
  obtain ⟨hsize, heq⟩ := heq
  have walk (d : Nat) (hd : (d : Int) ≤ ae - a) :
      IsS s (ae - (d : Int)) ↔ IsS s (be - (d : Int)) := by
    induction d with
    | zero => simpa using iff_of_true has hbs
    | succ d ih =>
      let k := ae - a - ((d + 1 : Nat) : Int)
      have h0 : 0 ≤ k := by dsimp [k]; omega
      have hmax : k + 1 ≤ ae - a := by dsimp [k]; omega
      have haidx : ae - ((d + 1 : Nat) : Int) = a + k := by dsimp [k]; omega
      have hbidx : be - ((d + 1 : Nat) : Int) = b + k := by dsimp [k]; omega
      rw [haidx, hbidx, IsS.next (i := a + k) (by omega) (by omega) hp hz,
        IsS.next (i := b + k) (by omega) (by omega) hp hz]
      have hfirst := heq k h0 (by omega)
      have hnext := heq (k + 1) (by omega) hmax
      rw [← add_assoc, ← add_assoc] at hnext
      rw [hfirst, hnext]
      have ih' := ih (by omega)
      rw [show ae - (d : Int) = a + k + 1 by dsimp [k]; omega,
          show be - (d : Int) = b + k + 1 by dsimp [k]; omega] at ih'
      rw [ih']
  intro k hk hmax
  let d := (ae - a - k).toNat
  have hd : (d : Int) = ae - a - k := by dsimp [d]; omega
  have h := walk d (by omega)
  rwa [hd, show ae - (ae - a - k) = a + k by omega,
     show be - (ae - a - k) = b + k by omega] at h

/-- An LMS substring cannot be a proper prefix of another in the
alphabet of pairs consisting of a symbol and its S/L type. -/
theorem no_typed_lms_prefix {s : Array Int} {a ae b be : Int}
    (_ha : LMS s a) (hb : LMS s b) (hend : LMS s ae)
    (hae : a ≤ ae) (hbe : be < size s)
    (hae_last : ae = a → a = size s - 1)
    (hbetween : ∀ i, b < i → i < be → ¬LMS s i)
    (hp : ∀ i, 0 ≤ i → i < size s - 1 → 0 < get s i)
    (hz : get s (size s - 1) = 0)
    (hshort : ae - a < be - b)
    (hletters : ∀ d, 0 ≤ d → d ≤ ae - a → get s (a + d) = get s (b + d))
    (htypes : ∀ d, 0 ≤ d → d ≤ ae - a → (IsS s (a + d) ↔ IsS s (b + d))) : False := by
  by_cases he : ae = a
  · have heq := hletters 0 (by omega) (by omega)
    simp only [add_zero] at heq
    rw [hae_last he, hz] at heq
    have hpos := hp b (by have := hb.1; omega) (by omega)
    omega
  · let d := ae - a
    have hbefore := htypes (d - 1) (by dsimp [d]; omega) (by omega)
    have hafter := htypes d (by dsimp [d]; omega) (by rfl)
    rw [show a + (d - 1) = ae - 1 by dsimp [d]; omega,
        show b + (d - 1) = b + d - 1 by omega] at hbefore
    rw [show a + d = ae by dsimp [d]; omega] at hafter
    have hL : ¬IsS s (b + d - 1) := fun h => hend.2.2.1 (hbefore.mpr h)
    have hS := hafter.mp hend.2.2.2
    exact hbetween (b + d) (by dsimp [d]; omega) (by dsimp [d]; omega)
      ⟨by have := hb.1; dsimp [d]; omega, by dsimp [d]; omega, hL, hS⟩

theorem typed_difference {s : Array Int} {i j k : Int}
    (hmatch : Matches s i j k) (hi : i + k < size s) (hj : j + k < size s)
    (hp : ∀ i, 0 ≤ i → i < size s - 1 → 0 < get s i)
    (hz : get s (size s - 1) = 0)
    (hcmp : get s (i + k) < get s (j + k) ∨
      (get s (i + k) = get s (j + k) ∧ ¬ IsS s (i + k) ∧ IsS s (j + k))) :
    SuffixLT s i j := by
  have h0 := hmatch.1
  have h1 := hmatch.2.1
  have hk := hmatch.2.2.1
  apply prepend_match hmatch
  rcases hcmp with hlt | ⟨e, hL, hS⟩
  · exact suffix_symbol (by omega) hi (by omega) hj hlt
  · exact L_before_S (by omega) hi (by omega) hj hp hz e hL hS

theorem same_lms_to_successor {s : Array Int} {a ae b be : Int}
    (heq : SameLMS s a ae b be) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hae : a < ae) (hbe : b < be) (hea : ae < size s) (heb : be < size s) :
    ∃ k, 0 < k ∧ Matches s a b k ∧ ae = a + k ∧ be = b + k := by
  refine ⟨ae - a, by omega, ⟨ha, hb, by omega, by omega, ?_, ?_⟩, by omega, ?_⟩
  · have h := heq.1
    omega
  · intro d h0 hd
    exact heq.2 d h0 (by omega)
  · have h := heq.1
    omega

end Proofs.Cpp.SuffixArray
