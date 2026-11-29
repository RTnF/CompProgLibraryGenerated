import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card
import Proofs.Cpp.SuffixArray.SeedPlan

namespace Proofs.Cpp.SuffixArray

/-- If the scan visits the destinations of this bucket in order and the
bucket has no missing destination before the current one, the number of
earlier writes is the current destination's offset from the bucket head.
Apply the same theorem in reflected coordinates for the reverse scan. -/
theorem bucket_rank_from_scan {eligible : Nat → Prop} [DecidablePred eligible]
    {dest : Nat → Nat} {n p start : Nat} (hp : p < n) (hgood : eligible p)
    (hstart : ∀ q, q < n → eligible q → start ≤ dest q)
    (hstrict : ∀ q r, q < r → r < n → eligible q → eligible r → dest q < dest r)
    (hcover : ∀ d, start ≤ d → d < dest p → ∃ q, q < n ∧ eligible q ∧ dest q = d) :
    ((Finset.range p).filter eligible).card = dest p - start := by
  let scanned := (Finset.range p).filter eligible
  let window := Finset.Ico start (dest p)
  have hmem : ∀ q, q ∈ scanned ↔ q < p ∧ eligible q := by
    intro q
    simp [scanned]
  have hd : scanned.card = window.card := by
    apply Finset.card_bij (fun q _ => dest q)
    · intro q hq
      obtain ⟨hq', hq''⟩ := (hmem q).mp hq
      exact Finset.mem_Ico.mpr ⟨hstart q (by omega) hq'', hstrict q p hq' hp hq'' hgood⟩
    · intro q hq r hr he
      obtain ⟨hq', hq''⟩ := (hmem q).mp hq
      obtain ⟨hr', hr''⟩ := (hmem r).mp hr
      rcases lt_trichotomy q r with h | h | h
      · have hlt := hstrict q r h (by omega) hq'' hr''
        omega
      · exact h
      · have hlt := hstrict r q h (by omega) hr'' hq''
        omega
    · intro d hd
      obtain ⟨hs, he⟩ := Finset.mem_Ico.mp hd
      obtain ⟨q, hq, hq', e⟩ := hcover d hs he
      have hin : q < p := by
        by_contra! hge
        by_cases hqe : q = p
        · subst q
          omega
        · have hlt := hstrict p q (by omega) hq hgood hq'
          omega
      exact ⟨q, (hmem q).mpr ⟨hin, hq'⟩, e⟩
  simpa [scanned, window] using hd

theorem bucket_rank_from_scan_int {eligible : Nat → Prop} [DecidablePred eligible]
    {dest : Nat → Int} {n p : Nat} {start : Int} (hp : p < n) (hgood : eligible p)
    (hstart : ∀ q, q < n → eligible q → start ≤ dest q)
    (hstrict : ∀ q r, q < r → r < n → eligible q → eligible r → dest q < dest r)
    (hcover : ∀ d, start ≤ d → d < dest p → ∃ q, q < n ∧ eligible q ∧ dest q = d) :
    ((List.range p).countP (fun q => decide (eligible q)) : Int) = dest p - start := by
  let place (q : Nat) := (dest q - start).toNat
  have hcard : ((Finset.range p).filter eligible).card = place p - 0 := by
    apply bucket_rank_from_scan hp hgood
    · intro q _ _
      omega
    · intro q r hqr hr hqe hre
      have hq := hstart q (by omega) hqe
      have hr' := hstart r hr hre
      have hlt := hstrict q r hqr hr hqe hre
      dsimp [place]
      omega
    · intro d _ hdp
      have hs := hstart p hp hgood
      have hd' : start + (d : Int) < dest p := by dsimp [place] at hdp; omega
      obtain ⟨q, hq, hqe, he⟩ := hcover (start + (d : Int)) (by omega) hd'
      exact ⟨q, hq, hqe, by dsimp [place]; omega⟩
  rw [card_range_filter, Nat.sub_zero] at hcard
  have hs := hstart p hp hgood
  dsimp [place] at hcard
  omega

end Proofs.Cpp.SuffixArray
