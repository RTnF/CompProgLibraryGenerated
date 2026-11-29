import Proofs.Cpp.SuffixArray.Sort

open Proofs.Cpp Proofs.Cpp.Gen Proofs.Cpp.CommonPrefix Proofs.Cpp.SuffixOrder Std.Do

namespace Proofs.Cpp.SuffixArray

theorem sentinel_has_first_rank {text sa : Array Int} (hv : Valid text sa)
    (hn : 0 < text.size)
    (hp : ∀ i, 0 ≤ i → i < size text - 1 → 0 < get text i)
    (hz : get text (size text - 1) = 0) :
    get sa 0 = size text - 1 := by
  have hsize : 0 < size text := by unfold size; omega
  obtain ⟨r, hr, hrn, hlast⟩ := hv.surjective (size text-1) (by omega) (by omega)
  by_cases h0 : r = 0
  · simpa [h0] using hlast
  · have ⟨hi, hin⟩ := hv.in_bounds 0 (by omega) hsize
    have hne : get sa 0 ≠ size text-1 := by
      intro he
      exact h0 (hv.injective r 0 hr hrn (by omega) hsize (hlast.trans he.symm))
    have hpositive := hp (get sa 0) hi (by omega)
    have h := hv.sorted 0 r (by omega) (by omega) hrn
    rw [hlast] at h
    have hrev : SuffixLT text (size text-1) (get sa 0) := by
      refine ⟨0, Matches.zero text (by omega) hi (by omega) (by omega), Or.inr ?_⟩
      simpa [hz] using And.intro (show size text-1 < size text by omega) (And.intro hin hpositive)
    exact False.elim (h.asymm hrev)

theorem strip_suffix_order {T : Type} [Inhabited T] [LinearOrder T] {s : Array T} {text : Array Int}
    (hlen : size text = size s + 1)
    (hp : ∀ k, 0 ≤ k → k < size s → 0 < get text k)
    (hz : get text (size s) = 0)
    (hcompat : ∀ a b, 0 ≤ a → a < size s → 0 ≤ b → b < size s →
      (get text a < get text b ↔ get s a < get s b))
    {i j : Int} (hi : i < size s) (hlt : SuffixLT text i j) :
    SuffixLT s i j := by
  obtain ⟨k, hm, hc⟩ := hlt
  obtain ⟨ha, hb, hk, han, hbn, hmatch⟩ := hm
  rcases hc with hshort | ⟨han', hbn', hc⟩
  · have hp' : ∀ k, 0 ≤ k → k < size text - 1 → 0 < get text k := by
      intro a h0 h1; exact hp a h0 (by omega)
    have hz' : get text (size text-1) = 0 := by rwa [show size text-1 = size s by omega]
    exact (no_proper_prefix hz' hp' (by omega) ⟨ha, hb, hk, han, hbn, hmatch⟩ hshort).elim
  · refine ⟨k, ⟨ha, hb, hk, by omega, by omega, ?_⟩, ?_⟩
    · intro d hd hdk
      have he := hmatch d hd hdk
      have hc1 := hcompat (i+d) (j+d) (by omega) (by omega) (by omega) (by omega)
      have hc2 := hcompat (j+d) (i+d) (by omega) (by omega) (by omega) (by omega)
      apply le_antisymm
      · exact le_of_not_gt (fun h => (lt_irrefl _) (he ▸ hc2.mpr h))
      · exact le_of_not_gt (fun h => (lt_irrefl _) (he ▸ hc1.mpr h))
    · by_cases he : i+k = size s
      · refine Or.inl ⟨he, ?_⟩
        by_contra! hbnd
        have hbe : j+k = size s := by omega
        rw [he, hbe] at hc
        exact (lt_irrefl _) hc
      · have hia : i+k < size s := by omega
        have hjb : j+k < size s := by
          by_contra! hbnd
          have hbe : j+k = size s := by omega
          rw [hbe, hz] at hc
          have h0 := hp (i+k) (by omega) hia
          omega
        exact Or.inr ⟨hia, hjb, (hcompat _ _ (by omega) hia (by omega) hjb).mp hc⟩

theorem drop_sentinel_valid {T : Type} [Inhabited T] [LinearOrder T]
    {s : Array T} {text full result : Array Int}
    (hv : Valid text full) (hlen : size text = size s + 1)
    (hp : ∀ i, 0 ≤ i → i < size s → 0 < get text i)
    (hz : get text (size s) = 0)
    (hcompat : ∀ a b, 0 ≤ a → a < size s → 0 ≤ b → b < size s →
      (get text a < get text b ↔ get s a < get s b))
    (hresult : size result = size s)
    (hcopy : ∀ q, 0 ≤ q → q < size s → get result q = get full (q+1)) :
    Valid s result := by
  have hs : 0 ≤ size s := by unfold size; omega
  have hzero : get full 0 = size s := by
    have he : size text - 1 = size s := by omega
    rw [← he]
    apply sentinel_has_first_rank hv (by unfold size at hlen hs; omega)
    · rwa [he]
    · rwa [he]
  refine ⟨hresult, ?_, ?_, ?_, ?_⟩
  · intro q hq hqn
    have hb := hv.in_bounds (q+1) (by omega) (by omega)
    rw [hcopy q hq hqn]
    refine ⟨hb.1, ?_⟩
    by_contra! hb'
    have he : get full (q+1) = size s := by have := hb.2; omega
    have hcontr := hv.injective (q+1) 0 (by omega) (by omega) (by omega) (by omega) (he.trans hzero.symm)
    omega
  · intro q r hq hqn hr hrn he
    rw [hcopy q hq hqn, hcopy r hr hrn] at he
    have he' := hv.injective (q+1) (r+1) (by omega) (by omega) (by omega) (by omega) he
    omega
  · intro i hi hin
    obtain ⟨r, hr, hrn, he⟩ := hv.surjective i hi (by omega)
    have hr' : 0 < r := by
      by_contra! hc
      have he' : r = 0 := by omega
      rw [he', hzero] at he
      omega
    refine ⟨r-1, by omega, by omega, ?_⟩
    simpa using (hcopy (r-1) (by omega) (by omega)).trans (by simpa using he)
  · intro q r hq hqr hr
    have hlt := hv.sorted (q+1) (r+1) (by omega) (by omega) (by omega)
    have hq' : get full (q+1) < size s := by
      have hb := (hv.in_bounds (q+1) (by omega) (by omega)).2
      by_contra! hc
      have he : get full (q+1) = size s := by omega
      have hcontr := hv.injective (q+1) 0 (by omega) (by omega) (by omega) (by omega) (he.trans hzero.symm)
      omega
    rw [hcopy q hq (by omega), hcopy r (by omega) hr]
    exact strip_suffix_order hlen hp hz hcompat hq' hlt

end Proofs.Cpp.SuffixArray
