import Proofs.Cpp.SuffixArray.Buckets
import Proofs.Cpp.SuffixArray.Seeds
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range

open Proofs.Cpp

namespace Proofs.Cpp.SuffixArray

theorem card_range_filter (n : Nat) (P : Nat → Prop) [DecidablePred P] :
    ((Finset.range n).filter P).card = (List.range n).countP (fun i => decide (P i)) := by
  have he : (List.range n).toFinset = Finset.range n := by
    ext i
    simp
  rw [← he]
  exact List.nodup_range.card_eq_countP

theorem below_le_count (s : Array Int) (p : Nat) (c : Int) : below s p c ≤ (p : Int) := by
  unfold below
  apply Int.ofNat_le.mpr
  simpa only [List.length_range] using
    (List.countP_le_length (p := fun i : Nat => decide (get s (i : Int) < c)) (l := List.range p))

theorem below_mono (s : Array Int) (p : Nat) : Monotone (below s p) := by
  intro c d hcd
  induction p with
  | zero => simp [below]
  | succ p ih =>
    rw [below_succ, below_succ]
    by_cases hc : get s (p : Int) < c <;> by_cases hd : get s (p : Int) < d <;>
      simp only [hc, hd, ite_true, ite_false] <;> omega

theorem seedCount_mono (text lms : Array Int) (c : Int) : Monotone (fun n => seedCount text lms n c) := by
  apply monotone_nat_of_le_succ
  intro p
  rw [seedCount_succ]
  split <;> omega

theorem seed_count_fits {text lms : Array Int}
    (hb : ∀ q, q < lms.size → 0 ≤ seedAt lms q ∧ seedAt lms q < size text)
    (hi : ∀ q r, q < lms.size → r < lms.size → seedAt lms q = seedAt lms r → q = r)
    {q : Nat} (hq : q < lms.size) :
    seedCount text lms q (seedColor text lms q) + 1 ≤
      frequency text text.size (seedColor text lms q - 1) := by
  let c := seedColor text lms q
  let seen := (Finset.range (q + 1)).filter (fun r => seedColor text lms r = c)
  let bucketItems := (Finset.range text.size).filter (fun k : Nat => get text (k : Int) = c - 1)
  have hcard : seen.card ≤ bucketItems.card := by
    apply Finset.card_le_card_of_injOn (fun r => (seedAt lms r).toNat)
    · intro r hr
      have hmem : r < q + 1 ∧ seedColor text lms r = c := by simpa [seen] using hr
      obtain ⟨h0, hn⟩ := hb r (by have := hmem.1; omega)
      have he : (((seedAt lms r).toNat : Nat) : Int) = seedAt lms r := by omega
      change (seedAt lms r).toNat ∈ bucketItems
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by unfold size at hn; omega), ?_⟩
      rw [he]
      have hr' := hmem.2
      unfold seedColor at hr'
      omega
    · intro r hr t ht e
      have hr' : r < q + 1 := (Finset.mem_range.mp (Finset.mem_filter.mp hr).1)
      have ht' : t < q + 1 := (Finset.mem_range.mp (Finset.mem_filter.mp ht).1)
      change (seedAt lms r).toNat = (seedAt lms t).toNat at e
      have hrr := (hb r (by omega)).1
      have htt := (hb t (by omega)).1
      exact hi r t (by omega) (by omega) (by omega)
  have hs : (seen.card : Int) = seedCount text lms (q + 1) c := by
    rw [show seen.card = _ from card_range_filter _ _]
    rfl
  have hm : (bucketItems.card : Int) = frequency text text.size (c - 1) := by
    rw [show bucketItems.card = _ from card_range_filter _ _]
    rfl
  have h1 : seedCount text lms (q + 1) c = seedCount text lms q c + 1 := by
    rw [seedCount_succ]
    simp [c]
  change seedCount text lms q c + 1 ≤ frequency text text.size (c - 1)
  omega

theorem seed_plan {text boundaries lms : Array Int} {upper : Int}
    (hb : Bounded text upper) (hbound : Boundaries text boundaries upper (upper + 1))
    (hin : ∀ q, q < lms.size → 0 ≤ seedAt lms q ∧ seedAt lms q < size text)
    (hinj : ∀ q r, q < lms.size → r < lms.size → seedAt lms q = seedAt lms r → q = r) :
    SeedPlan text boundaries lms := by
  have col (q : Nat) (hq : q < lms.size) : 1 ≤ seedColor text lms q ∧ seedColor text lms q ≤ upper + 1 := by
    obtain ⟨h0, hn⟩ := hin q hq
    have hr := hb (seedAt lms q).toNat (by unfold size at hn; omega)
    have he : ((seedAt lms q).toNat : Int) = seedAt lms q := by omega
    rw [he] at hr
    unfold seedColor
    omega
  have value {c : Int} (hc : 0 ≤ c) (hcu : c ≤ upper + 1) :
      get boundaries c = below text text.size c := by
    rw [hbound.2 c hc (by omega), ite_eq_left hcu]
  have fits (q : Nat) (hq : q < lms.size) :
      below text text.size (seedColor text lms q - 1) ≤ seedDest text boundaries lms q ∧
        seedDest text boundaries lms q < below text text.size (seedColor text lms q) := by
    let c := seedColor text lms q
    obtain ⟨h0, hn⟩ := col q hq
    have hfit := seed_count_fits hin hinj hq
    have hshift := below_shift text text.size (c - 1)
    rw [show c - 1 + 1 = c by omega] at hshift
    have hcount : 0 ≤ seedCount text lms q c := by unfold seedCount; omega
    have hcnt : seedDest text boundaries lms q = below text text.size c - seedCount text lms q c - 1 := by
      change get boundaries c - seedCount text lms q c - 1 = _
      rw [value (by omega) hn]
    change 1 ≤ c at h0
    change seedCount text lms q c + 1 ≤ frequency text text.size (c - 1) at hfit
    change below text text.size (c - 1) ≤ seedDest text boundaries lms q ∧
      seedDest text boundaries lms q < below text text.size c
    exact ⟨by omega, by omega⟩
  refine ⟨hin, ?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨h0, hn⟩ := col q hq
    rw [hbound.1]
    exact ⟨by omega, by omega⟩
  · intro q hq
    obtain ⟨hlo, hhi⟩ := fits q hq
    have h0 : 0 ≤ below text text.size (seedColor text lms q - 1) := by unfold below; omega
    have hb := below_le_count text text.size (seedColor text lms q)
    unfold size
    omega
  · intro q r hqr hr hsame
    obtain ⟨hlo, hhi⟩ := fits q (by omega)
    obtain ⟨hlo', hhi'⟩ := fits r hr
    rcases lt_trichotomy (seedColor text lms q) (seedColor text lms r) with h | e | h
    · have hkey := below_mono text text.size (show seedColor text lms q ≤ seedColor text lms r - 1 by omega)
      omega
    · have hc := seedCount_mono text lms (seedColor text lms r) (show q + 1 ≤ r by omega)
      dsimp only at hc
      rw [seedCount_succ, e] at hc
      simp only [ite_true] at hc
      simp only [seedDest, e] at hsame
      omega
    · have hkey := below_mono text text.size (show seedColor text lms r ≤ seedColor text lms q - 1 by omega)
      omega

end Proofs.Cpp.SuffixArray
