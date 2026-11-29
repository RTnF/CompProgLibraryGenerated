import Proofs.Cpp.SuffixArray.SeedPlan
import Proofs.Cpp.SuffixArray.OracleBuckets

open Std.Do Proofs.Cpp Proofs.Cpp.Gen

namespace Proofs.Cpp.SuffixArray

theorem seeds_spec (text boundaries lms : Array Int) {upper : Int}
    (hb : Bounded text upper) (hbound : Boundaries text boundaries upper (upper + 1))
    (hin : ∀ q, q < lms.size → 0 ≤ seedAt lms q ∧ seedAt lms q < size text)
    (hinj : ∀ q r, q < lms.size → r < lms.size → seedAt lms q = seedAt lms r → q = r) (t : Nat) :
    ⦃fun c => ⌜c = t⌝⦄ cp.suffix_array_detail.seed_buckets text boundaries lms
    ⦃⇓ sa c => ⌜Seeded text boundaries lms sa lms.size ∧
      c = t + 1 + 2 * text.size + boundaries.size + lms.size⌝⦄ :=
  seed_buckets_spec text boundaries lms (seed_plan hb hbound hin hinj) t

theorem count_split {text : Array Int} (c : Int) :
    below text text.size (c + 1) = splitBucket text c +
      Int.ofNat ((List.range text.size).countP
        (fun k : Nat => @decide (get text (k : Int) = c ∧ IsS text (k : Int)) (Classical.propDecidable _))) := by
  classical
  let left : Nat → Bool := fun j => @decide (beforeS text c (j : Int)) (Classical.propDecidable _)
  let right : Nat → Bool := fun j =>
    @decide (get text (j : Int) = c ∧ IsS text (j : Int)) (Classical.propDecidable _)
  change below text text.size (c + 1) = Int.ofNat (List.countP left (List.range text.size)) +
    Int.ofNat (List.countP right (List.range text.size))
  generalize text.size = n
  induction n with
  | zero => simp [below]
  | succ n ih =>
    rw [below_succ, ih, List.range_succ, List.countP_append, List.countP_append]
    simp only [List.countP_cons, List.countP_nil, Nat.zero_add]
    have he : (text[n]! < c + 1) ↔ (text[n]! < c ∨ text[n]! = c) := by omega
    by_cases hlt : text[n]! < c <;>
      by_cases heq : text[n]! = c <;>
      by_cases hS : IsS text (n : Int) <;>
      simp [left, right, beforeS, hlt, heq, hS, he] <;> omega

theorem seed_after_split {text boundaries lms : Array Int} {upper : Int}
    (bound : Boundaries text boundaries upper (upper + 1))
    (hb : Bounded text upper)
    (hin : ∀ q, q < lms.size → 0 ≤ seedAt lms q ∧ seedAt lms q < size text)
    (hinj : ∀ q r, q < lms.size → r < lms.size → seedAt lms q = seedAt lms r → q = r)
    (htype : ∀ q, q < lms.size → IsS text (seedAt lms q))
    {q : Nat} (hq : q < lms.size) :
    splitBucket text (seedColor text lms q - 1) ≤ seedDest text boundaries lms q := by
  classical
  let c := seedColor text lms q
  let seen := (Finset.range (q + 1)).filter (fun r => seedColor text lms r = c)
  let suffix : Nat → Prop := fun k => get text (k : Int) = c - 1 ∧ IsS text (k : Int)
  letI : DecidablePred suffix := fun _ => Classical.propDecidable _
  let suffixItems := (Finset.range text.size).filter suffix
  have hcard : seen.card ≤ suffixItems.card := by
    apply Finset.card_le_card_of_injOn (fun r => (seedAt lms r).toNat)
    · intro r hr
      have hmem : r < q + 1 ∧ seedColor text lms r = c := by simpa [seen] using hr
      have hrn : r < lms.size := by have := hmem.1; omega
      obtain ⟨h0, hn⟩ := hin r hrn
      have he : ((seedAt lms r).toNat : Int) = seedAt lms r := by omega
      change (seedAt lms r).toNat ∈ suffixItems
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by unfold size at hn; omega), ?_⟩
      change get text ((seedAt lms r).toNat : Int) = c - 1 ∧ IsS text ((seedAt lms r).toNat : Int)
      rw [he]
      refine ⟨?_, htype r hrn⟩
      have hr' := hmem.2
      unfold seedColor at hr'
      omega
    · intro r hr t ht e
      have hr' : r < q + 1 := (Finset.mem_range.mp (Finset.mem_filter.mp hr).1)
      have ht' : t < q + 1 := (Finset.mem_range.mp (Finset.mem_filter.mp ht).1)
      change (seedAt lms r).toNat = (seedAt lms t).toNat at e
      have hrr := (hin r (by omega)).1
      have htt := (hin t (by omega)).1
      exact hinj r t (by omega) (by omega) (by omega)
  have hseen : (seen.card : Int) = seedCount text lms (q + 1) c := by
    rw [show seen.card = _ from card_range_filter _ _]
    rfl
  have hc0 : 0 ≤ c := (seed_plan hb bound hin hinj).inBucket q hq |>.1
  have hcu : c ≤ upper + 1 := by
    have hc := (seed_plan hb bound hin hinj).inBucket q hq |>.2
    rw [bound.1] at hc
    omega
  have hbound : get boundaries c = below text text.size c := by
    rw [bound.2 c hc0 (by omega), ite_eq_left hcu]
  have hdest : seedDest text boundaries lms q = below text text.size c - seedCount text lms q c - 1 := by
    change get boundaries c - seedCount text lms q c - 1 = _
    rw [hbound]
  have hcount := count_split (text := text) (c - 1)
  rw [show c - 1 + 1 = c by omega] at hcount
  have hsuff : (suffixItems.card : Int) = below text text.size c - splitBucket text (c - 1) := by
    rw [show suffixItems.card = _ from card_range_filter _ suffix]
    have hcount' : below text text.size c = splitBucket text (c - 1) +
        ((List.range text.size).countP (fun i => decide (suffix i)) : Int) := hcount
    omega
  have hsucc : seedCount text lms (q + 1) c = seedCount text lms q c + 1 := by
    rw [seedCount_succ]
    simp [c]
  rw [hsucc] at hseen
  change splitBucket text (c - 1) ≤ seedDest text boundaries lms q
  omega

end Proofs.Cpp.SuffixArray
