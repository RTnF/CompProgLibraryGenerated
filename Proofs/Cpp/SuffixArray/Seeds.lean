import Proofs.Cpp.Gen.SuffixArray
import Proofs.Cpp.Lib.CommonPrefix
import Proofs.Cpp.SegmentTree

open Std.Do Proofs.Cpp Proofs.Cpp.CommonPrefix Proofs.Cpp.Gen

namespace Proofs.Cpp.SuffixArray

def seedAt (lms : Array Int) (q : Nat) : Int :=
  get lms (size lms - 1 - (q : Int))

def seedColor (text lms : Array Int) (q : Nat) : Int :=
  get text (seedAt lms q) + 1

def seedCount (text lms : Array Int) (p : Nat) (c : Int) : Int :=
  (List.range p).countP fun q => decide (seedColor text lms q = c)

def seedDest (text boundaries lms : Array Int) (q : Nat) : Int :=
  let c := seedColor text lms q
  get boundaries c - seedCount text lms q c - 1

theorem seedCount_succ (text lms : Array Int) (p : Nat) (c : Int) :
    seedCount text lms (p + 1) c =
      seedCount text lms p c + if seedColor text lms p = c then 1 else 0 := by
  by_cases h : seedColor text lms p = c <;> simp [seedCount, List.range_succ, h]

structure SeedPlan (text boundaries lms : Array Int) : Prop where
  inText : ∀ q, q < lms.size → 0 ≤ seedAt lms q ∧ seedAt lms q < size text
  inBucket : ∀ q, q < lms.size → 0 ≤ seedColor text lms q ∧ seedColor text lms q < size boundaries
  destBound : ∀ q, q < lms.size →
    0 ≤ seedDest text boundaries lms q ∧ seedDest text boundaries lms q < size text
  distinct : ∀ q r, q < r → r < lms.size → seedDest text boundaries lms q ≠ seedDest text boundaries lms r

structure Seeded (text boundaries lms sa : Array Int) (p : Nat) : Prop where
  length : size sa = size text
  placed : ∀ q, q < p → get sa (seedDest text boundaries lms q) = seedAt lms q
  blank : ∀ j, 0 ≤ j → j < size text → (∀ q, q < p → seedDest text boundaries lms q ≠ j) → get sa j = -1

structure Seeding (text boundaries lms sa tail : Array Int) (p : Nat) : Prop where
  array : Seeded text boundaries lms sa p
  tailSize : size tail = size boundaries
  bucket : ∀ c, 0 ≤ c → c < size boundaries → get tail c = get boundaries c - seedCount text lms p c

theorem seeding_step {text boundaries lms sa tail : Array Int} {p : Nat}
    (plan : SeedPlan text boundaries lms) (hp : p < lms.size) (h : Seeding text boundaries lms sa tail p) :
    let c := seedColor text lms p
    let next := set tail c (get tail c - 1)
    Seeding text boundaries lms (set sa (get next c) (seedAt lms p)) next (p + 1) := by
  let c := seedColor text lms p
  let dest := seedDest text boundaries lms p
  obtain ⟨h0c, hc⟩ := plan.inBucket p hp
  obtain ⟨h0d, hd⟩ := plan.destBound p hp
  have htail : c < size tail := by rw [h.tailSize]; exact hc
  have hsa : dest < size sa := by rw [h.array.length]; exact hd
  dsimp only
  change Seeding text boundaries lms (set sa (get (set tail c (get tail c - 1)) c) (seedAt lms p))
    (set tail c (get tail c - 1)) (p + 1)
  rw [get_set_at h0c htail, show get tail c - 1 = dest from by rw [h.bucket c h0c hc]; rfl]
  refine ⟨⟨by simpa [size] using h.array.length, ?_, ?_⟩,
    by simpa [size] using h.tailSize, ?_⟩
  · intro q hq
    by_cases e : q = p
    · subst q
      exact get_set_at h0d hsa
    · have hq' : q < p := by omega
      have h0q := (plan.destBound q (by omega)).1
      rw [get_set_other h0d hsa h0q (plan.distinct q p hq' hp)]
      exact h.array.placed q hq'
  · intro j h0j hj hnone
    have hne : j ≠ dest := fun e => hnone p (by omega) e.symm
    rw [get_set_other h0d hsa h0j hne]
    exact h.array.blank j h0j hj fun q hq => hnone q (by omega)
  · intro j h0j hj
    rw [seedCount_succ]
    by_cases e : j = c
    · subst j
      rw [get_set_at h0c htail]
      simp only [dest, seedDest, c, ite_true]
      omega
    · rw [get_set_other h0c htail h0j e, h.bucket j h0j hj]
      simp [show seedColor text lms p ≠ j from fun h => e h.symm]

theorem seed_buckets_spec (text boundaries lms : Array Int) (plan : SeedPlan text boundaries lms) (t : Nat) :
    ⦃fun c => ⌜c = t⌝⦄ cp.suffix_array_detail.seed_buckets text boundaries lms
    ⦃⇓ sa c => ⌜Seeded text boundaries lms sa lms.size ∧
      c = t + 1 + 2 * text.size + boundaries.size + lms.size⌝⦄ := by
  have hlen : (rangeDown 0 (size lms - 1)).length = lms.size := by simp [rangeDown, size]
  mvcgen [cp.suffix_array_detail.seed_buckets]
  case inv1 =>
    exact ⇓⟨xs, sa, tail⟩ c =>
      ⌜Seeding text boundaries lms sa tail xs.prefix.length ∧
        c = t + 1 + text.size + boundaries.size + xs.prefix.length⌝
  all_goals simp +zetaDelta [hlen] at *
  case vc1.step =>
    rename_i pref i suff hc state _ _ c hinv _ _ _ _
    obtain ⟨he, hp⟩ := SegmentTree.rangeDown_cursor hc
    change pref.length < (size lms - 1 - 0 + 1).toNat at hp
    rw [he]
    exact ⟨seeding_step plan (by simpa [size] using hp) hinv.1, by have ht := hinv.2; omega⟩
  case vc2.pre =>
    refine ⟨⟨⟨by simp [replicate, size], ?_, ?_⟩, rfl, ?_⟩, by simp [size]; omega⟩
    · intro q hq
      omega
    · intro j h0j hj _
      have hj' : j.toNat < text.size := by unfold size at hj; omega
      simp [get, size, replicate, hj', getElem!_pos]
    · simp [seedCount]
  case vc3.post.success =>
    rename_i state _ c hinv
    refine ⟨hinv.1.array, ?_⟩
    have hs := hinv.1.array.length
    have ht := hinv.2
    unfold size at hs
    omega

end Proofs.Cpp.SuffixArray
