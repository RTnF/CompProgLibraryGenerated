import Proofs.Cpp.SuffixArray.KeyOracle
import Proofs.Cpp.SuffixArray.OracleBuckets

open Proofs.Cpp

namespace Proofs.Cpp.SuffixArray

theorem key_count_prefix {s : Array Int} (input : HasSentinel s) (P : Int → Prop) [DecidablePred P]
    (hmono : ∀ i j, i < size s → j < size s → KeyLT s true i j → P j → P i)
    (r : Int) (hr : 0 ≤ r) (hrn : r < size s) :
    r < ((List.range s.size).countP (fun j : Nat => decide (P (j : Int))) : Int) ↔
      P (get (initialOracle s) r) := by
  let key := inductionKey s true
  have h := List.pairwise_mergeSort (le := oracleKeyLE key s) (oracleKeyLE_trans key s)
    (oracleKeyLE_total key s) (List.finRange s.size)
  change (keyOracleList key s).Pairwise (fun a b => oracleKeyLE key s a b = true) at h
  have hm : (keyOracleList key s).Pairwise (fun a b => P (b.val : Int) → P (a.val : Int)) := by
    apply h.imp
    intro a b hab ha
    have ha' : (a.val : Int) < size s := by have := a.isLt; unfold size; omega
    have hb' : (b.val : Int) < size s := by have := b.isLt; unfold size; omega
    rcases lt_or_eq_of_le ((oracleKeyLE_iff key s a b).mp hab) with hlt | he
    · exact hmono _ _ ha' hb' hlt ha
    · have he' := inductionKey_injective input.length ha' hb' input.positive input.last he
      rwa [he']
  have hn : r.toNat < (keyOracleList key s).length := by rw [keyOracle_len]; unfold size at hrn; omega
  have hrank := count_prefix (fun x : Fin s.size => P (x.val : Int)) hm hn
  let p : Nat → Bool := fun j => decide (P (j : Int))
  have hcount := (keyOracle_perm key s).countP_eq (fun x : Fin s.size => p x.val)
  have he : (List.finRange s.size).countP (fun x : Fin s.size => p x.val) =
      (List.range s.size).countP p := by
    rw [← vals_finRange s.size, List.countP_map]
    rfl
  have hcast (n : Nat) : r.toNat < n ↔ r < (n : Int) := by omega
  change r.toNat < (keyOracleList key s).countP (fun x : Fin s.size => p x.val) ↔
    P (((keyOracleList key s)[r.toNat]'hn).val : Int) at hrank
  rw [hcast, hcount, he] at hrank
  change _ ↔ P (get (keyOracle key s) r)
  rwa [keyOracle_get key hr hrn]

theorem initialOracle_in_bucket_prefix {s : Array Int} (input : HasSentinel s) (c r : Int)
    (hr : 0 ≤ r) (hrn : r < size s) :
    r < below s s.size c ↔ get s (get (initialOracle s) r) < c := by
  apply key_count_prefix input (fun i => get s i < c) _ r hr hrn
  intro i j hi hj horder hlt
  exact lt_of_le_of_lt (key_head_mono input.length hi hj input.positive input.last horder).1 hlt

theorem initialOracle_character_bucket {s : Array Int} (input : HasSentinel s) {r c : Int}
    (hr : 0 ≤ r) (hrn : r < size s) :
    (below s s.size c ≤ r ∧ r < below s s.size (c + 1)) ↔ get s (get (initialOracle s) r) = c := by
  have lo := initialOracle_in_bucket_prefix input c r hr hrn
  have hi := initialOracle_in_bucket_prefix input (c + 1) r hr hrn
  rw [← not_lt, lo, hi]
  omega

theorem initialOracle_beforeS {s : Array Int} (input : HasSentinel s) (c r : Int)
    (hr : 0 ≤ r) (hrn : r < size s) :
    r < splitBucket s c ↔ beforeS s c (get (initialOracle s) r) := by
  classical
  unfold splitBucket
  apply @key_count_prefix s input (beforeS s c) (fun _ => Classical.propDecidable _)
  · intro i j hi hj hsorted h
    obtain ⟨hc, ht⟩ := key_head_mono input.length hi hj input.positive input.last hsorted
    rcases h with hlt | ⟨he, hL⟩
    · exact Or.inl (lt_of_le_of_lt hc hlt)
    · by_cases hlt : get s i < c
      · exact Or.inl hlt
      · have he' : get s i = c := by omega
        exact Or.inr ⟨he', fun hS => hL (ht (he'.trans he.symm) hS)⟩
  · exact hr
  · exact hrn

theorem key_S_direction {s : Array Int} (input : HasSentinel s) {i : Int} (hi : 0 ≤ i)
    (hin : i + 1 < size s) (ht : IsS s i) : KeyLT s true i (i + 1) := by
  have he := blockEnd_S input.length hin ht input.positive input.last
  have hnext := blockEnd_bounds (strict := true) (i := i + 1) input.length hin input.positive input.last
  have h := key_direction (strict := true) hi input.length (by omega) hin he input.positive input.last
  exact h.1 ht

theorem key_L_direction {s : Array Int} (input : HasSentinel s) {i : Int} (hi : 0 ≤ i)
    (hin : i + 1 < size s) (ht : ¬ IsS s i) : KeyLT s false (i + 1) i := by
  have he := (blockEnd_L input.length hin ht input.positive input.last).1
  have hnext := blockEnd_bounds (strict := false) (i := i + 1) input.length hin input.positive input.last
  have h := key_direction (strict := false) hi input.length (by omega) hin he input.positive input.last
  exact h.2 ht

theorem key_L_agree {s : Array Int} (input : HasSentinel s) {i : Int} (hin : i < size s)
    (ht : ¬ IsS s i) : inductionKey s false i = inductionKey s true i := by
  have hi : i + 1 < size s := by
    by_contra! hn
    exact ht (Or.inl (by omega))
  have he := (blockEnd_L input.length hi ht input.positive input.last).2
  simp only [inductionKey, he]

theorem key_prepend_S {s : Array Int} (input : HasSentinel s) {i j : Int}
    (hi : i + 1 < size s) (hj : j + 1 < size s) (hiS : IsS s i) (hjS : IsS s j)
    (hc : get s i = get s j) (ht : KeyLT s true (i + 1) (j + 1)) : KeyLT s true i j :=
  (key_compare_tails input.length (by omega) (by omega) input.positive input.last
    (blockEnd_S input.length hi hiS input.positive input.last)
    (blockEnd_S input.length hj hjS input.positive input.last)
    (typedSymbol_eq.mpr ⟨hc, iff_of_true hiS hjS⟩)).mpr ht

theorem key_prepend_L {s : Array Int} (input : HasSentinel s) {i j : Int}
    (hi : i + 1 < size s) (hj : j + 1 < size s) (hiL : ¬ IsS s i) (hjL : ¬ IsS s j)
    (hc : get s i = get s j) (ht : KeyLT s false (i + 1) (j + 1)) : KeyLT s false i j :=
  (key_compare_tails input.length (by omega) (by omega) input.positive input.last
    (blockEnd_L input.length hi hiL input.positive input.last).1
    (blockEnd_L input.length hj hjL input.positive input.last).1
    (typedSymbol_eq.mpr ⟨hc, iff_of_false hiL hjL⟩)).mpr ht

end Proofs.Cpp.SuffixArray
