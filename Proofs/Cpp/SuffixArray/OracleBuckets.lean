import Proofs.Cpp.SuffixArray.Oracle
import Proofs.Cpp.SuffixArray.PlanOrder
import Proofs.Cpp.SuffixArray.Buckets

open Proofs.Cpp Proofs.Cpp.SuffixOrder

namespace Proofs.Cpp.SuffixArray

theorem count_prefix {A : Type} (P : A → Prop) [DecidablePred P] {xs : List A}
    (h : xs.Pairwise (fun a b => P b → P a)) {i : Nat} (hi : i < xs.length) :
    i < xs.countP (fun x => decide (P x)) ↔ P xs[i] := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons a rest ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp h
    by_cases ha : P a
    · cases i with
      | zero => simp [ha]
      | succ i =>
        have hi' : i < rest.length := by simpa using hi
        have hprev := ih htail hi'
        simp only [List.countP_cons, decide_eq_true_eq, ha, ite_true, List.getElem_cons_succ]
        constructor
        · intro hc
          exact hprev.mp (by omega)
        · intro hyes
          have h := hprev.mpr hyes
          omega
    · have hn : ∀ x ∈ rest, ¬P x := fun x hx hp => ha (hhead x hx hp)
      have hzero : rest.countP (fun x => decide (P x)) = 0 := by
        rw [List.countP_eq_zero]
        intro x hx
        simpa using hn x hx
      cases i with
      | zero => simp [ha, hzero]
      | succ i =>
        have hi' : i < rest.length := by simpa using hi
        have he := hn rest[i] (List.getElem_mem hi')
        simp [ha, hzero, he]

theorem vals_finRange (n : Nat) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp

theorem sorted_oracle_first (s : Array Int) (c : Int) :
    (oracleList s).Pairwise (fun a b => get s (b.val : Int) < c → get s (a.val : Int) < c) := by
  have h := List.pairwise_mergeSort (le := oracleLE s) (oracleLE_trans s) (oracleLE_total s)
    (List.finRange s.size)
  change (oracleList s).Pairwise (fun a b => oracleLE s a b = true) at h
  apply h.imp
  intro a b hab hlt
  rcases (oracleLE_iff s a b).mp hab with rfl | horder
  · exact hlt
  · have ha := a.isLt
    have hmono := first_symbol_mono (by unfold size; omega) horder
    omega

theorem count_oracle_first (s : Array Int) (c : Int) :
    ((oracleList s).countP (fun v => decide (get s (v.val : Int) < c)) : Int) =
      below s s.size c := by
  let fn : Nat → Bool := fun j => decide (get s (j : Int) < c)
  have h := (oracle_perm s).countP_eq (fun v => fn v.val)
  change ((oracleList s).countP (fun v => fn v.val) : Int) = below s s.size c
  rw [h]
  unfold below
  rw [← vals_finRange s.size, List.countP_map]
  rfl

theorem oracle_in_bucket_prefix (s : Array Int) (c r : Int)
    (hr : 0 ≤ r) (hrn : r < size s) :
    r < below s s.size c ↔ get s (get (oracle s) r) < c := by
  have hr' : r.toNat < (oracleList s).length := by rw [oracle_len]; unfold size at hrn; omega
  have h := count_prefix (fun v : Fin s.size => get s (v.val : Int) < c)
    (sorted_oracle_first s c) hr'
  have hcount := count_oracle_first s c
  rw [oracle_get hr hrn, ← hcount]
  have hcast (n : Nat) : r.toNat < n ↔ r < (n : Int) := by omega
  rwa [hcast] at h

theorem oracle_character_bucket {s : Array Int} {r c : Int}
    (hr : 0 ≤ r) (hrn : r < size s) :
    (below s s.size c ≤ r ∧ r < below s s.size (c + 1)) ↔ get s (get (oracle s) r) = c := by
  have lo := oracle_in_bucket_prefix s c r hr hrn
  have hi := oracle_in_bucket_prefix s (c + 1) r hr hrn
  rw [← not_lt, lo, hi]
  omega

theorem count_oracle_monotone (s : Array Int) (P : Int → Prop) [DecidablePred P]
    (hmono : ∀ i j, i < size s → j < size s → SuffixLT s i j → P j → P i)
    (r : Int) (hr : 0 ≤ r) (hrn : r < size s) :
    r < ((List.range s.size).countP (fun j : Nat => decide (P (j : Int))) : Int) ↔
      P (get (oracle s) r) := by
  have h := List.pairwise_mergeSort (le := oracleLE s) (oracleLE_trans s) (oracleLE_total s)
    (List.finRange s.size)
  change (oracleList s).Pairwise (fun a b => oracleLE s a b = true) at h
  have hm : (oracleList s).Pairwise (fun a b => P (b.val : Int) → P (a.val : Int)) := by
    apply h.imp
    intro a b hab ha
    rcases (oracleLE_iff s a b).mp hab with rfl | h'
    · exact ha
    · have ha' := a.isLt
      have hb' := b.isLt
      exact hmono _ _ (by unfold size; omega) (by unfold size; omega) h' ha
  have hn : r.toNat < (oracleList s).length := by rw [oracle_len]; unfold size at hrn; omega
  have hrank := count_prefix (fun x : Fin s.size => P (x.val : Int)) hm hn
  let p : Nat → Bool := fun j => decide (P (j : Int))
  have hcount := (oracle_perm s).countP_eq (fun x : Fin s.size => p x.val)
  have he : (List.finRange s.size).countP (fun x : Fin s.size => p x.val) =
      (List.range s.size).countP p := by
    rw [← vals_finRange s.size, List.countP_map]
    rfl
  have hcast (n : Nat) : r.toNat < n ↔ r < (n : Int) := by omega
  change r.toNat < (oracleList s).countP (fun x : Fin s.size => p x.val) ↔
    P (((oracleList s)[r.toNat]'hn).val : Int) at hrank
  rw [hcast, hcount, he] at hrank
  rwa [oracle_get hr hrn]

def beforeS (s : Array Int) (c i : Int) : Prop :=
  get s i < c ∨ (get s i = c ∧ ¬IsS s i)

noncomputable def splitBucket (s : Array Int) (c : Int) : Int := by
  exact Int.ofNat ((List.range s.size).countP (fun j : Nat =>
    @decide (beforeS s c (j : Int)) (Classical.propDecidable _)))

theorem beforeS_mono {s : Array Int} {c i j : Int}
    (hi : 0 ≤ i) (hin : i < size s) (hj : 0 ≤ j) (hjn : j < size s)
    (hp : ∀ i, 0 ≤ i → i < size s - 1 → 0 < get s i)
    (hz : get s (size s - 1) = 0)
    (horder : SuffixLT s i j) (h : beforeS s c j) : beforeS s c i := by
  have h0 := first_symbol_mono hin horder
  rcases h with hlt | ⟨he, hL⟩
  · exact Or.inl (lt_of_le_of_lt h0 hlt)
  · by_cases h' : get s i < c
    · exact Or.inl h'
    · have he' : get s i = c := by omega
      exact Or.inr ⟨he', fun hS =>
        hL (first_type_mono hi hin hj hjn hp hz (he'.trans he.symm) horder hS)⟩

theorem oracle_beforeS (s : Array Int) (c r : Int) (hr : 0 ≤ r) (hrn : r < size s)
    (hp : ∀ i, 0 ≤ i → i < size s - 1 → 0 < get s i) (hz : get s (size s - 1) = 0) :
    r < splitBucket s c ↔ beforeS s c (get (oracle s) r) := by
  classical
  unfold splitBucket
  apply @count_oracle_monotone s (beforeS s c) (fun _ => Classical.propDecidable _ )
  · intro i j hin hjn hsorted h
    have hex := hsorted
    obtain ⟨_, hm, _⟩ := hex
    exact beforeS_mono hm.1 hin hm.2.1 hjn hp hz hsorted h
  · exact hr
  · exact hrn

end Proofs.Cpp.SuffixArray
