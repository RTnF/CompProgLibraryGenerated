import Proofs.Cpp.SuffixArray.Order
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Pairwise

open Proofs.Cpp Proofs.Cpp.SuffixOrder

namespace Proofs.Cpp.SuffixArray

noncomputable def oracleLE (s : Array Int) (i j : Fin s.size) : Bool := by
  classical
  exact decide (i = j ∨ SuffixLT s (i.val : Int) (j.val : Int))

theorem oracleLE_iff (s : Array Int) (i j : Fin s.size) :
    oracleLE s i j = true ↔ i = j ∨ SuffixLT s (i.val : Int) (j.val : Int) := by
  simp [oracleLE]

theorem oracleLE_trans (s : Array Int) (a b c : Fin s.size)
    (h1 : oracleLE s a b) (h2 : oracleLE s b c) : oracleLE s a c := by
  rw [oracleLE_iff] at h1 h2 ⊢
  rcases h1 with rfl | h1
  · exact h2
  · rcases h2 with rfl | h2
    · exact Or.inr h1
    · exact Or.inr (h1.trans h2)

theorem oracleLE_total (s : Array Int) (a b : Fin s.size) :
    oracleLE s a b || oracleLE s b a := by
  by_cases he : a = b
  · exact Bool.or_eq_true_iff.mpr (Or.inl ((oracleLE_iff _ _ _).mpr (Or.inl he)))
  · have ha := a.isLt
    have hb := b.isLt
    have he' : (a.val : Int) ≠ (b.val : Int) := fun e => he (Fin.ext (by omega))
    have htotal := suffix_total (s := s) (i := a.val) (j := b.val)
      (by omega) (by unfold size; omega) (by omega) (by unfold size; omega) he'
    apply Bool.or_eq_true_iff.mpr
    exact htotal.imp (fun h => (oracleLE_iff _ _ _).mpr (Or.inr h))
      (fun h => (oracleLE_iff _ _ _).mpr (Or.inr h))

/-- A declarative witness for the mathematical suffix order. This is
used only for specification and is independent of the SA-IS implementation. -/
noncomputable def oracleList (s : Array Int) : List (Fin s.size) :=
  (List.finRange s.size).mergeSort (oracleLE s)

theorem oracle_perm (s : Array Int) : (oracleList s).Perm (List.finRange s.size) :=
  List.mergeSort_perm _ _

theorem oracle_len (s : Array Int) : (oracleList s).length = s.size := by
  simpa using (oracle_perm s).length_eq

theorem oracle_nodup (s : Array Int) : (oracleList s).Nodup :=
  (oracle_perm s).nodup_iff.mpr (List.nodup_finRange _)

noncomputable def oracle (s : Array Int) : Array Int :=
  ((oracleList s).map (fun x => (x.val : Int))).toArray

theorem oracle_get {s : Array Int} {i : Int} (hi : 0 ≤ i) (hn : i < size s) :
    get (oracle s) i = ((oracleList s)[i.toNat]'(by rw [oracle_len]; unfold size at hn; omega)).val := by
  have hlt : i.toNat < (oracleList s).length := by rw [oracle_len]; unfold size at hn; omega
  simp [oracle, get, getElem!_pos, hlt]

theorem oracle_valid (s : Array Int) : Valid s (oracle s) := by
  refine ⟨by simp [size, oracle, oracle_len], ?_, ?_, ?_, ?_⟩
  · intro i hi hin
    rw [oracle_get hi hin]
    have h := ((oracleList s)[i.toNat]'(by rw [oracle_len]; unfold size at hin; omega)).isLt
    unfold size
    omega
  · intro r t hr hrn ht htn hEq
    rw [oracle_get hr hrn, oracle_get ht htn] at hEq
    have hFin : (oracleList s)[r.toNat]'(by rw [oracle_len]; unfold size at hrn; omega)
        = (oracleList s)[t.toNat]'(by rw [oracle_len]; unfold size at htn; omega) := Fin.ext (by omega)
    have he := (oracle_nodup s).getElem_inj.mp hFin
    omega
  · intro i hi hin
    let index : Fin s.size := ⟨i.toNat, by unfold size at hin; omega⟩
    have hm : index ∈ oracleList s := (oracle_perm s).mem_iff.mpr (List.mem_finRange index)
    obtain ⟨r, hr, he⟩ := List.getElem_of_mem hm
    have hrn : (r : Int) < size s := by rw [oracle_len] at hr; unfold size; omega
    refine ⟨r, by omega, hrn, ?_⟩
    rw [oracle_get (by omega) hrn]
    change (((oracleList s)[r]'hr).val : Int) = i
    rw [he]
    dsimp [index]
    omega
  · intro r t hr hrt htn
    have ht : 0 ≤ t := by omega
    have hrn : r < size s := by omega
    have hr' : r.toNat < (oracleList s).length := by rw [oracle_len]; unfold size at hrn; omega
    have ht' : t.toNat < (oracleList s).length := by rw [oracle_len]; unfold size at htn; omega
    have hw := List.pairwise_mergeSort (le := oracleLE s) (oracleLE_trans s) (oracleLE_total s)
      (List.finRange s.size)
    change (oracleList s).Pairwise (fun i j => oracleLE s i j = true) at hw
    have he : (⟨r.toNat, hr'⟩ : Fin (oracleList s).length) < ⟨t.toNat, ht'⟩ := by
      change r.toNat < t.toNat
      omega
    have hoc := (oracleLE_iff _ _ _).mp (hw.rel_get_of_lt he)
    rw [oracle_get hr hrn, oracle_get ht htn]
    refine hoc.resolve_left (fun h => ?_)
    have he' := (oracle_nodup s).getElem_inj.mp h
    omega

end Proofs.Cpp.SuffixArray
