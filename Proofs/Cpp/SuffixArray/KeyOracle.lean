import Proofs.Cpp.SuffixArray.KeyOrder
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Pairwise

open Proofs.Cpp

namespace Proofs.Cpp.SuffixArray

structure KeyValid (key : Int → List Int) (s sa : Array Int) : Prop where
  length : size sa = size s
  in_bounds : ∀ r, 0 ≤ r → r < size s → 0 ≤ get sa r ∧ get sa r < size s
  injective : ∀ r t, 0 ≤ r → r < size s → 0 ≤ t → t < size s → get sa r = get sa t → r = t
  surjective : ∀ i, 0 ≤ i → i < size s → ∃ r, 0 ≤ r ∧ r < size s ∧ get sa r = i
  sorted : ∀ r t, 0 ≤ r → r < t → t < size s → key (get sa r) < key (get sa t)

variable (key : Int → List Int)

def oracleKeyLE (s : Array Int) (i j : Fin s.size) : Bool :=
  decide (key (i.val : Int) ≤ key (j.val : Int))

theorem oracleKeyLE_iff (s : Array Int) (i j : Fin s.size) :
    oracleKeyLE key s i j = true ↔ key (i.val : Int) ≤ key (j.val : Int) := by
  simp [oracleKeyLE]

theorem oracleKeyLE_trans (s : Array Int) (a b c : Fin s.size)
    (h1 : oracleKeyLE key s a b) (h2 : oracleKeyLE key s b c) : oracleKeyLE key s a c := by
  rw [oracleKeyLE_iff] at *
  exact le_trans h1 h2

theorem oracleKeyLE_total (s : Array Int) (a b : Fin s.size) :
    oracleKeyLE key s a b || oracleKeyLE key s b a := by
  simp only [Bool.or_eq_true_iff, oracleKeyLE_iff]
  exact le_total _ _

noncomputable def keyOracleList (s : Array Int) : List (Fin s.size) :=
  (List.finRange s.size).mergeSort (oracleKeyLE key s)

theorem keyOracle_perm (s : Array Int) : (keyOracleList key s).Perm (List.finRange s.size) :=
  List.mergeSort_perm _ _

theorem keyOracle_len (s : Array Int) : (keyOracleList key s).length = s.size := by
  simpa using (keyOracle_perm key s).length_eq

theorem keyOracle_nodup (s : Array Int) : (keyOracleList key s).Nodup :=
  (keyOracle_perm key s).nodup_iff.mpr (List.nodup_finRange _)

noncomputable def keyOracle (s : Array Int) : Array Int :=
  ((keyOracleList key s).map (fun x => (x.val : Int))).toArray

theorem keyOracle_get {s : Array Int} {i : Int} (hi : 0 ≤ i) (hn : i < size s) :
    get (keyOracle key s) i = ((keyOracleList key s)[i.toNat]'(by rw [keyOracle_len]; unfold size at hn; omega)).val := by
  have hlt : i.toNat < (keyOracleList key s).length := by rw [keyOracle_len]; unfold size at hn; omega
  simp [keyOracle, get, getElem!_pos, hlt]

theorem keyOracle_valid (s : Array Int) (hk : ∀ i j, 0 ≤ i → i < size s → 0 ≤ j → j < size s → key i = key j → i = j) :
    KeyValid key s (keyOracle key s) := by
  refine ⟨by simp [size, keyOracle, keyOracle_len], ?_, ?_, ?_, ?_⟩
  · intro i hi hin
    rw [keyOracle_get key hi hin]
    have h := ((keyOracleList key s)[i.toNat]'(by rw [keyOracle_len]; unfold size at hin; omega)).isLt
    unfold size
    omega
  · intro r t hr hrn ht htn hEq
    rw [keyOracle_get key hr hrn, keyOracle_get key ht htn] at hEq
    have hFin : (keyOracleList key s)[r.toNat]'(by rw [keyOracle_len]; unfold size at hrn; omega)
        = (keyOracleList key s)[t.toNat]'(by rw [keyOracle_len]; unfold size at htn; omega) := Fin.ext (by omega)
    have he := (keyOracle_nodup key s).getElem_inj.mp hFin
    omega
  · intro i hi hin
    let index : Fin s.size := ⟨i.toNat, by unfold size at hin; omega⟩
    have hm : index ∈ keyOracleList key s := (keyOracle_perm key s).mem_iff.mpr (List.mem_finRange index)
    obtain ⟨r, hr, he⟩ := List.getElem_of_mem hm
    have hrn : (r : Int) < size s := by rw [keyOracle_len] at hr; unfold size; omega
    refine ⟨r, by omega, hrn, ?_⟩
    rw [keyOracle_get key (by omega) hrn]
    change (((keyOracleList key s)[r]'hr).val : Int) = i
    rw [he]
    dsimp [index]
    omega
  · intro r t hr hrt htn
    have ht : 0 ≤ t := by omega
    have hrn : r < size s := by omega
    have hr' : r.toNat < (keyOracleList key s).length := by rw [keyOracle_len]; unfold size at hrn; omega
    have ht' : t.toNat < (keyOracleList key s).length := by rw [keyOracle_len]; unfold size at htn; omega
    have hw := List.pairwise_mergeSort (le := oracleKeyLE key s) (oracleKeyLE_trans key s) (oracleKeyLE_total key s)
      (List.finRange s.size)
    change (keyOracleList key s).Pairwise (fun i j => oracleKeyLE key s i j = true) at hw
    have he : (⟨r.toNat, hr'⟩ : Fin (keyOracleList key s).length) < ⟨t.toNat, ht'⟩ := by
      change r.toNat < t.toNat
      omega
    have hoc := (oracleKeyLE_iff key s _ _).mp (hw.rel_get_of_lt he)
    change key (((keyOracleList key s)[r.toNat]'hr').val : Int) ≤
      key (((keyOracleList key s)[t.toNat]'ht').val : Int) at hoc
    rw [keyOracle_get key hr hrn, keyOracle_get key ht htn]
    apply lt_of_le_of_ne hoc
    intro hsame
    have hR := ((keyOracleList key s)[r.toNat]'hr').isLt
    have hT := ((keyOracleList key s)[t.toNat]'ht').isLt
    have heq := hk _ _ (by omega) (by unfold size; omega) (by omega) (by unfold size; omega) hsame
    have hfin : (keyOracleList key s)[r.toNat]'hr' = (keyOracleList key s)[t.toNat]'ht' := Fin.ext (by omega)
    have hIndex := (keyOracle_nodup key s).getElem_inj.mp hfin
    omega

structure KeyRanks (s sa : Array Int) (rank : Int → Int) : Prop where
  bounds : ∀ i, 0 ≤ i → i < size s → 0 ≤ rank i ∧ rank i < size s
  read : ∀ i, 0 ≤ i → i < size s → get sa (rank i) = i

theorem KeyValid.ranks_exists {s sa : Array Int} {key : Int → List Int} (hv : KeyValid key s sa) :
    ∃ rank, KeyRanks s sa rank := by
  classical
  let rank (i : Int) : Int :=
    if h : 0 ≤ i ∧ i < size s then
      Classical.choose (hv.surjective i h.1 h.2)
    else 0
  have hr (i : Int) (h : 0 ≤ i ∧ i < size s) :
      0 ≤ rank i ∧ rank i < size s ∧ get sa (rank i) = i := by
    simpa only [rank, dite_eq_left h] using Classical.choose_spec (hv.surjective i h.1 h.2)
  exact ⟨rank, ⟨fun i h hn => ⟨(hr i ⟨h, hn⟩).1, (hr i ⟨h, hn⟩).2.1⟩,
    fun i h hn => (hr i ⟨h, hn⟩).2.2⟩⟩

theorem KeyRanks.inverse {s sa : Array Int} {key : Int → List Int} (hv : KeyValid key s sa)
    {rank : Int → Int} (ranks : KeyRanks s sa rank) {r : Int} (hr : 0 ≤ r) (hn : r < size s) :
    rank (get sa r) = r := by
  obtain ⟨h0, hi⟩ := hv.in_bounds r hr hn
  obtain ⟨rb, rn⟩ := ranks.bounds _ h0 hi
  exact hv.injective _ _ rb rn hr hn (ranks.read _ h0 hi)

theorem KeyRanks.order {s sa : Array Int} {key : Int → List Int} (hv : KeyValid key s sa)
    {rank : Int → Int} (ranks : KeyRanks s sa rank)
    {i j : Int} (hi : 0 ≤ i) (hin : i < size s) (hj : 0 ≤ j) (hjn : j < size s) :
    rank i < rank j ↔ key i < key j := by
  obtain ⟨hi0, hi1⟩ := ranks.bounds i hi hin
  obtain ⟨hj0, hj1⟩ := ranks.bounds j hj hjn
  have ei := ranks.read i hi hin
  have ej := ranks.read j hj hjn
  constructor
  · intro h
    simpa only [ei, ej] using hv.sorted _ _ hi0 h hj1
  · intro h
    rcases lt_trichotomy (rank i) (rank j) with hlt | he | hgt
    · exact hlt
    · rw [he, ej] at ei
      subst i
      exact (lt_irrefl _ h).elim
    · have hs := hv.sorted _ _ hj0 hgt hi1
      rw [ei, ej] at hs
      exact (lt_asymm h hs).elim

structure HasSentinel (s : Array Int) : Prop where
  length : 1 < size s
  positive : ∀ i, 0 ≤ i → i < size s - 1 → 0 < get s i
  last : get s (size s - 1) = 0

noncomputable def initialOracle (s : Array Int) : Array Int :=
  keyOracle (inductionKey s true) s

theorem initialOracle_valid {s : Array Int} (h : HasSentinel s) :
    KeyValid (inductionKey s true) s (initialOracle s) :=
  keyOracle_valid _ s fun _ _ _ hin _ hjn he =>
    inductionKey_injective h.length hin hjn h.positive h.last he

end Proofs.Cpp.SuffixArray
