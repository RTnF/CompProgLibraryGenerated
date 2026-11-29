import Proofs.Cpp.SuffixArray.LmsOrder
import Mathlib.Data.List.Lex

open Proofs.Cpp Proofs.Cpp.SuffixOrder Proofs.Cpp.CommonPrefix

namespace Proofs.Cpp.SuffixArray

structure NextLms (s : Array Int) (start stop : Int) : Prop where
  lower : start ≤ stop
  member : LMS s stop
  first : ∀ j, start ≤ j → j < stop → ¬ LMS s j

theorem NextLms.unique {s : Array Int} {i x y : Int}
    (hx : NextLms s i x) (hy : NextLms s i y) : x = y := by
  rcases lt_trichotomy x y with h | h | h
  · exact (hy.first x hx.lower h hx.member).elim
  · exact h
  · exact (hx.first y hy.lower h hy.member).elim

theorem next_lms_exists {s : Array Int} {i : Int} (hn : 1 < size s)
    (hi : i < size s) (hp : ∀ j, 0 ≤ j → j < size s - 1 → 0 < get s j)
    (hz : get s (size s - 1) = 0) : ∃ j, NextLms s i j := by
  classical
  let target (d : Nat) := LMS s (i + (d : Int))
  have h : ∃ d, target d := by
    use (size s - 1 - i).toNat
    change LMS s (i + ((size s - 1 - i).toNat : Int))
    rw [show i + ((size s - 1 - i).toNat : Int) = size s - 1 by omega]
    exact last_lms s hn hp hz
  refine ⟨i + (Nat.find h : Int), ⟨by omega, Nat.find_spec h, ?_⟩⟩
  intro j hj hjn hm
  have he : i + ((j - i).toNat : Int) = j := by omega
  apply Nat.find_min h (show (j - i).toNat < Nat.find h by omega)
  change LMS s (i + ((j - i).toNat : Int))
  rwa [he]

theorem NextLms.shift {s : Array Int} {i e : Int} (h : NextLms s i e) (hn : ¬LMS s i) :
    NextLms s (i+1) e := by
  have he : i ≠ e := fun eq => hn (eq.symm ▸ h.member)
  have hlo := h.lower
  exact ⟨by omega, h.member, fun j hj hjn => h.first j (by omega) hjn⟩

theorem NextLms.at_lms {s : Array Int} {i : Int} (hi : LMS s i) :
    NextLms s i i := ⟨le_refl _, hi, fun _ hlo hhi => by omega⟩

noncomputable def typedSymbol (s : Array Int) (i : Int) : Int := by
  classical
  exact 2 * get s i + if IsS s i then 1 else 0

theorem typedSymbol_lt {s : Array Int} {i j : Int} :
    typedSymbol s i < typedSymbol s j ↔ get s i < get s j ∨
      (get s i = get s j ∧ ¬ IsS s i ∧ IsS s j) := by
  classical
  unfold typedSymbol
  by_cases hi : IsS s i <;> by_cases hj : IsS s j <;> simp [hi, hj] <;> omega

theorem typedSymbol_eq {s : Array Int} {i j : Int} :
    typedSymbol s i = typedSymbol s j ↔ get s i = get s j ∧ (IsS s i ↔ IsS s j) := by
  classical
  unfold typedSymbol
  by_cases hi : IsS s i <;> by_cases hj : IsS s j <;> simp [hi, hj] <;> omega

noncomputable def typedBlock (s : Array Int) (i j : Int) : List Int :=
  (List.range (j + 1 - i).toNat).map (fun k : Nat => typedSymbol s (i + (k : Int)))

theorem typedBlock_size {s : Array Int} {i j : Int} :
    (typedBlock s i j).length = (j + 1 - i).toNat := by
  simp [typedBlock]

theorem typedBlock_read {s : Array Int} {i j : Int} {k : Nat} (h : k < (typedBlock s i j).length) :
    (typedBlock s i j)[k] = typedSymbol s (i + (k : Int)) := by
  simp [typedBlock]

theorem typedBlock_tail (s : Array Int) {i j : Int} (h : i ≤ j) :
    typedBlock s i j = typedSymbol s i :: typedBlock s (i + 1) j := by
  unfold typedBlock
  have he : (j + 1 - i).toNat = (j + 1 - (i + 1)).toNat + 1 := by omega
  rw [he, List.range_succ_eq_map, List.map_cons, List.map_map]
  simp only [Int.natCast_zero, add_zero, List.cons.injEq, true_and]
  apply List.map_congr_left
  intro k _
  simp only [Function.comp_apply, Int.natCast_succ]
  rw [show i + ((k : Int) + 1) = i + 1 + (k : Int) by omega]

/-- The left scan keys cut at the first LMS at or after a position. The
right scan keys cut at the first LMS strictly after the position, except
that the sentinel's key is the sentinel itself. -/
def blockStart (s : Array Int) (strict : Bool) (i : Int) : Int :=
  if strict && decide (i < size s - 1) then i + 1 else i

theorem blockStart_bound {s : Array Int} {strict : Bool} {i : Int} (hi : i < size s) :
    blockStart s strict i < size s := by
  unfold blockStart
  split
  · simp at *
    omega
  · exact hi

noncomputable def blockEnd (s : Array Int) (strict : Bool) (i : Int) : Int := by
  classical
  exact if h : ∃ e, NextLms s (blockStart s strict i) e then Classical.choose h else i

theorem blockEnd_spec {s : Array Int} {strict : Bool} {i : Int} (hn : 1 < size s) (hi : i < size s)
    (hp : ∀ j, 0 ≤ j → j < size s - 1 → 0 < get s j)
    (hz : get s (size s - 1) = 0) :
    NextLms s (blockStart s strict i) (blockEnd s strict i) := by
  classical
  have he := next_lms_exists hn (blockStart_bound (strict := strict) hi) hp hz
  unfold blockEnd
  rw [dite_eq_left he]
  exact Classical.choose_spec he

theorem blockEnd_L {s : Array Int} {i : Int} (hn : 1 < size s) (hi : i + 1 < size s)
    (hL : ¬ IsS s i) (hp : ∀ j, 0 ≤ j → j < size s - 1 → 0 < get s j)
    (hz : get s (size s - 1) = 0) :
    blockEnd s false i = blockEnd s false (i + 1) ∧ blockEnd s false i = blockEnd s true i := by
  have hf := blockEnd_spec (strict := false) (i := i) hn (by omega) hp hz
  have hf' := blockEnd_spec (strict := false) (i := i + 1) hn hi hp hz
  have ht := blockEnd_spec (strict := true) (i := i) hn (by omega) hp hz
  simp only [blockStart, Bool.false_and, Bool.true_and, Bool.false_eq_true, decide_eq_true_eq, ite_false] at hf hf' ht
  have hfwd := hf.shift (fun h => hL h.2.2.2)
  rw [ite_eq_left (show i < size s - 1 by omega)] at ht
  exact ⟨hfwd.unique hf', hfwd.unique ht⟩

theorem blockEnd_S {s : Array Int} {i : Int} (hn : 1 < size s) (hi : i + 1 < size s)
    (hS : IsS s i) (hp : ∀ j, 0 ≤ j → j < size s - 1 → 0 < get s j)
    (hz : get s (size s - 1) = 0) :
    blockEnd s true i = blockEnd s true (i + 1) := by
  have hnon : ¬ LMS s (i + 1) := by
    intro h
    exact h.2.2.1 (by rwa [add_sub_cancel_right])
  have hi' : i + 1 < size s - 1 := by
    by_contra! ht
    have e : i + 1 = size s - 1 := by omega
    exact hnon (e.symm ▸ last_lms s hn hp hz)
  have h1 := blockEnd_spec (strict := true) (i := i) hn (by omega) hp hz
  have h2 := blockEnd_spec (strict := true) (i := i + 1) hn hi hp hz
  have hi0 : i < size s - 1 := by omega
  simp only [blockStart, Bool.true_and, decide_eq_true_eq, ite_eq_left hi0, ite_eq_left hi'] at h1 h2
  exact (h1.shift hnon).unique h2

noncomputable def inductionKey (s : Array Int) (strict : Bool) (i : Int) : List Int :=
  let e := blockEnd s strict i
  typedBlock s i e ++ [e]

theorem blockEnd_bounds {s : Array Int} {strict : Bool} {i : Int} (hn : 1 < size s) (hi : i < size s)
    (hp : ∀ j, 0 ≤ j → j < size s - 1 → 0 < get s j)
    (hz : get s (size s - 1) = 0) :
    i ≤ blockEnd s strict i ∧ LMS s (blockEnd s strict i) := by
  have h := blockEnd_spec (strict := strict) hn hi hp hz
  have hlo : i ≤ blockStart s strict i := by unfold blockStart; split <;> omega
  exact ⟨hlo.trans h.lower, h.member⟩

theorem inductionKey_cons {s : Array Int} {strict : Bool} {i : Int} (h : i ≤ blockEnd s strict i)
    (he : blockEnd s strict i = blockEnd s strict (i + 1)) :
    inductionKey s strict i = typedSymbol s i :: inductionKey s strict (i + 1) := by
  unfold inductionKey
  dsimp only
  rw [typedBlock_tail s h, he, List.cons_append]

theorem lex_from_difference {l r : List Int} (k : Nat) (hl : k < l.length) (hr : k < r.length)
    (he : ∀ (t : Nat) (_ht : t < k), l[t]'(by omega) = r[t]'(by omega)) (hlt : l[k] < r[k]) :
    l < r := by
  change List.Lex (· < ·) l r
  induction k generalizing l r with
  | zero =>
    cases l with
    | nil => simp at hl
    | cons a l =>
      cases r with
      | nil => simp at hr
      | cons b r => exact .rel hlt
  | succ k ih =>
    cases l with
    | nil => simp at hl
    | cons a l =>
      cases r with
      | nil => simp at hr
      | cons b r =>
        have hab : a = b := he 0 (by omega)
        subst b
        apply List.Lex.cons
        exact ih (by simpa using hl) (by simpa using hr)
          (fun t ht => he (t + 1) (by omega)) hlt

theorem key_direction {s : Array Int} {strict : Bool} {i : Int} (hi : 0 ≤ i)
    (hn : 1 < size s) (hij : i < blockEnd s strict i)
    (hi' : i + 1 < size s)
    (he : blockEnd s strict i = blockEnd s strict (i + 1))
    (hp : ∀ j, 0 ≤ j → j < size s - 1 → 0 < get s j)
    (hz : get s (size s - 1) = 0) :
    (IsS s i → inductionKey s strict i < inductionKey s strict (i + 1)) ∧
    (¬ IsS s i → inductionKey s strict (i + 1) < inductionKey s strict i) := by
  let e := blockEnd s strict i
  have hmem : LMS s e := (blockEnd_bounds (strict := strict) hn (by omega) hp hz).2
  obtain ⟨d, hd, hdn, hne, heq⟩ := run_end hi (by omega) hp hz
  have hdend : i + (d : Int) ≤ e := by
    by_contra! hbad
    have heqIdx (j : Int) (hj : i ≤ j) (hje : j ≤ e) : get s j = get s i := by
      have hh := heq (j - i).toNat (by omega)
      rw [show i + ((j - i).toNat : Int) = j by omega] at hh
      exact hh
    have hh : get s (e - 1) = get s e := (heqIdx (e - 1) (by omega) (by omega)).trans
      (heqIdx e (by omega) (by omega)).symm
    have ht := IsS.next (s := s) (i := e - 1) (by omega) (by have := hmem.2.1; omega) hp hz
    rw [sub_add_cancel] at ht
    exact hmem.2.2.1 (ht.mpr (Or.inr ⟨hh,hmem.2.2.2⟩))
  let k := d - 1
  have hk0 : k < d := by omega
  have hks : k + 1 = d := by omega
  have hb0 : k < (typedBlock s i e).length := by rw [typedBlock_size]; omega
  have hb1 : k < (typedBlock s (i + 1) e).length := by rw [typedBlock_size]; omega
  have read0 (u : Nat) (hu : u ≤ k) :
      (inductionKey s strict i)[u]'(by change _ < (typedBlock s i e ++ [e]).length; simp; omega) = typedSymbol s (i + (u : Int)) := by
    have hub : u < (typedBlock s i e).length := by omega
    exact (List.getElem_append_left hub).trans (typedBlock_read hub)
  have read1 (u : Nat) (hu : u ≤ k) :
      (inductionKey s strict (i + 1))[u]'(by unfold inductionKey; rw [← he]; change u < (typedBlock s (i+1) e ++ [e]).length; simp; omega) =
        typedSymbol s (i + 1 + (u : Int)) := by
    have hub : u < (typedBlock s (i + 1) e).length := by omega
    unfold inductionKey
    simp only [← he]
    exact (List.getElem_append_left hub).trans (typedBlock_read hub)
  have hprefix (u : Nat) (hu : u < k) :
      typedSymbol s (i + (u : Int)) = typedSymbol s (i + 1 + (u : Int)) := by
    have hu0 := heq u (by omega)
    have hu1 := heq (u + 1) (by omega)
    rw [show i + ((u + 1 : Nat) : Int) = i + (u : Int) + 1 by omega] at hu1
    have hx : i + 1 + (u : Int) = i + (u : Int) + 1 := by omega
    rw [hx]
    have hchar := hu0.trans hu1.symm
    have htype := IsS.next (s := s) (i := i + (u : Int)) (by omega) (by omega) hp hz
    simp [hchar] at htype
    exact typedSymbol_eq.mpr ⟨hchar, htype⟩
  have hrun := run_type hp hz d hi hdn hne heq
  have hlast : i + 1 + (k : Int) = i + (d : Int) := by omega
  have hkchar := heq k hk0
  have hlen0 : k < (inductionKey s strict i).length := by change _ < (typedBlock s i e ++ [e]).length; simp; omega
  have hlen1 : k < (inductionKey s strict (i+1)).length := by
    unfold inductionKey; rw [← he]; change k < (typedBlock s (i+1) e ++ [e]).length; simp; omega
  constructor
  · intro hS
    apply lex_from_difference k hlen0 hlen1
    · intro u hu
      rw [read0 u (by omega), read1 u (by omega), hprefix u hu]
    · rw [read0 k (by omega), read1 k (by omega), hlast]
      exact typedSymbol_lt.mpr (Or.inl (hkchar ▸ hrun.mp hS))
  · intro hL
    apply lex_from_difference k hlen1 hlen0
    · intro u hu
      rw [read0 u (by omega), read1 u (by omega), hprefix u hu]
    · rw [read0 k (by omega), read1 k (by omega), hlast]
      have hlt : get s (i + (d : Int)) < get s i := by
        have hnot : ¬ get s i < get s (i + (d : Int)) := fun h => hL (hrun.mpr h)
        omega
      exact typedSymbol_lt.mpr (Or.inl (hkchar.symm ▸ hlt))

end Proofs.Cpp.SuffixArray
