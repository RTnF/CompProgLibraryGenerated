import Proofs.Cpp.SuffixArray.Layout
import Mathlib.Algebra.Order.BigOperators.Group.List

open Proofs.Cpp

namespace Proofs.Cpp.SuffixArray

def lmsSpan (lms : Array Int) (i : Nat) : Int :=
  if i + 1 < lms.size then get lms ((i + 1 : Nat) : Int) - get lms (i : Int) else 0

theorem lmsSpan_nonneg {lms ids : Array Int} {type : Array Bool}
    (h : LmsPositions type lms ids (range 1 (size type))) (i : Nat) :
    0 ≤ lmsSpan lms i := by
  unfold lmsSpan
  split
  · have hlt := lms_strict h i (i + 1) (by omega) (by assumption)
    omega
  · omega

theorem lmsSpan_prefix_sum (lms : Array Int) (k : Nat) (hk : k < lms.size) :
    ((List.range k).map (lmsSpan lms)).sum = get lms (k : Int) - get lms 0 := by
  induction k with
  | zero => simp [get]
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_singleton, List.sum_singleton]
    rw [ih (by omega), lmsSpan, ite_eq_left hk]
    omega

theorem lmsSpan_total {s lms ids : Array Int} {type : Array Bool}
    (ht : Types s type 0) (h : LmsPositions type lms ids (range 1 (size type))) :
    ((List.range lms.size).map (lmsSpan lms)).sum ≤ size s := by
  by_cases he : lms.size = 0
  · have hn : 0 ≤ size s := by unfold size; omega
    simpa [he] using hn
  · have hpos : lms.size - 1 < lms.size := by omega
    have hc : lms.size = lms.size - 1 + 1 := by omega
    have hzero : lmsSpan lms (lms.size - 1) = 0 := by simp [lmsSpan, show ¬ lms.size - 1 + 1 < lms.size by omega]
    have hm (i : Nat) (hi : i < lms.size) : LMS s (get lms (i : Int)) := by
      apply (lms_membership ht h _).mp
      have hlist : i < lms.toList.length := by simpa using hi
      have hmem := List.getElem_mem (l := lms.toList) hlist
      simpa [get, getElem!_pos, hi] using hmem
    have hi0 := (hm 0 (by omega)).1
    have him := (hm (lms.size - 1) hpos).2.1
    have hlen : List.range lms.size = List.range (lms.size - 1) ++ [lms.size - 1] := by
      calc
        List.range lms.size = List.range (Nat.succ (lms.size - 1)) := congrArg List.range (by omega)
        _ = _ := List.range_succ
    rw [hlen, List.map_append, List.sum_append, lmsSpan_prefix_sum lms _ hpos]
    simp only [List.map_singleton, List.sum_singleton, hzero, add_zero]
    change 0 < get lms 0 at hi0
    omega

theorem naming_prefix_budget {s lms ids : Array Int} {type : Array Bool}
    (ht : Types s type 0) (h : LmsPositions type lms ids (range 1 (size type)))
    {order : List Nat} (hp : order.Perm (List.range lms.size)) (k : Nat) :
    ((order.take k).map (lmsSpan lms)).sum ≤ size s := by
  have hsum := (hp.map (lmsSpan lms)).sum_eq
  have hnonneg : 0 ≤ ((order.drop k).map (lmsSpan lms)).sum := by
    apply List.sum_nonneg
    intro x hmem
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hmem
    exact lmsSpan_nonneg h i
  have hsplit : ((order.take k).map (lmsSpan lms)).sum + ((order.drop k).map (lmsSpan lms)).sum =
      (order.map (lmsSpan lms)).sum := by rw [← List.sum_append, ← List.map_append, List.take_append_drop]
  have hb := lmsSpan_total ht h
  omega

/-- A size schedule after the first induced pass has selected and named all
LMS positions. Every recursive alphabet has at most as many symbols as its
sequence, and the recursive sequence is at most half as large. -/
inductive Schedule : List (Nat × Nat) → Prop
  | final (n upper : Nat) : Schedule [(n, upper)]
  | step (n upper m nextUpper : Nat) (rest : List (Nat × Nat))
      (half : 2 * m ≤ n) (alphabet : nextUpper + 1 ≤ m)
      (next : Schedule ((m, nextUpper) :: rest)) :
      Schedule ((n, upper) :: (m, nextUpper) :: rest)

def stageBudget (params : Nat × Nat) : Nat :=
  48 * params.1 + 12 * (params.2 + 1)

theorem recursion_budget {n upper : Nat} {rest : List (Nat × Nat)}
    (h : Schedule ((n, upper) :: rest)) :
    (((n, upper) :: rest).map stageBudget).sum ≤ 112 * n + 12 * (upper + 1) := by
  generalize he : (n, upper) :: rest = schedule at h
  induction h generalizing n upper rest with
  | final n' upper' =>
    simp only [List.cons.injEq, Prod.mk.injEq] at he
    rcases he with ⟨⟨rfl, rfl⟩, rfl⟩
    simp [stageBudget]; omega
  | step n' upper' m nextUpper rest' hhalf halphabet _ ih =>
    simp only [List.cons.injEq, Prod.mk.injEq] at he
    rcases he with ⟨⟨rfl, rfl⟩, rfl⟩
    have ht := ih (n := m) (upper := nextUpper) (rest := rest') rfl
    simp only [List.map_cons, List.sum_cons] at ht ⊢
    simp only [stageBudget] at *
    omega

/-- Upper bound on live vector elements and scalar locals of one frame,
counting the input, scans, output and temporary copies. -/
def frameCells (params : Nat × Nat) : Nat :=
  24 * params.1 + 8 * (params.2 + 1)

theorem frame_cells_cover (n m upper : Nat) (hn : 0 < n) (hm : 2*m ≤ n) :
    10*n + 6*m + 4*(upper+2) + 12 ≤ frameCells (n, upper) := by
  unfold frameCells
  omega

theorem workspace_bound {n upper : Nat} {rest : List (Nat × Nat)}
    (h : Schedule ((n, upper) :: rest)) :
    (((n, upper) :: rest).map frameCells).sum ≤ 112 * n + 12 * (upper + 1) := by
  refine le_trans (List.sum_le_sum ?_) (recursion_budget h)
  intro p _
  simp [frameCells, stageBudget]
  omega

theorem schedule_depth {n upper : Nat} {rest : List (Nat × Nat)}
    (h : Schedule ((n, upper) :: rest)) :
    ((n, upper) :: rest).length ≤ max 1 n := by
  generalize he : (n, upper) :: rest = schedule at h
  induction h generalizing n upper rest with
  | final n' upper' =>
    simp only [List.cons.injEq, Prod.mk.injEq] at he
    rcases he with ⟨⟨rfl, rfl⟩, rfl⟩
    simp
  | step n' upper' m nextUpper rest' hhalf halphabet _ ih =>
    simp only [List.cons.injEq, Prod.mk.injEq] at he
    rcases he with ⟨⟨rfl, rfl⟩, rfl⟩
    have htail := ih (n := m) (upper := nextUpper) (rest := rest') rfl
    rw [max_eq_right (by omega)] at htail
    rw [List.length_cons, max_eq_right (by omega)]
    omega

end Proofs.Cpp.SuffixArray
