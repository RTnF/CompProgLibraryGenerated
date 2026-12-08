import Proofs.Cpp.BipartiteMatchingCorrectness
import Proofs.Math.BipartiteMatchingMath
import Mathlib.Data.List.Sort

/-! # Breadth-first layers, shortest paths, deficit, and work -/

namespace Proofs.BipartiteMatching

/-- Entries awaiting a breadth-first scan lie in at most two consecutive layers. -/
def PendingLayerOrder : List Nat → Prop
  | [] => True
  | front :: rest => (front :: rest).Pairwise (· ≤ ·) ∧ ∀ d ∈ rest, d ≤ front + 1

theorem PendingLayerOrder.advance_append {front : Nat} {rest appended : List Nat}
    (order : PendingLayerOrder (front :: rest))
    (next : ∀ d ∈ appended, d = front + 1) :
    PendingLayerOrder (rest ++ appended) := by
  obtain ⟨ordered, levelCap⟩ := order
  obtain ⟨frontMin, restOrder⟩ := List.pairwise_cons.mp ordered
  have addedOrder : appended.Pairwise (· ≤ ·) :=
    List.pairwise_iff_forall_sublist.mpr (by
      intro a b h
      exact le_of_eq ((next a (h.subset (by simp))).trans (next b (h.subset (by simp))).symm))
  have combined : (rest ++ appended).Pairwise (· ≤ ·) :=
    List.pairwise_append.mpr ⟨restOrder, addedOrder, fun a ha b hb => (next b hb) ▸ levelCap a ha⟩
  cases rest with
  | nil =>
    cases appended with
    | nil => trivial
    | cons first tail =>
      refine ⟨combined, fun d hd => ?_⟩
      have a := next first (by simp)
      have b := next d (List.mem_cons_of_mem _ hd)
      omega
  | cons first tail =>
    refine ⟨combined, fun d hd => ?_⟩
    have afterFront := frontMin first (by simp)
    rcases List.mem_append.mp hd with earlier | added
    · have := levelCap d (List.mem_cons_of_mem _ earlier)
      omega
    · have := next d added
      omega

theorem PendingLayerOrder.zeros (levels : List Nat) (zero : ∀ d ∈ levels, d = 0) :
    PendingLayerOrder levels := by
  cases levels with
  | nil => trivial
  | cons first rest =>
    refine ⟨List.pairwise_iff_forall_sublist.mpr ?_, fun v hv => ?_⟩
    · intro a b h
      rw [zero a (h.subset (by simp)), zero b (h.subset (by simp))]
    · rw [zero v (List.mem_cons_of_mem _ hv)]
      omega

structure LayerOrder (scanned pending : List Nat) : Prop where
  sorted : (scanned ++ pending).Pairwise (· ≤ ·)
  front : PendingLayerOrder pending

theorem LayerOrder.cap {scanned pending : List Nat} {k : Nat}
    (order : LayerOrder scanned (k :: pending)) :
    ∀ x ∈ scanned ++ k :: pending, x ≤ k + 1 := by
  intro x seen
  rcases List.mem_append.mp seen with done | queued
  · have bound := (List.pairwise_append.mp order.sorted).2.2 x done k (by simp)
    omega
  · rcases List.mem_cons.mp queued with rfl | later
    · omega
    · exact order.front.2 _ later

theorem LayerOrder.advance {scanned waiting added : List Nat} {k : Nat}
    (order : LayerOrder scanned (k :: waiting))
    (next : ∀ n ∈ added, n = k + 1) :
    LayerOrder (scanned ++ [k]) (waiting ++ added) := by
  have appended : added.Pairwise (· ≤ ·) := List.pairwise_iff_forall_sublist.mpr (by
    intro a b h
    rw [next a (h.subset (by simp)), next b (h.subset (by simp))])
  have all : ((scanned ++ k :: waiting) ++ added).Pairwise (· ≤ ·) :=
    List.pairwise_append.mpr ⟨order.sorted, appended, fun x hx y hy => (next y hy) ▸ order.cap x hx⟩
  refine ⟨?_, PendingLayerOrder.advance_append order.front next⟩
  simpa [List.append_assoc] using all

end Proofs.BipartiteMatching

open Proofs.Cpp

namespace Proofs.BipartiteMatching

def queueRanks (s : BfsState) : List Nat :=
  s.2.2.toList.map fun u => (Cpp.get s.2.1 u).toNat

theorem bfsScan_ranks {right : Array Int} (level v : Int) (s : BfsState)
    (nonneg : 0 ≤ level) (front : Frontier s.2.1 s.2.2) (labels : NonnegativeLayers s)
    (mateBounds : Cpp.get right v = -1 ∨ 0 ≤ Cpp.get right v ∧ (Cpp.get right v).toNat < s.2.1.size) :
    ∃ tail, queueRanks (bfsScan right level s v) = queueRanks s ++ tail ∧
      ∀ d ∈ tail, d = level.toNat := by
  simp only [bfsScan]
  split
  · exact ⟨[], by simp [queueRanks], by simp⟩
  · rename_i taken
    split
    · rename_i discovered
      obtain ⟨mate0, mateBound⟩ := mateBounds.resolve_left taken
      let mate := Cpp.get right v
      let updated := Cpp.set s.2.1 mate level
      have mateRank : Cpp.get updated mate = level := by
        change (Cpp.set s.2.1 mate level)[mate.toNat]! = _
        rw [getElemBang_set _ _ _ _ mateBound, if_pos rfl]
      have unchanged : s.2.2.toList.map (fun u => (Cpp.get updated u).toNat) = queueRanks s := by
        unfold queueRanks
        apply List.map_congr_left
        intro u member
        have label := labels u member
        have u0 := (front.inside u member).1
        have equal : Cpp.get s.2.1 u = ((Cpp.get s.2.1 u).toNat : Int) :=
          (Int.toNat_of_nonneg label).symm
        rw [Cpp.mark_preserves_level s.2.1 mate mateBound mate0 discovered.2 level u _ u0 equal, Int.toNat_natCast]
      refine ⟨[level.toNat], ?_, by simp⟩
      change (s.2.2.push mate).toList.map (fun u => (Cpp.get updated u).toNat) = _
      rw [Array.toList_push, List.map_append, unchanged]
      simp only [List.map_cons, List.map_nil, mateRank]
    · exact ⟨[], by simp [queueRanks], by simp⟩

theorem bfsScan_row_ranks {right : Array Int} (level : Int) (row : List Int) (s : BfsState)
    (nonneg : 0 ≤ level) (front : Frontier s.2.1 s.2.2) (labels : NonnegativeLayers s)
    (mateBounds : ∀ v ∈ row, Cpp.get right v = -1 ∨ 0 ≤ Cpp.get right v ∧
      (Cpp.get right v).toNat < s.2.1.size) :
    ∃ tail, queueRanks (row.foldl (bfsScan right level) s) = queueRanks s ++ tail ∧
      ∀ d ∈ tail, d = level.toNat := by
  induction row generalizing s with
  | nil => exact ⟨[], by simp, by simp⟩
  | cons v more ih =>
    let next := bfsScan right level s v
    have hv := mateBounds v (by simp)
    have step := bfsScan_step right level v s (by omega) front hv
    obtain ⟨added, first, same⟩ := bfsScan_ranks level v s nonneg front labels hv
    have remaining : ∀ u ∈ more, Cpp.get right u = -1 ∨ 0 ≤ Cpp.get right u ∧
        (Cpp.get right u).toNat < next.2.1.size := by
      intro w hw
      rw [show next.2.1.size = s.2.1.size from step.2.1]
      exact mateBounds w (List.mem_cons_of_mem _ hw)
    obtain ⟨later, rest, eq⟩ := ih next step.1
      (bfsScan_nonnegative right level v s nonneg labels front hv) remaining
    refine ⟨added ++ later, ?_, ?_⟩
    · change queueRanks (more.foldl (bfsScan right level) next) = _
      rw [rest, first, List.append_assoc]
    · intro d hd
      rcases List.mem_append.mp hd with before | after
      · exact same d before
      · exact eq d after

def OrderedFront (i : Nat) (s : BfsState) : Prop :=
  LayerOrder ((queueRanks s).take i) ((queueRanks s).drop i)

theorem queueRanks_length (s : BfsState) : (queueRanks s).length = s.2.2.size := by simp [queueRanks]

private theorem queueRanks_at (s : BfsState) (i : Nat) (pending : i < s.2.2.size) :
    (queueRanks s)[i]'(by rw [queueRanks_length]; exact pending) =
      (Cpp.get s.2.1 (Cpp.get s.2.2 (i : Int))).toNat := by
  simp [queueRanks, Cpp.get, getElem!_pos s.2.2 i pending]

theorem OrderedFront.known_bound {s : BfsState} {i : Nat}
    (ordered : OrderedFront i s) (pending : i < s.2.2.size) {u : Int} (known : u ∈ s.2.2.toList) :
    (Cpp.get s.2.1 u).toNat ≤ (Cpp.get s.2.1 (Cpp.get s.2.2 (i : Int))).toNat + 1 := by
  have bound : i < (queueRanks s).length := by rwa [queueRanks_length]
  unfold OrderedFront at ordered
  rw [List.drop_eq_getElem_cons bound, queueRanks_at s i pending] at ordered
  apply ordered.cap
  rw [← queueRanks_at s i pending, ← List.drop_eq_getElem_cons bound, List.take_append_drop]
  exact List.mem_map.mpr ⟨u, known, rfl⟩

theorem OrderedFront.advance {s out : BfsState} {i : Nat}
    (ordered : OrderedFront i s) (pending : i < s.2.2.size) (added : List Nat)
    (extended : queueRanks out = queueRanks s ++ added)
    (newLevel : ∀ k ∈ added, k = (Cpp.get s.2.1 (Cpp.get s.2.2 (i : Int))).toNat + 1) :
    OrderedFront (i + 1) out := by
  have hi : i < (queueRanks s).length := by rwa [queueRanks_length]
  unfold OrderedFront at ordered ⊢
  rw [List.drop_eq_getElem_cons hi, queueRanks_at s i pending] at ordered
  rw [extended, List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by omega)]
  rw [List.take_succ_eq_append_getElem hi, queueRanks_at s i pending]
  exact LayerOrder.advance ordered newLevel

theorem OrderedFront.seed {d q : Array Int} (zero : ∀ u ∈ q.toList, Cpp.get d u = 0) :
    OrderedFront 0 (-1, d, q) := by
  have ranksZero : ∀ k ∈ queueRanks (-1, d, q), k = 0 := by
    intro k member
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp member
    simp [zero u hu]
  have pending := PendingLayerOrder.zeros (queueRanks (-1,d,q)) ranksZero
  constructor
  · simp only [List.take_zero, List.drop_zero, List.nil_append]
    apply List.pairwise_iff_forall_sublist.mpr
    intro a b pair
    rw [ranksZero a (pair.subset (by simp)), ranksZero b (pair.subset (by simp))]
  · exact pending

theorem LayerFrame.selected {rows : Array (Array Int)} {left right : Array Int} {i : Int} {s : BfsState}
    (frame : LayerFrame rows left right i s) (pending : i.toNat < s.2.2.size) :
    Cpp.get s.2.2 i ∈ s.2.2.toList := by
  unfold Cpp.get
  rw [getElem!_pos s.2.2 i.toNat pending]
  exact Array.getElem_mem_toList pending

theorem LayerFrame.selected_mates {rows : Array (Array Int)} {left right : Array Int} {i : Int} {s : BfsState}
    (frame : LayerFrame rows left right i s) (rowSize : rows.size = left.size)
    (validRows : ValidRowRights rows right) (matchingInput : InverseExcept (Adjacent rows) left right (-1))
    (pending : i.toNat < s.2.2.size) :
    ∀ v ∈ (Cpp.get rows (Cpp.get s.2.2 i)).toList, Cpp.get right v = -1 ∨
        0 ≤ Cpp.get right v ∧ (Cpp.get right v).toNat < s.2.1.size := by
  intro v mem
  obtain ⟨u0, uBound⟩ := frame.frontier.inside _ (frame.selected pending)
  have ub : (Cpp.get s.2.2 i).toNat < rows.size := by simpa [rowSize, ← frame.size] using uBound
  obtain ⟨v0, vb⟩ := validRows _ u0 ub v mem
  rcases matchingInput.backward v.toNat vb with impossible | free | ⟨hv, hbound, _⟩
  · omega
  · exact Or.inl free
  · exact Or.inr ⟨hv, by simpa [Cpp.get, frame.size] using hbound⟩

theorem LayerFrame.advance_order {rows : Array (Array Int)} {left right : Array Int} {i : Int} {s : BfsState}
    (frame : LayerFrame rows left right i s) (ordered : OrderedFront i.toNat s) (rowSize : rows.size = left.size)
    (validRows : ValidRowRights rows right) (matchingInput : InverseExcept (Adjacent rows) left right (-1))
    (pending : i.toNat < s.2.2.size) :
    let u := Cpp.get s.2.2 i
    let level := Cpp.get s.2.1 u + 1
    OrderedFront (i + 1).toNat ((Cpp.get rows u).toList.foldl (bfsScan right level) s) := by
  intro u level
  have d0 : 0 ≤ Cpp.get s.2.1 u := frame.nonnegative _ (frame.selected pending)
  have rank : level.toNat = (Cpp.get s.2.1 u).toNat + 1 := by
    change (Cpp.get s.2.1 u + 1).toNat = _
    omega
  have simple : (Cpp.get s.2.2 (i.toNat : Int)) = u := by
    change Cpp.get s.2.2 (i.toNat : Int) = Cpp.get s.2.2 i
    rw [Int.toNat_of_nonneg frame.nonneg]
  have positive : 0 ≤ level := by change 0 ≤ Cpp.get s.2.1 u + 1; omega
  obtain ⟨added, ranks, new⟩ := bfsScan_row_ranks level _ s positive frame.frontier frame.nonnegative
    (frame.selected_mates rowSize validRows matchingInput pending)
  have equiv : (i + 1).toNat = i.toNat + 1 := by have := frame.nonneg; omega
  rw [equiv]
  apply ordered.advance pending added ranks
  intro k mem
  rw [new k mem, rank, simple]

end Proofs.BipartiteMatching

open Proofs.Cpp

namespace Proofs.BipartiteMatching

theorem bfsScan_row_first_or_same (right : Array Int) (level : Int) (row : List Int) (s : BfsState) :
    let out := row.foldl (bfsScan right level) s
    (out.1 = s.1 ∨ out.1 = level) ∧
      (∀ v ∈ row, Cpp.get right v = -1 → out.1 = level) := by
  induction row generalizing s with
  | nil => simp
  | cons v rest ih =>
    let mid := bfsScan right level s v
    have final := ih mid
    have m : mid.1 = s.1 ∨ mid.1 = level := by
      simp only [mid, bfsScan]
      split
      · exact Or.inr rfl
      · split <;> exact Or.inl rfl
    have free : Cpp.get right v = -1 → mid.1 = level := by
      intro eq
      simp [mid, bfsScan, eq]
    dsimp only [List.foldl_cons]
    refine ⟨?_, ?_⟩
    · rcases final.1 with same | found
      · rwa [same]
      · exact Or.inr found
    · intro u hu hfree
      rcases List.mem_cons.mp hu with rfl | tail
      · rcases final.1 with same | found
        · exact same.trans (free hfree)
        · exact found
      · exact final.2 u tail hfree

theorem bfsScan_row_preserves {right : Array Int} (level : Int) (row : List Int) (s : BfsState)
    (front : Frontier s.2.1 s.2.2) (positive : 0 ≤ level)
    (bounds : ∀ v ∈ row, Cpp.get right v = -1 ∨ 0 ≤ Cpp.get right v ∧
      (Cpp.get right v).toNat < s.2.1.size) :
    ∀ u n, 0 ≤ u → Cpp.get s.2.1 u = (n : Nat) →
      Cpp.get (row.foldl (bfsScan right level) s).2.1 u = n := by
  induction row generalizing s with
  | nil => exact fun _ _ _ h => h
  | cons v rest ih =>
    let mid := bfsScan right level s v
    have hv := bounds v (by simp)
    have step := bfsScan_step right level v s (by omega) front hv
    intro u n u0 label
    have midLabel := bfsScan_conserves_labels level v s hv u n u0 label
    have rightBounds : ∀ w ∈ rest, Cpp.get right w = -1 ∨
        0 ≤ Cpp.get right w ∧ (Cpp.get right w).toNat < mid.2.1.size := by
      intro w hw
      rw [show mid.2.1.size = s.2.1.size from step.2.1]
      exact bounds w (List.mem_cons_of_mem _ hw)
    exact ih mid step.1 rightBounds u n u0 midLabel

end Proofs.BipartiteMatching

open Proofs.Cpp

namespace Proofs.BipartiteMatching

def NextRankAtLeast (i : Nat) (s : BfsState) : Prop :=
  s.1 ≠ -1 → 0 < s.1 ∧ ∀ k ∈ (queueRanks s).drop i, s.1 ≤ (k : Int) + 1

theorem NextRankAtLeast.selected {s : BfsState} {i : Int}
    (bound : NextRankAtLeast i.toNat s) (i0 : 0 ≤ i) (pending : i.toNat < s.2.2.size)
    (u0 : 0 ≤ Cpp.get s.2.1 (Cpp.get s.2.2 i)) (found : s.1 ≠ -1) :
    s.1 ≤ Cpp.get s.2.1 (Cpp.get s.2.2 i) + 1 := by
  have hi : i.toNat < (queueRanks s).length := by rwa [queueRanks_length]
  have belongs : (queueRanks s)[i.toNat] ∈ (queueRanks s).drop i.toNat := by
    exact List.mem_drop_iff_getElem.mpr ⟨0, by simpa using hi, by simp⟩
  have lookup : (queueRanks s)[i.toNat] = (Cpp.get s.2.1 (Cpp.get s.2.2 i)).toNat := by
    simp [queueRanks, Cpp.get, getElem!_pos s.2.2 i.toNat pending]
  have h := (bound found).2 _ belongs
  rwa [lookup, Int.toNat_of_nonneg u0] at h

theorem NextRankAtLeast.advance {s next : BfsState} {i level : Nat}
    (ordered : OrderedFront i s) (pending : i < (queueRanks s).length)
    (current : (queueRanks s)[i] = level)
    (extended : ∃ added, queueRanks next = queueRanks s ++ added ∧ ∀ k ∈ added, k = level + 1)
    (shortest : next.1 = -1 ∨ next.1 = (level : Int) + 1) :
    NextRankAtLeast (i + 1) next := by
  intro found
  have known := shortest.resolve_left found
  refine ⟨by omega, ?_⟩
  intro k member
  obtain ⟨added, eq, new⟩ := extended
  rw [eq, List.drop_append_of_le_length (by omega)] at member
  rcases List.mem_append.mp member with old | fresh
  · have ordered := ordered.front
    rw [List.drop_eq_getElem_cons pending, current] at ordered
    have below := (List.pairwise_cons.mp ordered.1).1 k old
    omega
  · have := new k fresh
    omega

theorem LayerFrame.advance_threshold {rows : Array (Array Int)} {left right : Array Int} {i : Int} {s : BfsState}
    (frame : LayerFrame rows left right i s) (ordered : OrderedFront i.toNat s) (previous : NextRankAtLeast i.toNat s)
    (rowSize : rows.size = left.size) (validRows : ValidRowRights rows right)
    (matchingInput : InverseExcept (Adjacent rows) left right (-1)) (pending : i.toNat < s.2.2.size)
    (scan : s.1 ≠ -1 → Cpp.get s.2.1 (Cpp.get s.2.2 i) + 1 ≤ s.1) :
    let u := Cpp.get s.2.2 i
    let level := Cpp.get s.2.1 u + 1
    let next := (Cpp.get rows u).toList.foldl (bfsScan right level) s
    NextRankAtLeast (i + 1).toNat next ∧ (next.1 = -1 ∨ next.1 = level) := by
  intro u level next
  have d0 : 0 ≤ Cpp.get s.2.1 u := frame.nonnegative _ (frame.selected pending)
  have lev : level = ((Cpp.get s.2.1 u).toNat : Int) + 1 := by
    change Cpp.get s.2.1 u + 1 = _
    rw [Int.toNat_of_nonneg d0]
  have positive : 0 ≤ level := by rw [lev]; omega
  have current : s.1 = -1 ∨ s.1 = level := by
    by_cases sentinel : s.1 = -1
    · exact Or.inl sentinel
    · exact Or.inr (le_antisymm (previous.selected frame.nonneg pending d0 sentinel) (scan sentinel))
  have h1 := (bfsScan_row_first_or_same right level (Cpp.get rows u).toList s).1
  have shortest : next.1 = -1 ∨ next.1 = level := by
    rcases h1 with same | updated
    · change next.1 = s.1 at same
      rwa [same]
    · exact Or.inr updated
  refine ⟨?_, shortest⟩
  have hi : i.toNat < (queueRanks s).length := by rwa [queueRanks_length]
  have atFront : (queueRanks s)[i.toNat] = (Cpp.get s.2.1 u).toNat := by
    simp [queueRanks, u, Cpp.get, getElem!_pos s.2.2 i.toNat pending]
  have idx : (i + 1).toNat = i.toNat + 1 := by have := frame.nonneg; omega
  rw [idx]
  apply NextRankAtLeast.advance ordered hi atFront ?_ (by simpa only [lev] using shortest)
  obtain ⟨added, eq, addedAt⟩ := bfsScan_row_ranks level (Cpp.get rows u).toList s positive frame.frontier
    frame.nonnegative (frame.selected_mates rowSize validRows matchingInput pending)
  refine ⟨added, eq, ?_⟩
  intro k member
  rw [addedAt k member, lev]
  omega

end Proofs.BipartiteMatching

open Proofs.Cpp

namespace Proofs.BipartiteMatching

def cappedRank (distance : Array Int) (cap : Nat) (u : Int) : Nat :=
  if 0 ≤ Cpp.get distance u then min (Cpp.get distance u).toNat cap else cap

theorem cappedRank_le (distance : Array Int) (cap : Nat) (u : Int) :
    cappedRank distance cap u ≤ cap := by
  by_cases regular : 0 ≤ Cpp.get distance u
  · simp [cappedRank, regular]
  · simp [cappedRank, regular]

private theorem min_step (cap u v : Nat) (edge : v ≤ u + 1) : min v cap ≤ min u cap + 1 := by
  by_cases small : cap ≤ u
  · have := min_le_right v cap
    rw [min_eq_right small]
    omega
  · rw [min_eq_left (by omega : u ≤ cap)]
    exact (min_le_left v cap).trans edge

def CappedRow (rows : Array (Array Int)) (right distance : Array Int) (cap : Nat) (u : Int) : Prop :=
  ∀ v ∈ (Cpp.get rows u).toList,
    let mate := Cpp.get right v
    if mate = -1 then cap ≤ cappedRank distance cap u + 1
    else cappedRank distance cap mate ≤ cappedRank distance cap u + 1

theorem CappedRow.of_capped_source (rows : Array (Array Int)) (right distance : Array Int) (cap : Nat) (u : Int)
    (large : cap ≤ cappedRank distance cap u + 1) : CappedRow rows right distance cap u := by
  intro v hv
  dsimp only
  split
  · exact large
  · exact (cappedRank_le _ _ _).trans large

def RowsHaveBounds (rows : Array (Array Int)) (right : Array Int) (i : Nat) (s : BfsState) : Prop :=
  ∀ cap : Nat, s.1 = -1 ∨ (cap : Int) ≤ s.1 →
    ∀ u ∈ s.2.2.toList.take i, CappedRow rows right s.2.1 cap u

theorem cappedRank_not_increasing {before after : Array Int} {u : Int}
    (cap : Nat) (preserved : 0 ≤ Cpp.get before u → Cpp.get after u = Cpp.get before u) :
    cappedRank after cap u ≤ cappedRank before cap u := by
  by_cases known : 0 ≤ Cpp.get before u
  · simp [cappedRank, preserved known]
  · exact (cappedRank_le after cap u).trans (by simp [cappedRank, known])

private theorem processed_after_row {s out : BfsState} {i : Nat} {k : Nat} {added : List Nat}
    (ordered : OrderedFront i s) (pending : i < s.2.2.size)
    (atFront : (Cpp.get s.2.1 (Cpp.get s.2.2 (i : Int))).toNat + 1 = k)
    (extended : queueRanks out = queueRanks s ++ added) (new : ∀ v ∈ added, v = k) :
    ∀ u ∈ out.2.2.toList, (Cpp.get out.2.1 u).toNat ≤ k := by
  intro u member
  have rankMem : (Cpp.get out.2.1 u).toNat ∈ queueRanks out := List.mem_map.mpr ⟨u, member, rfl⟩
  rw [extended] at rankMem
  rcases List.mem_append.mp rankMem with old | added
  · obtain ⟨w, inQueue, matchRank⟩ := List.mem_map.mp old
    have h := ordered.known_bound pending inQueue
    rwa [matchRank, atFront] at h
  · exact (new _ added).le

theorem LayerFrame.advance_row_bounds {rows : Array (Array Int)} {left right : Array Int} {i : Int} {s : BfsState}
    (frame : LayerFrame rows left right i s) (ordered : OrderedFront i.toNat s) (threshold : NextRankAtLeast i.toNat s)
    (bounds : RowsHaveBounds rows right i.toNat s) (rowSize : rows.size = left.size)
    (validRows : ValidRowRights rows right) (matchingInput : InverseExcept (Adjacent rows) left right (-1))
    (pending : i.toNat < s.2.2.size)
    (scan : s.1 ≠ -1 → Cpp.get s.2.1 (Cpp.get s.2.2 i) + 1 ≤ s.1) :
    let source := Cpp.get s.2.2 i
    let level := Cpp.get s.2.1 source + 1
    let next := (Cpp.get rows source).toList.foldl (bfsScan right level) s
    RowsHaveBounds rows right (i + 1).toNat next := by
  intro source level next
  have sourceMem : source ∈ s.2.2.toList := frame.selected pending
  have source0 : 0 ≤ source := (frame.frontier.inside source sourceMem).1
  have sourceLevel : 0 ≤ Cpp.get s.2.1 source := frame.nonnegative source sourceMem
  have levelEq : level.toNat = (Cpp.get s.2.1 source).toNat + 1 := by
    change (Cpp.get s.2.1 source + 1).toNat = _
    omega
  have level0 : 0 ≤ level := by change 0 ≤ Cpp.get s.2.1 source + 1; omega
  have hNotSentinel : level ≠ -1 := by omega
  let row := (Cpp.get rows source).toList
  have rowMates := frame.selected_mates rowSize validRows matchingInput pending
  have witness := bfsScan_row right level row s hNotSentinel frame.frontier rowMates
  have append := bfsScan_row_prefix right level row s
  have nonnegative := bfsScan_row_nonnegative right level row s level0 frame.nonnegative frame.frontier rowMates
  have after := (frame.advance_threshold ordered threshold rowSize validRows matchingInput pending scan).2
  have conserved (u : Int) (u0 : 0 ≤ u) (known : 0 ≤ Cpp.get s.2.1 u) :
      Cpp.get next.2.1 u = Cpp.get s.2.1 u := by
    have h := bfsScan_row_preserves level row s frame.frontier level0 rowMates u (Cpp.get s.2.1 u).toNat u0
      (Int.toNat_of_nonneg known).symm
    rwa [Int.toNat_of_nonneg known] at h
  obtain ⟨added, ranksSame, addedAt⟩ := bfsScan_row_ranks level row s level0 frame.frontier frame.nonnegative rowMates
  have boundAfter : ∀ u ∈ next.2.2.toList, (Cpp.get next.2.1 u).toNat ≤ level.toNat := by
    apply processed_after_row ordered pending ?_ ranksSame addedAt
    rw [levelEq]
    congr 2
  have consume : (i + 1).toNat = i.toNat + 1 := by have := frame.nonneg; omega
  have inside : i.toNat < s.2.2.toList.length := by simpa using pending
  have nextTaken : next.2.2.toList.take (i + 1).toNat = s.2.2.toList.take i.toNat ++ [source] := by
    obtain ⟨added, appendEq⟩ := append
    change next.2.2.toList.take _ = _
    rw [consume, ← appendEq, List.take_append_of_le_length (by omega), List.take_succ_eq_append_getElem inside]
    simp [source, Cpp.get, getElem!_pos s.2.2 i.toNat pending]
  intro cap limit u mem
  rw [nextTaken] at mem
  rcases List.mem_append.mp mem with before | last
  · have priorLimit : s.1 = -1 ∨ (cap : Int) ≤ s.1 := by
      by_cases no : s.1 = -1
      · exact Or.inl no
      · right
        have outLe : next.1 ≤ s.1 := by
          rcases (bfsScan_row_first_or_same right level row s).1 with old | changed
          · change next.1 = s.1 at old
            omega
          · change next.1 = level at changed
            exact changed ▸ scan no
        have notBack : next.1 ≠ -1 := fun h => no (witness.2.2.2 h).1
        exact (limit.resolve_left notBack).trans outLe
    have inQueue := (List.take_sublist _ _).subset before
    have oldRow := bounds cap priorLimit u before
    have same : cappedRank next.2.1 cap u = cappedRank s.2.1 cap u := by
      unfold cappedRank
      rw [conserved u (frame.frontier.inside u inQueue).1 (frame.nonnegative u inQueue)]
    intro v adjacent
    have old := oldRow v adjacent
    dsimp only at old ⊢
    rw [same]
    by_cases taken : Cpp.get right v = -1
    · simpa [taken] using old
    · rw [if_neg taken] at old ⊢
      have ub : u.toNat < rows.size := by
        simpa [rowSize, ← frame.size] using (frame.frontier.inside u inQueue).2
      obtain ⟨v0, vb⟩ := validRows u (frame.frontier.inside u inQueue).1 ub v adjacent
      rcases matchingInput.backward v.toNat vb with impossible | free | ⟨mate0, _, _⟩
      · omega
      · exact (taken free).elim
      · exact (cappedRank_not_increasing cap (conserved _ mate0)).trans old
  · have same := List.mem_singleton.mp last
    subst u
    intro v adjacent
    have top := conserved source source0 sourceLevel
    dsimp only
    by_cases found : next.1 = -1
    · obtain ⟨taken, seen⟩ := (witness.2.2.2 found).2 v adjacent
      rw [if_neg taken]
      have targetLevel := nonnegative _ seen
      have reaches := boundAfter _ seen
      unfold cappedRank
      rw [if_pos targetLevel, top, if_pos sourceLevel]
      exact min_step cap _ _ (reaches.trans_eq levelEq)
    · have exit : next.1 = level := after.resolve_left found
      have capAt : cap ≤ level.toNat := by
        have h := limit.resolve_left found
        rw [exit] at h
        omega
      have large : cap ≤ cappedRank next.2.1 cap source + 1 := by
        unfold cappedRank
        rw [top, if_pos sourceLevel]
        by_cases h : cap ≤ (Cpp.get s.2.1 source).toNat
        · rw [min_eq_right h]; omega
        · rw [min_eq_left (by omega : (Cpp.get s.2.1 source).toNat ≤ cap)]
          omega
      exact CappedRow.of_capped_source rows right next.2.1 cap source large v adjacent

end Proofs.BipartiteMatching

open Std.Do Proofs.Cpp Proofs.Cpp.Gen

namespace Proofs.BipartiteMatching

def RootLabels (left distance : Array Int) : Prop :=
  ∀ u, 0 ≤ u → u.toNat < left.size → Cpp.get left u = -1 → Cpp.get distance u = 0

structure BfsDistanceCertificate (rows : Array (Array Int)) (left right : Array Int) (s : BfsState) : Prop where
  positive : s.1 ≠ -1 → 0 < s.1
  roots : RootLabels left s.2.1
  edges : s.1 ≠ -1 → ∀ u, 0 ≤ u → u.toNat < left.size → CappedRow rows right s.2.1 s.1.toNat u

theorem RootLabels.seed (left distance : Array Int)
    (labels : ∀ i, i < left.size → distance[i]! = if left[i]! = -1 then 0 else -1) :
    RootLabels left distance := by
  intro u _ inside free
  change left[u.toNat]! = -1 at free
  change distance[u.toNat]! = 0
  rw [labels _ inside, if_pos free]

theorem LayerFrame.advance_roots_zero {rows : Array (Array Int)} {left right : Array Int} {i : Int} {s : BfsState}
    (frame : LayerFrame rows left right i s) (roots : RootLabels left s.2.1) (rowSize : rows.size = left.size)
    (validRows : ValidRowRights rows right) (matchingInput : InverseExcept (Adjacent rows) left right (-1))
    (pending : i.toNat < s.2.2.size) :
    let source :=  Cpp.get s.2.2 i
    let level := Cpp.get s.2.1 source + 1
    let next := (Cpp.get rows source).toList.foldl (bfsScan right level) s
    RootLabels left next.2.1 := by
  intro source level next root root0 inside free
  have h0 := frame.nonnegative _ (frame.selected pending)
  have l0 : 0 ≤ level := by change 0 ≤ Cpp.get s.2.1 (Cpp.get s.2.2 i) + 1; omega
  exact bfsScan_row_preserves level _ s frame.frontier l0
    (frame.selected_mates rowSize validRows matchingInput pending) root 0 root0 (roots root root0 inside free)

theorem LayerFrame.finish_distance {rows : Array (Array Int)} {left right : Array Int} {i : Int} {s : BfsState}
    (frame : LayerFrame rows left right i s) (ordered : OrderedFront i.toNat s) (threshold : NextRankAtLeast i.toNat s)
    (rowBounds : RowsHaveBounds rows right i.toNat s) (roots : RootLabels left s.2.1)
    (done : s.2.2.size ≤ i.toNat ∨ (i.toNat < s.2.2.size ∧
      s.1 ≠ -1 ∧ s.1 < Cpp.get s.2.1 (Cpp.get s.2.2 i) + 1)) :
    BfsDistanceCertificate rows left right s := by
  refine ⟨fun found => (threshold found).1, roots, ?_⟩
  intro found u u0 ub
  have shortest := (threshold found).1
  by_cases scanned : u ∈ s.2.2.toList.take i.toNat
  · apply rowBounds _ (Or.inr ?_) u scanned
    rw [Int.toNat_of_nonneg (by omega)]
  · apply CappedRow.of_capped_source
    have ub' : u.toNat < s.2.1.size := by simpa [frame.size] using ub
    by_cases entered : u ∈ s.2.2.toList
    · have memDrop : u ∈ s.2.2.toList.drop i.toNat := by
        have membership : u ∈ s.2.2.toList.take i.toNat ++ s.2.2.toList.drop i.toNat := by
          rwa [List.take_append_drop]
        exact (List.mem_append.mp membership).resolve_left scanned
      have earlier : ¬ s.2.2.size ≤ i.toNat := by
        intro exhausted
        rw [List.drop_eq_nil_iff.mpr (by simpa using exhausted)] at memDrop
        contradiction
      obtain ⟨pending, finiteExit, below⟩ := done.resolve_left earlier
      let atHead := Cpp.get s.2.2 i
      have head0 : 0 ≤ Cpp.get s.2.1 atHead := frame.nonnegative _ (frame.selected pending)
      have label0 := frame.nonnegative u entered
      have rankInDrop : (Cpp.get s.2.1 u).toNat ∈ (queueRanks s).drop i.toNat := by
        unfold queueRanks
        rw [← List.map_drop]
        exact List.mem_map.mpr ⟨u, memDrop, rfl⟩
      have inRank : i.toNat < (queueRanks s).length := by rwa [queueRanks_length]
      have headEq : (queueRanks s)[i.toNat] = (Cpp.get s.2.1 atHead).toNat := by
        simp [queueRanks, atHead, Cpp.get, getElem!_pos s.2.2 i.toNat pending]
      have tailOrder := ordered.front
      rw [List.drop_eq_getElem_cons inRank, headEq] at tailOrder rankInDrop
      have largest : (Cpp.get s.2.1 atHead).toNat ≤ (Cpp.get s.2.1 u).toNat := by
        rcases List.mem_cons.mp rankInDrop with head | other
        · exact head.symm.le
        · exact (List.pairwise_cons.mp tailOrder.1).1 _ other
      have leCap : s.1.toNat ≤ (Cpp.get s.2.1 u).toNat := by
        change s.1 < Cpp.get s.2.1 atHead + 1 at below
        omega
      unfold cappedRank
      rw [if_pos label0, min_eq_right leCap]
      omega
    · have absent : Cpp.get s.2.1 u = -1 := by
        by_contra! marked
        exact entered ((frame.frontier.marked u u0 ub').mp marked)
      unfold cappedRank
      rw [absent]
      simp

end Proofs.BipartiteMatching

open Std.Do Proofs.Cpp Proofs.Cpp.Gen

namespace Proofs.BipartiteMatching

theorem alternating_layers_distance_spec (rows : Array (Array Int)) (left right distance queue : Array Int)
    (t0 : Nat) (rowSize : rows.size = left.size) (validRows : ValidRowRights rows right)
    (matchingInput : InverseExcept (Adjacent rows) left right (-1)) (fuel : left.size < Cpp.fuel) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.bipartite_matching_detail.alternating_layers rows left right distance queue
    ⦃⇓ out _ => ⌜BfsDistanceCertificate rows left right out⌝⦄ := by
  have seed := seed_layers_ready left distance queue
  have index (i shortest : Int) (d q : Array Int) (h : LayerFrame rows left right i (shortest, d, q))
      (pending : i < Cpp.size q) : i.toNat < q.size := by
    have hi := h.nonneg
    simp only [Cpp.size] at pending
    omega
  have doneIndex (i : Int) (q : Array Int) (done : Cpp.size q ≤ i) :
      q.size ≤ i.toNat := by simp only [Cpp.size] at done; omega
  have scan (row right : Array Int) (level shortest : Int) (d q : Array Int) (t : Nat) :=
    scan_layer_row_spec row right level (shortest, d, q) t
  mvcgen [cp.bipartite_matching_detail.alternating_layers, seed, scan]
  case vc1.inv =>
    exact ⟨fun ⟨d, q, s, i⟩ _ => ⌜LayerFrame rows left right i (s, d, q) ∧ OrderedFront i.toNat (s,d,q) ∧
        NextRankAtLeast i.toNat (s,d,q) ∧ RowsHaveBounds rows right i.toNat (s,d,q) ∧ RootLabels left d⌝,
      fun ⟨d, q, s, _⟩ _ => ⌜BfsDistanceCertificate rows left right (s, d, q)⌝,
      fun ⟨_, _, _, i⟩ => left.size - i.toNat⟩
  all_goals simp +zetaDelta at *
  case vc2.step.isTrue =>
    obtain ⟨frame, order, threshold, capped, roots⟩ := ‹LayerFrame rows left right _ _ ∧ _›
    exact frame.finish_distance order threshold capped roots (Or.inl (doneIndex _ _ ‹_ ≤ _›))
  case vc3.step.isFalse.isTrue =>
    rename_i pending stop
    obtain ⟨frame, order, threshold, capped, roots⟩ := ‹LayerFrame rows left right _ _ ∧ _›
    exact frame.finish_distance order threshold capped roots (Or.inr ⟨index _ _ _ _ frame pending, stop.1, stop.2⟩)
  case vc4.step.isFalse.isFalse.post.success =>
    rename_i pending guard run
    rw [run.1]
    obtain ⟨frame, order, threshold, capped, roots⟩ := ‹LayerFrame rows left right _ _ ∧ _›
    have pos := index _ _ _ _ frame pending
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, frame.advance_decreases pending⟩
    · simpa [Array.foldl_toList] using frame.advance rowSize validRows matchingInput pos
    · simpa [Array.foldl_toList] using frame.advance_order order rowSize validRows matchingInput pos
    · simpa [Array.foldl_toList] using (frame.advance_threshold order threshold rowSize validRows matchingInput pos guard).1
    · simpa [Array.foldl_toList] using frame.advance_row_bounds order threshold capped rowSize validRows matchingInput pos guard
    · simpa [Array.foldl_toList] using frame.advance_roots_zero roots rowSize validRows matchingInput pos
  case vc5.post.success.pre =>
    obtain ⟨size, unique, roots, levels, _⟩ := ‹_ ∧ _ ∧ _ ∧ _ ∧ _›
    have rootLabels := RootLabels.seed left _ levels
    have order := OrderedFront.seed (d := _) (q := _) (by
      intro u mem
      have h := (roots u).mp (by simpa using mem)
      exact rootLabels u h.1 (by have := h.2.1; have := h.1; omega) h.2.2)
    exact ⟨⟨LayerFrame.seed size unique (by simpa using roots) levels, order, by simp [NextRankAtLeast],
      by simp [RowsHaveBounds], rootLabels⟩, fuel⟩
  case vc6.post.success.post.success =>
    assumption

end Proofs.BipartiteMatching

open Proofs.Cpp
namespace Proofs.BipartiteMatching

def partnerIndex (value : Int) (n : Nat) : Option (Fin n) :=
  if h : 0 ≤ value ∧ value.toNat < n then some ⟨value.toNat, h.2⟩ else none

theorem partnerIndex_some (value : Int) {n : Nat} (i : Fin n) :
    partnerIndex value n = some i ↔ value = (i.val : Int) := by
  unfold partnerIndex
  split
  · rename_i bound
    constructor
    · intro eq
      have idx : value.toNat = i.val := congrArg Fin.val (Option.some.inj eq)
      exact (Int.toNat_of_nonneg bound.1).symm.trans (congrArg Int.ofNat idx)
    · intro eq
      have index : value.toNat = i.val := by rw [eq]; simp
      exact congrArg Option.some (Fin.ext index)
  · rename_i noBound
    constructor
    · intro impossible
      cases impossible
    · intro same
      have h := i.isLt
      exact (noBound (by omega)).elim

def arrayMatching {rows : Array (Array Int)} {left right : Array Int}
    (valid : InverseExcept (Adjacent rows) left right (-1)) :
    FunctionalMatching (fun (u : Fin left.size) (v : Fin right.size) => Adjacent rows u v) where
  left u := partnerIndex left[u.val]! right.size
  right v := partnerIndex right[v.val]! left.size
  inverse u v := by
    rw [partnerIndex_some, partnerIndex_some]
    constructor
    · intro found
      rcases valid.forward u.val u.isLt with free | ⟨_, _, _, back, _⟩
      · omega
      · rwa [found, Int.toNat_natCast] at back
    · intro found
      rcases valid.backward v.val v.isLt with impossible | free | ⟨_, _, back⟩
      · omega
      · omega
      · rwa [found, Int.toNat_natCast] at back
  edge u v := by
    rw [partnerIndex_some]
    intro found
    rcases valid.forward u.val u.isLt with free | ⟨_, _, _, _, adjacent⟩
    · omega
    · rwa [found, Int.toNat_natCast] at adjacent

private theorem well_formed_partner_none (value : Int) (n : Nat)
    (valid : value = -1 ∨ 0 ≤ value ∧ value.toNat < n) :
    partnerIndex value n = none ↔ value = -1 := by
  rcases valid with rfl | ⟨nonnegative, bound⟩
  · simp [partnerIndex]
  · have different : value ≠ -1 := by omega
    simp [partnerIndex, nonnegative, bound, different]

theorem arrayMatching_left_none {rows : Array (Array Int)} {left right : Array Int}
    (valid : InverseExcept (Adjacent rows) left right (-1)) (u : Fin left.size) :
    (arrayMatching valid).left u = none ↔ left[u.val]! = -1 := by
  rcases valid.forward u.val u.isLt with free | ⟨nonnegative, bound, _, _, _⟩
  · exact well_formed_partner_none _ _ (Or.inl free)
  · exact well_formed_partner_none _ _ (Or.inr ⟨nonnegative, bound⟩)

theorem arrayMatching_right_none {rows : Array (Array Int)} {left right : Array Int}
    (valid : InverseExcept (Adjacent rows) left right (-1)) (v : Fin right.size) :
    (arrayMatching valid).right v = none ↔ right[v.val]! = -1 := by
  rcases valid.backward v.val v.isLt with invalid | free | ⟨nonnegative, bound, _⟩
  · omega
  · exact well_formed_partner_none _ _ (Or.inl free)
  · exact well_formed_partner_none _ _ (Or.inr ⟨nonnegative, bound⟩)

theorem arrayMatching_card {rows : Array (Array Int)} {left right : Array Int}
    (valid : InverseExcept (Adjacent rows) left right (-1)) :
    (arrayMatching valid).matched.card = matchedCount left := by
  classical
  have equality : (arrayMatching valid).matched = (matchedLeftIndices left).toFinset := by
    ext u
    have e : u ∈ matchedLeftIndices left ↔ left[u.val]! ≠ -1 := by
      simp [matchedLeftIndices]
    have notFree := (arrayMatching_left_none valid u).not
    rw [List.mem_toFinset, e, FunctionalMatching.matched_iff]
    apply Iff.trans ?_ notFree
    cases (arrayMatching valid).left u <;> simp
  rw [equality, List.toFinset_card_of_nodup, matchedLeftIndices_length]
  exact (List.nodup_finRange _).filter _

end Proofs.BipartiteMatching

open Std.Do Proofs.Cpp Proofs.Cpp.Gen

namespace Proofs.BipartiteMatching

theorem arrayMatching_right_some {rows : Array (Array Int)} {left right : Array Int}
    (valid : InverseExcept (Adjacent rows) left right (-1)) (v : Fin right.size) (w : Fin left.size) :
    (arrayMatching valid).right v = some w ↔ right[v.val]! = (w.val : Int) :=
  partnerIndex_some _ w

theorem BfsDistanceCertificate.deficit {rows : Array (Array Int)} {left right : Array Int} {s : BfsState}
    (certificate : BfsDistanceCertificate rows left right s)
    (valid : InverseExcept (Adjacent rows) left right (-1)) (found : s.1 ≠ -1)
    (candidate : FunctionalMatching (fun (u : Fin left.size) (v : Fin right.size) => Adjacent rows u v)) :
    (candidate.matched.card - matchedCount left) * s.1.toNat ≤ left.size := by
  let level (u : Fin left.size) := (cappedRank s.2.1 s.1.toNat (u.val : Int) : Int)
  have theoremResult := FunctionalMatching.deficit_bound (arrayMatching valid) candidate level s.1.toNat
    (fun u free => by
      have h := (arrayMatching_left_none valid u).mp free
      have root := certificate.roots (u.val : Int) (by simp) (by simpa using u.isLt) h
      unfold level cappedRank
      rw [root]
      simp)
    (fun u v w edge mate => by
      have scanned := certificate.edges found (u.val : Int) (by simp) (by simpa using u.isLt)
         (v.val : Int) edge
      have h : Cpp.get right (v.val : Int) = (w.val : Int) := (arrayMatching_right_some valid _ _).mp mate
      dsimp only at scanned
      rw [h, if_neg (by omega : (w.val : Int) ≠ -1)] at scanned
      dsimp only [level]
      omega)
    (fun u v edge exit => by
      have scanned := certificate.edges found (u.val : Int) (by simp) (by simpa using u.isLt)
         (v.val : Int) edge
      have h : Cpp.get right (v.val : Int) = -1 := (arrayMatching_right_none valid _).mp exit
      dsimp only at scanned
      rw [h, if_pos rfl] at scanned
      dsimp only [level]
      omega)
  simpa only [arrayMatching_card, Fintype.card_fin] using theoremResult

theorem alternating_layers_deficit (rows : Array (Array Int)) (left right distance queue : Array Int) (t0 : Nat)
    (rowSize : rows.size = left.size) (validRows : ValidRowRights rows right)
    (valid : InverseExcept (Adjacent rows) left right (-1)) (fuel : left.size < Cpp.fuel) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.bipartite_matching_detail.alternating_layers rows left right distance queue
    ⦃⇓ out _ => ⌜out.1 ≠ -1 →
      ∀ candidate : FunctionalMatching (fun (u : Fin left.size) (v : Fin right.size) => Adjacent rows u v),
        (candidate.matched.card - matchedCount left) * out.1.toNat ≤ left.size⌝⦄ := by
  obtain ⟨out, ticks, run, certificate⟩ := run_of_triple
    (alternating_layers_distance_spec rows left right distance queue t0 rowSize validRows valid fuel)
  exact triple_of_run out ticks run (certificate.deficit valid)

end Proofs.BipartiteMatching

open Std.Do Proofs.Cpp Proofs.Cpp.Gen

namespace Proofs.BipartiteMatching

private theorem right_index {rows : Array (Array Int)} {left right : Array Int} {u v : Int}
    (rowSize : rows.size = left.size) (validRows : ValidRowRights rows right)
    (left0 : 0 ≤ u) (leftBound : u.toNat < left.size) (edge : v ∈ (Cpp.get rows u).toList) :
    ∃ r : Fin right.size, (r.val : Int) = v ∧ Adjacent rows u.toNat r := by
  obtain ⟨h0, bound⟩ := validRows u left0 (by simpa [rowSize] using leftBound) v edge
  refine ⟨⟨v.toNat, bound⟩, Int.toNat_of_nonneg h0, ?_⟩
  change (v.toNat : Int) ∈ (Cpp.get rows u).toList
  rwa [Int.toNat_of_nonneg h0]

private theorem left_mate_size {rows : Array (Array Int)} {left right : Array Int}
    (valid : InverseExcept (Adjacent rows) left right (-1)) (r : Fin right.size)
    {u : Int} (lookup : right[r.val]! = u) (mate0 : 0 ≤ u) : u.toNat < left.size := by
  rcases valid.backward r.val r.isLt with impossible | free | ⟨_, bound, _⟩
  · omega
  · omega
  · rwa [lookup] at bound

theorem LayerPath.inside_left {rows : Array (Array Int)} {left right distance : Array Int}
    {u : Int} {n : Nat} (path : LayerPath rows left right distance u n)
    (rowSize : rows.size = left.size) (validRows : ValidRowRights rows right)
    (valid : InverseExcept (Adjacent rows) left right (-1)) : u.toNat < left.size := by
  induction path with
  | start h0 inside free depth => exact inside
  | @step origin v mate depth earlier edge lookup nonneg label ih =>
    obtain ⟨r, hr, _⟩ := right_index rowSize validRows earlier.nonnegative_vertex ih edge
    apply left_mate_size valid r ?_ nonneg
    change Cpp.get right (r.val : Int) = mate
    rwa [hr]

theorem LayerPath.prepend_walk {rows : Array (Array Int)} {left right distance : Array Int}
    {u : Int} {n : Nat} (path : LayerPath rows left right distance u n)
    (rowSize : rows.size = left.size) (validRows : ValidRowRights rows right)
    (valid : InverseExcept (Adjacent rows) left right (-1))
    (endpoint : Fin left.size) (same : (endpoint.val : Int) = u) (len : Nat)
    (suffix : AlternatingWalk (arrayMatching valid) endpoint len) :
    ∃ root : Fin left.size, (arrayMatching valid).left root = none ∧
      AlternatingWalk (arrayMatching valid) root (len + n) := by
  induction path generalizing endpoint len with
  | @start u h0 inside free label =>
    refine ⟨endpoint, (arrayMatching_left_none valid endpoint).mpr ?_, by simpa using suffix⟩
    change Cpp.get left (endpoint.val : Int) = -1
    rwa [same]
  | @step origin v mate level earlier edge lookup m0 label ih =>
    have bound := earlier.inside_left rowSize validRows valid
    obtain ⟨r, equiv, isEdge⟩ := right_index rowSize validRows earlier.nonnegative_vertex bound edge
    let parent : Fin left.size := ⟨origin.toNat, bound⟩
    have rightMate : (arrayMatching valid).right r = some endpoint := by
      apply (arrayMatching_right_some valid r endpoint).mpr
      change Cpp.get right (r.val : Int) = (endpoint.val : Int)
      rwa [equiv, same]
    have incoming : AlternatingWalk (arrayMatching valid) parent (len + 1) := .step isEdge rightMate suffix
    have root := ih parent (Int.toNat_of_nonneg earlier.nonnegative_vertex) (len + 1) incoming
    simpa [Nat.add_assoc, Nat.add_comm 1 level] using root

theorem LayerWitness.augmenting_walk {rows : Array (Array Int)} {left right : Array Int} {s : BfsState}
    (witness : LayerWitness rows left right s) (found : s.1 ≠ -1)
    (rowSize : rows.size = left.size) (validRows : ValidRowRights rows right)
    (valid : InverseExcept (Adjacent rows) left right (-1)) :
    ∃ root : Fin left.size, (arrayMatching valid).left root = none ∧
      AlternatingWalk (arrayMatching valid) root s.1.toNat := by
  obtain ⟨u, v, n, path, rank, edge, free⟩ := witness.exit found
  have bound := path.inside_left rowSize validRows valid
  obtain ⟨r, hr, edge⟩ := right_index rowSize validRows path.nonnegative_vertex bound edge
  have freeRight : (arrayMatching valid).right r = none := by
    apply (arrayMatching_right_none valid r).mpr
    change Cpp.get right (r.val : Int) = -1
    rwa [hr]
  let endpoint : Fin left.size := ⟨u.toNat, bound⟩
  have walk : AlternatingWalk (arrayMatching valid) endpoint 1 := .free edge freeRight
  have result := path.prepend_walk rowSize validRows valid endpoint (Int.toNat_of_nonneg path.nonnegative_vertex) 1 walk
  rw [← rank, show ((n : Int) + 1).toNat = 1 + n by omega]
  exact result

end Proofs.BipartiteMatching

open Std.Do Proofs.Cpp Proofs.Cpp.Gen

open Proofs.Cpp

namespace Proofs.BipartiteMatching

private theorem take_of_extended_queue {before after : List Int} (pre : before <+: after)
    (i : Nat) (inside : i < before.length) :
    after.take (i + 1) = before.take i ++ [before[i]] := by
  obtain ⟨tail, rfl⟩ := pre
  rw [List.take_append_of_le_length (by omega), List.take_succ_eq_append_getElem inside]

def rowWork (rows : Array (Array Int)) (visited : List Int) : Nat :=
  (visited.map (fun u => (Cpp.get rows u).size)).sum

theorem rowWork_append (rows : Array (Array Int)) (a b : List Int) :
    rowWork rows (a ++ b) = rowWork rows a + rowWork rows b := by
  simp [rowWork]

private theorem sum_of_sublist {a b : List Nat} (h : List.Sublist a b) : a.sum ≤ b.sum := by
  induction h with
  | slnil => rfl
  | cons x _ ih => simp only [List.sum_cons]; omega
  | cons_cons x _ ih => simp only [List.sum_cons]; omega

theorem rowWork_bound (rows : Array (Array Int)) (scanned : List Int)
    (unique : scanned.Nodup) (valid : ∀ u ∈ scanned, 0 ≤ u ∧ u.toNat < rows.size) :
    rowWork rows scanned ≤ (rows.toList.map Array.size).sum := by
  have subset : scanned ⊆ Cpp.range 0 (Cpp.size rows) := by
    intro u hu
    obtain ⟨h0, hlt⟩ := valid u hu
    rw [range_zero_size, List.mem_map]
    exact ⟨u.toNat, List.mem_range.mpr hlt, by omega⟩
  have allRows : (Cpp.range 0 (Cpp.size rows)).map (Cpp.get rows) = rows.toList := by
    rw [range_zero_size, List.map_map]
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp only [List.length_map, List.length_range, Array.length_toList] at hi hj
      simp [Cpp.get, getElem!_pos rows i hi]
  obtain ⟨cover, perm, sub⟩ := List.subperm_iff.mp (List.subperm_of_subset unique subset)
  have smaller := sum_of_sublist (sub.map (fun u => (Cpp.get rows u).size))
  have same := (perm.map (fun u => (Cpp.get rows u).size)).sum_eq
  change _ = ((Cpp.range 0 (Cpp.size rows)).map (Array.size ∘ Cpp.get rows)).sum at same
  rw [← List.map_map, allRows] at same
  exact smaller.trans same.le

theorem LayerFrame.rowWork_bound {rows : Array (Array Int)} {left right : Array Int} {i : Int} {s : BfsState}
    (frame : LayerFrame rows left right i s) (rowSize : rows.size = left.size) :
    rowWork rows (s.2.2.toList.take i.toNat) ≤ (rows.toList.map Array.size).sum := by
  apply Proofs.BipartiteMatching.rowWork_bound rows
  · exact frame.frontier.unique.sublist (List.take_sublist _ _)
  · intro u hu
    obtain ⟨h0, hlt⟩ := frame.frontier.inside _ ((List.take_sublist _ _).subset hu)
    exact ⟨h0, by simpa [frame.size, rowSize] using hlt⟩

theorem LayerFrame.rowWork_advance {rows : Array (Array Int)} {left right : Array Int} {i : Int} {s : BfsState}
    (frame : LayerFrame rows left right i s) (pending : i.toNat < s.2.2.size) :
    let u := Cpp.get s.2.2 i
    let row := Cpp.get rows u
    let out := row.toList.foldl (bfsScan right (Cpp.get s.2.1 u + 1)) s
    rowWork rows (out.2.2.toList.take (i + 1).toNat) =
      rowWork rows (s.2.2.toList.take i.toNat) + row.size := by
  intro u row out
  have extend := bfsScan_row_prefix right (Cpp.get s.2.1 u + 1) row.toList s
  have inside : i.toNat < s.2.2.toList.length := by simpa using pending
  have take := take_of_extended_queue extend i.toNat inside
  have i0 := frame.nonneg
  have idx : (i + 1).toNat = i.toNat + 1 := by omega
  change out.2.2.toList.take (i.toNat + 1) = _ at take
  rw [idx, take, rowWork_append]
  simp [rowWork, row, u, Cpp.get, getElem!_pos s.2.2 i.toNat pending]

theorem alternating_layers_cost (rows : Array (Array Int)) (left right distance queue : Array Int)
    (t0 : Nat) (rowSize : rows.size = left.size) (validRows : ValidRowRights rows right)
    (matchingInput : InverseExcept (Adjacent rows) left right (-1)) (fuel : left.size < Cpp.fuel) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.bipartite_matching_detail.alternating_layers rows left right distance queue
    ⦃⇓ out c => ⌜LayerCertificate rows left right out ∧
      c ≤ t0 + 3 + 5 * left.size + 2 * (rows.toList.map Array.size).sum⌝⦄ := by
  have exitCost (i shortest : Int) (d q : Array Int) (t : Nat)
      (h : LayerFrame rows left right i (shortest, d, q))
      (cost : t ≤ t0 + 2 + 3 * left.size + 2 * i.toNat + 2 * rowWork rows (q.toList.take i.toNat)) :
      t + 1 ≤ t0 + 3 + 5 * left.size + 2 * (rows.toList.map Array.size).sum := by
    have hq := h.frontier.queue_size
    have hp := h.cursor
    have hd := h.size
    change q.size ≤ d.size at hq
    change i.toNat ≤ q.size at hp
    change d.size = left.size at hd
    have hw := h.rowWork_bound rowSize
    change rowWork rows (q.toList.take i.toNat) ≤ _ at hw
    omega
  have seed := seed_layers_ready left distance queue
  have index (i shortest : Int) (d q : Array Int) (h : LayerFrame rows left right i (shortest, d, q))
      (pending : i < Cpp.size q) : i.toNat < q.size := by
    have hi := h.nonneg
    simp only [Cpp.size] at pending
    omega
  have doneIndex (i : Int) (s : BfsState) (done : Cpp.size s.2.2 ≤ i) :
      s.2.2.size ≤ i.toNat := by
    simp only [Cpp.size] at done
    omega
  have scan (row right : Array Int) (level shortest : Int) (d q : Array Int) (t : Nat) :=
    scan_layer_row_spec row right level (shortest, d, q) t
  mvcgen [cp.bipartite_matching_detail.alternating_layers, seed, scan]
  case vc1.inv =>
    exact ⟨fun ⟨d, q, s, i⟩ c => ⌜LayerFrame rows left right i (s, d, q) ∧
        c ≤ t0 + 2 + 3 * left.size + 2 * i.toNat + 2 * rowWork rows (q.toList.take i.toNat)⌝,
      fun ⟨d, q, s, _⟩ c => ⌜LayerCertificate rows left right (s, d, q) ∧
        c ≤ t0 + 3 + 5 * left.size + 2 * (rows.toList.map Array.size).sum⌝,
      fun ⟨_, _, _, i⟩ => left.size - i.toNat⟩
  all_goals simp +zetaDelta at *
  case vc2.step.isTrue =>
    rename_i frame seeds done
    exact ⟨frame.1.finish (Or.inl (doneIndex _ _ done)), exitCost _ _ _ _ _ frame.1 frame.2⟩
  case vc3.step.isFalse.isTrue =>
    rename_i frame u level seeds pending stop
    exact ⟨frame.1.finish (Or.inr stop.1), exitCost _ _ _ _ _ frame.1 frame.2⟩
  case vc4.step.isFalse.isFalse.post.success =>
    rename_i seeds pending guard run
    rw [run.1]
    obtain ⟨h, before⟩ := ‹LayerFrame rows left right _ _ ∧ _›
    have next := h.advance rowSize validRows matchingInput (index _ _ _ _ h pending)
    have work := h.rowWork_advance (index _ _ _ _ h pending)
    refine ⟨⟨by simpa [Array.foldl_toList] using next, ?_⟩, h.advance_decreases pending⟩
    simp only [Array.foldl_toList] at work
    rw [work]
    have after := run.2
    have account (i : Int) (initial leftSize prev next edges scanned : Nat)
        (hi : 0 ≤ i)
        (hb : prev ≤ initial + 2 + 3 * leftSize + 2 * i.toNat + 2 * scanned)
        (ha : next ≤ prev + 1 + 1 + 2 * edges) :
        next ≤ initial + 2 + 3 * leftSize + 2 * (i + 1).toNat + 2 * (scanned + edges) := by omega
    exact account _ _ _ _ _ _ _ h.nonneg before after
  case vc5.post.success.pre =>
    obtain ⟨size, unique, roots, levels, _⟩ := ‹_ ∧ _ ∧ _ ∧ _ ∧ _›
    exact ⟨⟨LayerFrame.seed size unique (by simpa using roots) levels, by simp [rowWork]; omega⟩, fuel⟩
  case vc6.post.success.post.success =>
    assumption

end Proofs.BipartiteMatching
