import Proofs.Cpp.Gen.BipartiteMatching
import Proofs.Cpp.Lib.Basic
import Init.Data.Array.Count
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Data.List.Nodup

/-! # Generated matching model, termination, maximum cardinality, and workspace -/

open Std.Do Proofs.Cpp Proofs.Cpp.Gen

namespace Proofs.BipartiteMatching

abbrev FlipState := Int × Array Int × Array Int × Array Int

def flipStep (path : Array Int) (s : FlipState) (k : Int) : FlipState :=
  let u := Cpp.get path k
  let v := s.1
  let l := s.2.1
  let r := s.2.2.1
  let d := s.2.2.2
  (Cpp.get l u, Cpp.set l u v, Cpp.set r v u, Cpp.set d u (-1))

private theorem flip_indices_length (path : Array Int) :
    (Cpp.rangeDown 0 (Cpp.size path - 1)).length = path.size := by
  simp [Cpp.rangeDown, Cpp.size]

/-- The generated backward loop is a fold over every path index, charging one tick per vertex. -/
theorem flip_path_spec (path : Array Int) (v : Int) (l r d : Array Int) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.bipartite_matching_detail.flip_path path v l r d
    ⦃⇓ out c => ⌜out = ((Cpp.rangeDown 0 (Cpp.size path - 1)).foldl (flipStep path) (v,l,r,d)).2
      ∧ c = t0 + 1 + path.size⌝⦄ := by
  mvcgen [cp.bipartite_matching_detail.flip_path]
  case inv1 =>
    exact ⇓⟨xs, s⟩ c => ⌜s = xs.prefix.foldl (flipStep path) (v,l,r,d) ∧ c = t0 + 1 + xs.prefix.length⌝
  all_goals simp +zetaDelta [flip_indices_length] at *
  case vc1.step =>
    obtain ⟨hs, hc⟩ := ‹_ ∧ _›
    refine ⟨?_, by omega⟩
    rw [← hs]
    rfl
  case vc2.pre => assumption
  case vc3.post.success =>
    obtain ⟨hs, hc⟩ := ‹_ ∧ _›
    exact ⟨congrArg Prod.snd hs, hc⟩

end Proofs.BipartiteMatching


open Proofs.Cpp

namespace Proofs.BipartiteMatching

/-- The right array can contain a stale partner at the current free vertex during a backward flip. -/
structure InverseExcept (adjacent : Nat → Nat → Prop) (left right : Array Int) (free : Int) : Prop where
  forward : ∀ u, u < left.size → left[u]! = -1 ∨
    0 ≤ left[u]! ∧ left[u]!.toNat < right.size ∧ left[u]! ≠ free ∧
      right[left[u]!.toNat]! = u ∧ adjacent u left[u]!.toNat
  backward : ∀ v, v < right.size → (v : Int) = free ∨ right[v]! = -1 ∨
    0 ≤ right[v]! ∧ right[v]!.toNat < left.size ∧ left[right[v]!.toNat]! = v

/-- Updating one end of an alternating path makes its former right partner the new free vertex. -/
theorem flip_edge {adjacent : Nat → Nat → Prop} {left right : Array Int}
    (u v : Nat) (uBound : u < left.size) (vBound : v < right.size)
    (edge : adjacent u v) (correct : InverseExcept adjacent left right v) :
    InverseExcept adjacent (Cpp.set left u v) (Cpp.set right v u) left[u]! := by
  have leftAt (i : Nat) :
      (Cpp.set left (u : Int) (v : Int))[i]! = if i = u then (v : Int) else left[i]! := by
    rw [getElemBang_set _ _ _ _ (by omega)]
    simp
  have rightAt (i : Nat) :
      (Cpp.set right (v : Int) (u : Int))[i]! = if i = v then (u : Int) else right[i]! := by
    rw [getElemBang_set _ _ _ _ (by omega)]
    simp
  have changed : (v : Int) ≠ left[u]! := by
    rcases correct.forward u uBound with h | h
    · omega
    · exact h.2.2.1.symm
  constructor
  · intro i hi
    rw [Cpp.size_set] at hi
    rw [leftAt]
    by_cases eq : i = u
    · subst i
      rw [if_pos rfl, Int.toNat_natCast, rightAt, if_pos rfl]
      exact Or.inr ⟨by omega, by simpa using vBound, changed, rfl, edge⟩
    · rw [if_neg eq]
      rcases correct.forward i hi with h | ⟨h0, hb, hv, hr, he⟩
      · exact Or.inl h
      · apply Or.inr
        have notv : left[i]!.toNat ≠ v := by omega
        have notOld : left[i]! ≠ left[u]! := by
          intro same
          rcases correct.forward u uBound with hu | hu
          · omega
          · rw [same, hu.2.2.2.1] at hr
            omega
        refine ⟨h0, by simpa using hb, notOld, ?_, he⟩
        rw [rightAt, if_neg notv]
        exact hr
  · intro j hj
    rw [Cpp.size_set] at hj
    by_cases eq : j = v
    · subst j
      rw [rightAt, if_pos rfl]
      refine Or.inr (Or.inr ⟨by omega, by simpa using uBound, ?_⟩)
      rw [Int.toNat_natCast, leftAt, if_pos rfl]
    · rw [rightAt, if_neg eq]
      rcases correct.backward j hj with h | h | ⟨h0, hb, hl⟩
      · exact (eq (by omega)).elim
      · exact Or.inr (Or.inl h)
      · by_cases hjold : (j : Int) = left[u]!
        · exact Or.inl hjold
        · have noteq : right[j]!.toNat ≠ u := by
            intro e
            rw [e] at hl
            exact hjold hl.symm
          refine Or.inr (Or.inr ⟨h0, by simpa using hb, ?_⟩)
          rw [leftAt, if_neg noteq]
          exact hl

end Proofs.BipartiteMatching

namespace Proofs.BipartiteMatching

/-- Reading the stack backwards describes new edges. Each old partner is the right endpoint of the next edge. -/
inductive FlipRoute (adjacent : Nat → Nat → Prop) (path oldLeft : Array Int) (rightSize : Nat) :
    List Int → Int → Prop where
  | done : FlipRoute adjacent path oldLeft rightSize [] (-1)
  | step {k v : Int} {rest : List Int}
      (index : 0 ≤ k ∧ k < path.size)
      (leftValid : 0 ≤ Cpp.get path k ∧ (Cpp.get path k).toNat < oldLeft.size)
      (rightValid : 0 ≤ v ∧ v.toNat < rightSize)
      (edge : adjacent (Cpp.get path k).toNat v.toNat)
      (distinct : ∀ j ∈ rest, Cpp.get path j ≠ Cpp.get path k)
      (tail : FlipRoute adjacent path oldLeft rightSize rest (Cpp.get oldLeft (Cpp.get path k))) :
      FlipRoute adjacent path oldLeft rightSize (k :: rest) v

private theorem FlipRoute.vertex_nonneg {adjacent : Nat → Nat → Prop} {path oldLeft : Array Int}
    {rightSize : Nat} {indices : List Int} {v : Int}
    (route : FlipRoute adjacent path oldLeft rightSize indices v) :
    ∀ j ∈ indices, 0 ≤ Cpp.get path j := by
  induction route with
  | done => simp
  | step _ bound _ _ _ _ ih =>
    intro j mem
    rcases List.mem_cons.mp mem with rfl | tailMem
    · exact bound.1
    · exact ih j tailMem

/-- The complete reversal leaves no stale right partner and preserves the sizes of both match arrays. -/
theorem flip_route_matching {adjacent : Nat → Nat → Prop} {path oldLeft : Array Int} {rightSize : Nat}
    {indices : List Int} {v : Int} (route : FlipRoute adjacent path oldLeft rightSize indices v)
    (left right distance : Array Int) (leftSize : left.size = oldLeft.size) (rightLen : right.size = rightSize)
    (matchingInput : InverseExcept adjacent left right v)
    (agree : ∀ k ∈ indices, Cpp.get left (Cpp.get path k) = Cpp.get oldLeft (Cpp.get path k)) :
    let s := indices.foldl (flipStep path) (v, left, right, distance)
    InverseExcept adjacent s.2.1 s.2.2.1 (-1) ∧ s.2.1.size = oldLeft.size ∧ s.2.2.1.size = rightSize := by
  induction route generalizing left right distance with
  | done => exact ⟨matchingInput, leftSize, rightLen⟩
  | @step k v rest index leftValid rightValid edge distinct tail ih =>
    let u := Cpp.get path k
    have readEq : Cpp.get left u = Cpp.get oldLeft u := agree k (by simp)
    have hu : (u.toNat : Int) = u := by omega
    have hv : (v.toNat : Int) = v := by omega
    have changed := flip_edge (left := left) (right := right) u.toNat v.toNat (by simpa [u, leftSize] using leftValid.2)
      (by simpa [rightLen] using rightValid.2) edge
      (by simpa only [hv] using matchingInput)
    simp only [List.foldl_cons, flipStep]
    change InverseExcept adjacent _ _ (-1) ∧ _ = oldLeft.size ∧ _ = rightSize
    rw [readEq]
    apply ih
    · simpa using leftSize
    · simpa using rightLen
    · rw [← readEq]
      change InverseExcept adjacent (Cpp.set left u v) (Cpp.set right v u) (Cpp.get left u)
      simpa only [hu, hv, Cpp.get] using changed
    · intro j hj
      change (Cpp.set left u v)[(Cpp.get path j).toNat]! = Cpp.get oldLeft (Cpp.get path j)
      have hVisit := tail.vertex_nonneg j hj
      rw [getElemBang_set _ _ _ _ (by simpa [u, leftSize] using leftValid.2)]
      rw [if_neg (by have := distinct j hj; omega)]
      exact agree j (List.mem_cons_of_mem _ hj)

theorem flip_path_matching {adjacent : Nat → Nat → Prop} (path left right distance : Array Int)
    (v : Int) (t0 : Nat)
    (route : FlipRoute adjacent path left right.size (Cpp.rangeDown 0 (Cpp.size path - 1)) v)
    (matchingInput : InverseExcept adjacent left right v) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.bipartite_matching_detail.flip_path path v left right distance
    ⦃⇓ out c => ⌜InverseExcept adjacent out.1 out.2.1 (-1) ∧
      out.1.size = left.size ∧ out.2.1.size = right.size ∧ c = t0 + 1 + path.size⌝⦄ := by
  obtain ⟨out, c, run, hout, cost⟩ := run_of_triple (flip_path_spec path v left right distance t0)
  refine triple_of_run out c run ?_
  rw [hout]
  obtain ⟨matching, leftSame, rightSame⟩ :=
    flip_route_matching route left right distance rfl rfl matchingInput (by intros; rfl)
  exact ⟨matching, leftSame, rightSame, cost⟩

end Proofs.BipartiteMatching

open Proofs.Cpp

namespace Proofs.BipartiteMatching

def matchedCount (left : Array Int) : Nat :=
  left.toList.countP (fun x => decide (x ≠ -1))

theorem matchedCount_set (left : Array Int) (i v : Int)
    (bound : i.toNat < left.size) (newMatched : v ≠ -1) :
    matchedCount (Cpp.set left i v) =
      matchedCount left + if Cpp.get left i = -1 then 1 else 0 := by
  let p : Int → Bool := fun x => decide (x ≠ -1)
  have pos : i.toNat < left.toList.length := by simpa using bound
  have h := List.countP_set (p := p) (a := v) pos
  have hbound := List.boole_getElem_le_countP (p := p) pos
  simp only [matchedCount, Cpp.set, Array.toList_set!]
  change (left.toList.set i.toNat v).countP p = left.toList.countP p + if Cpp.get left i = -1 then 1 else 0
  have lookup : left.toList[i.toNat] = Cpp.get left i := by
    simp [Cpp.get, getElem!_pos, bound]
  rw [lookup] at h hbound
  rw [h]
  have next : p v = true := decide_eq_true newMatched
  by_cases old : Cpp.get left i = -1
  · have before : p (Cpp.get left i) = false := by simp [p, old]
    simp only [next, before, old, show p (-1) = false from rfl, Bool.false_eq_true, if_false, if_true, Nat.sub_zero]
  · have before : p (Cpp.get left i) = true := decide_eq_true old
    simp only [next, before, if_true, if_neg old, Nat.add_zero] at hbound ⊢
    omega

end Proofs.BipartiteMatching

namespace Proofs.BipartiteMatching

private theorem FlipRoute.hole_eq_unmatched_iff {adjacent : Nat → Nat → Prop} {path oldLeft : Array Int}
    {rightSize : Nat} {indices : List Int} {v : Int}
    (route : FlipRoute adjacent path oldLeft rightSize indices v) :
    v = -1 ↔ indices = [] := by
  cases route with
  | done => simp
  | step _ _ valid _ _ _ =>
    have := valid.1
    simp [show v ≠ -1 by omega]

theorem flip_route_count {adjacent : Nat → Nat → Prop} {path oldLeft : Array Int}
    {rightSize : Nat} {indices : List Int} {v : Int} (route : FlipRoute adjacent path oldLeft rightSize indices v)
    (left right distance : Array Int) (leftSize : left.size = oldLeft.size)
    (agree : ∀ k ∈ indices, Cpp.get left (Cpp.get path k) = Cpp.get oldLeft (Cpp.get path k)) :
    let s := indices.foldl (flipStep path) (v, left, right, distance)
    matchedCount s.2.1 = matchedCount left + if indices = [] then 0 else 1 := by
  induction route generalizing left right distance with
  | done => simp
  | @step k v rest index leftValid rightValid edge distinct tail ih =>
    let u := Cpp.get path k
    have hu : u.toNat < left.size := by simpa [u, leftSize] using leftValid.2
    have readEq : Cpp.get left u = Cpp.get oldLeft u := agree k (by simp)
    have same : ∀ j ∈ rest, Cpp.get (Cpp.set left u v) (Cpp.get path j) =
        Cpp.get oldLeft (Cpp.get path j) := by
      intro j hj
      change (Cpp.set left u v)[(Cpp.get path j).toNat]! = Cpp.get oldLeft (Cpp.get path j)
      have hVisit := tail.vertex_nonneg j hj
      rw [getElemBang_set _ _ _ _ hu]
      rw [if_neg (by have := distinct j hj; omega)]
      exact agree j (List.mem_cons_of_mem _ hj)
    have after := ih (Cpp.set left u v) (Cpp.set right v u) (Cpp.set distance u (-1))
      (by simpa using leftSize) same
    have newMatched : v ≠ -1 := by have := rightValid.1; omega
    simp only [List.foldl_cons, flipStep]
    change matchedCount (List.foldl (flipStep path)
      (Cpp.get left u, Cpp.set left u v, Cpp.set right v u, Cpp.set distance u (-1)) rest).2.1 =
        matchedCount left + if k :: rest = [] then 0 else 1
    rw [readEq, after, matchedCount_set _ _ _ hu newMatched, readEq]
    by_cases empty : rest = []
    · have free : Cpp.get oldLeft u = -1 := tail.hole_eq_unmatched_iff.mpr empty
      rw [if_pos free]
      simp [empty]
    · have taken : Cpp.get oldLeft u ≠ -1 := fun h => empty (tail.hole_eq_unmatched_iff.mp h)
      simp [empty, taken]

theorem flip_path_adds_match {adjacent : Nat → Nat → Prop} (path left right distance : Array Int)
    (v : Int) (t0 : Nat) (nonempty : 0 < path.size)
    (route : FlipRoute adjacent path left right.size (Cpp.rangeDown 0 (Cpp.size path - 1)) v)
    (matchingInput : InverseExcept adjacent left right v) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.bipartite_matching_detail.flip_path path v left right distance
    ⦃⇓ out c => ⌜InverseExcept adjacent out.1 out.2.1 (-1) ∧ matchedCount out.1 = matchedCount left + 1 ∧
      out.1.size = left.size ∧ out.2.1.size = right.size ∧ c = t0 + 1 + path.size⌝⦄ := by
  obtain ⟨out, c, run, hout, cost⟩ := run_of_triple (flip_path_spec path v left right distance t0)
  refine triple_of_run out c run ?_
  rw [hout]
  obtain ⟨inv, leftSame, rightSame⟩ :=
    flip_route_matching route left right distance rfl rfl matchingInput (by intros; rfl)
  have count := flip_route_count route left right distance rfl (by intros; rfl)
  have indices : Cpp.rangeDown 0 (Cpp.size path - 1) ≠ [] := by
    intro empty
    have length := flip_indices_length path
    rw [empty] at length
    simp at length
    omega
  exact ⟨inv, by simpa [indices] using count, leftSame, rightSame, cost⟩

end Proofs.BipartiteMatching


open Proofs.Cpp

namespace Proofs.BipartiteMatching

theorem reversed_vertices (path : Array Int) :
    (Cpp.rangeDown 0 (Cpp.size path - 1)).map (Cpp.get path) = path.toList.reverse := by
  apply List.ext_getElem
  · simp [Cpp.rangeDown, Cpp.size]
  · intro i hi hi'
    have bound : i < path.size := by simpa [Cpp.rangeDown, Cpp.size] using hi
    simp only [Cpp.rangeDown, Cpp.size, List.getElem_map, List.getElem_range, List.getElem_reverse,
      Array.length_toList, Array.getElem_toList, Cpp.get]
    rw [show ((path.size : Int) - 1 - (i : Int)).toNat = path.size - 1 - i by omega]
    rw [getElem!_pos _ _ (by omega)]

end Proofs.BipartiteMatching

namespace Proofs.BipartiteMatching

/-- A stack in reverse visitation order, ending at the originally unmatched left vertex. -/
inductive StackChain (adjacent : Nat → Nat → Prop) (oldLeft : Array Int) (rightSize : Nat) :
    List Int → Int → Prop where
  | done : StackChain adjacent oldLeft rightSize [] (-1)
  | step {u v : Int} {rest : List Int}
      (leftValid : 0 ≤ u ∧ u.toNat < oldLeft.size)
      (rightValid : 0 ≤ v ∧ v.toNat < rightSize)
      (edge : adjacent u.toNat v.toNat)
      (tail : StackChain adjacent oldLeft rightSize rest (Cpp.get oldLeft u)) :
      StackChain adjacent oldLeft rightSize (u :: rest) v

private theorem descending_index_valid (path : Array Int) (k : Int)
    (mem : k ∈ Cpp.rangeDown 0 (Cpp.size path - 1)) : 0 ≤ k ∧ k < path.size := by
  simp only [Cpp.rangeDown, Cpp.size, List.mem_map, List.mem_range] at mem
  obtain ⟨i, hi, rfl⟩ := mem
  omega

theorem stack_to_route {adjacent : Nat → Nat → Prop} (path oldLeft : Array Int) (rightSize : Nat)
    (indices : List Int) (v : Int)
    (chain : StackChain adjacent oldLeft rightSize (indices.map (Cpp.get path)) v)
    (unique : (indices.map (Cpp.get path)).Nodup)
    (valid : ∀ k ∈ indices, 0 ≤ k ∧ k < path.size) :
    FlipRoute adjacent path oldLeft rightSize indices v := by
  induction indices generalizing v with
  | nil =>
    cases chain
    exact .done
  | cons k ks ih =>
    cases chain with
    | step leftValid rightValid edge tail =>
      apply FlipRoute.step (valid k (by simp)) leftValid rightValid edge
      · intro j hj eq
        have absent := (List.nodup_cons.mp unique).1
        exact absent (List.mem_map.mpr ⟨j, hj, eq⟩)
      · exact ih _ tail (List.nodup_cons.mp unique).2 (fun j hj => valid j (by simp [hj]))

theorem flip_path_stack {adjacent : Nat → Nat → Prop} (path left right distance : Array Int)
    (v : Int) (t0 : Nat) (nonempty : 0 < path.size)
    (chain : StackChain adjacent left right.size path.toList.reverse v) (unique : path.toList.Nodup)
    (matchingInput : InverseExcept adjacent left right v) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.bipartite_matching_detail.flip_path path v left right distance
    ⦃⇓ out c => ⌜InverseExcept adjacent out.1 out.2.1 (-1) ∧ matchedCount out.1 = matchedCount left + 1 ∧
      out.1.size = left.size ∧ out.2.1.size = right.size ∧ c = t0 + 1 + path.size⌝⦄ := by
  apply flip_path_adds_match path left right distance v t0 nonempty _ matchingInput
  apply stack_to_route
  · rwa [reversed_vertices]
  · rw [reversed_vertices]
    exact unique.reverse.imp (fun h e => h e.symm)
  · exact descending_index_valid path

end Proofs.BipartiteMatching

namespace Proofs.BipartiteMatching

/-- The DFS stack in top-first order before choosing a next edge from its top vertex. -/
inductive OpenStack (adjacent : Nat → Nat → Prop) (left : Array Int) (rightSize : Nat) : List Int → Prop where
  | empty : OpenStack adjacent left rightSize []
  | root {u : Int} (bound : 0 ≤ u ∧ u.toNat < left.size) (free : Cpp.get left u = -1) :
      OpenStack adjacent left rightSize [u]
  | push {u parent v : Int} {rest : List Int}
      (bound : 0 ≤ u ∧ u.toNat < left.size)
      (rightValid : 0 ≤ v ∧ v.toNat < rightSize)
      (parentEdge : adjacent parent.toNat v.toNat)
      (oldPartner : Cpp.get left u = v)
      (tail : OpenStack adjacent left rightSize (parent :: rest)) :
      OpenStack adjacent left rightSize (u :: parent :: rest)

theorem OpenStack.bounds {adjacent : Nat → Nat → Prop} {left : Array Int} {rightSize : Nat}
    {nodes : List Int} (stack : OpenStack adjacent left rightSize nodes) :
    ∀ u ∈ nodes, 0 ≤ u ∧ u.toNat < left.size := by
  induction stack with
  | empty => simp
  | root bound _ => simpa using bound
  | push bound _ _ _ _ ih =>
    intro u mem
    rcases List.mem_cons.mp mem with rfl | tail
    · exact bound
    · exact ih u tail

theorem OpenStack.pop {adjacent : Nat → Nat → Prop} {left : Array Int} {rightSize : Nat}
    {u : Int} {rest : List Int} (stack : OpenStack adjacent left rightSize (u :: rest)) :
    OpenStack adjacent left rightSize rest := by
  cases stack with
  | root => exact .empty
  | push _ _ _ _ tail => exact tail

theorem OpenStack.close {adjacent : Nat → Nat → Prop} {left : Array Int} {rightSize : Nat}
    {nodes : List Int} (stack : OpenStack adjacent left rightSize nodes) :
    ∀ u rest v, nodes = u :: rest → 0 ≤ v ∧ v.toNat < rightSize →
      adjacent u.toNat v.toNat → StackChain adjacent left rightSize nodes v := by
  induction stack with
  | empty => simp
  | @root u bound free =>
    intro head rest v eq valid edge
    have h : head = u := by simpa using (List.cons.inj eq).1.symm
    subst head
    apply StackChain.step bound valid edge
    rw [free]
    exact .done
  | @push u parent old rest bound oldValid parentEdge partner tail ih =>
    intro head after v eq valid edge
    have h : head = u := (List.cons.inj eq).1.symm
    subst head
    apply StackChain.step bound valid edge
    rw [partner]
    exact ih parent rest old rfl oldValid parentEdge

/-- A DFS step through a matched right vertex adds the corresponding left vertex to the stack. -/
theorem extend_stack {adjacent : Nat → Nat → Prop} {left right : Array Int}
    (correct : InverseExcept adjacent left right (-1))
    {u : Int} {rest : List Int} (stack : OpenStack adjacent left right.size (u :: rest))
    (v : Nat) (vBound : v < right.size) (taken : right[v]! ≠ -1) (edge : adjacent u.toNat v) :
    OpenStack adjacent left right.size (right[v]! :: u :: rest) := by
  rcases correct.backward v vBound with neg | free | ⟨nonneg, bound, partner⟩
  · omega
  · contradiction
  · exact .push (v := (v : Int)) ⟨nonneg, bound⟩ ⟨by omega, by simpa using vBound⟩
      (by simpa using edge) partner stack

end Proofs.BipartiteMatching

namespace Proofs.BipartiteMatching

def DescendingLevels (distance : Array Int) (nodes : List Int) : Prop :=
  nodes.Pairwise (fun a b => Cpp.get distance b < Cpp.get distance a)

theorem DescendingLevels.nodup {distance : Array Int} {nodes : List Int}
    (levels : DescendingLevels distance nodes) : nodes.Nodup :=
  levels.imp (fun h e => by simp [e] at h)

theorem DescendingLevels.push {distance : Array Int} {u v : Int} {rest : List Int}
    (levels : DescendingLevels distance (u :: rest)) (next : Cpp.get distance u < Cpp.get distance v) :
    DescendingLevels distance (v :: u :: rest) := by
  refine List.pairwise_cons.mpr ⟨?_, levels⟩
  intro p mem
  rcases List.mem_cons.mp mem with rfl | tail
  · exact next
  · exact lt_trans ((List.pairwise_cons.mp levels).1 p tail) next

theorem DescendingLevels.pop_dead {adjacent : Nat → Nat → Prop} {left distance : Array Int}
    {rightSize : Nat} {u : Int} {rest : List Int}
    (shape : OpenStack adjacent left rightSize (u :: rest)) (size : distance.size = left.size)
    (levels : DescendingLevels distance (u :: rest)) :
    DescendingLevels (Cpp.set distance u (-1)) rest := by
  have valid := shape.bounds u (by simp)
  have hu : u.toNat < distance.size := by simpa [size] using valid.2
  have stays (j : Int) (mem : j ∈ rest) :
      Cpp.get (Cpp.set distance u (-1)) j = Cpp.get distance j := by
    have nonneg := (shape.bounds j (by simp [mem])).1
    have distinct : j ≠ u := fun eq => (List.nodup_cons.mp levels.nodup).1 (eq ▸ mem)
    simp only [Cpp.get]
    rw [getElemBang_set distance u (-1) j.toNat hu, if_neg (by omega)]
  have tailLevels := (List.pairwise_cons.mp levels).2
  unfold DescendingLevels
  rw [List.pairwise_iff_forall_sublist] at tailLevels ⊢
  intro a b pair
  rw [stays a (pair.subset (by simp)), stays b (pair.subset (by simp))]
  exact tailLevels pair

end Proofs.BipartiteMatching


open Proofs.Cpp

namespace Proofs.BipartiteMatching

def Scanned (cursor : Array Int) : Nat := (cursor.toList.map Int.toNat).sum

def EdgeCount (rows : Array (Array Int)) : Nat := (rows.toList.map Array.size).sum

def ValidCursor (rows : Array (Array Int)) (cursor : Array Int) : Prop :=
  cursor.size = rows.size ∧ ∀ i, i < rows.size → 0 ≤ cursor[i]! ∧ cursor[i]! ≤ rows[i]!.size

private theorem sum_le_of_pointwise (a b : List Nat) (same : a.length = b.length)
    (le : ∀ i, ∀ ha : i < a.length, ∀ hb : i < b.length, a[i] ≤ b[i]) : a.sum ≤ b.sum := by
  induction a generalizing b with
  | nil => simp
  | cons x xs ih =>
    cases b with
    | nil => simp at same
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at same
      simp only [List.sum_cons]
      exact Nat.add_le_add (le 0 (by simp) (by simp))
        (ih ys same (fun i hi hj => le (i + 1) (by simpa using hi) (by simpa using hj)))

theorem scanned_le_edges (rows : Array (Array Int)) (cursor : Array Int)
    (valid : ValidCursor rows cursor) : Scanned cursor ≤ EdgeCount rows := by
  apply sum_le_of_pointwise
  · simpa using valid.1
  · intro i ha hb
    have hi : i < rows.size := by simpa using hb
    have hc : i < cursor.size := by simpa using ha
    have := (valid.2 i hi).2
    rw [getElem!_pos cursor i hc, getElem!_pos rows i hi] at this
    simp only [List.getElem_map, Array.getElem_toList]
    omega

private theorem sum_bump (xs : List Int) (u : Nat) (hu : u < xs.length) (h0 : 0 ≤ xs[u]) :
    ((xs.set u (xs[u] + 1)).map Int.toNat).sum = (xs.map Int.toNat).sum + 1 := by
  induction xs generalizing u with
  | nil => simp at hu
  | cons x xs ih =>
    cases u with
    | zero =>
      simp only [List.set_cons_zero, List.map_cons, List.getElem_cons_zero, List.sum_cons]
      simp only [List.getElem_cons_zero] at h0
      omega
    | succ u =>
      have hbound : u < xs.length := by simpa using hu
      have hnonneg : 0 ≤ xs[u] := by simpa using h0
      simp only [List.getElem_cons_succ, List.set_cons_succ, List.map_cons, List.sum_cons]
      rw [ih u hbound hnonneg]
      omega

theorem scan_next_edge (rows : Array (Array Int)) (cursor : Array Int)
    (valid : ValidCursor rows cursor) (u : Int) (nonneg : 0 ≤ u) (uBound : u.toNat < rows.size)
    (unscanned : Cpp.get cursor u ≠ Cpp.size (Cpp.get rows u)) :
    let next := Cpp.set cursor u (Cpp.get cursor u + 1)
    ValidCursor rows next ∧ Scanned next = Scanned cursor + 1 ∧
      EdgeCount rows - Scanned next + 1 = EdgeCount rows - Scanned cursor := by
  intro next
  have hu : u.toNat < cursor.size := by simpa [valid.1] using uBound
  obtain ⟨hp, hle⟩ := valid.2 u.toNat uBound
  have strict : cursor[u.toNat]! < rows[u.toNat]!.size := by
    simp only [Cpp.get, Cpp.size] at unscanned
    omega
  have nextValid : ValidCursor rows next := by
    refine ⟨by simp [next, valid.1], ?_⟩
    intro i hi
    rw [show next = Cpp.set cursor u (Cpp.get cursor u + 1) by rfl, getElemBang_set _ _ _ _ hu]
    split
    · rename_i eq
      subst i
      show 0 ≤ cursor[u.toNat]! + 1 ∧ cursor[u.toNat]! + 1 ≤ rows[u.toNat]!.size
      omega
    · exact valid.2 i hi
  have step : Scanned next = Scanned cursor + 1 := by
    have atList : u.toNat < cursor.toList.length := by simpa using hu
    have eq : cursor.toList[u.toNat] = Cpp.get cursor u := by
      simp [Cpp.get, getElem!_pos, hu]
    have h : 0 ≤ cursor.toList[u.toNat] := by
      simpa [eq, Cpp.get] using hp
    simpa [Scanned, next, Cpp.set, eq] using sum_bump cursor.toList u.toNat atList h
  have upper := scanned_le_edges rows next nextValid
  exact ⟨nextValid, step, by omega⟩

end Proofs.BipartiteMatching

namespace Proofs.BipartiteMatching

def Adjacent (rows : Array (Array Int)) (u v : Nat) : Prop := (v : Int) ∈ rows[u]!.toList

def RowBounds (rows : Array (Array Int)) (rightSize : Nat) : Prop :=
  ∀ i, i < rows.size → ∀ v ∈ rows[i]!.toList, 0 ≤ v ∧ v < rightSize

theorem read_cursor_edge {rows : Array (Array Int)} {cursor : Array Int} {rightSize : Nat}
    (bounds : RowBounds rows rightSize) (valid : ValidCursor rows cursor) {u : Int}
    (uValid : 0 ≤ u ∧ u.toNat < rows.size)
    (pending : Cpp.get cursor u ≠ Cpp.size (Cpp.get rows u)) :
    let v := Cpp.get (Cpp.get rows u) (Cpp.get cursor u)
    0 ≤ v ∧ v.toNat < rightSize ∧ Adjacent rows u.toNat v.toNat := by
  intro v
  have checked := valid.2 u.toNat uValid.2
  have lt : (Cpp.get cursor u).toNat < (Cpp.get rows u).size := by
    change 0 ≤ Cpp.get cursor u ∧ Cpp.get cursor u ≤ (Cpp.get rows u).size at checked
    unfold Cpp.size at pending
    omega
  have belongs : v ∈ (Cpp.get rows u).toList := by
    change (Cpp.get rows u)[(Cpp.get cursor u).toNat]! ∈ (Cpp.get rows u).toList
    rw [getElem!_pos (Cpp.get rows u) _ lt]
    exact Array.getElem_mem_toList lt
  obtain ⟨hv, hr⟩ := bounds u.toNat uValid.2 v belongs
  exact ⟨hv, by omega, by simpa [Adjacent, Cpp.get, show (v.toNat : Int) = v by omega] using belongs⟩

theorem free_right {adjacent : Nat → Nat → Prop} {left right : Array Int}
    (inv : InverseExcept adjacent left right (-1)) (v : Nat) (unmatched : right[v]! = -1) :
    InverseExcept adjacent left right v := by
  constructor
  · intro u hu
    rcases inv.forward u hu with h | ⟨nonneg, br, notNeg, inverse, edge⟩
    · exact Or.inl h
    · refine Or.inr ⟨nonneg, br, ?_, inverse, edge⟩
      intro same
      rw [same, Int.toNat_natCast, unmatched] at inverse
      omega
  · intro w hw
    rcases inv.backward w hw with impossible | free | matched
    · omega
    · exact Or.inr (Or.inl free)
    · exact Or.inr (Or.inr matched)

def Unscanned (rows : Array (Array Int)) (cursor : Array Int) : Nat :=
  EdgeCount rows - Scanned cursor

def AugmentBudget (rows : Array (Array Int)) (cursor path : Array Int) : Nat :=
  3 * Unscanned rows cursor + path.size

theorem budget_scan_push (rows : Array (Array Int)) {before after path : Array Int} (u : Int)
    (step : Unscanned rows after + 1 = Unscanned rows before) :
    AugmentBudget rows after (path.push u) + 2 = AugmentBudget rows before path := by
  simp only [AugmentBudget, Array.size_push]
  omega

theorem budget_scan_stay (rows : Array (Array Int)) {before after path : Array Int}
    (step : Unscanned rows after + 1 = Unscanned rows before) :
    AugmentBudget rows after path + 3 = AugmentBudget rows before path := by
  simp only [AugmentBudget]
  omega

theorem budget_pop (rows : Array (Array Int)) (cursor path : Array Int) (nonempty : 0 < path.size) :
    AugmentBudget rows cursor path.pop + 1 = AugmentBudget rows cursor path := by
  simp only [AugmentBudget, Array.size_pop]
  omega

theorem reverse_pop (path : Array Int) (nonempty : 0 < path.size) :
    path.toList.reverse = Cpp.back path :: path.pop.toList.reverse := by
  obtain ⟨p, x, rfl⟩ := Array.exists_push_of_size_pos nonempty
  simp [Cpp.back]

end Proofs.BipartiteMatching

namespace Proofs.BipartiteMatching

abbrev AugmentOutput := Bool × Array Int × Array Int × Array Int × Array Int × Array Int

def AugmentPost (rows : Array (Array Int)) (left right cursor : Array Int)
    (out : AugmentOutput) (t0 t : Nat) : Prop :=
  ValidCursor rows out.2.2.2.2.1 ∧ InverseExcept (Adjacent rows) out.2.1 out.2.2.1 (-1) ∧
  out.2.1.size = left.size ∧ out.2.2.1.size = right.size ∧
  (if out.1 then matchedCount out.2.1 = matchedCount left + 1
   else out.2.1 = left ∧ out.2.2.1 = right) ∧
  t + 3 * Unscanned rows out.2.2.2.2.1 ≤ t0 + 4 + 3 * Unscanned rows cursor ∧ out.2.2.2.1.size = left.size

structure DfsStack (rows : Array (Array Int)) (left right d c p : Array Int) : Prop where
  size : d.size = left.size
  cursor : ValidCursor rows c
  path : OpenStack (Adjacent rows) left right.size p.toList.reverse
  levels : DescendingLevels d p.toList.reverse

theorem DfsStack.pop {rows : Array (Array Int)} {l r d c p : Array Int}
    (stack : DfsStack rows l r d c p) (nonempty : 0 < p.size) :
    DfsStack rows l r (Cpp.set d (Cpp.back p) (-1)) c p.pop := by
  have h := reverse_pop p nonempty
  have shape := h ▸ stack.path
  have levels := h ▸ stack.levels
  exact ⟨by simp [stack.size], stack.cursor, shape.pop, levels.pop_dead shape stack.size⟩

theorem DfsStack.read {rows : Array (Array Int)} {l r d c p : Array Int}
    (stack : DfsStack rows l r d c p) (nonempty : 0 < p.size) (rowsSize : rows.size = l.size)
    (bounds : RowBounds rows r.size)
    (pending : Cpp.get c (Cpp.back p) ≠ Cpp.size (Cpp.get rows (Cpp.back p))) :
    let v := Cpp.get (Cpp.get rows (Cpp.back p)) (Cpp.get c (Cpp.back p))
    0 ≤ v ∧ v.toNat < r.size ∧ Adjacent rows (Cpp.back p).toNat v.toNat := by
  have h := reverse_pop p nonempty
  have shape := h ▸ stack.path
  have topBounds := shape.bounds (Cpp.back p) (by simp)
  exact read_cursor_edge bounds stack.cursor ⟨topBounds.1, by simpa [rowsSize] using topBounds.2⟩ pending

theorem DfsStack.scan {rows : Array (Array Int)} {l r d c p : Array Int}
    (stack : DfsStack rows l r d c p) (nonempty : 0 < p.size) (rowsSize : rows.size = l.size)
    (pending : Cpp.get c (Cpp.back p) ≠ Cpp.size (Cpp.get rows (Cpp.back p))) :
    let next := Cpp.set c (Cpp.back p) (Cpp.get c (Cpp.back p) + 1)
    ValidCursor rows next ∧ Unscanned rows next + 1 = Unscanned rows c := by
  intro next
  have shape := (reverse_pop p nonempty) ▸ stack.path
  obtain ⟨nonneg, valid⟩ := shape.bounds (Cpp.back p) (by simp)
  have h := scan_next_edge rows c stack.cursor (Cpp.back p) nonneg (by simpa [rowsSize] using valid) pending
  exact ⟨h.1, h.2.2⟩

theorem DfsStack.push {rows : Array (Array Int)} {l r d c p next : Array Int}
    (stack : DfsStack rows l r d c p) (pos : 0 < p.size)
    (valid : ValidCursor rows next) (inv : InverseExcept (Adjacent rows) l r (-1))
    (v : Int) (v0 : 0 ≤ v) (vb : v.toNat < r.size)
    (taken : Cpp.get r v ≠ -1) (edge : Adjacent rows (Cpp.back p).toNat v.toNat)
    (higher : Cpp.get d (Cpp.back p) < Cpp.get d (Cpp.get r v)) :
    DfsStack rows l r d next (p.push (Cpp.get r v)) := by
  have shape := (reverse_pop p pos) ▸ stack.path
  have h := extend_stack inv shape v.toNat vb taken edge
  have lev := (reverse_pop p pos) ▸ stack.levels
  exact ⟨stack.size, valid, by simpa [reverse_pop p pos, Cpp.get] using h,
    by simpa [reverse_pop p pos] using lev.push higher⟩

private theorem DfsStack.pop_budget {rows : Array (Array Int)} {l r d c p : Array Int}
    (_ : DfsStack rows l r d c p) (pos : 0 < p.size) :
    AugmentBudget rows c p.pop + 1 = AugmentBudget rows c p :=
  budget_pop rows c p pos

private theorem DfsStack.pop_account {rows : Array (Array Int)} {l r d c p : Array Int}
    (stack : DfsStack rows l r d c p) (pos : 0 < p.size) (t bound : Nat)
    (work : t + AugmentBudget rows c p ≤ bound) :
    t + 1 + AugmentBudget rows c p.pop ≤ bound ∧
      AugmentBudget rows c p.pop < AugmentBudget rows c p := by
  have h := stack.pop_budget pos
  omega

private theorem push_account (rows : Array (Array Int)) {before after path : Array Int}
    (newVertex : Int) (t bound : Nat)
    (step : Unscanned rows after + 1 = Unscanned rows before)
    (work : t + AugmentBudget rows before path ≤ bound) :
    t + 1 + 1 + AugmentBudget rows after (path.push newVertex) ≤ bound ∧
      AugmentBudget rows after (path.push newVertex) < AugmentBudget rows before path := by
  have h := budget_scan_push rows newVertex (path := path) step
  omega

private theorem stay_account (rows : Array (Array Int)) {before after path : Array Int}
    (t bound : Nat) (step : Unscanned rows after + 1 = Unscanned rows before)
    (work : t + AugmentBudget rows before path ≤ bound) :
    t + 1 + AugmentBudget rows after path ≤ bound ∧
      AugmentBudget rows after path < AugmentBudget rows before path := by
  have h := budget_scan_stay rows (path := path) step
  omega

private theorem exit_cost (rows : Array (Array Int)) (c p : Array Int) (t b : Nat)
    (budget : t + AugmentBudget rows c p ≤ b) :
    t + 1 + 3 * Unscanned rows c ≤ b + 1 := by
  unfold AugmentBudget at budget
  omega

private theorem flip_cost (rows : Array (Array Int)) (c next p : Array Int) (t b : Nat)
    (budget : t + AugmentBudget rows c p ≤ b)
    (scan : Unscanned rows next + 1 = Unscanned rows c) :
    (t + 1 + 1 + p.size) + 3 * Unscanned rows next ≤ b + 1 := by
  unfold AugmentBudget at budget
  omega

private theorem flipStep_distance_size (path : Array Int) (visited : List Int) (s : FlipState) :
    (visited.foldl (flipStep path) s).2.2.2.size = s.2.2.2.size := by
  induction visited generalizing s with
  | nil => rfl
  | cons k tail ih =>
    simpa [flipStep] using ih (flipStep path s k)

private theorem flip_path_stack_shape {adjacent : Nat → Nat → Prop} (path left right distance : Array Int)
    (v : Int) (t0 : Nat) (nonempty : 0 < path.size)
    (chain : StackChain adjacent left right.size path.toList.reverse v) (unique : path.toList.Nodup)
    (matchingInput : InverseExcept adjacent left right v) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.bipartite_matching_detail.flip_path path v left right distance
    ⦃⇓ out c => ⌜InverseExcept adjacent out.1 out.2.1 (-1) ∧ matchedCount out.1 = matchedCount left + 1 ∧
      out.1.size = left.size ∧ out.2.1.size = right.size ∧ c = t0 + 1 + path.size ∧
      out.2.2.size = distance.size⌝⦄ := by
  obtain ⟨out, c, run, inv, plus, lSize, rSize, cost⟩ := run_of_triple
    (flip_path_stack path left right distance v t0 nonempty chain unique matchingInput)
  obtain ⟨other, t, run', shape, _⟩ := run_of_triple (flip_path_spec path v left right distance t0)
  rw [run] at run'
  have align : out = other := (Prod.mk.inj (Option.some.inj run')).1
  refine triple_of_run out c run ⟨inv, plus, lSize, rSize, cost, ?_⟩
  rw [align, shape]
  exact flipStep_distance_size path _ (v, left, right, distance)

theorem augment_spec (rows : Array (Array Int)) (left right distance cursor path : Array Int)
    (start shortest : Int) (t0 : Nat) (rowSize : rows.size = left.size) (distSize : distance.size = left.size)
    (bounds : RowBounds rows right.size) (initial : ValidCursor rows cursor)
    (matchingInput : InverseExcept (Adjacent rows) left right (-1))
    (startValid : 0 ≤ start ∧ start.toNat < left.size) (startFree : Cpp.get left start = -1)
    (enough : 3 * Unscanned rows cursor + 1 < Cpp.fuel) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.bipartite_matching_detail.augment start shortest rows left right distance cursor path
    ⦃⇓ out t => ⌜AugmentPost rows left right cursor out t0 t⌝⦄ := by
  have flip := flip_path_stack_shape (adjacent := Adjacent rows)
  mvcgen [cp.bipartite_matching_detail.augment, flip]
  case vc1.inv =>
    exact ⟨fun ⟨ret, ll, rr, d, c, stack⟩ t => ⌜ret = none ∧ ll = left ∧ rr = right ∧
      DfsStack rows left right d c stack ∧
      t + AugmentBudget rows c stack ≤ t0 + 3 + 3 * Unscanned rows cursor⌝,
      fun ⟨ret, ll, rr, d, c, stack⟩ t => ⌜AugmentPost rows left right cursor
        (ret.getD (false, ll, rr, d, c, stack)) t0 t⌝,
      fun ⟨_, _, _, _, c, stack⟩ => AugmentBudget rows c stack⟩
  all_goals simp +zetaDelta at *
  case vc2.step.isTrue =>
    obtain ⟨_, rfl, rfl, st, bound⟩ := ‹_ = none ∧ _›
    refine ⟨st.cursor, matchingInput, rfl, rfl, ⟨rfl, rfl⟩, ?_, st.size⟩
    have h := exit_cost rows _ _ _ _ bound
    rw [show t0 + 3 + 3 * Unscanned rows cursor + 1 = t0 + 4 + 3 * Unscanned rows cursor by omega] at h
    exact h
  case vc3.step.isFalse.isTrue =>
    obtain ⟨_, hl, hr, st, bound⟩ := ‹_ = none ∧ _›
    have pos := Array.size_pos_iff.mpr ‹_ ≠ (([] : List Int).toArray)›
    obtain ⟨time, decrease⟩ := st.pop_account pos _ _ bound
    exact ⟨⟨hl, hr, st.pop pos, time⟩, decrease⟩
  case vc4.nonempty =>
    exact Array.size_pos_iff.mpr ‹_ ≠ (([] : List Int).toArray)›
  case vc5.chain =>
    obtain ⟨_, hl, hr, st, bound⟩ := ‹_ = none ∧ _›
    rw [hl, hr]
    have pos := Array.size_pos_iff.mpr ‹_ ≠ (([] : List Int).toArray)›
    obtain ⟨v0, vb, ve⟩ := st.read pos rowSize bounds ‹_ ≠ _›
    exact st.path.close _ _ _ (reverse_pop _ pos) ⟨v0, vb⟩ ve
  case vc6.unique =>
    obtain ⟨_, _, _, st, _⟩ := ‹_ = none ∧ _›
    have h := st.levels.nodup.reverse
    simp only [List.reverse_reverse] at h
    exact h.imp (fun h e => h (Eq.symm e))
  case vc7.matchingInput =>
    obtain ⟨_, hl, hr, st, bound⟩ := ‹_ = none ∧ _›
    rw [hl, hr]
    have pos := Array.size_pos_iff.mpr ‹_ ≠ (([] : List Int).toArray)›
    obtain ⟨v0, vb, ve⟩ := st.read pos rowSize bounds ‹_ ≠ _›
    have free (v : Int) (hv : 0 ≤ v) (unused : Cpp.get right v = -1) :
        InverseExcept (Adjacent rows) left right v := by
      simpa only [Int.toNat_of_nonneg hv] using free_right matchingInput v.toNat unused
    exact free _ v0 (by
      have h := ‹_ = -1 ∧ _ = shortest›.1
      simpa only [hr] using h)
  case vc8.step.isFalse.isFalse.isTrue.post.success =>
    obtain ⟨_, hl, hr, st, bound⟩ := ‹_ = none ∧ _›
    obtain ⟨inv, plus, lSize, rSize, cost, dsize⟩ := ‹InverseExcept _ _ _ _ ∧ _›
    have pos := Array.size_pos_iff.mpr ‹_ ≠ (([] : List Int).toArray)›
    obtain ⟨ok, step⟩ := st.scan pos rowSize ‹_ ≠ _›
    refine ⟨ok, inv, lSize.trans (congrArg Array.size hl), rSize.trans (congrArg Array.size hr), ?_, ?_, dsize.trans st.size⟩
    · simpa [hl] using plus
    · rw [cost]
      have h := flip_cost rows _ _ _ _ _ bound step
      rw [show t0 + 3 + 3 * Unscanned rows cursor + 1 = t0 + 4 + 3 * Unscanned rows cursor by omega] at h
      exact h
  case vc9.step.isFalse.isFalse.isFalse.isTrue =>
    rename_i guard
    obtain ⟨_, hl, hr, st, bound⟩ := ‹_ = none ∧ _›
    have pos := Array.size_pos_iff.mpr ‹_ ≠ (([] : List Int).toArray)›
    obtain ⟨ok, step⟩ := st.scan pos rowSize ‹_ ≠ _›
    obtain ⟨v0, vb, ve⟩ := st.read pos rowSize bounds ‹_ ≠ _›
    rw [hr] at guard ⊢
    refine ⟨⟨hl, rfl, ?_, ?_⟩, ?_⟩
    · exact st.push pos ok matchingInput _ v0 vb guard.1.1 ve (by rw [guard.2]; exact Int.lt_add_one_of_le (le_refl _))
    · exact (push_account rows _ _ _ step bound).1
    · exact (push_account rows _ _ _ step bound).2
  case vc10.step.isFalse.isFalse.isFalse.isFalse =>
    obtain ⟨_, hl, hr, st, bound⟩ := ‹_ = none ∧ _›
    have pos := Array.size_pos_iff.mpr ‹_ ≠ (([] : List Int).toArray)›
    obtain ⟨ok, step⟩ := st.scan pos rowSize ‹_ ≠ _›
    refine ⟨⟨hl, hr, ⟨st.size, ok, st.path, st.levels⟩, ?_⟩, ?_⟩
    · exact (stay_account rows _ _ step bound).1
    · exact (stay_account rows _ _ step bound).2
  case vc11.pre =>
    refine ⟨⟨⟨distSize, initial, OpenStack.root startValid startFree, by simp [DescendingLevels]⟩, ?_⟩, ?_⟩
    · simp [AugmentBudget, *]; omega
    · simpa [AugmentBudget] using enough
  case vc12.post.success.h_1 =>
    rename_i hpost
    simpa [*] using hpost
  case vc13.post.success.h_2 =>
    rename_i hpost
    simpa [*] using hpost

end Proofs.BipartiteMatching

open Std.Do Proofs.Cpp Proofs.Cpp.Gen

namespace Proofs.BipartiteMatching

abbrev PhaseState := Array Int × Array Int × Array Int × Array Int × Array Int

structure PhaseArrays (rows : Array (Array Int)) (left right : Array Int) (s : PhaseState) : Prop where
  leftSize : s.1.size = left.size
  rightSize : s.2.1.size = right.size
  distanceSize : s.2.2.1.size = left.size
  cursor : ValidCursor rows s.2.2.2.1
  matching : InverseExcept (Adjacent rows) s.1 s.2.1 (-1)
  cardinality : matchedCount left ≤ matchedCount s.1

private theorem valid_zero_cursor (rows : Array (Array Int)) : ValidCursor rows (Cpp.replicate (Cpp.size rows) 0) := by
  have hs : (Cpp.replicate (Cpp.size rows) 0 : Array Int).size = rows.size := by simp [Cpp.replicate, Cpp.size]
  refine ⟨hs, fun i hi => ?_⟩
  rw [getElem!_pos _ i (hs ▸ hi)]
  simp [Cpp.replicate]

private theorem unscanned_le (rows : Array (Array Int)) (cursor : Array Int) :
    Unscanned rows cursor ≤ EdgeCount rows := Nat.sub_le _ _

private theorem phase_progress (i : Int) (n : Nat) (h0 : 0 ≤ i) (hi : i < n) :
    0 ≤ i + 1 ∧ i + 1 ≤ n ∧ n - (i + 1).toNat < n - i.toNat := by omega

private theorem phase_account (i : Int) (n m initial before after oldEdges newEdges : Nat)
    (h0 : 0 ≤ i) (work : before + 3 * oldEdges ≤ initial + 1 + n + 5 * i.toNat + 3 * m)
    (step : after + 3 * newEdges ≤ before + 5 + 3 * oldEdges) :
    after + 3 * newEdges ≤ initial + 1 + n + 5 * (i + 1).toNat + 3 * m := by omega

private theorem phase_skipped (t remaining : Nat) : t + 1 + 3 * remaining ≤ t + 5 + 3 * remaining := by
  omega

private theorem phase_call_index (i : Int) (n : Nat) (h0 : 0 ≤ i) (hi : i < n) :
    i.toNat < n := by omega

theorem augment_phase_spec (rows : Array (Array Int)) (shortest : Int)
    (left right distance cursor path : Array Int) (t0 : Nat)
    (rowSize : rows.size = left.size) (distSize : distance.size = left.size) (bounds : RowBounds rows right.size)
    (matchingInput : InverseExcept (Adjacent rows) left right (-1))
    (outerFuel : rows.size < Cpp.fuel) (innerFuel : 3 * EdgeCount rows + 1 < Cpp.fuel) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.bipartite_matching_detail.augment_phase rows shortest left right distance cursor path
    ⦃⇓ out c => ⌜PhaseArrays rows left right out ∧ c ≤ t0 + 2 + 6 * rows.size + 3 * EdgeCount rows⌝⦄ := by
  have augment (u : Int) (l r d c p : Array Int) (t : Nat)
      (lSize : l.size = left.size) (rSize : r.size = right.size) (dSize : d.size = left.size)
      (cur : ValidCursor rows c) (inv : InverseExcept (Adjacent rows) l r (-1))
      (start : 0 ≤ u ∧ u.toNat < rows.size) (free : Cpp.get l u = -1) :=
    augment_spec rows l r d c p u shortest t (rowSize.trans lSize.symm) (dSize.trans lSize.symm)
      (by simpa [rSize] using bounds) cur inv ⟨start.1, by simpa [lSize, ← rowSize] using start.2⟩ free
      (by have h := unscanned_le rows c; omega)
  mvcgen [cp.bipartite_matching_detail.augment_phase, augment]
  case vc1.inv =>
    exact ⟨fun ⟨l, r, d, c, p, u⟩ t => ⌜PhaseArrays rows left right (l, r, d, c, p) ∧
        0 ≤ u ∧ u.toNat ≤ rows.size ∧
        t + 3 * Unscanned rows c ≤ t0 + 1 + rows.size + 5 * u.toNat + 3 * EdgeCount rows⌝,
      fun ⟨l, r, d, c, p, _⟩ t => ⌜PhaseArrays rows left right (l, r, d, c, p) ∧
        t ≤ t0 + 2 + 6 * rows.size + 3 * EdgeCount rows⌝,
      fun ⟨_, _, _, _, _, u⟩ => rows.size - u.toNat⟩
  all_goals simp +zetaDelta [Cpp.size] at *
  case vc2.step.isTrue =>
    obtain ⟨shape, pos, upper, before⟩ := ‹PhaseArrays rows left right _ ∧ _›
    exact ⟨shape, by omega⟩
  case vc3.step.isFalse.isTrue =>
    obtain ⟨shape, pos, upper, before⟩ := ‹PhaseArrays rows left right _ ∧ _›
    have pending := of_decide_eq_true ‹decide (_ < _) = true›
    have progress := phase_progress _ _ pos pending
    exact ⟨⟨shape, progress.1, progress.2.1,
      phase_account _ _ _ _ _ _ _ _ pos before (phase_skipped _ _)⟩, progress.2.2⟩
  case vc4.lSize =>
    exact (show PhaseArrays rows left right _ ∧ _ from ‹PhaseArrays rows left right _ ∧ _›).1.leftSize
  case vc5.rSize =>
    exact (show PhaseArrays rows left right _ ∧ _ from ‹PhaseArrays rows left right _ ∧ _›).1.rightSize
  case vc6.dSize =>
    exact (show PhaseArrays rows left right _ ∧ _ from ‹PhaseArrays rows left right _ ∧ _›).1.distanceSize
  case vc7.cur =>
    exact (show PhaseArrays rows left right _ ∧ _ from ‹PhaseArrays rows left right _ ∧ _›).1.cursor
  case vc8.inv =>
    exact (show PhaseArrays rows left right _ ∧ _ from ‹PhaseArrays rows left right _ ∧ _›).1.matching
  case vc9.start =>
    obtain ⟨shape, pos, upper, before⟩ := ‹PhaseArrays rows left right _ ∧ _›
    have pending := of_decide_eq_true ‹decide (_ < _) = true›
    exact ⟨pos, phase_call_index _ _ pos pending⟩
  case vc10.free =>
    exact (show _ ∧ _ from ‹_ ∧ _›).1
  case vc11.step.isFalse.isFalse.post.success =>
    obtain ⟨shape, pos, upper, before⟩ := ‹PhaseArrays rows left right _ ∧ _›
    obtain ⟨valid, matchingOut, lSize, rSize, cardinal, work, dSize⟩ := ‹AugmentPost _ _ _ _ _ _ _›
    have pending := of_decide_eq_true ‹decide (_ < _) = true›
    have hcount := shape.cardinality
    have progress := phase_progress _ _ pos pending
    refine ⟨⟨⟨lSize.trans shape.leftSize, rSize.trans shape.rightSize, dSize.trans shape.leftSize,
      valid, matchingOut, ?_⟩, progress.1, progress.2.1,
      phase_account _ _ _ _ _ _ _ _ pos before (by simpa [Nat.add_assoc] using work)⟩, progress.2.2⟩
    split at cardinal
    · exact hcount.trans (by rw [cardinal]; exact Nat.le_succ _)
    · rwa [cardinal.1]
  case vc12.pre =>
    have slots := valid_zero_cursor rows
    have work := unscanned_le rows (Cpp.replicate (Cpp.size rows) 0)
    simp only [Cpp.size] at work slots
    exact ⟨⟨⟨rfl, rfl, distSize, slots, matchingInput, le_rfl⟩, by omega⟩, outerFuel⟩
  case vc13.post.success =>
    assumption

end Proofs.BipartiteMatching


open Std.Do Proofs.Cpp Proofs.Cpp.Gen

namespace Proofs.BipartiteMatching

abbrev BfsState := Int × Array Int × Array Int

def bfsScan (right : Array Int) (nextLevel : Int) (s : BfsState) (v : Int) : BfsState :=
  let mate := Cpp.get right v
  if mate = -1 then (nextLevel, s.2.1, s.2.2)
  else if s.1 = -1 ∧ Cpp.get s.2.1 mate = -1
  then (s.1, Cpp.set s.2.1 mate nextLevel, s.2.2.push mate)
  else s

theorem scan_layer_row_spec (row right : Array Int) (nextLevel : Int) (s : BfsState) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.bipartite_matching_detail.scan_layer_row row right nextLevel s.1 s.2.1 s.2.2
    ⦃⇓ out c => ⌜out = row.toList.foldl (bfsScan right nextLevel) s ∧ c ≤ t0 + 1 + 2 * row.size⌝⦄ := by
  rcases s with ⟨shortest, distance, queue⟩
  mvcgen [cp.bipartite_matching_detail.scan_layer_row]
  case inv1 =>
    exact ⇓⟨xs, st⟩ c => ⌜st = xs.prefix.foldl (bfsScan right nextLevel) (shortest, distance, queue) ∧
      c ≤ t0 + 1 + 2 * xs.prefix.length⌝
  all_goals simp +zetaDelta at *
  case vc1.step.isTrue =>
    rename_i guard
    obtain ⟨shape, work⟩ := ‹_ = _ ∧ _ ≤ _›
    refine ⟨?_, by omega⟩
    rw [← shape]
    simp [bfsScan, guard]
  case vc2.step.isFalse.isTrue =>
    rename_i matched guard
    obtain ⟨shape, work⟩ := ‹_ = _ ∧ _ ≤ _›
    refine ⟨?_, by omega⟩
    rw [← shape]
    simp [bfsScan, matched, guard]
  case vc3.step.isFalse.isFalse =>
    rename_i matched guard
    obtain ⟨shape, work⟩ := ‹_ = _ ∧ _ ≤ _›
    refine ⟨?_, by omega⟩
    rw [← shape]
    rw [bfsScan, if_neg matched]
    rw [if_neg (fun h => guard h.1 h.2)]
  case vc4.pre => omega
  case vc5.post.success => assumption

end Proofs.BipartiteMatching


namespace Proofs.BipartiteMatching

structure Frontier (distance queue : Array Int) : Prop where
  inside : ∀ u ∈ queue.toList, 0 ≤ u ∧ u.toNat < distance.size
  unique : queue.toList.Nodup
  marked : ∀ u, 0 ≤ u → u.toNat < distance.size → (Cpp.get distance u ≠ -1 ↔ u ∈ queue.toList)

theorem Frontier.add {distance queue : Array Int} (ready : Frontier distance queue)
    (u level : Int) (u0 : 0 ≤ u) (ub : u.toNat < distance.size)
    (unmarked : Cpp.get distance u = -1) (levelValid : level ≠ -1) :
    Frontier (Cpp.set distance u level) (queue.push u) := by
  have absent : u ∉ queue.toList := by
    intro mem
    exact (ready.marked u u0 ub).mpr mem unmarked
  constructor
  · intro p hp
    simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hp
    rw [size_set]
    rcases hp with hp | rfl
    · exact ready.inside p hp
    · exact ⟨u0, ub⟩
  · rw [Array.toList_push, List.nodup_append]
    exact ⟨ready.unique, by simp, fun p hp y hy => by
      obtain rfl := List.mem_singleton.mp hy
      exact fun eq => absent (eq ▸ hp)⟩
  · intro p hp hb
    rw [size_set] at hb
    simp only [Cpp.get, Array.toList_push, List.mem_append, List.mem_singleton]
    rw [getElemBang_set distance u level p.toNat ub]
    by_cases eq : p = u
    · subst p
      simp [levelValid]
    · rw [if_neg (by omega), or_iff_left eq]
      exact ready.marked p hp hb

theorem bfsScan_step (right : Array Int) (nextLevel v : Int) (s : BfsState)
    (validLevel : nextLevel ≠ -1) (ready : Frontier s.2.1 s.2.2)
    (mateBounds : Cpp.get right v = -1 ∨ 0 ≤ Cpp.get right v ∧ (Cpp.get right v).toNat < s.2.1.size) :
    let out := bfsScan right nextLevel s v
    Frontier out.2.1 out.2.2 ∧ out.2.1.size = s.2.1.size ∧ s.2.2.toList ⊆ out.2.2.toList ∧
      (out.1 = -1 → s.1 = -1 ∧ Cpp.get right v ≠ -1 ∧ Cpp.get right v ∈ out.2.2.toList) := by
  simp only [bfsScan]
  split
  · rename_i free
    exact ⟨ready, rfl, fun _ h => h, fun h => (validLevel h).elim⟩
  · rename_i taken
    obtain ⟨mate0, mateBound⟩ := mateBounds.resolve_left taken
    split
    · rename_i new
      refine ⟨ready.add _ nextLevel mate0 mateBound new.2 validLevel, by simp, ?_, ?_⟩
      · intro u hu
        simp [hu]
      · intro _
        exact ⟨new.1, taken, by simp⟩
    · rename_i old
      refine ⟨ready, rfl, fun _ h => h, fun h => ⟨h, taken, ?_⟩⟩
      exact (ready.marked _ mate0 mateBound).mp (fun m => old ⟨h,m⟩)

theorem bfsScan_row (right : Array Int) (nextLevel : Int) (row : List Int) (s : BfsState)
    (validLevel : nextLevel ≠ -1) (ready : Frontier s.2.1 s.2.2)
    (mateBounds : ∀ v ∈ row, Cpp.get right v = -1 ∨ 0 ≤ Cpp.get right v ∧
      (Cpp.get right v).toNat < s.2.1.size) :
    let out := row.foldl (bfsScan right nextLevel) s
    Frontier out.2.1 out.2.2 ∧ out.2.1.size = s.2.1.size ∧ s.2.2.toList ⊆ out.2.2.toList ∧
      (out.1 = -1 → s.1 = -1 ∧
        ∀ v ∈ row, Cpp.get right v ≠ -1 ∧ Cpp.get right v ∈ out.2.2.toList) := by
  induction row generalizing s with
  | nil => simp [ready]
  | cons v rest ih =>
    let mid := bfsScan right nextLevel s v
    have ⟨f, same, extension, seen⟩ := bfsScan_step right nextLevel v s validLevel ready (mateBounds v (by simp))
    have tailBounds : ∀ w ∈ rest, Cpp.get right w = -1 ∨ 0 ≤ Cpp.get right w ∧
        (Cpp.get right w).toNat < mid.2.1.size := by
      intro w hw
      rw [same]
      exact mateBounds w (by simp [hw])
    obtain ⟨hReady, hSame, hSub, hSeen⟩ := ih mid f tailBounds
    refine ⟨hReady, hSame.trans same, fun _ mem => hSub (extension mem), ?_⟩
    intro noFree
    obtain ⟨previous, mem⟩ := hSeen noFree
    obtain ⟨first, taken, added⟩ := seen previous
    refine ⟨first, fun w hw => ?_⟩
    rcases List.mem_cons.mp hw with rfl | hw
    · exact ⟨taken, hSub added⟩
    · exact mem w hw

end Proofs.BipartiteMatching


namespace Proofs.BipartiteMatching

theorem bfsScan_queue_prefix (right : Array Int) (nextLevel v : Int) (s : BfsState) :
    s.2.2.toList <+: (bfsScan right nextLevel s v).2.2.toList := by
  simp only [bfsScan]
  split
  · exact List.prefix_rfl
  · split
    · simp only [Array.toList_push]
      exact List.prefix_append _ _
    · exact List.prefix_rfl

theorem bfsScan_row_prefix (right : Array Int) (nextLevel : Int) (row : List Int) (s : BfsState) :
    s.2.2.toList <+: (row.foldl (bfsScan right nextLevel) s).2.2.toList := by
  induction row generalizing s with
  | nil => exact List.prefix_rfl
  | cons v rest ih =>
    exact (bfsScan_queue_prefix right nextLevel v s).trans (ih (bfsScan right nextLevel s v))

def NonnegativeLayers (s : BfsState) : Prop :=
  ∀ u ∈ s.2.2.toList, 0 ≤ Cpp.get s.2.1 u

theorem bfsScan_nonnegative (right : Array Int) (nextLevel : Int) (v : Int) (s : BfsState)
    (level : 0 ≤ nextLevel) (all : NonnegativeLayers s) (shape : Frontier s.2.1 s.2.2)
    (mateBounds : Cpp.get right v = -1 ∨ 0 ≤ Cpp.get right v ∧ (Cpp.get right v).toNat < s.2.1.size) :
    NonnegativeLayers (bfsScan right nextLevel s v) := by
  simp only [bfsScan]
  split
  · exact all
  · rename_i matched
    split
    · obtain ⟨m0, mb⟩ := mateBounds.resolve_left matched
      intro u mem
      simp only [Array.toList_push, List.mem_append, List.mem_singleton] at mem
      simp only [Cpp.get]
      have bound : right[v.toNat]!.toNat < s.2.1.size := mb
      rw [getElemBang_set s.2.1 right[v.toNat]! nextLevel u.toNat bound]
      rcases mem with mem | rfl
      · have nonneg := (shape.inside u mem).1
        split
        · exact level
        · exact all u mem
      · have same : (Cpp.get right v).toNat = right[v.toNat]!.toNat := rfl
        rw [if_pos same]
        exact level
    · exact all

theorem bfsScan_row_nonnegative (right : Array Int) (nextLevel : Int) (row : List Int) (s : BfsState)
    (level : 0 ≤ nextLevel) (all : NonnegativeLayers s) (shape : Frontier s.2.1 s.2.2)
    (mateBounds : ∀ v ∈ row, Cpp.get right v = -1 ∨ 0 ≤ Cpp.get right v ∧
      (Cpp.get right v).toNat < s.2.1.size) :
    NonnegativeLayers (row.foldl (bfsScan right nextLevel) s) := by
  induction row generalizing s with
  | nil => exact all
  | cons v rest ih =>
    let mid := bfsScan right nextLevel s v
    have validLevel : nextLevel ≠ -1 := by omega
    have b := mateBounds v (by simp)
    have h := bfsScan_step right nextLevel v s validLevel shape b
    apply ih mid (bfsScan_nonnegative right nextLevel v s level all shape b) h.1
    intro w hw
    rw [show mid.2.1.size = s.2.1.size from h.2.1]
    exact mateBounds w (List.mem_cons_of_mem _ hw)

end Proofs.BipartiteMatching


namespace Proofs.BipartiteMatching

def ValidRowRights (rows : Array (Array Int)) (right : Array Int) : Prop :=
  ∀ u, 0 ≤ u → u.toNat < rows.size → ∀ v ∈ (Cpp.get rows u).toList, 0 ≤ v ∧ v.toNat < right.size

def ClosedRows (rows : Array (Array Int)) (right : Array Int) (scanned queued : List Int) : Prop :=
  ∀ u ∈ scanned, ∀ v ∈ (Cpp.get rows u).toList,
    Cpp.get right v ≠ -1 ∧ Cpp.get right v ∈ queued

structure LayerFrame (rows : Array (Array Int)) (left right : Array Int) (i : Int) (s : BfsState) : Prop where
  nonneg : 0 ≤ i
  cursor : i.toNat ≤ s.2.2.size
  size : s.2.1.size = left.size
  frontier : Frontier s.2.1 s.2.2
  nonnegative : NonnegativeLayers s
  roots : ∀ u, 0 ≤ u → u.toNat < left.size → Cpp.get left u = -1 → u ∈ s.2.2.toList
  closed : s.1 = -1 → ClosedRows rows right (s.2.2.toList.take i.toNat) s.2.2.toList

private theorem take_of_extended_queue {before after : List Int} (pre : before <+: after)
    (i : Nat) (inside : i < before.length) :
    after.take (i + 1) = before.take i ++ [before[i]] := by
  obtain ⟨tail, rfl⟩ := pre
  rw [List.take_append_of_le_length (by omega), List.take_succ_eq_append_getElem inside]

theorem Frontier.queue_size {distance queue : Array Int} (ready : Frontier distance queue) :
    queue.size ≤ distance.size := by
  let normal := (List.range distance.size).map (fun u : Nat => (u : Int))
  have subset : queue.toList ⊆ normal := by
    intro u member
    obtain ⟨u0, ub⟩ := ready.inside u member
    apply List.mem_map.mpr
    exact ⟨u.toNat, List.mem_range.mpr ub, by omega⟩
  simpa [normal] using ready.unique.length_le_of_subset subset

theorem LayerFrame.advance {rows : Array (Array Int)} {left right : Array Int} {i : Int} {s : BfsState}
    (frame : LayerFrame rows left right i s) (rowSize : rows.size = left.size)
    (validRows : ValidRowRights rows right) (matchingInput : InverseExcept (Adjacent rows) left right (-1))
    (pending : i.toNat < s.2.2.size) :
    let u := Cpp.get s.2.2 i
    let level := Cpp.get s.2.1 u + 1
    let out := (Cpp.get rows u).toList.foldl (bfsScan right level) s
    LayerFrame rows left right (i + 1) out := by
  intro u level out
  have member : u ∈ s.2.2.toList := by
    dsimp [u, Cpp.get]
    rw [getElem!_pos s.2.2 i.toNat pending]
    exact Array.getElem_mem_toList pending
  obtain ⟨u0, uBound⟩ := frame.frontier.inside u member
  have ub : u.toNat < rows.size := by simpa [rowSize, ← frame.size] using uBound
  have levelPositive : 0 ≤ level := by
    have := frame.nonnegative u member
    dsimp [level]
    omega
  have notSentinel : level ≠ -1 := by omega
  let row := (Cpp.get rows u).toList
  have hmates : ∀ v ∈ row, Cpp.get right v = -1 ∨
      0 ≤ Cpp.get right v ∧ (Cpp.get right v).toNat < s.2.1.size := by
    intro v mem
    obtain ⟨v0, vb⟩ := validRows u u0 ub v mem
    rcases matchingInput.backward v.toNat vb with impossible | free | ⟨hv, hbound, _⟩
    · omega
    · exact Or.inl free
    · exact Or.inr ⟨hv, by simpa [Cpp.get, frame.size] using hbound⟩
  obtain ⟨f, ds, included, processed⟩ := bfsScan_row right level row s notSentinel frame.frontier hmates
  have pre := bfsScan_row_prefix right level row s
  have revisit := bfsScan_row_nonnegative right level row s levelPositive frame.nonnegative frame.frontier hmates
  have size : s.2.2.size ≤ out.2.2.size := by simpa using pre.length_le
  have i0 := frame.nonneg
  have idx : (i + 1).toNat = i.toNat + 1 := by omega
  refine ⟨by omega, ?_, ds.trans frame.size, f, revisit, ?_, ?_⟩
  · rw [idx]
    exact le_trans (Nat.succ_le_of_lt pending) size
  · intro u hu ub free
    exact included (frame.roots u hu ub free)
  · intro noFree
    obtain ⟨beforeFree, nowClosed⟩ := processed noFree
    have inside : i.toNat < s.2.2.toList.length := by simpa using pending
    have extended := take_of_extended_queue pre i.toNat inside
    change ClosedRows rows right (out.2.2.toList.take (i + 1).toNat) out.2.2.toList
    rw [idx, extended]
    intro vertex mv v me
    rcases List.mem_append.mp mv with old | new
    · obtain ⟨notFree, oldMate⟩ := frame.closed beforeFree vertex old v me
      exact ⟨notFree, included oldMate⟩
    · have same : vertex = u := by
        simpa [u, Cpp.get, getElem!_pos, pending] using List.mem_singleton.mp new
      subst vertex
      exact nowClosed v me

end Proofs.BipartiteMatching

open Std.Do Proofs.Cpp Proofs.Cpp.Gen

namespace Proofs.BipartiteMatching

private def freeQueue (left : Array Int) (visited : List Int) : List Int :=
  visited.filter fun u => decide (Cpp.get left u = -1)

private def seedDistance (left dist : Array Int) (visited : List Int) : Prop :=
  dist.size = left.size ∧ ∀ i, i < left.size →
    dist[i]! = if (i : Int) ∈ visited ∧ left[i]! = -1 then 0 else -1

private theorem seed_step_free (left dist : Array Int) (pref suff : List Int) (u : Int)
    (part : Cpp.range 0 (Cpp.size left) = pref ++ u :: suff)
    (inv : seedDistance left dist pref) (free : Cpp.get left u = -1) :
    seedDistance left (Cpp.set dist u 0) (pref ++ [u]) := by
  obtain ⟨hs, hd⟩ := inv
  have cursor := range_cursor part
  have len := congrArg List.length part
  simp [range_length, Cpp.size] at len cursor
  have bound : u.toNat < left.size := by omega
  have nonneg : 0 ≤ u := by omega
  refine ⟨by simp [hs], ?_⟩
  intro i hi
  rw [getElemBang_set _ _ _ _ (by omega)]
  split
  · rename_i ei
    have ec : (i : Int) = u := by omega
    have hf : left[i]! = -1 := by simpa [Cpp.get, ei] using free
    simp [ec, hf]
  · rename_i ne
    have ec : (i : Int) ≠ u := by omega
    simpa [List.mem_append, ec] using hd i hi

private theorem seed_step_taken (left dist : Array Int) (pref : List Int) (u : Int)
    (inv : seedDistance left dist pref) (taken : Cpp.get left u ≠ -1) :
    seedDistance left dist (pref ++ [u]) := by
  obtain ⟨hs, hd⟩ := inv
  refine ⟨hs, ?_⟩
  intro i hi
  by_cases eq : (i : Int) = u
  · have unable : left[i]! ≠ -1 := by simpa [Cpp.get, ← eq] using taken
    simp [unable, hd i hi]
  · simpa [List.mem_append, eq] using hd i hi

theorem seed_layers_spec (left distance queue : Array Int) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.bipartite_matching_detail.seed_layers left distance queue
    ⦃⇓ r c => ⌜seedDistance left r.1 (Cpp.range 0 (Cpp.size left)) ∧
      r.2.toList = freeQueue left (Cpp.range 0 (Cpp.size left)) ∧
      c = t0 + 1 + 2 * left.size + r.2.size⌝⦄ := by
  mvcgen [cp.bipartite_matching_detail.seed_layers]
  case inv1 =>
    exact ⇓⟨xs, d, q⟩ c => ⌜seedDistance left d xs.prefix ∧ q.toList = freeQueue left xs.prefix ∧
      c = t0 + 1 + left.size + xs.prefix.length + q.size⌝
  all_goals simp +zetaDelta [Cpp.size] at *
  case vc1.step.isTrue =>
    obtain ⟨di, qi, ci⟩ := ‹seedDistance _ _ _ ∧ _›
    refine ⟨seed_step_free _ _ _ _ _ ‹_› di ‹_›, ?_, by omega⟩
    simp [freeQueue, qi, ‹Cpp.get _ _ = -1›]
  case vc2.step.isFalse =>
    obtain ⟨di, qi, ci⟩ := ‹seedDistance _ _ _ ∧ _›
    refine ⟨seed_step_taken _ _ _ _ di ‹_›, ?_, by omega⟩
    simp [freeQueue, ‹Cpp.get _ _ ≠ -1›, qi]
  case vc3.pre =>
    simp [seedDistance, freeQueue, replicate]
    exact ⟨fun i hi => by rw [getElem!_pos _ _ (by simpa using hi)]; simp, ‹_›⟩
  case vc4.post.success =>
    obtain ⟨di, qi, ci⟩ := ‹seedDistance _ _ _ ∧ _›
    exact ⟨di, qi, by omega⟩

theorem seed_layers_ready (left distance queue : Array Int) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.bipartite_matching_detail.seed_layers left distance queue
    ⦃⇓ r c => ⌜r.1.size = left.size ∧ r.2.toList.Nodup ∧
      (∀ u, u ∈ r.2.toList ↔ 0 ≤ u ∧ u < left.size ∧ Cpp.get left u = -1) ∧
      (∀ i, i < left.size → r.1[i]! = if left[i]! = -1 then 0 else -1) ∧
      c ≤ t0 + 1 + 3 * left.size⌝⦄ := by
  have mem_range (u : Int) : u ∈ Cpp.range 0 (Cpp.size left) ↔ 0 ≤ u ∧ u < left.size := by
    rw [range_zero_size, List.mem_map]
    constructor
    · rintro ⟨i, hi, rfl⟩
      simp only [List.mem_range] at hi
      omega
    · rintro ⟨hu, hlt⟩
      exact ⟨u.toNat, List.mem_range.mpr (by omega), by omega⟩
  obtain ⟨r, c, run, ⟨size, levels⟩, vertices, cost⟩ :=
    run_of_triple (seed_layers_spec left distance queue t0)
  apply triple_of_run r c run
  refine ⟨size, ?_, ?_, ?_, ?_⟩
  · rw [vertices, freeQueue, range_zero_size]
    have nodup : ((List.range left.size).map (fun i : Nat => (i : Int))).Nodup :=
      List.Pairwise.map _ (fun _ _ h e => h (Int.ofNat.inj e)) List.nodup_range
    exact nodup.sublist List.filter_sublist
  · intro u
    rw [vertices, freeQueue, List.mem_filter, mem_range]
    simp [and_assoc]
  · intro i hi
    rw [levels i hi]
    have member : (i : Int) ∈ Cpp.range 0 (Cpp.size left) := (mem_range i).mpr (by omega)
    simp [member]
  · have hlen := List.length_filter_le (fun u => decide (Cpp.get left u = -1)) (Cpp.range 0 (Cpp.size left))
    rw [← freeQueue, ← vertices] at hlen
    simp [range_zero_size] at hlen
    omega

end Proofs.BipartiteMatching

open Std.Do Proofs.Cpp Proofs.Cpp.Gen

namespace Proofs.BipartiteMatching

def LayerCertificate (rows : Array (Array Int)) (left right : Array Int) (s : BfsState) : Prop :=
  s.2.1.size = left.size ∧ (s.1 = -1 →
    (∀ u, 0 ≤ u → u.toNat < left.size → Cpp.get left u = -1 → u ∈ s.2.2.toList) ∧
    ClosedRows rows right s.2.2.toList s.2.2.toList)

theorem LayerFrame.finish {rows : Array (Array Int)} {left right : Array Int} {i : Int} {s : BfsState}
    (frame : LayerFrame rows left right i s) (done : s.2.2.size ≤ i.toNat ∨ s.1 ≠ -1) :
    LayerCertificate rows left right s := by
  refine ⟨frame.size, fun noFree => ⟨frame.roots, ?_⟩⟩
  have hn := done.resolve_right (not_not_intro noFree)
  have closed := frame.closed noFree
  rwa [List.take_of_length_le (by simpa using hn)] at closed

theorem LayerFrame.seed {rows : Array (Array Int)} {left right d q : Array Int}
    (size : d.size = left.size) (unique : q.toList.Nodup)
    (roots : ∀ u, u ∈ q.toList ↔ 0 ≤ u ∧ u < left.size ∧ Cpp.get left u = -1)
    (levels : ∀ i, i < left.size → d[i]! = if left[i]! = -1 then 0 else -1) :
    LayerFrame rows left right 0 (-1, d, q) := by
  have roots' (u : Int) (hu : 0 ≤ u) (ub : u.toNat < left.size) :
      u ∈ q.toList ↔ Cpp.get left u = -1 := by
    rw [roots]
    have hlt : u < left.size := by omega
    simp [hu, hlt]
  refine ⟨by decide, by simp, size, ⟨?_, unique, ?_⟩, ?_, ?_, ?_⟩
  · intro u h
    obtain ⟨hu, ub, _⟩ := (roots u).mp h
    exact ⟨hu, by rw [size]; omega⟩
  · intro u hu ub
    have ub' : u.toNat < left.size := by simpa [size] using ub
    rw [roots' u hu ub']
    change d[u.toNat]! ≠ -1 ↔ left[u.toNat]! = -1
    rw [levels _ ub']
    split <;> simp_all
  · intro u h
    obtain ⟨hu, ub, free⟩ := (roots u).mp h
    change 0 ≤ d[u.toNat]!
    rw [levels _ (by omega)]
    change left[u.toNat]! = -1 at free
    simp [free]
  · intro u u0 ub free
    exact (roots' u u0 ub).mpr free
  · simp [ClosedRows]

theorem LayerFrame.advance_decreases {rows : Array (Array Int)} {left right : Array Int}
    {i : Int} {s : BfsState} (frame : LayerFrame rows left right i s)
    (pending : i < Cpp.size s.2.2) :
    left.size - (i + 1).toNat < left.size - i.toNat := by
  have hi := frame.nonneg
  have hq := frame.frontier.queue_size
  rw [frame.size] at hq
  simp only [Cpp.size] at pending
  omega

theorem alternating_layers_certificate (rows : Array (Array Int)) (left right distance queue : Array Int)
    (t0 : Nat) (rowSize : rows.size = left.size) (validRows : ValidRowRights rows right)
    (matchingInput : InverseExcept (Adjacent rows) left right (-1)) (fuel : left.size < Cpp.fuel) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.bipartite_matching_detail.alternating_layers rows left right distance queue
    ⦃⇓ out _ => ⌜LayerCertificate rows left right out⌝⦄ := by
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
    exact ⟨fun ⟨d, q, s, i⟩ _ => ⌜LayerFrame rows left right i (s, d, q)⌝,
      fun ⟨d, q, s, _⟩ _ => ⌜LayerCertificate rows left right (s, d, q)⌝,
      fun ⟨_, _, _, i⟩ => left.size - i.toNat⟩
  all_goals simp +zetaDelta at *
  case vc2.step.isTrue =>
    rename_i frame seeds done
    exact LayerFrame.finish frame (Or.inl (doneIndex _ _ done))
  case vc3.step.isFalse.isTrue =>
    rename_i frame u level seeds pending stop
    exact LayerFrame.finish frame (Or.inr stop.1)
  case vc4.step.isFalse.isFalse.post.success =>
    rename_i seeds pending guard run
    rw [run.1]
    refine ⟨?_, LayerFrame.advance_decreases ‹LayerFrame rows left right _ _› pending⟩
    have h : LayerFrame rows left right _ _ := ‹LayerFrame rows left right _ _›
    simpa [Array.foldl_toList] using h.advance rowSize validRows matchingInput (index _ _ _ _ h pending)
  case vc5.post.success.pre =>
    obtain ⟨size, unique, roots, levels, _⟩ := ‹_ ∧ _ ∧ _ ∧ _ ∧ _›
    exact ⟨LayerFrame.seed size unique (by simpa using roots) levels, fuel⟩
  case vc6.post.success.post.success =>
    assumption

end Proofs.BipartiteMatching

namespace Proofs.BipartiteMatching

variable {L R : Type} {adjacent : L → R → Prop}

structure Matching (adjacent : L → R → Prop) where
  edges : List (L × R)
  allowed : ∀ e ∈ edges, adjacent e.1 e.2
  nodup : edges.Nodup
  left_unique : ∀ a ∈ edges, ∀ b ∈ edges, a.1 = b.1 → a = b
  right_unique : ∀ a ∈ edges, ∀ b ∈ edges, a.2 = b.2 → a = b

def IncludesLeft (matching : Matching adjacent) (l : L) : Prop :=
  ∃ e ∈ matching.edges, e.1 = l

def IncludesRight (matching : Matching adjacent) (r : R) : Prop :=
  ∃ e ∈ matching.edges, e.2 = r

mutual

inductive ReachLeft (matching : Matching adjacent) : L → Prop where
  | start l : ¬ IncludesLeft matching l → ReachLeft matching l
  | matched {l r} : ReachRight matching r → (l, r) ∈ matching.edges → ReachLeft matching l

inductive ReachRight (matching : Matching adjacent) : R → Prop where
  | unmatched {l r} :
      ReachLeft matching l → adjacent l r → (l, r) ∉ matching.edges → ReachRight matching r

end

/-- A matched edge from a reachable left vertex also leads to a reachable right vertex:
a matched left vertex was first reached from its unique partner. -/
theorem reachable_neighbor (matching : Matching adjacent) {l : L} {r : R}
    (hl : ReachLeft matching l) (edge : adjacent l r) : ReachRight matching r := by
  classical
  by_cases h : (l, r) ∈ matching.edges
  · cases hl with
    | start l free => exact (free ⟨(l, r), h, rfl⟩).elim
    | @matched l mate hreach hmate =>
      have same := matching.left_unique (l, mate) hmate (l, r) h rfl
      have eq : mate = r := congrArg Prod.snd same
      simpa [eq] using hreach
  · exact ReachRight.unmatched hl edge h

noncomputable def coverOfEdge (m : Matching adjacent) (e : L × R) : L ⊕ R :=
  open Classical in if ReachLeft m e.1 then Sum.inr e.2 else Sum.inl e.1

theorem cover_nodup (m candidate : Matching adjacent) :
    (candidate.edges.map (coverOfEdge m)).Nodup := by
  classical
  refine (List.nodup_map_iff_inj_on candidate.nodup).mpr ?_
  intro a ha b hb same
  unfold coverOfEdge at same
  split at same <;> split at same
  · exact candidate.right_unique a ha b hb (by simpa using same)
  · contradiction
  · contradiction
  · exact candidate.left_unique a ha b hb (by simpa using same)

/-- The absence of an alternating path to an unmatched right vertex certifies maximum cardinality. -/
theorem maximum_of_no_augmenting_path (m : Matching adjacent)
    (noAugment : ∀ r, ReachRight m r → IncludesRight m r) (candidate : Matching adjacent) :
    candidate.edges.length ≤ m.edges.length := by
  classical
  have subset : candidate.edges.map (coverOfEdge m) ⊆ m.edges.map (coverOfEdge m) := by
    intro vertex member
    obtain ⟨⟨l, r⟩, edge, rfl⟩ := List.mem_map.mp member
    by_cases hl : ReachLeft m l
    · obtain ⟨⟨u, v⟩, matched, eq⟩ := noAugment r (reachable_neighbor m hl (candidate.allowed _ edge))
      change v = r at eq
      subst v
      have hu := ReachLeft.matched (reachable_neighbor m hl (candidate.allowed _ edge)) matched
      exact List.mem_map.mpr ⟨(u, r), matched, by simp [coverOfEdge, hl, hu]⟩
    · have occupied : IncludesLeft m l := by
        by_cases h : IncludesLeft m l
        · exact h
        · exact (hl (ReachLeft.start l h)).elim
      obtain ⟨⟨u, v⟩, edge', eq⟩ := occupied
      change u = l at eq
      subst u
      exact List.mem_map.mpr ⟨(l, v), edge', by simp [coverOfEdge, hl]⟩
  simpa using (cover_nodup m candidate).length_le_of_subset subset

/-- A checked exploration can overapproximate reachability, as long as it is closed under alternating steps. -/
structure Exploration (m : Matching adjacent) where
  left : L → Prop
  right : R → Prop
  starts : ∀ l, ¬ IncludesLeft m l → left l
  matched : ∀ l r, right r → (l, r) ∈ m.edges → left l
  unmatched : ∀ l r, left l → adjacent l r → (l, r) ∉ m.edges → right r
  right_matched : ∀ r, right r → IncludesRight m r

theorem Exploration.has_right {m : Matching adjacent} (explore : Exploration m) {r : R}
    (h : ReachRight m r) : explore.right r :=
  ReachRight.rec (motive_1 := fun l _ => explore.left l) (motive_2 := fun r _ => explore.right r)
    explore.starts (fun _ edge ih => explore.matched _ _ ih edge)
    (fun _ edge skip ih => explore.unmatched _ _ ih edge skip) h

theorem maximum_of_closed_exploration (m : Matching adjacent) (explore : Exploration m)
    (candidate : Matching adjacent) : candidate.edges.length ≤ m.edges.length :=
  maximum_of_no_augmenting_path m (fun r visited => explore.right_matched r (explore.has_right visited)) candidate

end Proofs.BipartiteMatching


open Proofs.Cpp

namespace Proofs.BipartiteMatching

def matchedLeftIndices (left : Array Int) : List (Fin left.size) :=
  (List.finRange left.size).filter (fun u => decide (left[u] ≠ -1))

private theorem mem_matchedLeftIndices (left : Array Int) (u : Fin left.size) :
    u ∈ matchedLeftIndices left ↔ left[u] ≠ -1 := by
  simp [matchedLeftIndices]

theorem matchedLeftIndices_length (left : Array Int) :
    (matchedLeftIndices left).length = matchedCount left := by
  rw [matchedLeftIndices, ← List.countP_eq_length_filter, matchedCount]
  have vals : (List.finRange left.size).map (fun u => left[u]) = left.toList := by
    apply List.ext_getElem
    · simp
    · intro i h₁ h₂
      simp
  rw [← vals, List.countP_map]
  rfl

/-- An exhausted breadth-first search assigns each competing edge a distinct occupied left vertex. -/
theorem LayerCertificate.maximum {rows : Array (Array Int)} {left right : Array Int} {s : BfsState}
    (certificate : LayerCertificate rows left right s) (stopped : s.1 = -1)
    (current : InverseExcept (Adjacent rows) left right (-1))
    (other : Matching (fun (u : Fin left.size) (v : Fin right.size) => Adjacent rows u v)) :
    other.edges.length ≤ matchedCount left := by
  classical
  obtain ⟨starts, closed⟩ := certificate.2 stopped
  let visited (u : Fin left.size) := (u.val : Int) ∈ s.2.2.toList
  have mate (u : Fin left.size) (v : Fin right.size) (hu : visited u) (edge : Adjacent rows u v) :
      ∃ k : Fin left.size, visited k ∧ left[k] = v.val := by
    have look : (v.val : Int) ∈ (Cpp.get rows (u.val : Int)).toList := by simpa [Adjacent, Cpp.get] using edge
    obtain ⟨taken, more⟩ := closed _ hu _ look
    rcases current.backward v.val v.isLt with bad | free | ⟨h0, bound, same⟩
    · omega
    · exact (taken free).elim
    · let k : Fin left.size := ⟨right[v.val]!.toNat, bound⟩
      refine ⟨k, ?_, ?_⟩
      · change (right[v.val]!.toNat : Int) ∈ s.2.2.toList
        rwa [Int.toNat_of_nonneg h0]
      · change left[k.val]! = (v.val : Int) at same
        rwa [getElem!_pos left k.val k.isLt] at same
  have assigned (e : Fin left.size × Fin right.size) (he : e ∈ other.edges) :
      ∃ k : Fin left.size, left[k] ≠ -1 ∧
        (visited e.1 → visited k ∧ left[k] = e.2.val) ∧
        (¬ visited e.1 → k = e.1) := by
    by_cases huv : visited e.1
    · obtain ⟨k, visit, same⟩ := mate e.1 e.2 huv (other.allowed e he)
      exact ⟨k, by rw [same]; omega, fun _ => ⟨visit, same⟩, fun hn => (hn huv).elim⟩
    · have occupied : left[e.1] ≠ -1 := by
        intro free
        apply huv
        refine starts _ (by omega) (by simpa using e.1.isLt) ?_
        change left[e.1.val]! = -1
        rwa [getElem!_pos left e.1.val e.1.isLt]
      exact ⟨e.1, occupied, fun hf => (huv hf).elim, fun _ => rfl⟩
  let pick (e : {e // e ∈ other.edges}) := Classical.choose (assigned e.val e.property)
  have output (e : {e // e ∈ other.edges}) : left[pick e] ≠ -1 ∧
      (visited e.val.1 → visited (pick e) ∧ left[pick e] = e.val.2.val) ∧
      (¬ visited e.val.1 → pick e = e.val.1) := Classical.choose_spec (assigned e.val e.property)
  have injective : Function.Injective pick := by
    intro a b eq
    apply Subtype.ext
    by_cases av : visited a.val.1 <;> by_cases bv : visited b.val.1
    · apply other.right_unique a a.property b b.property
      apply Fin.ext
      have same := congrArg (fun u : Fin left.size => left[u]) eq
      have lhs := ((output a).2.1 av).2
      have rhs := ((output b).2.1 bv).2
      change left[pick a] = left[pick b] at same
      omega
    · have reached := ((output a).2.1 av).1
      rw [eq, (output b).2.2 bv] at reached
      exact (bv reached).elim
    · have reached := ((output b).2.1 bv).1
      rw [← eq, (output a).2.2 av] at reached
      exact (av reached).elim
    · apply other.left_unique a a.property b b.property
      exact ((output a).2.2 av).symm.trans (eq.trans ((output b).2.2 bv))
  have subset : other.edges.attach.map pick ⊆ matchedLeftIndices left := by
    intro u hu
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hu
    exact (mem_matchedLeftIndices _ _).mpr (output e).1
  have unique : (other.edges.attach.map pick).Nodup :=
    (other.nodup.attach).map injective
  have result := unique.length_le_of_subset subset
  simpa [matchedLeftIndices_length] using result

theorem alternating_layers_no_path_maximum (rows : Array (Array Int)) (left right distance queue : Array Int)
    (t0 : Nat) (rowSize : rows.size = left.size) (validRows : ValidRowRights rows right)
    (matchingInput : InverseExcept (Adjacent rows) left right (-1)) (fuel : left.size < Cpp.fuel) :
    ⦃fun c => ⌜c = t0⌝⦄ Proofs.Cpp.Gen.cp.bipartite_matching_detail.alternating_layers rows left right distance queue
    ⦃⇓ out _ => ⌜out.1 = -1 → ∀ other : Matching
      (fun (u : Fin left.size) (v : Fin right.size) => Adjacent rows u v),
        other.edges.length ≤ matchedCount left⌝⦄ := by
  obtain ⟨out, c, run, certificate⟩ := run_of_triple
    (alternating_layers_certificate rows left right distance queue t0 rowSize validRows matchingInput fuel)
  exact triple_of_run out c run (fun stopped => certificate.maximum stopped matchingInput)

end Proofs.BipartiteMatching


open Std.Do Proofs.Cpp Proofs.Cpp.Gen

namespace Proofs.BipartiteMatching

def PhaseProgress (rows : Array (Array Int)) : Prop :=
  ∀ (l r d q edge p : Array Int) (tBfs tDfs tEnd : Nat) (bfs : BfsState) (out : PhaseState),
    InverseExcept (Adjacent rows) l r (-1) →
    (cp.bipartite_matching_detail.alternating_layers rows l r d q).run tBfs = some (bfs, tDfs) →
    bfs.1 ≠ -1 →
    (cp.bipartite_matching_detail.augment_phase rows bfs.1 l r bfs.2.1 edge p).run tDfs = some (out, tEnd) →
    matchedCount l < matchedCount out.1

private theorem matchedCount_le_size (left : Array Int) : matchedCount left ≤ left.size := by
  rw [← matchedLeftIndices_length]
  unfold matchedLeftIndices
  simpa using List.length_filter_le (fun (u : Fin left.size) => decide (left[u] ≠ -1)) (List.finRange left.size)

private theorem valid_row_rights (rows : Array (Array Int)) (right : Array Int)
    (bounds : RowBounds rows right.size) : ValidRowRights rows right := by
  intro u _ hu v edge
  obtain ⟨h0, hlt⟩ := bounds u.toNat hu v edge
  exact ⟨h0, by omega⟩

abbrev SolvedMatching := Array Int × Array Int

structure SolveResult (rows : Array (Array Int)) (left right : Array Int) (out : SolvedMatching) : Prop where
  leftSize : out.1.size = left.size
  rightSize : out.2.size = right.size
  matching : InverseExcept (Adjacent rows) out.1 out.2 (-1)
  maximum : ∀ other : Matching (fun (u : Fin out.1.size) (v : Fin out.2.size) => Adjacent rows u v),
    other.edges.length ≤ matchedCount out.1

theorem solve_spec_of_progress (rows : Array (Array Int)) (left right : Array Int) (t0 : Nat)
    (rowSize : rows.size = left.size) (bounds : RowBounds rows right.size)
    (inv : InverseExcept (Adjacent rows) left right (-1))
    (outerFuel : rows.size < Cpp.fuel) (innerFuel : 3 * EdgeCount rows + 1 < Cpp.fuel)
    (progress : PhaseProgress rows) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.bipartite_matching_detail.solve rows left right
    ⦃⇓ out _ => ⌜SolveResult rows left right out⌝⦄ := by
  have layers (l r d q : Array Int) (t : Nat) (hl : l.size = left.size) (hr : r.size = right.size)
      (hi : InverseExcept (Adjacent rows) l r (-1)) :
      ⦃fun c => ⌜c = t⌝⦄ cp.bipartite_matching_detail.alternating_layers rows l r d q
      ⦃⇓ out c => ⌜LayerCertificate rows l r out ∧
        (cp.bipartite_matching_detail.alternating_layers rows l r d q).run t = some (out, c)⌝⦄ := by
    obtain ⟨out, c, run, cert⟩ := run_of_triple (alternating_layers_certificate rows l r d q t
      (rowSize.trans hl.symm) (valid_row_rights rows r (by simpa [hr] using bounds)) hi (by omega))
    exact triple_of_run out c run ⟨cert, run⟩
  have phase (shortest : Int) (l r d edge p : Array Int) (t : Nat)
      (hl : l.size = left.size) (hr : r.size = right.size) (hd : d.size = l.size)
      (hi : InverseExcept (Adjacent rows) l r (-1)) :
      ⦃fun c => ⌜c = t⌝⦄ cp.bipartite_matching_detail.augment_phase rows shortest l r d edge p
      ⦃⇓ out c => ⌜PhaseArrays rows l r out ∧
        (cp.bipartite_matching_detail.augment_phase rows shortest l r d edge p).run t = some (out, c)⌝⦄ := by
    obtain ⟨out, c, run, shape, _⟩ := run_of_triple (augment_phase_spec rows shortest l r d edge p t
      (rowSize.trans hl.symm) hd (by simpa [hr] using bounds) hi outerFuel innerFuel)
    exact triple_of_run out c run ⟨shape, run⟩
  mvcgen [cp.bipartite_matching_detail.solve, layers, phase]
  case vc1.inv =>
    exact ⟨fun ⟨ret, l, r, _, _, _, _⟩ _ => ⌜ret = none ∧ l.size = left.size ∧ r.size = right.size ∧
          InverseExcept (Adjacent rows) l r (-1)⌝,
      fun ⟨ret, l, r, _, _, _, _⟩ _ => ⌜SolveResult rows left right (ret.getD (l, r))⌝,
      fun ⟨_, l, _, _, _, _, _⟩ => rows.size - matchedCount l⟩
  all_goals simp +zetaDelta [Cpp.size] at *
  case vc3.hl =>
    obtain ⟨_, hl, hr, honest⟩ := ‹_ = none ∧ _›
    exact hl
  case vc4.hr =>
    obtain ⟨_, hl, hr, honest⟩ := ‹_ = none ∧ _›
    exact hr
  case vc5.hi =>
    obtain ⟨_, hl, hr, honest⟩ := ‹_ = none ∧ _›
    exact honest
  case vc6.step.isFalse.post.success.isTrue =>
    obtain ⟨_, hl, hr, consistent⟩ := ‹_ = none ∧ _›
    obtain ⟨certificate, _⟩ := ‹LayerCertificate _ _ _ _ ∧ _›
    exact ⟨hl, hr, consistent, certificate.maximum ‹_ = -1› consistent⟩
  case vc7.hl =>
    obtain ⟨_, hl, hr, honest⟩ := ‹_ = none ∧ _›
    exact hl
  case vc8.hr =>
    obtain ⟨_, hl, hr, honest⟩ := ‹_ = none ∧ _›
    exact hr
  case vc9.hd => exact (show LayerCertificate _ _ _ _ ∧ _ from ‹LayerCertificate _ _ _ _ ∧ _›).1.1
  case vc10.hi =>
    obtain ⟨_, hl, hr, honest⟩ := ‹_ = none ∧ _›
    exact honest
  case vc11.step.isFalse.post.success.isFalse.post.success =>
    obtain ⟨_, hl, hr, consistent⟩ := ‹_ = none ∧ _›
    obtain ⟨certificate, bfsRun⟩ := ‹LayerCertificate _ _ _ _ ∧ _›
    obtain ⟨shape, phaseRun⟩ := ‹PhaseArrays _ _ _ _ ∧ _›
    have more := progress _ _ _ _ _ _ _ _ _ _ _ consistent bfsRun ‹_ ≠ -1› phaseRun
    have rowsBound (l : Array Int) (size : l.size = left.size) : matchedCount l ≤ rows.size := by
      rw [rowSize, ← size]
      exact matchedCount_le_size _
    have newBound := rowsBound _ (shape.leftSize.trans hl)
    have decrease (n i j : Nat) (larger : i < j) (limit : j ≤ n) : n - j < n - i := by omega
    exact ⟨⟨shape.leftSize.trans hl, shape.rightSize.trans hr, shape.matching⟩, decrease _ _ _ more newBound⟩
  case vc12.pre =>
    exact ⟨inv, (Nat.sub_le _ _).trans_lt outerFuel⟩
  case vc13.post.success.h_1 =>
    rename_i eq ticks result
    simpa [eq] using result
  case vc14.post.success.h_2 =>
    rename_i eq ticks result
    simpa [eq] using result

end Proofs.BipartiteMatching

open Proofs.Cpp

namespace Proofs.BipartiteMatching

/-- At a loop boundary the DFS retains at most one stack entry per left vertex. -/
theorem DfsStack.stack_size {rows : Array (Array Int)} {left right distance cursor path : Array Int}
    (stack : DfsStack rows left right distance cursor path) :
    path.size ≤ left.size := by
  let vertices := Cpp.range 0 (Cpp.size left)
  have subset : path.toList.reverse ⊆ vertices := by
    intro u hu
    obtain ⟨h0, hlt⟩ := stack.path.bounds u hu
    dsimp [vertices]
    rw [range_zero_size, List.mem_map]
    exact ⟨u.toNat, List.mem_range.mpr hlt, by omega⟩
  have unique := stack.levels.nodup
  have work := unique.length_le_of_subset subset
  simpa [vertices, range_zero_size] using work

end Proofs.BipartiteMatching

namespace Proofs.BipartiteMatching

end Proofs.BipartiteMatching


open Proofs.Cpp

namespace Proofs.BipartiteMatching

inductive LayerPath (rows : Array (Array Int)) (left right distance : Array Int) : Int → Nat → Prop where
  | start {u : Int} : 0 ≤ u → u.toNat < left.size → Cpp.get left u = -1 →
      Cpp.get distance u = 0 → LayerPath rows left right distance u 0
  | step {u v mate : Int} {level : Nat} : LayerPath rows left right distance u level →
      v ∈ (Cpp.get rows u).toList → Cpp.get right v = mate → 0 ≤ mate →
      Cpp.get distance mate = (level + 1 : Nat) → LayerPath rows left right distance mate (level + 1)

theorem LayerPath.relabel {rows : Array (Array Int)} {left right before after : Array Int} {u : Int} {n : Nat}
    (path : LayerPath rows left right before u n)
    (agrees : ∀ v k, 0 ≤ v → Cpp.get before v = (k : Nat) → Cpp.get after v = k) :
    LayerPath rows left right after u n := by
  induction path with
  | @start u h0 bound unmatched distance =>
    exact .start h0 bound unmatched (agrees u 0 h0 distance)
  | @step u v mate level path edge rightMate h0 label ih =>
    exact .step ih edge rightMate h0 (agrees mate (level + 1) h0 label)

theorem Cpp.mark_preserves_level (distance : Array Int) (u : Int) (bound : u.toNat < distance.size)
    (u0 : 0 ≤ u) (unseen : Cpp.get distance u = -1) (new : Int)
    (v : Int) (level : Nat) (v0 : 0 ≤ v) (known : Cpp.get distance v = level) :
    Cpp.get (Cpp.set distance u new) v = level := by
  change (Cpp.set distance u new)[v.toNat]! = _
  rw [getElemBang_set distance u new v.toNat bound]
  split
  · rename_i sameIndex
    have same : v = u := by omega
    rw [same, unseen] at known
    omega
  · exact known

structure LayerWitness (rows : Array (Array Int)) (left right : Array Int) (s : BfsState) : Prop where
  reached : ∀ u ∈ s.2.2.toList, ∃ k, LayerPath rows left right s.2.1 u k ∧ Cpp.get s.2.1 u = k
  exit : s.1 ≠ -1 → ∃ u v k, LayerPath rows left right s.2.1 u k ∧
    (k : Int) + 1 = s.1 ∧ v ∈ (Cpp.get rows u).toList ∧ Cpp.get right v = -1

theorem bfsScan_witness {rows : Array (Array Int)} {left right : Array Int} {u v : Int} {k : Nat} {s : BfsState}
    (witness : LayerWitness rows left right s)
    (path : LayerPath rows left right s.2.1 u k) (edge : v ∈ (Cpp.get rows u).toList)
    (mateBounds : Cpp.get right v = -1 ∨ 0 ≤ Cpp.get right v ∧ (Cpp.get right v).toNat < s.2.1.size) :
    LayerWitness rows left right (bfsScan right ((k : Int) + 1) s v) := by
  simp only [bfsScan]
  split
  · rename_i free
    exact ⟨witness.reached, fun _ => ⟨u, v, k, path, rfl, edge, free⟩⟩
  · rename_i taken
    split
    · rename_i add
      obtain ⟨m0, mb⟩ := mateBounds.resolve_left taken
      let mate := Cpp.get right v
      let after := Cpp.set s.2.1 mate ((k : Int) + 1)
      have same := Cpp.mark_preserves_level s.2.1 mate mb m0 add.2 ((k : Int) + 1)
      refine ⟨?_, fun bad => (bad add.1).elim⟩
      intro l member
      simp only [Array.toList_push, List.mem_append, List.mem_singleton] at member
      rcases member with old | rfl
      · obtain ⟨n, oldPath, oldLabel⟩ := witness.reached l old
        have l0 : 0 ≤ l := by
          cases oldPath <;> assumption
        exact ⟨n, oldPath.relabel same, same _ _ l0 oldLabel⟩
      · change ∃ n, LayerPath rows left right after mate n ∧ Cpp.get after mate = n
        have label : Cpp.get after mate = (k + 1 : Nat) := by
          change (Cpp.set s.2.1 mate ((k : Int) + 1))[mate.toNat]! = _
          rw [getElemBang_set _ _ _ _ mb, if_pos rfl]
          omega
        exact ⟨k + 1, (path.relabel same).step edge rfl m0 label, label⟩
    · exact witness

theorem bfsScan_conserves_labels {right : Array Int} (level v : Int) (s : BfsState)
    (bounds : Cpp.get right v = -1 ∨ 0 ≤ Cpp.get right v ∧ (Cpp.get right v).toNat < s.2.1.size) :
    ∀ u k, 0 ≤ u → Cpp.get s.2.1 u = (k : Nat) → Cpp.get (bfsScan right level s v).2.1 u = k := by
  simp only [bfsScan]
  split
  · exact fun _ _ _ h => h
  · rename_i taken
    split
    · rename_i add
      obtain ⟨m0, mb⟩ := bounds.resolve_left taken
      exact Cpp.mark_preserves_level s.2.1 _ mb m0 add.2 level
    · exact fun _ _ _ h => h

theorem bfsScan_row_witness {rows : Array (Array Int)} {left right : Array Int} {u : Int} {level : Nat}
    (row : List Int) (s : BfsState) (frontier : Frontier s.2.1 s.2.2)
    (witness : LayerWitness rows left right s) (path : LayerPath rows left right s.2.1 u level)
    (edges : ∀ v ∈ row, v ∈ (Cpp.get rows u).toList)
    (bounds : ∀ v ∈ row, Cpp.get right v = -1 ∨ 0 ≤ Cpp.get right v ∧
      (Cpp.get right v).toNat < s.2.1.size) :
    LayerWitness rows left right (row.foldl (bfsScan right ((level : Int) + 1)) s) := by
  induction row generalizing s with
  | nil => exact witness
  | cons v tail ih =>
    let mid := bfsScan right ((level : Int) + 1) s v
    have hv := bounds v (by simp)
    have step := bfsScan_step right ((level : Int) + 1) v s (by omega) frontier hv
    have pathMid := path.relabel (bfsScan_conserves_labels ((level : Int) + 1) v s hv)
    apply ih mid step.1 (bfsScan_witness witness path (edges v (by simp)) hv) pathMid
    · exact fun x hx => edges x (List.mem_cons_of_mem _ hx)
    · intro w hw
      rw [show mid.2.1.size = s.2.1.size from step.2.1]
      exact bounds w (List.mem_cons_of_mem _ hw)

theorem LayerFrame.witness_advance {rows : Array (Array Int)} {left right : Array Int} {i : Int} {s : BfsState}
    (frame : LayerFrame rows left right i s) (witness : LayerWitness rows left right s) (rowSize : rows.size = left.size)
    (validRows : ValidRowRights rows right) (matchingInput : InverseExcept (Adjacent rows) left right (-1))
    (pending : i.toNat < s.2.2.size) :
    let u := Cpp.get s.2.2 i
    let out := (Cpp.get rows u).toList.foldl (bfsScan right (Cpp.get s.2.1 u + 1)) s
    LayerWitness rows left right out := by
  intro u out
  have member : u ∈ s.2.2.toList := by
    dsimp [u, Cpp.get]
    rw [getElem!_pos s.2.2 i.toNat pending]
    exact Array.getElem_mem_toList pending
  obtain ⟨u0, ub⟩ := frame.frontier.inside u member
  have rowBound : u.toNat < rows.size := by simpa [rowSize, ← frame.size] using ub
  obtain ⟨k, path, label⟩ := witness.reached u member
  dsimp [out]
  rw [label]
  apply bfsScan_row_witness _ _ frame.frontier witness path (fun _ h => h)
  intro v hv
  obtain ⟨v0, vb⟩ := validRows u u0 rowBound v hv
  rcases matchingInput.backward v.toNat vb with bad | free | ⟨h0, bound, _⟩
  · omega
  · exact Or.inl free
  · exact Or.inr ⟨h0, by simpa [Cpp.get, frame.size] using bound⟩

theorem layerWitness_seed {rows : Array (Array Int)} {left right d q : Array Int}
    (roots : ∀ u, u ∈ q.toList ↔ 0 ≤ u ∧ u < left.size ∧ Cpp.get left u = -1)
    (levels : ∀ i, i < left.size → d[i]! = if left[i]! = -1 then 0 else -1) :
    LayerWitness rows left right (-1, d, q) := by
  refine ⟨?_, fun contra => (contra rfl).elim⟩
  intro u hu
  obtain ⟨h0, ub, free⟩ := (roots u).mp hu
  have index : u.toNat < left.size := by omega
  have zero : Cpp.get d u = 0 := by
    change d[u.toNat]! = 0
    change left[u.toNat]! = -1 at free
    rw [levels _ index, if_pos free]
  exact ⟨0, LayerPath.start h0 index free zero, zero⟩

theorem alternating_layers_witness (rows : Array (Array Int)) (left right distance queue : Array Int)
    (t0 : Nat) (rowSize : rows.size = left.size) (validRows : ValidRowRights rows right)
    (matchingInput : InverseExcept (Adjacent rows) left right (-1)) (fuel : left.size < Cpp.fuel) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.bipartite_matching_detail.alternating_layers rows left right distance queue
    ⦃⇓ out _ => ⌜LayerWitness rows left right out⌝⦄ := by
  have seed := seed_layers_ready left distance queue
  have index (i shortest : Int) (d q : Array Int) (h : LayerFrame rows left right i (shortest, d, q))
      (pending : i < Cpp.size q) : i.toNat < q.size := by
    have hi := h.nonneg
    simp only [Cpp.size] at pending
    omega
  have scan (row right : Array Int) (level shortest : Int) (d q : Array Int) (t : Nat) :=
    scan_layer_row_spec row right level (shortest, d, q) t
  mvcgen [cp.bipartite_matching_detail.alternating_layers, seed, scan]
  case vc1.inv =>
    exact ⟨fun ⟨d, q, s, i⟩ _ => ⌜LayerFrame rows left right i (s, d, q) ∧ LayerWitness rows left right (s, d, q)⌝,
      fun ⟨d, q, s, _⟩ _ => ⌜LayerWitness rows left right (s, d, q)⌝,
      fun ⟨_, _, _, i⟩ => left.size - i.toNat⟩
  all_goals simp +zetaDelta at *
  case vc2.step.isTrue =>
    exact (show LayerFrame rows left right _ _ ∧ LayerWitness rows left right _ from ‹_ ∧ _›).2
  case vc3.step.isFalse.isTrue =>
    exact (show LayerFrame rows left right _ _ ∧ LayerWitness rows left right _ from ‹_ ∧ _›).2
  case vc4.step.isFalse.isFalse.post.success =>
    rename_i seeds pending guard run
    rw [run.1]
    obtain ⟨frame, sound⟩ := ‹LayerFrame rows left right _ _ ∧ _›
    have cursor := index _ _ _ _ frame pending
    refine ⟨⟨?_, ?_⟩, frame.advance_decreases pending⟩
    · simpa [Array.foldl_toList] using frame.advance rowSize validRows matchingInput cursor
    · simpa [Array.foldl_toList] using frame.witness_advance sound rowSize validRows matchingInput cursor
  case vc5.post.success.pre =>
    obtain ⟨size, unique, roots, levels, _⟩ := ‹_ ∧ _ ∧ _ ∧ _ ∧ _›
    exact ⟨⟨LayerFrame.seed size unique (by simpa using roots) levels,
      layerWitness_seed (by simpa using roots) levels⟩, fuel⟩
  case vc6.post.success.post.success =>
    assumption

end Proofs.BipartiteMatching


namespace Proofs.BipartiteMatching

/-- A suffix of an augmenting path in the original layer graph. -/
inductive LayerSuffix {Vertex : Type} (edge : Vertex → Vertex → Prop) (exit : Vertex → Prop) :
    Vertex → Prop where
  | finish {u} : exit u → LayerSuffix edge exit u
  | next {u v} : edge u v → LayerSuffix edge exit v → LayerSuffix edge exit u

def PendingChild {Vertex : Type} (stack : List Vertex) (parent child : Vertex) : Prop :=
  ∃ visited tail, stack = visited ++ child :: parent :: tail

theorem top_has_no_pending_child {Vertex : Type} {stack : List Vertex} {u v : Vertex}
    (unique : (u :: stack).Nodup) (pending : PendingChild (u :: stack) u v) : False := by
  obtain ⟨visited, tail, eq⟩ := pending
  cases visited with
  | nil =>
    simp at eq
    rcases eq with ⟨rfl, rfl⟩
    exact (List.nodup_cons.mp unique).1 (by simp)
  | cons head more =>
    simp only [List.cons_append, List.cons.injEq] at eq
    rw [eq.2] at unique
    exact (List.nodup_cons.mp unique).1 (by simp)

theorem no_suffix_from_scanned_top {Vertex : Type} {edge : Vertex → Vertex → Prop} {exit dead : Vertex → Prop}
    {stack : List Vertex} {u : Vertex} (unique : (u :: stack).Nodup)
    (noExit : ¬ exit u)
    (scanned : ∀ v, edge u v → dead v ∨ PendingChild (u :: stack) u v)
    (deadEnd : ∀ v, dead v → ¬ LayerSuffix edge exit v) :
    ¬ LayerSuffix edge exit u := by
  intro suffix
  cases suffix with
  | finish terminal => exact noExit terminal
  | @next _ v e rest =>
    rcases scanned v e with h | active
    · exact deadEnd v h rest
    · exact top_has_no_pending_child unique active

theorem no_suffix_after_marking_top {Vertex : Type} {edge : Vertex → Vertex → Prop} {exit dead : Vertex → Prop}
    {stack : List Vertex} {u : Vertex} (unique : (u :: stack).Nodup)
    (noExit : ¬ exit u)
    (scanned : ∀ v, edge u v → dead v ∨ PendingChild (u :: stack) u v)
    (deadEnd : ∀ v, dead v → ¬ LayerSuffix edge exit v) :
    ∀ v, dead v ∨ v = u → ¬ LayerSuffix edge exit v := by
  rintro v (old | rfl)
  · exact deadEnd v old
  · exact no_suffix_from_scanned_top unique noExit scanned deadEnd

theorem PendingChild.push {Vertex : Type} {stack : List Vertex} {u parent child : Vertex}
    (pending : PendingChild stack parent child) : PendingChild (u :: stack) parent child := by
  obtain ⟨visited, tail, eq⟩ := pending
  exact ⟨u :: visited, tail, by rw [eq]; rfl⟩

theorem PendingChild.pop {Vertex : Type} {stack : List Vertex} {u parent child : Vertex}
    (pending : PendingChild (u :: stack) parent child) : child = u ∨ PendingChild stack parent child := by
  obtain ⟨visited, tail, eq⟩ := pending
  cases visited with
  | nil => exact Or.inl (List.cons.inj eq).1.symm
  | cons head rest => exact Or.inr ⟨rest, tail, (List.cons.inj eq).2⟩

/-- Previously inspected arcs lead to dead vertices or the one child currently on the stack. -/
structure DfsCertificate {Vertex : Type} (edge inspected : Vertex → Vertex → Prop)
    (exit inspectedExit dead : Vertex → Prop) (stack : List Vertex) : Prop where
  dead_end : ∀ u, dead u → ¬ LayerSuffix edge exit u
  examined_exit : ∀ u, inspectedExit u → exit u → dead u
  examined_child : ∀ u v, inspected u v → edge u v → dead u ∨ dead v ∨ PendingChild stack u v

theorem DfsCertificate.exhausted {Vertex : Type} {edge inspected : Vertex → Vertex → Prop}
    {exit inspectedExit dead : Vertex → Prop} {u : Vertex} {stack : List Vertex}
    (certificate : DfsCertificate edge inspected exit inspectedExit dead (u :: stack))
    (unique : (u :: stack).Nodup) (live : ¬ dead u) (allExit : exit u → inspectedExit u)
    (allChildren : ∀ v, edge u v → inspected u v) :
    DfsCertificate edge inspected exit inspectedExit (fun v => dead v ∨ v = u) stack := by
  have noExit (terminal : exit u) : False :=
    live (certificate.examined_exit u (allExit terminal) terminal)
  have scanned (v : Vertex) (arc : edge u v) : dead v ∨ PendingChild (u :: stack) u v :=
    (certificate.examined_child u v (allChildren v arc) arc).resolve_left live
  refine ⟨no_suffix_after_marking_top unique noExit scanned certificate.dead_end, ?_, ?_⟩
  · exact fun v inspected allowed => Or.inl (certificate.examined_exit v inspected allowed)
  · intro a b read allowed
    rcases certificate.examined_child a b read allowed with done | done | pending
    · exact Or.inl (Or.inl done)
    · exact Or.inr (Or.inl (Or.inl done))
    · rcases pending.pop with child | rest
      · exact Or.inr (Or.inl (Or.inr child))
      · exact Or.inr (Or.inr rest)

end Proofs.BipartiteMatching


open Proofs.Cpp

namespace Proofs.BipartiteMatching

def LayerLink (rows : Array (Array Int)) (right distance : Array Int) (shortest u mate : Int) : Prop :=
  0 ≤ u ∧ 0 ≤ Cpp.get distance u ∧
  ∃ v ∈ (Cpp.get rows u).toList, Cpp.get right v = mate ∧ 0 ≤ mate ∧
    Cpp.get distance mate = Cpp.get distance u + 1 ∧ Cpp.get distance mate < shortest

def LayerExit (rows : Array (Array Int)) (right distance : Array Int) (shortest u : Int) : Prop :=
  0 ≤ u ∧ 0 ≤ Cpp.get distance u ∧ Cpp.get distance u + 1 = shortest ∧
    ∃ v ∈ (Cpp.get rows u).toList, Cpp.get right v = -1

theorem LayerPath.label {rows : Array (Array Int)} {left right distance : Array Int} {u : Int} {n : Nat}
    (path : LayerPath rows left right distance u n) : Cpp.get distance u = n := by
  cases path with
  | start _ _ _ level => exact level
  | @step u v mate level earlier edge partner nonnegative label => exact label

theorem LayerPath.nonnegative_vertex {rows : Array (Array Int)} {left right distance : Array Int} {u : Int} {n : Nat}
    (path : LayerPath rows left right distance u n) : 0 ≤ u := by
  cases path <;> assumption

theorem LayerPath.suffix_from_root {rows : Array (Array Int)} {left right distance : Array Int}
    {u : Int} {n : Nat} (path : LayerPath rows left right distance u n) (shortest : Int)
    (upper : (n : Int) < shortest)
    (suffix : LayerSuffix (LayerLink rows right distance shortest) (LayerExit rows right distance shortest) u) :
    ∃ root, 0 ≤ root ∧ root.toNat < left.size ∧ Cpp.get left root = -1 ∧ Cpp.get distance root = 0 ∧
      LayerSuffix (LayerLink rows right distance shortest) (LayerExit rows right distance shortest) root := by
  induction path with
  | @start u nonnegative inBounds free level => exact ⟨u, nonnegative, inBounds, free, level, suffix⟩
  | @step prev v mate level path edge rightMate h0 label ih =>
    have before := path.label
    have inc : Cpp.get distance mate = Cpp.get distance prev + 1 := by rw [label, before]; omega
    have bound : Cpp.get distance mate < shortest := by rwa [label]
    apply ih (by omega)
    exact .next ⟨path.nonnegative_vertex, by rw [before]; omega, v, edge, rightMate, h0, inc, bound⟩ suffix

theorem LayerWitness.live_root {rows : Array (Array Int)} {left right : Array Int} {s : BfsState}
    (witness : LayerWitness rows left right s) (found : s.1 ≠ -1) :
    ∃ root, 0 ≤ root ∧ root.toNat < left.size ∧ Cpp.get left root = -1 ∧ Cpp.get s.2.1 root = 0 ∧
      LayerSuffix (LayerLink rows right s.2.1 s.1) (LayerExit rows right s.2.1 s.1) root := by
  obtain ⟨u, v, k, path, len, edge, free⟩ := witness.exit found
  have terminal : LayerExit rows right s.2.1 s.1 u :=
    ⟨path.nonnegative_vertex, by rw [path.label]; omega, path.label ▸ len, v, edge, free⟩
  exact path.suffix_from_root _ (by omega) (.finish terminal)

end Proofs.BipartiteMatching


open Proofs.Cpp

namespace Proofs.BipartiteMatching

theorem cursor_extended_prefix (cursor : Array Int) (u x : Int) (j : Nat)
    (u0 : 0 ≤ u) (x0 : 0 ≤ x) (uBound : u.toNat < cursor.size)
    (prior : 0 ≤ Cpp.get cursor u) :
    j < (Cpp.get (Cpp.set cursor u (Cpp.get cursor u + 1)) x).toNat ↔
      j < (Cpp.get cursor x).toNat ∨ (x = u ∧ j = (Cpp.get cursor u).toNat) := by
  have lookup : Cpp.get (Cpp.set cursor u (Cpp.get cursor u + 1)) x =
      if x.toNat = u.toNat then Cpp.get cursor u + 1 else Cpp.get cursor x :=
    getElemBang_set cursor u (Cpp.get cursor u + 1) x.toNat uBound
  rw [lookup]
  by_cases same : x = u
  · subst x
    simp only [ite_true, and_true, true_and, if_pos rfl]
    omega
  · have distinct : x.toNat ≠ u.toNat := by omega
    simp [if_neg distinct, same]

theorem vertex_cleared (distance : Array Int) (u x : Int)
    (u0 : 0 ≤ u) (x0 : 0 ≤ x) (uBound : u.toNat < distance.size) :
    Cpp.get (Cpp.set distance u (-1)) x = -1 ↔ Cpp.get distance x = -1 ∨ x = u := by
  have lookup : Cpp.get (Cpp.set distance u (-1)) x =
      if x.toNat = u.toNat then -1 else Cpp.get distance x :=
    getElemBang_set distance u (-1) x.toNat uBound
  rw [lookup]
  by_cases same : x = u
  · simp [same]
  · have distinct : x.toNat ≠ u.toNat := by omega
    simp [if_neg distinct, same]

/-- Clearing an exhausted vertex leaves all surviving distance labels equal to their original values. -/
theorem levels_only_cleared (old current : Array Int) (u : Int)
    (u0 : 0 ≤ u) (uBound : u.toNat < current.size)
    (preserved : ∀ x, 0 ≤ x → Cpp.get current x = -1 ∨ Cpp.get current x = Cpp.get old x) :
    ∀ x, 0 ≤ x → Cpp.get (Cpp.set current u (-1)) x = -1 ∨
      Cpp.get (Cpp.set current u (-1)) x = Cpp.get old x := by
  intro x x0
  by_cases same : x = u
  · exact Or.inl ((vertex_cleared _ _ _ u0 x0 uBound).mpr (Or.inr same))
  · have distinct : x.toNat ≠ u.toNat := by omega
    change (Cpp.set current u (-1))[x.toNat]! = -1 ∨
      (Cpp.set current u (-1))[x.toNat]! = Cpp.get old x
    rw [getElemBang_set current u (-1) x.toNat uBound, if_neg distinct]
    exact preserved x x0

end Proofs.BipartiteMatching


open Proofs.Cpp

namespace Proofs.BipartiteMatching

def SeenRight (rows : Array (Array Int)) (cursor : Array Int) (u v : Int) : Prop :=
  ∃ i : Nat, i < (Cpp.get rows u).size ∧ i < (Cpp.get cursor u).toNat ∧
    Cpp.get (Cpp.get rows u) (i : Int) = v

theorem SeenRight.of_full_row {rows : Array (Array Int)} {cursor : Array Int} {u v : Int}
    (finished : Cpp.get cursor u = Cpp.size (Cpp.get rows u))
    (edge : v ∈ (Cpp.get rows u).toList) :
    SeenRight rows cursor u v := by
  obtain ⟨i, hi, lookup⟩ := List.getElem_of_mem edge
  have bound : i < (Cpp.get rows u).size := by simpa using hi
  refine ⟨i, bound, ?_, ?_⟩
  · simpa [finished, Cpp.size] using bound
  · change (Cpp.get rows u)[i]! = v
    rw [getElem!_pos _ i bound]
    simpa using lookup

theorem SeenRight.after_increment {rows : Array (Array Int)} {cursor : Array Int} (u x v : Int)
    (u0 : 0 ≤ u) (x0 : 0 ≤ x) (uBound : u.toNat < cursor.size)
    (prior : 0 ≤ Cpp.get cursor u) (pending : (Cpp.get cursor u).toNat < (Cpp.get rows u).size) :
    SeenRight rows (Cpp.set cursor u (Cpp.get cursor u + 1)) x v ↔
      SeenRight rows cursor x v ∨ (x = u ∧ Cpp.get (Cpp.get rows u) (Cpp.get cursor u) = v) := by
  constructor
  · rintro ⟨i, bound, copied, value⟩
    rcases (cursor_extended_prefix cursor u x i u0 x0 uBound prior).mp copied with old | ⟨rfl, rfl⟩
    · exact Or.inl ⟨i, bound, old, value⟩
    · exact Or.inr ⟨rfl, by simpa [Int.toNat_of_nonneg prior] using value⟩
  · rintro (⟨i, bound, old, value⟩ | ⟨same, next⟩)
    · exact ⟨i, bound, (cursor_extended_prefix cursor u x i u0 x0 uBound prior).mpr (Or.inl old), value⟩
    · subst x
      refine ⟨_, pending, (cursor_extended_prefix cursor u u _ u0 u0 uBound prior).mpr (Or.inr ⟨rfl, rfl⟩), ?_⟩
      simpa only [Int.toNat_of_nonneg prior] using next

def SeenLink (rows : Array (Array Int)) (right cursor : Array Int) (u mate : Int) : Prop :=
  ∃ v, SeenRight rows cursor u v ∧ Cpp.get right v = mate

def SeenExit (rows : Array (Array Int)) (right cursor : Array Int) (u : Int) : Prop :=
  ∃ v, SeenRight rows cursor u v ∧ Cpp.get right v = -1

end Proofs.BipartiteMatching


open Proofs.Cpp

namespace Proofs.BipartiteMatching

def DeadVertex (distance : Array Int) (u : Int) : Prop := 0 ≤ u ∧ Cpp.get distance u = -1

abbrev LayerSearchCertificate (rows : Array (Array Int)) (right base distance cursor : Array Int)
    (shortest : Int) (stack : List Int) :=
  DfsCertificate (LayerLink rows right base shortest) (SeenLink rows right cursor)
    (LayerExit rows right base shortest) (SeenExit rows right cursor) (DeadVertex distance) stack

theorem dead_at_seed (rows : Array (Array Int)) (right distance : Array Int) (shortest : Int) (u : Int)
    (dead : DeadVertex distance u) :
    ¬ LayerSuffix (LayerLink rows right distance shortest) (LayerExit rows right distance shortest) u := by
  intro suffix
  cases suffix with
  | finish terminal => unfold LayerExit at terminal; rw [dead.2] at terminal; exact (by omega : ¬ 0 ≤ (-1 : Int)) terminal.2.1
  | next arc _ => unfold LayerLink at arc; rw [dead.2] at arc; exact (by omega : ¬ 0 ≤ (-1 : Int)) arc.2.1

theorem LayerSearchCertificate.exhausted {rows : Array (Array Int)} {right base distance cursor : Array Int}
    {shortest u : Int} {rest : List Int} (certificate : LayerSearchCertificate rows right base distance cursor shortest (u :: rest))
    (unique : (u :: rest).Nodup) (h0 : 0 ≤ u) (bound : u.toNat < distance.size)
    (live : Cpp.get distance u ≠ -1)
    (finished : Cpp.get cursor u = Cpp.size (Cpp.get rows u)) :
    LayerSearchCertificate rows right base (Cpp.set distance u (-1)) cursor shortest rest := by
  have expands : DeadVertex (Cpp.set distance u (-1)) = (fun v => DeadVertex distance v ∨ v = u) := by
    funext v
    apply propext
    constructor
    · rintro ⟨v0, dead⟩
      rcases (vertex_cleared _ _ _ h0 v0 bound).mp dead with old | new
      · exact Or.inl ⟨v0, old⟩
      · exact Or.inr new
    · rintro (⟨v0, old⟩ | rfl)
      · exact ⟨v0, (vertex_cleared _ _ _ h0 v0 bound).mpr (Or.inl old)⟩
      · exact ⟨h0, (vertex_cleared _ _ _ h0 h0 bound).mpr (Or.inr rfl)⟩
  unfold LayerSearchCertificate
  rw [expands]
  apply DfsCertificate.exhausted certificate unique (fun h => live h.2)
  · intro terminal
    obtain ⟨_, _, _, v, edge, free⟩ := terminal
    exact ⟨v, SeenRight.of_full_row finished edge, free⟩
  · intro mate link
    obtain ⟨_, _, v, edge, related, _, _, _⟩ := link
    exact ⟨v, SeenRight.of_full_row finished edge, related⟩

private theorem get_zero_replicate (n x : Int) : Cpp.get (Cpp.replicate n (0 : Int)) x = 0 := by
  change (Array.replicate n.toNat (0 : Int))[x.toNat]! = 0
  by_cases inside : x.toNat < (Array.replicate n.toNat (0 : Int)).size
  · rw [getElem!_pos (Array.replicate n.toNat (0 : Int)) x.toNat inside]
    simp
  · rw [getElem!_neg (Array.replicate n.toNat (0 : Int)) x.toNat inside]
    rfl

theorem layerSearch_seed (rows : Array (Array Int)) (right distance : Array Int)
    (shortest : Int) (stack : List Int) :
    LayerSearchCertificate rows right distance distance (Cpp.replicate (Cpp.size rows) 0) shortest stack := by
  have noneSeen (u v : Int) : ¬ SeenRight rows (Cpp.replicate (Cpp.size rows) 0) u v := by
    rintro ⟨i, _, impossible, _⟩
    rw [get_zero_replicate] at impossible
    omega
  exact ⟨dead_at_seed rows right distance shortest,
    fun u ⟨v, seen, _⟩ => (noneSeen u v seen).elim,
    fun u mate ⟨v, seen, _⟩ => (noneSeen u v seen).elim⟩

theorem LayerSearchCertificate.scanned {rows : Array (Array Int)} {right base distance cursor : Array Int}
    {shortest top : Int} {before after : List Int}
    (certificate : LayerSearchCertificate rows right base distance cursor shortest before)
    (top0 : 0 ≤ top) (topBound : top.toNat < cursor.size) (prior : 0 ≤ Cpp.get cursor top)
    (pending : (Cpp.get cursor top).toNat < (Cpp.get rows top).size)
    (carry : ∀ u v, PendingChild before u v → PendingChild after u v)
    (nextExit : Cpp.get right (Cpp.get (Cpp.get rows top) (Cpp.get cursor top)) = -1 →
      LayerExit rows right base shortest top → DeadVertex distance top)
    (nextChild : ∀ mate, Cpp.get right (Cpp.get (Cpp.get rows top) (Cpp.get cursor top)) = mate →
      LayerLink rows right base shortest top mate → DeadVertex distance mate ∨ PendingChild after top mate) :
    LayerSearchCertificate rows right base distance (Cpp.set cursor top (Cpp.get cursor top + 1)) shortest after := by
  refine ⟨certificate.dead_end, ?_, ?_⟩
  · intro u ⟨v, seen, free⟩ terminal
    rcases (SeenRight.after_increment top u v top0 terminal.1 topBound prior pending).mp seen with old | ⟨rfl, rfl⟩
    · exact certificate.examined_exit _ ⟨v, old, free⟩ terminal
    · exact nextExit free terminal
  · intro u mate ⟨v, seen, matchingRight⟩ edge
    rcases (SeenRight.after_increment top u v top0 edge.1 topBound prior pending).mp seen with old | ⟨rfl, rfl⟩
    · rcases certificate.examined_child u mate ⟨v, old, matchingRight⟩ edge with done | gone | child
      · exact Or.inl done
      · exact Or.inr (Or.inl gone)
      · exact Or.inr (Or.inr (carry _ _ child))
    · exact Or.inr (nextChild _ matchingRight edge)

end Proofs.BipartiteMatching


open Proofs.Cpp

namespace Proofs.BipartiteMatching

structure FailureSearch (rows : Array (Array Int)) (right base distance cursor path : Array Int)
    (start shortest : Int) : Prop where
  certificate : LayerSearchCertificate rows right base distance cursor shortest path.toList.reverse
  labels : ∀ v, 0 ≤ v → Cpp.get distance v = -1 ∨ Cpp.get distance v = Cpp.get base v
  active : ∀ v ∈ path.toList.reverse, 0 ≤ Cpp.get distance v
  trackedRoot : start ∈ path.toList.reverse ∨ DeadVertex distance start

theorem FailureSearch.exhausted {rows : Array (Array Int)} {left right base distance cursor path : Array Int}
    {start shortest : Int} (checked : FailureSearch rows right base distance cursor path start shortest)
    (stack : DfsStack rows left right distance cursor path) (nonempty : 0 < path.size)
    (done : Cpp.get cursor (Cpp.back path) = Cpp.size (Cpp.get rows (Cpp.back path))) :
    FailureSearch rows right base (Cpp.set distance (Cpp.back path) (-1)) cursor path.pop start shortest := by
  have split := reverse_pop path nonempty
  let top := Cpp.back path
  have topIn : top ∈ path.toList.reverse := by rw [split]; simp [top]
  obtain ⟨top0, idx⟩ := stack.path.bounds top topIn
  have bound : top.toNat < distance.size := by simpa [stack.size] using idx
  have unique := stack.levels.nodup
  rw [split] at unique
  have cert := checked.certificate
  change LayerSearchCertificate rows right base distance cursor shortest path.toList.reverse at cert
  rw [split] at cert
  have live := checked.active _ topIn
  have liveNotDead : Cpp.get distance top ≠ -1 := ne_of_gt (lt_of_lt_of_le (by decide : (-1 : Int) < 0) live)
  refine ⟨cert.exhausted unique top0 bound liveNotDead done,
    levels_only_cleared base distance top top0 bound checked.labels, ?_, ?_⟩
  · intro u still
    have uIn : u ∈ path.toList.reverse := by rw [split]; exact List.mem_cons_of_mem _ still
    have u0 := (stack.path.bounds u uIn).1
    have diff : u ≠ top := by
      intro same
      rw [same] at still
      exact (List.nodup_cons.mp unique).1 still
    have distinct : u.toNat ≠ top.toNat := by omega
    change 0 ≤ (Cpp.set distance top (-1))[u.toNat]!
    rw [getElemBang_set distance top (-1) u.toNat bound, if_neg distinct]
    exact checked.active u uIn
  · have tracks := checked.trackedRoot
    rw [split, List.mem_cons] at tracks
    rcases tracks with (rfl | inStack) | ⟨h0, dead⟩
    · exact Or.inr ⟨top0, (vertex_cleared distance _ _ top0 top0 bound).mpr (Or.inr rfl)⟩
    · exact Or.inl inStack
    · exact Or.inr ⟨h0, (vertex_cleared distance top start top0 h0 bound).mpr (Or.inl dead)⟩

theorem FailureSearch.no_suffix {rows : Array (Array Int)} {right base distance cursor path : Array Int}
    {start shortest : Int} (checked : FailureSearch rows right base distance cursor path start shortest)
    (empty : path = (([] : List Int).toArray)) :
    DeadVertex distance start ∧
      ¬ LayerSuffix (LayerLink rows right base shortest) (LayerExit rows right base shortest) start := by
  have dead := checked.trackedRoot.resolve_left (by simp [empty])
  exact ⟨dead, checked.certificate.dead_end _ dead⟩

theorem FailureSearch.skip_edge {rows : Array (Array Int)} {right base distance cursor path : Array Int}
    {start shortest : Int}
    (checked : FailureSearch rows right base distance cursor path start shortest)
    (top : Int) (top0 : 0 ≤ top) (member : top ∈ path.toList.reverse) (topBound : top.toNat < cursor.size)
    (prior : 0 ≤ Cpp.get cursor top) (pending : (Cpp.get cursor top).toNat < (Cpp.get rows top).size)
    (noSuccess : let mate := Cpp.get right (Cpp.get (Cpp.get rows top) (Cpp.get cursor top))
      ¬ (mate = -1 ∧ Cpp.get distance top + 1 = shortest))
    (noPush : let mate := Cpp.get right (Cpp.get (Cpp.get rows top) (Cpp.get cursor top))
      ¬ (mate ≠ -1 ∧ Cpp.get distance top + 1 < shortest ∧
        Cpp.get distance mate = Cpp.get distance top + 1)) :
    FailureSearch rows right base distance (Cpp.set cursor top (Cpp.get cursor top + 1)) path start shortest := by
  have live := checked.active top member
  have topLabel := (checked.labels top top0).resolve_left (by omega)
  refine ⟨checked.certificate.scanned top0 topBound prior pending (fun _ _ h => h) ?_ ?_,
    checked.labels, checked.active, checked.trackedRoot⟩
  · intro free terminal
    have finish := terminal.2.2.1
    exact (noSuccess ⟨free, by rw [topLabel]; exact finish⟩).elim
  · intro mate lookup legal
    obtain ⟨_, _, _, _, _, mate0, follows, beforeEnd⟩ := legal
    rcases checked.labels mate mate0 with dead | otherwise
    · exact Or.inl ⟨mate0, dead⟩
    · have cannot : mate ≠ -1 := by omega
      have eq : Cpp.get distance mate = Cpp.get distance top + 1 := by rw [otherwise, follows, topLabel]
      have early : Cpp.get distance top + 1 < shortest := by rwa [topLabel, ← follows]
      exact (noPush ⟨lookup.symm ▸ cannot, early, lookup.symm ▸ eq⟩).elim

theorem FailureSearch.push_edge {rows : Array (Array Int)} {right base distance cursor path : Array Int}
    {start shortest : Int}
    (checked : FailureSearch rows right base distance cursor path start shortest)
    (nonempty : 0 < path.size)
    (top0 : 0 ≤ Cpp.back path) (topBound : (Cpp.back path).toNat < cursor.size)
    (prior : 0 ≤ Cpp.get cursor (Cpp.back path))
    (pending : (Cpp.get cursor (Cpp.back path)).toNat < (Cpp.get rows (Cpp.back path)).size)
    (mate0 : 0 ≤ Cpp.get right (Cpp.get (Cpp.get rows (Cpp.back path)) (Cpp.get cursor (Cpp.back path))))
    (increment : let top := Cpp.back path
      let mate := Cpp.get right (Cpp.get (Cpp.get rows top) (Cpp.get cursor top))
      Cpp.get distance mate = Cpp.get distance top + 1) :
    let top := Cpp.back path
    let mate := Cpp.get right (Cpp.get (Cpp.get rows top) (Cpp.get cursor top))
    FailureSearch rows right base distance (Cpp.set cursor top (Cpp.get cursor top + 1))
      (path.push mate) start shortest := by
  intro top mate
  have add : (path.push mate).toList.reverse = mate :: path.toList.reverse := by simp
  have wasTop : top ∈ path.toList.reverse := by rw [reverse_pop path nonempty]; simp [top]
  have mateLive : 0 ≤ Cpp.get distance mate := by
    have positive := checked.active top wasTop
    change Cpp.get distance mate = Cpp.get distance top + 1 at increment
    omega
  refine ⟨?_, checked.labels, ?_, ?_⟩
  · rw [add]
    apply checked.certificate.scanned top0 topBound prior pending (fun _ _ h => h.push)
    · intro free terminal
      change mate = -1 at free
      change 0 ≤ mate at mate0
      omega
    · intro other same _
      change mate = other at same
      subst other
      exact Or.inr ⟨[], path.pop.toList.reverse, by simp [reverse_pop path nonempty, top]⟩
  · intro u member
    rw [add, List.mem_cons] at member
    rcases member with rfl | earlier
    · exact mateLive
    · exact checked.active u earlier
  · rw [add]
    exact checked.trackedRoot.imp_left (List.mem_cons_of_mem mate)

end Proofs.BipartiteMatching


open Std.Do Proofs.Cpp Proofs.Cpp.Gen

namespace Proofs.BipartiteMatching

theorem DfsStack.scan_bounds {rows : Array (Array Int)} {left right d c p : Array Int}
    (stack : DfsStack rows left right d c p) (nonempty : 0 < p.size)
    (rowSize : rows.size = left.size) (notDone : Cpp.get c (Cpp.back p) ≠ Cpp.size (Cpp.get rows (Cpp.back p))) :
    let u := Cpp.back p
    0 ≤ u ∧ u.toNat < c.size ∧ 0 ≤ Cpp.get c u ∧ (Cpp.get c u).toNat < (Cpp.get rows u).size := by
  intro u
  have member : u ∈ p.toList.reverse := by rw [reverse_pop p nonempty]; simp [u]
  obtain ⟨u0, ub⟩ := stack.path.bounds u member
  have inRows : u.toNat < rows.size := by simpa [rowSize] using ub
  obtain ⟨cur0, upto⟩ := stack.cursor.2 u.toNat inRows
  change 0 ≤ Cpp.get c u at cur0
  change Cpp.get c u ≤ ((Cpp.get rows u).size : Int) at upto
  change Cpp.get c u ≠ Cpp.size (Cpp.get rows u) at notDone
  simp only [Cpp.size] at notDone
  exact ⟨u0, by simpa [stack.cursor.1, rowSize] using ub, cur0, by omega⟩

theorem FailureSearch.root {rows : Array (Array Int)} {right base d c : Array Int}
    {start shortest : Int} (shared : LayerSearchCertificate rows right base d c shortest [])
    (labels : ∀ u, 0 ≤ u → Cpp.get d u = -1 ∨ Cpp.get d u = Cpp.get base u)
    (startLevel : Cpp.get d start = 0) :
    FailureSearch rows right base d c ([start].toArray) start shortest := by
  constructor
  · refine ⟨shared.dead_end, shared.examined_exit, ?_⟩
    intro u v read edge
    rcases shared.examined_child u v read edge with old | child | p
    · exact Or.inl old
    · exact Or.inr (Or.inl child)
    · obtain ⟨pre, tail, cannot⟩ := p
      have h := congrArg List.length cannot
      simp at h
  · exact labels
  · intro v h
    have e : v = start := by simpa using h
    simp [e, startLevel]
  · simp

def FailurePost (rows : Array (Array Int)) (right base : Array Int)
    (start shortest : Int) (out : AugmentOutput) : Prop :=
  out.1 = false →
    FailureSearch rows right base out.2.2.2.1 out.2.2.2.2.1 out.2.2.2.2.2 start shortest ∧
    out.2.2.2.2.2 = (([] : List Int).toArray)

private theorem back_mem_reverse (p : Array Int) (nonempty : 0 < p.size) :
    Cpp.back p ∈ p.toList.reverse := by rw [reverse_pop p nonempty]; simp

private theorem budget_push_decreases (rows : Array (Array Int)) (p : Array Int) (v : Int)
    {before after : Array Int} (scan : Unscanned rows after + 1 = Unscanned rows before) :
    AugmentBudget rows after (p.push v) < AugmentBudget rows before p := by
  have hs := budget_scan_push rows v (path := p) scan
  omega

private theorem budget_scan_decreases (rows : Array (Array Int)) (p : Array Int)
    {before after : Array Int} (scan : Unscanned rows after + 1 = Unscanned rows before) :
    AugmentBudget rows after p < AugmentBudget rows before p := by
  have hs := budget_scan_stay rows (path := p) scan
  omega

theorem augment_failure_spec (rows : Array (Array Int)) (left right base distance cursor path : Array Int)
    (start shortest : Int) (t0 : Nat) (rowSize : rows.size = left.size) (distSize : distance.size = left.size)
    (bounds : RowBounds rows right.size) (initial : ValidCursor rows cursor)
    (matchingInput : InverseExcept (Adjacent rows) left right (-1))
    (startValid : 0 ≤ start ∧ start.toNat < left.size) (startFree : Cpp.get left start = -1)
    (startLevel : Cpp.get distance start = 0)
    (enough : 3 * Unscanned rows cursor + 1 < Cpp.fuel)
    (shared : LayerSearchCertificate rows right base distance cursor shortest [])
    (labels : ∀ u, 0 ≤ u → Cpp.get distance u = -1 ∨ Cpp.get distance u = Cpp.get base u) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.bipartite_matching_detail.augment start shortest rows left right distance cursor path
    ⦃⇓ out _ => ⌜FailurePost rows right base start shortest out⌝⦄ := by
  mvcgen [cp.bipartite_matching_detail.augment, flip_path_spec]
  case vc1.inv =>
    exact ⟨fun ⟨ret, ll, rr, d, c, stack⟩ _ => ⌜ret = none ∧ ll = left ∧ rr = right ∧
      DfsStack rows left right d c stack ∧ FailureSearch rows right base d c stack start shortest⌝,
      fun ⟨ret, ll, rr, d, c, stack⟩ _ => ⌜FailurePost rows right base start shortest
        (ret.getD (false, ll, rr, d, c, stack))⌝,
      fun ⟨_, _, _, _, c, stack⟩ => AugmentBudget rows c stack⟩
  all_goals simp +zetaDelta at *
  case vc2.step.isTrue =>
    obtain ⟨_, _, _, _, hs⟩ := ‹_ = none ∧ _›
    exact fun _ => ⟨hs, ‹_ = (([] : List Int).toArray)›⟩
  case vc3.step.isFalse.isTrue =>
    obtain ⟨_, hl, hr, st, hs⟩ := ‹_ = none ∧ _›
    have pos := Array.size_pos_iff.mpr ‹_ ≠ (([] : List Int).toArray)›
    exact ⟨⟨hl, hr, st.pop pos, hs.exhausted st pos ‹_ = Cpp.size _›⟩,
      (st.pop_budget pos) ▸ Nat.lt_succ_self _⟩
  case vc4.step.isFalse.isFalse.isTrue.post.success =>
    simp [FailurePost]
  case vc5.step.isFalse.isFalse.isFalse.isTrue =>
    rename_i notTerminal guard
    obtain ⟨_, hl, hr, st, hs⟩ := ‹_ = none ∧ _›
    have pos := Array.size_pos_iff.mpr ‹_ ≠ (([] : List Int).toArray)›
    obtain ⟨ok, step⟩ := st.scan pos rowSize ‹_ ≠ Cpp.size _›
    obtain ⟨v0, vb, ve⟩ := st.read pos rowSize bounds ‹_ ≠ Cpp.size _›
    obtain ⟨u0, ub, cur0, edgeBound⟩ := st.scan_bounds pos rowSize ‹_ ≠ Cpp.size _›
    rw [hr] at guard ⊢
    have matched := guard.1.1
    have target0 := (matchingInput.backward _ vb).resolve_left (by omega)
    have mate0 := (target0.resolve_left matched).1
    refine ⟨⟨hl, rfl, ?_, hs.push_edge pos u0 ub cur0 edgeBound mate0 guard.2⟩, ?_⟩
    · exact st.push pos ok matchingInput _ v0 vb matched ve (by rw [guard.2]; exact Int.lt_add_one_of_le (le_refl _))
    · exact budget_push_decreases rows _ _ step
  case vc6.step.isFalse.isFalse.isFalse.isFalse =>
    rename_i notTerminal notChild
    obtain ⟨_, hl, hr, st, hs⟩ := ‹_ = none ∧ _›
    have pos := Array.size_pos_iff.mpr ‹_ ≠ (([] : List Int).toArray)›
    obtain ⟨ok, step⟩ := st.scan pos rowSize ‹_ ≠ Cpp.size _›
    obtain ⟨u0, ub, cur0, edgeBound⟩ := st.scan_bounds pos rowSize ‹_ ≠ Cpp.size _›
    rw [hr] at notTerminal notChild
    refine ⟨⟨hl, hr, ⟨st.size, ok, st.path, st.levels⟩,
      hs.skip_edge _ u0 (back_mem_reverse _ pos) ub cur0 edgeBound (fun h => notTerminal h.1 h.2)
        (fun h => notChild h.1 h.2.1 h.2.2)⟩, ?_⟩
    exact budget_scan_decreases rows _ step
  case vc7.pre =>
    exact ⟨⟨⟨distSize, initial, OpenStack.root startValid startFree, by simp [DescendingLevels]⟩,
      FailureSearch.root shared labels startLevel⟩, by simpa [AugmentBudget] using enough⟩
  case vc8.post.success.h_1 =>
    rename_i eq ticks result
    simpa [eq] using result
  case vc9.post.success.h_2 =>
    rename_i eq ticks result
    simpa [eq] using result

end Proofs.BipartiteMatching



open Proofs.Cpp

namespace Proofs.BipartiteMatching

structure UnaugmentedPhase (rows : Array (Array Int)) (left right base : Array Int)
    (root shortest cursorPos : Int) (s : PhaseState) : Prop where
  unchangedLeft : s.1 = left
  unchangedRight : s.2.1 = right
  labels : ∀ u, 0 ≤ u → Cpp.get s.2.2.1 u = -1 ∨ Cpp.get s.2.2.1 u = Cpp.get base u
  certificate : LayerSearchCertificate rows right base s.2.2.1 s.2.2.2.1 shortest []
  rootPending : cursorPos ≤ root

theorem UnaugmentedPhase.root_live {rows : Array (Array Int)} {left right base : Array Int}
    {root shortest i : Int} {s : PhaseState} (frame : UnaugmentedPhase rows left right base root shortest i s)
    (root0 : 0 ≤ root) (baseLevel : Cpp.get base root = 0)
    (reachable : LayerSuffix (LayerLink rows right base shortest) (LayerExit rows right base shortest) root) :
    Cpp.get s.2.2.1 root = 0 := by
  rcases frame.labels root root0 with dead | same
  · exact (frame.certificate.dead_end root ⟨root0, dead⟩ reachable).elim
  · exact same.trans baseLevel

theorem UnaugmentedPhase.skip_root {rows : Array (Array Int)} {left right base : Array Int}
    {root shortest i : Int} {s : PhaseState} (frame : UnaugmentedPhase rows left right base root shortest i s)
    (root0 : 0 ≤ root) (free : Cpp.get left root = -1) (baseLevel : Cpp.get base root = 0)
    (reachable : LayerSuffix (LayerLink rows right base shortest) (LayerExit rows right base shortest) root)
    (skip : Cpp.get s.1 i ≠ -1 ∨ Cpp.get s.2.2.1 i ≠ 0) :
    UnaugmentedPhase rows left right base root shortest (i + 1) s := by
  have wait := frame.rootPending
  have still : i < root := by
    by_contra! rootAhead
    have now : i = root := by omega
    rw [now, frame.unchangedLeft] at skip
    exact (skip.resolve_left (not_not_intro free)) (frame.root_live root0 baseLevel reachable)
  exact ⟨frame.unchangedLeft, frame.unchangedRight, frame.labels, frame.certificate, by omega⟩

theorem UnaugmentedPhase.failed_call {rows : Array (Array Int)} {left right base : Array Int}
    {root shortest i : Int} {s : PhaseState} {out : AugmentOutput}
    (frame : UnaugmentedPhase rows left right base root shortest i s)
    (reachable : LayerSuffix (LayerLink rows right base shortest) (LayerExit rows right base shortest) root)
    (unchanged : out.2.1 = s.1 ∧ out.2.2.1 = s.2.1)
    (failed : FailurePost rows right base i shortest out) (result : out.1 = false) :
    UnaugmentedPhase rows left right base root shortest (i + 1) out.2 := by
  obtain ⟨search, empty⟩ := failed result
  have noSuffix := (search.no_suffix empty).2
  have before := frame.rootPending
  have later : i < root := by
    by_contra! arrived
    have same : i = root := by omega
    exact noSuffix (same.symm ▸ reachable)
  have cert := search.certificate
  rw [empty] at cert
  exact ⟨unchanged.1.trans frame.unchangedLeft, unchanged.2.trans frame.unchangedRight,
    search.labels, cert, by omega⟩

end Proofs.BipartiteMatching

open Std.Do Proofs.Cpp Proofs.Cpp.Gen

namespace Proofs.BipartiteMatching

private theorem root_before_end (i root : Int) (n : Nat) (root0 : 0 ≤ root)
    (inBounds : root.toNat < n) (ahead : i ≤ root) (done : ¬ i < n) : False := by omega

private theorem AugmentPost.cardinality_monotone {rows : Array (Array Int)} {left right cursor : Array Int}
    {out : AugmentOutput} {t c : Nat} (post : AugmentPost rows left right cursor out t c) :
    matchedCount left ≤ matchedCount out.2.1 := by
  obtain ⟨_, _, _, _, cardinality, _, _⟩ := post
  split at cardinality
  · rw [cardinality]
    exact Nat.le_succ _
  · rw [cardinality.1]

theorem augment_phase_grows (rows : Array (Array Int)) (shortest root : Int)
    (left right base cursor path : Array Int) (t0 : Nat)
    (rowSize : rows.size = left.size) (distSize : base.size = left.size) (bounds : RowBounds rows right.size)
    (matchingInput : InverseExcept (Adjacent rows) left right (-1))
    (outerFuel : rows.size < Cpp.fuel) (innerFuel : 3 * EdgeCount rows + 1 < Cpp.fuel)
    (root0 : 0 ≤ root) (rootBound : root.toNat < left.size) (free : Cpp.get left root = -1)
    (baseLevel : Cpp.get base root = 0)
    (reachable : LayerSuffix (LayerLink rows right base shortest) (LayerExit rows right base shortest) root) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.bipartite_matching_detail.augment_phase rows shortest left right base cursor path
    ⦃⇓ out _ => ⌜matchedCount left < matchedCount out.1⌝⦄ := by
  have augment (u : Int) (l r d c p : Array Int) (t : Nat)
      (lSize : l.size = left.size) (rSize : r.size = right.size) (dSize : d.size = left.size)
      (cur : ValidCursor rows c) (inv : InverseExcept (Adjacent rows) l r (-1))
      (start : 0 ≤ u ∧ u.toNat < rows.size) (startFree : Cpp.get l u = -1) (startLevel : Cpp.get d u = 0) :
      ⦃fun c => ⌜c = t⌝⦄ cp.bipartite_matching_detail.augment u shortest rows l r d c p
      ⦃⇓ out endTick => ⌜AugmentPost rows l r c out t endTick ∧
        (UnaugmentedPhase rows left right base root shortest u (l,r,d,c,p) →
          FailurePost rows right base u shortest out)⌝⦄ := by
    have rowSize' := rowSize.trans lSize.symm
    have distSize' := dSize.trans lSize.symm
    have bounds' : RowBounds rows r.size := by simpa [rSize] using bounds
    have start' : 0 ≤ u ∧ u.toNat < l.size := ⟨start.1, by simpa [lSize, ← rowSize] using start.2⟩
    have enough : 3 * Unscanned rows c + 1 < Cpp.fuel := by have h := unscanned_le rows c; omega
    obtain ⟨out, ticks, run, outcome⟩ := run_of_triple
      (augment_spec rows l r d c p u shortest t rowSize' distSize' bounds' cur inv start' startFree enough)
    refine triple_of_run out ticks run ⟨outcome, fun frame => ?_⟩
    have shared : LayerSearchCertificate rows r base d c shortest [] := by
      have rightEq := frame.unchangedRight
      change r = right at rightEq
      rw [rightEq]
      exact frame.certificate
    obtain ⟨proofOut, elapsed, proofRun, failed⟩ := run_of_triple
      (augment_failure_spec rows l r base d c p u shortest t rowSize' distSize' bounds' cur inv start'
        startFree startLevel enough shared frame.labels)
    rw [run] at proofRun
    have eq : out = proofOut := (Prod.mk.inj (Option.some.inj proofRun)).1
    rw [eq, ← frame.unchangedRight]
    exact failed
  mvcgen [cp.bipartite_matching_detail.augment_phase, augment]
  case vc1.inv =>
    exact ⟨fun ⟨l,r,d,c,p,u⟩ _ => ⌜PhaseArrays rows left right (l,r,d,c,p) ∧ 0 ≤ u ∧ u.toNat ≤ rows.size ∧
        (matchedCount left < matchedCount l ∨ UnaugmentedPhase rows left right base root shortest u (l,r,d,c,p))⌝,
      fun ⟨l,_,_,_,_,_⟩ _ => ⌜matchedCount left < matchedCount l⌝,
      fun ⟨_,_,_,_,_,u⟩ => rows.size - u.toNat⟩
  all_goals simp +zetaDelta [Cpp.size] at *
  case vc2.step.isTrue =>
    obtain ⟨shape, pos, upper, grown | frame⟩ := ‹PhaseArrays rows left right _ ∧ _›
    · exact grown
    · have within : root.toNat < rows.size := by simpa [rowSize] using rootBound
      exact False.elim (root_before_end _ _ _ root0 within frame.rootPending
        (of_decide_eq_false ‹decide (_ < _) = false›))
  case vc3.step.isFalse.isTrue =>
    rename_i skipped
    obtain ⟨shape, pos, upper, state⟩ := ‹PhaseArrays rows left right _ ∧ _›
    have pending := of_decide_eq_true ‹decide (_ < _) = true›
    have advanced := phase_progress _ _ pos pending
    refine ⟨⟨shape, advanced.1, advanced.2.1, ?_⟩, advanced.2.2⟩
    exact state.imp_right (fun frame => frame.skip_root root0 free baseLevel reachable skipped)
  case vc4.lSize =>
    exact (show PhaseArrays rows left right _ ∧ _ from ‹PhaseArrays rows left right _ ∧ _›).1.leftSize
  case vc5.rSize =>
    exact (show PhaseArrays rows left right _ ∧ _ from ‹PhaseArrays rows left right _ ∧ _›).1.rightSize
  case vc6.dSize =>
    exact (show PhaseArrays rows left right _ ∧ _ from ‹PhaseArrays rows left right _ ∧ _›).1.distanceSize
  case vc7.cur =>
    exact (show PhaseArrays rows left right _ ∧ _ from ‹PhaseArrays rows left right _ ∧ _›).1.cursor
  case vc8.inv =>
    exact (show PhaseArrays rows left right _ ∧ _ from ‹PhaseArrays rows left right _ ∧ _›).1.matching
  case vc9.start =>
    obtain ⟨shape, pos, upper, state⟩ := ‹PhaseArrays rows left right _ ∧ _›
    have pending := of_decide_eq_true ‹decide (_ < _) = true›
    exact ⟨pos, phase_call_index _ _ pos pending⟩
  case vc10.startFree =>
    exact (show _ ∧ _ from ‹_ ∧ _›).1
  case vc11.startLevel =>
    exact (show _ ∧ _ from ‹_ ∧ _›).2
  case vc12.step.isFalse.isFalse.post.success =>
    obtain ⟨shape, pos, upper, state⟩ := ‹PhaseArrays rows left right _ ∧ _›
    obtain ⟨post, failed⟩ := ‹AugmentPost _ _ _ _ _ _ _ ∧ _›
    have growsOrSame := post.cardinality_monotone
    obtain ⟨valid, good, hl, hr, cardinal, work, hd⟩ := post
    have pending := of_decide_eq_true ‹decide (_ < _) = true›
    have advanced := phase_progress _ _ pos pending
    have initial := shape.cardinality
    refine ⟨⟨⟨hl.trans shape.leftSize, hr.trans shape.rightSize, hd.trans shape.leftSize,
      valid, good, initial.trans growsOrSame⟩, advanced.1, advanced.2.1, ?_⟩, advanced.2.2⟩
    rcases state with grown | frame
    · exact Or.inl (grown.trans_le growsOrSame)
    · split at cardinal
      · exact Or.inl (by rw [cardinal, frame.unchangedLeft]; exact Nat.lt_succ_self _)
      · exact Or.inr (frame.failed_call reachable cardinal (failed frame) (by simpa using ‹¬ _ = true›))
  case vc13.pre =>
    have slots := valid_zero_cursor rows
    simp only [Cpp.size] at slots
    have seed := layerSearch_seed rows right base shortest []
    simp only [Cpp.size] at seed
    exact ⟨⟨⟨rfl, rfl, distSize, slots, matchingInput, le_rfl⟩,
      ⟨rfl, rfl, fun u _ => Or.inr rfl, seed, root0⟩⟩, outerFuel⟩
  case vc14.post.success => assumption

end Proofs.BipartiteMatching

open Std.Do Proofs.Cpp Proofs.Cpp.Gen

namespace Proofs.BipartiteMatching

theorem phase_increases_after_bfs (rows : Array (Array Int)) (l r d q edge p : Array Int)
    (tBfs tDfs tEnd : Nat) (bfs : BfsState) (out : PhaseState)
    (rowSize : rows.size = l.size) (bounds : RowBounds rows r.size)
    (outerFuel : rows.size < Cpp.fuel) (innerFuel : 3 * EdgeCount rows + 1 < Cpp.fuel)
    (inv : InverseExcept (Adjacent rows) l r (-1))
    (bfsRun : (cp.bipartite_matching_detail.alternating_layers rows l r d q).run tBfs = some (bfs, tDfs))
    (found : bfs.1 ≠ -1)
    (phaseRun : (cp.bipartite_matching_detail.augment_phase rows bfs.1 l r bfs.2.1 edge p).run tDfs =
      some (out, tEnd)) :
    matchedCount l < matchedCount out.1 := by
  have rights := valid_row_rights rows r bounds
  have fuel : l.size < Cpp.fuel := by simpa [rowSize] using outerFuel
  obtain ⟨result, elapsed, run, witness⟩ := run_of_triple
    (alternating_layers_witness rows l r d q tBfs rowSize rights inv fuel)
  rw [bfsRun] at run
  have aligns : bfs = result := (Prod.mk.inj (Option.some.inj run)).1
  rw [← aligns] at witness
  obtain ⟨root, nonnegative, inBounds, free, depth, suffix⟩ := witness.live_root found
  obtain ⟨other, ticks, shapeRun, shape⟩ := run_of_triple
    (alternating_layers_certificate rows l r d q tBfs rowSize rights inv fuel)
  rw [bfsRun] at shapeRun
  have same : bfs = other := (Prod.mk.inj (Option.some.inj shapeRun)).1
  have dSize : bfs.2.1.size = l.size := same.symm ▸ shape.1
  obtain ⟨result, elapsed, run, increased⟩ := run_of_triple (augment_phase_grows rows bfs.1 root l r bfs.2.1 edge p
    tDfs rowSize dSize bounds inv outerFuel innerFuel nonnegative inBounds free depth suffix)
  rw [phaseRun] at run
  have same : out = result := (Prod.mk.inj (Option.some.inj run)).1
  exact same.symm ▸ increased

end Proofs.BipartiteMatching

open Std.Do Proofs.Cpp Proofs.Cpp.Gen

namespace Proofs.BipartiteMatching

theorem solve_matching_spec (rows : Array (Array Int)) (left right : Array Int) (t0 : Nat)
    (rowSize : rows.size = left.size) (bounds : RowBounds rows right.size)
    (inv : InverseExcept (Adjacent rows) left right (-1))
    (outerFuel : rows.size < Cpp.fuel) (innerFuel : 3 * EdgeCount rows + 1 < Cpp.fuel) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.bipartite_matching_detail.solve rows left right
    ⦃⇓ out _ => ⌜SolveResult rows left right out⌝⦄ := by
  have layers (l r d q : Array Int) (t : Nat) (hl : l.size = left.size) (hr : r.size = right.size)
      (hi : InverseExcept (Adjacent rows) l r (-1)) :
      ⦃fun c => ⌜c = t⌝⦄ cp.bipartite_matching_detail.alternating_layers rows l r d q
      ⦃⇓ out c => ⌜LayerCertificate rows l r out ∧
        (cp.bipartite_matching_detail.alternating_layers rows l r d q).run t = some (out, c)⌝⦄ := by
    obtain ⟨out, c, run, cert⟩ := run_of_triple (alternating_layers_certificate rows l r d q t
      (rowSize.trans hl.symm) (valid_row_rights rows r (by simpa [hr] using bounds)) hi (by omega))
    exact triple_of_run out c run ⟨cert, run⟩
  have phase (shortest : Int) (l r d edge p : Array Int) (t : Nat)
      (hl : l.size = left.size) (hr : r.size = right.size) (hd : d.size = l.size)
      (hi : InverseExcept (Adjacent rows) l r (-1)) :
      ⦃fun c => ⌜c = t⌝⦄ cp.bipartite_matching_detail.augment_phase rows shortest l r d edge p
      ⦃⇓ out c => ⌜PhaseArrays rows l r out ∧
        (cp.bipartite_matching_detail.augment_phase rows shortest l r d edge p).run t = some (out, c)⌝⦄ := by
    obtain ⟨out, c, run, shape, _⟩ := run_of_triple (augment_phase_spec rows shortest l r d edge p t
      (rowSize.trans hl.symm) hd (by simpa [hr] using bounds) hi outerFuel innerFuel)
    exact triple_of_run out c run ⟨shape, run⟩
  mvcgen [cp.bipartite_matching_detail.solve, layers, phase]
  case vc1.inv =>
    exact ⟨fun ⟨ret, l, r, _, _, _, _⟩ _ => ⌜ret = none ∧ l.size = left.size ∧ r.size = right.size ∧
          InverseExcept (Adjacent rows) l r (-1)⌝,
      fun ⟨ret, l, r, _, _, _, _⟩ _ => ⌜SolveResult rows left right (ret.getD (l, r))⌝,
      fun ⟨_, l, _, _, _, _, _⟩ => rows.size - matchedCount l⟩
  all_goals simp +zetaDelta [Cpp.size] at *
  case vc3.hl =>
    obtain ⟨_, hl, hr, honest⟩ := ‹_ = none ∧ _›
    exact hl
  case vc4.hr =>
    obtain ⟨_, hl, hr, honest⟩ := ‹_ = none ∧ _›
    exact hr
  case vc5.hi =>
    obtain ⟨_, hl, hr, honest⟩ := ‹_ = none ∧ _›
    exact honest
  case vc6.step.isFalse.post.success.isTrue =>
    obtain ⟨_, hl, hr, consistent⟩ := ‹_ = none ∧ _›
    obtain ⟨certificate, _⟩ := ‹LayerCertificate _ _ _ _ ∧ _›
    exact ⟨hl, hr, consistent, certificate.maximum ‹_ = -1› consistent⟩
  case vc7.hl =>
    obtain ⟨_, hl, hr, honest⟩ := ‹_ = none ∧ _›
    exact hl
  case vc8.hr =>
    obtain ⟨_, hl, hr, honest⟩ := ‹_ = none ∧ _›
    exact hr
  case vc9.hd => exact (show LayerCertificate _ _ _ _ ∧ _ from ‹LayerCertificate _ _ _ _ ∧ _›).1.1
  case vc10.hi =>
    obtain ⟨_, hl, hr, honest⟩ := ‹_ = none ∧ _›
    exact honest
  case vc11.step.isFalse.post.success.isFalse.post.success =>
    obtain ⟨_, hl, hr, consistent⟩ := ‹_ = none ∧ _›
    obtain ⟨certificate, bfsRun⟩ := ‹LayerCertificate _ _ _ _ ∧ _›
    obtain ⟨shape, phaseRun⟩ := ‹PhaseArrays _ _ _ _ ∧ _›
    have more := phase_increases_after_bfs rows _ _ _ _ _ _ _ _ _ _ _
      (rowSize.trans hl.symm) (by simpa [hr] using bounds) outerFuel innerFuel consistent bfsRun
      ‹_ ≠ -1› phaseRun
    have rowsBound (l : Array Int) (size : l.size = left.size) : matchedCount l ≤ rows.size := by
      rw [rowSize, ← size]
      exact matchedCount_le_size _
    have newBound := rowsBound _ (shape.leftSize.trans hl)
    have decrease (n i j : Nat) (larger : i < j) (limit : j ≤ n) : n - j < n - i := by omega
    exact ⟨⟨shape.leftSize.trans hl, shape.rightSize.trans hr, shape.matching⟩, decrease _ _ _ more newBound⟩
  case vc12.pre =>
    exact ⟨inv, (Nat.sub_le _ _).trans_lt outerFuel⟩
  case vc13.post.success.h_1 =>
    rename_i eq ticks result
    simpa [eq] using result
  case vc14.post.success.h_2 =>
    rename_i eq ticks result
    simpa [eq] using result

end Proofs.BipartiteMatching

open Std.Do Proofs.Cpp Proofs.Cpp.Gen

namespace Proofs.BipartiteMatching

private def successors (edges : List (Int × Int)) (u : Int) : List Int :=
  (edges.filter fun e => decide (e.1 = u)).map Prod.snd

def Rows (pref : List (Int × Int)) (n : Nat) (rows : Array (Array Int)) : Prop :=
  rows.size = n ∧ ∀ u, u < n → rows[u]!.toList = successors pref u

private theorem extend_rows (pref : List (Int × Int)) (rows : Array (Array Int))
    (edge : Int × Int) (n : Nat) (valid : 0 ≤ edge.1 ∧ edge.1 < n) (rep : Rows pref n rows) :
    Rows (pref ++ [edge]) n (Cpp.set rows edge.1 ((Cpp.get rows edge.1).push edge.2)) := by
  obtain ⟨size, hrow⟩ := rep
  refine ⟨by simp [size], ?_⟩
  intro u hu
  rw [getElemBang_set _ _ _ _ (by omega)]
  split
  · rename_i eq
    have idx : (u : Int) = edge.1 := by omega
    rw [Cpp.get, ← eq, Array.toList_push, hrow u hu]
    simp [successors, idx]
  · rename_i neq
    have idx : edge.1 ≠ (u : Int) := by omega
    simp [successors, hrow u hu, idx]

private theorem element_valid (edges : Array (Int × Int)) (l r : Int)
    (valid : ∀ edge ∈ edges, 0 ≤ edge.1 ∧ edge.1 < l ∧ 0 ≤ edge.2 ∧ edge.2 < r)
    (pref suff : List (Int × Int)) (edge : Int × Int)
    (split : edges.toList = pref ++ edge :: suff) :
    0 ≤ edge.1 ∧ edge.1 < l ∧ 0 ≤ edge.2 ∧ edge.2 < r := by
  apply valid
  rw [← Array.mem_toList_iff, split]
  simp

theorem make_rows_spec (l r : Int) (edges : Array (Int × Int)) (t0 : Nat)
    (hl : 0 ≤ l)
    (valid : ∀ edge ∈ edges, 0 ≤ edge.1 ∧ edge.1 < l ∧ 0 ≤ edge.2 ∧ edge.2 < r) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.bipartite_matching_detail.make_rows l r edges
    ⦃⇓ out c => ⌜Rows edges.toList l.toNat out ∧ c = t0 + 1 + 2 * l.toNat + 2 * edges.size⌝⦄ := by
  mvcgen [cp.bipartite_matching_detail.make_rows]
  case inv1 =>
    exact ⇓⟨xs, rows⟩ c => ⌜Rows xs.prefix l.toNat rows ∧
      c = t0 + 1 + l.toNat + 2 * xs.prefix.length⌝
  all_goals simp +zetaDelta at *
  case vc1.step.isTrue.isTrue =>
    obtain ⟨rep, cost⟩ := ‹Rows _ _ _ ∧ _›
    refine ⟨extend_rows _ _ _ _ ?_ rep, by omega⟩
    omega
  case vc2.step.isTrue.isFalse =>
    rename_i fails
    have h := element_valid edges l r (fun e hm => valid e.1 e.2 (by simpa using hm))
      _ _ _ ‹edges.toList = _ ++ _ :: _›
    exact False.elim (by have := fails h.2.2.1; omega)
  case vc3.step.isFalse =>
    rename_i fails
    have h := element_valid edges l r (fun e hm => valid e.1 e.2 (by simpa using hm))
      _ _ _ ‹edges.toList = _ ++ _ :: _›
    exact False.elim (by have := fails h.1; omega)
  case vc4.pre =>
    refine ⟨⟨by simp [replicate], fun u hu => ?_⟩, ‹_›⟩
    rw [getElem!_pos _ _ (by simp [replicate]; omega)]
    simp [replicate, successors]
  case vc5.post.success =>
    obtain ⟨rep, cost⟩ := ‹Rows _ _ _ ∧ _›
    exact ⟨rep, by have := rep.1; omega⟩

end Proofs.BipartiteMatching


open Std.Do Proofs.Cpp Proofs.Cpp.Gen

namespace Proofs.BipartiteMatching

private theorem sum_set_plus_one (xs : List Nat) (i : Nat) (hi : i < xs.length) :
    (xs.set i (xs[i] + 1)).sum = xs.sum + 1 := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons first tail ih =>
    cases i with
    | zero => simp; omega
    | succ i =>
      simp only [List.set_cons_succ, List.getElem_cons_succ, List.sum_cons]
      rw [ih i (by simpa using hi)]
      omega

theorem rows_push_edge_count {rows : Array (Array Int)} (u v : Int)
    (bound : u.toNat < rows.size) :
    EdgeCount (Cpp.set rows u ((Cpp.get rows u).push v)) = EdgeCount rows + 1 := by
  unfold EdgeCount
  simp only [Cpp.set, Array.toList_set!, List.map_set, Array.size_push]
  have h := sum_set_plus_one (rows.toList.map Array.size) u.toNat (by simpa using bound)
  simp only [List.getElem_map, Array.getElem_toList] at h
  simpa [Cpp.get, getElem!_pos rows u.toNat bound] using h

theorem make_rows_edge_count (n m : Int) (edges : Array (Int × Int)) (t0 : Nat)
    (hn : 0 ≤ n) (valid : ∀ e ∈ edges, 0 ≤ e.1 ∧ e.1 < n ∧ 0 ≤ e.2 ∧ e.2 < m) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.bipartite_matching_detail.make_rows n m edges
    ⦃⇓ out _ => ⌜EdgeCount out = edges.size⌝⦄ := by
  mvcgen [cp.bipartite_matching_detail.make_rows]
  case inv1 =>
    exact ⇓⟨xs, rows⟩ _ => ⌜rows.size = n.toNat ∧ EdgeCount rows = xs.prefix.length⌝
  all_goals simp +zetaDelta at *
  case vc1.step.isTrue.isTrue =>
    obtain ⟨size, count⟩ := ‹_ = n.toNat ∧ _›
    refine ⟨size, ?_⟩
    rw [rows_push_edge_count]
    · omega
    · omega
  case vc2.step.isTrue.isFalse =>
    rename_i fails
    have h := element_valid edges n m (fun e he => valid e.1 e.2 he)
      _ _ _ ‹edges.toList = _ ++ _ :: _›
    exact False.elim (by have := fails h.2.2.1; omega)
  case vc3.step.isFalse =>
    rename_i fails
    have h := element_valid edges n m (fun e he => valid e.1 e.2 he)
      _ _ _ ‹edges.toList = _ ++ _ :: _›
    exact False.elim (by have := fails h.1; omega)
  case vc4.pre =>
    simp [Cpp.replicate, EdgeCount, Array.toList_replicate, List.map_replicate]
  case vc5.post.success =>
    exact (show _ = n.toNat ∧ _ from ‹_ = n.toNat ∧ _›).2

end Proofs.BipartiteMatching


open Std.Do Proofs.Cpp Proofs.Cpp.Gen

namespace Proofs.BipartiteMatching

def ListedEdge (edges : Array (Int × Int)) (u v : Nat) : Prop :=
  ((u : Int), (v : Int)) ∈ edges.toList

private theorem rows_listed_edge {edges : Array (Int × Int)} {n : Nat} {rows : Array (Array Int)}
    (made : Rows edges.toList n rows) {u v : Nat} (hu : u < n) :
    Adjacent rows u v ↔ ListedEdge edges u v := by
  rw [Adjacent, made.2 u hu, ListedEdge]
  simp only [successors, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨member, ea⟩, eb⟩
    change a = (u : Int) at ea
    change b = (v : Int) at eb
    simpa only [ea, eb] using member
  · intro member
    exact ⟨_, ⟨member, rfl⟩, rfl⟩

theorem rows_bounds {edges : Array (Int × Int)} {n m : Nat} {rows : Array (Array Int)}
    (made : Rows edges.toList n rows)
    (valid : ∀ e ∈ edges, 0 ≤ e.2 ∧ e.2 < m) :
    RowBounds rows m := by
  intro u hu v hv
  rw [made.1] at hu
  rw [made.2 u hu, successors, List.mem_map] at hv
  obtain ⟨e, member, rfl⟩ := hv
  exact valid e (by simpa using (List.mem_filter.mp member).1)

theorem unmatched_replicas (adjacent : Nat → Nat → Prop) (n m : Int) :
    InverseExcept adjacent (Cpp.replicate n (-1)) (Cpp.replicate m (-1)) (-1) := by
  constructor
  · intro u hu
    left
    rw [getElem!_pos (Cpp.replicate n (-1)) u hu]
    simp [Cpp.replicate]
  · intro v hv
    right; left
    rw [getElem!_pos (Cpp.replicate m (-1)) v hv]
    simp [Cpp.replicate]

private def Matching.transfer {L R : Type} {fromEdge toEdge : L → R → Prop}
    (m : Matching fromEdge) (allowed : ∀ u v, fromEdge u v → toEdge u v) : Matching toEdge :=
  ⟨m.edges, fun e he => allowed _ _ (m.allowed e he), m.nodup, m.left_unique, m.right_unique⟩

theorem public_result {n m : Int} {edges : Array (Int × Int)} {rows : Array (Array Int)}
    {out : SolvedMatching} (made : Rows edges.toList n.toNat rows)
    (result : SolveResult rows (Cpp.replicate n (-1)) (Cpp.replicate m (-1)) out) :
    out.1.size = n.toNat ∧ out.2.size = m.toNat ∧ InverseExcept (ListedEdge edges) out.1 out.2 (-1) ∧
      (∀ m : Matching (fun (u : Fin out.1.size) (v : Fin out.2.size) => ListedEdge edges u v),
        m.edges.length ≤ matchedCount out.1) := by
  have hl : out.1.size = n.toNat := by simpa [Cpp.replicate] using result.leftSize
  have hr : out.2.size = m.toNat := by simpa [Cpp.replicate] using result.rightSize
  refine ⟨hl, hr, ⟨?_, result.matching.backward⟩, ?_⟩
  · intro u hu
    rcases result.matching.forward u hu with free | ⟨h0, hb, valid, inverse, edge⟩
    · exact Or.inl free
    · exact Or.inr ⟨h0, hb, valid, inverse, (rows_listed_edge made (by simpa [hl] using hu)).mp edge⟩
  · intro other
    exact result.maximum (other.transfer (fun u v listed =>
      (rows_listed_edge made (by simpa [hl] using u.isLt)).mpr listed))

end Proofs.BipartiteMatching
