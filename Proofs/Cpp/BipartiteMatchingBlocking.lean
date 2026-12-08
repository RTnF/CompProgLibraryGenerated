import Proofs.Cpp.BipartiteMatchingLayers

/-! # Iterative blocking search and strict growth of the shortest path -/

open Std.Do Proofs.Cpp Proofs.Cpp.Gen

namespace Proofs.BipartiteMatching

def flipVertexStep (s : FlipState) (u : Int) : FlipState :=
  (Cpp.get s.2.1 u, Cpp.set s.2.1 u s.1, Cpp.set s.2.2.1 s.1 u, Cpp.set s.2.2.2 u (-1))

theorem flip_path_vertices (path left right distance : Array Int) (free : Int) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.bipartite_matching_detail.flip_path path free left right distance
    ⦃⇓ out c => ⌜out = (path.toList.reverse.foldl flipVertexStep (free, left, right, distance)).2 ∧
      c = t0 + 1 + path.size⌝⦄ := by
  obtain ⟨out, c, run, value, work⟩ := run_of_triple (flip_path_spec path free left right distance t0)
  refine triple_of_run out c run ⟨?_, work⟩
  rw [value, ← reversed_vertices, List.foldl_map]
  rfl

def flipPairs (originalLeft : Array Int) : List Int → Int → List (Int × Int)
  | [], _ => []
  | u :: remaining, free => (u, free) :: flipPairs originalLeft remaining (Cpp.get originalLeft u)

def applyFlipPairs (pairs : List (Int × Int)) (state : Array Int × Array Int × Array Int) :
    Array Int × Array Int × Array Int :=
  pairs.foldl (fun ⟨l, r, d⟩ (u, v) => (Cpp.set l u v, Cpp.set r v u, Cpp.set d u (-1))) state

theorem StackChain.left_bounds {adjacent : Nat → Nat → Prop} {left : Array Int}
    {rightSize : Nat} {nodes : List Int} {free : Int}
    (chain : StackChain adjacent left rightSize nodes free) :
    ∀ u ∈ nodes, 0 ≤ u ∧ u.toNat < left.size := by
  induction chain with
  | done => simp
  | step bound _ _ _ ih =>
    intro u member
    rcases List.mem_cons.mp member with rfl | later
    · exact bound
    · exact ih u later

theorem StackChain.right_bounds {adjacent : Nat → Nat → Prop} {left : Array Int}
    {rightSize : Nat} {nodes : List Int} {free : Int}
    (chain : StackChain adjacent left rightSize nodes free) :
    ∀ pair ∈ flipPairs left nodes free, 0 ≤ pair.2 ∧ pair.2.toNat < rightSize := by
  induction chain with
  | done => simp [flipPairs]
  | step _ bound _ _ ih =>
    intro pair member
    simp only [flipPairs, List.mem_cons] at member
    rcases member with rfl | later
    · exact bound
    · exact ih pair later

private theorem flipVertex_fold_pairs {adjacent : Nat → Nat → Prop} {originalLeft : Array Int}
    {rightSize : Nat} {nodes : List Int} {free : Int} (chain : StackChain adjacent originalLeft rightSize nodes free)
    (unique : nodes.Nodup) (left right distance : Array Int) (lSize : left.size = originalLeft.size)
    (unmodified : ∀ u ∈ nodes, Cpp.get left u = Cpp.get originalLeft u) :
    (nodes.foldl flipVertexStep (free, left, right, distance)).2 =
      applyFlipPairs (flipPairs originalLeft nodes free) (left, right, distance) := by
  induction chain generalizing left right distance with
  | done => rfl
  | @step u v rest leftBound rightBound edge chain ih =>
    have old := unmodified u (by simp)
    simp only [List.foldl_cons, flipVertexStep, flipPairs]
    change (rest.foldl flipVertexStep (Cpp.get left u, Cpp.set left u v, Cpp.set right v u, Cpp.set distance u (-1))).2 =
      applyFlipPairs (flipPairs originalLeft rest (Cpp.get originalLeft u))
        (Cpp.set left u v, Cpp.set right v u, Cpp.set distance u (-1))
    rw [old]
    apply ih (List.nodup_cons.mp unique).2 _ _ _ (by simp [lSize])
    intro w inRest
    have nonnegative := (chain.left_bounds w inRest).1
    have unequal : w ≠ u := fun eq => (List.nodup_cons.mp unique).1 (eq ▸ inRest)
    change (Cpp.set left u v)[w.toNat]! = _
    rw [getElemBang_set left u v w.toNat (by simpa [lSize] using leftBound.2)]
    rw [if_neg (by have := leftBound.1; omega)]
    exact unmodified w (List.mem_cons_of_mem _ inRest)

theorem flip_path_pairs (path left right distance : Array Int) (free : Int) (t0 : Nat)
    {adjacent : Nat → Nat → Prop}
    (chain : StackChain adjacent left right.size path.toList.reverse free) (unique : path.toList.Nodup) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.bipartite_matching_detail.flip_path path free left right distance
    ⦃⇓ out c => ⌜out = applyFlipPairs (flipPairs left path.toList.reverse free) (left, right, distance) ∧
      c = t0 + 1 + path.size⌝⦄ := by
  obtain ⟨out, c, run, value, cost⟩ := run_of_triple (flip_path_vertices path left right distance free t0)
  refine triple_of_run out c run ⟨value.trans ?_, cost⟩
  exact flipVertex_fold_pairs chain (unique.reverse.imp (fun h eq => h eq.symm)) left right distance rfl (by intros; rfl)

end Proofs.BipartiteMatching

open Proofs.Cpp

namespace Proofs.BipartiteMatching

/-- Consecutive left vertices on a reversed search stack lie in consecutive BFS layers. -/
def UnitDescending (rank : Int → Int) : List Int → Prop
  | a :: b :: tail => rank a = rank b + 1 ∧ UnitDescending rank (b :: tail)
  | _ => True

theorem UnitDescending.relabel {old new : Int → Int} {nodes : List Int}
    (ordered : UnitDescending old nodes) (same : ∀ x ∈ nodes, new x = old x) :
    UnitDescending new nodes := by
  induction nodes with
  | nil => trivial
  | cons a rest ih =>
    cases rest with
    | nil => trivial
    | cons b tail =>
      change old a = old b + 1 ∧ UnitDescending old (b :: tail) at ordered
      change new a = new b + 1 ∧ UnitDescending new (b :: tail)
      refine ⟨?_, ih ordered.2 (fun x mem => same x (List.mem_cons_of_mem _ mem))⟩
      rw [same a (by simp), same b (by simp), ordered.1]

/-- A written right slot was the free endpoint or the old mate of the next left vertex. -/
theorem StackChain.assignment_source {adjacent : Nat → Nat → Prop}
    {left : Array Int} {rightSize : Nat} {nodes : List Int} {free : Int}
    (chain : StackChain adjacent left rightSize nodes free)
    (rank : Int → Int) (levels : UnitDescending rank nodes) {u v : Int}
    (assigned : (u,v) ∈ flipPairs left nodes free) :
    u ∈ nodes ∧ ((nodes.head? = some u ∧ v = free) ∨
      ∃ child ∈ nodes, u ≠ child ∧ Cpp.get left child = v ∧ rank child = rank u + 1) := by
  induction chain with
  | done => simp [flipPairs] at assigned
  | @step last hole rest _ _ _ later ih =>
    simp only [flipPairs, List.mem_cons] at assigned
    rcases assigned with first | more
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj first
      exact ⟨by simp, Or.inl ⟨by simp, rfl⟩⟩
    · cases rest with
      | nil =>
        simp [flipPairs] at more
      | cons parent tail =>
        change rank last = rank parent + 1 ∧ UnitDescending rank (parent :: tail) at levels
        obtain ⟨present, h⟩ := ih levels.2 more
        refine ⟨List.mem_cons_of_mem _ present, Or.inr ?_⟩
        rcases h with ⟨atHead, oldMate⟩ | ⟨child, existing, other, mate, rankStep⟩
        · have same : parent = u := Option.some.inj atHead
          refine ⟨last, by simp, ?_, oldMate.symm, by simpa [same] using levels.1⟩
          intro eq
          simp [eq, same] at levels
        · exact ⟨child, List.mem_cons_of_mem _ existing, other, mate, rankStep⟩

end Proofs.BipartiteMatching

open Proofs.Cpp

namespace Proofs.BipartiteMatching

def writeSlots (writes : List (Int × Int)) (data : Array Int) : Array Int :=
  writes.foldl (fun a p => Cpp.set a p.1 p.2) data

theorem writeSlots.changed_or_original (writes : List (Int × Int)) (data : Array Int) (u : Int)
    (nonnegative : 0 ≤ u)
    (bounded : ∀ p ∈ writes, 0 ≤ p.1 ∧ p.1.toNat < data.size) :
    (∃ value, (u, value) ∈ writes ∧ Cpp.get (writeSlots writes data) u = value) ∨
      ((∀ value, (u, value) ∉ writes) ∧ Cpp.get (writeSlots writes data) u = Cpp.get data u) := by
  induction writes generalizing data with
  | nil => exact Or.inr ⟨by simp, rfl⟩
  | cons p remaining ih =>
    obtain ⟨p0, pn⟩ := bounded p (by simp)
    let updated := Cpp.set data p.1 p.2
    have answer := ih updated (fun q h => by simpa [updated] using bounded q (List.mem_cons_of_mem _ h))
    change (∃ value, (u, value) ∈ p :: remaining ∧ Cpp.get (writeSlots remaining updated) u = value) ∨
      ((∀ value, (u, value) ∉ p :: remaining) ∧ Cpp.get (writeSlots remaining updated) u = Cpp.get data u)
    rcases answer with ⟨value, written, lookup⟩ | ⟨miss, lookup⟩
    · exact Or.inl ⟨value, List.mem_cons_of_mem _ written, lookup⟩
    · have updateEq : Cpp.get updated u = if u.toNat = p.1.toNat then p.2 else Cpp.get data u :=
        getElemBang_set data p.1 p.2 u.toNat pn
      by_cases same : u = p.1
      · refine Or.inl ⟨p.2, by simp [same], ?_⟩
        rw [lookup, updateEq, if_pos (congrArg Int.toNat same)]
      · refine Or.inr ⟨fun v written => ?_, ?_⟩
        · rcases List.mem_cons.mp written with head | tail
          · exact same (congrArg Prod.fst head)
          · exact miss v tail
        · rw [lookup, updateEq, if_neg (by omega : u.toNat ≠ p.1.toNat)]

theorem applyFlipPairs.left_read (pairs : List (Int × Int)) (l r d : Array Int) :
    (applyFlipPairs pairs (l,r,d)).1 = writeSlots pairs l := by
  induction pairs generalizing l r d with
  | nil => rfl
  | cons p rest ih => exact ih _ _ _

theorem applyFlipPairs.right_read (pairs : List (Int × Int)) (l r d : Array Int) :
    (applyFlipPairs pairs (l,r,d)).2.1 = writeSlots (pairs.map Prod.swap) r := by
  induction pairs generalizing l r d with
  | nil => rfl
  | cons p rest ih => exact ih _ _ _

theorem applyFlipPairs.distance_read (pairs : List (Int × Int)) (l r d : Array Int) :
    (applyFlipPairs pairs (l,r,d)).2.2 = writeSlots (pairs.map fun p => (p.1,-1)) d := by
  induction pairs generalizing l r d with
  | nil => rfl
  | cons p rest ih => exact ih _ _ _

private theorem StackChain.left_projection {adjacent : Nat → Nat → Prop}
    {left : Array Int} {rightSize : Nat} {nodes : List Int} {free : Int}
    (chain : StackChain adjacent left rightSize nodes free) :
    (flipPairs left nodes free).map Prod.fst = nodes := by
  induction chain with
  | done => rfl
  | step _ _ _ _ ih => simp [flipPairs, ih]

theorem StackChain.flip_retains_labels {adjacent : Nat → Nat → Prop}
    {left : Array Int} {nodes : List Int} {free : Int}
    (right distance : Array Int) (chain : StackChain adjacent left right.size nodes free)
    (size : distance.size = left.size) (u : Int) (u0 : 0 ≤ u) :
    Cpp.get (applyFlipPairs (flipPairs left nodes free) (left,right,distance)).2.2 u =
      if u ∈ nodes then -1 else Cpp.get distance u := by
  rw [applyFlipPairs.distance_read]
  let writes := (flipPairs left nodes free).map fun p => (p.1,(-1 : Int))
  have safe : ∀ p ∈ writes, 0 ≤ p.1 ∧ p.1.toNat < distance.size := by
    intro p member
    obtain ⟨pair, seen, rfl⟩ := List.mem_map.mp member
    have onPath : pair.1 ∈ nodes := by
      rw [← chain.left_projection]
      exact List.mem_map.mpr ⟨pair, seen, rfl⟩
    simpa [size] using chain.left_bounds pair.1 onPath
  rcases writeSlots.changed_or_original writes distance u u0 safe with ⟨value, assigned, same⟩ | ⟨old, same⟩
  · obtain ⟨pair, seen, eq⟩ := List.mem_map.mp assigned
    have this : u ∈ nodes := by
      rw [← chain.left_projection]
      exact List.mem_map.mpr ⟨pair, seen, congrArg Prod.fst eq⟩
    rw [if_pos this]
    exact same.trans (congrArg Prod.snd eq).symm
  · rw [same]
    have absent : u ∉ nodes := by
      intro here
      rw [← chain.left_projection] at here
      obtain ⟨pair, seen, eq⟩ := List.mem_map.mp here
      exact old (-1) (List.mem_map.mpr ⟨pair, seen, Prod.ext eq rfl⟩)
    rw [if_neg absent]

end Proofs.BipartiteMatching

open Std.Do Proofs.Cpp Proofs.Cpp.Gen

namespace Proofs.BipartiteMatching

/-- A phase preserves the occupied slots and only redirects right mates backwards in the old layers. -/
structure ArrayRankEffect (left right newLeft newRight : Array Int) (rank : Int → Int)
    (shortest : Int) : Prop where
  oldRoot : ∀ u, 0 ≤ u → Cpp.get newLeft u = -1 → Cpp.get left u = -1
  oldExit : ∀ v, 0 ≤ v → Cpp.get newRight v = -1 → Cpp.get right v = -1
  newPartner : ∀ v, 0 ≤ v → Cpp.get newRight v ≠ Cpp.get right v →
    0 ≤ Cpp.get newRight v ∧
    (0 ≤ rank (Cpp.get newRight v) ∧ rank (Cpp.get newRight v) + 1 ≤ shortest) ∧
      (if Cpp.get right v = -1 then rank (Cpp.get newRight v) + 1 ≤ shortest
       else rank (Cpp.get newRight v) + 1 ≤ rank (Cpp.get right v))

theorem ArrayRankEffect.refl (left right : Array Int) (rank : Int → Int) (shortest : Int) :
    ArrayRankEffect left right left right rank shortest :=
  ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ impossible => (impossible rfl).elim⟩

theorem ArrayRankEffect.trans {a b c r s t : Array Int} {rank : Int → Int} {shortest : Int}
    (first : ArrayRankEffect a r b s rank shortest) (second : ArrayRankEffect b s c t rank shortest) :
    ArrayRankEffect a r c t rank shortest := by
  refine ⟨fun u u0 h => first.oldRoot u u0 (second.oldRoot u u0 h),
    fun v v0 h => first.oldExit v v0 (second.oldExit v v0 h), ?_⟩
  intro v v0 changed
  by_cases same : Cpp.get t v = Cpp.get s v
  · rw [same] at changed ⊢
    exact first.newPartner v v0 changed
  · obtain ⟨positive, activeRank, move⟩ := second.newPartner v v0 same
    refine ⟨positive, activeRank, ?_⟩
    by_cases middleFree : Cpp.get s v = -1
    · rw [if_pos (first.oldExit v v0 middleFree)]
      rwa [if_pos middleFree] at move
    · rw [if_neg middleFree] at move
      by_cases stable : Cpp.get s v = Cpp.get r v
      · rw [if_neg (stable ▸ middleFree)]
        rwa [stable] at move
      · have prev := (first.newPartner v v0 stable).2.2
        by_cases free : Cpp.get r v = -1
        · rw [if_pos free] at prev ⊢; omega
        · rw [if_neg free] at prev ⊢; omega

private theorem UnitDescending.bounded {rank : Int → Int} {nodes : List Int} {k : Int}
    (order : UnitDescending rank nodes) (head : ∀ u, nodes.head? = some u → rank u + 1 ≤ k) :
    ∀ u ∈ nodes, rank u + 1 ≤ k := by
  induction nodes with
  | nil => simp
  | cons u tail ih =>
    have atHead := head u rfl
    intro v member
    rcases List.mem_cons.mp member with rfl | later
    · exact atHead
    · cases tail with
      | nil => simp at later
      | cons w remaining =>
        have descent := order.1
        apply ih order.2 _ v later
        intro a ha
        obtain rfl := Option.some.inj ha
        omega

theorem StackChain.rank_effect {rows : Array (Array Int)} {left : Array Int} {nodes : List Int} {free : Int}
    (right distance : Array Int) (chain : StackChain (Adjacent rows) left right.size nodes free)
    (valid : InverseExcept (Adjacent rows) left right (-1)) (unused : Cpp.get right free = -1)
    (rank : Int → Int) (shortest : Int) (levels : UnitDescending rank nodes)
    (endRank : ∀ u, nodes.head? = some u → rank u + 1 = shortest)
    (nonnegativeRank : ∀ u ∈ nodes, 0 ≤ rank u) :
    let out := applyFlipPairs (flipPairs left nodes free) (left,right,distance)
    ArrayRankEffect left right out.1 out.2.1 rank shortest := by
  intro out
  let pairs := flipPairs left nodes free
  have rightBounds : ∀ p ∈ pairs.map Prod.swap, 0 ≤ p.1 ∧ p.1.toNat < right.size := by
    intro p h
    obtain ⟨q, mem, rfl⟩ := List.mem_map.mp h
    exact chain.right_bounds q mem
  have leftBounds : ∀ p ∈ pairs, 0 ≤ p.1 ∧ p.1.toNat < left.size := by
    intro p h
    have member := (chain.assignment_source rank levels (u := p.1) (v := p.2) (by simpa using h)).1
    exact chain.left_bounds p.1 member
  have rightCases (v : Int) (v0 : 0 ≤ v) :
      (∃ u, (u,v) ∈ pairs ∧ Cpp.get out.2.1 v = u) ∨ Cpp.get out.2.1 v = Cpp.get right v := by
    change (∃ u, (u,v) ∈ pairs ∧ Cpp.get (applyFlipPairs pairs (left,right,distance)).2.1 v = u) ∨ _
    rw [applyFlipPairs.right_read]
    rcases writeSlots.changed_or_original _ right v v0 rightBounds with ⟨u, mem, answer⟩ | ⟨_, unchanged⟩
    · apply Or.inl
      refine ⟨u, ?_, answer⟩
      obtain ⟨⟨a,b⟩, h, eq⟩ := List.mem_map.mp mem
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
      exact h
    · exact Or.inr unchanged
  refine ⟨?_, ?_, ?_⟩
  · intro u u0 vacant
    change Cpp.get (applyFlipPairs pairs (left,right,distance)).1 u = -1 at vacant
    rw [applyFlipPairs.left_read] at vacant
    rcases writeSlots.changed_or_original _ left u u0 leftBounds with ⟨v, assigned, written⟩ | ⟨_, same⟩
    · have sign := (chain.right_bounds (u,v) assigned).1
      omega
    · rw [← same]
      exact vacant
  · intro v v0 vacant
    rcases rightCases v v0 with ⟨u, assigned, written⟩ | same
    · have sign := (leftBounds (u,v) assigned).1
      omega
    · rw [← same]
      exact vacant
  · intro v v0 different
    obtain ⟨u, assigned, written⟩ := (rightCases v v0).resolve_right different
    obtain ⟨uIn, origin⟩ := chain.assignment_source rank levels assigned
    rw [written]
    refine ⟨(chain.left_bounds u uIn).1, ⟨nonnegativeRank u uIn,
      levels.bounded (fun a h => (endRank a h).le) u uIn⟩, ?_⟩
    rcases origin with terminal | internal
    · obtain ⟨head, eq⟩ := terminal
      rw [eq, unused, if_pos rfl, endRank u head]
    · obtain ⟨next, onPath, _, oldMate, increase⟩ := internal
      obtain ⟨nonnegative, inside⟩ := chain.left_bounds next onPath
      rcases valid.forward next.toNat inside with vacant | ⟨_, _, _, reciprocal, _⟩
      · change Cpp.get left next = -1 at vacant
        omega
      · change right[(Cpp.get left next).toNat]! = (next.toNat : Int) at reciprocal
        rw [oldMate, Int.toNat_of_nonneg nonnegative] at reciprocal
        change Cpp.get right v = next at reciprocal
        rw [reciprocal, if_neg (by omega : next ≠ -1), increase]

theorem flip_path_rank_effect {rows : Array (Array Int)} (path left right distance : Array Int) (free : Int) (t0 : Nat)
    (chain : StackChain (Adjacent rows) left right.size path.toList.reverse free) (unique : path.toList.Nodup)
    (valid : InverseExcept (Adjacent rows) left right (-1)) (unused : Cpp.get right free = -1)
    (rank : Int → Int) (shortest : Int) (levels : UnitDescending rank path.toList.reverse)
    (endRank : ∀ u, path.toList.reverse.head? = some u → rank u + 1 = shortest)
    (nonnegativeRank : ∀ u ∈ path.toList.reverse, 0 ≤ rank u) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.bipartite_matching_detail.flip_path path free left right distance
    ⦃⇓ out _ => ⌜ArrayRankEffect left right out.1 out.2.1 rank shortest⌝⦄ := by
  obtain ⟨out, c, run, rewired, _⟩ := run_of_triple (flip_path_pairs path left right distance free t0 chain unique)
  refine triple_of_run out c run ?_
  rw [rewired]
  exact chain.rank_effect right distance valid unused rank shortest levels endRank nonnegativeRank

end Proofs.BipartiteMatching

open Proofs.Cpp

namespace Proofs.BipartiteMatching

structure RankedStack (base distance path : Array Int) : Prop where
  keepsLabels : ∀ u, 0 ≤ u → Cpp.get distance u = -1 ∨ Cpp.get distance u = Cpp.get base u
  live : ∀ u ∈ path.toList.reverse, 0 ≤ Cpp.get distance u
  consecutive : UnitDescending (Cpp.get base) path.toList.reverse

theorem RankedStack.root (base distance : Array Int) (root : Int)
    (labels : ∀ u, 0 ≤ u → Cpp.get distance u = -1 ∨ Cpp.get distance u = Cpp.get base u)
    (level : Cpp.get distance root = 0) : RankedStack base distance ([root].toArray) := by
  refine ⟨labels, ?_, by simp [UnitDescending]⟩
  intro u member
  have e : u = root := by simpa using member
  simp [e, level]

private theorem UnitDescending.tail {rank : Int → Int} {u : Int} {rest : List Int}
    (ordered : UnitDescending rank (u :: rest)) : UnitDescending rank rest := by
  cases rest with
  | nil => trivial
  | cons v remaining => exact ordered.2

theorem RankedStack.pop {rows : Array (Array Int)} {left right base distance cursor path : Array Int}
    (ranked : RankedStack base distance path) (shape : DfsStack rows left right distance cursor path)
    (nonempty : 0 < path.size) :
    RankedStack base (Cpp.set distance (Cpp.back path) (-1)) path.pop := by
  let u := Cpp.back path
  have split := reverse_pop path nonempty
  have top : u ∈ path.toList.reverse := by rw [split]; simp [u]
  obtain ⟨u0, ub⟩ := shape.path.bounds u top
  have inside : u.toNat < distance.size := by simpa [shape.size] using ub
  have unique := shape.levels.nodup
  rw [split] at unique
  refine ⟨levels_only_cleared base distance u u0 inside ranked.keepsLabels, ?_, ?_⟩
  · intro w member
    have belongs : w ∈ path.toList.reverse := by rw [split]; exact List.mem_cons_of_mem _ member
    have w0 := (shape.path.bounds w belongs).1
    have different : w ≠ u := by
      intro e
      rw [e] at member
      exact (List.nodup_cons.mp unique).1 member
    change 0 ≤ (Cpp.set distance u (-1))[w.toNat]!
    rw [getElemBang_set distance u (-1) w.toNat inside, if_neg (by omega : w.toNat ≠ u.toNat)]
    exact ranked.live w belongs
  · have old := ranked.consecutive
    rw [split] at old
    exact old.tail

theorem RankedStack.push {base distance path : Array Int} (ranked : RankedStack base distance path)
    (nonempty : 0 < path.size) (u : Int) (u0 : 0 ≤ u) (head0 : 0 ≤ Cpp.back path)
    (level : Cpp.get distance u = Cpp.get distance (Cpp.back path) + 1) :
    RankedStack base distance (path.push u) := by
  have head : Cpp.back path ∈ path.toList.reverse := by rw [reverse_pop path nonempty]; simp
  have headLive := ranked.live _ head
  have uLive : 0 ≤ Cpp.get distance u := by omega
  have headSame := (ranked.keepsLabels _ head0).resolve_left (by omega)
  have same := (ranked.keepsLabels u u0).resolve_left (by omega)
  have added : (path.push u).toList.reverse = u :: path.toList.reverse := by simp
  refine ⟨ranked.keepsLabels, ?_, ?_⟩
  · intro w member
    rw [added, List.mem_cons] at member
    rcases member with rfl | earlier
    · exact uLive
    · exact ranked.live _ earlier
  · have before := ranked.consecutive
    have eq : Cpp.get base u = Cpp.get base (Cpp.back path) + 1 := by
      rw [← same, ← headSame]
      exact level
    rw [added, reverse_pop path nonempty] at ⊢
    exact ⟨eq, by simpa only [reverse_pop path nonempty] using before⟩

theorem RankedStack.head_rank {base distance path : Array Int} (ranked : RankedStack base distance path)
    (nonempty : 0 < path.size) (head0 : 0 ≤ Cpp.back path) {k : Int}
    (found : Cpp.get distance (Cpp.back path) + 1 = k) :
    ∀ u, path.toList.reverse.head? = some u → Cpp.get base u + 1 = k := by
  intro u atHead
  rw [reverse_pop path nonempty] at atHead
  obtain rfl := Option.some.inj atHead
  have member : Cpp.back path ∈ path.toList.reverse := by rw [reverse_pop path nonempty]; simp
  have live := ranked.live _ member
  have same := (ranked.keepsLabels _ head0).resolve_left (by omega)
  rwa [same] at found

end Proofs.BipartiteMatching

open Std.Do Proofs.Cpp Proofs.Cpp.Gen

namespace Proofs.BipartiteMatching

def KeepsBfsLabels (base distance : Array Int) : Prop :=
  ∀ u, 0 ≤ u → Cpp.get distance u = -1 ∨ Cpp.get distance u = Cpp.get base u

private theorem ranked_flip (rows : Array (Array Int)) (path left right distance base : Array Int)
    (free shortest : Int) (t0 : Nat)
    (chain : StackChain (Adjacent rows) left right.size path.toList.reverse free) (unique : path.toList.Nodup)
    (valid : InverseExcept (Adjacent rows) left right (-1)) (unused : Cpp.get right free = -1)
    (distSize : distance.size = left.size) (ranks : RankedStack base distance path)
    (endRank : ∀ u, path.toList.reverse.head? = some u → Cpp.get base u + 1 = shortest) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.bipartite_matching_detail.flip_path path free left right distance
    ⦃⇓ out _ => ⌜ArrayRankEffect left right out.1 out.2.1 (Cpp.get base) shortest ∧
      KeepsBfsLabels base out.2.2⌝⦄ := by
  obtain ⟨out, c, run, rewired, _⟩ := run_of_triple (flip_path_pairs path left right distance free t0 chain unique)
  refine triple_of_run out c run ?_
  rw [rewired]
  have active (u : Int) (member : u ∈ path.toList.reverse) : 0 ≤ Cpp.get base u := by
    have live := ranks.live u member
    have u0 := (chain.left_bounds u member).1
    have same := (ranks.keepsLabels u u0).resolve_left (by omega)
    exact same ▸ live
  refine ⟨chain.rank_effect right distance valid unused (Cpp.get base) shortest ranks.consecutive endRank active, ?_⟩
  intro u u0
  rw [chain.flip_retains_labels right distance distSize u u0]
  split
  · exact Or.inl rfl
  · exact ranks.keepsLabels u u0

def AugmentRankPost (left right base : Array Int) (shortest : Int) (out : AugmentOutput) : Prop :=
  ArrayRankEffect left right out.2.1 out.2.2.1 (Cpp.get base) shortest ∧ KeepsBfsLabels base out.2.2.2.1

theorem augment_rank_effect (rows : Array (Array Int)) (left right base distance cursor path : Array Int)
    (start shortest : Int) (t0 : Nat) (rowSize : rows.size = left.size) (distSize : distance.size = left.size)
    (bounds : RowBounds rows right.size) (initial : ValidCursor rows cursor)
    (matchingInput : InverseExcept (Adjacent rows) left right (-1))
    (startValid : 0 ≤ start ∧ start.toNat < left.size) (startFree : Cpp.get left start = -1)
    (startLevel : Cpp.get distance start = 0) (enough : 3 * Unscanned rows cursor + 1 < Cpp.fuel)
    (labels : KeepsBfsLabels base distance) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.bipartite_matching_detail.augment start shortest rows left right distance cursor path
    ⦃⇓ out _ => ⌜AugmentRankPost left right base shortest out⌝⦄ := by
  have flip (path left right distance : Array Int) (free : Int) (t0 : Nat)
      (chain : StackChain (Adjacent rows) left right.size path.toList.reverse free) (unique : path.toList.Nodup)
      (valid : InverseExcept (Adjacent rows) left right (-1)) (unused : Cpp.get right free = -1)
      (distSize : distance.size = left.size) (ranks : RankedStack base distance path)
      (endRank : ∀ u, path.toList.reverse.head? = some u → Cpp.get base u + 1 = shortest) :=
    ranked_flip rows path left right distance base free shortest t0 chain unique valid unused distSize ranks endRank
  mvcgen [cp.bipartite_matching_detail.augment, flip]
  case vc1.inv =>
    exact ⟨fun ⟨ret, ll, rr, d, c, stack⟩ _ => ⌜ret = none ∧ ll = left ∧ rr = right ∧
      DfsStack rows left right d c stack ∧ RankedStack base d stack⌝,
      fun ⟨ret, ll, rr, d, c, stack⟩ _ => ⌜AugmentRankPost left right base shortest
        (ret.getD (false, ll, rr, d, c, stack))⌝,
      fun ⟨_, _, _, _, c, stack⟩ => AugmentBudget rows c stack⟩
  all_goals simp +zetaDelta at *
  case vc2.step.isTrue =>
    obtain ⟨_, rfl, rfl, st, ranked⟩ := ‹_ = none ∧ _›
    exact ⟨ArrayRankEffect.refl _ _ _ _, ranked.keepsLabels⟩
  case vc3.step.isFalse.isTrue =>
    obtain ⟨_, hl, hr, st, ranked⟩ := ‹_ = none ∧ _›
    have pos := Array.size_pos_iff.mpr ‹_ ≠ (([] : List Int).toArray)›
    have bound (c p : Array Int) (hp : 0 < p.size) : AugmentBudget rows c p.pop < AugmentBudget rows c p := by
      have h := budget_pop rows c p hp
      omega
    exact ⟨⟨hl, hr, st.pop pos, ranked.pop st pos⟩, bound _ _ pos⟩
  case vc4.chain =>
    obtain ⟨_, hl, hr, st, _⟩ := ‹_ = none ∧ _›
    rw [hl, hr]
    have pos := Array.size_pos_iff.mpr ‹_ ≠ (([] : List Int).toArray)›
    obtain ⟨v0, vb, ve⟩ := st.read pos rowSize bounds ‹_ ≠ Cpp.size _›
    exact st.path.close _ _ _ (reverse_pop _ pos) ⟨v0, vb⟩ ve
  case vc5.unique =>
    obtain ⟨_, _, _, st, _⟩ := ‹_ = none ∧ _›
    have h := st.levels.nodup.reverse
    simp only [List.reverse_reverse] at h
    exact h.imp (fun h e => h (Eq.symm e))
  case vc6.valid =>
    obtain ⟨_, hl, hr, _, _⟩ := ‹_ = none ∧ _›
    simpa [hl, hr] using matchingInput
  case vc7.unused =>
    exact (show _ = -1 ∧ _ from ‹_ = -1 ∧ _›).1
  case vc8.distSize =>
    obtain ⟨_, hl, _, st, _⟩ := ‹_ = none ∧ _›
    simpa [hl] using st.size
  case vc9.ranks =>
    obtain ⟨_, _, _, _, ranked⟩ := ‹_ = none ∧ _›
    exact ranked
  case vc10.endRank =>
    obtain ⟨_, _, _, st, ranked⟩ := ‹_ = none ∧ _›
    have pos := Array.size_pos_iff.mpr ‹_ ≠ (([] : List Int).toArray)›
    have front (path : Array Int) (hp : 0 < path.size) : Cpp.back path ∈ path.toList.reverse := by
      rw [reverse_pop path hp]
      simp
    have top0 := (st.path.bounds _ (front _ pos)).1
    have h := ranked.head_rank pos top0 (show _ = -1 ∧ _ from ‹_ = -1 ∧ _›).2
    simpa using h
  case vc11.step.isFalse.isFalse.isTrue.post.success =>
    obtain ⟨_, hl, hr, _, _⟩ := ‹_ = none ∧ _›
    obtain ⟨effect, keep⟩ := ‹ArrayRankEffect _ _ _ _ _ _ ∧ _›
    rw [hl, hr] at effect
    exact ⟨effect, keep⟩
  case vc12.step.isFalse.isFalse.isFalse.isTrue =>
    rename_i guard
    obtain ⟨_, hl, hr, st, ranked⟩ := ‹_ = none ∧ _›
    have pos := Array.size_pos_iff.mpr ‹_ ≠ (([] : List Int).toArray)›
    obtain ⟨ok, scanned⟩ := st.scan pos rowSize ‹_ ≠ Cpp.size _›
    obtain ⟨v0, vb, ve⟩ := st.read pos rowSize bounds ‹_ ≠ Cpp.size _›
    obtain ⟨top0, _, _, _⟩ := st.scan_bounds pos rowSize ‹_ ≠ Cpp.size _›
    rw [hr] at guard ⊢
    have target0 := (matchingInput.backward _ vb).resolve_left (by omega)
    have mate0 := (target0.resolve_left guard.1.1).1
    refine ⟨⟨hl, rfl, ?_, ranked.push pos _ mate0 top0 guard.2⟩, ?_⟩
    · exact st.push pos ok matchingInput _ v0 vb guard.1.1 ve (by rw [guard.2]; exact Int.lt_add_one_of_le (le_refl _))
    · have bound (p : Array Int) (v : Int) {before after : Array Int}
          (delta : Unscanned rows after + 1 = Unscanned rows before) :
          AugmentBudget rows after (p.push v) < AugmentBudget rows before p := by
        have h := budget_scan_push rows v (path := p) delta
        omega
      exact bound _ _ scanned
  case vc13.step.isFalse.isFalse.isFalse.isFalse =>
    obtain ⟨_, hl, hr, st, ranked⟩ := ‹_ = none ∧ _›
    have pos := Array.size_pos_iff.mpr ‹_ ≠ (([] : List Int).toArray)›
    obtain ⟨ok, scanned⟩ := st.scan pos rowSize ‹_ ≠ Cpp.size _›
    refine ⟨⟨hl, hr, ⟨st.size, ok, st.path, st.levels⟩, ranked⟩, ?_⟩
    have bound (p : Array Int) {before after : Array Int}
        (delta : Unscanned rows after + 1 = Unscanned rows before) :
        AugmentBudget rows after p < AugmentBudget rows before p := by
      have h := budget_scan_stay rows (path := p) delta
      omega
    exact bound _ scanned
  case vc14.pre =>
    exact ⟨⟨⟨distSize, initial, OpenStack.root startValid startFree, by simp [DescendingLevels]⟩,
      RankedStack.root _ _ _ labels startLevel⟩, by simpa [AugmentBudget] using enough⟩
  case vc15.post.success.h_1 =>
    rename_i eq ticks result
    simpa [eq] using result
  case vc16.post.success.h_2 =>
    rename_i eq ticks result
    simpa [eq] using result

end Proofs.BipartiteMatching

open Std.Do Proofs.Cpp Proofs.Cpp.Gen

namespace Proofs.BipartiteMatching

private theorem valid_zero_cursor (rows : Array (Array Int)) : ValidCursor rows (Cpp.replicate (Cpp.size rows) 0) := by
  have hs : (Cpp.replicate (Cpp.size rows) 0 : Array Int).size = rows.size := by simp [Cpp.replicate, Cpp.size]
  refine ⟨hs, fun i hi => ?_⟩
  rw [getElem!_pos _ i (hs ▸ hi)]
  simp [Cpp.replicate]

private theorem unscanned_le (rows : Array (Array Int)) (cursor : Array Int) :
    Unscanned rows cursor ≤ EdgeCount rows := Nat.sub_le _ _

private theorem phase_progress (i : Int) (n : Nat) (h0 : 0 ≤ i) (hi : i < n) :
    0 ≤ i + 1 ∧ i + 1 ≤ n ∧ n - (i + 1).toNat < n - i.toNat := by omega

private theorem phase_call_index (i : Int) (n : Nat) (h0 : 0 ≤ i) (hi : i < n) :
    i.toNat < n := by omega

theorem augment_phase_rank_effect (rows : Array (Array Int)) (shortest : Int)
    (left right distance cursor path : Array Int) (t0 : Nat)
    (rowSize : rows.size = left.size) (distSize : distance.size = left.size) (bounds : RowBounds rows right.size)
    (matchingInput : InverseExcept (Adjacent rows) left right (-1))
    (outerFuel : rows.size < Cpp.fuel) (innerFuel : 3 * EdgeCount rows + 1 < Cpp.fuel) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.bipartite_matching_detail.augment_phase rows shortest left right distance cursor path
    ⦃⇓ out _ => ⌜ArrayRankEffect left right out.1 out.2.1 (Cpp.get distance) shortest ∧ KeepsBfsLabels distance out.2.2.1⌝⦄ := by
  have augment (u : Int) (l r d c p : Array Int) (t : Nat)
      (lSize : l.size = left.size) (rSize : r.size = right.size) (dSize : d.size = left.size)
      (cur : ValidCursor rows c) (inv : InverseExcept (Adjacent rows) l r (-1))
      (start : 0 ≤ u ∧ u.toNat < rows.size) (free : Cpp.get l u = -1) (startLevel : Cpp.get d u = 0)
      (labels : KeepsBfsLabels distance d) :
      ⦃fun c0 => ⌜c0 = t⌝⦄ cp.bipartite_matching_detail.augment u shortest rows l r d c p
      ⦃⇓ out endTick => ⌜AugmentPost rows l r c out t endTick ∧ AugmentRankPost l r distance shortest out⌝⦄ := by
    have rowSize' := rowSize.trans lSize.symm
    have distSize' := dSize.trans lSize.symm
    have bounds' : RowBounds rows r.size := by simpa [rSize] using bounds
    have start' : 0 ≤ u ∧ u.toNat < l.size := ⟨start.1, by simpa [lSize, ← rowSize] using start.2⟩
    have enough : 3 * Unscanned rows c + 1 < Cpp.fuel := by have := unscanned_le rows c; omega
    obtain ⟨out, ticks, run, ordinary⟩ := run_of_triple
      (augment_spec rows l r d c p u shortest t rowSize' distSize' bounds' cur inv start' free enough)
    obtain ⟨other, moreTicks, sameRun, effect⟩ := run_of_triple
      (augment_rank_effect rows l r distance d c p u shortest t rowSize' distSize' bounds' cur inv start' free startLevel enough labels)
    rw [run] at sameRun
    have same : out = other := (Prod.mk.inj (Option.some.inj sameRun)).1
    exact triple_of_run out ticks run ⟨ordinary, same.symm ▸ effect⟩
  mvcgen [cp.bipartite_matching_detail.augment_phase, augment]
  case vc1.inv =>
    exact ⟨fun ⟨l, r, d, c, p, u⟩ _ => ⌜PhaseArrays rows left right (l,r,d,c,p) ∧
        0 ≤ u ∧ u.toNat ≤ rows.size ∧
        ArrayRankEffect left right l r (Cpp.get distance) shortest ∧ KeepsBfsLabels distance d⌝,
      fun ⟨l, r, d, _, _, _⟩ _ => ⌜ArrayRankEffect left right l r (Cpp.get distance) shortest ∧ KeepsBfsLabels distance d⌝,
      fun ⟨_, _, _, _, _, u⟩ => rows.size - u.toNat⟩
  all_goals simp +zetaDelta [Cpp.size] at *
  case vc2.step.isTrue =>
    obtain ⟨shape, pos, upper, effect, labs⟩ := ‹PhaseArrays rows left right _ ∧ _›
    exact ⟨effect, labs⟩
  case vc3.step.isFalse.isTrue =>
    obtain ⟨shape, pos, upper, effect, labs⟩ := ‹PhaseArrays rows left right _ ∧ _›
    have pending := of_decide_eq_true ‹decide (_ < _) = true›
    have progress := phase_progress _ _ pos pending
    exact ⟨⟨shape, progress.1, progress.2.1, effect, labs⟩, progress.2.2⟩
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
  case vc11.startLevel =>
    exact (show _ ∧ _ from ‹_ ∧ _›).2
  case vc12.labels =>
    obtain ⟨_, _, _, _, labels⟩ := ‹PhaseArrays rows left right _ ∧ _›
    exact labels
  case vc13.step.isFalse.isFalse.post.success =>
    obtain ⟨shape, pos, upper, effect, labs⟩ := ‹PhaseArrays rows left right _ ∧ _›
    obtain ⟨normal, change⟩ := ‹AugmentPost _ _ _ _ _ _ _ ∧ _›
    obtain ⟨valid, matchingOut, lSize, rSize, cardinal, work, dSize⟩ := normal
    obtain ⟨change, labels⟩ := change
    have pending := of_decide_eq_true ‹decide (_ < _) = true›
    have progress := phase_progress _ _ pos pending
    have hcount := shape.cardinality
    refine ⟨⟨⟨lSize.trans shape.leftSize, rSize.trans shape.rightSize, dSize.trans shape.leftSize,
      valid, matchingOut, ?_⟩, progress.1, progress.2.1, effect.trans change, labels⟩, progress.2.2⟩
    split at cardinal
    · exact hcount.trans (by rw [cardinal]; exact Nat.le_succ _)
    · rwa [cardinal.1]
  case vc14.pre =>
    have slots := valid_zero_cursor rows
    simp only [Cpp.size] at slots
    exact ⟨⟨⟨rfl, rfl, distSize, slots, matchingInput, le_rfl⟩,
      ArrayRankEffect.refl _ _ _ _, fun _ _ => Or.inr rfl⟩, outerFuel⟩
  case vc15.post.success =>
    assumption

end Proofs.BipartiteMatching

open Proofs.Cpp
namespace Proofs.BipartiteMatching

/-- If a right mate at the end of the phase equals its original mate,
it retained that mate throughout the phase. -/
theorem ArrayRankEffect.stable_right {a b c r s t : Array Int} {rank : Int → Int} {k : Int}
    (first : ArrayRankEffect a r b s rank k) (second : ArrayRankEffect b s c t rank k)
    (v : Int) (v0 : 0 ≤ v) (restored : Cpp.get t v = Cpp.get r v) :
    Cpp.get s v = Cpp.get r v := by
  by_cases free : Cpp.get r v = -1
  · exact (second.oldExit v v0 (restored.trans free)).trans free.symm
  · by_contra different
    have changed : Cpp.get t v ≠ Cpp.get s v := fun e => different (e.symm.trans restored)
    have earlier := first.newPartner v v0 different
    have same := second.newPartner v v0 changed
    have occupied : Cpp.get s v ≠ -1 := by
      have := earlier.1
      omega
    have lower := earlier.2.2
    have upper := same.2.2
    rw [if_neg free] at lower
    rw [if_neg occupied, restored] at upper
    omega

theorem StackChain.left_projection_flip {rows : Array (Array Int)} {left : Array Int} {n : Nat}
    {nodes : List Int} {free : Int} (chain : StackChain (Adjacent rows) left n nodes free) :
    (flipPairs left nodes free).map Prod.fst = nodes := by
  induction chain with
  | done => rfl
  | step _ _ _ _ ih => simp [flipPairs, ih]

/-- The left mate of each stack vertex changes when the path is flipped. -/
theorem StackChain.flip_changes_left {rows : Array (Array Int)} {left : Array Int} {nodes : List Int} {free : Int}
    (right distance : Array Int) (chain : StackChain (Adjacent rows) left right.size nodes free)
    (valid : InverseExcept (Adjacent rows) left right (-1)) (unused : Cpp.get right free = -1)
    (rank : Int → Int) (levels : UnitDescending rank nodes) (u : Int) (member : u ∈ nodes) :
    Cpp.get (applyFlipPairs (flipPairs left nodes free) (left,right,distance)).1 u ≠ Cpp.get left u := by
  rw [applyFlipPairs.left_read]
  let writes := flipPairs left nodes free
  have safe : ∀ p ∈ writes, 0 ≤ p.1 ∧ p.1.toNat < left.size := by
    intro p present
    apply chain.left_bounds
    rw [← chain.left_projection_flip]
    exact List.mem_map.mpr ⟨p, present, rfl⟩
  rcases writeSlots.changed_or_original writes left u (chain.left_bounds u member).1 safe with assigned | notWritten
  · obtain ⟨v, step, read⟩ := assigned
    rw [read]
    intro stable
    obtain ⟨_, source⟩ := chain.assignment_source rank levels step
    have rb := chain.right_bounds (u,v) step
    obtain ⟨u0, ub⟩ := chain.left_bounds u member
    have owner (a : Int) (belongs : a ∈ nodes) (lookup : Cpp.get left a = v) : Cpp.get right v = a := by
      obtain ⟨a0, bound⟩ := chain.left_bounds a belongs
      rcases valid.forward a.toNat bound with impossible | ⟨_, _, _, h, _⟩
      · change Cpp.get left a = -1 at impossible
        have nonnegative : 0 ≤ v := rb.1
        omega
      · change right[(Cpp.get left a).toNat]! = (a.toNat : Int) at h
        rw [lookup, Int.toNat_of_nonneg a0] at h
        exact h
    have now := owner u member stable.symm
    rcases source with ⟨_, rfl⟩ | ⟨child, atPath, different, former, _⟩
    · omega
    · exact different (now.symm.trans (owner child atPath former))
  · have attached : u ∈ writes.map Prod.fst := by simpa [writes, chain.left_projection_flip] using member
    obtain ⟨⟨a,v⟩, entry, eq⟩ := List.mem_map.mp attached
    change a = u at eq
    subst a
    exact (notWritten.1 v entry).elim

end Proofs.BipartiteMatching

open Proofs.Cpp
namespace Proofs.BipartiteMatching

structure ProtectedGraph where
  rows : Array (Array Int)
  right : Array Int
  base : Array Int
  k : Int
  leftVisible : Int → Prop
  rightVisible : Int → Prop

def ProtectedGraph.link (g : ProtectedGraph) (u w : Int) : Prop :=
  0 ≤ u ∧ 0 ≤ w ∧ g.leftVisible u ∧ g.leftVisible w ∧
    0 ≤ Cpp.get g.base u ∧ Cpp.get g.base w = Cpp.get g.base u + 1 ∧ Cpp.get g.base w < g.k ∧
    ∃ v ∈ (Cpp.get g.rows u).toList, g.rightVisible v ∧ Cpp.get g.right v = w

def ProtectedGraph.exit (g : ProtectedGraph) (u : Int) : Prop :=
  0 ≤ u ∧ g.leftVisible u ∧ 0 ≤ Cpp.get g.base u ∧ Cpp.get g.base u + 1 = g.k ∧
    ∃ v ∈ (Cpp.get g.rows u).toList, g.rightVisible v ∧ Cpp.get g.right v = -1

def ProtectedGraph.readLink (g : ProtectedGraph) (cursor : Array Int) (u w : Int) : Prop :=
  ∃ v, g.rightVisible v ∧ SeenRight g.rows cursor u v ∧ Cpp.get g.right v = w

def ProtectedGraph.readExit (g : ProtectedGraph) (cursor : Array Int) (u : Int) : Prop :=
  g.readLink cursor u (-1)

abbrev ProtectedGraph.certificate (g : ProtectedGraph) (distance cursor : Array Int) (stack : List Int) :=
  DfsCertificate g.link (g.readLink cursor) g.exit (g.readExit cursor) (DeadVertex distance) stack

def ProtectedGraph.sameRight (g : ProtectedGraph) (r : Array Int) : Prop :=
  ∀ v, g.rightVisible v → Cpp.get r v = Cpp.get g.right v

theorem ProtectedGraph.suffix_in_scope (g : ProtectedGraph) {u : Int} (suffix : LayerSuffix g.link g.exit u) :
    g.leftVisible u := by
  cases suffix with
  | finish last => exact last.2.1
  | next edge _ => exact edge.2.2.1

theorem ProtectedGraph.certificate_seed (g : ProtectedGraph) (stack : List Int) :
    g.certificate g.base (Cpp.replicate (Cpp.size g.rows) 0) stack := by
  have zeroGet (u : Int) : Cpp.get (Cpp.replicate (Cpp.size g.rows) (0 : Int)) u = 0 := by
    change (Array.replicate (Cpp.size g.rows).toNat (0 : Int))[u.toNat]! = _
    by_cases inside : u.toNat < (Array.replicate (Cpp.size g.rows).toNat (0 : Int)).size
    · rw [getElem!_pos (Array.replicate _ (0 : Int)) _ inside]; simp
    · rw [getElem!_neg (Array.replicate _ (0 : Int)) _ inside]; rfl
  have unseen (u w : Int) : ¬ g.readLink (Cpp.replicate (Cpp.size g.rows) 0) u w := by
    rintro ⟨v, _, ⟨i, _, contradiction, _⟩, _⟩
    rw [zeroGet] at contradiction
    omega
  refine ⟨?_, fun u h => (unseen u (-1) h).elim, fun u w h => (unseen u w h).elim⟩
  intro u dead suffix
  cases suffix with
  | finish last =>
    have reg := last.2.2.1
    have label := dead.2
    omega
  | next edge _ =>
    have reg := edge.2.2.2.2.1
    have label := dead.2
    omega

theorem DeadVertex.cleared_eq {distance : Array Int} {u : Int} (u0 : 0 ≤ u) (bound : u.toNat < distance.size) :
    DeadVertex (Cpp.set distance u (-1)) = (fun v => DeadVertex distance v ∨ v = u) := by
  funext v
  apply propext
  constructor
  · rintro ⟨v0, value⟩
    rcases (vertex_cleared _ _ _ u0 v0 bound).mp value with old | new
    · exact Or.inl ⟨v0, old⟩
    · exact Or.inr new
  · rintro (⟨v0, old⟩ | rfl)
    · exact ⟨v0, (vertex_cleared _ _ _ u0 v0 bound).mpr (Or.inl old)⟩
    · exact ⟨u0, (vertex_cleared _ _ _ u0 u0 bound).mpr (Or.inr rfl)⟩

theorem ProtectedGraph.exhausted {g : ProtectedGraph} {distance cursor : Array Int} {u : Int} {rest : List Int}
    (certificate : g.certificate distance cursor (u :: rest))
    (unique : (u :: rest).Nodup) (u0 : 0 ≤ u) (bound : u.toNat < distance.size)
    (live : Cpp.get distance u ≠ -1)
    (finished : Cpp.get cursor u = Cpp.size (Cpp.get g.rows u)) :
    g.certificate (Cpp.set distance u (-1)) cursor rest := by
  unfold ProtectedGraph.certificate
  rw [DeadVertex.cleared_eq u0 bound]
  apply DfsCertificate.exhausted certificate unique (fun h => live h.2)
  · intro terminal
    obtain ⟨_, _, _, _, v, edge, visible, free⟩ := terminal
    exact ⟨v, visible, SeenRight.of_full_row finished edge, free⟩
  · intro mate link
    obtain ⟨_, _, _, _, _, _, _, v, edge, visible, found⟩ := link
    exact ⟨v, visible, SeenRight.of_full_row finished edge, found⟩

theorem ProtectedGraph.scanned {g : ProtectedGraph} {distance cursor : Array Int} {top : Int} {before after : List Int}
    (certificate : g.certificate distance cursor before)
    (top0 : 0 ≤ top) (topBound : top.toNat < cursor.size) (prior : 0 ≤ Cpp.get cursor top)
    (pending : (Cpp.get cursor top).toNat < (Cpp.get g.rows top).size)
    (carry : ∀ u v, PendingChild before u v → PendingChild after u v)
    (exit : let v := Cpp.get (Cpp.get g.rows top) (Cpp.get cursor top)
      g.rightVisible v → Cpp.get g.right v = -1 → g.exit top → DeadVertex distance top)
    (child : let v := Cpp.get (Cpp.get g.rows top) (Cpp.get cursor top)
      ∀ mate, g.rightVisible v → Cpp.get g.right v = mate → g.link top mate →
        DeadVertex distance mate ∨ PendingChild after top mate) :
    g.certificate distance (Cpp.set cursor top (Cpp.get cursor top + 1)) after := by
  refine ⟨certificate.dead_end, ?_, ?_⟩
  · intro u ⟨v, marked, seen, free⟩ terminal
    rcases (SeenRight.after_increment top u v top0 terminal.1 topBound prior pending).mp seen with old | ⟨rfl, rfl⟩
    · exact certificate.examined_exit _ ⟨v, marked, old, free⟩ terminal
    · exact exit marked free terminal
  · intro u mate ⟨v, visible, seen, m⟩ edge
    rcases (SeenRight.after_increment top u v top0 edge.1 topBound prior pending).mp seen with old | ⟨rfl, rfl⟩
    · rcases certificate.examined_child u mate ⟨v, visible, old, m⟩ edge with da | db | active
      · exact Or.inl da
      · exact Or.inr (Or.inl db)
      · exact Or.inr (Or.inr (carry _ _ active))
    · exact Or.inr (child _ visible m edge)

theorem PendingChild.parent_in_stack {stack : List Int} {u v : Int}
    (pending : PendingChild stack u v) : u ∈ stack := by
  obtain ⟨pre, tail, rfl⟩ := pending
  simp

/-- Finishing a path outside the protected vertices preserves the inspection
certificate, even after clearing the search stack. -/
theorem ProtectedGraph.finish_disjoint {g : ProtectedGraph} {before after oldCursor newCursor : Array Int}
    {stack : List Int} (prior : g.certificate before oldCursor stack)
    (disjoint : ∀ u ∈ stack, ¬g.leftVisible u)
    (labels : ∀ u, 0 ≤ u → g.leftVisible u → Cpp.get after u = Cpp.get before u)
    (read : ∀ u v, 0 ≤ u → g.leftVisible u →
      SeenRight g.rows newCursor u v → SeenRight g.rows oldCursor u v) :
    g.certificate after newCursor [] := by
  have dead_same (u : Int) (visible : g.leftVisible u) :
      DeadVertex after u ↔ DeadVertex before u := by
    constructor
    · rintro ⟨u0, dead⟩
      exact ⟨u0, (labels u u0 visible).symm.trans dead⟩
    · rintro ⟨u0, dead⟩
      exact ⟨u0, (labels u u0 visible).trans dead⟩
  refine ⟨?_, ?_, ?_⟩
  · intro u dead suffix
    exact prior.dead_end u ((dead_same u (g.suffix_in_scope suffix)).mp dead) suffix
  · intro u ⟨v, chosen, seen, free⟩ terminal
    have visible := terminal.2.1
    apply (dead_same u visible).mpr
    exact prior.examined_exit u ⟨v, chosen, read u v terminal.1 visible seen, free⟩ terminal
  · intro u w ⟨v, chosen, seen, mate⟩ edge
    have uVisible := edge.2.2.1
    have wVisible := edge.2.2.2.1
    rcases prior.examined_child u w ⟨v, chosen, read u v edge.1 uVisible seen, mate⟩ edge with a | b | pending
    · exact Or.inl ((dead_same u uVisible).mpr a)
    · exact Or.inr (Or.inl ((dead_same w wVisible).mpr b))
    · exact (disjoint u pending.parent_in_stack uVisible).elim

def DescendGuard (distance : Array Int) (k top mate : Int) : Prop :=
  (mate ≠ -1 ∧ Cpp.get distance top + 1 < k) ∧
    Cpp.get distance mate = Cpp.get distance top + 1

theorem ProtectedGraph.scan_step {g : ProtectedGraph} {left right distance cursor path : Array Int}
    {after : List Int} (rowSize : g.rows.size = left.size)
    (matching : g.sameRight right) (shape : DfsStack g.rows left right distance cursor path)
    (ranked : RankedStack g.base distance path) (pos : 0 < path.size)
    (pending : Cpp.get cursor (Cpp.back path) ≠ Cpp.size (Cpp.get g.rows (Cpp.back path)))
    (certificate : g.certificate distance cursor path.toList.reverse)
    (carry : ∀ u v, PendingChild path.toList.reverse u v → PendingChild after u v)
    (notExit : let u := Cpp.back path
      let v := Cpp.get (Cpp.get g.rows u) (Cpp.get cursor u)
      ¬(Cpp.get right v = -1 ∧ Cpp.get distance u + 1 = g.k))
    (descend : let u := Cpp.back path
      let v := Cpp.get (Cpp.get g.rows u) (Cpp.get cursor u)
      DescendGuard distance g.k u (Cpp.get right v) → PendingChild after u (Cpp.get right v)) :
    g.certificate distance
      (Cpp.set cursor (Cpp.back path) (Cpp.get cursor (Cpp.back path) + 1)) after := by
  let u := Cpp.back path
  let v := Cpp.get (Cpp.get g.rows u) (Cpp.get cursor u)
  have atTop : u ∈ path.toList.reverse := by rw [reverse_pop path pos]; simp [u]
  obtain ⟨u0, ub, prior, edgeBound⟩ := shape.scan_bounds pos rowSize pending
  have live := ranked.live _ atTop
  have topSame := (ranked.keepsLabels u u0).resolve_left (by omega)
  apply ProtectedGraph.scanned certificate u0 ub prior edgeBound carry
  · change g.rightVisible v → Cpp.get g.right v = -1 → g.exit u → DeadVertex distance u
    intro visible free terminal
    have reaches : Cpp.get distance u + 1 = g.k := by rw [topSame]; exact terminal.2.2.2.1
    exact (notExit ⟨(matching v visible).trans free, reaches⟩).elim
  · change ∀ mate, g.rightVisible v → Cpp.get g.right v = mate → g.link u mate →
      DeadVertex distance mate ∨ PendingChild after u mate
    intro mate visible assigned edge
    have mate0 := edge.2.1
    have lookup := (matching v visible).trans assigned
    rcases ranked.keepsLabels mate mate0 with dead | same
    · exact Or.inl ⟨mate0, dead⟩
    · right
      rw [← lookup]
      apply descend
      change DescendGuard distance g.k u (Cpp.get right v)
      rw [lookup]
      unfold DescendGuard
      rw [topSame, same]
      have step := edge.2.2.2.2.2.1
      have below := edge.2.2.2.2.2.2.1
      exact ⟨⟨by omega, by omega⟩, by omega⟩

end Proofs.BipartiteMatching

open Std.Do Proofs.Cpp Proofs.Cpp.Gen
namespace Proofs.BipartiteMatching

def ProtectedGraph.sameLeft (g : ProtectedGraph) (l next : Array Int) : Prop :=
  ∀ u, g.leftVisible u → Cpp.get next u = Cpp.get l u

def ProtectedGraph.searchPost (g : ProtectedGraph) (left : Array Int) (start : Int)
    (out : AugmentOutput) : Prop :=
  g.sameLeft left out.2.1 →
    g.certificate out.2.2.2.1 out.2.2.2.2.1 [] ∧
      (g.leftVisible start → DeadVertex out.2.2.2.1 start)

private theorem back_on_stack (path : Array Int) (pos : 0 < path.size) :
    Cpp.back path ∈ path.toList.reverse := by rw [reverse_pop path pos]; simp

private theorem protected_flip (g : ProtectedGraph) (path left right d c : Array Int)
    (start free : Int) (t0 : Nat)
    (chain : StackChain (Adjacent g.rows) left right.size path.toList.reverse free)
    (unique : path.toList.Nodup) (valid : InverseExcept (Adjacent g.rows) left right (-1))
    (unused : Cpp.get right free = -1) (distSize : d.size = left.size)
    (ranked : RankedStack g.base d path) (pos : 0 < path.size)
    (scan : Cpp.get c (Cpp.back path) ≠ Cpp.size (Cpp.get g.rows (Cpp.back path)))
    (rowSize : g.rows.size = left.size) (st : DfsStack g.rows left right d c path)
    (cert : g.certificate d c path.toList.reverse)
    (root : start ∈ path.toList.reverse ∨ DeadVertex d start) :
    ⦃fun t => ⌜t = t0⌝⦄ cp.bipartite_matching_detail.flip_path path free left right d
    ⦃⇓ out _ => ⌜g.searchPost left start (true, out.1, out.2.1, out.2.2,
      Cpp.set c (Cpp.back path) (Cpp.get c (Cpp.back path) + 1), path)⌝⦄ := by
  obtain ⟨out, cost, run, assigned, _⟩ := run_of_triple (flip_path_pairs path left right d free t0 chain unique)
  refine triple_of_run out cost run ?_
  rw [assigned]
  intro stable
  have disjoint (u : Int) (inPath : u ∈ path.toList.reverse) : ¬ g.leftVisible u := by
    intro visible
    exact chain.flip_changes_left right d valid unused (Cpp.get g.base) ranked.consecutive u inPath (stable u visible)
  have labels (u : Int) (u0 : 0 ≤ u) (visible : g.leftVisible u) :
      Cpp.get (applyFlipPairs (flipPairs left path.toList.reverse free) (left, right, d)).2.2 u = Cpp.get d u := by
    rw [chain.flip_retains_labels right d distSize u u0, if_neg (fun member => disjoint u member visible)]
  obtain ⟨u0, ub, cur0, edgeBound⟩ := st.scan_bounds pos rowSize scan
  refine ⟨g.finish_disjoint cert disjoint labels ?_, ?_⟩
  · intro u v nonneg visible seen
    rcases (SeenRight.after_increment _ u v u0 nonneg ub cur0 edgeBound).mp seen with old | ⟨equal, _⟩
    · exact old
    · exact (disjoint _ (back_on_stack path pos) (equal ▸ visible)).elim
  · intro visible
    rcases root with member | ⟨start0, dead⟩
    · exact (disjoint start member visible).elim
    · exact ⟨start0, (labels _ start0 visible).trans dead⟩

private theorem pop_root {start : Int} {d : Array Int} {path : Array Int}
    (pos : 0 < path.size) (u0 : 0 ≤ Cpp.back path) (ub : (Cpp.back path).toNat < d.size)
    (root : start ∈ path.toList.reverse ∨ DeadVertex d start) :
    start ∈ path.pop.toList.reverse ∨ DeadVertex (Cpp.set d (Cpp.back path) (-1)) start := by
  rw [DeadVertex.cleared_eq u0 ub]
  rw [reverse_pop path pos, List.mem_cons] at root
  rcases root with (rfl | rest) | dead
  · exact Or.inr (Or.inr rfl)
  · exact Or.inl rest
  · exact Or.inr (Or.inl dead)

theorem augment_protected (g : ProtectedGraph) (left right distance cursor path : Array Int)
    (start : Int) (t0 : Nat) (rowSize : g.rows.size = left.size) (distSize : distance.size = left.size)
    (bounds : RowBounds g.rows right.size) (initial : ValidCursor g.rows cursor)
    (matchingInput : InverseExcept (Adjacent g.rows) left right (-1))
    (startValid : 0 ≤ start ∧ start.toNat < left.size) (startFree : Cpp.get left start = -1)
    (startLevel : Cpp.get distance start = 0) (enough : 3 * Unscanned g.rows cursor + 1 < Cpp.fuel)
    (labels : KeepsBfsLabels g.base distance) (sameRight : g.sameRight right)
    (initialCert : g.certificate distance cursor []) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.bipartite_matching_detail.augment start g.k g.rows left right distance cursor path
    ⦃⇓ out _ => ⌜g.searchPost left start out⌝⦄ := by
  have flip (p l r d : Array Int) (free : Int) (t : Nat)
      (chain : StackChain (Adjacent g.rows) l r.size p.toList.reverse free) (unique : p.toList.Nodup)
      (valid : InverseExcept (Adjacent g.rows) l r (-1)) (unused : Cpp.get r free = -1)
      (size : d.size = l.size) (ranked : RankedStack g.base d p) :
      ⦃fun tick => ⌜tick = t⌝⦄ cp.bipartite_matching_detail.flip_path p free l r d
      ⦃⇓ out _ => ⌜∀ priorCursor : Array Int, ∀ pos : 0 < p.size,
        ∀ scan : Cpp.get priorCursor (Cpp.back p) ≠ Cpp.size (Cpp.get g.rows (Cpp.back p)),
        ∀ rs : g.rows.size = l.size, ∀ st : DfsStack g.rows l r d priorCursor p,
        g.certificate d priorCursor p.toList.reverse →
        (start ∈ p.toList.reverse ∨ DeadVertex d start) →
        g.searchPost l start (true, out.1, out.2.1, out.2.2,
          Cpp.set priorCursor (Cpp.back p) (Cpp.get priorCursor (Cpp.back p) + 1), p)⌝⦄ := by
    obtain ⟨out, cost, run, _⟩ := run_of_triple (flip_path_pairs p l r d free t chain unique)
    refine triple_of_run out cost run ?_
    intro c pos scan rs st cert root
    obtain ⟨other, otherCost, sameRun, post⟩ := run_of_triple
      (protected_flip g p l r d c start free t chain unique valid unused size ranked pos scan rs st cert root)
    rw [run] at sameRun
    have same := (Prod.mk.inj (Option.some.inj sameRun)).1
    exact same.symm ▸ post
  mvcgen [cp.bipartite_matching_detail.augment, flip]
  case vc1.inv =>
    exact ⟨fun ⟨ret, ll, rr, d, c, stack⟩ _ => ⌜ret = none ∧ ll = left ∧ rr = right ∧
      DfsStack g.rows left right d c stack ∧ RankedStack g.base d stack ∧ g.certificate d c stack.toList.reverse ∧
        (start ∈ stack.toList.reverse ∨ DeadVertex d start)⌝,
      fun ⟨ret, ll, rr, d, c, stack⟩ _ => ⌜g.searchPost left start
        (ret.getD (false, ll, rr, d, c, stack))⌝,
      fun ⟨_, _, _, _, c, stack⟩ => AugmentBudget g.rows c stack⟩
  all_goals simp +zetaDelta at *
  case vc2.step.isTrue =>
    obtain ⟨_, rfl, rfl, _, _, cert, root⟩ := ‹_ = none ∧ _›
    have empty := ‹_ = (([] : List Int).toArray)›
    simp [empty] at cert root
    exact fun _ => ⟨cert, fun _ => root⟩
  case vc3.step.isFalse.isTrue =>
    obtain ⟨_, hl, hr, st, ranked, cert, root⟩ := ‹_ = none ∧ _›
    have pos := Array.size_pos_iff.mpr ‹_ ≠ (([] : List Int).toArray)›
    have bound (c p : Array Int) (hp : 0 < p.size) : AugmentBudget g.rows c p.pop < AugmentBudget g.rows c p := by
      have h := budget_pop g.rows c p hp
      omega
    have front := back_on_stack _ pos
    obtain ⟨u0, ub⟩ := st.path.bounds _ front
    have db := st.size.symm ▸ ub
    have live := ranked.live _ front
    rw [reverse_pop _ pos] at cert
    have unique := st.levels.nodup
    rw [reverse_pop _ pos] at unique
    have nondead : ∀ x : Int, 0 ≤ x → x ≠ -1 := by intro x hx; omega
    exact ⟨⟨hl, hr, st.pop pos, ranked.pop st pos,
      g.exhausted cert unique u0 db (nondead _ live) ‹_ = Cpp.size _›, by simpa using pop_root pos u0 db (by simpa using root)⟩, bound _ _ pos⟩
  case vc4.chain =>
    obtain ⟨_, hl, hr, st, _, _, _⟩ := ‹_ = none ∧ _›
    rw [hl, hr]
    have pos := Array.size_pos_iff.mpr ‹_ ≠ (([] : List Int).toArray)›
    obtain ⟨v0, vb, ve⟩ := st.read pos rowSize bounds ‹_ ≠ Cpp.size _›
    exact st.path.close _ _ _ (reverse_pop _ pos) ⟨v0, vb⟩ ve
  case vc5.unique =>
    obtain ⟨_, _, _, st, _, _, _⟩ := ‹_ = none ∧ _›
    have h := st.levels.nodup.reverse
    simp only [List.reverse_reverse] at h
    exact h.imp (fun h e => h (Eq.symm e))
  case vc6.valid =>
    obtain ⟨_, hl, hr, _, _, _, _⟩ := ‹_ = none ∧ _›
    simpa [hl, hr] using matchingInput
  case vc7.unused =>
    exact (show _ = -1 ∧ _ from ‹_ = -1 ∧ _›).1
  case vc8.size =>
    obtain ⟨_, hl, _, st, _, _, _⟩ := ‹_ = none ∧ _›
    simpa [hl] using st.size
  case vc9.ranked =>
    obtain ⟨_, _, _, _, ranked, _, _⟩ := ‹_ = none ∧ _›
    exact ranked
  case vc10.step.isFalse.isFalse.isTrue.post.success =>
    obtain ⟨_, hl, hr, st, _, cert, root⟩ := ‹_ = none ∧ _›
    have pos := Array.size_pos_iff.mpr ‹_ ≠ (([] : List Int).toArray)›
    have post := ‹∀ priorCursor : Array Int, _›
    have progress := post _ pos ‹_ ≠ Cpp.size _› (by rw [hl]; exact rowSize)
      (by simpa [hl, hr] using st) cert (by simpa using root)
    simpa [hl] using progress
  case vc11.step.isFalse.isFalse.isFalse.isTrue =>
    rename_i notTerminal guard
    obtain ⟨_, hl, hr, st, ranked, cert, root⟩ := ‹_ = none ∧ _›
    have pos := Array.size_pos_iff.mpr ‹_ ≠ (([] : List Int).toArray)›
    obtain ⟨ok, scanned⟩ := st.scan pos rowSize ‹_ ≠ Cpp.size _›
    obtain ⟨v0, vb, ve⟩ := st.read pos rowSize bounds ‹_ ≠ Cpp.size _›
    obtain ⟨top0, _, _, _⟩ := st.scan_bounds pos rowSize ‹_ ≠ Cpp.size _›
    rw [hr] at notTerminal guard ⊢
    have target0 := (matchingInput.backward _ vb).resolve_left (by omega)
    have mate0 := (target0.resolve_left guard.1.1).1
    refine ⟨⟨hl, rfl, ?_, ranked.push pos _ mate0 top0 guard.2, ?_, ?_⟩, ?_⟩
    · exact st.push pos ok matchingInput _ v0 vb guard.1.1 ve (by rw [guard.2]; exact Int.lt_add_one_of_le (le_refl _))
    · apply g.scan_step rowSize sameRight st ranked pos ‹_ ≠ Cpp.size _› cert
      · intro u v child
        simpa using child.push (u := Cpp.get right _)
      · exact fun h => notTerminal h.1 h.2
      · dsimp only
        intro _
        rw [reverse_pop _ pos]
        exact ⟨[], _, rfl⟩
    · rcases root with member | dead
      · exact Or.inl (by simp [member])
      · exact Or.inr dead
    · have bound (p : Array Int) (v : Int) {before after : Array Int}
          (delta : Unscanned g.rows after + 1 = Unscanned g.rows before) :
          AugmentBudget g.rows after (p.push v) < AugmentBudget g.rows before p := by
        have h := budget_scan_push g.rows v (path := p) delta
        omega
      exact bound _ _ scanned
  case vc12.step.isFalse.isFalse.isFalse.isFalse =>
    rename_i notTerminal notChild
    obtain ⟨_, hl, hr, st, ranked, cert, root⟩ := ‹_ = none ∧ _›
    have pos := Array.size_pos_iff.mpr ‹_ ≠ (([] : List Int).toArray)›
    obtain ⟨ok, scanned⟩ := st.scan pos rowSize ‹_ ≠ Cpp.size _›
    rw [hr] at notTerminal notChild
    refine ⟨⟨hl, hr, ⟨st.size, ok, st.path, st.levels⟩, ranked, ?_, root⟩, ?_⟩
    · apply g.scan_step rowSize sameRight st ranked pos ‹_ ≠ Cpp.size _› cert (fun _ _ h => h)
      · exact fun h => notTerminal h.1 h.2
      · exact fun h => (notChild h.1.1 h.1.2 h.2).elim
    have bound (p : Array Int) {before after : Array Int}
        (delta : Unscanned g.rows after + 1 = Unscanned g.rows before) :
        AugmentBudget g.rows after p < AugmentBudget g.rows before p := by
      have h := budget_scan_stay g.rows (path := p) delta
      omega
    exact bound _ scanned
  case vc13.pre =>
    refine ⟨⟨⟨distSize, initial, OpenStack.root startValid startFree, by simp [DescendingLevels]⟩,
      RankedStack.root _ _ _ labels startLevel, ?_⟩, by simpa [AugmentBudget] using enough⟩
    refine ⟨initialCert.dead_end, initialCert.examined_exit, ?_⟩
    intro u v h edge
    rcases initialCert.examined_child u v h edge with a | b | ⟨pre, rest, impossible⟩
    · exact Or.inl a
    · exact Or.inr (Or.inl b)
    · cases pre <;> simp at impossible
  case vc14.post.success.h_1 =>
    rename_i eq ticks result
    simpa [eq] using result
  case vc15.post.success.h_2 =>
    rename_i eq ticks result
    simpa [eq] using result

end Proofs.BipartiteMatching

open Std.Do Proofs.Cpp Proofs.Cpp.Gen
namespace Proofs.BipartiteMatching

structure ProtectedGraph.Cover (g : ProtectedGraph) (left : Array Int) : Prop where
  rights : ∀ v, g.rightVisible v → 0 ≤ v ∧ v.toNat < g.right.size
  lefts : ∀ u, g.leftVisible u → 0 ≤ u ∧ u.toNat < left.size ∧
    (Cpp.get left u = -1 ∨ ∃ v, g.rightVisible v ∧ Cpp.get g.right v = u)

theorem ProtectedGraph.stable_prefix {g : ProtectedGraph} {left middle out r finalRight : Array Int}
    (cover : g.Cover left)
    (first : ArrayRankEffect left g.right middle r (Cpp.get g.base) g.k)
    (second : ArrayRankEffect middle r out finalRight (Cpp.get g.base) g.k)
    (before : InverseExcept (Adjacent g.rows) left g.right (-1))
    (middleValid : InverseExcept (Adjacent g.rows) middle r (-1)) (size : r.size = g.right.size)
    (stayLeft : g.sameLeft left out) (stayRight : g.sameRight finalRight) :
    g.sameLeft left middle ∧ g.sameRight r := by
  have sameRight : g.sameRight r := fun v visible =>
    first.stable_right second v (cover.rights v visible).1 (stayRight v visible)
  have reciprocal {a b : Array Int} (valid : InverseExcept (Adjacent g.rows) a b (-1))
      {u v : Int} (u0 : 0 ≤ u) (v0 : 0 ≤ v) (vb : v.toNat < b.size)
      (atRight : Cpp.get b v = u) : Cpp.get a u = v := by
    rcases valid.backward v.toNat vb with impossible | free | ⟨_, _, mate⟩
    · omega
    · change Cpp.get b v = -1 at free
      omega
    · change Cpp.get a (Cpp.get b v) = (v.toNat : Int) at mate
      rwa [atRight, Int.toNat_of_nonneg v0] at mate
  refine ⟨?_, sameRight⟩
  intro u visible
  obtain ⟨u0, _, free | ⟨v, belongs, atRight⟩⟩ := cover.lefts u visible
  · exact (second.oldRoot u u0 ((stayLeft u visible).trans free)).trans free.symm
  · obtain ⟨v0, vb⟩ := cover.rights v belongs
    exact (reciprocal middleValid u0 v0 (size.symm ▸ vb) ((sameRight v belongs).trans atRight)).trans
      (reciprocal before u0 v0 vb atRight).symm

def ProtectedGraph.processed (g : ProtectedGraph) (left distance cursor : Array Int) (before : Int) : Prop :=
  g.certificate distance cursor [] ∧
    ∀ u, g.leftVisible u → Cpp.get left u = -1 → u < before → DeadVertex distance u

private theorem earlier_or_current (g : ProtectedGraph) (left d : Array Int) (i : Int)
    (past : ∀ u, g.leftVisible u → Cpp.get left u = -1 → u < i → DeadVertex d u)
    (current : g.leftVisible i → Cpp.get left i = -1 → DeadVertex d i) :
    ∀ u, g.leftVisible u → Cpp.get left u = -1 → u < i + 1 → DeadVertex d u := by
  intro u visible free below
  by_cases earlier : u < i
  · exact past u visible free earlier
  · have eq : u = i := by omega
    subst u
    exact current visible free

theorem augment_phase_protected (g : ProtectedGraph)
    (left cursor path : Array Int) (t0 : Nat)
    (rowSize : g.rows.size = left.size) (distSize : g.base.size = left.size) (bounds : RowBounds g.rows g.right.size)
    (matchingInput : InverseExcept (Adjacent g.rows) left g.right (-1))
    (cover : g.Cover left)
    (freeLevel : ∀ u, 0 ≤ u → u.toNat < left.size → Cpp.get left u = -1 → Cpp.get g.base u = 0)
    (outerFuel : g.rows.size < Cpp.fuel) (innerFuel : 3 * EdgeCount g.rows + 1 < Cpp.fuel) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.bipartite_matching_detail.augment_phase g.rows g.k left g.right g.base cursor path
    ⦃⇓ out _ => ⌜g.sameLeft left out.1 → g.sameRight out.2.1 →
      g.processed left out.2.2.1 out.2.2.2.1 (Cpp.size g.rows)⌝⦄ := by
  have augment (u : Int) (l r d c p : Array Int) (t : Nat)
      (lSize : l.size = left.size) (rSize : r.size = g.right.size) (dSize : d.size = left.size)
      (cur : ValidCursor g.rows c) (inv : InverseExcept (Adjacent g.rows) l r (-1))
      (start : 0 ≤ u ∧ u.toNat < g.rows.size) (free : Cpp.get l u = -1) (startLevel : Cpp.get d u = 0)
      (labels : KeepsBfsLabels g.base d) :
      ⦃fun c0 => ⌜c0 = t⌝⦄ cp.bipartite_matching_detail.augment u g.k g.rows l r d c p
      ⦃⇓ out endTick => ⌜AugmentPost g.rows l r c out t endTick ∧ AugmentRankPost l r g.base g.k out ∧
        KeepsBfsLabels d out.2.2.2.1 ∧
        (g.sameRight r → g.certificate d c [] → g.searchPost l u out)⌝⦄ := by
    have rowSize' := rowSize.trans lSize.symm
    have distSize' := dSize.trans lSize.symm
    have bounds' : RowBounds g.rows r.size := by simpa [rSize] using bounds
    have start' : 0 ≤ u ∧ u.toNat < l.size := ⟨start.1, by simpa [lSize, ← rowSize] using start.2⟩
    have enough : 3 * Unscanned g.rows c + 1 < Cpp.fuel := by have := unscanned_le g.rows c; omega
    obtain ⟨out, ticks, run, ordinary⟩ := run_of_triple
      (augment_spec g.rows l r d c p u g.k t rowSize' distSize' bounds' cur inv start' free enough)
    obtain ⟨other, moreTicks, sameRun, effect⟩ := run_of_triple
      (augment_rank_effect g.rows l r g.base d c p u g.k t rowSize' distSize' bounds' cur inv start' free startLevel enough labels)
    rw [run] at sameRun
    have same : out = other := (Prod.mk.inj (Option.some.inj sameRun)).1
    obtain ⟨stableOut, stableTicks, stableRun, stable⟩ := run_of_triple
      (augment_rank_effect g.rows l r d d c p u g.k t rowSize' distSize' bounds' cur inv start' free startLevel enough
        (fun _ _ => Or.inr rfl))
    rw [run] at stableRun
    have equalStable : out = stableOut := (Prod.mk.inj (Option.some.inj stableRun)).1
    refine triple_of_run out ticks run ⟨ordinary, same.symm ▸ effect, equalStable.symm ▸ stable.2, ?_⟩
    intro sameRight certificate
    obtain ⟨protectedOut, protectedTicks, protectedRun, protection⟩ := run_of_triple
      (augment_protected g l r d c p u t rowSize' distSize' bounds' cur inv start' free startLevel enough
        labels sameRight certificate)
    rw [run] at protectedRun
    have equalProtected : out = protectedOut := (Prod.mk.inj (Option.some.inj protectedRun)).1
    exact equalProtected.symm ▸ protection
  mvcgen [cp.bipartite_matching_detail.augment_phase, augment]
  case vc1.inv =>
    exact ⟨fun ⟨l, r, d, c, p, u⟩ _ => ⌜PhaseArrays g.rows left g.right (l,r,d,c,p) ∧
        0 ≤ u ∧ u.toNat ≤ g.rows.size ∧
        ArrayRankEffect left g.right l r (Cpp.get g.base) g.k ∧ KeepsBfsLabels g.base d ∧
        (g.sameLeft left l → g.sameRight r → g.processed left d c u)⌝,
      fun ⟨l, r, d, c, _, _⟩ _ => ⌜g.sameLeft left l → g.sameRight r →
        g.processed left d c (Cpp.size g.rows)⌝,
      fun ⟨_, _, _, _, _, u⟩ => g.rows.size - u.toNat⟩
  all_goals simp +zetaDelta [Cpp.size] at *
  case vc2.step.isTrue =>
    obtain ⟨_, _, upper, _, _, done⟩ := ‹PhaseArrays g.rows left g.right _ ∧ _›
    have exhausted := of_decide_eq_false ‹decide (_ < _) = false›
    intro stableLeft stableRight
    obtain ⟨cert, visited⟩ := done stableLeft stableRight
    refine ⟨cert, ?_⟩
    intro u visible free below
    change u < (g.rows.size : Int) at below
    exact visited u visible free (lt_of_lt_of_le below (le_of_not_gt exhausted))
  case vc3.step.isFalse.isTrue =>
    rename_i skip
    obtain ⟨shape, pos, upper, effect, labs, done⟩ := ‹PhaseArrays g.rows left g.right _ ∧ _›
    have pending := of_decide_eq_true ‹decide (_ < _) = true›
    have progress := phase_progress _ _ pos pending
    refine ⟨⟨shape, progress.1, progress.2.1, effect, labs, ?_⟩, progress.2.2⟩
    intro stableLeft stableRight
    obtain ⟨cert, visited⟩ := done stableLeft stableRight
    refine ⟨cert, earlier_or_current g left _ _ visited ?_⟩
    intro visible free
    have label := freeLevel _ pos (by rw [← rowSize]; omega) free
    have stillFree := (stableLeft _ visible).trans free
    have skipped := skip.resolve_left (by simpa [stillFree])
    refine ⟨pos, (labs _ pos).resolve_right ?_⟩
    intro eq
    exact skipped (eq.trans label)
  case vc4.lSize =>
    exact (show PhaseArrays g.rows left g.right _ ∧ _ from ‹PhaseArrays g.rows left g.right _ ∧ _›).1.leftSize
  case vc5.rSize =>
    exact (show PhaseArrays g.rows left g.right _ ∧ _ from ‹PhaseArrays g.rows left g.right _ ∧ _›).1.rightSize
  case vc6.dSize =>
    exact (show PhaseArrays g.rows left g.right _ ∧ _ from ‹PhaseArrays g.rows left g.right _ ∧ _›).1.distanceSize
  case vc7.cur =>
    exact (show PhaseArrays g.rows left g.right _ ∧ _ from ‹PhaseArrays g.rows left g.right _ ∧ _›).1.cursor
  case vc8.inv =>
    exact (show PhaseArrays g.rows left g.right _ ∧ _ from ‹PhaseArrays g.rows left g.right _ ∧ _›).1.matching
  case vc9.start =>
    obtain ⟨shape, pos, upper, before⟩ := ‹PhaseArrays g.rows left g.right _ ∧ _›
    have pending := of_decide_eq_true ‹decide (_ < _) = true›
    exact ⟨pos, phase_call_index _ _ pos pending⟩
  case vc10.free =>
    exact (show _ ∧ _ from ‹_ ∧ _›).1
  case vc11.startLevel =>
    exact (show _ ∧ _ from ‹_ ∧ _›).2
  case vc12.labels =>
    obtain ⟨_, _, _, _, labels, _⟩ := ‹PhaseArrays g.rows left g.right _ ∧ _›
    exact labels
  case vc13.step.isFalse.isFalse.post.success =>
    obtain ⟨shape, pos, upper, effect, labs, done⟩ := ‹PhaseArrays g.rows left g.right _ ∧ _›
    obtain ⟨normal, change, preserves, protection⟩ := ‹AugmentPost _ _ _ _ _ _ _ ∧ _›
    obtain ⟨valid, matchingOut, lSize, rSize, cardinal, work, dSize⟩ := normal
    obtain ⟨change, labels⟩ := change
    have pending := of_decide_eq_true ‹decide (_ < _) = true›
    have progress := phase_progress _ _ pos pending
    have hcount := shape.cardinality
    refine ⟨⟨⟨lSize.trans shape.leftSize, rSize.trans shape.rightSize, dSize.trans shape.leftSize,
      valid, matchingOut, ?_⟩, progress.1, progress.2.1, effect.trans change, labels, ?_⟩, progress.2.2⟩
    · split at cardinal
      · exact hcount.trans (by rw [cardinal]; exact Nat.le_succ _)
      · rwa [cardinal.1]
    · intro stableLeft stableRight
      obtain ⟨previousLeft, previousRight⟩ := g.stable_prefix cover effect change matchingInput shape.matching
        shape.rightSize stableLeft stableRight
      obtain ⟨cert, visited⟩ := done previousLeft previousRight
      have agrees := fun u relevant => (stableLeft u relevant).trans (previousLeft u relevant).symm
      obtain ⟨newCert, searched⟩ := protection previousRight cert agrees
      refine ⟨newCert, earlier_or_current g left _ _ ?_ (fun visible _ => searched visible)⟩
      intro v visible free prior
      obtain ⟨v0, cleared⟩ := visited v visible free prior
      refine ⟨v0, ?_⟩
      rcases preserves v v0 with h | h
      · exact h
      · exact h.trans cleared
  case vc14.pre =>
    have slots := valid_zero_cursor g.rows
    simp only [Cpp.size] at slots
    refine ⟨⟨⟨rfl, rfl, distSize, slots, matchingInput, le_rfl⟩,
      ArrayRankEffect.refl _ _ _ _, (fun _ _ => Or.inr rfl), ?_⟩, outerFuel⟩
    intro _ _
    refine ⟨g.certificate_seed [], ?_⟩
    intro u visible _ impossible
    have sign := (cover.lefts u visible).1
    omega
  case vc15.post.success =>
    assumption

end Proofs.BipartiteMatching

open Std.Do Proofs.Cpp Proofs.Cpp.Gen
namespace Proofs.BipartiteMatching

def preservedGraph (rows : Array (Array Int)) (base : Array Int) (k : Int)
    (left right nextLeft nextRight : Array Int) : ProtectedGraph where
  rows := rows
  base := base
  k := k
  right := right
  leftVisible u := 0 ≤ u ∧ u.toNat < left.size ∧ Cpp.get left u = Cpp.get nextLeft u
  rightVisible v := 0 ≤ v ∧ v.toNat < right.size ∧ Cpp.get right v = Cpp.get nextRight v

theorem preservedGraph.cover {rows : Array (Array Int)} {base left right nextLeft nextRight : Array Int} {k : Int}
    (before : InverseExcept (Adjacent rows) left right (-1))
    (after : InverseExcept (Adjacent rows) nextLeft nextRight (-1)) (ls : nextLeft.size = left.size) :
    (preservedGraph rows base k left right nextLeft nextRight).Cover left := by
  refine ⟨fun _ h => ⟨h.1, h.2.1⟩, ?_⟩
  intro u ⟨u0, ub, same⟩
  refine ⟨u0, ub, ?_⟩
  rcases before.forward u.toNat ub with free | ⟨nonnegative, inside, _, assigned, _⟩
  · exact Or.inl free
  · refine Or.inr ⟨Cpp.get left u, ⟨nonnegative, inside, ?_⟩, ?_⟩
    · rcases after.forward u.toNat (ls.symm ▸ ub) with nowFree | ⟨_, _, _, mate, _⟩
      · change Cpp.get nextLeft u = -1 at nowFree
        change 0 ≤ Cpp.get left u at nonnegative
        omega
      · change Cpp.get nextRight (Cpp.get nextLeft u) = (u.toNat : Int) at mate
        rw [← same] at mate
        exact assigned.trans mate.symm
    · change Cpp.get right (Cpp.get left u) = u
      simpa only [Cpp.get, Int.toNat_of_nonneg u0] using assigned

theorem shared_right_preserves_left {rows : Array (Array Int)} {left right nextLeft nextRight : Array Int}
    (before : InverseExcept (Adjacent rows) left right (-1))
    (after : InverseExcept (Adjacent rows) nextLeft nextRight (-1)) (rs : nextRight.size = right.size)
    {u v : Int} (u0 : 0 ≤ u) (v0 : 0 ≤ v) (vb : v.toNat < right.size)
    (prev : Cpp.get right v = u) (next : Cpp.get nextRight v = u) :
    Cpp.get left u = Cpp.get nextLeft u := by
  have take {l r : Array Int} (valid : InverseExcept (Adjacent rows) l r (-1))
      (edge : v.toNat < r.size) (mate : Cpp.get r v = u) : Cpp.get l u = v := by
    rcases valid.backward v.toNat edge with invalid | free | ⟨_, _, found⟩
    · omega
    · change Cpp.get r v = -1 at free
      omega
    · change Cpp.get l (Cpp.get r v) = (v.toNat : Int) at found
      rwa [mate, Int.toNat_of_nonneg v0] at found
  exact (take before vb prev).trans (take after (rs.symm ▸ vb) next).symm

theorem augment_phase_blocks (rows : Array (Array Int)) (k : Int)
    (left right base cursor path : Array Int) (t0 : Nat)
    (rowSize : rows.size = left.size) (distSize : base.size = left.size)
    (bounds : RowBounds rows right.size) (matchingInput : InverseExcept (Adjacent rows) left right (-1))
    (roots : RootLabels left base)
    (outerFuel : rows.size < Cpp.fuel) (innerFuel : 3 * EdgeCount rows + 1 < Cpp.fuel) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.bipartite_matching_detail.augment_phase rows k left right base cursor path
    ⦃⇓ out _ => ⌜let g := preservedGraph rows base k left right out.1 out.2.1
      ∀ u, 0 ≤ u → u.toNat < left.size → Cpp.get out.1 u = -1 → ¬ LayerSuffix g.link g.exit u⌝⦄ := by
  obtain ⟨out, ticks, run, effect, _⟩ := run_of_triple
    (augment_phase_rank_effect rows k left right base cursor path t0 rowSize distSize bounds matchingInput outerFuel innerFuel)
  refine triple_of_run out ticks run ?_
  intro g u u0 ub free suffix
  obtain ⟨other, endTick, normalRun, normal⟩ := run_of_triple
    (augment_phase_spec rows k left right base cursor path t0 rowSize distSize bounds matchingInput outerFuel innerFuel)
  rw [run] at normalRun
  have same := (Prod.mk.inj (Option.some.inj normalRun)).1
  have actual := same.symm ▸ normal.1
  have cover := preservedGraph.cover (base := base) (k := k) matchingInput actual.matching actual.leftSize
  obtain ⟨protection, extraTick, protectedRun, blocked⟩ := run_of_triple
    (augment_phase_protected g left cursor path t0 rowSize distSize bounds matchingInput cover roots outerFuel innerFuel)
  change (cp.bipartite_matching_detail.augment_phase rows k left right base cursor path).run t0 = _ at protectedRun
  rw [run] at protectedRun
  have equal :=  (Prod.mk.inj (Option.some.inj protectedRun)).1
  have final := equal.symm ▸ blocked
  obtain ⟨cert, done⟩ := final (fun _ visible => visible.2.2.symm) (fun _ visible => visible.2.2.symm)
  have oldFree := effect.oldRoot u u0 free
  have visible : g.leftVisible u := ⟨u0, ub, oldFree.trans free.symm⟩
  exact cert.dead_end u (done u visible oldFree (by simp [Cpp.size, g, preservedGraph, rowSize]; omega)) suffix

end Proofs.BipartiteMatching

open Std.Do Proofs.Cpp Proofs.Cpp.Gen
namespace Proofs.BipartiteMatching

def matchingWithSizes {rows : Array (Array Int)} {n m : Nat} {left right : Array Int}
    (valid : InverseExcept (Adjacent rows) left right (-1)) (ls : left.size = n) (rs : right.size = m) :
    FunctionalMatching (fun (u : Fin n) (v : Fin m) => Adjacent rows u v) := by
  subst n m
  exact arrayMatching valid

theorem matchingWithSizes.left_none {rows : Array (Array Int)} {n m : Nat} {left right : Array Int}
    (valid : InverseExcept (Adjacent rows) left right (-1)) (ls : left.size = n) (rs : right.size = m) (u : Fin n) :
    (matchingWithSizes valid ls rs).left u = none ↔ Cpp.get left (u.val : Int) = -1 := by
  subst n m
  exact arrayMatching_left_none valid u

theorem matchingWithSizes.right_none {rows : Array (Array Int)} {n m : Nat} {left right : Array Int}
    (valid : InverseExcept (Adjacent rows) left right (-1)) (ls : left.size = n) (rs : right.size = m) (v : Fin m) :
    (matchingWithSizes valid ls rs).right v = none ↔ Cpp.get right (v.val : Int) = -1 := by
  subst n m
  exact arrayMatching_right_none valid v

theorem matchingWithSizes.right_some {rows : Array (Array Int)} {n m : Nat} {left right : Array Int}
    (valid : InverseExcept (Adjacent rows) left right (-1)) (ls : left.size = n) (rs : right.size = m)
    (v : Fin m) (u : Fin n) :
    (matchingWithSizes valid ls rs).right v = some u ↔ Cpp.get right (v.val : Int) = (u.val : Int) := by
  subst n m
  exact arrayMatching_right_some valid v u

theorem matchingWithSizes.card {rows : Array (Array Int)} {n m : Nat} {left right : Array Int}
    (valid : InverseExcept (Adjacent rows) left right (-1)) (ls : left.size = n) (rs : right.size = m) :
    (matchingWithSizes valid ls rs).matched.card = matchedCount left := by
  subst n m
  exact arrayMatching_card valid

theorem cappedRank.of_small {base : Array Int} {k : Nat} {u : Int} (small : cappedRank base k u < k) :
    0 ≤ Cpp.get base u ∧ (Cpp.get base u).toNat = cappedRank base k u := by
  unfold cappedRank at small ⊢
  split at small
  next positive =>
    rw [if_pos positive]
    have h : (Cpp.get base u).toNat ≤ k := by omega
    exact ⟨positive, (min_eq_left h).symm⟩
  next => omega

theorem ArrayRankEffect.capped {rows : Array (Array Int)} {left right nextLeft nextRight base : Array Int} {k : Int}
    (effect : ArrayRankEffect left right nextLeft nextRight (Cpp.get base) k)
    (before : InverseExcept (Adjacent rows) left right (-1))
    (after : InverseExcept (Adjacent rows) nextLeft nextRight (-1))
    (ls : nextLeft.size = left.size) (rs : nextRight.size = right.size) :
    PhaseRankEffect (arrayMatching before) (matchingWithSizes after ls rs)
      (fun u => cappedRank base k.toNat (u.val : Int)) k.toNat := by
  refine ⟨?_, ?_, ?_⟩
  · intro u h
    exact (arrayMatching_left_none before u).mpr (effect.oldRoot _ (by omega)
      ((matchingWithSizes.left_none after ls rs u).mp h))
  · intro v h
    exact (arrayMatching_right_none before v).mpr (effect.oldExit _ (by omega)
      ((matchingWithSizes.right_none after ls rs v).mp h))
  · intro v u next changed
    have now := (matchingWithSizes.right_some after ls rs v u).mp next
    have diff : Cpp.get nextRight (v.val : Int) ≠ Cpp.get right (v.val : Int) := by
      intro equal
      exact changed ((arrayMatching_right_some before v u).mpr (equal.symm.trans now))
    obtain ⟨_, ⟨active, atMost⟩, descent⟩ := effect.newPartner (v.val : Int) (by omega) diff
    rw [now] at active atMost descent
    have nowRank : cappedRank base k.toNat (u.val : Int) = (Cpp.get base (u.val : Int)).toNat := by
      unfold cappedRank
      rw [if_pos active, min_eq_left (by omega)]
    simp only [nowRank]
    refine ⟨?_, fun _ => by omega⟩
    intro w prev
    have was : Cpp.get right (v.val : Int) = (w.val : Int) := (arrayMatching_right_some before v w).mp prev
    rw [was, if_neg (by omega : (w.val : Int) ≠ -1)] at descent
    have w0 : 0 ≤ Cpp.get base (w.val : Int) := by omega
    unfold cappedRank
    rw [if_pos w0]
    omega

theorem UnchangedTightWalk.protected_suffix {rows : Array (Array Int)}
    {left right nextLeft nextRight base : Array Int} {k : Int}
    (before : InverseExcept (Adjacent rows) left right (-1))
    (after : InverseExcept (Adjacent rows) nextLeft nextRight (-1))
    (ls : nextLeft.size = left.size) (rs : nextRight.size = right.size) (k0 : 0 < k)
    {u : Fin left.size} {len : Nat}
    (walk : UnchangedTightWalk (arrayMatching before) (matchingWithSizes after ls rs)
      (fun a => cappedRank base k.toNat (a.val : Int)) k.toNat u len)
    (same : Cpp.get left (u.val : Int) = Cpp.get nextLeft (u.val : Int)) :
    let g := preservedGraph rows base k left right nextLeft nextRight
    LayerSuffix g.link g.exit (u.val : Int) := by
  let g := preservedGraph rows base k left right nextLeft nextRight
  have leftVisible (v : Fin left.size) (eq : Cpp.get left (v.val : Int) = Cpp.get nextLeft (v.val : Int)) :
      g.leftVisible (v.val : Int) := ⟨by omega, by simpa using v.isLt, eq⟩
  have rightVisible (v : Fin right.size) (eq : Cpp.get right (v.val : Int) = Cpp.get nextRight (v.val : Int)) :
      g.rightVisible (v.val : Int) := ⟨by omega, by simpa using v.isLt, eq⟩
  have lengthRank {v : Fin left.size} {n : Nat} (path : UnchangedTightWalk (arrayMatching before)
      (matchingWithSizes after ls rs) (fun a => cappedRank base k.toNat (a.val : Int)) k.toNat v n) :
      cappedRank base k.toNat (v.val : Int) + n = k.toNat ∧ 0 < n := by
    induction path with
    | free _ _ _ exactK => exact ⟨exactK, Nat.zero_lt_one⟩
    | step _ _ _ step _ ih => omega
  induction walk with
  | @free v r edge old new terminal =>
    have oldFree := (arrayMatching_right_none before r).mp old
    have nowFree := (matchingWithSizes.right_none after ls rs r).mp new
    have inside : cappedRank base k.toNat (v.val : Int) < k.toNat := by omega
    obtain ⟨v0, level⟩ := cappedRank.of_small inside
    apply LayerSuffix.finish
    refine ⟨by omega, leftVisible v same, v0, ?_, (r.val : Int), ?_, rightVisible r (oldFree.trans nowFree.symm), oldFree⟩
    · change Cpp.get base (v.val : Int) + 1 = k
      omega
    · simpa only [Adjacent, Int.toNat_natCast, preservedGraph, Cpp.get] using edge
  | @step v w r n edge old new step tail ih =>
    have oldMate := (arrayMatching_right_some before r w).mp old
    have newMate := (matchingWithSizes.right_some after ls rs r w).mp new
    have sameW := shared_right_preserves_left before after rs (u := (w.val : Int)) (v := (r.val : Int))
      (by omega) (by omega) (by simpa using r.isLt) oldMate newMate
    obtain ⟨length, positive⟩ := lengthRank tail
    have childInside : cappedRank base k.toNat (w.val : Int) < k.toNat := by omega
    have parentInside : cappedRank base k.toNat (v.val : Int) < k.toNat := by omega
    obtain ⟨v0, vRank⟩ := cappedRank.of_small parentInside
    obtain ⟨w0, wRank⟩ := cappedRank.of_small childInside
    apply LayerSuffix.next ?_ (ih sameW)
    refine ⟨by omega, by omega, leftVisible v same, leftVisible w sameW, v0, ?_, ?_,
      (r.val : Int), ?_, rightVisible r (oldMate.trans newMate.symm), oldMate⟩
    · change Cpp.get base (w.val : Int) = Cpp.get base (v.val : Int) + 1
      omega
    · change Cpp.get base (w.val : Int) < k
      omega
    · simpa only [Adjacent, Int.toNat_natCast, preservedGraph, Cpp.get] using edge

theorem BfsDistanceCertificate.longer_walk {rows : Array (Array Int)} {left right nextLeft nextRight : Array Int}
    {s : BfsState} (certificate : BfsDistanceCertificate rows left right s) (found : s.1 ≠ -1)
    (before : InverseExcept (Adjacent rows) left right (-1))
    (after : InverseExcept (Adjacent rows) nextLeft nextRight (-1))
    (ls : nextLeft.size = left.size) (rs : nextRight.size = right.size)
    (effect : ArrayRankEffect left right nextLeft nextRight (Cpp.get s.2.1) s.1)
    (blocked : let g := preservedGraph rows s.2.1 s.1 left right nextLeft nextRight
      ∀ u, 0 ≤ u → u.toNat < left.size → Cpp.get nextLeft u = -1 → ¬ LayerSuffix g.link g.exit u)
    (root : Fin left.size) (length : Nat) (free : (matchingWithSizes after ls rs).left root = none)
    (walk : AlternatingWalk (matchingWithSizes after ls rs) root length) : s.1.toNat < length := by
  apply shortest_grows_with_phase_effect (effect.capped before after ls rs) _ _ _ _ free walk
  · intro u unpaired
    have oldFree := (arrayMatching_left_none before u).mp unpaired
    have label := certificate.roots (u.val : Int) (by omega) (by simpa using u.isLt) oldFree
    unfold cappedRank
    rw [label]
    simp
  · intro u r v edge prev
    have cap := certificate.edges found (u.val : Int) (by omega) (by simpa using u.isLt)
      (r.val : Int) edge
    have oldMate : Cpp.get right (r.val : Int) = (v.val : Int) := (arrayMatching_right_some before r v).mp prev
    dsimp only at cap
    rwa [oldMate, if_neg (by omega : (v.val : Int) ≠ -1)] at cap
  · intro u r edge done
    have cap := certificate.edges found (u.val : Int) (by omega) (by simpa using u.isLt)
      (r.val : Int) edge
    have oldFree : Cpp.get right (r.val : Int) = -1 := (arrayMatching_right_none before r).mp done
    dsimp only at cap
    rwa [oldFree, if_pos rfl] at cap
  · intro u len unpaired tight
    have newFree := (matchingWithSizes.left_none after ls rs u).mp unpaired
    have oldFree := effect.oldRoot (u.val : Int) (by omega) newFree
    exact blocked (u.val : Int) (by omega) (by simpa using u.isLt) newFree
      (tight.protected_suffix before after ls rs (certificate.positive found) (oldFree.trans newFree.symm))

theorem matchingWithSizes.walk_exists {rows : Array (Array Int)} {n m : Nat} {left right : Array Int}
    (valid : InverseExcept (Adjacent rows) left right (-1)) (ls : left.size = n) (rs : right.size = m)
    {length : Nat}
    (witness : ∃ u : Fin left.size, (arrayMatching valid).left u = none ∧
      AlternatingWalk (arrayMatching valid) u length) :
    ∃ u : Fin n, (matchingWithSizes valid ls rs).left u = none ∧
      AlternatingWalk (matchingWithSizes valid ls rs) u length := by
  subst n m
  exact witness

theorem augment_phase_grows_distance (rows : Array (Array Int)) (s : BfsState)
    (left right cursor path : Array Int) (t0 : Nat)
    (rowSize : rows.size = left.size) (distSize : s.2.1.size = left.size)
    (bounds : RowBounds rows right.size) (matchingInput : InverseExcept (Adjacent rows) left right (-1))
    (certificate : BfsDistanceCertificate rows left right s) (found : s.1 ≠ -1)
    (outerFuel : rows.size < Cpp.fuel) (innerFuel : 3 * EdgeCount rows + 1 < Cpp.fuel) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.bipartite_matching_detail.augment_phase rows s.1 left right s.2.1 cursor path
    ⦃⇓ out _ => ⌜∃ valid : InverseExcept (Adjacent rows) out.1 out.2.1 (-1),
      ∀ u len, (arrayMatching valid).left u = none → AlternatingWalk (arrayMatching valid) u len →
        s.1.toNat < len⌝⦄ := by
  obtain ⟨out, cost, run, shape, _⟩ := run_of_triple
    (augment_phase_spec rows s.1 left right s.2.1 cursor path t0 rowSize distSize bounds matchingInput outerFuel innerFuel)
  obtain ⟨ran, altCost, altRun, effect, _⟩ := run_of_triple
    (augment_phase_rank_effect rows s.1 left right s.2.1 cursor path t0 rowSize distSize bounds matchingInput outerFuel innerFuel)
  obtain ⟨alt, moreCost, otherRun, noSuffix⟩ := run_of_triple
    (augment_phase_blocks rows s.1 left right s.2.1 cursor path t0 rowSize distSize bounds matchingInput certificate.roots outerFuel innerFuel)
  rw [run] at altRun otherRun
  have same := (Prod.mk.inj (Option.some.inj altRun)).1
  have same' := (Prod.mk.inj (Option.some.inj otherRun)).1
  refine triple_of_run out cost run ⟨shape.matching, ?_⟩
  intro u len free walk
  obtain ⟨root, free, walk⟩ := matchingWithSizes.walk_exists shape.matching shape.leftSize shape.rightSize ⟨u, free, walk⟩
  exact certificate.longer_walk found matchingInput shape.matching shape.leftSize shape.rightSize
    (same.symm ▸ effect) (same'.symm ▸ noSuffix) root len free walk

end Proofs.BipartiteMatching
