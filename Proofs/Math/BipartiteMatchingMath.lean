import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Alternating walks and the matching deficit -/

namespace Proofs.BipartiteMatching

variable {Vertex : Type}

/-- A graph given by a partial successor is injective when a vertex has at most one predecessor. -/
def InjectiveSuccessor (next : Vertex → Option Vertex) : Prop :=
  ∀ a b c, next a = some c → next b = some c → a = b

def HasNoPredecessor (next : Vertex → Option Vertex) (start : Vertex) : Prop :=
  ∀ u, next u ≠ some start

/-- The visited vertices are stored with the current endpoint first. -/
inductive SuccessorPath (next : Vertex → Option Vertex) (root : Vertex) : Vertex → List Vertex → Prop where
  | start : SuccessorPath next root root [root]
  | follow {u v : Vertex} {visited : List Vertex} :
      SuccessorPath next root u visited → next u = some v → SuccessorPath next root v (v :: visited)

theorem SuccessorPath.endpoint_unique {next : Vertex → Option Vertex} (inj : InjectiveSuccessor next)
    {root root' u : Vertex} {visited visited' : List Vertex}
    (start : HasNoPredecessor next root) (start' : HasNoPredecessor next root')
    (a : SuccessorPath next root u visited) (b : SuccessorPath next root' u visited') :
    root = root' ∧ visited = visited' := by
  induction a generalizing visited' with
  | start =>
    cases b with
    | start => exact ⟨rfl, rfl⟩
    | follow before last => exact (start _ last).elim
  | @follow u v visited earlier step ih =>
    cases b with
    | start => exact (start' _ step).elim
    | @follow u' _ earlier' prior added =>
      have eq := inj _ _ _ step added
      subst u'
      obtain ⟨sameRoot, samePath⟩ := ih prior
      exact ⟨sameRoot, congrArg (List.cons v) samePath⟩

theorem SuccessorPath.member_endpoint {next : Vertex → Option Vertex} {root u v : Vertex}
    {visited : List Vertex} (path : SuccessorPath next root u visited) (member : v ∈ visited) :
    ∃ prior, SuccessorPath next root v prior ∧ prior.length ≤ visited.length := by
  induction path with
  | start =>
    have same : v = root := List.mem_singleton.mp member
    subst v
    exact ⟨_, .start, le_rfl⟩
  | @follow u w earlier path step ih =>
    rcases List.mem_cons.mp member with rfl | inTail
    · exact ⟨_, path.follow step, le_rfl⟩
    · obtain ⟨prior, reaches, bound⟩ := ih inTail
      exact ⟨prior, reaches, by simp; omega⟩

theorem SuccessorPath.nodup {next : Vertex → Option Vertex} (inj : InjectiveSuccessor next)
    {root u : Vertex} {visited : List Vertex} (start : HasNoPredecessor next root)
    (path : SuccessorPath next root u visited) : visited.Nodup := by
  induction path with
  | start => simp
  | @follow u v earlier path step ih =>
    refine List.nodup_cons.mpr ⟨?_, ih⟩
    intro repeated
    obtain ⟨prior, reaches, bound⟩ := path.member_endpoint repeated
    have same := (endpoint_unique inj start start (path.follow step) reaches).2
    rw [← same] at bound
    exact Nat.not_succ_le_self _ bound

theorem SuccessorPath.disjoint {next : Vertex → Option Vertex} (inj : InjectiveSuccessor next)
    {root root' u v : Vertex} {visited visited' : List Vertex}
    (start : HasNoPredecessor next root) (start' : HasNoPredecessor next root')
    (diff : root ≠ root') (a : SuccessorPath next root u visited) (b : SuccessorPath next root' v visited') :
    visited.Disjoint visited' := by
  intro w ha hb
  obtain ⟨_, ra, _⟩ := a.member_endpoint ha
  obtain ⟨_, rb, _⟩ := b.member_endpoint hb
  exact diff (endpoint_unique inj start start' ra rb).1

private theorem finite_length [Fintype Vertex] {nodes : List Vertex} (h : nodes.Nodup) :
    nodes.length ≤ Fintype.card Vertex := by
  classical
  rw [← List.toFinset_card_of_nodup h, ← Finset.card_univ]
  exact Finset.card_le_card (Finset.subset_univ _)

theorem SuccessorPath.reaches_terminal [Fintype Vertex] {next : Vertex → Option Vertex}
    (inj : InjectiveSuccessor next) {root : Vertex} (start : HasNoPredecessor next root) :
    ∃ u visited, SuccessorPath next root u visited ∧ next u = none := by
  have extend (left : Nat) : ∀ u visited, SuccessorPath next root u visited →
      Fintype.card Vertex - visited.length = left →
      ∃ last nodes, SuccessorPath next root last nodes ∧ next last = none := by
    induction left using Nat.strong_induction_on with
    | h left ih =>
      intro u visited path deficit
      cases hnext : next u with
      | none => exact ⟨u, visited, path, hnext⟩
      | some v =>
        have extended := path.follow hnext
        have room := finite_length (extended.nodup inj start)
        simp only [List.length_cons] at room
        exact ih _ (by simp; omega) _ _ extended rfl
  exact extend _ root [root] .start rfl

open scoped BigOperators

/-- Distinct starting vertices have disjoint walks. Bad terminal vertices can
account for at most one starting vertex each. -/
theorem deficit_le_vertices [Fintype Vertex] {next : Vertex → Option Vertex}
    (injective : InjectiveSuccessor next) (roots bad : Finset Vertex) (k : Nat)
    (starts : ∀ root ∈ roots, HasNoPredecessor next root)
    (long : ∀ root ∈ roots, ∀ endpoint vertices, SuccessorPath next root endpoint vertices →
      next endpoint = none → endpoint ∉ bad → k ≤ vertices.length) :
    (roots.card - bad.card) * k ≤ Fintype.card Vertex := by
  classical
  have finishes (root : Vertex) :
      ∃ endpoint vertices, root ∈ roots →
        SuccessorPath next root endpoint vertices ∧ next endpoint = none := by
    by_cases membership : root ∈ roots
    · obtain ⟨u, nodes, walk, done⟩ := SuccessorPath.reaches_terminal injective (starts root membership)
      exact ⟨u, nodes, fun _ => ⟨walk, done⟩⟩
    · exact ⟨root, [], fun r => (membership r).elim⟩
  choose endpoint vertices derives using finishes
  let goodRoots := roots.filter fun r => endpoint r ∉ bad
  let badRoots := roots.filter fun r => endpoint r ∈ bad
  have badCount : badRoots.card ≤ bad.card := by
    apply Finset.card_le_card_of_injOn endpoint
    · intro r h
      exact (Finset.mem_filter.mp h).2
    · intro a ha b hb same
      have ar := (Finset.mem_filter.mp ha).1
      have br := (Finset.mem_filter.mp hb).1
      have walk := (derives b br).1
      rw [← same] at walk
      exact (SuccessorPath.endpoint_unique injective (starts a ar) (starts b br) (derives a ar).1 walk).1
  have partition : goodRoots.card + badRoots.card = roots.card := by
    have h := Finset.card_filter_add_card_filter_not (s := roots) (fun r => endpoint r ∈ bad)
    simpa [goodRoots, badRoots, Nat.add_comm] using h
  have minCount : roots.card - bad.card ≤ goodRoots.card := by omega
  let used := goodRoots.biUnion fun r => (vertices r).toFinset
  have separated : (↑goodRoots : Set Vertex).PairwiseDisjoint (fun r => (vertices r).toFinset) := by
    intro a ha b hb different
    have ar := (Finset.mem_filter.mp ha).1
    have br := (Finset.mem_filter.mp hb).1
    change Disjoint (vertices a).toFinset (vertices b).toFinset
    rw [Finset.disjoint_left]
    intro u ua ub
    exact (SuccessorPath.disjoint injective (starts a ar) (starts b br) different
      (derives a ar).1 (derives b br).1) (by simpa using ua) (by simpa using ub)
  have cardUsed : used.card = ∑ r ∈ goodRoots, (vertices r).toFinset.card :=
    Finset.card_biUnion separated
  have minLength : ∀ r ∈ goodRoots, k ≤ (vertices r).toFinset.card := by
    intro r hr
    obtain ⟨inRoots, notBad⟩ := Finset.mem_filter.mp hr
    obtain ⟨walk, done⟩ := derives r inRoots
    rw [List.toFinset_card_of_nodup (walk.nodup injective (starts r inRoots))]
    exact long r inRoots _ _ walk done notBad
  calc
    (roots.card - bad.card) * k ≤ goodRoots.card * k := Nat.mul_le_mul_right k minCount
    _ = ∑ r ∈ goodRoots, k := by simp
    _ ≤ used.card := cardUsed.symm ▸ Finset.sum_le_sum minLength
    _ ≤ Fintype.card Vertex := by
      rw [← Finset.card_univ]
      exact Finset.card_le_card (Finset.subset_univ _)

end Proofs.BipartiteMatching

namespace Proofs.BipartiteMatching

/-- The two mate maps are partial inverses; an occupied slot denotes an allowed edge. -/
structure FunctionalMatching {L R : Type} (allowed : L → R → Prop) where
  left : L → Option R
  right : R → Option L
  inverse : ∀ u v, left u = some v ↔ right v = some u
  edge : ∀ u v, left u = some v → allowed u v

variable {L R : Type} {allowed : L → R → Prop}

noncomputable def FunctionalMatching.matched [Fintype L] (m : FunctionalMatching allowed) : Finset L :=
  Finset.univ.filter fun u => (m.left u).isSome

theorem FunctionalMatching.matched_iff [Fintype L] (m : FunctionalMatching allowed) (u : L) :
    u ∈ m.matched ↔ ∃ v, m.left u = some v := by
  cases h : m.left u <;> simp [FunctionalMatching.matched, h]

def alternates (current candidate : FunctionalMatching allowed) (u : L) : Option L :=
  (candidate.left u).bind current.right

theorem alternates_injective (current candidate : FunctionalMatching allowed) :
    InjectiveSuccessor (alternates current candidate) := by
  intro a b c ha hb
  cases aa : candidate.left a with
  | none => simp [alternates, aa] at ha
  | some v =>
    cases bb : candidate.left b with
    | none => simp [alternates, bb] at hb
    | some w =>
      have ra : current.right v = some c := by simpa [alternates, aa] using ha
      have rb : current.right w = some c := by simpa [alternates, bb] using hb
      have eq : v = w := Option.some.inj (((current.inverse _ _).mpr ra).symm.trans ((current.inverse _ _).mpr rb))
      subst w
      exact Option.some.inj (((candidate.inverse _ _).mp aa).symm.trans ((candidate.inverse _ _).mp bb))

theorem alternates_no_predecessor (current candidate : FunctionalMatching allowed) {u : L}
    (free : current.left u = none) : HasNoPredecessor (alternates current candidate) u := by
  intro l incoming
  cases h : candidate.left l with
  | none => simp [alternates, h] at incoming
  | some v =>
    have mate : current.right v = some u := by simpa [alternates, h] using incoming
    simpa [free] using (current.inverse u v).mpr mate

private theorem relative_cardinality [DecidableEq L] (old new : Finset L) :
    new.card - old.card = (new \ old).card - (old \ new).card := by
  have n := Finset.card_sdiff_add_card_inter new old
  have m := Finset.card_sdiff_add_card_inter old new
  rw [Finset.inter_comm old new] at m
  omega

private theorem alternate_level [Fintype L] (current candidate : FunctionalMatching allowed)
    (level : L → Int)
    (edgeBound : ∀ u v w, allowed u v → current.right v = some w → level w ≤ level u + 1)
    {root finish : L} {vertices : List L}
    (walk : SuccessorPath (alternates current candidate) root finish vertices) :
    level finish + 1 ≤ level root + (vertices.length : Int) := by
  induction walk with
  | start => simp
  | @follow u v visited path step ih =>
    cases h : candidate.left u with
    | none => simp [alternates, h] at step
    | some w =>
      have mate : current.right w = some v := by simpa [alternates, h] using step
      have next := edgeBound _ _ _ (candidate.edge _ _ h) mate
      simp only [List.length_cons]
      omega

/-- A level assignment with bounded steps lower-bounds the length of each
augmenting path in the symmetric difference of two matchings. -/
theorem FunctionalMatching.deficit_bound [Fintype L]
    (current candidate : FunctionalMatching allowed) (level : L → Int) (k : Nat)
    (rootsZero : ∀ u, current.left u = none → level u = 0)
    (edgeBound : ∀ u v w, allowed u v → current.right v = some w → level w ≤ level u + 1)
    (exitBound : ∀ u v, allowed u v → current.right v = none → (k : Int) ≤ level u + 1) :
    (candidate.matched.card - current.matched.card) * k ≤ Fintype.card L := by
  classical
  rw [relative_cardinality]
  apply deficit_le_vertices (alternates_injective current candidate)
  · intro u member
    have h := (Finset.mem_sdiff.mp member).2
    apply alternates_no_predecessor
    cases hu : current.left u with
    | none => rfl
    | some v => exact (h ((current.matched_iff u).mpr ⟨v, hu⟩)).elim
  · intro root member finish visited walk done good
    obtain ⟨candidateRoot, unmatchedRoot⟩ := Finset.mem_sdiff.mp member
    have rootFree : current.left root = none := by
      cases h : current.left root with
      | none => rfl
      | some v => exact (unmatchedRoot ((current.matched_iff root).mpr ⟨v,h⟩)).elim
    have reached := alternate_level current candidate level edgeBound walk
    rw [rootsZero root rootFree] at reached
    cases hf : candidate.left finish with
    | none =>
      exfalso
      have notCandidate : finish ∉ candidate.matched := by simp [FunctionalMatching.matched, hf]
      cases walk with
      | start => exact notCandidate candidateRoot
      | @follow u v visited previous step =>
        cases hn : candidate.left u with
        | none => simp [alternates, hn] at step
        | some r =>
          have partner : current.right r = some finish := by simpa [alternates, hn] using step
          exact good (Finset.mem_sdiff.mpr ⟨(current.matched_iff finish).mpr ⟨r, (current.inverse finish r).mpr partner⟩, notCandidate⟩)
    | some v =>
      have unused : current.right v = none := by simpa [alternates, hf] using done
      have min := exitBound finish v (candidate.edge finish v hf) unused
      omega

end Proofs.BipartiteMatching

namespace Proofs.BipartiteMatching

variable {L R : Type} {adjacent : L → R → Prop}

/-- An alternating walk encoded by its forward edges and the returned left mates. -/
inductive AlternatingWalk (matching : FunctionalMatching adjacent) : L → Nat → Prop where
  | free {u : L} {r : R} : adjacent u r → matching.right r = none → AlternatingWalk matching u 1
  | step {u v : L} {r : R} {n : Nat} : adjacent u r → matching.right r = some v →
      AlternatingWalk matching v n → AlternatingWalk matching u (n + 1)

/-- A shortest walk that still uses only phase-start partners and tight edges. -/
inductive UnchangedTightWalk (before after : FunctionalMatching adjacent) (rank : L → Nat) (shortest : Nat) :
    L → Nat → Prop where
  | free {u : L} {r : R} : adjacent u r → before.right r = none → after.right r = none →
      rank u + 1 = shortest → UnchangedTightWalk before after rank shortest u 1
  | step {u v : L} {r : R} {n : Nat} : adjacent u r → before.right r = some v → after.right r = some v →
      rank v = rank u + 1 → UnchangedTightWalk before after rank shortest v n →
      UnchangedTightWalk before after rank shortest u (n + 1)

structure PhaseRankEffect (before after : FunctionalMatching adjacent) (rank : L → Nat) (shortest : Nat) : Prop where
  oldRoot : ∀ u, after.left u = none → before.left u = none
  oldExit : ∀ r, after.right r = none → before.right r = none
  newPartner : ∀ r v, after.right r = some v → before.right r ≠ some v →
    (∀ w, before.right r = some w → rank v + 1 ≤ rank w) ∧
    (before.right r = none → rank v + 1 ≤ shortest)

theorem PhaseRankEffect.refl (matching : FunctionalMatching adjacent) (rank : L → Nat) (k : Nat) :
    PhaseRankEffect matching matching rank k :=
  ⟨fun _ free => free, fun _ free => free, fun _ _ eq ne => (ne eq).elim⟩

theorem PhaseRankEffect.trans {first middle last : FunctionalMatching adjacent} {rank : L → Nat} {k : Nat}
    (earlier : PhaseRankEffect first middle rank k) (later : PhaseRankEffect middle last rank k) :
    PhaseRankEffect first last rank k := by
  refine ⟨fun u free => earlier.oldRoot u (later.oldRoot u free),
    fun r free => earlier.oldExit r (later.oldExit r free), ?_⟩
  intro r new lastMate changed
  by_cases already : middle.right r = some new
  · exact earlier.newPartner r new already changed
  obtain ⟨descends, ends⟩ := later.newPartner r new lastMate already
  cases midMate : middle.right r with
  | none =>
    have beforeFree := earlier.oldExit r midMate
    refine ⟨fun w h => ?_, fun _ => ends midMate⟩
    rw [beforeFree] at h
    contradiction
  | some m =>
    have dropRank := descends m midMate
    by_cases same : first.right r = some m
    · refine ⟨fun w atFirst => ?_, fun h => by rw [h] at same; contradiction⟩
      have eq : m = w := Option.some.inj (same.symm.trans atFirst)
      simpa [eq] using dropRank
    · have prior := earlier.newPartner r m midMate same
      exact ⟨fun w matchOld => by have := prior.1 w matchOld; omega,
        fun freeOld => by have := prior.2 freeOld; omega⟩

theorem PhaseRankEffect.edge {before after : FunctionalMatching adjacent} {rank : L → Nat} {k : Nat}
    (change : PhaseRankEffect before after rank k)
    (step : ∀ u r v, adjacent u r → before.right r = some v → rank v ≤ rank u + 1)
    (exit : ∀ u r, adjacent u r → before.right r = none → k ≤ rank u + 1) :
    ∀ u r v, adjacent u r → after.right r = some v →
      rank v ≤ rank u + 1 ∧ (rank v = rank u + 1 → before.right r = some v) := by
  intro u r v allowed mate
  by_cases old : before.right r = some v
  · exact ⟨step u r v allowed old, fun _ => old⟩
  · have moved := change.newPartner r v mate old
    have atMost : rank v ≤ rank u := by
      cases prev : before.right r with
      | none =>
        have fromExit := exit u r allowed prev
        have descend := moved.2 prev
        omega
      | some w =>
        have fromStep := step u r w allowed prev
        have descend := moved.1 w prev
        omega
    exact ⟨by omega, fun eq => False.elim (by omega)⟩

theorem AlternatingWalk.lower_bound {after : FunctionalMatching adjacent} {rank : L → Nat} {k : Nat}
    (step : ∀ u r v, adjacent u r → after.right r = some v → rank v ≤ rank u + 1)
    (exit : ∀ u r, adjacent u r → after.right r = none → k ≤ rank u + 1)
    {u : L} {n : Nat} (walk : AlternatingWalk after u n) : k ≤ rank u + n := by
  induction walk with
  | free edge mate => exact exit _ _ edge mate
  | step edge mate tail ih =>
    have h := step _ _ _ edge mate
    omega

theorem AlternatingWalk.tight_unchanged {before after : FunctionalMatching adjacent} {rank : L → Nat} {k : Nat}
    (change : PhaseRankEffect before after rank k)
    (step : ∀ u r v, adjacent u r → before.right r = some v → rank v ≤ rank u + 1)
    (exit : ∀ u r, adjacent u r → before.right r = none → k ≤ rank u + 1)
    {u : L} {n : Nat} (walk : AlternatingWalk after u n)
    (length : rank u + n = k) : UnchangedTightWalk before after rank k u n := by
  have step' u r v connected mate := (change.edge step exit u r v connected mate).1
  have exit' u r connected free := exit u r connected (change.oldExit r free)
  induction walk with
  | free edge mate => exact .free edge (change.oldExit _ mate) mate length
  | @step u v r n edge mate tail ih =>
    have bound := tail.lower_bound step' exit'
    obtain ⟨upper, unchanged⟩ := change.edge step exit u r v edge mate
    have nextRank : rank v = rank u + 1 := by omega
    exact .step edge (unchanged nextRank) mate nextRank (ih (by omega))

/-- After a phase, all remaining augmenting walks are longer if it
eliminated tight walks using the previous right mates. -/
theorem shortest_grows_with_phase_effect {before after : FunctionalMatching adjacent} {rank : L → Nat} {k : Nat}
    (change : PhaseRankEffect before after rank k)
    (roots : ∀ u, before.left u = none → rank u = 0)
    (step : ∀ u r v, adjacent u r → before.right r = some v → rank v ≤ rank u + 1)
    (exit : ∀ u r, adjacent u r → before.right r = none → k ≤ rank u + 1)
    (blocked : ∀ u n, after.left u = none → ¬ UnchangedTightWalk before after rank k u n)
    {u : L} {n : Nat} (free : after.left u = none) (walk : AlternatingWalk after u n) :
    k < n := by
  have bound := walk.lower_bound (fun a r v e h => (change.edge step exit a r v e h).1)
    (fun a r e h => exit a r e (change.oldExit r h))
  have initial := roots u (change.oldRoot u free)
  by_contra! short
  exact blocked u n free (walk.tight_unchanged change step exit (by omega))

end Proofs.BipartiteMatching
