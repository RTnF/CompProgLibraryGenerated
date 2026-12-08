import Proofs.Cpp.Gen.BipartiteMatching
import Proofs.Cpp.BipartiteMatchingBlocking
import Mathlib.Data.Nat.Sqrt

/-! # Square-root phase bound for the generated public entry point -/

open Std.Do Proofs.Cpp Proofs.Cpp.Gen
namespace Proofs.BipartiteMatching

def layerTicks (n m : Nat) : Nat := 3 + 5 * n + 2 * m
def augmentationTicks (n m : Nat) : Nat := 2 + 6 * n + 3 * m
def phaseTicks (n m : Nat) : Nat := 1 + layerTicks n m + augmentationTicks n m

private theorem valid_row_rights (rows : Array (Array Int)) (right : Array Int)
    (bounds : RowBounds rows right.size) : ValidRowRights rows right := by
  intro u _ hu v edge
  obtain ⟨h0, hlt⟩ := bounds u.toNat hu v edge
  exact ⟨h0, by omega⟩

private theorem matchedCount_le_size (left : Array Int) : matchedCount left ≤ left.size := by
  rw [← matchedLeftIndices_length]
  unfold matchedLeftIndices
  simpa using List.length_filter_le (fun (u : Fin left.size) => decide (left[u] ≠ -1)) (List.finRange left.size)

def PhaseCounter (rows : Array (Array Int)) (l r : Array Int) (phases previous : Nat) : Prop :=
  let cutoff := rows.size.sqrt + 1
  (phases ≤ previous ∧ previous ≤ cutoff) ∨
    ∀ a b : Array Int, a.size = l.size → b.size = r.size → InverseExcept (Adjacent rows) a b (-1) →
      phases + matchedCount a ≤ 2 * cutoff + matchedCount l

theorem PhaseCounter.bound {rows : Array (Array Int)} {l r : Array Int} {phases previous : Nat}
    (counter : PhaseCounter rows l r phases previous) (inv : InverseExcept (Adjacent rows) l r (-1)) :
    phases ≤ 2 * (rows.size.sqrt + 1) := by
  rcases counter with ⟨early, small⟩ | late
  · omega
  · have := late l r rfl rfl inv
    omega

theorem PhaseCounter.advance {rows : Array (Array Int)} {l r l' r' : Array Int} {phases previous : Nat}
    {s : BfsState} (counter : PhaseCounter rows l r phases previous)
    (certificate : BfsDistanceCertificate rows l r s) (found : s.1 ≠ -1) (grow : previous < s.1.toNat)
    (inv : InverseExcept (Adjacent rows) l r (-1)) (size : rows.size = l.size)
    (ls : l'.size = l.size) (rs : r'.size = r.size) (additional : matchedCount l < matchedCount l') :
    PhaseCounter rows l' r' (phases + 1) s.1.toNat := by
  let cutoff := rows.size.sqrt + 1
  rcases counter with ⟨early, limited⟩ | late
  · by_cases small : s.1.toNat ≤ cutoff
    · exact Or.inl ⟨by omega, small⟩
    · right
      intro a b aSize bSize candidate
      have delta := certificate.deficit inv found (matchingWithSizes candidate (aSize.trans ls) (bSize.trans rs))
      rw [matchingWithSizes.card, ← size] at delta
      have remaining : matchedCount a - matchedCount l ≤ cutoff := by
        by_contra! excess
        have big := Nat.mul_le_mul (show cutoff + 1 ≤ matchedCount a - matchedCount l by omega)
          (show cutoff + 1 ≤ s.1.toNat by omega)
        have square : rows.size < cutoff * cutoff := Nat.lt_succ_sqrt rows.size
        have strict : cutoff * cutoff ≤ (cutoff + 1) * (cutoff + 1) := by
          apply Nat.mul_le_mul <;> omega
        omega
      change previous ≤ cutoff at limited
      change phases + 1 + matchedCount a ≤ 2 * cutoff + matchedCount l'
      omega
  · right
    intro a b aSize bSize candidate
    have prev := late a b (aSize.trans ls) (bSize.trans rs) candidate
    omega

def PreviousDistance (rows : Array (Array Int)) (l r : Array Int) (previous : Nat) : Prop :=
  ∀ valid : InverseExcept (Adjacent rows) l r (-1),
    ∀ u len, (arrayMatching valid).left u = none → AlternatingWalk (arrayMatching valid) u len → previous < len

theorem PreviousDistance.first (rows : Array (Array Int)) (l r : Array Int) :
    PreviousDistance rows l r 0 := by
  intro valid u len _ walk
  cases walk <;> omega

private theorem add_phase_ticks (root current stepCost before after : Nat)
    (paid : current ≤ root + stepCost * before) (step : after ≤ current + stepCost) :
    after ≤ root + stepCost * (before + 1) := by
  rw [Nat.mul_succ]
  omega

private theorem phase_tick_sum {n m current afterBfs afterDfs : Nat}
    (bfs : afterBfs ≤ current + 1 + layerTicks n m)
    (dfs : afterDfs ≤ afterBfs + augmentationTicks n m) :
    afterDfs ≤ current + phaseTicks n m := by
  unfold phaseTicks
  omega

private theorem finish_ticks (root current n m phases out : Nat)
    (paid : current ≤ root + phaseTicks n m * phases)
    (exit : out ≤ current + 1 + layerTicks n m)
    (bound : phases ≤ 2 * (n.sqrt + 1)) :
    out ≤ root + 1 + layerTicks n m + phaseTicks n m * (2 * (n.sqrt + 1)) := by
  have := Nat.mul_le_mul_left (phaseTicks n m) bound
  omega

theorem solve_matching_sqrt (rows : Array (Array Int)) (left right : Array Int) (t0 : Nat)
    (rowSize : rows.size = left.size) (bounds : RowBounds rows right.size)
    (inv : InverseExcept (Adjacent rows) left right (-1))
    (outerFuel : rows.size < Cpp.fuel) (innerFuel : 3 * EdgeCount rows + 1 < Cpp.fuel) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.bipartite_matching_detail.solve rows left right
    ⦃⇓ out c => ⌜SolveResult rows left right out ∧
      c ≤ t0 + 1 + rows.size + 1 + layerTicks rows.size (EdgeCount rows) +
        phaseTicks rows.size (EdgeCount rows) * (2 * (rows.size.sqrt + 1))⌝⦄ := by
  have layers (l r d q : Array Int) (t : Nat) (hl : l.size = left.size) (hr : r.size = right.size)
      (hi : InverseExcept (Adjacent rows) l r (-1)) :
      ⦃fun c => ⌜c = t⌝⦄ cp.bipartite_matching_detail.alternating_layers rows l r d q
      ⦃⇓ out c => ⌜LayerCertificate rows l r out ∧
        (cp.bipartite_matching_detail.alternating_layers rows l r d q).run t = some (out, c) ∧
        c ≤ t + layerTicks rows.size (EdgeCount rows) ∧ BfsDistanceCertificate rows l r out ∧ LayerWitness rows l r out⌝⦄ := by
    have localRows := rowSize.trans hl.symm
    have edges := valid_row_rights rows r (by simpa [hr] using bounds)
    have fuel : l.size < Cpp.fuel := by omega
    obtain ⟨out, c, run, cert, ticks⟩ := run_of_triple
      (alternating_layers_cost rows l r d q t localRows edges hi fuel)
    obtain ⟨other, time, rerun, distanceSpec⟩ := run_of_triple
      (alternating_layers_distance_spec rows l r d q t localRows edges hi fuel)
    obtain ⟨wit, elapsed, moreRun, witness⟩ := run_of_triple
      (alternating_layers_witness rows l r d q t localRows edges hi fuel)
    rw [run] at rerun moreRun
    have same := (Prod.mk.inj (Option.some.inj rerun)).1
    have equal := (Prod.mk.inj (Option.some.inj moreRun)).1
    exact triple_of_run out c run ⟨cert, run,
      by rw [rowSize, ← hl]; simpa [layerTicks, EdgeCount, Nat.add_assoc] using ticks,
      same.symm ▸ distanceSpec, equal.symm ▸ witness⟩
  have phase (shortest : Int) (l r d edge p : Array Int) (t : Nat)
      (hl : l.size = left.size) (hr : r.size = right.size) (hd : d.size = l.size)
      (hi : InverseExcept (Adjacent rows) l r (-1)) :
      ⦃fun c => ⌜c = t⌝⦄ cp.bipartite_matching_detail.augment_phase rows shortest l r d edge p
      ⦃⇓ out c => ⌜PhaseArrays rows l r out ∧
        (cp.bipartite_matching_detail.augment_phase rows shortest l r d edge p).run t = some (out, c) ∧
        c ≤ t + augmentationTicks rows.size (EdgeCount rows) ∧
        (∀ q : Array Int, shortest ≠ -1 → BfsDistanceCertificate rows l r (shortest,d,q) →
          PreviousDistance rows out.1 out.2.1 shortest.toNat)⌝⦄ := by
    obtain ⟨out, c, run, shape, ticks⟩ := run_of_triple (augment_phase_spec rows shortest l r d edge p t
      (rowSize.trans hl.symm) hd (by simpa [hr] using bounds) hi outerFuel innerFuel)
    refine triple_of_run out c run ⟨shape, run, by simpa [augmentationTicks, Nat.add_assoc] using ticks, ?_⟩
    intro q found bfs valid u len free walk
    obtain ⟨other, time, rerun, growth⟩ := run_of_triple
      (augment_phase_grows_distance rows (shortest,d,q) l r edge p t
        (rowSize.trans hl.symm) hd (by simpa [hr] using bounds) hi bfs found outerFuel innerFuel)
    rw [run] at rerun
    have same := (Prod.mk.inj (Option.some.inj rerun)).1
    have conclusion : ∃ matching : InverseExcept (Adjacent rows) out.1 out.2.1 (-1),
        ∀ x n, (arrayMatching matching).left x = none → AlternatingWalk (arrayMatching matching) x n → shortest.toNat < n :=
      same.symm ▸ growth
    obtain ⟨actual, longer⟩ := conclusion
    exact longer u len free walk
  mvcgen [cp.bipartite_matching_detail.solve, layers, phase]
  case vc1.inv =>
    exact ⟨fun ⟨ret, l, r, _, _, _, _⟩ c => ⌜ret = none ∧ l.size = left.size ∧ r.size = right.size ∧
          InverseExcept (Adjacent rows) l r (-1) ∧ ∃ phases previous : Nat,
            PhaseCounter rows l r phases previous ∧ PreviousDistance rows l r previous ∧
            c ≤ t0 + 1 + rows.size + phaseTicks rows.size (EdgeCount rows) * phases⌝,
      fun ⟨ret, l, r, _, _, _, _⟩ c => ⌜SolveResult rows left right (ret.getD (l, r)) ∧
        c ≤ t0 + 1 + rows.size + 1 + layerTicks rows.size (EdgeCount rows) +
          phaseTicks rows.size (EdgeCount rows) * (2 * (rows.size.sqrt + 1))⌝,
      fun ⟨_, l, _, _, _, _, _⟩ => rows.size - matchedCount l⟩
  all_goals simp +zetaDelta [Cpp.size] at *
  case vc3.hl =>
    obtain ⟨_, hl, hr, honest, paid⟩ := ‹_ = none ∧ _›
    exact hl
  case vc4.hr =>
    obtain ⟨_, hl, hr, honest, paid⟩ := ‹_ = none ∧ _›
    exact hr
  case vc5.hi =>
    obtain ⟨_, hl, hr, honest, paid⟩ := ‹_ = none ∧ _›
    exact honest
  case vc6.step.isFalse.post.success.isTrue =>
    obtain ⟨_, hl, hr, consistent, paid⟩ := ‹_ = none ∧ _›
    obtain ⟨certificate, _, bfsCost, _, _⟩ := ‹LayerCertificate _ _ _ _ ∧ _›
    obtain ⟨rounds, previous, counter, _, cost⟩ := paid
    exact ⟨⟨hl, hr, consistent, certificate.maximum ‹_ = -1› consistent⟩,
      finish_ticks _ _ _ _ _ _ cost (by omega) (counter.bound consistent)⟩
  case vc7.hl =>
    obtain ⟨_, hl, hr, honest, paid⟩ := ‹_ = none ∧ _›
    exact hl
  case vc8.hr =>
    obtain ⟨_, hl, hr, honest, paid⟩ := ‹_ = none ∧ _›
    exact hr
  case vc9.hd => exact (show LayerCertificate _ _ _ _ ∧ _ from ‹LayerCertificate _ _ _ _ ∧ _›).1.1
  case vc10.hi =>
    obtain ⟨_, hl, hr, honest, paid⟩ := ‹_ = none ∧ _›
    exact honest
  case vc11.step.isFalse.post.success.isFalse.post.success =>
    obtain ⟨_, hl, hr, consistent, paid⟩ := ‹_ = none ∧ _›
    obtain ⟨certificate, bfsRun, bfsCost, labels, witness⟩ := ‹LayerCertificate _ _ _ _ ∧ _›
    obtain ⟨shape, phaseRun, dfsCost, longest⟩ := ‹PhaseArrays _ _ _ _ ∧ _›
    have found := ‹_ ≠ -1›
    have more := phase_increases_after_bfs rows _ _ _ _ _ _ _ _ _ _ _
      (rowSize.trans hl.symm) (by simpa [hr] using bounds) outerFuel innerFuel consistent bfsRun
      found phaseRun
    have rowsBound (l : Array Int) (size : l.size = left.size) : matchedCount l ≤ rows.size := by
      rw [rowSize, ← size]
      exact matchedCount_le_size _
    have newBound := rowsBound _ (shape.leftSize.trans hl)
    have decrease (n i j : Nat) (larger : i < j) (limit : j ≤ n) : n - j < n - i := by omega
    obtain ⟨rounds, previous, counter, oldDistance, cost⟩ := paid
    obtain ⟨u, openRoot, walk⟩ := witness.augmenting_walk found (rowSize.trans hl.symm)
      (valid_row_rights rows _ (by simpa [hr] using bounds)) consistent
    have longer := oldDistance consistent u _ openRoot walk
    have newCounter := counter.advance labels found longer consistent (rowSize.trans hl.symm)
      shape.leftSize shape.rightSize more
    have newCost := add_phase_ticks _ _ _ _ _ cost (phase_tick_sum bfsCost dfsCost)
    exact ⟨⟨shape.leftSize.trans hl, shape.rightSize.trans hr, shape.matching,
      rounds + 1, _, newCounter, longest _ found labels, newCost⟩, decrease _ _ _ more newBound⟩
  case vc12.pre =>
    refine ⟨⟨inv, 0, 0, Or.inl ⟨Nat.le_refl _, Nat.zero_le _⟩, ?_, ?_⟩, (Nat.sub_le _ _).trans_lt outerFuel⟩
    · exact PreviousDistance.first rows left right
    · omega
  case vc13.post.success.h_1 =>
    rename_i eq ticks result
    simpa [eq] using result
  case vc14.post.success.h_2 =>
    rename_i eq ticks result
    simpa [eq] using result

end Proofs.BipartiteMatching

open Std.Do Proofs.Cpp Proofs.Cpp.Gen
namespace Proofs.BipartiteMatching

theorem bipartite_matching_time (n m : Int) (edges : Array (Int × Int)) (t0 : Nat)
    (hn : 0 ≤ n) (hm : 0 ≤ m)
    (valid : ∀ e ∈ edges, 0 ≤ e.1 ∧ e.1 < n ∧ 0 ≤ e.2 ∧ e.2 < m)
    (fuel : n.toNat < Cpp.fuel)
    (enough : 3 * edges.size + 1 < Cpp.fuel) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.bipartite_matching n m edges
    ⦃⇓ _ c => ⌜c ≤ t0 + 7 + 9 * n.toNat + m.toNat + 4 * edges.size +
        phaseTicks n.toNat edges.size * (2 * (n.toNat.sqrt + 1))⌝⦄ := by
  have rows (t : Nat) :
      ⦃fun c => ⌜c = t⌝⦄ cp.bipartite_matching_detail.make_rows n m edges
      ⦃⇓ out c => ⌜Rows edges.toList n.toNat out ∧ EdgeCount out = edges.size ∧
        c ≤ t + 1 + 2 * n.toNat + 2 * edges.size⌝⦄ := by
    obtain ⟨out, ticks, run, made, built⟩ := run_of_triple (make_rows_spec n m edges t hn valid)
    obtain ⟨counted, cost, countedRun, count⟩ := run_of_triple (make_rows_edge_count n m edges t hn valid)
    rw [run] at countedRun
    have same : out = counted := (Prod.mk.inj (Option.some.inj countedRun)).1
    exact triple_of_run out ticks run ⟨made, same.symm ▸ count, built.le⟩
  have solved (rows : Array (Array Int)) (t : Nat) (made : Rows edges.toList n.toNat rows)
      (count : EdgeCount rows = edges.size) :=
    solve_matching_sqrt rows (Cpp.replicate n (-1)) (Cpp.replicate m (-1)) t
      (by simpa [Cpp.replicate] using made.1)
      (by simpa [Cpp.replicate] using rows_bounds made (fun e he => by
        have ⟨_, _, h0, hb⟩ := valid e he
        exact ⟨h0, by omega⟩))
      (unmatched_replicas _ n m) (by simpa [made.1] using fuel) (by simpa [count] using enough)
  mvcgen [cp.bipartite_matching, rows, solved]
  all_goals simp +zetaDelta at *
  case vc1.made => exact (show Rows _ _ _ ∧ _ from ‹Rows _ _ _ ∧ _›).1
  case vc2.count =>
    exact (show Rows _ _ _ ∧ (EdgeCount _ = _ ∧ _) from ‹Rows _ _ _ ∧ _›).2.1
  case vc3.isTrue.post.success.post.success =>
    obtain ⟨made, count, built⟩ := ‹Rows _ _ _ ∧ _›
    obtain ⟨correct, cost⟩ := ‹SolveResult _ _ _ _ ∧ _›
    rw [made.1, count] at cost
    unfold layerTicks at cost
    omega
  case vc4.isFalse =>
    exact False.elim (not_lt_of_ge hm (‹0 ≤ n → m < 0› hn))

theorem bipartite_matching_spec (n m : Int) (edges : Array (Int × Int)) (t0 : Nat)
    (hn : 0 ≤ n) (hm : 0 ≤ m)
    (valid : ∀ e ∈ edges, 0 ≤ e.1 ∧ e.1 < n ∧ 0 ≤ e.2 ∧ e.2 < m)
    (fuel : n.toNat < Cpp.fuel)
    (enough : 3 * edges.size + 1 < Cpp.fuel) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.bipartite_matching n m edges
    ⦃⇓ out _ => ⌜out.1.size = n.toNat ∧ out.2.size = m.toNat ∧
      InverseExcept (ListedEdge edges) out.1 out.2 (-1) ∧
      (∀ m : Matching (fun (u : Fin out.1.size) (v : Fin out.2.size) => ListedEdge edges u v),
        m.edges.length ≤ matchedCount out.1)⌝⦄ := by
  have rows (t : Nat) :
      ⦃fun c => ⌜c = t⌝⦄ cp.bipartite_matching_detail.make_rows n m edges
      ⦃⇓ out _ => ⌜Rows edges.toList n.toNat out ∧ EdgeCount out = edges.size⌝⦄ := by
    obtain ⟨out, ticks, run, made, _⟩ := run_of_triple (make_rows_spec n m edges t hn valid)
    obtain ⟨counted, cost, countedRun, count⟩ := run_of_triple (make_rows_edge_count n m edges t hn valid)
    rw [run] at countedRun
    have same : out = counted := (Prod.mk.inj (Option.some.inj countedRun)).1
    exact triple_of_run out ticks run ⟨made, same.symm ▸ count⟩
  have solved (rows : Array (Array Int)) (t : Nat) (made : Rows edges.toList n.toNat rows)
      (count : EdgeCount rows = edges.size) :=
    solve_matching_spec rows (Cpp.replicate n (-1)) (Cpp.replicate m (-1)) t
      (by simpa [Cpp.replicate] using made.1)
      (by simpa [Cpp.replicate] using rows_bounds made (fun e he => by
        have ⟨_, _, h0, hb⟩ := valid e he
        exact ⟨h0, by omega⟩))
      (unmatched_replicas _ n m) (by simpa [made.1] using fuel) (by simpa [count] using enough)
  mvcgen [cp.bipartite_matching, rows, solved]
  all_goals simp +zetaDelta at *
  case vc1.made => exact (show Rows _ _ _ ∧ _ from ‹Rows _ _ _ ∧ _›).1
  case vc2.count =>
    exact (show Rows _ _ _ ∧ EdgeCount _ = _ from ‹Rows _ _ _ ∧ _›).2
  case vc3.isTrue.post.success.post.success =>
    obtain ⟨made, _⟩ := ‹Rows _ _ _ ∧ _›
    exact public_result made ‹SolveResult _ _ _ _›
  case vc4.isFalse =>
    exact False.elim (not_lt_of_ge hm (‹0 ≤ n → m < 0› hn))

/-- Counting the outer adjacency array, edge entries, mate arrays, and the four work arrays. -/
def storedEntries (rows : Array (Array Int)) (left right distance queue cursor path : Array Int) : Nat :=
  rows.size + EdgeCount rows + left.size + right.size + distance.size + queue.size + cursor.size + path.size

theorem DfsStack.workspace {rows : Array (Array Int)} {left right distance cursor path : Array Int}
    (stack : DfsStack rows left right distance cursor path) (queue : Array Int)
    (size : rows.size = left.size) (queueBound : queue.size ≤ left.size) :
    storedEntries rows left right distance queue cursor path ≤ EdgeCount rows + 6 * left.size + right.size := by
  have pathBound := stack.stack_size
  have dSize := stack.size
  have cSize := stack.cursor.1
  unfold storedEntries
  omega

theorem LayerFrame.workspace {rows : Array (Array Int)} {left right : Array Int} {i : Int} {s : BfsState}
    (frame : LayerFrame rows left right i s) (cursor path : Array Int)
    (size : rows.size = left.size) (cursorBound : cursor.size ≤ left.size) (pathBound : path.size ≤ left.size) :
    storedEntries rows left right s.2.1 s.2.2 cursor path ≤ EdgeCount rows + 6 * left.size + right.size := by
  have queueBound := frame.frontier.queue_size
  have dSize := frame.size
  unfold storedEntries
  omega

end Proofs.BipartiteMatching
