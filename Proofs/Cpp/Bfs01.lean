import Proofs.Cpp.Gen.Bfs01
import Proofs.Cpp.Lib.Basic
import Proofs.Math.Bfs01Math

/-!
# 0-1 BFS

The two pending buckets cover every labeled vertex that is not settled.
Relaxation preserves that coverage and pays for new queue entries from a
potential of two credits per vertex. The library's model reads each settled
vertex's adjacency row once. The terminating run returns the least cost of a
walk, with -1 exactly at unreachable vertices.
-/

open Std.Do Proofs.Cpp Proofs.Cpp.Gen

namespace Proofs.Bfs01Build

abbrev InputEdge := Int × Int × Int

def row (processed : List InputEdge) (u : Nat) : List (Int × Int) :=
  (processed.filter fun e => e.1 == (u : Int)).map Prod.snd

def Represents (adj : Array (Array (Int × Int))) (n : Nat) (processed : List InputEdge) : Prop :=
  adj.size = n ∧ ∀ u, u < n → adj[u]!.toList = row processed u

theorem row_snoc (es : List InputEdge) (e : InputEdge) (u : Nat) :
    row (es ++ [e]) u = row es u ++ (if e.1 = (u : Int) then [e.2] else []) := by
  unfold row
  rw [List.filter_append, List.map_append]
  by_cases h : e.1 = (u : Int) <;> simp [h]

theorem builder_append {adj : Array (Array (Int × Int))} {n : Nat} {processed : List InputEdge}
    (h : Represents adj n processed) (e : InputEdge) (he : 0 ≤ e.1 ∧ e.1 < (n : Int)) :
    Represents (set adj e.1 ((get adj e.1).push e.2)) n (processed ++ [e]) := by
  refine ⟨by simp [h.1], ?_⟩
  intro u hu
  have hb : e.1.toNat < adj.size := by rw [h.1]; omega
  rw [getElemBang_set _ _ _ _ hb, row_snoc]
  by_cases hEq : u = e.1.toNat
  · have hi : e.1 = (u : Int) := by omega
    rw [ite_eq_left hEq, ite_eq_left hi, get_eq, Array.toList_push, h.2 _ (by omega), hEq]
  · have hi : e.1 ≠ (u : Int) := by omega
    rw [ite_eq_right hEq, ite_eq_right hi, List.append_nil, h.2 _ hu]

theorem build_spec (n : Int) (edges : Array InputEdge)
    (valid : ∀ e ∈ edges.toList, 0 ≤ e.1 ∧ e.1 < n) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.bfs01_detail.build n edges
    ⦃⇓ adj c => ⌜Represents adj n.toNat edges.toList ∧ c = t0 + 1 + 2 * n.toNat + 2 * edges.size⌝⦄ := by
  mvcgen [cp.bfs01_detail.build]
  case inv1 =>
    exact ⇓⟨xs, adj⟩ c => ⌜Represents adj n.toNat (xs.prefix.map (get edges)) ∧
      c = t0 + 1 + n.toNat + 2 * xs.prefix.length⌝
  all_goals simp +zetaDelta at *
  case vc1.step =>
    rename_i pref cur suff hcur adj ticks h _ _ _ _ _
    have hm : get edges cur ∈ edges.toList := by
      rw [← range_map_get, hcur, List.map_append]
      simp
    have he := valid (get edges cur).1 (get edges cur).2.1 (get edges cur).2.2 (by simpa using hm)
    exact ⟨builder_append h.1 _ (by omega), by omega⟩
  case vc2.pre =>
    refine ⟨⟨by simp [replicate], ?_⟩, by assumption⟩
    intro u hu
    simp [replicate, getElem!_pos, hu, row]
  case vc3.post.success =>
    rename_i adj ticks h
    rw [range_map_get] at h
    have ht : (range 0 (size edges)).length = edges.size := by simp [range, size]
    exact ⟨h.1, by have := h.1.1; omega⟩

end Proofs.Bfs01Build

open Std.Do Proofs.Cpp Proofs.Cpp.Gen

namespace Proofs.Bfs01Row

abbrev State := Array Int × Array Int × Array Int

def update (d : Int) (state : State) (edge : Int × Int) : State :=
  let (dist, cur, nxt) := state
  let (v, w) := edge
  let nd := d + w
  if dist[v.toNat]! = -1 ∨ nd < dist[v.toNat]! then
    if w = 0 then (set dist v nd, cur.push v, nxt)
    else (set dist v nd, cur, nxt.push v)
  else state

theorem relax_row_spec (d : Int) (row : Array (Int × Int)) (dist cur nxt : Array Int) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.bfs01_detail.relax_row d row dist cur nxt
    ⦃⇓ state c => ⌜state = row.toList.foldl (update d) (dist, cur, nxt) ∧
      c ≤ t0 + 1 + 2 * row.size⌝⦄ := by
  mvcgen [cp.bfs01_detail.relax_row]
  case inv1 =>
    exact ⇓⟨xs, dist', cur', nxt'⟩ c =>
      ⌜(dist', cur', nxt') = xs.prefix.foldl (update d) (dist, cur, nxt) ∧
        c ≤ t0 + 1 + 2 * xs.prefix.length⌝
  all_goals simp +zetaDelta [List.foldl_append] at *
  case vc1.step.isTrue.isTrue =>
    have h := ‹_ = List.foldl (update d) (dist, cur, nxt) _ ∧ _›
    refine ⟨?_, by have := h.2; omega⟩
    rw [← h.1]
    have hbetter := ‹Cpp.get _ _ = -1 ∨ _ < Cpp.get _ _›
    have hzero := ‹(_ : Int) = 0›
    simp only [update, ← get_eq, ite_eq_left hbetter, ite_eq_left hzero]
  case vc2.step.isTrue.isFalse =>
    have h := ‹_ = List.foldl (update d) (dist, cur, nxt) _ ∧ _›
    refine ⟨?_, by have := h.2; omega⟩
    rw [← h.1]
    have hbetter := ‹Cpp.get _ _ = -1 ∨ _ < Cpp.get _ _›
    have hnonzero := ‹¬ (_ : Int) = 0›
    simp only [update, ← get_eq, ite_eq_left hbetter, ite_eq_right hnonzero]
  case vc3.step.isFalse =>
    have h := ‹_ = List.foldl (update d) (dist, cur, nxt) _ ∧ _›
    have hskip := ‹¬ Cpp.get _ _ = -1 ∧ Cpp.get _ _ ≤ _›
    refine ⟨?_, by have := h.2; omega⟩
    rw [← h.1]
    simp [update, ← get_eq, hskip.1, Int.not_lt.mpr hskip.2]
  case vc4.pre => omega
  case vc5.post.success => assumption

end Proofs.Bfs01Row

open Std.Do Proofs.Cpp Proofs.Cpp.Gen

namespace Proofs.Bfs01Fold

open Bfs01Math Bfs01Row BellmanFordMath

def label (a : Array Int) (u : Nat) : Int := if u < a.size then a[u]! else -1

def queue (a : Array Int) : List Nat := a.toList.map Int.toNat

def validQueue (n : Nat) (a : Array Int) : Prop :=
  ∀ x ∈ a.toList, 0 ≤ x ∧ x.toNat < n

theorem label_set (a : Array Int) (u x : Int) (hu : u.toNat < a.size) :
    label (Cpp.set a u x) = upd (label a) u.toNat x := by
  funext v
  simp only [label, size_set, upd]
  rw [getElemBang_set _ _ _ _ hu]
  by_cases h : v = u.toNat
  · subst v
    simp [hu]
  · simp [h]

theorem queue_push (a : Array Int) (v : Int) :
    queue (a.push v) = queue a ++ [v.toNat] := by simp [queue]

theorem valid_push {n : Nat} {a : Array Int} {v : Int}
    (h : validQueue n a) (hv : 0 ≤ v ∧ v.toNat < n) : validQueue n (a.push v) := by
  intro x hx
  simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hx
  rcases hx with hx | rfl
  · exact h x hx
  · exact hv

abbrev rowEdge (u : Nat) (e : Int × Int) : Edge := (u, e.1.toNat, e.2)

def room (n i : Nat) (d : Int) (state : State) : Nat :=
  credits (List.range n) d (label state.1) + (state.2.1.size - i) + state.2.2.size

def deposit (n : Nat) (d : Int) (state : State) : Nat :=
  credits (List.range n) d (label state.1) + state.2.2.size

structure Invariant (n i : Nat) (edges : List Edge) (s u : Nat) (done : Nat → Prop)
    (d : Int) (seen : List Edge) (st : State) : Prop where
  sized : st.1.size = n
  source : label st.1 u = d
  current : validQueue n st.2.1
  next : validQueue n st.2.2
  cursor : i < st.2.1.size
  scan : Scan edges s (label st.1) done d ((queue st.2.1).drop i) (queue st.2.2)
  shape : QueueShape (label st.1) d (queue st.2.1)
  nextShape : QueueShape (label st.1) (d + 1) (queue st.2.2)
  relaxed : Relaxed seen (label st.1) d

theorem step {n i : Nat} {edges : List Edge} {s u : Nat} {done : Nat → Prop} {d : Int}
    {seen : List Edge} {st : State} (inv : Invariant n i edges s u done d seen st)
    (hd : 0 ≤ d) (e : Int × Int) (he : rowEdge u e ∈ edges)
    (hv : 0 ≤ e.1 ∧ e.1.toNat < n) (hw : e.2 = 0 ∨ e.2 = 1) :
    Invariant n i edges s u done d (seen ++ [rowEdge u e]) (update d st e) ∧
      room n i d (update d st e) ≤ room n i d st ∧
      deposit n d (update d st e) ≤ deposit n d st ∧
      (queue (update d st e).2.1).take (i + 1) = (queue st.2.1).take (i + 1) := by
  rcases st with ⟨a, cur, nxt⟩
  rcases e with ⟨v, w⟩
  change rowEdge u (v, w) ∈ edges at he
  have hb : v.toNat < a.size := by simpa only [inv.sized] using hv.2
  have hget : label a v.toNat = a[v.toNat]! := by simp [label, hb]
  have hi : i ≤ (queue cur).length := by
    have hcur : i < cur.size := inv.cursor
    simp [queue]
    omega
  change w = 0 ∨ w = 1 at hw
  by_cases improve : label a v.toNat = -1 ∨ d + w < label a v.toNat
  · have hdw : d + w ≠ -1 := by omega
    have sourceNe : u ≠ v.toNat := by
      intro h
      have hsrc := inv.source
      change label a u = d at hsrc
      rw [← h] at improve
      omega
    have different : ¬ done v.toNat := by
      intro hvDone
      obtain ⟨hl, hm⟩ := inv.scan.exact v.toNat hvDone
      have hs : label a u ≠ -1 := by
        have hsrc := inv.source
        change label a u = d at hsrc
        omega
      have forbid := no_relax_settled inv.scan.witness (rowEdge u (v, w)) he hs hl hm
      change ¬ (label a v.toNat = -1 ∨ label a u + w < label a v.toNat) at forbid
      have hsrc := inv.source
      change label a u = d at hsrc
      exact forbid (hsrc.symm ▸ improve)
    have hc : label a v.toNat = -1 ∨ label a v.toNat = d ∨ label a v.toNat = d + 1 := by
      by_cases unknown : label a v.toNat = -1
      · exact Or.inl unknown
      · rcases inv.scan.buckets v.toNat different unknown with h | h
        · exact Or.inr (Or.inl h.1)
        · exact Or.inr (Or.inr h.1)
    have hpay : credits (List.range n) d (upd (label a) v.toNat (d + w)) + 1 ≤
        credits (List.range n) d (label a) :=
      credits_relax (List.range n) (List.mem_range.mpr hv.2)
      (credit_relax hd hw hc improve)
    have sc := inv.scan.improve hd (rowEdge u (v, w)) he hw inv.source improve
    have rel := relaxed_update (e := rowEdge u (v, w)) inv.relaxed hdw
      (show label a v.toNat = -1 ∨ d + w ≤ label a v.toNat by omega)
    have origin : label (Cpp.set a v (d + w)) u = d := by
      rw [label_set _ _ _ hb, upd_ne _ _ _ _ sourceNe]
      exact inv.source
    have sized : (Cpp.set a v (d + w)).size = n := by simpa only [size_set] using inv.sized
    have hb0 : a[v.toNat]! = -1 ∨ d + w < a[v.toNat]! := by rwa [← hget]
    rcases hw with rfl | rfl
    · have hb0' : a[v.toNat]! = -1 ∨ d < a[v.toNat]! := by simpa only [Int.add_zero] using hb0
      simp only [Int.add_zero] at hpay
      simp only [update, Int.add_zero, ite_eq_left hb0', ite_true] at ⊢
      have hs := inv.shape.enqueue v.toNat (show d ≠ -1 by omega) (by simpa using improve)
      have hn := inv.nextShape.update v.toNat d (show d ≠ -1 by omega) (by simpa using improve)
      rw [← Int.add_zero d] at hs hn
      have curpos : i < (cur.push v).size := by
        have hcur : i < cur.size := inv.cursor
        simp
        omega
      refine ⟨⟨by simpa using sized, by simpa using origin, valid_push inv.current hv,
        inv.next, curpos, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
      · simpa [rowEdge, label_set, hb, queue_push, List.drop_append_of_le_length hi] using sc
      · simpa [label_set, hb, queue_push] using hs
      · simpa [label_set, hb] using hn
      · simpa [rowEdge, label_set, hb] using rel
      · simp only [room, label_set, hb, Array.size_push]
        have hcur : i < cur.size := inv.cursor
        omega
      · simp only [deposit, label_set, hb]
        omega
      · rw [queue_push, List.take_append_of_le_length]
        have hcur : i < cur.size := inv.cursor
        simpa [queue] using Nat.succ_le_of_lt hcur
    · simp only [update, ite_eq_left hb0, Int.reduceEq, ite_false] at ⊢
      have hs := inv.shape.update v.toNat (d + 1) hdw improve
      have hn := inv.nextShape.enqueue v.toNat hdw improve
      refine ⟨⟨sized, origin, inv.current, valid_push inv.next hv,
        inv.cursor, ?_, ?_, ?_, ?_⟩, ?_, ?_, trivial⟩
      · simpa [rowEdge, label_set, hb, queue_push] using sc
      · simpa [label_set, hb] using hs
      · simpa [label_set, hb, queue_push] using hn
      · simpa [rowEdge, label_set, hb] using rel
      · simp only [room, label_set, hb, Array.size_push]
        omega
      · simp only [deposit, label_set, hb, Array.size_push]
        omega
  · have hb0 : ¬ (a[v.toNat]! = -1 ∨ d + w < a[v.toNat]!) := by rwa [← hget]
    simp only [update, ite_eq_right hb0]
    exact ⟨⟨inv.sized, inv.source, inv.current, inv.next, inv.cursor, inv.scan, inv.shape,
      inv.nextShape, relaxed_skip inv.relaxed improve⟩, Nat.le_refl _, Nat.le_refl _, trivial⟩

theorem fold {n i : Nat} {edges : List Edge} {s u : Nat} {done : Nat → Prop} {d : Int}
    (row : List (Int × Int)) {seen : List Edge} {st : State}
    (inv : Invariant n i edges s u done d seen st) (hd : 0 ≤ d)
    (valid : ∀ e ∈ row, rowEdge u e ∈ edges ∧ (0 ≤ e.1 ∧ e.1.toNat < n) ∧ (e.2 = 0 ∨ e.2 = 1)) :
    Invariant n i edges s u done d (seen ++ row.map (rowEdge u)) (row.foldl (update d) st) ∧
      room n i d (row.foldl (update d) st) ≤ room n i d st ∧
      deposit n d (row.foldl (update d) st) ≤ deposit n d st ∧
      (queue (row.foldl (update d) st).2.1).take (i + 1) = (queue st.2.1).take (i + 1) := by
  induction row generalizing seen st with
  | nil => exact ⟨by simpa using inv, Nat.le_refl _, Nat.le_refl _, rfl⟩
  | cons e tail ih =>
    obtain ⟨he, hv, hw⟩ := valid e (List.mem_cons_self ..)
    obtain ⟨after, hr, hp, htake⟩ := step inv hd e he hv hw
    obtain ⟨final, hr', hp', htake'⟩ :=
      ih after (fun f hf => valid f (List.mem_cons_of_mem _ hf))
    refine ⟨?_, Nat.le_trans hr' hr, Nat.le_trans hp' hp, htake'.trans htake⟩
    simpa only [List.map_cons, List.foldl_cons, List.append_assoc, List.singleton_append] using final

end Proofs.Bfs01Fold

namespace Proofs.Bfs01Layer

open Std.Do Cpp Cpp.Gen Bfs01Math Bfs01Row Bfs01Fold BellmanFordMath

structure GraphRows (n : Nat) (adj : Array (Array (Int × Int))) (edges : List Edge) : Prop where
  weight : ∀ e ∈ edges, 0 ≤ e.2.2
  valid : ∀ u < n, ∀ e ∈ adj[u]!.toList,
    rowEdge u e ∈ edges ∧ (0 ≤ e.1 ∧ e.1.toNat < n) ∧ (e.2 = 0 ∨ e.2 = 1)
  complete : ∀ u < n, ∀ e ∈ edges, e.1 = u → e ∈ adj[u]!.toList.map (rowEdge u)
  rowSize : ∀ u < n, adj[u]!.size = (edges.filter fun e => e.1 == u).length

structure LayerInv (n i : Nat) (edges : List Edge) (s : Nat) (done : List Nat)
    (d : Int) (st : State) : Prop where
  sized : st.1.size = n
  current : validQueue n st.2.1
  next : validQueue n st.2.2
  cursor : i ≤ st.2.1.size
  scan : Scan edges s (label st.1) (· ∈ done) d ((queue st.2.1).drop i) (queue st.2.2)
  shape : QueueShape (label st.1) d (queue st.2.1)
  nextShape : QueueShape (label st.1) (d + 1) (queue st.2.2)
  distinct : done.Nodup
  past : ∀ u ∈ done, label st.1 u < d ∨ u ∈ (queue st.2.1).take i

theorem queue_length (a : Array Int) : (queue a).length = a.size := by simp [queue]

theorem at_cursor {cur : Array Int} {i : Nat} (hi : i < cur.size) :
    (queue cur)[i]'(by simpa only [queue_length] using hi) = cur[i]!.toNat := by
  simp [queue, getElem!_pos, hi]

theorem cursor_labels {n i : Nat} {a cur : Array Int} (hn : a.size = n)
    (hv : validQueue n cur) (hi : i < cur.size) :
    (cur[i]!).toNat < n ∧ label a (cur[i]!).toNat = a[(cur[i]!).toNat]! := by
  have hmem : cur[i]! ∈ cur.toList := by rw [getElem!_pos cur i hi]; exact Array.getElem_mem_toList hi
  have hb := (hv _ hmem).2
  exact ⟨hb, by simp [label, hn, hb]⟩

theorem same_settled {edges : List Edge} {s : Nat} {labels newer : Nat → Int} {done : Nat → Prop}
    (before : Witness edges s labels) (after : Witness edges s newer)
    (exactBefore : Exact edges s labels done) (exactAfter : Exact edges s newer done)
    {u : Nat} (hu : done u) : newer u = labels u := by
  obtain ⟨b, hb⟩ := exactBefore u hu
  obtain ⟨a, ha⟩ := exactAfter u hu
  obtain ⟨k, old⟩ := before u b
  obtain ⟨l, new⟩ := after u a
  exact Int.le_antisymm (ha _ _ old) (hb _ _ new)

theorem settle {n i : Nat} {adj : Array (Array (Int × Int))} {edges : List Edge} {s : Nat}
    {done : List Nat} {d : Int} {a cur nxt : Array Int}
    (graph : GraphRows n adj edges) (inv : LayerInv n i edges s done d (a, cur, nxt))
    (hi : i < cur.size) (hd : 0 ≤ d) (active : a[(cur[i]!).toNat]! = d) :
    let u := (cur[i]!).toNat
    let st := adj[u]!.toList.foldl (update d) (a, cur, nxt)
    LayerInv n (i + 1) edges s (u :: done) d st ∧
      room n (i + 1) d st + 1 ≤ room n i d (a, cur, nxt) ∧
      deposit n d st ≤ deposit n d (a, cur, nxt) ∧
      rowWork edges (u :: done) = rowWork edges done + adj[u]!.size := by
  dsimp only
  let u := (cur[i]!).toNat
  let row := adj[u]!.toList
  let st := row.foldl (update d) (a, cur, nxt)
  change LayerInv n (i + 1) edges s (u :: done) d st ∧
    room n (i + 1) d st + 1 ≤ room n i d (a, cur, nxt) ∧
    deposit n d st ≤ deposit n d (a, cur, nxt) ∧
    rowWork edges (u :: done) = rowWork edges done + adj[u]!.size
  change a[u]! = d at active
  have hq : i < (queue cur).length := by simpa only [queue_length] using hi
  obtain ⟨hu, hlabel⟩ := cursor_labels inv.sized inv.current hi
  have hactive : label a u = d := hlabel.trans active
  have here : (queue cur)[i] = u := at_cursor hi
  have fresh : u ∉ done := by
    intro hm
    rcases inv.past u hm with hlt | earlier
    · exact (Int.ne_of_lt hlt hactive).elim
    · have sep := List.nodup_append.mp (show ((queue cur).take i ++ (queue cur).drop i).Nodup by
        simpa only [List.take_append_drop] using inv.shape.1)
      have live : u ∈ (queue cur).drop i := by
        rw [List.drop_eq_getElem_cons hq, here]
        simp
      exact (sep.2.2 u earlier u live rfl).elim
  have rowInv : Invariant n i edges s u (· ∈ done) d [] (a, cur, nxt) :=
    ⟨inv.sized, hactive, inv.current, inv.next, hi, inv.scan, inv.shape, inv.nextShape, by simp [Relaxed]⟩
  obtain ⟨after, hroom, hdeposit, htake⟩ := fold row rowInv hd (graph.valid u hu)
  change Invariant n i edges s u (· ∈ done) d (row.map (rowEdge u)) st at after
  have hq' : i < (queue st.2.1).length := by simpa only [queue_length] using after.cursor
  have here' : (queue st.2.1)[i] = u := by
    have he := congrArg (fun l : List Nat => l[i]?) htake
    have hs : i + 1 ≤ (queue st.2.1).length := Nat.succ_le_of_lt hq'
    have hs' : i + 1 ≤ (queue cur).length := Nat.succ_le_of_lt hq
    rw [List.take_succ_eq_append_getElem hq', List.take_succ_eq_append_getElem hq] at he
    have hl : ((queue st.2.1).take i).length = i := by simp [Nat.min_eq_left (by omega : i ≤ (queue st.2.1).length)]
    have hr : ((queue cur).take i).length = i := by simp [Nat.min_eq_left (by omega : i ≤ (queue cur).length)]
    simpa [List.getElem?_append_right, hl, hr, here, List.getElem?_eq_getElem hq'] using he
  have scanAfter := after.scan
  rw [List.drop_eq_getElem_cons hq', here'] at scanAfter
  have scanned := scanAfter.finish_row graph.weight after.source hd
    (fun e he heq => after.relaxed e (graph.complete u hu e he heq))
  refine ⟨⟨after.sized, after.current, after.next, Nat.succ_le_of_lt after.cursor, ?_,
    after.shape, after.nextShape, List.nodup_cons.mpr ⟨fresh, inv.distinct⟩, ?_⟩, ?_, hdeposit, ?_⟩
  · simpa only [List.mem_cons, or_comm] using scanned
  · intro v hv
    rcases List.mem_cons.mp hv with rfl | old
    · right
      rw [List.take_succ_eq_append_getElem hq', here']
      simp
    · rcases inv.past v old with less | earlier
      · left
        rwa [same_settled inv.scan.witness after.scan.witness inv.scan.exact after.scan.exact old]
      · rw [htake]
        right
        rw [List.take_succ_eq_append_getElem hq]
        exact List.mem_append_left _ earlier
  · change room n i d st ≤ _ at hroom
    unfold room at hroom ⊢
    have hcur : i < st.2.1.size := after.cursor
    omega
  · change (edges.filter fun e => e.1 == u).length + rowWork edges done = _
    rw [graph.rowSize u hu, Nat.add_comm]

theorem skip {n i : Nat} {edges : List Edge} {s : Nat} {done : List Nat} {d : Int}
    {a cur nxt : Array Int} (inv : LayerInv n i edges s done d (a, cur, nxt))
    (hi : i < cur.size) (stale : a[(cur[i]!).toNat]! ≠ d) :
    LayerInv n (i + 1) edges s done d (a, cur, nxt) ∧
      room n (i + 1) d (a, cur, nxt) + 1 ≤ room n i d (a, cur, nxt) := by
  have hq : i < (queue cur).length := by simpa only [queue_length] using hi
  have hl := (cursor_labels inv.sized inv.current hi).2
  have h := inv.scan
  have he := at_cursor hi
  rw [List.drop_eq_getElem_cons hq, he] at h
  refine ⟨⟨inv.sized, inv.current, inv.next, Nat.succ_le_of_lt hi, ?_, inv.shape,
    inv.nextShape, inv.distinct, ?_⟩, ?_⟩
  · exact ⟨h.start, h.witness, h.closed, h.exact, pop_stale h.buckets (Or.inl (hl ▸ stale))⟩
  · intro v hv
    rcases inv.past v hv with hold | hold
    · exact Or.inl hold
    · exact Or.inr (by rw [List.take_succ_eq_append_getElem hq]; exact List.mem_append_left _ hold)
  · simp only [room]
    omega

def layerPost (n : Nat) (edges : List Edge) (s : Nat) (done : List Nat) (d : Int)
    (initial result : State) (t0 t : Nat) : Prop :=
  ∃ done',
    LayerInv n result.2.1.size edges s done' d result ∧
    room n result.2.1.size d result < room n 0 d initial ∧
    deposit n d result ≤ deposit n d initial ∧
    t + 2 * room n result.2.1.size d result + 2 * rowWork edges done ≤
      t0 + 2 + 2 * room n 0 d initial + 2 * rowWork edges done'

theorem scan_layer_spec {n : Nat} {adj : Array (Array (Int × Int))} {edges : List Edge} {s : Nat}
    {done : List Nat} {d : Int} {a cur nxt : Array Int}
    (graph : GraphRows n adj edges) (initial : LayerInv n 0 edges s done d (a, cur, nxt))
    (hd : 0 ≤ d) (nonempty : 0 < cur.size) (hFuel : room n 0 d (a, cur, nxt) < fuel) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.bfs01_detail.scan_layer d adj a cur nxt
    ⦃⇓ result t => ⌜layerPost n edges s done d (a, cur, nxt) result t0 t⌝⦄ := by
  mvcgen [cp.bfs01_detail.scan_layer, relax_row_spec]
  case vc1.inv =>
    exact ⟨fun ⟨dist, cur', nxt', i⟩ t => ⌜0 ≤ i ∧ (i = 0 → cur'.size = cur.size) ∧
      ∃ done', LayerInv n i.toNat edges s done' d (dist, cur', nxt') ∧
      room n i.toNat d (dist, cur', nxt') + i.toNat ≤ room n 0 d (a, cur, nxt) ∧
      deposit n d (dist, cur', nxt') ≤ deposit n d (a, cur, nxt) ∧
      t + 2 * room n i.toNat d (dist, cur', nxt') + 2 * rowWork edges done ≤
        t0 + 1 + 2 * room n 0 d (a, cur, nxt) + 2 * rowWork edges done'⌝,
      fun ⟨dist, cur', nxt', _⟩ t => ⌜layerPost n edges s done d (a, cur, nxt) (dist, cur', nxt') t0 t⌝,
      fun ⟨dist, cur', nxt', i⟩ => room n i.toNat d (dist, cur', nxt')⟩
  all_goals simp +zetaDelta at *
  case vc2.step.isTrue =>
    rename_i b _ _ _ _ _ _ ticks hinv hguard
    rcases b with ⟨aa, cc, nn, ii⟩
    simp only [Prod.fst, Prod.snd, size] at *
    obtain ⟨hpos, hz, done', hinv, hroom, hdeposit, ht⟩ := hinv
    have hc : ii.toNat ≤ cc.size := hinv.cursor
    have hsize : ii.toNat = cc.size := by omega
    have hne : ii ≠ 0 := by
      intro he
      have hs : cc.size = cur.size := hz he
      rw [he] at hsize
      simp at hsize
      omega
    rw [hsize] at hinv hroom ht
    have hnat : 0 < cc.size := by
      rw [← hsize]
      omega
    refine ⟨done', hinv, ?_, hdeposit, ?_⟩
    · change room n cc.size d (aa, cc, nn) < room n 0 d (a, cur, nxt)
      omega
    · change ticks + 1 + 2 * room n cc.size d (aa, cc, nn) + 2 * rowWork edges done ≤ _
      omega
  case vc3.step.isFalse.isTrue.post.success =>
    rename_i b _ _ _ _ _ _ ticks0 hinv _ _ r _ _ _ _ ticks hi ha hstep
    rcases b with ⟨aa, cc, nn, ii⟩
    simp only [Prod.fst, Prod.snd, size] at *
    obtain ⟨hpos, _, done', hinv, hroom, hdeposit, ht⟩ := hinv
    have hi' : ii.toNat < cc.size := by omega
    have hinc : (ii + 1).toNat = ii.toNat + 1 := by omega
    have active : aa[(cc[ii.toNat]!).toNat]! = d := by simpa only [get_eq] using ha
    obtain ⟨after, hr, hp, hwork⟩ := settle graph hinv hi' hd active
    simp only [get_eq, ← Array.foldl_toList] at hstep
    rw [← hstep.1] at after hr hp
    have hstepCost := hstep.2
    refine ⟨⟨by omega, by omega, (cc[ii.toNat]!).toNat :: done', ?_,
      ?_, Nat.le_trans hp hdeposit, ?_⟩, ?_⟩
    · rw [hinc]
      exact after
    · rw [hinc]
      omega
    · rw [hinc, hwork]
      omega
    · rw [hinc]
      omega
  case vc4.step.isFalse.isFalse =>
    rename_i b _ _ _ _ _ _ ticks hinv _ _ _ hi hskip
    rcases b with ⟨aa, cc, nn, ii⟩
    simp only [Prod.fst, Prod.snd, size] at *
    obtain ⟨hpos, _, done', hinv, hroom, hdeposit, ht⟩ := hinv
    have hi' : ii.toNat < cc.size := by omega
    have hinc : (ii + 1).toNat = ii.toNat + 1 := by omega
    have stale : aa[(cc[ii.toNat]!).toNat]! ≠ d := by simpa only [get_eq] using hskip
    obtain ⟨after, hr⟩ := skip hinv hi' stale
    refine ⟨⟨by omega, by omega, done', ?_, ?_, hdeposit, ?_⟩, ?_⟩
    · rw [hinc]; exact after
    · rw [hinc]; omega
    · rw [hinc]; omega
    · rw [hinc]; omega
  case vc5.pre => exact ⟨⟨done, initial, by omega⟩, hFuel⟩
  case vc6.post.success => assumption

end Proofs.Bfs01Layer

namespace Proofs.Cpp.Bfs01

open Std.Do Cpp Cpp.Gen Bfs01Math Bfs01Row Bfs01Fold Bfs01Layer BellmanFordMath Bfs01Build

def edgeOf (e : InputEdge) : Edge := (e.1.toNat, e.2.1.toNat, e.2.2)

def Valid (n : Int) (e : InputEdge) : Prop :=
  0 ≤ e.1 ∧ e.1 < n ∧ 0 ≤ e.2.1 ∧ e.2.1 < n ∧ (e.2.2 = 0 ∨ e.2.2 = 1)

theorem row_eq_filter (es : List InputEdge) (u : Nat) (h : ∀ e ∈ es, 0 ≤ e.1) :
    (row es u).map (rowEdge u) = (es.map edgeOf).filter (fun e => e.1 == u) := by
  induction es with
  | nil => simp [row]
  | cons e es ih =>
    have hnon := h e (List.mem_cons_self ..)
    have ht := ih (fun f hf => h f (List.mem_cons_of_mem _ hf))
    by_cases he : e.1 = (u : Int)
    · have hz : e.1.toNat = u := by omega
      have hEdge : rowEdge u e.2 = edgeOf e := by simp [rowEdge, edgeOf, hz]
      simp [row, he, hz, edgeOf, List.map_map] at ht ⊢
      exact ht
    · have hz : e.1.toNat ≠ u := by omega
      simpa [row, he, hz, edgeOf, List.map_map] using ht

theorem graphRows {n : Int} {edges : List InputEdge} {adj : Array (Array (Int × Int))}
    (rep : Represents adj n.toNat edges) (valid : ∀ e ∈ edges, Valid n e) :
    GraphRows n.toNat adj (edges.map edgeOf) := by
  have hr (u : Nat) (hu : u < n.toNat) :
      adj[u]!.toList.map (rowEdge u) = (edges.map edgeOf).filter (fun e => e.1 == u) := by
    rw [rep.2 u hu, row_eq_filter edges u (fun e he => (valid e he).1)]
  constructor
  · intro e he
    obtain ⟨raw, hraw, rfl⟩ := List.mem_map.mp he
    have hw := (valid raw hraw).2.2.2.2
    change 0 ≤ raw.2.2
    omega
  · intro u hu e he
    have hm : rowEdge u e ∈ (edges.map edgeOf).filter (fun e => e.1 == u) := by
      rw [← hr u hu]
      exact List.mem_map_of_mem he
    rw [rep.2 u hu, row] at he
    obtain ⟨raw, hr', rfl⟩ := List.mem_map.mp he
    have hraw := (List.mem_filter.mp hr').1
    obtain ⟨_, _, hd, hb, hw⟩ := valid raw hraw
    exact ⟨(List.mem_filter.mp hm).1, ⟨hd, by omega⟩, hw⟩
  · intro u hu e he hsrc
    rw [hr u hu]
    exact List.mem_filter.mpr ⟨he, by simp [hsrc]⟩
  · intro u hu
    have h := congrArg List.length (hr u hu)
    simpa only [List.length_map, Array.length_toList] using h

theorem advance {n : Nat} {edges : List Edge} {s : Nat} {done : List Nat}
    {d : Int} {st : State}
    (inv : LayerInv n st.2.1.size edges s done d st) :
    let newer : State := (st.1, st.2.2, ([] : List Int).toArray)
    LayerInv n 0 edges s done (d + 1) newer ∧
      room n 0 (d + 1) newer ≤ room n st.2.1.size d st ∧
      deposit n (d + 1) newer + st.2.2.size ≤ deposit n d st := by
  rcases st with ⟨dist, cur, nxt⟩
  dsimp only at ⊢
  have sc := inv.scan
  have hl := Bfs01Layer.queue_length cur
  rw [← hl, List.drop_length] at sc
  refine ⟨⟨inv.sized, inv.next, by simp [validQueue], Nat.zero_le _, ?_,
    inv.nextShape, by simp [QueueShape, queue], inv.distinct, ?_⟩, ?_, ?_⟩
  · simpa [queue] using sc.advance
  · intro v hv
    left
    rcases inv.past v hv with h | h
    · change label dist v < d at h
      change label dist v < d + 1
      omega
    · have hh : label dist v ≠ -1 ∧ label dist v ≤ d := inv.shape.2 v (List.mem_of_mem_take h)
      change label dist v < d + 1
      omega
  · have hp := credits_advance (List.range n) d (label dist)
    simp only [room, Nat.sub_zero, Nat.sub_self, Array.size_empty, Nat.add_zero]
    omega
  · have hp := credits_advance (List.range n) d (label dist)
    simp only [deposit, Array.size_empty, Nat.add_zero]
    omega

theorem credits_le (vertices : List Nat) (d : Int) (f : Nat → Int) :
    credits vertices d f ≤ 2 * vertices.length := by
  induction vertices with
  | nil => simp [credits]
  | cons v vs ih =>
    have hc : credit d (f v) ≤ 2 := by unfold credit; split <;> (try split) <;> omega
    simp only [credits, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    omega

theorem queue_size_bound {n : Nat} {a : Array Int} {d : Int} {f : Nat → Int}
    (inside : validQueue n a) (shape : QueueShape f d (queue a)) : a.size ≤ n := by
  have subset : queue a ⊆ List.range n := by
    intro v hv
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
    exact List.mem_range.mpr (inside x hx).2
  simpa only [queue_length, List.length_range] using shape.1.length_le_of_subset subset

/-- At a loop boundary the adjacency lists, distances and two buckets contain at most m + 4n cells. -/
theorem workspace_bound {n i : Nat} {edges : List Edge} {s : Nat} {done : List Nat}
    {d : Int} {adj : Array (Array (Int × Int))} {state : State}
    (hAdj : adj.size = n) (graph : GraphRows n adj edges)
    (inv : LayerInv n i edges s done d state) :
    adj.size + ((List.range n).map fun u => adj[u]!.size).sum +
      state.1.size + state.2.1.size + state.2.2.size ≤ edges.length + 4 * n := by
  have hwork : ((List.range n).map fun u => adj[u]!.size).sum = rowWork edges (List.range n) := by
    unfold rowWork
    congr 1
    apply List.map_congr_left
    intro u hu
    exact graph.rowSize u (List.mem_range.mp hu)
  have hrows := rowWork_le edges (List.range n) List.nodup_range
  have hdist := inv.sized
  have hcur := queue_size_bound inv.current inv.shape
  have hnxt := queue_size_bound inv.next inv.nextShape
  omega

theorem initLayer (n source : Int) (edges : List Edge) (hs : 0 ≤ source ∧ source < n) :
    let initial : State := (Cpp.set (Cpp.replicate n (-1)) source 0, [source].toArray, ([] : List Int).toArray)
    LayerInv n.toNat 0 edges source.toNat [] 0 initial ∧
      room n.toNat 0 0 initial ≤ 2 * n.toNat + 1 ∧
      deposit n.toNat 0 initial ≤ 2 * n.toNat := by
  dsimp only
  let a : Array Int := Cpp.replicate n (-1)
  let dist := Cpp.set a source 0
  have ha : a.size = n.toNat := by simp [a, Cpp.replicate]
  have hs' : source.toNat < a.size := by rw [ha]; omega
  have old (v : Nat) : label a v = -1 := by
    by_cases h : v < a.size
    · have hv : v < n.toNat := by rwa [ha] at h
      simp [label, a, Cpp.replicate, hv, getElem!_pos]
    · simp [label, h]
  have hit : label dist source.toNat = 0 := by
    change label (Cpp.set a source 0) source.toNat = 0
    rw [label_set _ _ _ hs', upd_same]
  have miss (v : Nat) (hv : v ≠ source.toNat) : label dist v = -1 := by
    change label (Cpp.set a source 0) v = -1
    rw [label_set _ _ _ hs', upd_ne _ _ _ _ hv, old]
  have shape : QueueShape (label dist) 0 [source.toNat] := by simp [QueueShape, hit]
  have bound := credits_le (List.range n.toNat) 0 (label dist)
  simp only [List.length_range] at bound
  change LayerInv n.toNat 0 edges source.toNat [] 0 (dist, [source].toArray, ([] : List Int).toArray) ∧
    room n.toNat 0 0 (dist, [source].toArray, ([] : List Int).toArray) ≤ 2 * n.toNat + 1 ∧
    deposit n.toNat 0 (dist, [source].toArray, ([] : List Int).toArray) ≤ 2 * n.toNat
  refine ⟨⟨by change (Cpp.set a source 0).size = n.toNat; rw [size_set, ha], ?_, by simp [validQueue], by simp, ?_, ?_,
    by simp [QueueShape, queue], by simp, by simp⟩, ?_, ?_⟩
  · simp [validQueue, hs.1]; omega
  · simp only [queue, List.map_nil, List.drop_zero]
    refine ⟨hit, ?_, by simp [Closed], by simp [Exact], ?_⟩
    · intro v hv
      have he : v = source.toNat := by
        by_contra h
        exact hv (miss v h)
      subst v
      rw [hit]
      exact ⟨0, Walk.nil _⟩
    · intro v _ hv
      have he : v = source.toNat := by
        by_contra h
        exact hv (miss v h)
      subst v
      exact Or.inl ⟨hit, by simp⟩
  · simpa [queue] using shape
  · simpa [room] using Nat.add_le_add_right bound 1
  · simpa [deposit] using bound

def Answer (edges : List Edge) (s n : Nat) (dist : Array Int) : Prop :=
  dist.size = n ∧ ∀ v < n,
    (dist[v]! = -1 ↔ ∀ c k, ¬ Walk edges s v c k) ∧
    (dist[v]! ≠ -1 → (∃ k, Walk edges s v dist[v]! k) ∧
       ∀ c k, Walk edges s v c k → dist[v]! ≤ c)

theorem answer {n : Nat} {edges : List Edge} {s : Nat} {done : List Nat}
    {d : Int} {dist cur nxt : Array Int} (inv : LayerInv n 0 edges s done d (dist, cur, nxt))
    (hw : ∀ e ∈ edges, 0 ≤ e.2.2) (hc : cur.size = 0) (hn : nxt.size = 0) :
    Answer edges s n dist := by
  have hc' : cur = ([] : List Int).toArray := Array.eq_empty_of_size_eq_zero hc
  have hn' : nxt = ([] : List Int).toArray := Array.eq_empty_of_size_eq_zero hn
  subst cur nxt
  refine ⟨inv.sized, fun v hv => ?_⟩
  have hdone : ∀ u, label dist u ≠ -1 → u ∈ done := by
    intro u hu
    by_contra h
    have hb := inv.scan.buckets u h hu
    simp [queue] at hb
  have hd : v < dist.size := by simpa only [inv.sized] using hv
  have hlabel : label dist v = dist[v]! := by simp [label, hd]
  simpa only [hlabel] using
    finished inv.scan.start hw inv.scan.closed hdone inv.scan.witness v

theorem layerCall (n : Nat) (edges : List Edge) (s : Nat) {d : Int}
    {adj : Array (Array (Int × Int))} {a cur nxt : Array Int} {Q : PostCond State PS} :
    ⦃fun t => ⌜GraphRows n adj edges ∧ 0 ≤ d ∧ 0 < cur.size ∧ room n 0 d (a, cur, nxt) < fuel ∧
      ∃ done, LayerInv n 0 edges s done d (a, cur, nxt) ∧
        ∀ r c, layerPost n edges s done d (a, cur, nxt) r t c → (Q.1 r c).down⌝⦄
      cp.bfs01_detail.scan_layer d adj a cur nxt ⦃Q⦄ := by
  apply Triple.iff.mpr
  intro t h
  obtain ⟨graph, hd, hc, hf, done, initial, cont⟩ := h
  obtain ⟨r, c, run, post⟩ := run_of_triple (scan_layer_spec graph initial hd hc hf t)
  simp [wp, run]
  exact cont r c post

theorem bfs01_spec (n source : Int) (raw : Array InputEdge) (hs : 0 ≤ source ∧ source < n)
    (hn : n < 2 ^ 30) (valid : ∀ e ∈ raw.toList, Valid n e) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.bfs01 n raw source
    ⦃⇓ result c => ⌜Answer (raw.toList.map edgeOf) source.toNat n.toNat result ∧
      c ≤ t0 + 9 + 16 * n.toNat + 4 * raw.size⌝⦄ := by
  let E := raw.toList.map edgeOf
  let N := n.toNat
  let S := source.toNat
  have sourceValid : ∀ e ∈ raw.toList, 0 ≤ e.1 ∧ e.1 < n :=
    fun e he => ⟨(valid e he).1, (valid e he).2.1⟩
  have buildSpec := build_spec n raw sourceValid
  have call := @layerCall N E S
  mvcgen [cp.bfs01, buildSpec, call]
  case vc1.inv =>
    exact ⟨fun ⟨dist, cur, nxt, d⟩ t => ⌜0 ≤ d ∧ nxt.size = 0 ∧
      d.toNat + room N 0 d (dist, cur, nxt) ≤ 2 * N + 1 ∧
      ∃ done, LayerInv N 0 E S done d (dist, cur, nxt) ∧
        t + 5 * room N 0 d (dist, cur, nxt) + deposit N d (dist, cur, nxt) ≤
          t0 + 8 + 15 * N + 2 * raw.size + 2 * rowWork E done⌝,
      fun ⟨dist, _, _, _⟩ t => ⌜Answer E S N dist ∧ t ≤ t0 + 9 + 15 * N + 4 * raw.size⌝,
      fun ⟨dist, cur, nxt, d⟩ => room N 0 d (dist, cur, nxt)⟩
  all_goals simp +zetaDelta at *
  case vc2.step.isTrue =>
    rename_i b _ _ _ _ _ _ ticks hinv empty
    rcases b with ⟨dist, cur, nxt, d⟩
    simp only [Prod.fst, Prod.snd] at *
    obtain ⟨_, hnxt, _, done, inv, time⟩ := hinv
    have hv : ∀ e ∈ raw.toList, Valid n e := by
      rintro ⟨u, v, w⟩ he
      exact valid u v w (by simpa using he)
    have rep := ‹Represents _ _ _ ∧ _›.1
    have g := graphRows rep hv
    have work := rowWork_le (raw.toList.map edgeOf) done inv.distinct
    simp only [List.length_map, Array.length_toList] at work
    refine ⟨answer inv g.weight (by simp [empty]) (by simp [hnxt]), by omega⟩
  case vc3.step.isFalse =>
    rename_i b _ _ _ _ _ _ ticks hinv hcur
    rcases b with ⟨dist, cur, nxt, d⟩
    simp only [Prod.fst, Prod.snd] at *
    obtain ⟨hd, _, layers, done, inv, time⟩ := hinv
    have hv : ∀ e ∈ raw.toList, Valid n e := by
      rintro ⟨u, v, w⟩ he
      exact valid u v w (by simpa using he)
    have rep := ‹Represents _ _ _ ∧ _›.1
    have g := graphRows rep hv
    have hnempty : 0 < cur.size := by
      by_contra h
      exact hcur (Array.eq_empty_of_size_eq_zero (by omega))
    have hFuel : room n.toNat 0 d (dist, cur, nxt) < fuel := by
      simp [fuel]
      omega
    refine ⟨g, hd, hnempty, hFuel, done, inv, ?_⟩
    intro aa cc nn c post
    obtain ⟨done', nextInv, hroom, hdeposit, htime⟩ := post
    obtain ⟨after, hshift, hpay⟩ := advance nextInv
    change room n.toNat cc.size d (aa, cc, nn) < room n.toNat 0 d (dist, cur, nxt) at hroom
    change room n.toNat 0 (d + 1) (aa, nn, ([] : List Int).toArray) ≤ room n.toNat cc.size d (aa, cc, nn) at hshift
    change deposit n.toNat (d + 1) (aa, nn, ([] : List Int).toArray) + nn.size ≤ deposit n.toNat d (aa, cc, nn) at hpay
    change c + 2 * room n.toNat cc.size d (aa, cc, nn) + 2 * rowWork E done ≤
      ticks + 1 + 2 + 2 * room n.toNat 0 d (dist, cur, nxt) + 2 * rowWork E done' at htime
    dsimp only [E] at htime
    simp only [wp, tickN, StateT.run_modify, Option.bind_some]
    have hinc : (d + 1).toNat = d.toNat + 1 := by omega
    refine ⟨⟨by omega, ?_, done', after, ?_⟩, ?_⟩
    · rw [hinc]
      change _ + room n.toNat 0 (d + 1) (aa, nn, ([] : List Int).toArray) ≤ _
      omega
    · omega
    · exact Nat.lt_of_le_of_lt hshift hroom
  case vc4.post.success.pre =>
    obtain ⟨inv, hroom, hdeposit⟩ := initLayer n source (raw.toList.map edgeOf) hs
    have hinit := ‹Represents _ _ _ ∧ _›.2
    refine ⟨⟨hroom, [], inv, ?_⟩, ?_⟩
    · simp only [rowWork, List.map_nil, List.sum_nil]
      omega
    · simp [fuel]
      omega
  case vc5.post.success.post.success =>
    obtain ⟨hanswer, htime⟩ := ‹Answer _ _ _ _ ∧ _›
    have hsize := hanswer.1
    exact ⟨hanswer, by omega⟩

end Proofs.Cpp.Bfs01
