import Proofs.Math.BellmanFordMath

namespace Proofs.Bfs01Math

open BellmanFordMath (Edge Walk upd upd_same upd_ne)

/-- A tentative label is the cost of an actual walk. The value -1 is the undiscovered marker. -/
def Witness (edges : List Edge) (s : Nat) (dist : Nat → Int) : Prop :=
  ∀ v, dist v ≠ -1 → ∃ k, Walk edges s v (dist v) k

/-- A processed row has relaxed every outgoing edge. -/
def Closed (edges : List Edge) (dist : Nat → Int) (done : Nat → Prop) : Prop :=
  ∀ e ∈ edges, done e.1 → dist e.1 ≠ -1 ∧ dist e.2.1 ≠ -1 ∧
    dist e.2.1 ≤ dist e.1 + e.2.2

theorem walk_nonneg {edges : List Edge} {s v : Nat} {c : Int} {k : Nat}
    (hw : ∀ e ∈ edges, 0 ≤ e.2.2) (p : Walk edges s v c k) : 0 ≤ c := by
  induction p with
  | nil => omega
  | step e he _ ih => have := hw e he; omega

/-- Along a walk, either the last vertex has a label at most its cost or the
first vertex outside the processed set already has such a label. -/
theorem walk_cut {edges : List Edge} {s v : Nat} {c : Int} {k : Nat}
    {dist : Nat → Int} {done : Nat → Prop} (hs : dist s = 0)
    (hw : ∀ e ∈ edges, 0 ≤ e.2.2) (hc : Closed edges dist done)
    (p : Walk edges s v c k) :
    (dist v ≠ -1 ∧ dist v ≤ c) ∨ ∃ u, ¬ done u ∧ dist u ≠ -1 ∧ dist u ≤ c := by
  induction p with
  | nil => exact Or.inl ⟨by omega, by omega⟩
  | step e he _ ih =>
    have hn := hw e he
    rcases ih with ⟨hlabel, hcost⟩ | ⟨u, hu, hlabel, hcost⟩
    · by_cases hd : done e.1
      · obtain ⟨_, htarget, hrelax⟩ := hc e he hd
        exact Or.inl ⟨htarget, by omega⟩
      · exact Or.inr ⟨e.1, hd, hlabel, by omega⟩
    · exact Or.inr ⟨u, hu, hlabel, by omega⟩

/-- Processing a vertex of the current layer is safe once no unprocessed
vertex has a smaller tentative label. -/
theorem scan_optimal {edges : List Edge} {s v : Nat} {dist : Nat → Int} {done : Nat → Prop}
    (hs : dist s = 0) (hw : ∀ e ∈ edges, 0 ≤ e.2.2) (hc : Closed edges dist done)
    (hv : dist v ≠ -1) (hmin : ∀ u, ¬ done u → dist u ≠ -1 → dist v ≤ dist u)
    (wit : Witness edges s dist) :
    (∃ k, Walk edges s v (dist v) k) ∧ ∀ c k, Walk edges s v c k → dist v ≤ c := by
  refine ⟨wit v hv, ?_⟩
  intro c k p
  rcases walk_cut hs hw hc p with ⟨_, h⟩ | ⟨u, hu, hlabel, hcost⟩
  · exact h
  · exact Int.le_trans (hmin u hu hlabel) hcost

/-- If the queues are empty and every labeled vertex has been processed, the result
is the minimum cost of a walk, with -1 exactly at unreachable vertices. -/
theorem finished {edges : List Edge} {s : Nat} {dist : Nat → Int} {done : Nat → Prop}
    (hs : dist s = 0) (hw : ∀ e ∈ edges, 0 ≤ e.2.2) (hc : Closed edges dist done)
    (allDone : ∀ u, dist u ≠ -1 → done u) (wit : Witness edges s dist) (v : Nat) :
    (dist v = -1 ↔ ∀ c k, ¬ Walk edges s v c k) ∧
      (dist v ≠ -1 → (∃ k, Walk edges s v (dist v) k) ∧
        ∀ c k, Walk edges s v c k → dist v ≤ c) := by
  have lower (c : Int) (k : Nat) (p : Walk edges s v c k) : dist v ≠ -1 ∧ dist v ≤ c := by
    rcases walk_cut hs hw hc p with h | ⟨u, hu, hl, _⟩
    · exact h
    · exact (hu (allDone u hl)).elim
  constructor
  · constructor
    · intro hd c k p
      exact (lower c k p).1 hd
    · intro none
      by_cases hv : dist v = -1
      · exact hv
      · obtain ⟨k, p⟩ := wit v hv
        exact (none _ _ p).elim
  · intro hv
    exact ⟨wit v hv, fun c k p => (lower c k p).2⟩

/-- A successful relaxation appends the actual scanned edge to the source's witness. -/
theorem relax_witness {edges : List Edge} {s : Nat} {dist : Nat → Int}
    (wit : Witness edges s dist) (e : Edge) (he : e ∈ edges) (hsource : dist e.1 ≠ -1) :
    Witness edges s (upd dist e.2.1 (dist e.1 + e.2.2)) := by
  intro v hv
  by_cases h : v = e.2.1
  · subst v
    rw [upd_same]
    obtain ⟨k, p⟩ := wit e.1 hsource
    exact ⟨k + 1, Walk.step e he p⟩
  · rw [upd_ne _ _ _ _ h] at hv ⊢
    exact wit v hv

theorem relax_closed {edges : List Edge} {dist : Nat → Int} {done : Nat → Prop}
    (hc : Closed edges dist done) (v : Nat) (new : Int) (hv : ¬ done v) (hvalid : new ≠ -1)
    (hbetter : dist v = -1 ∨ new ≤ dist v) :
    Closed edges (upd dist v new) done := by
  intro e he hdone
  obtain ⟨hfrom, hto, hle⟩ := hc e he hdone
  have hne : e.1 ≠ v := fun h => hv (h ▸ hdone)
  rw [upd_ne _ _ _ _ hne]
  by_cases ht : e.2.1 = v
  · rw [ht, upd_same]
    have hn : dist v ≠ -1 := ht ▸ hto
    have hd : new ≤ dist v := hbetter.resolve_left hn
    exact ⟨hfrom, hvalid, Int.le_trans hd (ht ▸ hle)⟩
  · rw [upd_ne _ _ _ _ ht]
    exact ⟨hfrom, hto, hle⟩

/-- A settled vertex with an exact label cannot be added to either queue again. -/
theorem no_relax_settled {edges : List Edge} {s : Nat} {dist : Nat → Int}
    (wit : Witness edges s dist) (e : Edge) (he : e ∈ edges) (hsource : dist e.1 ≠ -1)
    (htarget : dist e.2.1 ≠ -1)
    (hmin : ∀ c k, Walk edges s e.2.1 c k → dist e.2.1 ≤ c) :
    ¬ (dist e.2.1 = -1 ∨ dist e.1 + e.2.2 < dist e.2.1) := by
  obtain ⟨k, p⟩ := wit e.1 hsource
  have h := hmin _ _ (Walk.step e he p)
  omega

def rowWork (edges : List Edge) (vertices : List Nat) : Nat :=
  (vertices.map fun v => (edges.filter fun e => e.1 == v).length).sum

theorem rowWork_cons (e : Edge) (edges : List Edge) (vertices : List Nat) :
    rowWork (e :: edges) vertices = rowWork edges vertices + vertices.count e.1 := by
  induction vertices with
  | nil => simp [rowWork]
  | cons v vs ih =>
    simp only [rowWork, List.map_cons, List.sum_cons] at ih ⊢
    by_cases hv : e.1 = v
    · subst v
      simp [ih]
      omega
    · rw [ih]
      simp [hv, Ne.symm hv]
      omega

theorem rowWork_le (edges : List Edge) (vertices : List Nat) (hn : vertices.Nodup) :
    rowWork edges vertices ≤ edges.length := by
  induction edges with
  | nil =>
    induction vertices with
    | nil => simp [rowWork]
    | cons v vs ih =>
      simpa [rowWork] using ih (List.nodup_cons.mp hn).2
  | cons e edges ih =>
    rw [rowWork_cons]
    have hcount := (List.nodup_iff_count.mp hn) e.1
    simp only [List.length_cons]
    omega

/-- The current and following buckets cover all labeled vertices outside the processed set.
Stale entries may remain in either bucket. -/
def Buckets (dist : Nat → Int) (done : Nat → Prop) (d : Int)
    (current next : List Nat) : Prop :=
  ∀ v, ¬ done v → dist v ≠ -1 →
    (dist v = d ∧ v ∈ current) ∨ (dist v = d + 1 ∧ v ∈ next)

theorem bucket_min {dist : Nat → Int} {done : Nat → Prop} {d : Int}
    {current next : List Nat} (h : Buckets dist done d current next) :
    ∀ v, ¬ done v → dist v ≠ -1 → d ≤ dist v := by
  intro v hd hl
  rcases h v hd hl with ⟨h, _⟩ | ⟨h, _⟩ <;> omega

theorem move_to_next {dist : Nat → Int} {done : Nat → Prop} {d : Int} {next : List Nat}
    (h : Buckets dist done d [] next) : Buckets dist done (d + 1) next [] := by
  intro v hv hl
  rcases h v hv hl with ⟨_, hn⟩ | h
  · simp at hn
  · exact Or.inl h

theorem pop_processed {dist : Nat → Int} {done : Nat → Prop} {d : Int}
    {v : Nat} {current next : List Nat}
    (h : Buckets dist done d (v :: current) next) :
    Buckets dist (fun u => done u ∨ u = v) d current next := by
  intro u hu hl
  have hv : u ≠ v := fun he => hu (Or.inr he)
  rcases h u (fun hd => hu (Or.inl hd)) hl with ⟨he, hm⟩ | hn
  · exact Or.inl ⟨he, (List.mem_cons.mp hm).resolve_left hv⟩
  · exact Or.inr hn

theorem pop_stale {dist : Nat → Int} {done : Nat → Prop} {d : Int}
    {v : Nat} {current next : List Nat}
    (h : Buckets dist done d (v :: current) next) (stale : dist v ≠ d ∨ done v) :
    Buckets dist done d current next := by
  intro u hd hl
  rcases h u hd hl with ⟨he, hm⟩ | hn
  · refine Or.inl ⟨he, (List.mem_cons.mp hm).resolve_left ?_⟩
    rintro rfl
    exact stale.elim (fun h => h he) hd
  · exact Or.inr hn

theorem push_relaxed {dist : Nat → Int} {done : Nat → Prop} {d w : Int}
    {v : Nat} {current next : List Nat}
    (h : Buckets dist done d current next) (hw : w = 0 ∨ w = 1) :
    Buckets (upd dist v (d + w)) done d
      (if w = 0 then current ++ [v] else current)
      (if w = 0 then next else next ++ [v]) := by
  intro u hd hl
  rcases hw with rfl | rfl
  · simp only [ite_true]
    by_cases huv : u = v
    · subst u
      exact Or.inl ⟨by simp [upd_same], by simp⟩
    · rw [upd_ne _ _ _ _ huv] at hl ⊢
      rcases h u hd hl with ⟨he, hm⟩ | hn
      · exact Or.inl ⟨he, List.mem_append_left _ hm⟩
      · exact Or.inr hn
  · simp only [Int.reduceEq, ite_false]
    by_cases huv : u = v
    · subst u
      exact Or.inr ⟨by simp [upd_same], by simp⟩
    · rw [upd_ne _ _ _ _ huv] at hl ⊢
      rcases h u hd hl with hc | ⟨he, hm⟩
      · exact Or.inl hc
      · exact Or.inr ⟨he, List.mem_append_left _ hm⟩

/-- A vertex can pay for its first insertion and one subsequent improvement
from the next layer into the current layer. -/
def credit (d label : Int) : Nat :=
  if label = -1 then 2 else if d < label then 1 else 0

theorem credit_advance (d label : Int) : credit (d + 1) label ≤ credit d label := by
  unfold credit
  split
  · omega
  · split <;> split <;> omega

theorem credit_relax {d old w : Int} (hd : 0 ≤ d) (hw : w = 0 ∨ w = 1)
    (label : old = -1 ∨ old = d ∨ old = d + 1)
    (better : old = -1 ∨ d + w < old) :
    credit d (d + w) + 1 ≤ credit d old := by
  have hcur : credit d d = 0 := by simp [credit, show d ≠ -1 by omega]
  have hnext : credit d (d + 1) = 1 := by
    simp [credit, show d + 1 ≠ -1 by omega, show d < d + 1 by omega]
  have hnone : credit d (-1) = 2 := by simp [credit]
  rcases hw with rfl | rfl <;> rcases label with rfl | rfl | rfl <;>
    simp only [Int.add_zero, hcur, hnext, hnone] <;> omega

def credits (vertices : List Nat) (d : Int) (dist : Nat → Int) : Nat :=
  (vertices.map fun v => credit d (dist v)).sum

theorem credits_advance (vertices : List Nat) (d : Int) (dist : Nat → Int) :
    credits vertices (d + 1) dist ≤ credits vertices d dist := by
  induction vertices with
  | nil => simp [credits]
  | cons v rest ih =>
    simp only [credits, List.map_cons, List.sum_cons] at ih ⊢
    exact Nat.add_le_add (credit_advance d (dist v)) ih

theorem credits_relax (vertices : List Nat) {d new : Int} {dist : Nat → Int} {v : Nat}
    (hv : v ∈ vertices) (hpay : credit d new + 1 ≤ credit d (dist v)) :
    credits vertices d (upd dist v new) + 1 ≤ credits vertices d dist := by
  induction vertices with
  | nil => simp at hv
  | cons u rest ih =>
    simp only [credits, List.map_cons, List.sum_cons] at ih ⊢
    by_cases hu : u = v
    · subst u
      rw [upd_same]
      have tailLe : (rest.map fun j => credit d (upd dist v new j)).sum ≤
          (rest.map fun j => credit d (dist j)).sum := by
        clear ih hv
        induction rest with
        | nil => simp
        | cons x xs ih =>
          simp only [List.map_cons, List.sum_cons]
          apply Nat.add_le_add _ ih
          by_cases hx : x = v
          · subst x
            rw [upd_same]
            omega
          · simpa only [upd_ne _ _ _ _ hx] using Nat.le_refl (credit d (dist x))
      omega
    · rw [upd_ne _ _ _ _ hu]
      have htail := ih ((List.mem_cons.mp hv).resolve_left (Ne.symm hu))
      omega

def Exact (edges : List Edge) (s : Nat) (dist : Nat → Int) (done : Nat → Prop) : Prop :=
  ∀ v, done v → dist v ≠ -1 ∧ ∀ c k, Walk edges s v c k → dist v ≤ c

structure Scan (edges : List Edge) (s : Nat) (dist : Nat → Int) (done : Nat → Prop)
    (d : Int) (current next : List Nat) : Prop where
  start : dist s = 0
  witness : Witness edges s dist
  closed : Closed edges dist done
  exact : Exact edges s dist done
  buckets : Buckets dist done d current next

theorem Scan.improve {edges : List Edge} {s : Nat} {dist : Nat → Int} {done : Nat → Prop}
    {d : Int} {current next : List Nat} (scan : Scan edges s dist done d current next)
    (hd : 0 ≤ d) (e : Edge) (he : e ∈ edges) (hw : e.2.2 = 0 ∨ e.2.2 = 1)
    (origin : dist e.1 = d) (better : dist e.2.1 = -1 ∨ d + e.2.2 < dist e.2.1) :
    Scan edges s (upd dist e.2.1 (d + e.2.2)) done d
      (if e.2.2 = 0 then current ++ [e.2.1] else current)
      (if e.2.2 = 0 then next else next ++ [e.2.1]) := by
  have valid : d + e.2.2 ≠ -1 := by omega
  have hsource : dist e.1 ≠ -1 := by omega
  have hs : s ≠ e.2.1 := by
    intro h
    have := scan.start
    rw [← h] at better
    omega
  have fresh : ¬ done e.2.1 := by
    intro h
    obtain ⟨hl, hopt⟩ := scan.exact e.2.1 h
    exact no_relax_settled scan.witness e he hsource hl hopt (origin ▸ better)
  refine ⟨?_, ?_, relax_closed scan.closed _ _ fresh valid (by omega), ?_,
    push_relaxed scan.buckets hw⟩
  · simpa only [upd_ne _ _ _ _ hs] using scan.start
  · simpa only [origin] using relax_witness scan.witness e he hsource
  · intro v hv
    have hne : v ≠ e.2.1 := fun h => fresh (h ▸ hv)
    simpa only [upd_ne _ _ _ _ hne] using scan.exact v hv

theorem Scan.finish_row {edges : List Edge} {s v : Nat} {dist : Nat → Int} {done : Nat → Prop}
    {d : Int} {current next : List Nat} (scan : Scan edges s dist done d (v :: current) next)
    (hw : ∀ e ∈ edges, 0 ≤ e.2.2) (hv : dist v = d) (hd : 0 ≤ d)
    (relaxed : ∀ e ∈ edges, e.1 = v → dist e.2.1 ≠ -1 ∧ dist e.2.1 ≤ d + e.2.2) :
    Scan edges s dist (fun u => done u ∨ u = v) d current next := by
  have known : dist v ≠ -1 := by omega
  constructor
  · exact scan.start
  · exact scan.witness
  · intro e he hdone
    rcases hdone with old | same
    · exact scan.closed e he old
    · obtain ⟨hl, hb⟩ := relaxed e he same
      simpa only [same, hv] using show d ≠ -1 ∧ dist e.2.1 ≠ -1 ∧ dist e.2.1 ≤ d + e.2.2 from
        ⟨by omega, hl, hb⟩
  · intro u hu
    rcases hu with old | same
    · exact scan.exact u old
    · subst u
      have hmin : ∀ u, ¬ done u → dist u ≠ -1 → dist v ≤ dist u :=
        hv ▸ bucket_min scan.buckets
      exact ⟨known, (scan_optimal scan.start hw scan.closed known hmin scan.witness).2⟩
  · exact pop_processed scan.buckets

theorem Scan.advance {edges : List Edge} {s : Nat} {dist : Nat → Int} {done : Nat → Prop}
    {d : Int} {next : List Nat} (scan : Scan edges s dist done d [] next) :
    Scan edges s dist done (d + 1) next [] :=
  ⟨scan.start, scan.witness, scan.closed, scan.exact, move_to_next scan.buckets⟩

/-- Every scanned edge has been relaxed from the same layer. -/
def Relaxed (scanned : List Edge) (dist : Nat → Int) (d : Int) : Prop :=
  ∀ e ∈ scanned, dist e.2.1 ≠ -1 ∧ dist e.2.1 ≤ d + e.2.2

theorem Relaxed.mono {scanned : List Edge} {dist newer : Nat → Int} {d : Int}
    (h : Relaxed scanned dist d) (better : ∀ v, dist v ≠ -1 → newer v ≠ -1 ∧ newer v ≤ dist v) :
    Relaxed scanned newer d := by
  intro e he
  obtain ⟨hn, hb⟩ := h e he
  exact ⟨(better _ hn).1, Int.le_trans (better _ hn).2 hb⟩

theorem relaxed_update {scanned : List Edge} {dist : Nat → Int} {d : Int} {e : Edge}
    (h : Relaxed scanned dist d) (hn : d + e.2.2 ≠ -1)
    (better : dist e.2.1 = -1 ∨ d + e.2.2 ≤ dist e.2.1) :
    Relaxed (scanned ++ [e]) (upd dist e.2.1 (d + e.2.2)) d := by
  have keep : Relaxed scanned (upd dist e.2.1 (d + e.2.2)) d := by
    apply h.mono
    intro v hv
    by_cases same : v = e.2.1
    · subst v
      rw [upd_same]
      exact ⟨hn, better.resolve_left hv⟩
    · rw [upd_ne _ _ _ _ same]
      exact ⟨hv, Int.le_refl _⟩
  intro f hf
  rcases List.mem_append.mp hf with old | last
  · exact keep f old
  · have same : f = e := List.mem_singleton.mp last
    subst f
    rw [upd_same]
    exact ⟨hn, Int.le_refl _⟩

theorem relaxed_skip {scanned : List Edge} {dist : Nat → Int} {d : Int} {e : Edge}
    (h : Relaxed scanned dist d) (skip : ¬ (dist e.2.1 = -1 ∨ d + e.2.2 < dist e.2.1)) :
    Relaxed (scanned ++ [e]) dist d := by
  intro f hf
  rcases List.mem_append.mp hf with old | last
  · exact h f old
  · have same : f = e := List.mem_singleton.mp last
    subst f
    exact ⟨fun he => skip (Or.inl he), by omega⟩

/-- Every pending queue entry has a label at most the layer at which it was inserted.
Strict relaxation therefore cannot append a vertex already in that same bucket. -/
def QueueShape (dist : Nat → Int) (d : Int) (queue : List Nat) : Prop :=
  queue.Nodup ∧ ∀ v ∈ queue, dist v ≠ -1 ∧ dist v ≤ d

theorem QueueShape.tail {dist : Nat → Int} {d : Int} {v : Nat} {queue : List Nat}
    (h : QueueShape dist d (v :: queue)) : QueueShape dist d queue :=
  ⟨(List.nodup_cons.mp h.1).2, fun u hu => h.2 u (List.mem_cons_of_mem _ hu)⟩

theorem QueueShape.update {dist : Nat → Int} {d : Int} {queue : List Nat}
    (h : QueueShape dist d queue) (v : Nat) (new : Int) (hn : new ≠ -1)
    (better : dist v = -1 ∨ new < dist v) :
    QueueShape (upd dist v new) d queue := by
  refine ⟨h.1, ?_⟩
  intro u hu
  obtain ⟨hl, hb⟩ := h.2 u hu
  by_cases same : u = v
  · subst u
    rw [upd_same]
    exact ⟨hn, by omega⟩
  · rw [upd_ne _ _ _ _ same]
    exact ⟨hl, hb⟩

theorem QueueShape.enqueue {dist : Nat → Int} {d : Int} {queue : List Nat}
    (h : QueueShape dist d queue) (v : Nat) (hn : d ≠ -1)
    (better : dist v = -1 ∨ d < dist v) :
    QueueShape (upd dist v d) d (queue ++ [v]) := by
  have fresh : v ∉ queue := by
    intro hm
    obtain ⟨hl, hb⟩ := h.2 v hm
    omega
  have keep := h.update v d hn better
  refine ⟨?_, ?_⟩
  · rw [List.nodup_append]
    refine ⟨h.1, by simp, ?_⟩
    intro u hu w hw same
    have hwv : w = v := List.mem_singleton.mp hw
    exact fresh (hwv ▸ same ▸ hu)
  · intro u hu
    rcases List.mem_append.mp hu with old | last
    · exact keep.2 u old
    · have same := List.mem_singleton.mp last
      subst u
      rw [upd_same]
      exact ⟨hn, Int.le_refl _⟩

end Proofs.Bfs01Math
