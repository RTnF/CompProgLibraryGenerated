import Proofs.Cpp.Gen.SteinerTree
import Proofs.Math.SteinerMath
import Proofs.Cpp.EulerianTrail

/-! # `seeded_dijkstra` and `steiner_tree` (library/graph/steiner_tree.hpp)

For integer weights. `DI` is the state of Dijkstra's algorithm (every vertex is finished at most once); its result is
`Res`. `Row`: the table `dp[s]` is achieved by sets of edges (`Snd`) and satisfies the inequalities of
`Proofs.Math.Steiner.Sub`, so `Proofs.Math.Steiner.lower` gives that it is the least. -/

open Std.Do Proofs.Cpp Proofs.Cpp.Gen

namespace Proofs.Cpp.SteinerTree

/-! ## The queue -/

/-- The comparison of `std::priority_queue<std::pair<T, int>, ..., std::greater<>>`. -/
abbrev G : Int × Int → Int × Int → Bool :=
  fun a b => pairLt (fun a b : Int => decide (a < b)) (fun a b : Int => decide (a < b)) b a

theorem top_pop (q : List (Int × Int)) (hq : q ≠ []) :
    ∃ x, pqBest G q = some x ∧ q.Perm (x :: q.eraseIdx (pqBestIdx G q)) ∧ ∀ y ∈ q, x.1 ≤ y.1 := by
  obtain ⟨x, h1, h2, h3⟩ := pqBest_spec G (by intro a; simp [pairLt])
    (by intro a b c; simp [pairLt]; omega) q hq
  refine ⟨x, h2, ?_, fun y hy => ?_⟩
  · obtain ⟨hlt, e⟩ := List.getElem?_eq_some_iff.mp h1
    rw [← e]
    exact (List.getElem_cons_eraseIdx_perm hlt).symm
  · have := h3 y hy
    simp [pairLt] at this
    omega

theorem push_spec (q : List (Int × Int)) (x : Int × Int) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ pqPush q x ⦃⇓ r c => ⌜r = q ++ [x] ∧ c = t0 + Nat.log2 (q.length + 1) + 1⌝⦄ := by
  mvcgen [pqPush]
  all_goals simp_all
  all_goals omega

theorem top_spec (q : List (Int × Int)) (hq : q ≠ []) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ pqTop G q ⦃⇓ r c => ⌜pqBest G q = some r ∧ c = t0 + 1⌝⦄ := by
  obtain ⟨x, h, -, -⟩ := top_pop q hq
  unfold pqTop
  rw [h]
  mvcgen
  all_goals simp_all

theorem pop_spec (q : List (Int × Int)) (hq : q ≠ []) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ pqPop G q
    ⦃⇓ r c => ⌜(∃ x, pqBest G q = some x ∧ q.Perm (x :: r) ∧ ∀ y ∈ q, x.1 ≤ y.1) ∧
      c = t0 + Nat.log2 q.length + 1⌝⦄ := by
  obtain ⟨x, h1, h2, h3⟩ := top_pop q hq
  unfold pqPop
  rw [if_neg (by simpa using hq)]
  mvcgen
  rename_i s h
  exact ⟨⟨x, h1, h2, h3⟩, by omega⟩

/-! ## Dijkstra's algorithm -/

/-- The edges leaving `x`. -/
abbrev Lists := Array (Array (Int × Int))

/-- The edge `j` leaving `x`. -/
abbrev eg (adj : Lists) (x j : Nat) : Int × Int := (adj[x]!)[j]!

def Valid (n : Nat) (adj : Lists) : Prop :=
  ∀ x < n, ∀ j < (adj[x]!).size, 0 ≤ (eg adj x j).1 ∧ (eg adj x j).1 < n ∧ 0 ≤ (eg adj x j).2

/-- `P x a` (the distance `a` at `x` is achieved) is kept along the edges. -/
def Clo (n : Nat) (adj : Lists) (P : Nat → Int → Prop) : Prop :=
  ∀ x < n, ∀ j < (adj[x]!).size, ∀ a, P x a → P (eg adj x j).1.toNat (a + (eg adj x j).2)

/-- The state: `dn x ≠ 0` for the finished vertices; of the vertex `v` only the first `i` edges are relaxed. -/
structure DI (n : Nat) (adj : Lists) (inf : Int) (d0 d dn : Array Int) (Q : List (Int × Int)) (v i : Nat) : Prop where
  sd : d.size = n
  sn : dn.size = n
  le : ∀ x < n, d[x]! ≤ d0[x]!
  good : ∀ P, Clo n adj P → (∀ x < n, P x d0[x]!) → ∀ x < n, P x d[x]!
  qok : ∀ q ∈ Q, 0 ≤ q.2 ∧ q.2 < n ∧ d[q.2.toNat]! ≤ q.1
  reach : ∀ x < n, dn[x]! = 0 → inf ≤ d[x]! ∨ (d[x]!, (x : Int)) ∈ Q
  dmin : ∀ x < n, dn[x]! ≠ 0 → ∀ q ∈ Q, d[x]! ≤ q.1
  dE : ∀ x < n, dn[x]! ≠ 0 → ∀ j < (adj[x]!).size, (x = v → j < i) →
    d[(eg adj x j).1.toNat]! ≤ d[x]! + (eg adj x j).2

variable {n : Nat} {adj : Lists} {inf : Int} {d0 d dn : Array Int} {Q Q' : List (Int × Int)}

/-- The pushes of the initial distances. -/
theorem di_init (h0 : d0.size = n) (hQ : ∀ q ∈ Q, 0 ≤ q.2 ∧ q.2 < n ∧ d0[q.2.toNat]! = q.1)
    (hr : ∀ x < n, inf ≤ d0[x]! ∨ (d0[x]!, (x : Int)) ∈ Q) :
    DI n adj inf d0 d0 (Cpp.replicate (n : Int) 0) Q n 0 := by
  have e : ∀ x < n, (Cpp.replicate (n : Int) (0 : Int))[x]! = 0 := fun x hx => by simp [replicate, hx]
  refine ⟨h0, by simp [replicate], fun x _ => le_refl _, fun P _ h => h, fun q hq => ?_, fun x hx _ => hr x hx,
    fun x hx h => absurd (e x hx) h, fun x hx h => absurd (e x hx) h⟩
  obtain ⟨a, b, c⟩ := hQ q hq
  exact ⟨a, b, le_of_eq c⟩

/-- A vertex already finished is dropped. -/
theorem di_drop (h : DI n adj inf d0 d dn Q n 0) {q : Int × Int} (hp : Q.Perm (q :: Q')) (hd : dn[q.2.toNat]! ≠ 0) :
    DI n adj inf d0 d dn Q' n 0 := by
  have hs : ∀ p ∈ Q', p ∈ Q := fun p hpQ => hp.mem_iff.mpr (by simp [hpQ])
  refine ⟨h.sd, h.sn, h.le, h.good, fun p hpQ => h.qok p (hs p hpQ), fun x hx h0 => ?_,
    fun x hx h0 p hpQ => h.dmin x hx h0 p (hs p hpQ), h.dE⟩
  rcases h.reach x hx h0 with c | c
  · exact Or.inl c
  · refine Or.inr ?_
    rcases List.mem_cons.mp (hp.mem_iff.mp c) with c | c
    · subst c
      rw [Int.toNat_natCast] at hd
      exact absurd h0 hd
    · exact c

/-- A new vertex is finished: its key is its distance. -/
theorem di_take (h : DI n adj inf d0 d dn Q n 0) {q : Int × Int} (hp : Q.Perm (q :: Q')) (hm : ∀ p ∈ Q, q.1 ≤ p.1)
    (hinf : ∀ p ∈ Q, p.1 < inf) (hd : dn[q.2.toNat]! = 0) :
    DI n adj inf d0 d (set dn q.2 1) Q' q.2.toNat 0 ∧ (∀ x < n, (set dn q.2 1)[x]! ≠ 0 → d[x]! ≤ d[q.2.toNat]!) := by
  have hs : ∀ p ∈ Q', p ∈ Q := fun p hpQ => hp.mem_iff.mpr (by simp [hpQ])
  have hqQ : q ∈ Q := hp.mem_iff.mpr (by simp)
  obtain ⟨q0, qn, qd⟩ := h.qok q hqQ
  have hv : q.2.toNat < n := by omega
  have hk : d[q.2.toNat]! = q.1 := by
    rcases h.reach _ hv hd with c | c
    · have := hinf q hqQ; omega
    · have := hm _ c
      simp only at this
      omega
  have hset : ∀ x, (set dn q.2 1)[x]! = if x = q.2.toNat then 1 else dn[x]! :=
    fun x => getElemBang_set _ _ _ _ (by rw [h.sn]; exact hv)
  refine ⟨⟨h.sd, by simp [h.sn], h.le, h.good, fun p hpQ => h.qok p (hs p hpQ), fun x hx h0 => ?_,
    fun x hx h0 p hpQ => ?_, fun x hx h0 j hj hji => ?_⟩, fun x hx h0 => ?_⟩
  · rw [hset] at h0
    by_cases e : x = q.2.toNat
    · rw [if_pos e] at h0; omega
    · rw [if_neg e] at h0
      rcases h.reach x hx h0 with c | c
      · exact Or.inl c
      · refine Or.inr ?_
        rcases List.mem_cons.mp (hp.mem_iff.mp c) with c | c
        · exact absurd (by rw [← c]; simp) e
        · exact c
  · rw [hset] at h0
    by_cases e : x = q.2.toNat
    · rw [e, hk]; exact hm p (hs p hpQ)
    · rw [if_neg e] at h0; exact h.dmin x hx h0 p (hs p hpQ)
  · rw [hset] at h0
    by_cases e : x = q.2.toNat
    · exact absurd (hji e) (by omega)
    · rw [if_neg e] at h0; exact h.dE x hx h0 j hj (fun e' => by omega)
  · rw [hset] at h0
    by_cases e : x = q.2.toNat
    · rw [e]
    · rw [if_neg e] at h0; rw [hk]; exact h.dmin x hx h0 q hqQ

/-- The edge `i` of `v` does not improve its end. -/
theorem di_skip {v i : Nat} (h : DI n adj inf d0 d dn Q v i)
    (hc : ¬ d[v]! + (eg adj v i).2 < d[(eg adj v i).1.toNat]!) : DI n adj inf d0 d dn Q v (i + 1) := by
  refine ⟨h.sd, h.sn, h.le, h.good, h.qok, h.reach, h.dmin, fun x hx h0 j hj hji => ?_⟩
  by_cases e : x = v ∧ j = i
  · obtain ⟨rfl, rfl⟩ := e; omega
  · exact h.dE x hx h0 j hj (fun e' => by have := hji e'; omega)

/-- The edge `i` of `v` improves its end. -/
theorem di_relax {v i : Nat} (hV : Valid n adj) (h : DI n adj inf d0 d dn Q v i) (hv : v < n)
    (hi : i < (adj[v]!).size) (hL : ∀ x < n, dn[x]! ≠ 0 → d[x]! ≤ d[v]!) (hvd : dn[v]! ≠ 0)
    (hc : d[v]! + (eg adj v i).2 < d[(eg adj v i).1.toNat]!) :
    DI n adj inf d0 (set d (eg adj v i).1 (d[v]! + (eg adj v i).2)) dn
        (Q ++ [(d[v]! + (eg adj v i).2, (eg adj v i).1)]) v (i + 1) ∧
      (∀ x < n, dn[x]! ≠ 0 → (set d (eg adj v i).1 (d[v]! + (eg adj v i).2))[x]! ≤ d[v]!) ∧
      (set d (eg adj v i).1 (d[v]! + (eg adj v i).2))[v]! = d[v]! := by
  obtain ⟨y0, yn, c0⟩ := hV v hv i hi
  have hy : (eg adj v i).1.toNat < n := by omega
  have hset : ∀ x, (set d (eg adj v i).1 (d[v]! + (eg adj v i).2))[x]! =
      if x = (eg adj v i).1.toNat then d[v]! + (eg adj v i).2 else d[x]! :=
    fun x => getElemBang_set _ _ _ _ (by rw [h.sd]; exact hy)
  have hyd : ∀ x < n, dn[x]! ≠ 0 → x ≠ (eg adj v i).1.toNat := fun x hx h0 e => by
    have := hL x hx h0; rw [e] at this; omega
  have hle : ∀ x, (set d (eg adj v i).1 (d[v]! + (eg adj v i).2))[x]! ≤ d[x]! := fun x => by
    rw [hset]; split
    · rename_i e; rw [e]; omega
    · exact le_refl _
  refine ⟨⟨by simp [h.sd], h.sn, fun x hx => (hle x).trans (h.le x hx), fun P hP hP0 x hx => ?_, fun q hq => ?_,
    fun x hx h0 => ?_, fun x hx h0 q hq => ?_, fun x hx h0 j hj hji => ?_⟩, fun x hx h0 => ?_, ?_⟩
  · rw [hset]; split
    · rename_i e; rw [e]; exact hP v hv i hi _ (h.good P hP hP0 v hv)
    · exact h.good P hP hP0 x hx
  · rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨a, b, c⟩ := h.qok q hq
      exact ⟨a, b, (hle _).trans c⟩
    · rw [List.mem_singleton.mp hq]
      refine ⟨y0, yn, ?_⟩
      rw [hset, if_pos rfl]
  · rw [hset]
    by_cases e : x = (eg adj v i).1.toNat
    · rw [if_pos e]
      refine Or.inr (List.mem_append_right _ ?_)
      rw [e, Int.toNat_of_nonneg y0]; simp
    · rw [if_neg e]
      rcases h.reach x hx h0 with c | c
      · exact Or.inl c
      · exact Or.inr (List.mem_append_left _ c)
  · rw [hset, if_neg (hyd x hx h0)]
    rcases List.mem_append.mp hq with hq | hq
    · exact h.dmin x hx h0 q hq
    · rw [List.mem_singleton.mp hq]
      have := hL x hx h0
      simp only; omega
  · by_cases e : x = v ∧ j = i
    · obtain ⟨rfl, rfl⟩ := e
      rw [hset, if_pos rfl, hset, if_neg (hyd x hx h0)]
    · refine (hle _).trans ?_
      rw [hset x, if_neg (hyd x hx h0)]
      exact h.dE x hx h0 j hj (fun e' => by have := hji e'; omega)
  · exact (hle x).trans (hL x hx h0)
  · rw [hset, if_neg (hyd v hv hvd)]

theorem di_next {v : Nat} (h : DI n adj inf d0 d dn Q v (adj[v]!).size) : DI n adj inf d0 d dn Q n 0 :=
  ⟨h.sd, h.sn, h.le, h.good, h.qok, h.reach, h.dmin, fun x hx h0 j hj _ => h.dE x hx h0 j hj (fun e => by rw [← e]; exact hj)⟩

/-- The result of the algorithm. -/
def Res (n : Nat) (adj : Lists) (d0 d : Array Int) : Prop :=
  d.size = n ∧ (∀ x < n, d[x]! ≤ d0[x]!) ∧
    (∀ P, Clo n adj P → (∀ x < n, P x d0[x]!) → ∀ x < n, P x d[x]!) ∧
    ∀ x < n, ∀ j < (adj[x]!).size, d[(eg adj x j).1.toNat]! ≤ d[x]! + (eg adj x j).2

theorem di_end (hV : Valid n adj) (h0 : ∀ x < n, d0[x]! ≤ inf) (h : DI n adj inf d0 d dn [] n 0) : Res n adj d0 d := by
  refine ⟨h.sd, h.le, h.good, fun x hx j hj => ?_⟩
  by_cases e : dn[x]! = 0
  · obtain ⟨y0, yn, c0⟩ := hV x hx j hj
    rcases h.reach x hx e with c | c
    · have h1 := h.le (eg adj x j).1.toNat (by omega)
      have h2 := h0 (eg adj x j).1.toNat (by omega)
      omega
    · simp at c
  · exact h.dE x hx e j hj (fun e' => by omega)

/-- The keys are less than `inf`. -/
theorem keys_push {q : Int × Int} (h : ∀ p ∈ Q, p.1 < inf) (hq : q.1 < inf) : ∀ p ∈ Q ++ [q], p.1 < inf := by
  intro p hp
  rcases List.mem_append.mp hp with c | c
  · exact h p c
  · rw [List.mem_singleton.mp c]; exact hq

/-! ### The number of steps -/

/-- The number of the edges leaving the vertices that are not finished. -/
def rest (n : Nat) (adj : Lists) (dn : Array Int) : Nat := ∑ x ∈ Finset.range n, if dn[x]! = 0 then (adj[x]!).size else 0

theorem rest_take (hs : dn.size = n) {v : Int} (hv : v.toNat < n) (h0 : dn[v.toNat]! = 0) :
    rest n adj (set dn v 1) + (adj[v.toNat]!).size = rest n adj dn := by
  unfold rest
  rw [← Finset.sum_erase_add _ _ (Finset.mem_range.mpr hv),
    ← Finset.sum_erase_add (Finset.range n) (fun x => if dn[x]! = 0 then (adj[x]!).size else 0) (Finset.mem_range.mpr hv)]
  have hset : ∀ x, (set dn v 1)[x]! = if x = v.toNat then 1 else dn[x]! :=
    fun x => getElemBang_set _ _ _ _ (by rw [hs]; exact hv)
  simp only [h0, if_true, hset, one_ne_zero, if_false, add_zero]
  congr 1
  refine Finset.sum_congr rfl (fun x hx => ?_)
  rw [if_neg (Finset.ne_of_mem_erase hx)]

/-- The number of the edges. -/
def arcs (n : Nat) (adj : Lists) : Nat := ∑ x ∈ Finset.range n, (adj[x]!).size

theorem rest_init : rest n adj (Cpp.replicate (n : Int) 0) = arcs n adj := by
  unfold rest arcs
  refine Finset.sum_congr rfl (fun x hx => ?_)
  rw [if_pos (by simp [replicate, Finset.mem_range.mp hx])]

/-- `seeded_dijkstra(adj, d, inf)`. -/
theorem seeded_dijkstra_spec (hV : Valid n adj) (hs : d0.size = n) (h0 : ∀ x < n, d0[x]! ≤ inf)
    (hf : n + arcs n adj < 2 ^ 63) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.seeded_dijkstra adj d0 inf
    ⦃⇓ d c => ⌜Res n adj d0 d ∧ c ≤ t0 + 2 + (n + arcs n adj) * (2 * Nat.log2 (n + arcs n adj) + 8)⌝⦄ := by
  have h1 := push_spec
  have h2 := top_spec
  have h3 := pop_spec
  obtain ⟨A, hA⟩ : ∃ A, A = Nat.log2 (n + arcs n adj) + 3 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = 2 * Nat.log2 (n + arcs n adj) + 5 := ⟨_, rfl⟩
  mvcgen [cp.seeded_dijkstra, h1, h2, h3]
  case inv1 =>
    exact ⇓⟨xs, q⟩ c => ⌜(∀ p ∈ q, 0 ≤ p.2 ∧ p.2 < n ∧ d0[p.2.toNat]! = p.1) ∧ (∀ p ∈ q, p.1 < inf) ∧
      (∀ x < xs.prefix.length, inf ≤ d0[x]! ∨ (d0[x]!, (x : Int)) ∈ q) ∧ q.length ≤ xs.prefix.length ∧
      c ≤ t0 + 1 + xs.prefix.length * A⌝
  case inv2 =>
    rename_i s0 h0' nI q0 rq s1 hI1 dn0 b dd sn que dn s2 hI hq x v s3 hx r h0v dn' dv deg s4 hr
    exact ⇓⟨xs, d, q⟩ c => ⌜DI n adj inf d0 d dn' q v.toNat xs.prefix.length ∧
      (∀ x < n, dn'[x]! ≠ 0 → d[x]! ≤ d[v.toNat]!) ∧ dv = d[v.toNat]! ∧ (∀ p ∈ q, p.1 < inf) ∧
      q.length + rest n adj dn' + ((adj[v.toNat]!).size - xs.prefix.length) ≤
        r.length + rest n adj dn' + (adj[v.toNat]!).size ∧
      c + q.length * A + (rest n adj dn' + ((adj[v.toNat]!).size - xs.prefix.length)) * B ≤
        s4 + r.length * A + (rest n adj dn' + (adj[v.toNat]!).size) * B⌝
  case vc4.inv =>
    exact ⟨fun ⟨d, q, dn⟩ c => ⌜DI n adj inf d0 d dn q n 0 ∧ (∀ p ∈ q, p.1 < inf) ∧
        q.length + rest n adj dn ≤ n + arcs n adj ∧
        c + q.length * A + rest n adj dn * B ≤ t0 + 1 + (n + arcs n adj) * (2 * Nat.log2 (n + arcs n adj) + 8)⌝,
      fun ⟨d, q, dn⟩ c => ⌜Res n adj d0 d ∧ c ≤ t0 + 2 + (n + arcs n adj) * (2 * Nat.log2 (n + arcs n adj) + 8)⌝,
      fun ⟨d, q, dn⟩ => q.length + rest n adj dn⟩
  case vc1.step.isTrue.post.success =>
    rename_i s0 h0' nI q0 pref cur suff hr b s1 hI hlt0 r s2 hp
    obtain ⟨i1, i2, i3, i4, i5⟩ := hI
    obtain ⟨rfl, hc⟩ := hp
    dsimp only at i1 i2 i3 i4 i5 hc
    obtain ⟨hcur, hlt⟩ := Proofs.Cpp.EulerianTrail.range_at hr
    subst hcur
    have hlt : pref.length < n := by simpa +zetaDelta [size, hs] using hlt
    have hd : d0[pref.length]! < inf := by
      have := of_decide_eq_true hlt0
      rwa [get_eq, Int.toNat_natCast] at this
    have hl := log2_mono2 (b.length + 1) (n + arcs n adj) (by omega)
    simp only [List.length_append, List.length_singleton]
    rw [get_eq, Int.toNat_natCast]
    refine ⟨fun p hp => ?_, keys_push i2 hd, fun x hx => ?_, by omega, by rw [Nat.add_mul, Nat.one_mul]; omega⟩
    · rcases List.mem_append.mp hp with c | c
      · exact i1 p c
      · rw [List.mem_singleton.mp c]; exact ⟨by simp, by simpa using hlt, by simp⟩
    · by_cases e : x < pref.length
      · rcases i3 x e with c | c
        · exact Or.inl c
        · exact Or.inr (List.mem_append_left _ c)
      · obtain rfl : x = pref.length := by omega
        exact Or.inr (by simp)
  case vc2.step.isFalse =>
    rename_i s0 h0' nI q0 pref cur suff hr b s1 hI hlt0
    obtain ⟨i1, i2, i3, i4, i5⟩ := hI
    dsimp only at i1 i2 i3 i4 i5
    obtain ⟨hcur, hlt⟩ := Proofs.Cpp.EulerianTrail.range_at hr
    subst hcur
    have hd : ¬ d0[pref.length]! < inf := by
      have := fun h => hlt0 (decide_eq_true h)
      rwa [get_eq, Int.toNat_natCast] at this
    simp only [List.length_append, List.length_singleton]
    refine ⟨i1, i2, fun x hx => ?_, by omega, by rw [Nat.add_mul, Nat.one_mul]; omega⟩
    by_cases e : x < pref.length
    · exact i3 x e
    · obtain rfl : x = pref.length := by omega
      exact Or.inl (by omega)
  case vc3.pre =>
    exact ⟨fun p hp => by simp +zetaDelta at hp, fun p hp => by simp +zetaDelta at hp, fun x hx => by simp at hx, by simp +zetaDelta,
      by simp; omega⟩
  case vc5.step.isTrue =>
    rename_i s0 h0' nI q0 rq s1 hI1 dn0 b dd sn que dn s2 hI hq
    obtain ⟨d, q, dn⟩ := b
    obtain ⟨i1, i2, i3, i4⟩ := hI
    obtain rfl : q = [] := by simpa +zetaDelta using hq
    exact ⟨di_end hV h0 i1, by simp only [List.length_nil, Nat.zero_mul] at i4; omega⟩
  case vc6.hq =>
    rename_i s0 h0' nI q0 rq s1 hI1 dn0 b dd sn que dn s2 hI hq
    simpa using hq
  case vc7.hq =>
    rename_i s0 h0' nI q0 rq s1 hI1 dn0 b dd sn que dn s2 hI hq x v s3 hx
    simpa using hq
  case vc8.step.isTrue.post.success =>
    rename_i s0 h0' nI q0 rq s1 hI1 dn0 b dd sn que dn s2 hI hq x v s3 hx r h0v dn' dv deg s4 hr pref cur suff hr2 b2 d2 q2 s6 hJ y c hlt2 d3 q3 s7 hpu
    obtain ⟨i1, i2, i3, i4⟩ := hI
    have i1 : DI n adj inf d0 dd dn que n 0 := i1
    have i2 : ∀ p ∈ que, p.1 < inf := i2
    have i3 : que.length + rest n adj dn ≤ n + arcs n adj := i3
    have i4 : s2 + que.length * A + rest n adj dn * B ≤
      t0 + 1 + (n + arcs n adj) * (2 * Nat.log2 (n + arcs n adj) + 8) := i4
    obtain ⟨⟨x', hx', hp, hm⟩, hc4⟩ := hr
    obtain ⟨hx, hc3⟩ := hx
    obtain rfl : x' = x := Option.some.inj (hx'.symm.trans hx)
    have hlen := hp.length_eq
    rw [List.length_cons] at hlen
    have hlg := log2_mono2 que.length (n + arcs n adj) (by omega)
    have hA' : que.length * A = r.length * A + A := by rw [hlen, Nat.add_mul, Nat.one_mul]
    have hvq := i1.qok x' (hp.mem_iff.mpr (by simp))
    have hv : v.toNat < n := by show x'.2.toNat < n; omega
    have hk : ∀ p ∈ r, p.1 < inf := fun p hp' => i2 p (hp.mem_iff.mpr (by simp [hp']))
    have h0v : dn[v.toNat]! = 0 := of_decide_eq_true h0v
    have hrest := rest_take (adj := adj) i1.sn (v := v) hv h0v
    obtain ⟨t1, t2⟩ := di_take i1 hp hm i2 h0v
    obtain ⟨j1, j2, j3, j4, j5, j6⟩ := hJ
    have j1 : DI n adj inf d0 d2 dn' q2 v.toNat pref.length := j1
    have j2 : ∀ x < n, dn'[x]! ≠ 0 → d2[x]! ≤ d2[v.toNat]! := j2
    have j3 : dv = d2[v.toNat]! := j3
    have j4 : ∀ p ∈ q2, p.1 < inf := j4
    have j5 : q2.length + rest n adj dn' + ((adj[v.toNat]!).size - pref.length) ≤
      r.length + rest n adj dn' + (adj[v.toNat]!).size := j5
    have j6 : s6 + q2.length * A + (rest n adj dn' + ((adj[v.toNat]!).size - pref.length)) * B ≤
      s4 + r.length * A + (rest n adj dn' + (adj[v.toNat]!).size) * B := j6
    obtain ⟨hcur, hlt⟩ := Proofs.Cpp.EulerianTrail.range_at hr2
    subst hcur
    have hlt : pref.length < (adj[v.toNat]!).size := by simpa +zetaDelta [size, get_eq] using hlt
    have hvd : dn'[v.toNat]! ≠ 0 := by
      show (set dn v 1)[v.toNat]! ≠ 0
      rw [getElemBang_set _ _ _ _ (by rw [i1.sn]; exact hv), if_pos rfl]; omega
    have hce : c = d2[v.toNat]! + (eg adj v.toNat pref.length).2 := by
      show dv + _ = _
      rw [j3]
      simp [get_eq]
    have hye : y = (eg adj v.toNat pref.length).1 := by
      show (get (get adj v) _).1 = _
      simp [get_eq]
    simp only [List.length_append, List.length_singleton]
    have hB2 : (rest n adj dn' + ((adj[v.toNat]!).size - pref.length)) * B =
        (rest n adj dn' + ((adj[v.toNat]!).size - (pref.length + 1))) * B + B := by
      rw [show rest n adj dn' + ((adj[v.toNat]!).size - pref.length) =
        (rest n adj dn' + ((adj[v.toNat]!).size - (pref.length + 1))) + 1 by omega, Nat.add_mul, Nat.one_mul]
    have hrest : rest n adj dn' + (adj[v.toNat]!).size = rest n adj dn := hrest
    have hlt2 : c < d2[y.toNat]! := of_decide_eq_true hlt2
    obtain ⟨rfl, hc⟩ := hpu
    have hl := log2_mono2 (q2.length + 1) (n + arcs n adj) (by omega)
    have hcinf : c < inf := lt_of_lt_of_le hlt2 ((j1.le _ (by
      obtain ⟨a, b, -⟩ := hV v.toNat hv pref.length hlt
      rw [hye]; omega)).trans (h0 _ (by
      obtain ⟨a, b, -⟩ := hV v.toNat hv pref.length hlt
      rw [hye]; omega)))
    rw [hce, hye] at hlt2
    obtain ⟨k1, k2, k3⟩ := di_relax hV j1 hv hlt j2 hvd hlt2
    rw [← hce, ← hye] at k1 k2 k3
    refine ⟨k1, fun x hx h => ?_, ?_, keys_push j4 hcinf, by simp only [List.length_append, List.length_singleton]; omega, ?_⟩
    · show (set d2 y c)[x]! ≤ (set d2 y c)[v.toNat]!
      rw [k3]; exact k2 x hx h
    · show dv = (set d2 y c)[v.toNat]!
      rw [k3]; exact j3
    · simp only [List.length_append, List.length_singleton]
      rw [Nat.add_mul q2.length 1 A, Nat.one_mul]
      omega
  case vc9.step.isFalse =>
    rename_i s0 h0' nI q0 rq s1 hI1 dn0 b dd sn que dn s2 hI hq x v s3 hx r h0v dn' dv deg s4 hr pref cur suff hr2 b2 d2 q2 s6 hJ y c hlt2
    obtain ⟨i1, i2, i3, i4⟩ := hI
    have i1 : DI n adj inf d0 dd dn que n 0 := i1
    have i2 : ∀ p ∈ que, p.1 < inf := i2
    have i3 : que.length + rest n adj dn ≤ n + arcs n adj := i3
    have i4 : s2 + que.length * A + rest n adj dn * B ≤
      t0 + 1 + (n + arcs n adj) * (2 * Nat.log2 (n + arcs n adj) + 8) := i4
    obtain ⟨⟨x', hx', hp, hm⟩, hc4⟩ := hr
    obtain ⟨hx, hc3⟩ := hx
    obtain rfl : x' = x := Option.some.inj (hx'.symm.trans hx)
    have hlen := hp.length_eq
    rw [List.length_cons] at hlen
    have hlg := log2_mono2 que.length (n + arcs n adj) (by omega)
    have hA' : que.length * A = r.length * A + A := by rw [hlen, Nat.add_mul, Nat.one_mul]
    have hvq := i1.qok x' (hp.mem_iff.mpr (by simp))
    have hv : v.toNat < n := by show x'.2.toNat < n; omega
    have hk : ∀ p ∈ r, p.1 < inf := fun p hp' => i2 p (hp.mem_iff.mpr (by simp [hp']))
    have h0v : dn[v.toNat]! = 0 := of_decide_eq_true h0v
    have hrest := rest_take (adj := adj) i1.sn (v := v) hv h0v
    obtain ⟨t1, t2⟩ := di_take i1 hp hm i2 h0v
    obtain ⟨j1, j2, j3, j4, j5, j6⟩ := hJ
    have j1 : DI n adj inf d0 d2 dn' q2 v.toNat pref.length := j1
    have j2 : ∀ x < n, dn'[x]! ≠ 0 → d2[x]! ≤ d2[v.toNat]! := j2
    have j3 : dv = d2[v.toNat]! := j3
    have j4 : ∀ p ∈ q2, p.1 < inf := j4
    have j5 : q2.length + rest n adj dn' + ((adj[v.toNat]!).size - pref.length) ≤
      r.length + rest n adj dn' + (adj[v.toNat]!).size := j5
    have j6 : s6 + q2.length * A + (rest n adj dn' + ((adj[v.toNat]!).size - pref.length)) * B ≤
      s4 + r.length * A + (rest n adj dn' + (adj[v.toNat]!).size) * B := j6
    obtain ⟨hcur, hlt⟩ := Proofs.Cpp.EulerianTrail.range_at hr2
    subst hcur
    have hlt : pref.length < (adj[v.toNat]!).size := by simpa +zetaDelta [size, get_eq] using hlt
    have hvd : dn'[v.toNat]! ≠ 0 := by
      show (set dn v 1)[v.toNat]! ≠ 0
      rw [getElemBang_set _ _ _ _ (by rw [i1.sn]; exact hv), if_pos rfl]; omega
    have hce : c = d2[v.toNat]! + (eg adj v.toNat pref.length).2 := by
      show dv + _ = _
      rw [j3]
      simp [get_eq]
    have hye : y = (eg adj v.toNat pref.length).1 := by
      show (get (get adj v) _).1 = _
      simp [get_eq]
    simp only [List.length_append, List.length_singleton]
    have hB2 : (rest n adj dn' + ((adj[v.toNat]!).size - pref.length)) * B =
        (rest n adj dn' + ((adj[v.toNat]!).size - (pref.length + 1))) * B + B := by
      rw [show rest n adj dn' + ((adj[v.toNat]!).size - pref.length) =
        (rest n adj dn' + ((adj[v.toNat]!).size - (pref.length + 1))) + 1 by omega, Nat.add_mul, Nat.one_mul]
    have hrest : rest n adj dn' + (adj[v.toNat]!).size = rest n adj dn := hrest
    have hlt2 : ¬ c < d2[y.toNat]! := fun h => hlt2 (decide_eq_true h)
    rw [hce, hye] at hlt2
    exact ⟨di_skip j1 hlt2, j2, j3, j4, by omega, by omega⟩
  case vc10.step.isFalse.post.success.post.success.isTrue.pre =>
    rename_i s0 h0' nI q0 rq s1 hI1 dn0 b dd sn que dn s2 hI hq x v s3 hx r h0v dn' dv deg s4 hr
    obtain ⟨i1, i2, i3, i4⟩ := hI
    have i1 : DI n adj inf d0 dd dn que n 0 := i1
    have i2 : ∀ p ∈ que, p.1 < inf := i2
    have i3 : que.length + rest n adj dn ≤ n + arcs n adj := i3
    have i4 : s2 + que.length * A + rest n adj dn * B ≤
      t0 + 1 + (n + arcs n adj) * (2 * Nat.log2 (n + arcs n adj) + 8) := i4
    obtain ⟨⟨x', hx', hp, hm⟩, hc4⟩ := hr
    obtain ⟨hx, hc3⟩ := hx
    obtain rfl : x' = x := Option.some.inj (hx'.symm.trans hx)
    have hlen := hp.length_eq
    rw [List.length_cons] at hlen
    have hlg := log2_mono2 que.length (n + arcs n adj) (by omega)
    have hA' : que.length * A = r.length * A + A := by rw [hlen, Nat.add_mul, Nat.one_mul]
    have hvq := i1.qok x' (hp.mem_iff.mpr (by simp))
    have hv : v.toNat < n := by show x'.2.toNat < n; omega
    have hk : ∀ p ∈ r, p.1 < inf := fun p hp' => i2 p (hp.mem_iff.mpr (by simp [hp']))
    have h0v : dn[v.toNat]! = 0 := of_decide_eq_true h0v
    have hrest := rest_take (adj := adj) i1.sn (v := v) hv h0v
    obtain ⟨t1, t2⟩ := di_take i1 hp hm i2 h0v
    exact ⟨t1, t2, rfl, hk, by simp, by simp⟩
  case vc11.step.isFalse.post.success.post.success.isTrue.post.success =>
    rename_i s0 h0' nI q0 rq s1 hI1 dn0 b dd sn que dn s2 hI hq x v s3 hx r h0v dn' dv deg s4 hr r2 d2 q2 s6 hJ
    obtain ⟨i1, i2, i3, i4⟩ := hI
    have i1 : DI n adj inf d0 dd dn que n 0 := i1
    have i2 : ∀ p ∈ que, p.1 < inf := i2
    have i3 : que.length + rest n adj dn ≤ n + arcs n adj := i3
    have i4 : s2 + que.length * A + rest n adj dn * B ≤
      t0 + 1 + (n + arcs n adj) * (2 * Nat.log2 (n + arcs n adj) + 8) := i4
    obtain ⟨⟨x', hx', hp, hm⟩, hc4⟩ := hr
    obtain ⟨hx, hc3⟩ := hx
    obtain rfl : x' = x := Option.some.inj (hx'.symm.trans hx)
    have hlen := hp.length_eq
    rw [List.length_cons] at hlen
    have hlg := log2_mono2 que.length (n + arcs n adj) (by omega)
    have hA' : que.length * A = r.length * A + A := by rw [hlen, Nat.add_mul, Nat.one_mul]
    have hvq := i1.qok x' (hp.mem_iff.mpr (by simp))
    have hv : v.toNat < n := by show x'.2.toNat < n; omega
    have hk : ∀ p ∈ r, p.1 < inf := fun p hp' => i2 p (hp.mem_iff.mpr (by simp [hp']))
    have h0v : dn[v.toNat]! = 0 := of_decide_eq_true h0v
    have hrest := rest_take (adj := adj) i1.sn (v := v) hv h0v
    obtain ⟨t1, t2⟩ := di_take i1 hp hm i2 h0v
    obtain ⟨j1, j2, j3, j4, j5, j6⟩ := hJ
    have hl : (range 0 deg).length = (adj[v.toNat]!).size := by rw [range_length]; simp +zetaDelta [size, get_eq]
    dsimp only at j1 j2 j3 j4 j5 j6
    rw [hl] at j1 j5 j6
    rw [Nat.sub_self, Nat.add_zero] at j5 j6
    have j5 : q2.length + rest n adj dn' ≤ r.length + rest n adj dn' + (adj[v.toNat]!).size := j5
    have j6 : s6 + q2.length * A + rest n adj dn' * B ≤
      s4 + r.length * A + (rest n adj dn' + (adj[v.toNat]!).size) * B := j6
    rw [Nat.add_assoc] at j5
    have hrest : rest n adj dn' + (adj[v.toNat]!).size = rest n adj dn := hrest
    rw [hrest] at j5 j6
    have j5' : q2.length + rest n adj dn' ≤ r.length + rest n adj dn := j5
    refine ⟨⟨di_next j1, j4, ?_, ?_⟩, ?_⟩
    · show q2.length + rest n adj dn' ≤ _
      omega
    · show s6 + q2.length * A + rest n adj dn' * B ≤ _
      omega
    · show q2.length + rest n adj dn' < que.length + rest n adj dn
      omega
  case vc13.step.isFalse.post.success.post.success.isFalse =>
    rename_i s0 h0' nI q0 rq s1 hI1 dn0 b dd sn que dn s2 hI hq x v s3 hx r h0v s4 hr
    obtain ⟨i1, i2, i3, i4⟩ := hI
    have i1 : DI n adj inf d0 dd dn que n 0 := i1
    have i2 : ∀ p ∈ que, p.1 < inf := i2
    have i3 : que.length + rest n adj dn ≤ n + arcs n adj := i3
    have i4 : s2 + que.length * A + rest n adj dn * B ≤
      t0 + 1 + (n + arcs n adj) * (2 * Nat.log2 (n + arcs n adj) + 8) := i4
    obtain ⟨⟨x', hx', hp, hm⟩, hc4⟩ := hr
    obtain ⟨hx, hc3⟩ := hx
    obtain rfl : x' = x := Option.some.inj (hx'.symm.trans hx)
    have hlen := hp.length_eq
    rw [List.length_cons] at hlen
    have hlg := log2_mono2 que.length (n + arcs n adj) (by omega)
    have hA' : que.length * A = r.length * A + A := by rw [hlen, Nat.add_mul, Nat.one_mul]
    have hvq := i1.qok x' (hp.mem_iff.mpr (by simp))
    have hv : v.toNat < n := by show x'.2.toNat < n; omega
    have hk : ∀ p ∈ r, p.1 < inf := fun p hp' => i2 p (hp.mem_iff.mpr (by simp [hp']))
    have h0v : ¬ dn[v.toNat]! = 0 := fun h => h0v (decide_eq_true h)
    refine ⟨⟨di_drop i1 hp h0v, hk, ?_, ?_⟩, ?_⟩
    · show r.length + rest n adj dn ≤ _
      omega
    · show s4 + r.length * A + rest n adj dn * B ≤ _
      omega
    · show r.length + rest n adj dn < que.length + rest n adj dn
      omega
  case vc14.post.success.pre =>
    rename_i s0 h0' nI q0 rq s1 hI1 dn0
    obtain ⟨i1, i2, i3, i4, i5⟩ := hI1
    have hnI : nI = (n : Int) := by rw [← hs]; rfl
    have hl : (range 0 nI).length = n := by rw [range_length, hnI]; omega
    dsimp only at i1 i2 i3 i4 i5
    rw [hl] at i3 i4 i5
    have hr := rest_init (n := n) (adj := adj)
    have e : dn0 = Cpp.replicate (n : Int) 0 := by rw [← hnI]
    show (DI n adj inf d0 d0 dn0 rq n 0 ∧ _ ∧ _ ∧ _) ∧ rq.length + rest n adj dn0 < fuel
    rw [e, hr]
    refine ⟨⟨di_init hs i1 i3, i2, by omega, ?_⟩, by simp only [fuel]; omega⟩
    have e1 : rq.length * A ≤ n * A := Nat.mul_le_mul_right _ i4
    have e2 : n * A + n + n * A + arcs n adj * B ≤ (n + arcs n adj) * (2 * Nat.log2 (n + arcs n adj) + 8) := by
      have e3 : n * A + n + n * A + arcs n adj * B ≤ n * (2 * Nat.log2 (n + arcs n adj) + 8) + arcs n adj * (2 * Nat.log2 (n + arcs n adj) + 8) := by
        have f1 : n * A + n + n * A = n * (2 * A + 1) := by ring
        have f2 : n * (2 * A + 1) ≤ n * (2 * Nat.log2 (n + arcs n adj) + 8) := Nat.mul_le_mul_left _ (by omega)
        have f3 : arcs n adj * B ≤ arcs n adj * (2 * Nat.log2 (n + arcs n adj) + 8) := Nat.mul_le_mul_left _ (by omega)
        omega
      rw [Nat.add_mul]; exact e3
    rw [hnI, Int.toNat_natCast]
    omega
  case vc15.post.success.post.success =>
    rename_i s0 h0' nI q0 rq s1 hI1 dn0 r d s2 hI
    exact hI
  all_goals simp

/-! ## The graph -/

open Proofs.Math.Steiner

/-- The vertices of an array. -/
abbrev vx (a : Array Int) : Nat → Nat := fun e => (a[e]!).toNat

/-- The weights. -/
abbrev wg (cost : Array Int) : Nat → Int := fun e => cost[e]!

/-- The edges of the input. -/
structure Graph (n m : Nat) (fr to_ cost : Array Int) : Prop where
  hn : n < 2 ^ 31
  hm : m < 2 ^ 31
  sz : cost.size = m
  hf : ∀ e < m, 0 ≤ fr[e]! ∧ fr[e]! < n
  ht : ∀ e < m, 0 ≤ to_[e]! ∧ to_[e]! < n
  hc : ∀ e < m, 0 ≤ cost[e]!

variable {m : Nat} {fr to_ cost : Array Int}

/-- The adjacency lists of the first `i` edges. -/
structure AI (n : Nat) (fr to_ cost : Array Int) (i : Nat) (adj : Lists) : Prop where
  sz : adj.size = n
  mem : ∀ x < n, ∀ p, p ∈ adj[x]! ↔ ∃ e < i, (x = vx fr e ∧ p = (to_[e]!, cost[e]!)) ∨ (x = vx to_ e ∧ p = (fr[e]!, cost[e]!))
  arc : arcs n adj = 2 * i

theorem adj_push (hs : adj.size = n) {x : Int} (hx : x.toNat < n) (p : Int × Int) :
    (set adj x ((get adj x).push p)).size = n ∧
      (∀ y, (set adj x ((get adj x).push p))[y]! = if y = x.toNat then (adj[y]!).push p else adj[y]!) ∧
      arcs n (set adj x ((get adj x).push p)) = arcs n adj + 1 := by
  have hset : ∀ y, (set adj x ((get adj x).push p))[y]! = if y = x.toNat then (adj[y]!).push p else adj[y]! := fun y => by
    rw [getElemBang_set _ _ _ _ (by rw [hs]; exact hx)]
    split
    · rename_i e; rw [e, get_eq]
    · rfl
  refine ⟨by simp [hs], hset, ?_⟩
  unfold arcs
  rw [← Finset.sum_erase_add _ _ (Finset.mem_range.mpr hx),
    ← Finset.sum_erase_add (Finset.range n) (fun y => (adj[y]!).size) (Finset.mem_range.mpr hx)]
  rw [hset, if_pos rfl, Array.size_push, Nat.add_assoc]
  congr 1
  refine Finset.sum_congr rfl (fun y hy => ?_)
  rw [hset, if_neg (Finset.ne_of_mem_erase hy)]

theorem ai_init (n : Nat) : AI n fr to_ cost 0 (Cpp.replicate (n : Int) ([] : List (Int × Int)).toArray) := by
  have e : ∀ x < n, (Cpp.replicate (n : Int) (([] : List (Int × Int)).toArray))[x]! = ([] : List (Int × Int)).toArray := fun x hx => by
    simp [replicate, hx]
  refine ⟨by simp [replicate], fun x hx p => by rw [e x hx]; simp, ?_⟩
  unfold arcs
  exact Finset.sum_eq_zero (fun x hx => by rw [e x (Finset.mem_range.mp hx)]; rfl)

theorem ai_step (hG : Graph n m fr to_ cost) {i : Nat} (hi : i < m) (h : AI n fr to_ cost i adj) :
    AI n fr to_ cost (i + 1)
      (set (set adj fr[i]! ((get adj fr[i]!).push (to_[i]!, cost[i]!))) to_[i]!
        ((get (set adj fr[i]! ((get adj fr[i]!).push (to_[i]!, cost[i]!))) to_[i]!).push (fr[i]!, cost[i]!))) := by
  have f1 := hG.hf i hi
  have f2 := hG.ht i hi
  obtain ⟨s1, g1, a1⟩ := adj_push h.sz (x := fr[i]!) (by omega) (to_[i]!, cost[i]!)
  obtain ⟨s2, g2, a2⟩ := adj_push s1 (x := to_[i]!) (by omega) (fr[i]!, cost[i]!)
  refine ⟨s2, fun x hx p => ?_, by rw [a2, a1, h.arc]; ring⟩
  have e1 : p ∈ (set adj fr[i]! ((get adj fr[i]!).push (to_[i]!, cost[i]!)))[x]! ↔
      p ∈ adj[x]! ∨ (x = vx fr i ∧ p = (to_[i]!, cost[i]!)) := by
    rw [g1]; split
    · rename_i c; rw [Array.mem_push]; exact or_congr Iff.rfl ⟨fun h => ⟨c, h⟩, fun h => h.2⟩
    · rename_i c; exact ⟨Or.inl, fun h => h.resolve_right (fun h => c h.1)⟩
  have e2 : p ∈ (set (set adj fr[i]! ((get adj fr[i]!).push (to_[i]!, cost[i]!))) to_[i]!
        ((get (set adj fr[i]! ((get adj fr[i]!).push (to_[i]!, cost[i]!))) to_[i]!).push (fr[i]!, cost[i]!)))[x]! ↔
      p ∈ (set adj fr[i]! ((get adj fr[i]!).push (to_[i]!, cost[i]!)))[x]! ∨ (x = vx to_ i ∧ p = (fr[i]!, cost[i]!)) := by
    rw [g2]; split
    · rename_i c; rw [Array.mem_push]; exact or_congr Iff.rfl ⟨fun h => ⟨c, h⟩, fun h => h.2⟩
    · rename_i c; exact ⟨Or.inl, fun h => h.resolve_right (fun h => c h.1)⟩
  rw [e2, e1, h.mem x hx p]
  constructor
  · rintro ((⟨e, he, h⟩ | h) | h)
    · exact ⟨e, by omega, h⟩
    · exact ⟨i, by omega, Or.inl h⟩
    · exact ⟨i, by omega, Or.inr h⟩
  · rintro ⟨e, he, hh⟩
    by_cases c : e = i
    · subst c; rcases hh with hh | hh
      · exact Or.inl (Or.inr hh)
      · exact Or.inr hh
    · exact Or.inl (Or.inl ⟨e, by omega, hh⟩)

theorem eg_mem {x j : Nat} (hj : j < (adj[x]!).size) : eg adj x j ∈ adj[x]! := by
  unfold eg
  rw [getElem!_pos _ j hj]
  exact Array.getElem_mem hj

theorem ai_valid (hG : Graph n m fr to_ cost) (h : AI n fr to_ cost m adj) : Valid n adj := by
  intro x hx j hj
  obtain ⟨e, he, ⟨-, hp⟩ | ⟨-, hp⟩⟩ := (h.mem x hx _).mp (eg_mem hj)
  · rw [hp]; exact ⟨(hG.ht e he).1, (hG.ht e he).2, hG.hc e he⟩
  · rw [hp]; exact ⟨(hG.hf e he).1, (hG.hf e he).2, hG.hc e he⟩

/-! ## The tables -/

/-- `a` at `v` is at least the weight of some edges connecting `v` and the terminals of `s`, or `inf`. -/
def Snd (m : Nat) (fr to_ cost : Array Int) (inf : Int) (t : Nat → Nat) (s v : Nat) (a : Int) : Prop :=
  0 ≤ a ∧ (a < inf → ∃ F ⊆ Finset.range m, (∀ i, s.testBit i = true → Conn (vx fr) (vx to_) F v (t i)) ∧ wt (wg cost) F ≤ a)

theorem snd_clo (hG : Graph n m fr to_ cost) (h : AI n fr to_ cost m adj) (inf : Int) (t : Nat → Nat) (s : Nat) :
    Clo n adj (Snd m fr to_ cost inf t s) := by
  intro x hx j hj a ⟨hna, ha⟩
  refine ⟨by have := (ai_valid hG h x hx j hj).2.2; omega, fun hlt => ?_⟩
  have key : ∀ e < m, (x = vx fr e ∧ eg adj x j = (to_[e]!, cost[e]!)) ∨ (x = vx to_ e ∧ eg adj x j = (fr[e]!, cost[e]!)) →
      ∃ F ⊆ Finset.range m, (∀ i, s.testBit i = true → Conn (vx fr) (vx to_) F (eg adj x j).1.toNat (t i)) ∧
        wt (wg cost) F ≤ a + (eg adj x j).2 := by
    intro e he hp
    have hc := hG.hc e he
    have h2 : (eg adj x j).2 = cost[e]! := by rcases hp with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h]
    obtain ⟨F, hF, hb, hw⟩ := ha (by omega)
    refine ⟨insert e F, Finset.insert_subset (Finset.mem_range.mpr he) hF, fun i hi => ?_, ?_⟩
    · refine Conn.trans (Adj.con ⟨e, Finset.mem_insert_self e F, ?_⟩) (Conn.mono (Finset.subset_insert e F) (hb i hi))
      rcases hp with ⟨h1, h⟩ | ⟨h1, h⟩
      · rw [h]; exact Or.inr ⟨rfl, h1⟩
      · rw [h]; exact Or.inl ⟨rfl, h1⟩
    · have := wt_insert (c := wg cost) (F := F) hG.hc he
      rw [h2]
      have e' : wg cost e = cost[e]! := rfl
      omega
  obtain ⟨e, he, hp⟩ := (h.mem x hx _).mp (eg_mem hj)
  exact key e he hp

/-- The table `s` of `dp`. -/
structure Row (n m K : Nat) (fr to_ cost : Array Int) (inf : Int) (t : Nat → Nat) (dp : Array (Array Int)) (s : Nat) : Prop where
  sz : (dp[s]!).size = n
  snd : ∀ v < n, Snd m fr to_ cost inf t s v (dp[s]!)[v]!
  zero : s = 0 → ∀ v < n, (dp[s]!)[v]! = 0
  single : ∀ i < K, s = 2 ^ i → (dp[s]!)[t i]! ≤ 0
  edge : ∀ e < m, (dp[s]!)[vx fr e]! ≤ (dp[s]!)[vx to_ e]! + wg cost e ∧
    (dp[s]!)[vx to_ e]! ≤ (dp[s]!)[vx fr e]! + wg cost e
  merge : ∀ Y, Y &&& s = Y → Y ≠ 0 → Y ≠ s → ∀ v < n, (dp[s]!)[v]! ≤ (dp[Y]!)[v]! + (dp[s - Y]!)[v]!

variable {K : Nat} {t : Nat → Nat} {dp : Array (Array Int)}

theorem row_push {s : Nat} (hs : s < dp.size) (h : Row n m K fr to_ cost inf t dp s) (d : Array Int) :
    Row n m K fr to_ cost inf t (dp.push d) s := by
  have e : ∀ Y, Y < dp.size → (dp.push d)[Y]! = dp[Y]! := fun Y hY => by rw [getElemBang_push, if_pos hY]
  have e0 := e s hs
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨by rwa [e0], by rwa [e0], by rwa [e0], by rwa [e0], by rwa [e0], fun Y hY a b v hv => ?_⟩
  have := sub_le hY
  rw [e0, e Y (by omega), e (s - Y) (by omega)]
  exact h6 Y hY a b v hv

theorem row_zero (hG : Graph n m fr to_ cost) (hi : 0 < inf) (d : Array Int) (hd : d.size = n) (h0 : ∀ v < n, d[v]! = 0) :
    Row n m K fr to_ cost inf t (([] : List (Array Int)).toArray.push d) 0 := by
  have e : (([] : List (Array Int)).toArray.push d)[0]! = d := by simp
  refine ⟨by rw [e, hd], fun v hv => ⟨by rw [e, h0 v hv], fun _ => ⟨∅, by simp, fun i hi => by simp at hi, ?_⟩⟩, fun _ => by rw [e]; exact h0,
    fun i _ h => ?_, fun g hg => ?_, fun Y hY hY0 _ => ?_⟩
  · rw [e, h0 v hv]; simp [wt]
  · have := Nat.two_pow_pos i; omega
  · have f1 := hG.hf g hg
    have f2 := hG.ht g hg
    have f3 := hG.hc g hg
    rw [e, h0 _ (by show (fr[g]!).toNat < n; omega), h0 _ (by show (to_[g]!).toNat < n; omega)]
    exact ⟨by show (0 : Int) ≤ 0 + cost[g]!; omega, by show (0 : Int) ≤ 0 + cost[g]!; omega⟩
  · have := sub_le hY; omega

/-- The initial distances of the table `s`. -/
structure Seed (n m K : Nat) (fr to_ cost : Array Int) (inf : Int) (t : Nat → Nat) (dp : Array (Array Int)) (s : Nat) (d : Array Int) :
    Prop where
  sz : d.size = n
  le : ∀ v < n, d[v]! ≤ inf
  snd : ∀ v < n, Snd m fr to_ cost inf t s v d[v]!
  single : ∀ i < K, s = 2 ^ i → d[t i]! ≤ 0
  /-- the splits done -/
  merge : ∀ Y, Y &&& s = Y → Y ≠ 0 → Y ≠ s → s - Y ≤ Y → ∀ v < n, d[v]! ≤ (dp[Y]!)[v]! + (dp[s - Y]!)[v]!

theorem row_new (hG : Graph n m fr to_ cost) (hA : AI n fr to_ cost m adj) (ht : ∀ i < K, t i < n) {s : Nat}
    (hs : s = dp.size) (h0 : s ≠ 0) {d r : Array Int} (h : Seed n m K fr to_ cost inf t dp s d) (hr : Res n adj d r) :
    Row n m K fr to_ cost inf t (dp.push r) s := by
  have e : (dp.push r)[s]! = r := by rw [getElemBang_push, hs]; simp
  have e' : ∀ Y, Y < dp.size → (dp.push r)[Y]! = dp[Y]! := fun Y hY => by rw [getElemBang_push, if_pos hY]
  obtain ⟨r1, r2, r3, r4⟩ := hr
  have hed : ∀ x < n, ∀ p ∈ adj[x]!, r[p.1.toNat]! ≤ r[x]! + p.2 := by
    intro x hx p hp
    obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hp
    have := r4 x hx j hj
    unfold eg at this
    rwa [getElem!_pos _ j hj] at this
  refine ⟨by rw [e, r1], fun v hv => ?_, fun h => absurd h h0, fun i hi hs' => ?_, fun g hg => ?_, fun Y hY a b v hv => ?_⟩
  · rw [e]; exact r3 _ (snd_clo hG hA inf t s) h.snd v hv
  · rw [e]; exact (r2 _ (ht i hi)).trans (h.single i hi hs')
  · rw [e]
    have f1 := hG.hf g hg
    have f2 := hG.ht g hg
    have g1 : vx fr g < n := by show (fr[g]!).toNat < n; omega
    have g2 : vx to_ g < n := by show (to_[g]!).toNat < n; omega
    exact ⟨hed _ g2 _ ((hA.mem _ g2 _).mpr ⟨g, hg, Or.inr ⟨rfl, rfl⟩⟩), hed _ g1 _ ((hA.mem _ g1 _).mpr ⟨g, hg, Or.inl ⟨rfl, rfl⟩⟩)⟩
  · have hl := sub_le hY
    rw [e, e' Y (by omega), e' (s - Y) (by omega)]
    refine (r2 v hv).trans ?_
    by_cases c : s - Y ≤ Y
    · exact h.merge Y hY a b c v hv
    · have := h.merge (s - Y) (sub_rest hY) (by omega) (by omega) (by omega) v hv
      rw [show s - (s - Y) = Y by omega] at this
      omega

/-- The distances of the table `s` while the splits are tried: all the splits `Y` with `P Y` are done. -/
structure Mid (n m K : Nat) (fr to_ cost : Array Int) (inf : Int) (t : Nat → Nat) (dp : Array (Array Int)) (s : Nat) (d : Array Int)
    (P : Nat → Nat → Prop) : Prop where
  sz : d.size = n
  le : ∀ v < n, d[v]! ≤ inf
  snd : ∀ v < n, Snd m fr to_ cost inf t s v d[v]!
  single : ∀ i < K, s = 2 ^ i → d[t i]! ≤ 0
  merge : ∀ Y, Y &&& s = Y → Y ≠ 0 → Y ≠ s → ∀ v < n, P Y v → d[v]! ≤ (dp[Y]!)[v]! + (dp[s - Y]!)[v]!

theorem Mid.weaken {s : Nat} {d : Array Int} {P P' : Nat → Nat → Prop} (h : Mid n m K fr to_ cost inf t dp s d P)
    (hP : ∀ Y, Y &&& s = Y → Y ≠ 0 → Y ≠ s → ∀ v < n, P' Y v → P Y v) : Mid n m K fr to_ cost inf t dp s d P' :=
  ⟨h.sz, h.le, h.snd, h.single, fun Y a b c v hv hp => h.merge Y a b c v hv (hP Y a b c v hv hp)⟩

/-- The terminal `i` alone. -/
theorem mid_single {s i : Nat} {d : Array Int} (hi : 0 < inf) (ht : t i < n) (hs : s = 2 ^ i)
    (h : Mid n m i fr to_ cost inf t dp s d (fun _ _ => False)) :
    Mid n m (i + 1) fr to_ cost inf t dp s (set d (t i : Int) 0) (fun _ _ => False) := by
  have hset : ∀ x, (set d (t i : Int) 0)[x]! = if x = t i then 0 else d[x]! := fun x => by
    rw [getElemBang_set _ _ _ _ (by rw [h.sz]; simpa using ht)]; simp
  refine ⟨by simp [h.sz], fun x hx => ?_, fun x hx => ?_, fun j hj hs' => ?_, fun _ _ _ _ _ _ hp => hp.elim⟩
  · rw [hset]; split
    · omega
    · exact h.le x hx
  · rw [hset]; split
    · rename_i e
      refine ⟨le_refl _, fun _ => ⟨∅, by simp, fun j hj => ?_, by simp [wt]⟩⟩
      rw [hs, Nat.testBit_two_pow] at hj
      have hj : i = j := by simpa using hj
      rw [← hj, e]; exact Conn.refl _
    · exact h.snd x hx
  · have : j = i := Nat.pow_right_injective (le_refl 2) (hs'.symm.trans hs)
    rw [this, hset, if_pos rfl]

theorem mid_other {s i : Nat} {d : Array Int} (hs : s ≠ 2 ^ i) (h : Mid n m i fr to_ cost inf t dp s d (fun _ _ => False)) :
    Mid n m (i + 1) fr to_ cost inf t dp s d (fun _ _ => False) :=
  ⟨h.sz, h.le, h.snd, fun j hj hs' => h.single j (by
    by_contra c
    obtain rfl : j = i := by omega
    exact hs hs') hs', h.merge⟩

theorem mid_init {s : Nat} (hi : 0 < inf) :
    Mid n m 0 fr to_ cost inf t dp s (Cpp.replicate (n : Int) inf) (fun _ _ => False) := by
  have e : ∀ x < n, (Cpp.replicate (n : Int) inf)[x]! = inf := fun x hx => by simp [replicate, hx]
  refine ⟨by simp [replicate], fun x hx => le_of_eq (e x hx), fun x hx => ?_, fun j hj => by omega,
    fun _ _ _ _ _ _ hp => hp.elim⟩
  rw [e x hx]
  exact ⟨by omega, fun h => absurd h (by omega)⟩

/-- The split `u` at the vertex `v`. -/
theorem mid_step (hG : Graph n m fr to_ cost) {s u v : Nat} {d : Array Int} {P : Nat → Nat → Prop} (hi : 0 < inf) (hv : v < n)
    (h : Mid n m K fr to_ cost inf t dp s d P) (hu : u &&& s = u)
    (hu0 : u ≠ 0) (hus : u ≠ s)
    (hsnd : ∀ Y < s, ∀ v < n, Snd m fr to_ cost inf t Y v (dp[Y]!)[v]!) :
    Mid n m K fr to_ cost inf t dp s
      (if (dp[u]!)[v]! + (dp[s - u]!)[v]! < d[v]! then set d (v : Int) ((dp[u]!)[v]! + (dp[s - u]!)[v]!) else d)
      (fun Y x => P Y x ∨ (Y = u ∧ x = v)) := by
  have hl := sub_le hu
  have key : Snd m fr to_ cost inf t s v ((dp[u]!)[v]! + (dp[s - u]!)[v]!) := by
    have n1 := (hsnd u (by omega) v hv).1
    have n2 := (hsnd (s - u) (by omega) v hv).1
    refine ⟨by omega, fun hlt => ?_⟩
    obtain ⟨F1, a1, b1, c1⟩ := (hsnd u (by omega) v hv).2 (by omega)
    obtain ⟨F2, a2, b2, c2⟩ := (hsnd (s - u) (by omega) v hv).2 (by omega)
    refine ⟨F1 ∪ F2, Finset.union_subset a1 a2, fun i hi => ?_, (wt_union (c := wg cost) hG.hc a1).trans (by omega)⟩
    by_cases hc : u.testBit i = true
    · exact Conn.mono Finset.subset_union_left (b1 i hc)
    · exact Conn.mono Finset.subset_union_right (b2 i (by rw [testBit_sub i s u hu, hi]; simpa using hc))
  split
  · rename_i hlt
    have hset : ∀ x, (set d (v : Int) ((dp[u]!)[v]! + (dp[s - u]!)[v]!))[x]! =
        if x = v then (dp[u]!)[v]! + (dp[s - u]!)[v]! else d[x]! := fun x => by
      rw [getElemBang_set _ _ _ _ (by rw [h.sz]; simpa using hv)]; simp
    have hle : ∀ x, (set d (v : Int) ((dp[u]!)[v]! + (dp[s - u]!)[v]!))[x]! ≤ d[x]! := fun x => by
      rw [hset]; split
      · rename_i e; rw [e]; omega
      · exact le_refl _
    refine ⟨by simp [h.sz], fun x hx => (hle x).trans (h.le x hx), fun x hx => ?_,
      fun i hi hs => (hle _).trans (h.single i hi hs), fun Y hY h0 hs x hx hp => ?_⟩
    · rw [hset]; split
      · rename_i e; rw [e]; exact key
      · exact h.snd x hx
    · rcases hp with hp | ⟨rfl, rfl⟩
      · exact (hle x).trans (h.merge Y hY h0 hs x hx hp)
      · rw [hset, if_pos rfl]
  · rename_i hge
    refine ⟨h.sz, h.le, h.snd, h.single, fun Y hY h0 hs x hx hp => ?_⟩
    rcases hp with hp | ⟨rfl, rfl⟩
    · exact h.merge Y hY h0 hs x hx hp
    · omega

/-- All the splits are done. -/
theorem mid_seed {s : Nat} {d : Array Int} {P : Nat → Nat → Prop} (h : Mid n m K fr to_ cost inf t dp s d P)
    (hP : ∀ Y, Y &&& s = Y → Y ≠ 0 → Y ≠ s → s - Y ≤ Y → ∀ v < n, P Y v) : Seed n m K fr to_ cost inf t dp s d :=
  ⟨h.sz, h.le, h.snd, h.single, fun Y a b c d' v hv => h.merge Y a b c v hv (hP Y a b c d' v hv)⟩

/-- The tables give the weight of the minimum tree; the last terminal is `t K`. -/
theorem result (hG : Graph n m fr to_ cost) (ht : ∀ i < K + 1, t i < n) (hinf : inf = 1 + wt (wg cost) (Finset.range m))
    (h : ∀ s < 2 ^ K, Row n m K fr to_ cost inf t dp s) :
    Opt (vx fr) (vx to_) (wg cost) m (K + 1) t
      (if (dp[2 ^ K - 1]!)[t K]! < inf then some (dp[2 ^ K - 1]!)[t K]! else none) := by
  have hp : (0 : Nat) < 2 ^ K := Nat.two_pow_pos K
  have hSub : Sub (vx fr) (vx to_) (wg cost) n m K t (fun s v => (dp[s]!)[v]!) :=
    ⟨fun v hv => le_of_eq ((h 0 hp).zero rfl v hv),
      fun i hi => (h _ (Nat.pow_lt_pow_right (by omega) hi)).single i hi rfl,
      fun e he X hX => (h X hX).edge e he, fun X hX Y hY a b v hv => (h X hX).merge Y hY a b v hv⟩
  have hab : ∀ e < m, vx fr e < n ∧ vx to_ e < n := fun e he => by
    have f1 := hG.hf e he
    have f2 := hG.ht e he
    exact ⟨by show (fr[e]!).toNat < n; omega, by show (to_[e]!).toNat < n; omega⟩
  have hbit : ∀ i, ((2 : Nat) ^ K - 1).testBit i = true ↔ i < K := fun i => by simp [Nat.testBit_two_pow_sub_one]
  have low : ∀ F ⊆ Finset.range m, Connects (vx fr) (vx to_) (K + 1) t F → (dp[2 ^ K - 1]!)[t K]! ≤ wt (wg cost) F :=
    fun F hF hC => lower hSub hG.hc hab _ F (le_refl _) hF (2 ^ K - 1) (by omega) (t K) (ht K (by omega))
      (fun i hi => hC K (by omega) i (by have := (hbit i).mp hi; omega))
  split
  · rename_i hlt
    obtain ⟨F, hF, hb, hw⟩ := (h _ (show 2 ^ K - 1 < 2 ^ K by omega)).snd _ (ht K (by omega)) |>.2 hlt
    have hto : ∀ i < K + 1, Conn (vx fr) (vx to_) F (t K) (t i) := fun i hi => by
      by_cases c : i = K
      · rw [c]; exact Conn.refl _
      · exact hb i ((hbit i).mpr (by omega))
    have hC : Connects (vx fr) (vx to_) (K + 1) t F := fun i hi j hj => (hto i hi).symm.trans (hto j hj)
    exact ⟨⟨F, hF, hC, le_antisymm hw (low F hF hC)⟩, low⟩
  · rename_i hge
    intro F hF hC
    have h1 := low F hF hC
    have h2 := wt_mono (c := wg cost) hG.hc (le_refl _) hF
    omega

theorem shl_one (p : Nat) : shl 1 (p : Int) = ((2 ^ p : Nat) : Int) := by simp [shl]

/-- `steiner_tree(n, from, to, cost, terminals)`: the least weight of the edges connecting the terminals. -/
theorem steiner_tree_spec (hG : Graph n m fr to_ cost) (term : Array Int) (hk : term.size ≤ 30)
    (ht : ∀ i < term.size, 0 ≤ term[i]! ∧ term[i]! < n) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.steiner_tree (n : Int) fr to_ cost term
    ⦃⇓ r c => ⌜Opt (vx fr) (vx to_) (wg cost) m term.size (vx term) r ∧
      c ≤ t0 + 3 + 2 * n + 3 * m + 3 ^ (term.size - 1) * (n + 1) +
        2 ^ (term.size - 1) * (term.size + n + 4 + (n + 2 * m) * (2 * Nat.log2 (n + 2 * m) + 8))⌝⦄ := by
  have hs := fun (d0 : Array Int) (adj : Lists) (inf : Int) (hA : AI n fr to_ cost m adj) (h1 : d0.size = n) h2 =>
    seeded_dijkstra_spec (n := n) (d0 := d0) (inf := inf) (ai_valid hG hA) h1 h2
      (by rw [hA.arc]; have := hG.hn; have := hG.hm; omega)
  obtain ⟨K, hK⟩ : ∃ K, K = term.size - 1 := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = (n + 2 * m) * (2 * Nat.log2 (n + 2 * m) + 8) := ⟨_, rfl⟩
  rw [← hK, ← hD]
  mvcgen [cp.steiner_tree, hs]
  case inv1 =>
    exact ⇓⟨xs, inf, adj⟩ c => ⌜AI n fr to_ cost xs.prefix.length adj ∧
      inf = 1 + wt (wg cost) (Finset.range xs.prefix.length) ∧ c = t0 + 1 + n + 3 * xs.prefix.length⌝
  case inv2 =>
    rename_i s0 h0' kk hk0 mm t1 adj0 r inf adj full dp0 t2 s1 hI1 zero dp1
    exact ⇓⟨xs, dp⟩ c => ⌜dp.size = xs.prefix.length + 1 ∧
      (∀ s < xs.prefix.length + 1, Row n m K fr to_ cost inf (vx term) dp s) ∧
      c ≤ s1 + n + 1 + (∑ x ∈ Finset.range (xs.prefix.length + 1), cnt x) * (n + 1) + xs.prefix.length * (n + K + 4 + D)⌝
  case inv3 =>
    rename_i s0 h0' kk hk0 mm t1 adj0 r inf adj full dp0 t2 s1 hI1 zero dp1 pref cur suff hr b s2 hI2 t3 d0
    exact ⇓⟨xs, d⟩ c => ⌜Mid n m xs.prefix.length fr to_ cost inf (vx term) b cur.toNat d (fun _ _ => False) ∧
      c = s2 + 1 + n + xs.prefix.length⌝
  case inv4 =>
    rename_i s0 h0' kk hk0 mm t1 adj0 r inf adj full dp0 t2 s1 hI1 zero dp1 pref cur suff hr b s2 hI2 t3 d0 r3 u0 s3 hI3 bw dw uw s4 hW hcond
    exact ⇓⟨xs, d⟩ c => ⌜Mid n m K fr to_ cost inf (vx term) b cur.toNat d
      (fun Y x => uw.toNat < Y ∨ (Y = uw.toNat ∧ x < xs.prefix.length)) ∧ c = s4 + 1 + xs.prefix.length⌝
  case vc7.inv =>
    rename_i s0 h0' kk hk0 mm t1 adj0 r inf adj full dp0 t2 s1 hI1 zero dp1 pref cur suff hr b s2 hI2 t3 d0 r3 u0 s3 hI3
    exact ⟨fun ⟨d, u⟩ c => ⌜0 ≤ u ∧ u.toNat &&& cur.toNat = u.toNat ∧ u.toNat < cur.toNat ∧
        Mid n m K fr to_ cost inf (vx term) b cur.toNat d (fun Y _ => u.toNat < Y) ∧
        c + (rnk cur.toNat u.toNat + 1) * (n + 1) ≤ s3 + cnt cur.toNat * (n + 1)⌝,
      fun ⟨d, u⟩ c => ⌜Seed n m K fr to_ cost inf (vx term) b cur.toNat d ∧ c ≤ s3 + cnt cur.toNat * (n + 1)⌝,
      fun ⟨d, u⟩ => u.toNat⟩
  case vc1.isTrue =>
    rename_i s0 h0' kk hk0
    have hks : kk = (term.size : Int) := rfl
    have hk0' : kk = 0 := of_decide_eq_true hk0
    have e : term.size = 0 := by omega
    rw [e]
    refine ⟨⟨⟨∅, by simp, fun i hi => by omega, by simp [wt]⟩, fun F hF _ => wt_nonneg hG.hc hF⟩, by omega⟩
  case vc2.step =>
    rename_i s0 h0' kk hk0 mm t1 adj0 pref cur suff hr b inf adj s1 hI inf2 adj2 adj3
    have hmm : mm = (m : Int) := by rw [← hG.sz]; rfl
    obtain ⟨hcur, hlt⟩ := Proofs.Cpp.EulerianTrail.range_at hr
    have hlt : pref.length < m := by rw [hmm] at hlt; exact hlt
    subst hcur
    obtain ⟨g1, g2, g3⟩ := hI
    dsimp only at g1 g2 g3
    simp only [List.length_append, List.length_singleton]
    refine ⟨?_, ?_, by omega⟩
    · have := ai_step hG hlt g1
      simpa only [adj3, adj2, adj, get_eq, Int.toNat_natCast] using this
    · show b.1 + get cost _ = _
      rw [g2, get_eq, Int.toNat_natCast]
      unfold wt
      rw [Finset.sum_range_succ]
      have e : wg cost pref.length = cost[pref.length]! := rfl
      omega
  case vc3.isFalse.pre =>
    rename_i s0 h0' kk hk0 mm t1 adj0
    refine ⟨ai_init n, by simp [wt], ?_⟩
    simp only [List.length_nil]
    show s0 + 1 + ((n : Nat) : Int).toNat = _
    omega
  case vc4.step.isTrue =>
    rename_i s0 h0' kk hk0 mm t1 adj0 r inf adj full dp0 t2 s1 hI1 zero dp1 pref cur suff hr b s2 hI2 t3 d0 pref2 cur2 suff2 hr2 b2 s3 hV hcond d2
    have hks : kk = (term.size : Int) := rfl
    have hk0' : ¬ kk = 0 := fun h => hk0 (decide_eq_true h)
    have hKs : term.size = K + 1 := by omega
    have hmm : mm = (m : Int) := by rw [← hG.sz]; rfl
    obtain ⟨g1, g2, g3⟩ := hI1
    have hl0 : (range 0 mm).length = m := by rw [range_length, hmm]; omega
    dsimp only at g1 g2 g3
    rw [hl0] at g1 g2 g3
    have hA : AI n fr to_ cost m adj := g1
    have hinf : inf = 1 + wt (wg cost) (Finset.range m) := g2
    have hinf0 : 0 < inf := by
      have := wt_nonneg (c := wg cost) hG.hc (Finset.Subset.refl _); omega
    have hfull : full = ((2 ^ K : Nat) : Int) := by
      show shl 1 (kk - 1) = _
      rw [show kk - 1 = (K : Int) by omega]; simp [shl]
    have ht' : ∀ i < K + 1, vx term i < n := fun i hi => by
      have := ht i (by omega)
      show (term[i]!).toNat < n
      omega
    obtain ⟨q1, q2, q3⟩ := hI2
    dsimp only at q1 q2 q3
    have hcur : cur = 1 + (pref.length : Int) := by simpa using range_cursor hr
    have hlr := congrArg List.length hr
    simp only [range_length, List.length_append, List.length_cons] at hlr
    have hS : pref.length + 1 < 2 ^ K := by omega
    obtain ⟨S, hSe⟩ : ∃ S, S = pref.length + 1 := ⟨_, rfl⟩
    rw [← hSe] at hS q1 q2 q3
    have hcS : cur = (S : Int) := by omega
    obtain ⟨v1, v2⟩ := hV
    dsimp only at v1 v2
    obtain ⟨hc2, hv⟩ := Proofs.Cpp.EulerianTrail.range_at hr2
    subst hc2
    have he : cur = shl 1 (pref2.length : Int) := of_decide_eq_true hcond
    have he : cur.toNat = 2 ^ pref2.length := by rw [he, shl_one, Int.toNat_natCast]
    simp only [List.length_append, List.length_singleton]
    have hlt : pref2.length < K := by omega
    have htt := ht pref2.length (by omega)
    have := mid_single hinf0 (ht' _ (by omega)) he v1
    refine ⟨?_, by omega⟩
    have e : d2 = set b2 (vx term pref2.length : Int) 0 := by
      show set b2 (get term _) 0 = _
      rw [get_eq, Int.toNat_natCast]
      congr 1
      exact (Int.toNat_of_nonneg htt.1).symm
    rw [e]; exact this
  case vc5.step.isFalse =>
    rename_i s0 h0' kk hk0 mm t1 adj0 r inf adj full dp0 t2 s1 hI1 zero dp1 pref cur suff hr b s2 hI2 t3 d0 pref2 cur2 suff2 hr2 b2 s3 hV hcond
    have hks : kk = (term.size : Int) := rfl
    have hk0' : ¬ kk = 0 := fun h => hk0 (decide_eq_true h)
    have hKs : term.size = K + 1 := by omega
    have hmm : mm = (m : Int) := by rw [← hG.sz]; rfl
    obtain ⟨g1, g2, g3⟩ := hI1
    have hl0 : (range 0 mm).length = m := by rw [range_length, hmm]; omega
    dsimp only at g1 g2 g3
    rw [hl0] at g1 g2 g3
    have hA : AI n fr to_ cost m adj := g1
    have hinf : inf = 1 + wt (wg cost) (Finset.range m) := g2
    have hinf0 : 0 < inf := by
      have := wt_nonneg (c := wg cost) hG.hc (Finset.Subset.refl _); omega
    have hfull : full = ((2 ^ K : Nat) : Int) := by
      show shl 1 (kk - 1) = _
      rw [show kk - 1 = (K : Int) by omega]; simp [shl]
    have ht' : ∀ i < K + 1, vx term i < n := fun i hi => by
      have := ht i (by omega)
      show (term[i]!).toNat < n
      omega
    obtain ⟨q1, q2, q3⟩ := hI2
    dsimp only at q1 q2 q3
    have hcur : cur = 1 + (pref.length : Int) := by simpa using range_cursor hr
    have hlr := congrArg List.length hr
    simp only [range_length, List.length_append, List.length_cons] at hlr
    have hS : pref.length + 1 < 2 ^ K := by omega
    obtain ⟨S, hSe⟩ : ∃ S, S = pref.length + 1 := ⟨_, rfl⟩
    rw [← hSe] at hS q1 q2 q3
    have hcS : cur = (S : Int) := by omega
    obtain ⟨v1, v2⟩ := hV
    dsimp only at v1 v2
    obtain ⟨hc2, hv⟩ := Proofs.Cpp.EulerianTrail.range_at hr2
    subst hc2
    have he : ¬ cur = shl 1 (pref2.length : Int) := fun h => hcond (decide_eq_true h)
    have he : cur.toNat ≠ 2 ^ pref2.length := by
      intro h
      refine he ?_
      have : cur = ((2 ^ pref2.length : Nat) : Int) := by omega
      rw [this]; simp [shl]
    simp only [List.length_append, List.length_singleton]
    exact ⟨mid_other he v1, by omega⟩
  case vc6.step.pre =>
    rename_i s0 h0' kk hk0 mm t1 adj0 r inf adj full dp0 t2 s1 hI1 zero dp1 pref cur suff hr b s2 hI2 t3 d0
    have hks : kk = (term.size : Int) := rfl
    have hk0' : ¬ kk = 0 := fun h => hk0 (decide_eq_true h)
    have hKs : term.size = K + 1 := by omega
    have hmm : mm = (m : Int) := by rw [← hG.sz]; rfl
    obtain ⟨g1, g2, g3⟩ := hI1
    have hl0 : (range 0 mm).length = m := by rw [range_length, hmm]; omega
    dsimp only at g1 g2 g3
    rw [hl0] at g1 g2 g3
    have hA : AI n fr to_ cost m adj := g1
    have hinf : inf = 1 + wt (wg cost) (Finset.range m) := g2
    have hinf0 : 0 < inf := by
      have := wt_nonneg (c := wg cost) hG.hc (Finset.Subset.refl _); omega
    have hfull : full = ((2 ^ K : Nat) : Int) := by
      show shl 1 (kk - 1) = _
      rw [show kk - 1 = (K : Int) by omega]; simp [shl]
    have ht' : ∀ i < K + 1, vx term i < n := fun i hi => by
      have := ht i (by omega)
      show (term[i]!).toNat < n
      omega
    obtain ⟨q1, q2, q3⟩ := hI2
    dsimp only at q1 q2 q3
    have hcur : cur = 1 + (pref.length : Int) := by simpa using range_cursor hr
    have hlr := congrArg List.length hr
    simp only [range_length, List.length_append, List.length_cons] at hlr
    have hS : pref.length + 1 < 2 ^ K := by omega
    obtain ⟨S, hSe⟩ : ∃ S, S = pref.length + 1 := ⟨_, rfl⟩
    rw [← hSe] at hS q1 q2 q3
    have hcS : cur = (S : Int) := by omega
    refine ⟨mid_init hinf0, ?_⟩
    simp only [List.length_nil]
    show s2 + 1 + ((n : Nat) : Int).toNat = _
    omega
  case vc8.step.isTrue =>
    rename_i s0 h0' kk hk0 mm t1 adj0 r inf adj full dp0 t2 s1 hI1 zero dp1 pref cur suff hr b s2 hI2 t3 d0 r3 u0 s3 hI3 bw dw uw s4 hW hcond
    have hks : kk = (term.size : Int) := rfl
    have hk0' : ¬ kk = 0 := fun h => hk0 (decide_eq_true h)
    have hKs : term.size = K + 1 := by omega
    have hmm : mm = (m : Int) := by rw [← hG.sz]; rfl
    obtain ⟨g1, g2, g3⟩ := hI1
    have hl0 : (range 0 mm).length = m := by rw [range_length, hmm]; omega
    dsimp only at g1 g2 g3
    rw [hl0] at g1 g2 g3
    have hA : AI n fr to_ cost m adj := g1
    have hinf : inf = 1 + wt (wg cost) (Finset.range m) := g2
    have hinf0 : 0 < inf := by
      have := wt_nonneg (c := wg cost) hG.hc (Finset.Subset.refl _); omega
    have hfull : full = ((2 ^ K : Nat) : Int) := by
      show shl 1 (kk - 1) = _
      rw [show kk - 1 = (K : Int) by omega]; simp [shl]
    have ht' : ∀ i < K + 1, vx term i < n := fun i hi => by
      have := ht i (by omega)
      show (term[i]!).toNat < n
      omega
    obtain ⟨q1, q2, q3⟩ := hI2
    dsimp only at q1 q2 q3
    have hcur : cur = 1 + (pref.length : Int) := by simpa using range_cursor hr
    have hlr := congrArg List.length hr
    simp only [range_length, List.length_append, List.length_cons] at hlr
    have hS : pref.length + 1 < 2 ^ K := by omega
    obtain ⟨S, hSe⟩ : ∃ S, S = pref.length + 1 := ⟨_, rfl⟩
    rw [← hSe] at hS q1 q2 q3
    have hcS : cur = (S : Int) := by omega
    have hl1 : (range 0 (kk - 1)).length = K := by rw [range_length]; omega
    obtain ⟨p1, p2⟩ := hI3
    dsimp only at p1 p2
    rw [hl1] at p1 p2
    rw [show cur.toNat = S by omega] at p1
    obtain ⟨w1, w2, w3, w4, w5⟩ := hW
    have w1 : 0 ≤ uw := w1
    have w2 : uw.toNat &&& cur.toNat = uw.toNat := w2
    have w3 : uw.toNat < cur.toNat := w3
    have w4 : Mid n m K fr to_ cost inf (vx term) b cur.toNat dw (fun Y _ => uw.toNat < Y) := w4
    have w5 : s4 + (rnk cur.toNat uw.toNat + 1) * (n + 1) ≤ s3 + cnt cur.toNat * (n + 1) := w5
    rw [show cur.toNat = S by omega] at w2 w3 w4 w5
    have hlt : ¬ uw ≥ cur - uw := fun h => by simp [h] at hcond
    show Seed n m K fr to_ cost inf (vx term) b cur.toNat dw ∧ s4 + 1 ≤ s3 + cnt cur.toNat * (n + 1)
    rw [show cur.toNat = S by omega]
    refine ⟨mid_seed w4 (fun Y hY h0 hs hge v hv => ?_), ?_⟩
    · have := sub_le hY; omega
    · rw [Nat.add_mul] at w5; omega
  case vc9.step.isTrue =>
    rename_i s0 h0' kk hk0 mm t1 adj0 r inf adj full dp0 t2 s1 hI1 zero dp1 pref cur suff hr b s2 hI2 t3 d0 r3 u0 s3 hI3 bw dw uw s4 hW hcond pref2 cur2 suff2 hr2 b2 s5 hV c hc d2
    have hks : kk = (term.size : Int) := rfl
    have hk0' : ¬ kk = 0 := fun h => hk0 (decide_eq_true h)
    have hKs : term.size = K + 1 := by omega
    have hmm : mm = (m : Int) := by rw [← hG.sz]; rfl
    obtain ⟨g1, g2, g3⟩ := hI1
    have hl0 : (range 0 mm).length = m := by rw [range_length, hmm]; omega
    dsimp only at g1 g2 g3
    rw [hl0] at g1 g2 g3
    have hA : AI n fr to_ cost m adj := g1
    have hinf : inf = 1 + wt (wg cost) (Finset.range m) := g2
    have hinf0 : 0 < inf := by
      have := wt_nonneg (c := wg cost) hG.hc (Finset.Subset.refl _); omega
    have hfull : full = ((2 ^ K : Nat) : Int) := by
      show shl 1 (kk - 1) = _
      rw [show kk - 1 = (K : Int) by omega]; simp [shl]
    have ht' : ∀ i < K + 1, vx term i < n := fun i hi => by
      have := ht i (by omega)
      show (term[i]!).toNat < n
      omega
    obtain ⟨q1, q2, q3⟩ := hI2
    dsimp only at q1 q2 q3
    have hcur : cur = 1 + (pref.length : Int) := by simpa using range_cursor hr
    have hlr := congrArg List.length hr
    simp only [range_length, List.length_append, List.length_cons] at hlr
    have hS : pref.length + 1 < 2 ^ K := by omega
    obtain ⟨S, hSe⟩ : ∃ S, S = pref.length + 1 := ⟨_, rfl⟩
    rw [← hSe] at hS q1 q2 q3
    have hcS : cur = (S : Int) := by omega
    have hl1 : (range 0 (kk - 1)).length = K := by rw [range_length]; omega
    obtain ⟨p1, p2⟩ := hI3
    dsimp only at p1 p2
    rw [hl1] at p1 p2
    rw [show cur.toNat = S by omega] at p1
    obtain ⟨w1, w2, w3, w4, w5⟩ := hW
    have w1 : 0 ≤ uw := w1
    have w2 : uw.toNat &&& cur.toNat = uw.toNat := w2
    have w3 : uw.toNat < cur.toNat := w3
    have w4 : Mid n m K fr to_ cost inf (vx term) b cur.toNat dw (fun Y _ => uw.toNat < Y) := w4
    have w5 : s4 + (rnk cur.toNat uw.toNat + 1) * (n + 1) ≤ s3 + cnt cur.toNat * (n + 1) := w5
    rw [show cur.toNat = S by omega] at w2 w3 w4 w5
    have hge : uw ≥ cur - uw := by
      by_contra h
      exact hcond (by simp [h])
    obtain ⟨v1, v2⟩ := hV
    dsimp only at v1 v2
    obtain ⟨hc2, hv⟩ := Proofs.Cpp.EulerianTrail.range_at hr2
    rw [Int.toNat_natCast] at hv
    subst hc2
    rw [show cur.toNat = S by omega] at v1
    have hst := mid_step hG hinf0 hv v1 w2 (by omega) (by omega) (fun Y hY => (q2 Y hY).snd)
    have hcc : c = (b[uw.toNat]!)[pref2.length]! + (b[S - uw.toNat]!)[pref2.length]! := by
      show get (get b uw) _ + get (get b (cur - uw)) _ = _
      rw [get_eq, get_eq, get_eq, get_eq, Int.toNat_natCast, show (cur - uw).toNat = S - uw.toNat by omega]
    rw [← hcc] at hst
    simp only [List.length_append, List.length_singleton]
    rw [show cur.toNat = S by omega]
    have hc : c < b2[pref2.length]! := of_decide_eq_true hc
    rw [if_pos hc] at hst
    exact ⟨hst.weaken (fun Y _ _ _ v _ h => by omega), by omega⟩
  case vc10.step.isFalse =>
    rename_i s0 h0' kk hk0 mm t1 adj0 r inf adj full dp0 t2 s1 hI1 zero dp1 pref cur suff hr b s2 hI2 t3 d0 r3 u0 s3 hI3 bw dw uw s4 hW hcond pref2 cur2 suff2 hr2 b2 s5 hV c hc
    have hks : kk = (term.size : Int) := rfl
    have hk0' : ¬ kk = 0 := fun h => hk0 (decide_eq_true h)
    have hKs : term.size = K + 1 := by omega
    have hmm : mm = (m : Int) := by rw [← hG.sz]; rfl
    obtain ⟨g1, g2, g3⟩ := hI1
    have hl0 : (range 0 mm).length = m := by rw [range_length, hmm]; omega
    dsimp only at g1 g2 g3
    rw [hl0] at g1 g2 g3
    have hA : AI n fr to_ cost m adj := g1
    have hinf : inf = 1 + wt (wg cost) (Finset.range m) := g2
    have hinf0 : 0 < inf := by
      have := wt_nonneg (c := wg cost) hG.hc (Finset.Subset.refl _); omega
    have hfull : full = ((2 ^ K : Nat) : Int) := by
      show shl 1 (kk - 1) = _
      rw [show kk - 1 = (K : Int) by omega]; simp [shl]
    have ht' : ∀ i < K + 1, vx term i < n := fun i hi => by
      have := ht i (by omega)
      show (term[i]!).toNat < n
      omega
    obtain ⟨q1, q2, q3⟩ := hI2
    dsimp only at q1 q2 q3
    have hcur : cur = 1 + (pref.length : Int) := by simpa using range_cursor hr
    have hlr := congrArg List.length hr
    simp only [range_length, List.length_append, List.length_cons] at hlr
    have hS : pref.length + 1 < 2 ^ K := by omega
    obtain ⟨S, hSe⟩ : ∃ S, S = pref.length + 1 := ⟨_, rfl⟩
    rw [← hSe] at hS q1 q2 q3
    have hcS : cur = (S : Int) := by omega
    have hl1 : (range 0 (kk - 1)).length = K := by rw [range_length]; omega
    obtain ⟨p1, p2⟩ := hI3
    dsimp only at p1 p2
    rw [hl1] at p1 p2
    rw [show cur.toNat = S by omega] at p1
    obtain ⟨w1, w2, w3, w4, w5⟩ := hW
    have w1 : 0 ≤ uw := w1
    have w2 : uw.toNat &&& cur.toNat = uw.toNat := w2
    have w3 : uw.toNat < cur.toNat := w3
    have w4 : Mid n m K fr to_ cost inf (vx term) b cur.toNat dw (fun Y _ => uw.toNat < Y) := w4
    have w5 : s4 + (rnk cur.toNat uw.toNat + 1) * (n + 1) ≤ s3 + cnt cur.toNat * (n + 1) := w5
    rw [show cur.toNat = S by omega] at w2 w3 w4 w5
    have hge : uw ≥ cur - uw := by
      by_contra h
      exact hcond (by simp [h])
    obtain ⟨v1, v2⟩ := hV
    dsimp only at v1 v2
    obtain ⟨hc2, hv⟩ := Proofs.Cpp.EulerianTrail.range_at hr2
    rw [Int.toNat_natCast] at hv
    subst hc2
    rw [show cur.toNat = S by omega] at v1
    have hst := mid_step hG hinf0 hv v1 w2 (by omega) (by omega) (fun Y hY => (q2 Y hY).snd)
    have hcc : c = (b[uw.toNat]!)[pref2.length]! + (b[S - uw.toNat]!)[pref2.length]! := by
      show get (get b uw) _ + get (get b (cur - uw)) _ = _
      rw [get_eq, get_eq, get_eq, get_eq, Int.toNat_natCast, show (cur - uw).toNat = S - uw.toNat by omega]
    rw [← hcc] at hst
    simp only [List.length_append, List.length_singleton]
    rw [show cur.toNat = S by omega]
    have hc : ¬ c < b2[pref2.length]! := fun h => hc (decide_eq_true h)
    rw [if_neg hc] at hst
    exact ⟨hst.weaken (fun Y _ _ _ v _ h => by omega), by omega⟩
  case vc11.step.isFalse.pre =>
    rename_i s0 h0' kk hk0 mm t1 adj0 r inf adj full dp0 t2 s1 hI1 zero dp1 pref cur suff hr b s2 hI2 t3 d0 r3 u0 s3 hI3 bw dw uw s4 hW hcond
    have hks : kk = (term.size : Int) := rfl
    have hk0' : ¬ kk = 0 := fun h => hk0 (decide_eq_true h)
    have hKs : term.size = K + 1 := by omega
    have hmm : mm = (m : Int) := by rw [← hG.sz]; rfl
    obtain ⟨g1, g2, g3⟩ := hI1
    have hl0 : (range 0 mm).length = m := by rw [range_length, hmm]; omega
    dsimp only at g1 g2 g3
    rw [hl0] at g1 g2 g3
    have hA : AI n fr to_ cost m adj := g1
    have hinf : inf = 1 + wt (wg cost) (Finset.range m) := g2
    have hinf0 : 0 < inf := by
      have := wt_nonneg (c := wg cost) hG.hc (Finset.Subset.refl _); omega
    have hfull : full = ((2 ^ K : Nat) : Int) := by
      show shl 1 (kk - 1) = _
      rw [show kk - 1 = (K : Int) by omega]; simp [shl]
    have ht' : ∀ i < K + 1, vx term i < n := fun i hi => by
      have := ht i (by omega)
      show (term[i]!).toNat < n
      omega
    obtain ⟨q1, q2, q3⟩ := hI2
    dsimp only at q1 q2 q3
    have hcur : cur = 1 + (pref.length : Int) := by simpa using range_cursor hr
    have hlr := congrArg List.length hr
    simp only [range_length, List.length_append, List.length_cons] at hlr
    have hS : pref.length + 1 < 2 ^ K := by omega
    obtain ⟨S, hSe⟩ : ∃ S, S = pref.length + 1 := ⟨_, rfl⟩
    rw [← hSe] at hS q1 q2 q3
    have hcS : cur = (S : Int) := by omega
    have hl1 : (range 0 (kk - 1)).length = K := by rw [range_length]; omega
    obtain ⟨p1, p2⟩ := hI3
    dsimp only at p1 p2
    rw [hl1] at p1 p2
    rw [show cur.toNat = S by omega] at p1
    obtain ⟨w1, w2, w3, w4, w5⟩ := hW
    have w1 : 0 ≤ uw := w1
    have w2 : uw.toNat &&& cur.toNat = uw.toNat := w2
    have w3 : uw.toNat < cur.toNat := w3
    have w4 : Mid n m K fr to_ cost inf (vx term) b cur.toNat dw (fun Y _ => uw.toNat < Y) := w4
    have w5 : s4 + (rnk cur.toNat uw.toNat + 1) * (n + 1) ≤ s3 + cnt cur.toNat * (n + 1) := w5
    rw [show cur.toNat = S by omega] at w2 w3 w4 w5
    have hge : uw ≥ cur - uw := by
      by_contra h
      exact hcond (by simp [h])
    rw [show cur.toNat = S by omega]
    exact ⟨w4.weaken (fun Y _ _ _ v _ h => by simp at h; exact h), by simp⟩
  case vc12.step.isFalse.post.success =>
    rename_i s0 h0' kk hk0 mm t1 adj0 r inf adj full dp0 t2 s1 hI1 zero dp1 pref cur suff hr b s2 hI2 t3 d0 r3 u0 s3 hI3 bw dw uw s4 hW hcond r5 u2 s5 hV
    have hks : kk = (term.size : Int) := rfl
    have hk0' : ¬ kk = 0 := fun h => hk0 (decide_eq_true h)
    have hKs : term.size = K + 1 := by omega
    have hmm : mm = (m : Int) := by rw [← hG.sz]; rfl
    obtain ⟨g1, g2, g3⟩ := hI1
    have hl0 : (range 0 mm).length = m := by rw [range_length, hmm]; omega
    dsimp only at g1 g2 g3
    rw [hl0] at g1 g2 g3
    have hA : AI n fr to_ cost m adj := g1
    have hinf : inf = 1 + wt (wg cost) (Finset.range m) := g2
    have hinf0 : 0 < inf := by
      have := wt_nonneg (c := wg cost) hG.hc (Finset.Subset.refl _); omega
    have hfull : full = ((2 ^ K : Nat) : Int) := by
      show shl 1 (kk - 1) = _
      rw [show kk - 1 = (K : Int) by omega]; simp [shl]
    have ht' : ∀ i < K + 1, vx term i < n := fun i hi => by
      have := ht i (by omega)
      show (term[i]!).toNat < n
      omega
    obtain ⟨q1, q2, q3⟩ := hI2
    dsimp only at q1 q2 q3
    have hcur : cur = 1 + (pref.length : Int) := by simpa using range_cursor hr
    have hlr := congrArg List.length hr
    simp only [range_length, List.length_append, List.length_cons] at hlr
    have hS : pref.length + 1 < 2 ^ K := by omega
    obtain ⟨S, hSe⟩ : ∃ S, S = pref.length + 1 := ⟨_, rfl⟩
    rw [← hSe] at hS q1 q2 q3
    have hcS : cur = (S : Int) := by omega
    have hl1 : (range 0 (kk - 1)).length = K := by rw [range_length]; omega
    obtain ⟨p1, p2⟩ := hI3
    dsimp only at p1 p2
    rw [hl1] at p1 p2
    rw [show cur.toNat = S by omega] at p1
    obtain ⟨w1, w2, w3, w4, w5⟩ := hW
    have w1 : 0 ≤ uw := w1
    have w2 : uw.toNat &&& cur.toNat = uw.toNat := w2
    have w3 : uw.toNat < cur.toNat := w3
    have w4 : Mid n m K fr to_ cost inf (vx term) b cur.toNat dw (fun Y _ => uw.toNat < Y) := w4
    have w5 : s4 + (rnk cur.toNat uw.toNat + 1) * (n + 1) ≤ s3 + cnt cur.toNat * (n + 1) := w5
    rw [show cur.toNat = S by omega] at w2 w3 w4 w5
    have hge : uw ≥ cur - uw := by
      by_contra h
      exact hcond (by simp [h])
    obtain ⟨v1, v2⟩ := hV
    have hl2 : (range 0 (n : Int)).length = n := by rw [range_length]; omega
    dsimp only at v1 v2
    rw [hl2] at v1 v2
    rw [show cur.toNat = S by omega] at v1
    have hu0 : 0 < uw.toNat := by omega
    have hu2 : u2 = (((uw.toNat - 1) &&& S : Nat) : Int) := by
      show land (uw - 1) cur = _
      rw [hcS, show uw - 1 = ((uw.toNat - 1 : Nat) : Int) by omega]
      rfl
    have hle : (uw.toNat - 1) &&& S ≤ uw.toNat - 1 := Nat.and_le_left
    have hrk := rnk_pred S uw.toNat w2 hu0
    show (0 ≤ u2 ∧ u2.toNat &&& cur.toNat = u2.toNat ∧ u2.toNat < cur.toNat ∧
      Mid n m K fr to_ cost inf (vx term) b cur.toNat r5 (fun Y _ => u2.toNat < Y) ∧
      s5 + (rnk cur.toNat u2.toNat + 1) * (n + 1) ≤ s3 + cnt cur.toNat * (n + 1)) ∧ u2.toNat < uw.toNat
    rw [show cur.toNat = S by omega, show u2.toNat = (uw.toNat - 1) &&& S by omega]
    refine ⟨⟨by omega, sub_pred _ _, by omega, v1.weaken (fun Y hY h0 hs v hv h => ?_), ?_⟩, by omega⟩
    · by_cases c : uw.toNat < Y
      · exact Or.inl c
      · refine Or.inr ⟨?_, hv⟩
        by_contra hne
        have := le_pred S uw.toNat Y w2 hY (by omega)
        omega
    · rw [hrk]
      rw [Nat.add_mul, Nat.one_mul] at w5
      omega
  case vc14.step.post.success.pre =>
    rename_i s0 h0' kk hk0 mm t1 adj0 r inf adj full dp0 t2 s1 hI1 zero dp1 pref cur suff hr b s2 hI2 t3 d0 r3 u0 s3 hI3
    have hks : kk = (term.size : Int) := rfl
    have hk0' : ¬ kk = 0 := fun h => hk0 (decide_eq_true h)
    have hKs : term.size = K + 1 := by omega
    have hmm : mm = (m : Int) := by rw [← hG.sz]; rfl
    obtain ⟨g1, g2, g3⟩ := hI1
    have hl0 : (range 0 mm).length = m := by rw [range_length, hmm]; omega
    dsimp only at g1 g2 g3
    rw [hl0] at g1 g2 g3
    have hA : AI n fr to_ cost m adj := g1
    have hinf : inf = 1 + wt (wg cost) (Finset.range m) := g2
    have hinf0 : 0 < inf := by
      have := wt_nonneg (c := wg cost) hG.hc (Finset.Subset.refl _); omega
    have hfull : full = ((2 ^ K : Nat) : Int) := by
      show shl 1 (kk - 1) = _
      rw [show kk - 1 = (K : Int) by omega]; simp [shl]
    have ht' : ∀ i < K + 1, vx term i < n := fun i hi => by
      have := ht i (by omega)
      show (term[i]!).toNat < n
      omega
    obtain ⟨q1, q2, q3⟩ := hI2
    dsimp only at q1 q2 q3
    have hcur : cur = 1 + (pref.length : Int) := by simpa using range_cursor hr
    have hlr := congrArg List.length hr
    simp only [range_length, List.length_append, List.length_cons] at hlr
    have hS : pref.length + 1 < 2 ^ K := by omega
    obtain ⟨S, hSe⟩ : ∃ S, S = pref.length + 1 := ⟨_, rfl⟩
    rw [← hSe] at hS q1 q2 q3
    have hcS : cur = (S : Int) := by omega
    have hl1 : (range 0 (kk - 1)).length = K := by rw [range_length]; omega
    obtain ⟨p1, p2⟩ := hI3
    dsimp only at p1 p2
    rw [hl1] at p1 p2
    rw [show cur.toNat = S by omega] at p1
    have hu2 : u0 = (((S - 1) &&& S : Nat) : Int) := by
      show land (cur - 1) cur = _
      rw [hcS, show (S : Int) - 1 = ((S - 1 : Nat) : Int) by omega]
      rfl
    have hle : (S - 1) &&& S ≤ S - 1 := Nat.and_le_left
    show (0 ≤ u0 ∧ u0.toNat &&& cur.toNat = u0.toNat ∧ u0.toNat < cur.toNat ∧
      Mid n m K fr to_ cost inf (vx term) b cur.toNat r3 (fun Y _ => u0.toNat < Y) ∧
      s3 + (rnk cur.toNat u0.toNat + 1) * (n + 1) ≤ s3 + cnt cur.toNat * (n + 1)) ∧ u0.toNat < fuel
    rw [show cur.toNat = S by omega, show u0.toNat = (S - 1) &&& S by omega]
    have hp30 : 2 ^ K ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) (by omega)
    refine ⟨⟨by omega, sub_pred _ _, by omega, p1.weaken (fun Y hY h0 hs v hv h => ?_), ?_⟩, by simp only [fuel]; omega⟩
    · have h1 := sub_le hY
      have := le_pred S S Y (Nat.and_self S) hY (by omega)
      omega
    · have := rnk_lt S ((S - 1) &&& S)
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
  case vc15.hA =>
    rename_i s0 h0' kk hk0 mm t1 adj0 r inf adj full dp0 t2 s1 hI1 zero dp1 pref cur suff hr b s2 hI2 t3 d0 r3 u0 s3 hI3 r4 d4 s4 hI4
    have hks : kk = (term.size : Int) := rfl
    have hk0' : ¬ kk = 0 := fun h => hk0 (decide_eq_true h)
    have hKs : term.size = K + 1 := by omega
    have hmm : mm = (m : Int) := by rw [← hG.sz]; rfl
    obtain ⟨g1, g2, g3⟩ := hI1
    have hl0 : (range 0 mm).length = m := by rw [range_length, hmm]; omega
    dsimp only at g1 g2 g3
    rw [hl0] at g1 g2 g3
    have hA : AI n fr to_ cost m adj := g1
    have hinf : inf = 1 + wt (wg cost) (Finset.range m) := g2
    have hinf0 : 0 < inf := by
      have := wt_nonneg (c := wg cost) hG.hc (Finset.Subset.refl _); omega
    have hfull : full = ((2 ^ K : Nat) : Int) := by
      show shl 1 (kk - 1) = _
      rw [show kk - 1 = (K : Int) by omega]; simp [shl]
    have ht' : ∀ i < K + 1, vx term i < n := fun i hi => by
      have := ht i (by omega)
      show (term[i]!).toNat < n
      omega
    exact hA
  case vc16.h1 =>
    rename_i s0 h0' kk hk0 mm t1 adj0 r inf adj full dp0 t2 s1 hI1 zero dp1 pref cur suff hr b s2 hI2 t3 d0 r3 u0 s3 hI3 r4 d4 s4 hI4
    exact hI4.1.sz
  case vc17.h2 =>
    rename_i s0 h0' kk hk0 mm t1 adj0 r inf adj full dp0 t2 s1 hI1 zero dp1 pref cur suff hr b s2 hI2 t3 d0 r3 u0 s3 hI3 r4 d4 s4 hI4
    exact hI4.1.le
  case vc18.step.post.success.post.success.post.success =>
    rename_i s0 h0' kk hk0 mm t1 adj0 r inf adj full dp0 t2 s1 hI1 zero dp1 pref cur suff hr b s2 hI2 t3 d0 r3 u0 s3 hI3 r4 d4 s4 hI4 r5 s5 hR dp5
    have hks : kk = (term.size : Int) := rfl
    have hk0' : ¬ kk = 0 := fun h => hk0 (decide_eq_true h)
    have hKs : term.size = K + 1 := by omega
    have hmm : mm = (m : Int) := by rw [← hG.sz]; rfl
    obtain ⟨g1, g2, g3⟩ := hI1
    have hl0 : (range 0 mm).length = m := by rw [range_length, hmm]; omega
    dsimp only at g1 g2 g3
    rw [hl0] at g1 g2 g3
    have hA : AI n fr to_ cost m adj := g1
    have hinf : inf = 1 + wt (wg cost) (Finset.range m) := g2
    have hinf0 : 0 < inf := by
      have := wt_nonneg (c := wg cost) hG.hc (Finset.Subset.refl _); omega
    have hfull : full = ((2 ^ K : Nat) : Int) := by
      show shl 1 (kk - 1) = _
      rw [show kk - 1 = (K : Int) by omega]; simp [shl]
    have ht' : ∀ i < K + 1, vx term i < n := fun i hi => by
      have := ht i (by omega)
      show (term[i]!).toNat < n
      omega
    obtain ⟨q1, q2, q3⟩ := hI2
    dsimp only at q1 q2 q3
    have hcur : cur = 1 + (pref.length : Int) := by simpa using range_cursor hr
    have hlr := congrArg List.length hr
    simp only [range_length, List.length_append, List.length_cons] at hlr
    have hS : pref.length + 1 < 2 ^ K := by omega
    obtain ⟨S, hSe⟩ : ∃ S, S = pref.length + 1 := ⟨_, rfl⟩
    rw [← hSe] at hS q1 q2 q3
    have hcS : cur = (S : Int) := by omega
    have hl1 : (range 0 (kk - 1)).length = K := by rw [range_length]; omega
    obtain ⟨p1, p2⟩ := hI3
    dsimp only at p1 p2
    rw [hl1] at p1 p2
    rw [show cur.toNat = S by omega] at p1
    obtain ⟨y1, y2⟩ := hI4
    rw [show cur.toNat = S by omega] at y1 y2
    obtain ⟨z1, z2⟩ := hR
    rw [hA.arc, ← hD] at z2
    simp only [List.length_append, List.length_singleton]
    rw [← hSe]
    have y1 : Seed n m K fr to_ cost inf (vx term) b S d4 := y1
    refine ⟨by simp +zetaDelta [q1], fun s hs' => ?_, ?_⟩
    · by_cases c : s < S
      · exact row_push (by omega) (q2 s c) _
      · obtain rfl : s = S := by omega
        exact row_new hG hA (fun i hi => ht' i (by omega)) q1.symm (by omega) y1 z1
    · rw [Finset.sum_range_succ, Nat.add_mul (∑ x ∈ Finset.range S, cnt x)]
      have : S * (n + K + 4 + D) = pref.length * (n + K + 4 + D) + (n + K + 4 + D) := by rw [hSe, Nat.add_mul, Nat.one_mul]
      omega
  case vc20.isFalse.post.success.pre =>
    rename_i s0 h0' kk hk0 mm t1 adj0 r inf adj full dp0 t2 s1 hI1 zero dp1
    have hks : kk = (term.size : Int) := rfl
    have hk0' : ¬ kk = 0 := fun h => hk0 (decide_eq_true h)
    have hKs : term.size = K + 1 := by omega
    have hmm : mm = (m : Int) := by rw [← hG.sz]; rfl
    obtain ⟨g1, g2, g3⟩ := hI1
    have hl0 : (range 0 mm).length = m := by rw [range_length, hmm]; omega
    dsimp only at g1 g2 g3
    rw [hl0] at g1 g2 g3
    have hA : AI n fr to_ cost m adj := g1
    have hinf : inf = 1 + wt (wg cost) (Finset.range m) := g2
    have hinf0 : 0 < inf := by
      have := wt_nonneg (c := wg cost) hG.hc (Finset.Subset.refl _); omega
    have hfull : full = ((2 ^ K : Nat) : Int) := by
      show shl 1 (kk - 1) = _
      rw [show kk - 1 = (K : Int) by omega]; simp [shl]
    have ht' : ∀ i < K + 1, vx term i < n := fun i hi => by
      have := ht i (by omega)
      show (term[i]!).toNat < n
      omega
    refine ⟨by simp +zetaDelta, fun s hs' => ?_, ?_⟩
    · obtain rfl : s = 0 := by simpa using hs'
      exact row_zero hG hinf0 _ (by simp +zetaDelta [replicate]) (fun v hv => by simp +zetaDelta [replicate, hv])
    · show s1 + ((n : Nat) : Int).toNat + 1 ≤ _
      simp
  case vc21.isFalse.post.success.post.success.isTrue =>
    rename_i s0 h0' kk hk0 mm t1 adj0 r inf adj full dp0 t2 s1 hI1 zero dp1 r2 rs hcond s2 hI2
    have hks : kk = (term.size : Int) := rfl
    have hk0' : ¬ kk = 0 := fun h => hk0 (decide_eq_true h)
    have hKs : term.size = K + 1 := by omega
    have hmm : mm = (m : Int) := by rw [← hG.sz]; rfl
    obtain ⟨g1, g2, g3⟩ := hI1
    have hl0 : (range 0 mm).length = m := by rw [range_length, hmm]; omega
    dsimp only at g1 g2 g3
    rw [hl0] at g1 g2 g3
    have hA : AI n fr to_ cost m adj := g1
    have hinf : inf = 1 + wt (wg cost) (Finset.range m) := g2
    have hinf0 : 0 < inf := by
      have := wt_nonneg (c := wg cost) hG.hc (Finset.Subset.refl _); omega
    have hfull : full = ((2 ^ K : Nat) : Int) := by
      show shl 1 (kk - 1) = _
      rw [show kk - 1 = (K : Int) by omega]; simp [shl]
    have ht' : ∀ i < K + 1, vx term i < n := fun i hi => by
      have := ht i (by omega)
      show (term[i]!).toNat < n
      omega
    obtain ⟨q1, q2, q3⟩ := hI2
    have hp : 0 < 2 ^ K := Nat.two_pow_pos K
    have hl1 : (range 1 full).length = 2 ^ K - 1 := by rw [range_length]; omega
    dsimp only at q1 q2 q3
    rw [hl1, show 2 ^ K - 1 + 1 = 2 ^ K by omega] at q1 q2 q3
    rw [sum_cnt] at q3
    have hop := result hG ht' hinf q2
    rw [← hKs] at hop
    have hrs : rs = (r2[2 ^ K - 1]!)[vx term K]! := by
      show get (get r2 (full - 1)) (get term (kk - 1)) = _
      rw [get_eq, get_eq, get_eq, show (full - 1).toNat = 2 ^ K - 1 by omega, show (kk - 1).toNat = K by omega]
    rw [← hrs] at hop
    have hcost : s2 ≤ t0 + 3 + 2 * n + 3 * m + 3 ^ K * (n + 1) + 2 ^ K * (term.size + n + 4 + D) := by
      have e1 : (2 ^ K - 1) * (n + K + 4 + D) ≤ 2 ^ K * (term.size + n + 4 + D) := Nat.mul_le_mul (by omega) (by omega)
      omega
    have hlt : rs < inf := of_decide_eq_true hcond
    rw [if_pos hlt] at hop
    exact ⟨hop, hcost⟩
  case vc22.isFalse.post.success.post.success.isFalse =>
    rename_i s0 h0' kk hk0 mm t1 adj0 r inf adj full dp0 t2 s1 hI1 zero dp1 r2 rs hcond s2 hI2
    have hks : kk = (term.size : Int) := rfl
    have hk0' : ¬ kk = 0 := fun h => hk0 (decide_eq_true h)
    have hKs : term.size = K + 1 := by omega
    have hmm : mm = (m : Int) := by rw [← hG.sz]; rfl
    obtain ⟨g1, g2, g3⟩ := hI1
    have hl0 : (range 0 mm).length = m := by rw [range_length, hmm]; omega
    dsimp only at g1 g2 g3
    rw [hl0] at g1 g2 g3
    have hA : AI n fr to_ cost m adj := g1
    have hinf : inf = 1 + wt (wg cost) (Finset.range m) := g2
    have hinf0 : 0 < inf := by
      have := wt_nonneg (c := wg cost) hG.hc (Finset.Subset.refl _); omega
    have hfull : full = ((2 ^ K : Nat) : Int) := by
      show shl 1 (kk - 1) = _
      rw [show kk - 1 = (K : Int) by omega]; simp [shl]
    have ht' : ∀ i < K + 1, vx term i < n := fun i hi => by
      have := ht i (by omega)
      show (term[i]!).toNat < n
      omega
    obtain ⟨q1, q2, q3⟩ := hI2
    have hp : 0 < 2 ^ K := Nat.two_pow_pos K
    have hl1 : (range 1 full).length = 2 ^ K - 1 := by rw [range_length]; omega
    dsimp only at q1 q2 q3
    rw [hl1, show 2 ^ K - 1 + 1 = 2 ^ K by omega] at q1 q2 q3
    rw [sum_cnt] at q3
    have hop := result hG ht' hinf q2
    rw [← hKs] at hop
    have hrs : rs = (r2[2 ^ K - 1]!)[vx term K]! := by
      show get (get r2 (full - 1)) (get term (kk - 1)) = _
      rw [get_eq, get_eq, get_eq, show (full - 1).toNat = 2 ^ K - 1 by omega, show (kk - 1).toNat = K by omega]
    rw [← hrs] at hop
    have hcost : s2 ≤ t0 + 3 + 2 * n + 3 * m + 3 ^ K * (n + 1) + 2 ^ K * (term.size + n + 4 + D) := by
      have e1 : (2 ^ K - 1) * (n + K + 4 + D) ≤ 2 ^ K * (term.size + n + 4 + D) := Nat.mul_le_mul (by omega) (by omega)
      omega
    have hlt : ¬ rs < inf := fun h => hcond (decide_eq_true h)
    rw [if_neg hlt] at hop
    exact ⟨hop, hcost⟩
  all_goals simp

end Proofs.Cpp.SteinerTree
