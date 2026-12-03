import Proofs.Cpp.Gen.Scc
import Proofs.Cpp.SccSteps
import Proofs.Cpp.SccCsr
import Proofs.Cpp.SccPot

/-! # `scc` (library/graph/scc.hpp)

Tarjan's algorithm with explicit stacks on the CSR arrays built by `csr_build`. `scc_spec`: for `N` vertices and edges
with both ends in `[0, N)` (`N + m < 2^31`), the result is a list of components given by a numbering `comp`:

* list `g` is the increasing list of the vertices `v` with `comp v = g`; every list is nonempty;
* `comp u = comp w` iff `u` and `w` reach each other along the edges (`SccCsr.Path`);
* every edge `(u, w)` has `comp u ≤ comp w` (topological order);
* at most `3 + 8 m + 23 N` steps.

The invariant of the DFS is `Proofs.Cpp.Scc.Inv` (`Proofs/Cpp/SccInv.lean`) with the steps in
`Proofs/Cpp/SccSteps.lean`; the work is bounded by the potential `pot` (`Proofs/Cpp/SccPot.lean`); the CSR arcs are
the edges by `Proofs/Cpp/SccCsr.lean`. -/

open Std.Do Proofs.Cpp Proofs.Cpp.Gen

namespace Proofs.Cpp.Scc

open Proofs.CsrBuildMath Proofs.Cpp.SccCsr in
/-- The CSR arrays built from the edges: the graph fields of `Inv`, the arcs are the edges, and `head[N] = m`. -/
theorem graph_facts (N : Nat) (edges : Array (Int × Int))
    (hE : ∀ e < edges.size, 0 ≤ (edges[e]!).1 ∧ (edges[e]!).1 < N ∧ 0 ≤ (edges[e]!).2 ∧ (edges[e]!).2 < N)
    (fr to_ head target : Array Int) (hfs : fr.size = edges.size) (hts : to_.size = edges.size)
    (hft : ∀ i < edges.size, fr[i]! = (edges[i]!).1 ∧ to_[i]! = (edges[i]!).2)
    (hhs : head.size = N + 1)
    (hhead : ∀ k ≤ N, head[k]! = (ocnt (CsrBuild.src fr) fr.size k : Int))
    (htarget : ∀ i, i < fr.size → target[ocnt (CsrBuild.src fr) fr.size (fr[i]!).toNat +
      cnt (CsrBuild.src fr) (fr[i]!).toNat i]! = to_[i]!) :
    (∀ u ≤ N, 0 ≤ head[u]!) ∧ (∀ u < N, head[u]! ≤ head[u + 1]!) ∧
    (∀ u < N, ∀ k : Nat, head[u]! ≤ (k : Int) → (k : Int) < head[u + 1]! → 0 ≤ target[k]! ∧ (target[k]!).toNat < N) ∧
    (∀ u < N, ∀ w : Nat, E head target u w ↔ Adj edges u w) ∧
    head[0]! = 0 ∧ head[N]! = edges.size := by
  have hF : ∀ i, i < fr.size → 0 ≤ fr[i]! ∧ fr[i]! < N := fun i hi => by
    have := hft i (by omega); have := hE i (by omega); omega
  have harc := csr_arc_iff N fr to_ head target hF hhead htarget
  refine ⟨fun u hu => by rw [hhead u hu]; omega, fun u hu => ?_, fun u hu k h1 h2 => ?_, fun u hu w => ?_, ?_, ?_⟩
  · rw [hhead u (by omega), hhead (u + 1) (by omega)]
    exact_mod_cast ocnt_mono _ _ (by omega)
  · obtain ⟨i, hi, _, e2⟩ := (harc u hu target[k]!).mp ⟨k, h1, h2, rfl⟩
    have := hft i (by omega); have := hE i (by omega)
    rw [← e2]; omega
  · unfold E Adj
    rw [harc u hu (w : Int)]
    constructor
    · rintro ⟨i, hi, e1, e2⟩
      refine ⟨i, by omega, ?_⟩
      have := hft i (by omega)
      ext <;> simp <;> omega
    · rintro ⟨i, hi, e⟩
      have := hft i hi
      refine ⟨i, by omega, ?_, ?_⟩
      · rw [this.1, e]
      · rw [this.2, e]
  · rw [hhead 0 (by omega)]; simp [ocnt]
  · rw [hhead N (le_refl _), ocnt_total _ N fr.size (fun j hj => by
      have := hF j hj; unfold CsrBuild.src; omega)]
    omega

theorem inv_init (N : Nat) (head target : Array Int) (hhs : head.size = N + 1) (h0 : ∀ u ≤ N, 0 ≤ head[u]!)
    (hm : ∀ u < N, head[u]! ≤ head[u + 1]!)
    (ht : ∀ u < N, ∀ k : Nat, head[u]! ≤ (k : Int) → (k : Int) < head[u + 1]! → 0 ≤ target[k]! ∧ (target[k]!).toNat < N) :
    Inv N head target (Array.replicate N (-1)) (Array.replicate N 0) (Array.replicate N 0) (Array.replicate N 0)
      (List.toArray []) (List.toArray []) 0 0 := by
  have hord : ∀ v < N, (Array.replicate N (-1 : Int))[v]! = -1 := fun v hv => by
    rw [getElem!_pos _ v (by simp; omega)]; simp
  have hnoact : ∀ v < N, ¬ Act N (Array.replicate N (-1 : Int)) v := fun v hv ha => by
    unfold Act at ha; rw [hord v hv] at ha; omega
  refine {
    szo := by simp
    szl := by simp
    szi := by simp
    szt := by simp
    hsz := hhs
    head_nonneg := h0
    head_mono := hm
    tgt := ht
    ord_range := fun v hv => Or.inl (hord v hv)
    now_le := by omega
    vis_range := by simp
    stk_range := by simp
    vis_sorted := by simp [vl]
    vis_mem := fun v hv => by simp [vl]; exact hnoact v hv
    stk_sub := by simp [vl]
    stk_edge := fun k hk => by simp [vl] at hk
    it_gray := fun g hg => by simp [vl] at hg
    it_fin := fun v hv ho => absurd (hord v hv) ho
    scanned := fun v hv ho => absurd (hord v hv) ho
    low_le := fun v hv ha => absurd ha (hnoact v hv)
    low_fin := fun v hv ha => absurd ha (hnoact v hv)
    low_wit := fun v hv ha => absurd ha (hnoact v hv)
    prop := fun u hu ha => absurd ha (hnoact u hu)
    gray_reach := fun g hg => by simp [vl] at hg
    asg_closed := fun u hu ho => by rw [hord u hu] at ho; omega
    asg_ids := fun u hu ho => by rw [hord u hu] at ho; omega
    asg_scc := fun u hu w hw ho => by rw [hord u hu] at ho; omega
    asg_topo := fun u hu y hy ho => by rw [hord u hu] at ho; omega
    asg_used := fun g hg => by omega
    now_cnt := by
      symm; rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro v hv; simp at hv; simp [hord v hv]
    phase_stk := fun hl => by simp [vl] at hl
    phase_empty := fun _ => by simp [vl] }

theorem sum_map_le (l : List Nat) (f g : Nat → Nat) (h : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons]
    have := h x (by simp); have := ih (fun y hy => h y (by simp [hy])); omega

theorem sum_add3 (N : Nat) (f : Nat → Nat) :
    ((List.range N).map (fun v => f v + 3)).sum = ((List.range N).map f).sum + 3 * N := by
  induction N with
  | zero => simp
  | succ N ih => rw [List.range_succ, List.map_append, List.map_append, List.sum_append, List.sum_append, ih]; simp; omega

theorem pot_bound {N : Nat} {head target ord low ids it vis stk : Array Int} {now groups : Nat}
    (h : Inv N head target ord low ids it vis stk now groups) :
    pot N head ord it ≤ (head[N]! - head[0]!).toNat + 3 * N := by
  have : pot N head ord it ≤ ((List.range N).map (fun v => (head[v + 1]! - head[v]!).toNat + 3)).sum := by
    unfold pot
    apply sum_map_le
    intro v hv
    simp at hv
    unfold rem
    split
    · omega
    · rename_i ho
      have hit : head[v]! ≤ it[v]! := by
        by_cases hm : v ∈ vl stk
        · exact (h.it_gray v hm).1
        · rw [h.it_fin v hv ho hm]; exact h.head_mono v hv
      split <;> omega
  have e := sum_add3 N (fun v => (head[v + 1]! - head[v]!).toNat)
  rw [e, sum_tele head h.head_mono] at this
  exact this

theorem graph_facts_head {N : Nat} {head target ord low ids it vis stk : Array Int} {now groups : Nat}
    (h : Inv N head target ord low ids it vis stk now groups) : head[0]! ≤ head[N]! := by
  have hm := h.head_mono
  clear h
  induction N with
  | zero => exact le_refl _
  | succ N ih => exact le_trans (ih (fun u hu => hm u (by omega))) (hm N (by omega))

theorem rem_white {N : Nat} {head ord it : Array Int} {v : Nat} (h : ord[v]! = -1) :
    rem N head ord it v = (head[v + 1]! - head[v]!).toNat + 3 := by unfold rem; rw [if_pos h]

theorem rem_act {N : Nat} {head ord it : Array Int} {v : Nat} (h1 : ord[v]! ≠ -1) (h2 : ord[v]! ≠ N) :
    rem N head ord it v = (head[v + 1]! - it[v]!).toNat + 1 := by unfold rem; rw [if_neg h1, if_neg h2]

theorem rem_asg {N : Nat} {head ord it : Array Int} {v : Nat} (h2 : ord[v]! = N) :
    rem N head ord it v = (head[v + 1]! - it[v]!).toNat := by
  unfold rem; rw [if_neg (by omega), if_pos h2]; simp

/-- The top of a nonempty call stack. -/
theorem top_split (stk : Array Int) (h : 0 < stk.size) (hr : ∀ x ∈ stk.toList, 0 ≤ x) :
    ∃ (s : List Nat) (v : Nat), vl stk = s ++ [v] ∧ back stk = (v : Int) := by
  refine ⟨(vl stk).dropLast, (vl stk).getLast (by rw [← List.length_pos_iff, vl_length]; exact h), ?_, back_eq stk h hr⟩
  exact (List.dropLast_append_getLast _).symm

theorem nodup_len_le' : ∀ (N : Nat) (l : List Nat), l.Nodup → (∀ x ∈ l, x < N) → l.length ≤ N := by
  intro N
  induction N with
  | zero => intro l _ hr; cases l with
    | nil => simp
    | cons x _ => have := hr x (by simp); omega
  | succ N ih =>
    intro l hn hr
    have h1 := ih (l.erase N) (hn.erase N) (fun x hx => by
      have := (hn.mem_erase_iff).mp hx
      have := hr x this.2; omega)
    have h2 := List.length_erase (l := l) (a := N)
    split at h2 <;> omega

theorem nodup_len_le (l : List Nat) (N : Nat) (hn : l.Nodup) (hr : ∀ x ∈ l, x < N) : l.length ≤ N :=
  nodup_len_le' N l hn hr

theorem vis_len_le {N : Nat} {head target ord low ids it vis stk : Array Int} {now groups : Nat}
    (h : Inv N head target ord low ids it vis stk now groups) : vis.size ≤ N := by
  rw [← vl_length]
  exact nodup_len_le _ N (vis_nodup h) (fun x hx => (act_of_vis h hx).1)

theorem take_last (L : List Nat) (j : Nat) (hj : 0 < j) (hjl : j ≤ L.length) (h : L.take j ≠ []) :
    (L.take j).getLast h = L[j - 1] := by
  rw [List.getLast_eq_getElem]; simp [Nat.min_eq_left hjl]

theorem idxOf_get (L : List Nat) (hn : L.Nodup) (i : Nat) (hi : i < L.length) : L.idxOf L[i] = i := by
  have hm : L[i] ∈ L := List.getElem_mem hi
  have h1 := List.idxOf_lt_length_of_mem hm
  have h2 : L[L.idxOf L[i]] = L[i] := List.getElem_idxOf h1
  have hp := List.pairwise_iff_getElem.mp hn
  rcases Nat.lt_trichotomy (L.idxOf L[i]) i with h | h | h
  · exact absurd h2 (hp _ _ h1 hi h)
  · exact h
  · exact absurd h2.symm (hp _ _ hi h1 h)

open Proofs.Cpp.SccCsr in
theorem reach_iff_path (N : Nat) (edges : Array (Int × Int)) (head target : Array Int)
    (hE : ∀ e < edges.size, 0 ≤ (edges[e]!).1 ∧ (edges[e]!).1 < N ∧ 0 ≤ (edges[e]!).2 ∧ (edges[e]!).2 < N)
    (gE : ∀ u < N, ∀ w : Nat, E head target u w ↔ Adj edges u w) {u w : Nat} (hu : u < N) :
    Reach head target u w ↔ Path edges u w := by
  have adj_lt : ∀ a b, Adj edges a b → b < N := fun a b ⟨e, he, h⟩ => by
    have := hE e he; rw [h] at this; simp at this; omega
  constructor
  · intro h
    revert hu
    induction h with
    | refl => intro _; exact Path.refl _
    | @step a b c e _ ih =>
      intro hu; exact Path.step ((gE a hu b).mp e) (ih (adj_lt _ _ ((gE a hu b).mp e)))
  · intro h
    revert hu
    induction h with
    | refl => intro _; exact Reach.refl _
    | @step a b c e _ ih =>
      intro hu; exact Reach.step ((gE a hu b).mpr e) (ih (adj_lt _ _ e))

theorem groups_le {N : Nat} {head target ord low ids it vis stk : Array Int} {now groups : Nat}
    (h : Inv N head target ord low ids it vis stk now groups) : groups ≤ N := by
  classical
  let f : Nat → Nat := fun g => if hg : g < groups then Classical.choose (h.asg_used g hg) else 0
  have hf : ∀ g < groups, f g < N ∧ ord[f g]! = N ∧ ids[f g]! = g := by
    intro g hg
    simp only [f, dif_pos hg]
    exact Classical.choose_spec (h.asg_used g hg)
  have hnd : ((List.range groups).map f).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map]
    refine List.nodup_range.imp_of_mem (fun {a b} ha hb hab e => hab ?_)
    simp at ha hb
    have h1 := (hf a ha).2.2; have h2 := (hf b hb).2.2
    rw [e] at h1; omega
  have := nodup_len_le _ N hnd (fun x hx => by
    simp at hx; obtain ⟨g, hg, rfl⟩ := hx; exact (hf g hg).1)
  simpa using this

theorem set_get_gen {α : Type} [Inhabited α] (v : Array α) (i : Nat) (x : α) (k : Nat) (hi : i < v.size) :
    (set v (i : Int) x)[k]! = if k = i then x else v[k]! := by
  rw [getElemBang_set v i x k (by simpa using hi)]; simp

theorem all_assigned {N : Nat} {head target ord low ids it vis stk : Array Int} {now groups : Nat}
    (h : Inv N head target ord low ids it vis stk now groups) (hs : vl stk = []) (hall : ∀ v < N, ord[v]! ≠ -1) :
    ∀ v < N, ord[v]! = N := by
  intro v hv
  have hvis := h.phase_empty hs
  rcases h.ord_range v hv with h1 | h1 | h1
  · exact absurd h1 (hall v hv)
  · exfalso
    have := (h.vis_mem v hv).mp ⟨h1.1, by have := h.now_le; omega⟩
    rw [hvis] at this; simp at this
  · exact h1

set_option maxHeartbeats 4000000 in
theorem scc_spec (N : Nat) (edges : Array (Int × Int)) (hNm : N + edges.size < 2 ^ 31)
    (hE : ∀ e < edges.size, 0 ≤ (edges[e]!).1 ∧ (edges[e]!).1 < N ∧ 0 ≤ (edges[e]!).2 ∧ (edges[e]!).2 < N)
    (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.scc (N : Int) edges
    ⦃⇓ res c => ⌜∃ comp : Nat → Nat, (∀ v < N, comp v < res.size) ∧
      (∀ g < res.size, res[g]!.toList = ((List.range N).filter (fun v => decide (comp v = g))).map (fun v : Nat => (v : Int))) ∧
      (∀ u < N, ∀ w < N, (comp u = comp w ↔ SccCsr.Path edges u w ∧ SccCsr.Path edges w u)) ∧
      (∀ u w, SccCsr.Adj edges u w → comp u ≤ comp w) ∧
      (∀ g < res.size, ∃ v < N, comp v = g) ∧
      c ≤ t0 + 3 + 8 * edges.size + 23 * N⌝⦄ := by
  mvcgen [cp.scc, Proofs.Cpp.CsrBuild.csr_build_spec]
  case inv1 =>
    exact ⇓⟨xs, (fr, to_)⟩ c => ⌜fr.size = edges.size ∧ to_.size = edges.size ∧
      (∀ i < xs.prefix.length, fr[i]! = (edges[i]!).1 ∧ to_[i]! = (edges[i]!).2) ∧
      c = t0 + 1 + 2 * edges.size + xs.prefix.length⌝
  case inv2 =>
    rename_i s0 h0 n0 m0 fr0 to0 r1 fr1 to1 t3 s1 hinv1 head0 target0 pos0 r head target s2 hcsr ord0 low0 ids0 it0 vis0 stk0
    exact ⇓⟨xs, (ord, low, ids, it, vis, stk, now, groups)⟩ c => ⌜0 ≤ now ∧ 0 ≤ groups ∧
      Inv N r.1 r.2.1 ord low ids it vis stk now.toNat groups.toNat ∧ vl stk = [] ∧
      (∀ v < xs.prefix.length, ord[v]! ≠ -1) ∧
      c + 2 * pot N r.1 ord it ≤ s2 + 4 * N + 2 * (edges.size + 3 * N) + 2 * xs.prefix.length⌝
  case vc11.inv =>
    rename_i s0 h0 n0 m0 fr0 to0 r1 fr1 to1 t3 s1 hinv1 head0 target0 pos0 r head target s2 hcsr ord0 low0 ids0 it0 vis0 stk0 pref cur suff hr b ord1 x5 low1 x4 ids1 x3 it1 x2 vis1 x1 stk1 x0 now1 groups1 s hinv hc ord' low' now' vis' it' stk'
    exact ⟨fun ⟨o, l, i, t, vs, sk, nw, gr⟩ c => ⌜0 ≤ nw ∧ 0 ≤ gr ∧
             Inv N r.1 r.2.1 o l i t vs sk nw.toNat gr.toNat ∧ (∀ v < pref.length + 1, o[v]! ≠ -1) ∧
             c + 2 * pot N r.1 o t + sk.size ≤ s2 + 4 * N + 2 * (edges.size + 3 * N) + 2 * pref.length + 1⌝,
           fun ⟨o, l, i, t, vs, sk, nw, gr⟩ c => ⌜0 ≤ nw ∧ 0 ≤ gr ∧
             Inv N r.1 r.2.1 o l i t vs sk nw.toNat gr.toNat ∧ vl sk = [] ∧ (∀ v < pref.length + 1, o[v]! ≠ -1) ∧
             c + 2 * pot N r.1 o t ≤ s2 + 4 * N + 2 * (edges.size + 3 * N) + 2 * (pref.length + 1)⌝,
           fun ⟨o, _, _, t, _, sk, _, _⟩ => 2 * pot N r.1 o t + sk.size⟩
  case vc16.inv =>
    rename_i s0 h0 n0 m0 fr0 to0 r1 fr1 to1 t3 s1 hinv1 head0 target0 pos0 r head target s2 hcsr ord0 low0 ids0 it0 vis0 stk0 pref cur suff hr b ord1 x5 low1 x4 ids1 x3 it1 x2 vis1 x1 stk1 x0 now1 groups1 s hinv hc ord' low' now' vis' it' stk' b2 o2 y5 l2 y4 i2 y3 t2 y2 vs2 y1 sk2 y0 nw2 gr2 s3 hinv3 hne v hfin sk3 jp hroot
    exact ⟨fun ⟨o, i, vs⟩ c => ⌜∃ j, (vl vs2).idxOf v.toNat < j ∧ j ≤ (vl vs2).length ∧ vs.toList = vs2.toList.take j ∧
             o.size = N ∧ i.size = N ∧
             (∀ u < N, o[u]! = if u ∈ (vl vs2).drop j then (N : Int) else o2[u]!) ∧
             (∀ u < N, i[u]! = if u ∈ (vl vs2).drop j then gr2 else i2[u]!) ∧
             s3 + 1 ≤ c ∧ c + pot N r.1 o t2 ≤ s3 + 1 + pot N r.1 o2 t2⌝,
           fun ⟨o, i, vs⟩ c => ⌜vs.toList = vs2.toList.take ((vl vs2).idxOf v.toNat) ∧ o.size = N ∧ i.size = N ∧
             (∀ u < N, o[u]! = if u ∈ (vl vs2).drop ((vl vs2).idxOf v.toNat) then (N : Int) else o2[u]!) ∧
             (∀ u < N, i[u]! = if u ∈ (vl vs2).drop ((vl vs2).idxOf v.toNat) then gr2 else i2[u]!) ∧
             s3 + 1 ≤ c ∧ c + pot N r.1 o t2 ≤ s3 + 1 + pot N r.1 o2 t2⌝,
           fun ⟨_, _, vs⟩ => vs.size⟩
  case inv3 =>
    rename_i s0 h0 n0 m0 fr0 to0 r1 fr1 to1 t3 s1 hinv1 head0 target0 pos0 r head target s2 hcsr ord0 low0 ids0 it0 vis0 stk0 rO z5 z4 idsF z3 z2 z1 z0 grF sO hO cnt0
    exact ⇓⟨xs, _⟩ c => ⌜c = sO + grF.toNat + xs.prefix.length⌝
  case inv4 =>
    rename_i s0 h0 n0 m0 fr0 to0 r1 fr1 to1 t3 s1 hinv1 head0 target0 pos0 r head target s2 hcsr ord0 low0 ids0 it0 vis0 stk0 rO z5 z4 idsF z3 z2 z1 z0 grF sO hO cnt0 rc s4 h4 res0
    exact ⇓⟨xs, _⟩ c => ⌜c = s4 + grF.toNat + xs.prefix.length⌝
  case inv5 =>
    rename_i s0 h0 n0 m0 fr0 to0 r1 fr1 to1 t3 s1 hinv1 head0 target0 pos0 r head target s2 hcsr ord0 low0 ids0 it0 vis0 stk0 rO z5 z4 idsF z3 z2 z1 z0 grF sO hO cnt0 rc s4 h4 res0 ru s5 h5
    exact ⇓⟨xs, res⟩ c => ⌜res.size = grF.toNat ∧
      (∀ g < grF.toNat, res[g]!.toList =
        ((List.range xs.prefix.length).filter (fun v => decide (grF - 1 - idsF[v]! = (g : Int)))).map (fun v : Nat => (v : Int))) ∧
      c = s5 + 2 * xs.prefix.length⌝
  case vc1.step =>
    rename_i s0 h0 n0 m0 fr0 to0 pref cur suff hr b fr1 to1 s hinv fr2 to2
    have hcur := range_cursor hr
    have hlen := range_prefix_length hr
    simp only [m0, size] at hcur hlen
    simp only [fr2, to2, fr1, to1] at *
    simp at hinv
    obtain ⟨h1, h2, h3, h4⟩ := hinv
    have hci : cur = (pref.length : Int) := by omega
    subst hci
    simp
    refine ⟨by simp [h1], by simp [h2], fun i hi => ?_, by omega⟩
    rw [set_get_int _ _ _ _ (by omega), set_get_int _ _ _ _ (by omega)]
    split
    · rename_i e; subst e; simp [get]
    · exact h3 i (by omega)
  case vc2.pre =>
    rename_i s0 h0 n0 m0 fr0 to0
    simp only [fr0, to0, m0, size, replicate]
    simp; omega
  case vc3.hn =>
    rename_i n0 _ _ _ _ _ _ _ _ _ _ _ _
    simp [n0]
  case vc4.hto =>
    rename_i s0 h0 n0 m0 fr0 to0 r fr1 to1 t3 s hinv head0 target0 pos0
    simp [range_length, m0, size] at hinv
    obtain ⟨h1, h2, h3, h4⟩ := hinv
    simp only [fr1, to1]; omega
  case vc5.ht =>
    rename_i s0 h0 n0 m0 fr0 to0 r fr1 to1 t3 s hinv head0 target0 pos0
    simp [range_length, m0, size] at hinv
    obtain ⟨h1, h2, h3, h4⟩ := hinv
    simp only [target0, fr1, replicate, m0, size]; simp; omega
  case vc6.hh =>
    rename_i s0 h0 n0 m0 fr0 to0 r fr1 to1 t3 s hinv head0 target0 pos0
    simp [range_length, m0, size] at hinv
    obtain ⟨h1, h2, h3, h4⟩ := hinv
    simp only [head0, t3, n0, replicate]; simp
  case vc7.hh0 =>
    rename_i s0 h0 n0 m0 fr0 to0 r fr1 to1 t3 s hinv head0 target0 pos0
    simp [range_length, m0, size] at hinv
    obtain ⟨h1, h2, h3, h4⟩ := hinv
    intro k; simp only [head0, replicate]
    by_cases hk : k < N + 1
    · rw [getElem!_pos _ k (by simp [t3, n0]; omega)]; simp
    · rw [getElem!_neg _ k (by simp [t3, n0]; omega)]; rfl
  case vc8.hp =>
    rename_i s0 h0 n0 m0 fr0 to0 r fr1 to1 t3 s hinv head0 target0 pos0
    simp [range_length, m0, size] at hinv
    obtain ⟨h1, h2, h3, h4⟩ := hinv
    simp only [pos0, n0, replicate]; simp
  case vc9.hF =>
    rename_i s0 h0 n0 m0 fr0 to0 r fr1 to1 t3 s hinv head0 target0 pos0
    simp [range_length, m0, size] at hinv
    obtain ⟨h1, h2, h3, h4⟩ := hinv
    intro i hi
    simp only [fr1] at hi ⊢
    have := (h3 i (by omega)).1
    have := hE i (by omega)
    simp only [n0]; omega
  case vc29.post.success.post.success.pre =>
    rename_i s0 h0 n0 m0 fr0 to0 r1 fr1 to1 t3 s1 hinv1 head0 target0 pos0 r head target s2 hcsr ord0 low0 ids0 it0 vis0 stk0
    simp [range_length, m0, size] at hinv1
    obtain ⟨h1, h2, h3, h4⟩ := hinv1
    simp only [n0, Int.toNat_natCast, fr1, to1] at hcsr
    obtain ⟨hs1, hhd, hs2, htg, hc⟩ := hcsr
    obtain ⟨g0, gm, gt, gE, gh0, ghN⟩ := graph_facts N edges hE r1.1 r1.2 r.1 r.2.1 h1 h2 h3 hs1 hhd htg
    have hpot := pot_init N r.1 gm
    simp only [ord0, low0, ids0, it0, vis0, stk0, n0, replicate, Int.toNat_natCast]
    refine ⟨le_refl _, le_refl _, inv_init N r.1 r.2.1 hs1 g0 gm gt, by simp [vl], by simp, ?_⟩
    rw [hpot, ghN, gh0]; simp; omega
  case vc10.step.isTrue =>
    rename_i s0 h0 n0 m0 fr0 to0 r1 fr1 to1 t3 s1 hinv1 head0 target0 pos0 r head target s2 hcsr ord0 low0 ids0 it0 vis0 stk0 pref cur suff hr b ord1 x5 low1 x4 ids1 x3 it1 x2 vis1 x1 stk1 x0 now1 groups1 s hinv hc
    simp only [ord1, low1, ids1, it1, vis1, stk1, now1, groups1, x0, x1, x2, x3, x4, x5] at *
    have hcur := range_cursor hr
    simp at hinv
    obtain ⟨h1, h2, hI, hst, hall, hc'⟩ := hinv
    simp
    refine ⟨h1, h2, hI, hst, fun v hv => ?_, by generalize pot N r.1 b.1 b.2.2.2.1 = P at *; omega⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hv | hv
    · exact hall v hv
    · subst hv; simpa [get, show cur.toNat = pref.length by omega] using of_decide_eq_true hc
  case vc27.step.isFalse.pre =>
    rename_i s0 h0 n0 m0 fr0 to0 r1 fr1 to1 t3 s1 hinv1 head0 target0 pos0 r head target s2 hcsr ord0 low0 ids0 it0 vis0 stk0 pref cur suff hr b ord1 x5 low1 x4 ids1 x3 it1 x2 vis1 x1 stk1 x0 now1 groups1 s hinv hc ord' low' now' vis' it' stk'
    simp only [ord', low', now', vis', it', stk', ord1, low1, ids1, it1, vis1, stk1, now1, groups1,
      x0, x1, x2, x3, x4, x5] at *
    obtain ⟨O, L, I, T, VS, SK, NW, GR⟩ := b
    simp only at *
    have hcur := range_cursor hr
    have hlen := range_prefix_length hr
    simp only [n0] at hlen
    simp at hinv
    obtain ⟨h1, h2, hI, hst, hall, hc'⟩ := hinv
    have hrN : pref.length < N := by simp at hlen; omega
    have hci : cur = (pref.length : Int) := by omega
    subst hci
    have hwhite : O[pref.length]! = -1 := by
      by_contra hne; exact hc (decide_eq_true (by simpa [get] using hne))
    obtain ⟨hnow, hI'⟩ := step_root hI hst hrN hwhite
    have e1 : (NW.toNat : Int) = NW := by omega
    rw [e1] at hI'
    have hpu := pot_update N pref.length hrN r.1 O T (set O (pref.length : Int) NW)
      (set T (pref.length : Int) r.1[pref.length]!) (fun v hv => by
        rw [set_get_int _ _ _ _ (by rw [hI.szo]; exact hrN), set_get_int _ _ _ _ (by rw [hI.szt]; exact hrN)]
        simp [hv])
    have hrem1 : rem N r.1 O T pref.length = (r.1[pref.length + 1]! - r.1[pref.length]!).toNat + 3 := by
      unfold rem; rw [if_pos hwhite]
    have hrem2 : rem N r.1 (set O (pref.length : Int) NW) (set T (pref.length : Int) r.1[pref.length]!)
        pref.length = (r.1[pref.length + 1]! - r.1[pref.length]!).toNat + 1 := by
      have hO' : (set O (pref.length : Int) NW)[pref.length]! = NW := by
        rw [set_get_int _ _ _ _ (by rw [hI.szo]; exact hrN)]; simp
      have hT' : (set T (pref.length : Int) r.1[pref.length]!)[pref.length]! = r.1[pref.length]! := by
        rw [set_get_int _ _ _ _ (by rw [hI.szt]; exact hrN)]; simp
      unfold rem; rw [hO', hT', if_neg (by omega), if_neg (by omega)]
    simp [range_length, m0, size] at hinv1
    obtain ⟨hf1, hf2, hf3, -⟩ := hinv1
    simp only [n0, Int.toNat_natCast, fr1, to1] at hcsr
    obtain ⟨hs1, hhd, -, htg, -⟩ := hcsr
    obtain ⟨-, gm, -, gE, gh0, ghN⟩ := graph_facts N edges hE r1.1 r1.2 r.1 r.2.1 hf1 hf2 hf3 hs1 hhd htg
    have hpb := pot_bound hI'
    rw [ghN, gh0] at hpb
    have hsk0 : SK.size = 0 := by have := congrArg List.length hst; simpa [vl] using this
    simp only [get, Int.toNat_natCast, fuel]
    refine ⟨⟨by omega, h2, by simpa [show (NW + 1).toNat = NW.toNat + 1 by omega] using hI', ?_, ?_⟩, ?_⟩
    · intro v hv
      rw [set_get_int _ _ _ _ (by rw [hI.szo]; exact hrN)]
      split
      · omega
      · exact hall v (by omega)
    · simp
      generalize pot N r.1 O T = P0 at *
      generalize pot N r.1 (set O (pref.length : Int) NW) (set T (pref.length : Int) r.1[pref.length]!) = P1 at *
      omega
    · simp
      generalize pot N r.1 (set O (pref.length : Int) NW) (set T (pref.length : Int) r.1[pref.length]!) = P1 at *
      omega
  case vc28.step.isFalse.post.success =>
    rename_i s0 h0 n0 m0 fr0 to0 r1 fr1 to1 t3 s1 hinv1 head0 target0 pos0 r head target s2 hcsr ord0 low0 ids0 it0 vis0 stk0 pref cur suff hr b ord1 x5 low1 x4 ids1 x3 it1 x2 vis1 x1 stk1 x0 now1 groups1 s hinv hc ord' low' now' vis' it' stk' r2 o2 y5 l2 y4 i2 y3 t2 y2 vs2 y1 sk2 y0 nw2 gr2 s3 hinv3
    simp only [ord1, low1, ids1, it1, vis1, stk1, now1, groups1, x0, x1, x2, x3, x4, x5] at *
    simp at hinv3
    obtain ⟨h1, h2, hI, hst, hall, hc'⟩ := hinv3
    simp
    exact ⟨h1, h2, hI, hst, hall, by omega⟩
  case vc12.step.isTrue =>
    rename_i s0 h0 n0 m0 fr0 to0 r1 fr1 to1 t3 s1 hinv1 head0 target0 pos0 r head target s2 hcsr ord0 low0 ids0 it0 vis0 stk0 pref cur suff hr b ord1 x5 low1 x4 ids1 x3 it1 x2 vis1 x1 stk1 x0 now1 groups1 s hinv hc ord' low' now' vis' it' stk' b2 o2 y5 l2 y4 i2 y3 t2 y2 vs2 y1 sk2 y0 nw2 gr2 s3 hinv3 hex
    simp only [o2, y5, l2, y4, i2, y3, t2, y2, vs2, y1, sk2, y0, nw2, gr2] at *
    obtain ⟨O, L, I, T, VS, SK, NW, GR⟩ := b2
    simp only at *
    simp at hinv3 hex
    obtain ⟨h1, h2, hI, hall, hc'⟩ := hinv3
    simp
    refine ⟨h1, h2, hI, ?_, hall, by omega⟩
    simp [vl, hex]
  case vc13.step.isFalse.isTrue.isTrue =>
    rename_i s0 h0 n0 m0 fr0 to0 r1 fr1 to1 t3 s1 hinv1 head0 target0 pos0 r head target s2 hcsr ord0 low0 ids0 it0 vis0 stk0 pref cur suff hr b ord1 x5 low1 x4 ids1 x3 it1 x2 vis1 x1 stk1 x0 now1 groups1 s hinv hc ord' low' now' vis' it' stk' b2 o2 y5 l2 y4 i2 y3 t2 y2 vs2 y1 sk2 y0 nw2 gr2 s3 hinv3 hne v hlt w it2 hw o3 l3 nw3 vs3 it3 sk3
    simp only [v, w, it2, o3, l3, nw3, vs3, it3, sk3] at *
    simp only [o2, y5, l2, y4, i2, y3, t2, y2, vs2, y1, sk2, y0, nw2, gr2, head, target] at *
    obtain ⟨O, L, I, T, VS, SK, NW, GR⟩ := b2
    simp only at *
    simp at hinv3
    obtain ⟨h1, h2, hI, hall, hc'⟩ := hinv3
    simp [range_length, m0, size] at hinv1
    obtain ⟨hf1, hf2, hf3, -⟩ := hinv1
    simp only [n0, Int.toNat_natCast, fr1, to1] at hcsr
    obtain ⟨hs1, hhd, -, htg, -⟩ := hcsr
    obtain ⟨-, gm, -, gE, gh0, ghN⟩ := graph_facts N edges hE r1.1 r1.2 r.1 r.2.1 hf1 hf2 hf3 hs1 hhd htg
    have hne' : 0 < SK.size := by
      rcases Nat.eq_zero_or_pos SK.size with h0 | h0
      · simp [h0] at hne
      · exact h0
    obtain ⟨st, vN, hs, hback⟩ := top_split SK hne' (fun x hx => (hI.stk_range x hx).1)
    simp only [hback] at hlt hw ⊢
    have hv : vN ∈ vl SK := by rw [hs]; simp
    have hvN := stk_range' hI hv
    have hva := (act_of_vis hI (stk_mem_vis hI hv)).2
    have hgr := hI.it_gray vN hv
    simp only [get, Int.toNat_natCast] at hlt hw ⊢
    have hlt' : T[vN]! < r.1[vN + 1]! := of_decide_eq_true hlt
    have hh0 := hI.head_nonneg vN (by omega)
    have htw := hI.tgt vN hvN (T[vN]!).toNat (by omega) (by omega)
    obtain ⟨wN, hwN⟩ : ∃ wN : Nat, r.2.1[(T[vN]!).toNat]! = (wN : Int) := ⟨_, (Int.toNat_of_nonneg htw.1).symm⟩
    simp only [hwN, Int.toNat_natCast] at hw ⊢
    have hwN' : wN < N := by have := htw.2; rw [hwN] at this; simpa using this
    have hwhite : O[wN]! = -1 := of_decide_eq_true hw
    obtain ⟨hnow, hI'⟩ := step_new hI hs hlt' hwN hwN' hwhite
    have e1 : (NW.toNat : Int) = NW := by omega
    rw [e1] at hI'
    have hvw : wN ≠ vN := by intro e; subst e; unfold Act at hva; omega
    have hvo := hI.ord_range vN hvN
    -- the potential
    set T1 := set T (vN : Int) (T[vN]! + 1) with hT1
    set T2 := set T1 (wN : Int) r.1[wN]! with hT2
    set O2 := set O (wN : Int) NW with hO2
    have hsT : T.size = N := hI.szt
    have hsO : O.size = N := hI.szo
    have hT1v : T1[vN]! = T[vN]! + 1 := by rw [hT1, set_get_int _ _ _ _ (by omega)]; simp
    have hT2w : T2[wN]! = r.1[wN]! := by rw [hT2, set_get_int _ _ _ _ (by simp [hT1, hsT]; omega)]; simp
    have hT2v : T2[vN]! = T[vN]! + 1 := by rw [hT2, set_get_int _ _ _ _ (by simp [hT1, hsT]; omega), if_neg (Ne.symm hvw)]; exact hT1v
    have hO2w : O2[wN]! = NW := by rw [hO2, set_get_int _ _ _ _ (by omega)]; simp
    have hO2v : O2[vN]! = O[vN]! := by rw [hO2, set_get_int _ _ _ _ (by omega), if_neg (Ne.symm hvw)]
    have hp1 := pot_update N vN hvN r.1 O T O T1 (fun u hu => ⟨rfl, by rw [hT1, set_get_int _ _ _ _ (by omega), if_neg hu]⟩)
    have hp2 := pot_update N wN hwN' r.1 O T1 O2 T2 (fun u hu => ⟨by rw [hO2, set_get_int _ _ _ _ (by omega), if_neg hu],
      by rw [hT2, set_get_int _ _ _ _ (by simp [hT1, hsT]; omega), if_neg hu]⟩)
    have hvoa : O[vN]! ≠ -1 ∧ O[vN]! ≠ N := by unfold Act at hva; omega
    rw [rem_act hvoa.1 hvoa.2, rem_act hvoa.1 hvoa.2] at hp1
    rw [hT1v] at hp1
    rw [rem_white (show O[wN]! = -1 from hwhite), rem_act (by rw [hO2w]; omega) (by rw [hO2w]; omega), hT2w] at hp2
    have hpb := pot_bound hI'
    rw [ghN, gh0] at hpb
    refine ⟨⟨by omega, h2, by simpa [show (NW + 1).toNat = NW.toNat + 1 by omega] using hI', ?_, ?_⟩, ?_⟩
    · intro u hu
      rw [hO2, set_get_int _ _ _ _ (by omega)]
      split
      · omega
      · exact hall u hu
    · simp
      generalize pot N r.1 O T = P0 at *
      generalize pot N r.1 O T1 = P1 at *
      generalize pot N r.1 O2 T2 = P2 at *
      omega
    · simp
      generalize pot N r.1 O T = P0 at *
      generalize pot N r.1 O T1 = P1 at *
      generalize pot N r.1 O2 T2 = P2 at *
      omega
  case vc14.step.isFalse.isTrue.isFalse.isTrue =>
    rename_i s0 h0 n0 m0 fr0 to0 r1 fr1 to1 t3 s1 hinv1 head0 target0 pos0 r head target s2 hcsr ord0 low0 ids0 it0 vis0 stk0 pref cur suff hr b ord1 x5 low1 x4 ids1 x3 it1 x2 vis1 x1 stk1 x0 now1 groups1 s hinv hc ord' low' now' vis' it' stk' b2 o2 y5 l2 y4 i2 y3 t2 y2 vs2 y1 sk2 y0 nw2 gr2 s3 hinv3 hne v hlt w it3 hseen hlw l3
    simp only [v, w, it3, l3] at *
    simp only [o2, y5, l2, y4, i2, y3, t2, y2, vs2, y1, sk2, y0, nw2, gr2, head, target] at *
    obtain ⟨O, L, I, T, VS, SK, NW, GR⟩ := b2
    simp only at *
    simp at hinv3
    obtain ⟨h1, h2, hI, hall, hc'⟩ := hinv3
    simp [range_length, m0, size] at hinv1
    obtain ⟨hf1, hf2, hf3, -⟩ := hinv1
    simp only [n0, Int.toNat_natCast, fr1, to1] at hcsr
    obtain ⟨hs1, hhd, -, htg, -⟩ := hcsr
    obtain ⟨-, gm, -, gE, gh0, ghN⟩ := graph_facts N edges hE r1.1 r1.2 r.1 r.2.1 hf1 hf2 hf3 hs1 hhd htg
    have hne' : 0 < SK.size := by
      rcases Nat.eq_zero_or_pos SK.size with h0 | h0
      · simp [h0] at hne
      · exact h0
    obtain ⟨st, vN, hs, hback⟩ := top_split SK hne' (fun x hx => (hI.stk_range x hx).1)
    simp only [hback] at hlt hseen hlw ⊢
    have hv : vN ∈ vl SK := by rw [hs]; simp
    have hvN := stk_range' hI hv
    have hva := (act_of_vis hI (stk_mem_vis hI hv)).2
    have hgr := hI.it_gray vN hv
    simp only [get, Int.toNat_natCast] at hlt hseen hlw ⊢
    have hlt' : T[vN]! < r.1[vN + 1]! := of_decide_eq_true hlt
    have hh0 := hI.head_nonneg vN (by omega)
    have htw := hI.tgt vN hvN (T[vN]!).toNat (by omega) (by omega)
    obtain ⟨wN, hwN⟩ : ∃ wN : Nat, r.2.1[(T[vN]!).toNat]! = (wN : Int) := ⟨_, (Int.toNat_of_nonneg htw.1).symm⟩
    simp only [hwN, Int.toNat_natCast] at hseen hlw ⊢
    have hwN' : wN < N := by have := htw.2; rw [hwN] at this; simpa using this
    have hseen' : O[wN]! ≠ -1 := fun e => hseen (decide_eq_true e)
    have hlw' : O[wN]! < L[vN]! := of_decide_eq_true hlw
    have hI' := step_seen hI hv hlt' hwN hwN' hseen' (O[wN]!) (Or.inl ⟨hlw', rfl⟩)
    set T1 := set T (vN : Int) (T[vN]! + 1) with hT1
    have hsT : T.size = N := hI.szt
    have hT1v : T1[vN]! = T[vN]! + 1 := by rw [hT1, set_get_int _ _ _ _ (by omega)]; simp
    have hp1 := pot_update N vN hvN r.1 O T O T1 (fun u hu => ⟨rfl, by rw [hT1, set_get_int _ _ _ _ (by omega), if_neg hu]⟩)
    have hvoa : O[vN]! ≠ -1 ∧ O[vN]! ≠ N := by unfold Act at hva; omega
    rw [rem_act hvoa.1 hvoa.2, rem_act hvoa.1 hvoa.2, hT1v] at hp1
    refine ⟨⟨h1, h2, hI', hall, ?_⟩, ?_⟩
    · generalize pot N r.1 O T = P0 at *
      generalize pot N r.1 O T1 = P1 at *
      omega
    · simp
      generalize pot N r.1 O T = P0 at *
      generalize pot N r.1 O T1 = P1 at *
      omega
  case vc15.step.isFalse.isTrue.isFalse.isFalse =>
    rename_i s0 h0 n0 m0 fr0 to0 r1 fr1 to1 t3 s1 hinv1 head0 target0 pos0 r head target s2 hcsr ord0 low0 ids0 it0 vis0 stk0 pref cur suff hr b ord1 x5 low1 x4 ids1 x3 it1 x2 vis1 x1 stk1 x0 now1 groups1 s hinv hc ord' low' now' vis' it' stk' b2 o2 y5 l2 y4 i2 y3 t2 y2 vs2 y1 sk2 y0 nw2 gr2 s3 hinv3 hne v hlt w it3 hseen hlw
    simp only [v, w, it3] at *
    simp only [o2, y5, l2, y4, i2, y3, t2, y2, vs2, y1, sk2, y0, nw2, gr2, head, target] at *
    obtain ⟨O, L, I, T, VS, SK, NW, GR⟩ := b2
    simp only at *
    simp at hinv3
    obtain ⟨h1, h2, hI, hall, hc'⟩ := hinv3
    simp [range_length, m0, size] at hinv1
    obtain ⟨hf1, hf2, hf3, -⟩ := hinv1
    simp only [n0, Int.toNat_natCast, fr1, to1] at hcsr
    obtain ⟨hs1, hhd, -, htg, -⟩ := hcsr
    obtain ⟨-, gm, -, gE, gh0, ghN⟩ := graph_facts N edges hE r1.1 r1.2 r.1 r.2.1 hf1 hf2 hf3 hs1 hhd htg
    have hne' : 0 < SK.size := by
      rcases Nat.eq_zero_or_pos SK.size with h0 | h0
      · simp [h0] at hne
      · exact h0
    obtain ⟨st, vN, hs, hback⟩ := top_split SK hne' (fun x hx => (hI.stk_range x hx).1)
    simp only [hback] at hlt hseen hlw ⊢
    have hv : vN ∈ vl SK := by rw [hs]; simp
    have hvN := stk_range' hI hv
    have hva := (act_of_vis hI (stk_mem_vis hI hv)).2
    have hgr := hI.it_gray vN hv
    simp only [get, Int.toNat_natCast] at hlt hseen hlw ⊢
    have hlt' : T[vN]! < r.1[vN + 1]! := of_decide_eq_true hlt
    have hh0 := hI.head_nonneg vN (by omega)
    have htw := hI.tgt vN hvN (T[vN]!).toNat (by omega) (by omega)
    obtain ⟨wN, hwN⟩ : ∃ wN : Nat, r.2.1[(T[vN]!).toNat]! = (wN : Int) := ⟨_, (Int.toNat_of_nonneg htw.1).symm⟩
    simp only [hwN, Int.toNat_natCast] at hseen hlw ⊢
    have hwN' : wN < N := by have := htw.2; rw [hwN] at this; simpa using this
    have hseen' : O[wN]! ≠ -1 := fun e => hseen (decide_eq_true e)
    have hlw' : ¬ O[wN]! < L[vN]! := fun e => hlw (decide_eq_true e)
    have hI' := step_seen hI hv hlt' hwN hwN' hseen' (L[vN]!) (Or.inr ⟨hlw', rfl⟩)
    rw [set_self] at hI'
    set T1 := set T (vN : Int) (T[vN]! + 1) with hT1
    have hsT : T.size = N := hI.szt
    have hT1v : T1[vN]! = T[vN]! + 1 := by rw [hT1, set_get_int _ _ _ _ (by omega)]; simp
    have hp1 := pot_update N vN hvN r.1 O T O T1 (fun u hu => ⟨rfl, by rw [hT1, set_get_int _ _ _ _ (by omega), if_neg hu]⟩)
    have hvoa : O[vN]! ≠ -1 ∧ O[vN]! ≠ N := by unfold Act at hva; omega
    rw [rem_act hvoa.1 hvoa.2, rem_act hvoa.1 hvoa.2, hT1v] at hp1
    refine ⟨⟨h1, h2, hI', hall, ?_⟩, ?_⟩
    · generalize pot N r.1 O T = P0 at *
      generalize pot N r.1 O T1 = P1 at *
      omega
    · simp
      generalize pot N r.1 O T = P0 at *
      generalize pot N r.1 O T1 = P1 at *
      omega
  case vc20.step.isFalse.isFalse.isTrue.pre =>
    rename_i s0 h0 n0 m0 fr0 to0 r1 fr1 to1 t3 s1 hinv1 head0 target0 pos0 r head target s2 hcsr ord0 low0 ids0 it0 vis0 stk0 pref cur suff hr b ord1 x5 low1 x4 ids1 x3 it1 x2 vis1 x1 stk1 x0 now1 groups1 s hinv hc ord' low' now' vis' it' stk' b2 o2 y5 l2 y4 i2 y3 t2 y2 vs2 y1 sk2 y0 nw2 gr2 s3 hinv3 hne v hfin sk3 jp hroot
    simp only [v, sk3] at *
    simp only [o2, y5, l2, y4, i2, y3, t2, y2, vs2, y1, sk2, y0, nw2, gr2, head, target] at *
    obtain ⟨O, L, I, T, VS, SK, NW, GR⟩ := b2
    simp only at *
    simp at hinv3
    obtain ⟨h1, h2, hI, hall, hc'⟩ := hinv3
    have hne' : 0 < SK.size := by
      rcases Nat.eq_zero_or_pos SK.size with h0 | h0
      · simp [h0] at hne
      · exact h0
    obtain ⟨st, vN, hs, hback⟩ := top_split SK hne' (fun x hx => (hI.stk_range x hx).1)
    have hv : vN ∈ vl SK := by rw [hs]; simp
    have hvN := stk_range' hI hv
    have hva := (act_of_vis hI (stk_mem_vis hI hv)).2
    have hvvis := stk_mem_vis hI hv
    have hidx : (vl VS).idxOf vN < (vl VS).length := List.idxOf_lt_length_of_mem hvvis
    have hidxv : (vl VS)[(vl VS).idxOf vN] = vN := List.getElem_idxOf hidx
    have hnd := vis_nodup hI
    simp only [hback, Int.toNat_natCast, fuel]
    have := vis_len_le hI
    refine ⟨⟨(vl VS).length, hidx, le_refl _, by simp [vl], hI.szo, hI.szi, fun u hu => by simp, fun u hu => by simp, by omega, by omega⟩, ?_⟩
    simp; omega
  case vc18.step.isFalse.isTrue =>
    rename_i s0 h0 n0 m0 fr0 to0 r1 fr1 to1 t3 s1 hinv1 head0 target0 pos0 r head target s2 hcsr ord0 low0 ids0 it0 vis0 stk0 pref cur suff hr b ord1 x5 low1 x4 ids1 x3 it1 x2 vis1 x1 stk1 x0 now1 groups1 s hinv hc ord' low' now' vis' it' stk' b2 o2 y5 l2 y4 i2 y3 t2 y2 vs2 y1 sk2 y0 nw2 gr2 s3 hinv3 hne v hfin sk3 jp hroot b4 o4 z1 i4 vs4 s4 hinv4 htrue u vs5 o5 i5 hu
    simp only [v, sk3, o4, z1, i4, vs4, u, vs5, o5, i5] at *
    simp only [o2, y5, l2, y4, i2, y3, t2, y2, vs2, y1, sk2, y0, nw2, gr2, head, target] at *
    obtain ⟨O, L, I, T, VS, SK, NW, GR⟩ := b2
    simp only at *
    simp at hinv3
    obtain ⟨h1, h2, hI, hall, hc'⟩ := hinv3
    have hne' : 0 < SK.size := by
      rcases Nat.eq_zero_or_pos SK.size with h0 | h0
      · simp [h0] at hne
      · exact h0
    obtain ⟨st, vN, hs, hback⟩ := top_split SK hne' (fun x hx => (hI.stk_range x hx).1)
    have hv : vN ∈ vl SK := by rw [hs]; simp
    have hvN := stk_range' hI hv
    have hva := (act_of_vis hI (stk_mem_vis hI hv)).2
    have hvvis := stk_mem_vis hI hv
    have hidx : (vl VS).idxOf vN < (vl VS).length := List.idxOf_lt_length_of_mem hvvis
    have hidxv : (vl VS)[(vl VS).idxOf vN] = vN := List.getElem_idxOf hidx
    have hnd := vis_nodup hI
    obtain ⟨b4o, b4i, b4v⟩ := b4
    simp only at *
    obtain ⟨j, hj1, hj2, hvl, hos, his, hof, hif, hc40, hc4⟩ := hinv4
    simp only [hback, Int.toNat_natCast] at hj1 hof hif hc4 hu ⊢
    have hj0 : 0 < j := by omega
    have hvl' : vl b4v = (vl VS).take j := by simp only [vl, hvl, List.map_take]
    have hLr : ∀ x ∈ vl VS, x < N := fun x hx => (act_of_vis hI hx).1
    have hvs4 : 0 < b4v.size := by rw [← vl_length, hvl']; simp; omega
    obtain ⟨hpop, hso, hsi, hof', hif'⟩ := ext_step N (vl VS) hLr hj0 hj2 b4v b4o b4i O I (N : Int) GR hos his hvl' hof hif
    have hjv : j - 1 < (vl VS).length := by omega
    have hback4 : back b4v = ((vl VS)[j - 1] : Int) := by
      rw [back_eq b4v hvs4 (fun x hx => by
        have : x ∈ VS.toList.take j := by rw [← hvl]; exact hx
        exact (hI.vis_range x (List.mem_of_mem_take this)).1)]
      congr 1
      simp only [hvl']
      exact take_last _ _ hj0 hj2 _
    simp only [hback4, Int.toNat_natCast] at hu ⊢
    have huN : (vl VS)[j - 1] < N := hLr _ (List.getElem_mem _)
    have hunot : (vl VS)[j - 1] ∉ (vl VS).drop j := fun hm => by
      have := List.disjoint_take_drop hnd (le_refl j) (List.mem_take_iff_getElem.mpr ⟨j - 1, by simp; omega, rfl⟩) hm
      exact this
    have hua := act_of_vis hI (List.getElem_mem hjv)
    have hou : b4o[(vl VS)[j - 1]]! = O[(vl VS)[j - 1]]! := by rw [hof _ huN, if_neg hunot]
    have huoa : O[(vl VS)[j - 1]]! ≠ -1 ∧ O[(vl VS)[j - 1]]! ≠ N := by unfold Act at hua; exact ⟨by omega, by omega⟩
    have hp := pot_update N _ huN r.1 b4o T (set b4o ((vl VS)[j - 1] : Int) N) T (fun w hw =>
      ⟨by rw [set_get_int _ _ _ _ (by omega), if_neg hw], rfl⟩)
    rw [rem_act (by rw [hou]; exact huoa.1) (by rw [hou]; exact huoa.2),
      rem_asg (by rw [set_get_int _ _ _ _ (by omega), if_pos rfl])] at hp
    have hpop' : b4v.pop.toList = VS.toList.take (j - 1) := by
      rw [Array.toList_pop, hvl, List.dropLast_take]; congr 1; simp [vl] at hj2 ⊢; omega
    have hu' : (vl VS)[j - 1] = vN := by simpa using of_decide_eq_true hu
    have hjq : j - 1 = (vl VS).idxOf vN := by
      rw [← hu']; exact (idxOf_get _ hnd _ hjv).symm
    rw [← hjq]
    refine ⟨hpop', hso, hsi, hof', hif', by omega, ?_⟩
    generalize pot N r.1 b4o T = P0 at *
    generalize pot N r.1 (set b4o ((vl VS)[j - 1] : Int) N) T = P1 at *
    generalize pot N r.1 O T = PO at *
    omega
  case vc19.step.isFalse.isFalse =>
    rename_i s0 h0 n0 m0 fr0 to0 r1 fr1 to1 t3 s1 hinv1 head0 target0 pos0 r head target s2 hcsr ord0 low0 ids0 it0 vis0 stk0 pref cur suff hr b ord1 x5 low1 x4 ids1 x3 it1 x2 vis1 x1 stk1 x0 now1 groups1 s hinv hc ord' low' now' vis' it' stk' b2 o2 y5 l2 y4 i2 y3 t2 y2 vs2 y1 sk2 y0 nw2 gr2 s3 hinv3 hne v hfin sk3 jp hroot b4 o4 z1 i4 vs4 s4 hinv4 htrue u vs5 o5 i5 hu
    simp only [v, sk3, o4, z1, i4, vs4, u, vs5, o5, i5] at *
    simp only [o2, y5, l2, y4, i2, y3, t2, y2, vs2, y1, sk2, y0, nw2, gr2, head, target] at *
    obtain ⟨O, L, I, T, VS, SK, NW, GR⟩ := b2
    simp only at *
    simp at hinv3
    obtain ⟨h1, h2, hI, hall, hc'⟩ := hinv3
    have hne' : 0 < SK.size := by
      rcases Nat.eq_zero_or_pos SK.size with h0 | h0
      · simp [h0] at hne
      · exact h0
    obtain ⟨st, vN, hs, hback⟩ := top_split SK hne' (fun x hx => (hI.stk_range x hx).1)
    have hv : vN ∈ vl SK := by rw [hs]; simp
    have hvN := stk_range' hI hv
    have hva := (act_of_vis hI (stk_mem_vis hI hv)).2
    have hvvis := stk_mem_vis hI hv
    have hidx : (vl VS).idxOf vN < (vl VS).length := List.idxOf_lt_length_of_mem hvvis
    have hidxv : (vl VS)[(vl VS).idxOf vN] = vN := List.getElem_idxOf hidx
    have hnd := vis_nodup hI
    obtain ⟨b4o, b4i, b4v⟩ := b4
    simp only at *
    obtain ⟨j, hj1, hj2, hvl, hos, his, hof, hif, hc40, hc4⟩ := hinv4
    simp only [hback, Int.toNat_natCast] at hj1 hof hif hc4 hu ⊢
    have hj0 : 0 < j := by omega
    have hvl' : vl b4v = (vl VS).take j := by simp only [vl, hvl, List.map_take]
    have hLr : ∀ x ∈ vl VS, x < N := fun x hx => (act_of_vis hI hx).1
    have hvs4 : 0 < b4v.size := by rw [← vl_length, hvl']; simp; omega
    obtain ⟨hpop, hso, hsi, hof', hif'⟩ := ext_step N (vl VS) hLr hj0 hj2 b4v b4o b4i O I (N : Int) GR hos his hvl' hof hif
    have hjv : j - 1 < (vl VS).length := by omega
    have hback4 : back b4v = ((vl VS)[j - 1] : Int) := by
      rw [back_eq b4v hvs4 (fun x hx => by
        have : x ∈ VS.toList.take j := by rw [← hvl]; exact hx
        exact (hI.vis_range x (List.mem_of_mem_take this)).1)]
      congr 1
      simp only [hvl']
      exact take_last _ _ hj0 hj2 _
    simp only [hback4, Int.toNat_natCast] at hu ⊢
    have huN : (vl VS)[j - 1] < N := hLr _ (List.getElem_mem _)
    have hunot : (vl VS)[j - 1] ∉ (vl VS).drop j := fun hm => by
      have := List.disjoint_take_drop hnd (le_refl j) (List.mem_take_iff_getElem.mpr ⟨j - 1, by simp; omega, rfl⟩) hm
      exact this
    have hua := act_of_vis hI (List.getElem_mem hjv)
    have hou : b4o[(vl VS)[j - 1]]! = O[(vl VS)[j - 1]]! := by rw [hof _ huN, if_neg hunot]
    have huoa : O[(vl VS)[j - 1]]! ≠ -1 ∧ O[(vl VS)[j - 1]]! ≠ N := by unfold Act at hua; exact ⟨by omega, by omega⟩
    have hp := pot_update N _ huN r.1 b4o T (set b4o ((vl VS)[j - 1] : Int) N) T (fun w hw =>
      ⟨by rw [set_get_int _ _ _ _ (by omega), if_neg hw], rfl⟩)
    rw [rem_act (by rw [hou]; exact huoa.1) (by rw [hou]; exact huoa.2),
      rem_asg (by rw [set_get_int _ _ _ _ (by omega), if_pos rfl])] at hp
    have hpop' : b4v.pop.toList = VS.toList.take (j - 1) := by
      rw [Array.toList_pop, hvl, List.dropLast_take]; congr 1; simp [vl] at hj2 ⊢; omega
    have hu' : (vl VS)[j - 1] ≠ vN := fun e => hu (decide_eq_true (by simp [e]))
    have hjq : j - 1 ≠ (vl VS).idxOf vN := fun e => by
      apply hu'; have := hidxv; simp only [← e] at this; exact this
    refine ⟨⟨j - 1, by omega, by omega, hpop', hso, hsi, hof', hif', by omega, ?_⟩, by simp; omega⟩
    generalize pot N r.1 b4o T = P0 at *
    generalize pot N r.1 (set b4o ((vl VS)[j - 1] : Int) N) T = P1 at *
    generalize pot N r.1 O T = PO at *
    omega
  case vc21.step.isFalse.isFalse.isTrue.post.success.isTrue.isTrue =>
    rename_i s0 h0 n0 m0 fr0 to0 r1 fr1 to1 t3 s1 hinv1 head0 target0 pos0 r head target s2 hcsr ord0 low0 ids0 it0 vis0 stk0 pref cur suff hr b ord1 x5 low1 x4 ids1 x3 it1 x2 vis1 x1 stk1 x0 now1 groups1 s hinv hc ord' low' now' vis' it' stk' b2 o2 y5 l2 y4 i2 y3 t2 y2 vs2 y1 sk2 y0 nw2 gr2 s3 hinv3 hne v hfin sk3 jp hroot r5 o5 z5 i5 vs5 gr5 hnemp p hlp l5 s5 hinv5
    simp only [v, sk3, o5, z5, i5, vs5, gr5, p, l5] at *
    simp only [o2, y5, l2, y4, i2, y3, t2, y2, vs2, y1, sk2, y0, nw2, gr2, head, target] at *
    obtain ⟨O, L, I, T, VS, SK, NW, GR⟩ := b2
    simp only at *
    simp at hinv3
    obtain ⟨h1, h2, hI, hall, hc'⟩ := hinv3
    have hne' : 0 < SK.size := by
      rcases Nat.eq_zero_or_pos SK.size with h0 | h0
      · simp [h0] at hne
      · exact h0
    obtain ⟨st, vN, hs, hback⟩ := top_split SK hne' (fun x hx => (hI.stk_range x hx).1)
    have hv : vN ∈ vl SK := by rw [hs]; simp
    have hvN := stk_range' hI hv
    have hva := (act_of_vis hI (stk_mem_vis hI hv)).2
    have hvvis := stk_mem_vis hI hv
    have hidx : (vl VS).idxOf vN < (vl VS).length := List.idxOf_lt_length_of_mem hvvis
    have hidxv : (vl VS)[(vl VS).idxOf vN] = vN := List.getElem_idxOf hidx
    have hnd := vis_nodup hI
    have hpop : vl SK.pop = st := by rw [vl_pop, hs]; simp
    simp only [hback, get, Int.toNat_natCast] at hfin ⊢
    have hfin' : ¬ T[vN]! < r.1[vN + 1]! := fun h => hfin (decide_eq_true h)
    simp only [hback, get, Int.toNat_natCast] at *
    have hroot' : L[vN]! = O[vN]! := of_decide_eq_true hroot
    have hrl : pref.length < N := by have := range_prefix_length hr; simp [n0] at this; omega
    exfalso
    have hnemp' : 0 < (vl SK.pop).length := by
      rw [vl_length]; rcases Nat.eq_zero_or_pos SK.pop.size with h0 | h0
      · simp [h0] at hnemp
      · exact h0
    obtain ⟨st2, pN, hs2, hback2⟩ := top_split SK.pop (by rw [← vl_length]; exact hnemp') (fun x hx => by
      simp only [Array.toList_pop] at hx; exact (hI.stk_range x (List.dropLast_subset _ hx)).1)
    simp only [hback2, get, Int.toNat_natCast] at hlp
    have hlp' : L[vN]! < L[pN]! := of_decide_eq_true hlp
    rw [hpop] at hs2
    have hsfull : vl SK = st2 ++ [pN, vN] := by rw [hs, hs2]; simp
    have hpS : pN ∈ vl SK := by rw [hsfull]; simp
    have hpa := (act_of_vis hI (stk_mem_vis hI hpS)).2
    have hpN := stk_range' hI hpS
    have := hI.low_le pN hpN hpa
    have hsorted := stk_sorted hI
    rw [hsfull] at hsorted
    have hpv : O[pN]! < O[vN]! := by
      have := (List.pairwise_append.mp hsorted).2.1; simp at this; exact this
    omega
  case vc22.step.isFalse.isFalse.isTrue.post.success.isTrue.isFalse =>
    rename_i s0 h0 n0 m0 fr0 to0 r1 fr1 to1 t3 s1 hinv1 head0 target0 pos0 r head target s2 hcsr ord0 low0 ids0 it0 vis0 stk0 pref cur suff hr b ord1 x5 low1 x4 ids1 x3 it1 x2 vis1 x1 stk1 x0 now1 groups1 s hinv hc ord' low' now' vis' it' stk' b2 o2 y5 l2 y4 i2 y3 t2 y2 vs2 y1 sk2 y0 nw2 gr2 s3 hinv3 hne v hfin sk3 jp hroot r5 o5 z5 i5 vs5 gr5 hnemp p hlp s5 hinv5
    simp only [v, sk3, o5, z5, i5, vs5, gr5, p] at *
    simp only [o2, y5, l2, y4, i2, y3, t2, y2, vs2, y1, sk2, y0, nw2, gr2, head, target] at *
    obtain ⟨O, L, I, T, VS, SK, NW, GR⟩ := b2
    simp only at *
    simp at hinv3
    obtain ⟨h1, h2, hI, hall, hc'⟩ := hinv3
    have hne' : 0 < SK.size := by
      rcases Nat.eq_zero_or_pos SK.size with h0 | h0
      · simp [h0] at hne
      · exact h0
    obtain ⟨st, vN, hs, hback⟩ := top_split SK hne' (fun x hx => (hI.stk_range x hx).1)
    have hv : vN ∈ vl SK := by rw [hs]; simp
    have hvN := stk_range' hI hv
    have hva := (act_of_vis hI (stk_mem_vis hI hv)).2
    have hvvis := stk_mem_vis hI hv
    have hidx : (vl VS).idxOf vN < (vl VS).length := List.idxOf_lt_length_of_mem hvvis
    have hidxv : (vl VS)[(vl VS).idxOf vN] = vN := List.getElem_idxOf hidx
    have hnd := vis_nodup hI
    have hpop : vl SK.pop = st := by rw [vl_pop, hs]; simp
    simp only [hback, get, Int.toNat_natCast] at hfin ⊢
    have hfin' : ¬ T[vN]! < r.1[vN + 1]! := fun h => hfin (decide_eq_true h)
    simp only [hback, get, Int.toNat_natCast] at *
    have hroot' : L[vN]! = O[vN]! := of_decide_eq_true hroot
    have hrl : pref.length < N := by have := range_prefix_length hr; simp [n0] at this; omega
    obtain ⟨RO, RI, RV⟩ := r5
    simp only at *
    obtain ⟨hv5, hso5, hsi5, hof5, hif5, hc50, hc5⟩ := hinv5
    have hvl5 : vl RV = (vl VS).take ((vl VS).idxOf vN) := by simp only [vl, hv5, List.map_take]
    have hvr5 : ∀ x ∈ RV.toList, 0 ≤ x ∧ x < N := fun x hx => by
      rw [hv5] at hx; exact hI.vis_range x (List.mem_of_mem_take hx)
    have hGR : ((GR.toNat : Nat) : Int) = GR := by omega
    have hI' := step_root_finish hI hs hfin' hroot' hidx hidxv RO RI RV hso5 hsi5 hof5 (by rw [hGR]; exact hif5) hvl5 hvr5
    have hpotle : pot N r.1 RO T ≤ pot N r.1 O T := by omega
    refine ⟨⟨h1, by omega, by simpa [show (GR + 1).toNat = GR.toNat + 1 by omega] using hI', fun u hu => ?_, ?_⟩, ?_⟩
    · have := hall u hu
      have huN : u < N := by omega
      rw [hof5 u huN]; split <;> omega
    · simp only [Array.size_pop]
      generalize pot N r.1 RO T = P1 at *
      generalize pot N r.1 O T = P0 at *
      omega
    · simp only [Array.size_pop]
      generalize pot N r.1 RO T = P1 at *
      generalize pot N r.1 O T = P0 at *
      omega
  case vc23.step.isFalse.isFalse.isTrue.post.success.isFalse =>
    rename_i s0 h0 n0 m0 fr0 to0 r1 fr1 to1 t3 s1 hinv1 head0 target0 pos0 r head target s2 hcsr ord0 low0 ids0 it0 vis0 stk0 pref cur suff hr b ord1 x5 low1 x4 ids1 x3 it1 x2 vis1 x1 stk1 x0 now1 groups1 s hinv hc ord' low' now' vis' it' stk' b2 o2 y5 l2 y4 i2 y3 t2 y2 vs2 y1 sk2 y0 nw2 gr2 s3 hinv3 hne v hfin sk3 jp hroot r5 o5 z5 i5 vs5 gr5 hemp s5 hinv5
    simp only [v, sk3, o5, z5, i5, vs5, gr5] at *
    simp only [o2, y5, l2, y4, i2, y3, t2, y2, vs2, y1, sk2, y0, nw2, gr2, head, target] at *
    obtain ⟨O, L, I, T, VS, SK, NW, GR⟩ := b2
    simp only at *
    simp at hinv3
    obtain ⟨h1, h2, hI, hall, hc'⟩ := hinv3
    have hne' : 0 < SK.size := by
      rcases Nat.eq_zero_or_pos SK.size with h0 | h0
      · simp [h0] at hne
      · exact h0
    obtain ⟨st, vN, hs, hback⟩ := top_split SK hne' (fun x hx => (hI.stk_range x hx).1)
    have hv : vN ∈ vl SK := by rw [hs]; simp
    have hvN := stk_range' hI hv
    have hva := (act_of_vis hI (stk_mem_vis hI hv)).2
    have hvvis := stk_mem_vis hI hv
    have hidx : (vl VS).idxOf vN < (vl VS).length := List.idxOf_lt_length_of_mem hvvis
    have hidxv : (vl VS)[(vl VS).idxOf vN] = vN := List.getElem_idxOf hidx
    have hnd := vis_nodup hI
    have hpop : vl SK.pop = st := by rw [vl_pop, hs]; simp
    simp only [hback, get, Int.toNat_natCast] at hfin ⊢
    have hfin' : ¬ T[vN]! < r.1[vN + 1]! := fun h => hfin (decide_eq_true h)
    simp only [hback, get, Int.toNat_natCast] at *
    have hroot' : L[vN]! = O[vN]! := of_decide_eq_true hroot
    have hrl : pref.length < N := by have := range_prefix_length hr; simp [n0] at this; omega
    obtain ⟨RO, RI, RV⟩ := r5
    simp only at *
    obtain ⟨hv5, hso5, hsi5, hof5, hif5, hc50, hc5⟩ := hinv5
    have hvl5 : vl RV = (vl VS).take ((vl VS).idxOf vN) := by simp only [vl, hv5, List.map_take]
    have hvr5 : ∀ x ∈ RV.toList, 0 ≤ x ∧ x < N := fun x hx => by
      rw [hv5] at hx; exact hI.vis_range x (List.mem_of_mem_take hx)
    have hGR : ((GR.toNat : Nat) : Int) = GR := by omega
    have hI' := step_root_finish hI hs hfin' hroot' hidx hidxv RO RI RV hso5 hsi5 hof5 (by rw [hGR]; exact hif5) hvl5 hvr5
    have hpotle : pot N r.1 RO T ≤ pot N r.1 O T := by omega
    refine ⟨⟨h1, by omega, by simpa [show (GR + 1).toNat = GR.toNat + 1 by omega] using hI', fun u hu => ?_, ?_⟩, ?_⟩
    · have := hall u hu
      have huN : u < N := by omega
      rw [hof5 u huN]; split <;> omega
    · simp only [Array.size_pop]
      generalize pot N r.1 RO T = P1 at *
      generalize pot N r.1 O T = P0 at *
      omega
    · simp only [Array.size_pop]
      generalize pot N r.1 RO T = P1 at *
      generalize pot N r.1 O T = P0 at *
      omega
  case vc24.step.isFalse.isFalse.isFalse.isTrue.isTrue =>
    rename_i s0 h0 n0 m0 fr0 to0 r1 fr1 to1 t3 s1 hinv1 head0 target0 pos0 r head target s2 hcsr ord0 low0 ids0 it0 vis0 stk0 pref cur suff hr b ord1 x5 low1 x4 ids1 x3 it1 x2 vis1 x1 stk1 x0 now1 groups1 s hinv hc ord' low' now' vis' it' stk' b2 o2 y5 l2 y4 i2 y3 t2 y2 vs2 y1 sk2 y0 nw2 gr2 s3 hinv3 hne v hfin sk3 jp hnroot hnemp p hlp l5
    simp only [v, sk3, p, l5] at *
    simp only [o2, y5, l2, y4, i2, y3, t2, y2, vs2, y1, sk2, y0, nw2, gr2, head, target] at *
    obtain ⟨O, L, I, T, VS, SK, NW, GR⟩ := b2
    simp only at *
    simp at hinv3
    obtain ⟨h1, h2, hI, hall, hc'⟩ := hinv3
    have hne' : 0 < SK.size := by
      rcases Nat.eq_zero_or_pos SK.size with h0 | h0
      · simp [h0] at hne
      · exact h0
    obtain ⟨st, vN, hs, hback⟩ := top_split SK hne' (fun x hx => (hI.stk_range x hx).1)
    have hv : vN ∈ vl SK := by rw [hs]; simp
    have hvN := stk_range' hI hv
    have hva := (act_of_vis hI (stk_mem_vis hI hv)).2
    have hpop : vl SK.pop = st := by rw [vl_pop, hs]; simp
    simp only [hback, get, Int.toNat_natCast] at *
    have hfin' : ¬ T[vN]! < r.1[vN + 1]! := fun h => hfin (decide_eq_true h)
    have hlow : L[vN]! < O[vN]! := by
      have := hI.low_le vN hvN hva
      have h' : L[vN]! ≠ O[vN]! := fun e => hnroot (decide_eq_true e)
      omega
    have hst := nonroot_parent hI hs hlow
    have hnemp' : 0 < (vl SK.pop).length := by
      rw [vl_length]; rcases Nat.eq_zero_or_pos SK.pop.size with h0 | h0
      · simp [h0] at hnemp
      · exact h0
    obtain ⟨st2, pN, hs2, hback2⟩ := top_split SK.pop (by rw [← vl_length]; exact hnemp') (fun x hx => by
      simp only [Array.toList_pop] at hx; exact (hI.stk_range x (List.dropLast_subset _ hx)).1)
    simp only [hback2, get, Int.toNat_natCast] at *
    rw [hpop] at hs2
    have hsfull : vl SK = st2 ++ [pN, vN] := by rw [hs, hs2]; simp
    have hlp' : L[vN]! < L[pN]! := of_decide_eq_true hlp
    have hI' := step_finish hI hsfull hfin' hlow (L[vN]!) (Or.inl ⟨hlp', rfl⟩)
    refine ⟨⟨h1, h2, hI', hall, ?_⟩, ?_⟩
    · simp only [Array.size_pop]
      generalize pot N r.1 O T = P0 at *
      omega
    · simp only [Array.size_pop]
      generalize pot N r.1 O T = P0 at *
      omega
  case vc25.step.isFalse.isFalse.isFalse.isTrue.isFalse =>
    rename_i s0 h0 n0 m0 fr0 to0 r1 fr1 to1 t3 s1 hinv1 head0 target0 pos0 r head target s2 hcsr ord0 low0 ids0 it0 vis0 stk0 pref cur suff hr b ord1 x5 low1 x4 ids1 x3 it1 x2 vis1 x1 stk1 x0 now1 groups1 s hinv hc ord' low' now' vis' it' stk' b2 o2 y5 l2 y4 i2 y3 t2 y2 vs2 y1 sk2 y0 nw2 gr2 s3 hinv3 hne v hfin sk3 jp hnroot hnemp p hlp
    simp only [v, sk3, p] at *
    simp only [o2, y5, l2, y4, i2, y3, t2, y2, vs2, y1, sk2, y0, nw2, gr2, head, target] at *
    obtain ⟨O, L, I, T, VS, SK, NW, GR⟩ := b2
    simp only at *
    simp at hinv3
    obtain ⟨h1, h2, hI, hall, hc'⟩ := hinv3
    have hne' : 0 < SK.size := by
      rcases Nat.eq_zero_or_pos SK.size with h0 | h0
      · simp [h0] at hne
      · exact h0
    obtain ⟨st, vN, hs, hback⟩ := top_split SK hne' (fun x hx => (hI.stk_range x hx).1)
    have hv : vN ∈ vl SK := by rw [hs]; simp
    have hvN := stk_range' hI hv
    have hva := (act_of_vis hI (stk_mem_vis hI hv)).2
    have hpop : vl SK.pop = st := by rw [vl_pop, hs]; simp
    simp only [hback, get, Int.toNat_natCast] at *
    have hfin' : ¬ T[vN]! < r.1[vN + 1]! := fun h => hfin (decide_eq_true h)
    have hlow : L[vN]! < O[vN]! := by
      have := hI.low_le vN hvN hva
      have h' : L[vN]! ≠ O[vN]! := fun e => hnroot (decide_eq_true e)
      omega
    have hst := nonroot_parent hI hs hlow
    have hnemp' : 0 < (vl SK.pop).length := by
      rw [vl_length]; rcases Nat.eq_zero_or_pos SK.pop.size with h0 | h0
      · simp [h0] at hnemp
      · exact h0
    obtain ⟨st2, pN, hs2, hback2⟩ := top_split SK.pop (by rw [← vl_length]; exact hnemp') (fun x hx => by
      simp only [Array.toList_pop] at hx; exact (hI.stk_range x (List.dropLast_subset _ hx)).1)
    simp only [hback2, get, Int.toNat_natCast] at *
    rw [hpop] at hs2
    have hsfull : vl SK = st2 ++ [pN, vN] := by rw [hs, hs2]; simp
    have hlp' : ¬ L[vN]! < L[pN]! := fun h => hlp (decide_eq_true h)
    have hI' := step_finish hI hsfull hfin' hlow (L[pN]!) (Or.inr ⟨hlp', rfl⟩)
    rw [set_self] at hI'
    refine ⟨⟨h1, h2, hI', hall, ?_⟩, ?_⟩
    · simp only [Array.size_pop]
      generalize pot N r.1 O T = P0 at *
      omega
    · simp only [Array.size_pop]
      generalize pot N r.1 O T = P0 at *
      omega
  case vc26.step.isFalse.isFalse.isFalse.isFalse =>
    rename_i s0 h0 n0 m0 fr0 to0 r1 fr1 to1 t3 s1 hinv1 head0 target0 pos0 r head target s2 hcsr ord0 low0 ids0 it0 vis0 stk0 pref cur suff hr b ord1 x5 low1 x4 ids1 x3 it1 x2 vis1 x1 stk1 x0 now1 groups1 s hinv hc ord' low' now' vis' it' stk' b2 o2 y5 l2 y4 i2 y3 t2 y2 vs2 y1 sk2 y0 nw2 gr2 s3 hinv3 hne v hfin sk3 jp hnroot hemp
    simp only [v, sk3] at *
    simp only [o2, y5, l2, y4, i2, y3, t2, y2, vs2, y1, sk2, y0, nw2, gr2, head, target] at *
    obtain ⟨O, L, I, T, VS, SK, NW, GR⟩ := b2
    simp only at *
    simp at hinv3
    obtain ⟨h1, h2, hI, hall, hc'⟩ := hinv3
    have hne' : 0 < SK.size := by
      rcases Nat.eq_zero_or_pos SK.size with h0 | h0
      · simp [h0] at hne
      · exact h0
    obtain ⟨st, vN, hs, hback⟩ := top_split SK hne' (fun x hx => (hI.stk_range x hx).1)
    have hv : vN ∈ vl SK := by rw [hs]; simp
    have hvN := stk_range' hI hv
    have hva := (act_of_vis hI (stk_mem_vis hI hv)).2
    have hpop : vl SK.pop = st := by rw [vl_pop, hs]; simp
    simp only [hback, get, Int.toNat_natCast] at *
    have hfin' : ¬ T[vN]! < r.1[vN + 1]! := fun h => hfin (decide_eq_true h)
    have hlow : L[vN]! < O[vN]! := by
      have := hI.low_le vN hvN hva
      have h' : L[vN]! ≠ O[vN]! := fun e => hnroot (decide_eq_true e)
      omega
    have hst := nonroot_parent hI hs hlow
    exfalso
    apply hst
    have : SK.pop.size = 0 := by simpa using hemp
    rw [← hpop]; rw [← List.length_eq_zero_iff, vl_length]; exact this
  case vc31.post.success.post.success.post.success.pre =>
    rename_i s0 h0 n0 m0 fr0 to0 r1 fr1 to1 t3 s1 hinv1 head0 target0 pos0 r head target s2 hcsr ord0 low0 ids0 it0 vis0 stk0 rO z5 z4 idsF z3 z2 z1 z0 grF sO hO cnt0
    simp
  case vc30.step =>
    rename_i s0 h0 n0 m0 fr0 to0 r1 fr1 to1 t3 s1 hinv1 head0 target0 pos0 r head target s2 hcsr ord0 low0 ids0 it0 vis0 stk0 rO z5 z4 idsF z3 z2 z1 z0 grF sO hO cnt0 pref cur suff hr b s hinv cnt'
    simp at hinv ⊢; omega
  case vc33.post.success.post.success.post.success.post.success.pre =>
    rename_i s0 h0 n0 m0 fr0 to0 r1 fr1 to1 t3 s1 hinv1 head0 target0 pos0 r head target s2 hcsr ord0 low0 ids0 it0 vis0 stk0 rO z5 z4 idsF z3 z2 z1 z0 grF sO hO cnt0 rc s4 h4 res0
    simp
  case vc32.step =>
    rename_i s0 h0 n0 m0 fr0 to0 r1 fr1 to1 t3 s1 hinv1 head0 target0 pos0 r head target s2 hcsr ord0 low0 ids0 it0 vis0 stk0 rO z5 z4 idsF z3 z2 z1 z0 grF sO hO cnt0 rc s4 h4 res0 pref cur suff hr b s hinv
    simp at hinv ⊢; omega
  case vc35.post.success.post.success.post.success.post.success.post.success.pre =>
    rename_i s0 h0 n0 m0 fr0 to0 r1 fr1 to1 t3 s1 hinv1 head0 target0 pos0 r head target s2 hcsr ord0 low0 ids0 it0 vis0 stk0 rO z5 z4 idsF z3 z2 z1 z0 grF sO hO cnt0 rc s4 h4 res0 ru s5 h5
    simp only [res0, replicate]
    refine ⟨by simp, fun g hg => ?_, by simp⟩
    rw [getElem!_pos _ g (by simp; omega)]; simp
  case vc34.step =>
    rename_i s0 h0 n0 m0 fr0 to0 r1 fr1 to1 t3 s1 hinv1 head0 target0 pos0 r head target s2 hcsr ord0 low0 ids0 it0 vis0 stk0 rO z5 z4 idsF z3 z2 z1 z0 grF sO hO cnt0 rc s4 h4 res0 ru s5 h5 pref cur suff hr b s hinv res'
    simp only [res', z5, z4, idsF, z3, z2, z1, z0, grF] at *
    simp [range_length, n0] at hO
    obtain ⟨hO1, hO2, hI, hst, hall, hcO⟩ := hO
    have hasg := all_assigned hI hst hall
    have hcur := range_cursor hr
    have hlen := range_prefix_length hr
    simp only [n0] at hlen
    have hci : cur = (pref.length : Int) := by omega
    subst hci
    have hvN : pref.length < N := by simp at hlen; omega
    have hid := hI.asg_ids pref.length hvN (hasg _ hvN)
    simp at hinv
    obtain ⟨hb1, hb2, hb3⟩ := hinv
    obtain ⟨Oo, Lo, ID, To, Vo, So, Wo, G⟩ := rO
    simp only at *
    have hidx : 0 ≤ G - 1 - ID[pref.length]! ∧ G - 1 - ID[pref.length]! < G.toNat := by omega
    obtain ⟨k, hk⟩ : ∃ k : Nat, G - 1 - ID[pref.length]! = (k : Int) := ⟨_, (Int.toNat_of_nonneg hidx.1).symm⟩
    simp only [get, Int.toNat_natCast, hk]
    simp only [hk] at hidx
    have hkb : k < b.size := by omega
    refine ⟨by simp [hb1], fun g hg => ?_, by simp; omega⟩
    rw [set_get_gen _ _ _ _ hkb]
    simp only [List.length_append, List.length_singleton]
    rw [List.range_succ, List.filter_append, List.map_append]
    split
    · rename_i e; subst e
      simp [hb2 g (by omega), hk]
    · rename_i e
      have : ¬ (G - 1 - ID[pref.length]! = (g : Int)) := by rw [hk]; omega
      simp [hb2 g (by omega), this]
  case vc36.post.success.post.success.post.success.post.success.post.success.post.success =>
    rename_i s0 h0 n0 m0 fr0 to0 r1 fr1 to1 t3 s1 hinv1 head0 target0 pos0 r head target s2 hcsr ord0 low0 ids0 it0 vis0 stk0 rO z5 z4 idsF z3 z2 z1 z0 grF sO hO cnt0 rc s4 h4 res0 ru s5 h5 rr s6 h6
    simp only [z5, z4, idsF, z3, z2, z1, z0, grF] at *
    simp [range_length, n0] at hO
    obtain ⟨hO1, hO2, hI, hst, hall, hcO⟩ := hO
    have hasg := all_assigned hI hst hall
    simp [range_length, m0, size] at hinv1
    obtain ⟨hf1, hf2, hf3, hf4⟩ := hinv1
    simp only [n0, Int.toNat_natCast, fr1, to1] at hcsr
    obtain ⟨hs1, hhd, -, htg, hcc⟩ := hcsr
    obtain ⟨-, gm, -, gE, gh0, ghN⟩ := graph_facts N edges hE r1.1 r1.2 r.1 r.2.1 hf1 hf2 hf3 hs1 hhd htg
    simp [range_length, n0] at h6
    obtain ⟨hr1, hr2, hr3⟩ := h6
    simp [range_length, n0] at h4 h5
    simp only [t3, n0, m0, size, Int.toNat_natCast] at hcc
    obtain ⟨Oo, Lo, ID, To, Vo, So, Wo, G⟩ := rO
    simp only at *
    have hgN := groups_le hI
    have hidv : ∀ v < N, 0 ≤ ID[v]! ∧ ID[v]! < G.toNat := fun v hv => hI.asg_ids v hv (hasg v hv)
    refine ⟨fun v => (G - 1 - ID[v]!).toNat, fun v hv => ?_, fun g hg => ?_, fun u hu w hw => ?_, fun u w hadj => ?_,
      fun g hg => ?_, ?_⟩
    · dsimp only
      have := hidv v hv; rw [hr1]; omega
    · rw [hr1] at hg
      rw [hr2 g (by omega)]
      congr 1
      apply List.filter_congr
      intro v hv; simp at hv
      have := hidv v hv
      simp; omega
    · dsimp only
      rw [← reach_iff_path N edges r.1 r.2.1 hE gE hu, ← reach_iff_path N edges r.1 r.2.1 hE gE hw,
        ← hI.asg_scc u hu w hw (hasg u hu) (hasg w hw)]
      have := hidv u hu; have := hidv w hw
      omega
    · dsimp only
      obtain ⟨e, he, heq⟩ := hadj
      have := hE e he
      rw [heq] at this; simp at this
      have hu : u < N := by omega
      have hw : w < N := by omega
      have := hI.asg_topo u hu w hw (hasg u hu) ((gE u hu w).mpr ⟨e, he, heq⟩)
      have := hidv u hu; have := hidv w hw
      omega
    · rw [hr1] at hg
      obtain ⟨v, hv, -, hid⟩ := hI.asg_used (G.toNat - 1 - g) (by omega)
      refine ⟨v, hv, ?_⟩
      dsimp only
      omega
    · rw [hr1]
      have := hgN
      omega
  all_goals simp

end Proofs.Cpp.Scc
