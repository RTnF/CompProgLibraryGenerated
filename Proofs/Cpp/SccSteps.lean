import Proofs.Cpp.SccInv

/-! # The steps of Tarjan's algorithm in `scc` (library/graph/scc.hpp): roots, new and seen arcs, finishing a
vertex, and extracting a component at a root. -/

open Proofs.Cpp

namespace Proofs.Cpp.Scc

theorem set_self (v : Array Int) (i : Nat) : set v (i : Int) v[i]! = v := by
  unfold set
  by_cases h : i < v.size
  · simp [getElem!_pos v i h, Array.setIfInBounds, h]
  · simp [Array.set!, Array.setIfInBounds, h]

theorem stk_mem_vis {N : Nat} {head target ord low ids it vis stk : Array Int} {now groups : Nat}
    (h : Inv N head target ord low ids it vis stk now groups) {g : Nat} (hg : g ∈ vl stk) : g ∈ vl vis :=
  h.stk_sub.subset hg

theorem stk_range' {N : Nat} {head target ord low ids it vis stk : Array Int} {now groups : Nat}
    (h : Inv N head target ord low ids it vis stk now groups) {g : Nat} (hg : g ∈ vl stk) : g < N := by
  simp only [vl, List.mem_map] at hg
  obtain ⟨x, hx, rfl⟩ := hg
  have := h.stk_range x hx; omega

theorem act_of_vis {N : Nat} {head target ord low ids it vis stk : Array Int} {now groups : Nat}
    (h : Inv N head target ord low ids it vis stk now groups) {g : Nat} (hg : g ∈ vl vis) : g < N ∧ Act N ord g := by
  have hgN : g < N := by
    simp only [vl, List.mem_map] at hg
    obtain ⟨x, hx, rfl⟩ := hg
    have := h.vis_range x hx; omega
  exact ⟨hgN, (h.vis_mem g hgN).mpr hg⟩

/-- Step C: the arc `it[v]` of the top `v` leads to a visited `w`; `low[v]` becomes `L`. -/
theorem step_seen {N : Nat} {head target ord low ids it vis stk : Array Int} {now groups : Nat}
    (h : Inv N head target ord low ids it vis stk now groups) {v : Nat} (hv : v ∈ vl stk)
    (hit : it[v]! < head[v + 1]!) {w : Nat} (hw : target[(it[v]!).toNat]! = (w : Int)) (hwN : w < N)
    (hseen : ord[w]! ≠ -1) (L : Int)
    (hL : (ord[w]! < low[v]! ∧ L = ord[w]!) ∨ (¬ ord[w]! < low[v]! ∧ L = low[v]!)) :
    Inv N head target ord (set low (v : Int) L) ids (set it (v : Int) (it[v]! + 1)) vis stk now groups := by
  have hvN := stk_range' h hv
  have hvact := (act_of_vis h (stk_mem_vis h hv)).2
  have hgr := h.it_gray v hv
  have hlv : L ≤ low[v]! := by rcases hL with ⟨h1, rfl⟩ | ⟨_, rfl⟩ <;> omega
  have hlo : ∀ u, (set low (v : Int) L)[u]! = if u = v then L else low[u]! :=
    fun u => set_get_int low v L u (by rw [h.szl]; exact hvN)
  have hio : ∀ u, (set it (v : Int) (it[v]! + 1))[u]! = if u = v then it[v]! + 1 else it[u]! :=
    fun u => set_get_int it v _ u (by rw [h.szt]; exact hvN)
  have hh0 := h.head_nonneg v (by omega)
  have hE : E head target v w := ⟨(it[v]!).toNat, by omega, by omega, by rw [← hw]⟩
  refine { h with
    szl := (by simp [h.szl])
    szt := (by simp [h.szt])
    it_gray := ?_
    it_fin := ?_
    scanned := ?_
    low_le := ?_
    low_fin := ?_
    low_wit := ?_
    prop := ?_ }
  · intro g hg; rw [hio]
    have := h.it_gray g hg
    split
    · subst g; omega
    · exact this
  · intro u hu ho hns; rw [hio]
    split
    · subst u; exact absurd hv hns
    · exact h.it_fin u hu ho hns
  · intro u hu ho k h1 h2
    rw [hio] at h2; rw [hlo]
    split
    · subst u
      rcases Nat.lt_or_ge k (it[v]!).toNat with hk | hk
      · have := h.scanned v hu ho k h1 (by omega)
        exact ⟨this.1, fun ha => le_trans hlv (this.2 ha)⟩
      · have hk' : k = (it[v]!).toNat := by omega
        subst hk'
        rw [hw]; simp only [Int.toNat_natCast]
        refine ⟨hseen, fun _ => ?_⟩
        rcases hL with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;> omega
    · rename_i hne; rw [if_neg hne] at h2; exact h.scanned u hu ho k h1 h2
  · intro u hu ha; rw [hlo]; split
    · subst u; have := h.low_le v hu ha; omega
    · exact h.low_le u hu ha
  · intro u hu ha hns; rw [hlo]; split
    · subst u; exact absurd hv hns
    · exact h.low_fin u hu ha hns
  · intro u hu ha; rw [hlo]; split
    · subst u
      rcases hL with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
      · have hwa : Act N ord w := by
          have := h.ord_range w hwN; have := h.low_le v hu ha; unfold Act at ha ⊢; omega
        exact ⟨w, hwN, hwa, rfl, Reach.single hE⟩
      · exact h.low_wit v hu ha
    · exact h.low_wit u hu ha
  · intro u hu ha hns g hg hlt hnear
    rw [hlo, hlo]
    have := h.prop u hu ha hns g hg hlt hnear
    have hu' : u ≠ v := fun e => hns (e ▸ hv)
    rw [if_neg hu']
    by_cases hg' : g = v
    · rw [if_pos hg']; subst hg'; omega
    · rw [if_neg hg']; exact this

theorem stk_sorted {N : Nat} {head target ord low ids it vis stk : Array Int} {now groups : Nat}
    (h : Inv N head target ord low ids it vis stk now groups) : (vl stk).Pairwise (fun a b => ord[a]! < ord[b]!) :=
  h.vis_sorted.sublist h.stk_sub

theorem top_max {N : Nat} {head target ord low ids it vis stk : Array Int} {now groups : Nat}
    (h : Inv N head target ord low ids it vis stk now groups) {s : List Nat} {v : Nat} (hs : vl stk = s ++ [v])
    {g : Nat} (hg : g ∈ vl stk) : ord[g]! ≤ ord[v]! := by
  have hp := stk_sorted h
  rw [hs] at hp hg
  rcases List.mem_append.mp hg with hg | hg
  · exact le_of_lt ((List.pairwise_append.mp hp).2.2 g hg v (by simp))
  · simp at hg; subst hg; exact le_refl _

theorem count_lt (N : Nat) (p : Nat → Bool) (w : Nat) (hw : w < N) (hp : p w = false) :
    ((List.range N).filter p).length < N := by
  have := (List.length_filter_lt_length_iff_exists (p := p) (l := List.range N)).mpr
    ⟨w, List.mem_range.mpr hw, by simp [hp]⟩
  simpa using this

theorem count_set (N : Nat) (a : Array Int) (w : Nat) (hw : w < N) (ha : a.size = N) (x : Int) :
    ((List.range N).filter (fun v => decide ((set a (w : Int) x)[v]! ≠ -1))).length + (if a[w]! ≠ -1 then 1 else 0) =
    ((List.range N).filter (fun v => decide (a[v]! ≠ -1))).length + (if x ≠ -1 then 1 else 0) := by
  have e : List.range N = List.range w ++ w :: (List.range (N - w - 1)).map (w + 1 + ·) := by
    rw [show N = (w + 1) + (N - w - 1) by omega, List.range_add, List.range_succ]
    simp only [List.append_assoc, List.singleton_append]
    simp only [show w + 1 + (N - w - 1) - w - 1 = N - w - 1 by omega]
  have hs : ∀ v, (set a (w : Int) x)[v]! = if v = w then x else a[v]! :=
    fun v => set_get_int a w x v (by omega)
  rw [e]
  simp only [List.filter_append, List.filter_cons, List.length_append, hs, if_pos rfl]
  have h1 : (List.range w).filter (fun v => decide ((if v = w then x else a[v]!) ≠ -1)) =
      (List.range w).filter (fun v => decide (a[v]! ≠ -1)) := by
    apply List.filter_congr; intro v hv; simp at hv; simp [show v ≠ w by omega]
  have h2 : ((List.range (N - w - 1)).map (w + 1 + ·)).filter (fun v => decide ((if v = w then x else a[v]!) ≠ -1)) =
      ((List.range (N - w - 1)).map (w + 1 + ·)).filter (fun v => decide (a[v]! ≠ -1)) := by
    apply List.filter_congr; intro v hv; simp at hv; obtain ⟨b, _, rfl⟩ := hv; simp [show w + 1 + b ≠ w by omega]
  rw [h1, h2]
  by_cases h3 : a[w]! = -1 <;> by_cases h4 : x = -1 <;> simp [h3, h4] <;> omega

theorem act_lt_now {N : Nat} {head target ord low ids it vis stk : Array Int} {now groups : Nat}
    (h : Inv N head target ord low ids it vis stk now groups) {u : Nat} (hu : u < N) (ha : Act N ord u) :
    ord[u]! < now := by
  have := h.ord_range u hu; unfold Act at ha; have := h.now_le; omega

/-- Step B: the arc `it[v]` of the top `v` leads to the white `w`, which is discovered. -/
theorem step_new {N : Nat} {head target ord low ids it vis stk : Array Int} {now groups : Nat}
    (h : Inv N head target ord low ids it vis stk now groups) {s : List Nat} {v : Nat} (hs : vl stk = s ++ [v])
    (hit : it[v]! < head[v + 1]!) {w : Nat} (hw : target[(it[v]!).toNat]! = (w : Int)) (hwN : w < N)
    (hwhite : ord[w]! = -1) :
    now < N ∧
    Inv N head target (set ord (w : Int) (now : Int)) (set low (w : Int) (now : Int)) ids
      (set (set it (v : Int) (it[v]! + 1)) (w : Int) head[w]!) (vis.push (w : Int)) (stk.push (w : Int))
      (now + 1) groups := by
  have hv : v ∈ vl stk := by rw [hs]; simp
  have hvN := stk_range' h hv
  have hvact := (act_of_vis h (stk_mem_vis h hv)).2
  have hgr := h.it_gray v hv
  have hh0 := h.head_nonneg v (by omega)
  have hE : E head target v w := ⟨(it[v]!).toNat, by omega, by omega, by rw [← hw]⟩
  have hnow : now < N := by
    rw [h.now_cnt]; exact count_lt N _ w hwN (by simp [hwhite])
  have hwv : w ≠ v := by intro e; subst e; unfold Act at hvact; omega
  have hwnv : w ∉ vl vis := fun hm => by have := (act_of_vis h hm).2; unfold Act at this; omega
  have hwns : w ∉ vl stk := fun hm => hwnv (stk_mem_vis h hm)
  have hord : ∀ u, (set ord (w : Int) (now : Int))[u]! = if u = w then (now : Int) else ord[u]! :=
    fun u => set_get_int ord w _ u (by rw [h.szo]; exact hwN)
  have hlo : ∀ u, (set low (w : Int) (now : Int))[u]! = if u = w then (now : Int) else low[u]! :=
    fun u => set_get_int low w _ u (by rw [h.szl]; exact hwN)
  have hio : ∀ u, (set (set it (v : Int) (it[v]! + 1)) (w : Int) head[w]!)[u]! =
      if u = w then head[w]! else if u = v then it[v]! + 1 else it[u]! := by
    intro u
    rw [set_get_int _ w _ u (by simp [h.szt]; exact hwN), set_get_int it v _ u (by rw [h.szt]; exact hvN)]
  have hact : ∀ u, Act N (set ord (w : Int) (now : Int)) u ↔ (u = w ∨ Act N ord u) := by
    intro u; unfold Act; rw [hord]
    by_cases e : u = w
    · subst e; simp [hwhite]; omega
    · simp [e]
  have hvs : vl (stk.push (w : Int)) = vl stk ++ [w] := vl_push stk w
  have hvv : vl (vis.push (w : Int)) = vl vis ++ [w] := vl_push vis w
  refine ⟨hnow, ?_⟩
  refine { h with
    szo := (by simp [h.szo])
    szl := (by simp [h.szl])
    szt := (by simp [h.szt])
    ord_range := ?_
    now_le := (by omega)
    vis_range := ?_
    stk_range := ?_
    vis_sorted := ?_
    vis_mem := ?_
    stk_sub := ?_
    stk_edge := ?_
    it_gray := ?_
    it_fin := ?_
    scanned := ?_
    low_le := ?_
    low_fin := ?_
    low_wit := ?_
    prop := ?_
    gray_reach := ?_
    asg_closed := ?_
    asg_ids := ?_
    asg_scc := ?_
    asg_topo := ?_
    asg_used := ?_
    now_cnt := ?_
    phase_stk := ?_
    phase_empty := ?_ }
  · intro u hu; rw [hord]; split
    · right; left; omega
    · have := h.ord_range u hu; omega
  · intro x hx; simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact h.vis_range x hx
    · omega
  · intro x hx; simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact h.stk_range x hx
    · omega
  · rw [hvv]
    refine List.pairwise_append.mpr ⟨?_, by simp, ?_⟩
    · refine h.vis_sorted.imp_of_mem (fun {a b} ha hb hab => ?_)
      have hna : a ≠ w := fun e => hwnv (e ▸ ha)
      have hnb : b ≠ w := fun e => hwnv (e ▸ hb)
      rw [hord, hord, if_neg hna, if_neg hnb]; exact hab
    · intro a ha b hb
      simp at hb; subst hb
      have hna : a ≠ b := fun e => hwnv (e ▸ ha)
      rw [hord, hord, if_neg hna, if_pos rfl]
      have := act_of_vis h ha
      exact act_lt_now h this.1 this.2
  · intro u hu; rw [hact, hvv, List.mem_append, List.mem_singleton, h.vis_mem u hu]; tauto
  · rw [hvs, hvv]; exact List.Sublist.append h.stk_sub (List.Sublist.refl _)
  · intro k hk
    revert hk; simp only [hvs]; intro hk
    simp only [List.length_append, List.length_singleton] at hk
    rcases Nat.lt_or_ge (k + 1) (vl stk).length with hk' | hk'
    · rw [List.getElem_append_left (by omega), List.getElem_append_left hk']
      exact h.stk_edge k hk'
    · have hk2 : k + 1 = (vl stk).length := by omega
      rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
      simp only [show k + 1 - (vl stk).length = 0 by omega, List.getElem_cons_zero]
      have : (vl stk)[k] = v := by
        have e := congrArg (fun l => l[k]?) hs
        rw [List.getElem?_eq_getElem (by omega)] at e
        rw [List.getElem?_append_right (by have := congrArg List.length hs; simp at this; omega)] at e
        simp [show k - s.length = 0 by have := congrArg List.length hs; simp at this; omega] at e
        exact e
      rw [this]; exact hE
  · intro g hg; rw [hvs] at hg; rw [hio]
    rcases List.mem_append.mp hg with hg | hg
    · have hgw : g ≠ w := fun e => hwns (e ▸ hg)
      rw [if_neg hgw]
      have := h.it_gray g hg
      split
      · subst g; omega
      · exact this
    · simp at hg; subst hg; simp; exact h.head_mono g hwN
  · intro u hu ho hns
    rw [hvs] at hns
    have huw : u ≠ w := fun e => hns (by simp [e])
    have hus : u ∉ vl stk := fun hm => hns (List.mem_append_left _ hm)
    have huv : u ≠ v := fun e => hus (e ▸ hv)
    rw [hord, if_neg huw] at ho
    rw [hio, if_neg huw, if_neg huv]
    exact h.it_fin u hu ho hus
  · intro u hu ho k h1 h2
    rw [hio] at h2
    rw [hord, hlo]
    by_cases huw : u = w
    · rw [if_pos huw] at h2; subst huw; omega
    · rw [if_neg huw] at h2 ⊢
      rw [hord] at ho; rw [if_neg huw] at ho
      by_cases huv : u = v
      · subst huv
        rw [if_pos rfl] at h2
        rcases Nat.lt_or_ge k (it[u]!).toNat with hk | hk
        · have := h.scanned u hu ho k h1 (by omega)
          have htw : (target[k]!).toNat ≠ w := fun e => by rw [e] at this; exact this.1 hwhite
          rw [if_neg htw]
          refine ⟨this.1, fun ha => ?_⟩
          rw [hact] at ha
          exact this.2 (ha.resolve_left htw)
        · have hk' : k = (it[u]!).toNat := by omega
          subst hk'
          rw [hw]; simp only [Int.toNat_natCast, if_pos rfl, ite_true]
          refine ⟨by omega, fun _ => ?_⟩
          have := h.low_le u hu hvact; have := act_lt_now h hu hvact; omega
      · rw [if_neg huv] at h2
        have := h.scanned u hu ho k h1 h2
        have htw : (target[k]!).toNat ≠ w := fun e => by rw [e] at this; exact this.1 hwhite
        rw [if_neg htw]
        refine ⟨this.1, fun ha => ?_⟩
        rw [hact] at ha
        exact this.2 (ha.resolve_left htw)
  · intro u hu ha; rw [hlo, hord]; split
    · omega
    · rename_i huw; rw [hact] at ha; exact h.low_le u hu (ha.resolve_left huw)
  · intro u hu ha hns; rw [hlo, hord]
    rw [hvs] at hns
    have huw : u ≠ w := fun e => hns (by simp [e])
    rw [if_neg huw, if_neg huw]
    rw [hact] at ha
    exact h.low_fin u hu (ha.resolve_left huw) (fun hm => hns (List.mem_append_left _ hm))
  · intro u hu ha; rw [hlo]
    by_cases huw : u = w
    · subst huw; refine ⟨u, hu, ha, by rw [hord, if_pos rfl, if_pos rfl], Reach.refl _⟩
    · rw [if_neg huw]
      rw [hact] at ha
      obtain ⟨x, hx, hxa, hxo, hr⟩ := h.low_wit u hu (ha.resolve_left huw)
      have hxw : x ≠ w := fun e => by unfold Act at hxa; rw [e] at hxa; omega
      exact ⟨x, hx, (hact x).mpr (Or.inr hxa), by rw [hord, if_neg hxw]; exact hxo, hr⟩
  · intro u hu ha hns g hg hlt hnear
    rw [hvs] at hns hg
    have huw : u ≠ w := fun e => hns (by simp [e])
    have hus : u ∉ vl stk := fun hm => hns (List.mem_append_left _ hm)
    rw [hact] at ha
    have ha' := ha.resolve_left huw
    simp only [hord, if_neg huw] at hlt hnear
    rw [hlo, hlo, if_neg huw]
    rcases List.mem_append.mp hg with hg1 | hg1
    · have hgw : g ≠ w := fun e => hwns (e ▸ hg1)
      simp only [if_neg hgw] at hlt
      rw [if_neg hgw]
      exact h.prop u hu ha' hus g hg1 hlt (fun g' hg' h' => by
        have hg'w : g' ≠ w := fun e => hwns (e ▸ hg')
        have := hnear g' (by rw [hvs]; exact List.mem_append_left _ hg') (by rw [if_neg hg'w]; exact h')
        rwa [if_neg hg'w, if_neg hgw] at this)
    · simp at hg1; subst hg1
      simp only [if_pos rfl, ite_true] at hlt
      have := act_lt_now h hu ha'; omega
  · intro g hg u hu ha hle
    rw [hvs] at hg
    rw [hact] at ha
    rcases List.mem_append.mp hg with hg1 | hg1
    · have hgw : g ≠ w := fun e => hwns (e ▸ hg1)
      rw [hord, if_neg hgw] at hle
      by_cases huw : u = w
      · subst huw
        have hgv := top_max h hs hg1
        exact (h.gray_reach g hg1 v hvN hvact hgv).trans (Reach.single hE)
      · rw [hord, if_neg huw] at hle
        exact h.gray_reach g hg1 u hu (ha.resolve_left huw) hle
    · simp at hg1; subst hg1
      by_cases huw : u = g
      · subst huw; exact Reach.refl _
      · rw [hord, hord, if_pos rfl, if_neg huw] at hle
        have := act_lt_now h hu (ha.resolve_left huw); omega
  · intro u hu ho y hy he
    have huw : u ≠ w := fun e => by rw [hord, if_pos e] at ho; omega
    rw [hord, if_neg huw] at ho
    have := h.asg_closed u hu ho y hy he
    have hyw : y ≠ w := fun e => by rw [e] at this; omega
    rw [hord, if_neg hyw]; exact this
  · intro u hu ho
    have huw : u ≠ w := fun e => by rw [hord, if_pos e] at ho; omega
    rw [hord, if_neg huw] at ho; exact h.asg_ids u hu ho
  · intro u hu x hx hou hox
    have huw : u ≠ w := fun e => by rw [hord, if_pos e] at hou; omega
    have hxw : x ≠ w := fun e => by rw [hord, if_pos e] at hox; omega
    rw [hord, if_neg huw] at hou; rw [hord, if_neg hxw] at hox
    exact h.asg_scc u hu x hx hou hox
  · intro u hu y hy ho he
    have huw : u ≠ w := fun e => by rw [hord, if_pos e] at ho; omega
    rw [hord, if_neg huw] at ho; exact h.asg_topo u hu y hy ho he
  · intro g hg
    obtain ⟨u, hu, ho, hi⟩ := h.asg_used g hg
    have huw : u ≠ w := fun e => by rw [e] at ho; omega
    exact ⟨u, hu, by rw [hord, if_neg huw]; exact ho, hi⟩
  · have := count_set N ord w hwN h.szo (now : Int)
    rw [hwhite, if_neg (by simp), if_pos (by omega)] at this
    have hc := h.now_cnt; omega
  · intro hl u hu ha
    revert hl; simp only [hvs]; intro hl
    have hl0 : 0 < (vl stk).length := List.length_pos_of_mem hv
    rw [List.getElem_append_left hl0]
    have hg0 : (vl stk)[0] ≠ w := fun e => hwns (e ▸ List.getElem_mem hl0)
    rw [hord, if_neg hg0]
    rw [hact] at ha
    by_cases huw : u = w
    · subst huw; rw [hord, if_pos rfl]
      have := act_of_vis h (stk_mem_vis h (List.getElem_mem hl0))
      have := act_lt_now h this.1 this.2; omega
    · rw [hord, if_neg huw]; exact h.phase_stk hl0 u hu (ha.resolve_left huw)
  · intro hl; rw [hvs] at hl; simp at hl

/-- Step A: a white root `r` starts a new DFS (both stacks empty). -/
theorem step_root {N : Nat} {head target ord low ids it vis stk : Array Int} {now groups : Nat}
    (h : Inv N head target ord low ids it vis stk now groups) (hstk : vl stk = []) {r : Nat} (hrN : r < N)
    (hwhite : ord[r]! = -1) :
    now < N ∧
    Inv N head target (set ord (r : Int) (now : Int)) (set low (r : Int) (now : Int)) ids
      (set it (r : Int) head[r]!) (vis.push (r : Int)) (stk.push (r : Int)) (now + 1) groups := by
  have hvis := h.phase_empty hstk
  have hnow : now < N := by
    rw [h.now_cnt]; exact count_lt N _ r hrN (by simp [hwhite])
  have hnoact : ∀ u < N, ¬ Act N ord u := fun u hu ha => by
    have := (h.vis_mem u hu).mp ha; rw [hvis] at this; simp at this
  have hord : ∀ u, (set ord (r : Int) (now : Int))[u]! = if u = r then (now : Int) else ord[u]! :=
    fun u => set_get_int ord r _ u (by rw [h.szo]; exact hrN)
  have hlo : ∀ u, (set low (r : Int) (now : Int))[u]! = if u = r then (now : Int) else low[u]! :=
    fun u => set_get_int low r _ u (by rw [h.szl]; exact hrN)
  have hio : ∀ u, (set it (r : Int) head[r]!)[u]! = if u = r then head[r]! else it[u]! :=
    fun u => set_get_int it r _ u (by rw [h.szt]; exact hrN)
  have hact : ∀ u, u < N → (Act N (set ord (r : Int) (now : Int)) u ↔ u = r) := by
    intro u hu; unfold Act; rw [hord]
    by_cases e : u = r
    · subst e; simp; omega
    · simp only [e, if_false, iff_false]; exact hnoact u hu
  have hvs : vl (stk.push (r : Int)) = [r] := by rw [vl_push, hstk]; rfl
  have hvv : vl (vis.push (r : Int)) = [r] := by rw [vl_push, hvis]; rfl
  refine ⟨hnow, ?_⟩
  refine { h with
    szo := (by simp [h.szo])
    szl := (by simp [h.szl])
    szt := (by simp [h.szt])
    ord_range := ?_
    now_le := (by omega)
    vis_range := ?_
    stk_range := ?_
    vis_sorted := (by rw [hvv]; simp)
    vis_mem := ?_
    stk_sub := (by rw [hvs, hvv])
    stk_edge := ?_
    it_gray := ?_
    it_fin := ?_
    scanned := ?_
    low_le := ?_
    low_fin := ?_
    low_wit := ?_
    prop := ?_
    gray_reach := ?_
    asg_closed := ?_
    asg_ids := ?_
    asg_scc := ?_
    asg_topo := ?_
    asg_used := ?_
    now_cnt := ?_
    phase_stk := ?_
    phase_empty := ?_ }
  · intro u hu; rw [hord]; split
    · right; left; omega
    · have := h.ord_range u hu; omega
  · intro x hx; have : x ∈ (vis.push (r : Int)).toList := hx
    simp [show vis.toList = [] by simpa [vl] using hvis] at this; omega
  · intro x hx; have : x ∈ (stk.push (r : Int)).toList := hx
    simp [show stk.toList = [] by simpa [vl] using hstk] at this; omega
  · intro u hu; rw [hact u hu, hvv]; simp
  · intro k hk; revert hk; simp only [hvs]; intro hk; simp at hk
  · intro g hg; rw [hvs] at hg; simp at hg; subst hg
    rw [hio, if_pos rfl]; exact ⟨le_refl _, h.head_mono g hrN⟩
  · intro u hu ho hns
    rw [hvs] at hns
    have hur : u ≠ r := fun e => hns (by simp [e])
    rw [hord, if_neg hur] at ho
    rw [hio, if_neg hur]
    exact h.it_fin u hu ho (by rw [hstk]; simp)
  · intro u hu ho k h1 h2
    rw [hio] at h2
    by_cases hur : u = r
    · rw [if_pos hur] at h2; subst hur; omega
    · rw [if_neg hur] at h2
      rw [hord, if_neg hur] at ho
      have := h.scanned u hu ho k h1 h2
      have htr : (target[k]!).toNat ≠ r := fun e => by rw [e] at this; exact this.1 hwhite
      rw [hord, if_neg htr, hlo, if_neg hur]
      refine ⟨this.1, fun ha => ?_⟩
      have hiu : it[u]! ≤ head[u + 1]! := by
        by_cases hs : u ∈ vl stk
        · rw [hstk] at hs; simp at hs
        · rw [h.it_fin u hu ho hs]
      have htN : (target[k]!).toNat < N := (h.tgt u hu k h1 (by omega)).2
      exact absurd ((hact _ htN).mp ha) htr
  · intro u hu ha; rw [hact u hu] at ha; subst ha; rw [hlo, hord]; simp
  · intro u hu ha hns; rw [hact u hu] at ha; subst ha; rw [hvs] at hns; simp at hns
  · intro u hu ha; rw [hact u hu] at ha; subst ha
    exact ⟨u, hu, (hact u hu).mpr rfl, by rw [hord, hlo]; simp, Reach.refl _⟩
  · intro u hu ha hns; rw [hact u hu] at ha; subst ha; rw [hvs] at hns; simp at hns
  · intro g hg u hu ha _
    rw [hvs] at hg; simp at hg; subst hg
    rw [hact u hu] at ha; subst ha; exact Reach.refl _
  · intro u hu ho y hy he
    have hur : u ≠ r := fun e => by rw [hord, if_pos e] at ho; omega
    rw [hord, if_neg hur] at ho
    have := h.asg_closed u hu ho y hy he
    have hyr : y ≠ r := fun e => by rw [e] at this; omega
    rw [hord, if_neg hyr]; exact this
  · intro u hu ho
    have hur : u ≠ r := fun e => by rw [hord, if_pos e] at ho; omega
    rw [hord, if_neg hur] at ho; exact h.asg_ids u hu ho
  · intro u hu x hx hou hox
    have hur : u ≠ r := fun e => by rw [hord, if_pos e] at hou; omega
    have hxr : x ≠ r := fun e => by rw [hord, if_pos e] at hox; omega
    rw [hord, if_neg hur] at hou; rw [hord, if_neg hxr] at hox
    exact h.asg_scc u hu x hx hou hox
  · intro u hu y hy ho he
    have hur : u ≠ r := fun e => by rw [hord, if_pos e] at ho; omega
    rw [hord, if_neg hur] at ho; exact h.asg_topo u hu y hy ho he
  · intro g hg
    obtain ⟨u, hu, ho, hi⟩ := h.asg_used g hg
    have hur : u ≠ r := fun e => by rw [e] at ho; omega
    exact ⟨u, hu, by rw [hord, if_neg hur]; exact ho, hi⟩
  · have := count_set N ord r hrN h.szo (now : Int)
    rw [hwhite, if_neg (by simp), if_pos (by omega)] at this
    have hc := h.now_cnt; omega
  · intro hl u hu ha
    revert hl; simp only [hvs]; intro hl
    rw [hact u hu] at ha; subst ha; simp
  · intro hl; rw [hvs] at hl; simp at hl

theorem pairwise_lt_inj {f : Nat → Int} : ∀ {l : List Nat}, l.Pairwise (fun a b => f a < f b) →
    ∀ {a b : Nat}, a ∈ l → b ∈ l → f a = f b → a = b
  | [], _, _, _, ha, _, _ => by simp at ha
  | x :: l, hp, a, b, ha, hb, he => by
    rw [List.pairwise_cons] at hp
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · have := hp.1 b hb'; omega
    · have := hp.1 a ha'; omega
    · exact pairwise_lt_inj hp.2 ha' hb' he

theorem ord_inj {N : Nat} {head target ord low ids it vis stk : Array Int} {now groups : Nat}
    (h : Inv N head target ord low ids it vis stk now groups) {a b : Nat} (ha : a < N) (hb : b < N)
    (haa : Act N ord a) (hba : Act N ord b) (he : ord[a]! = ord[b]!) : a = b :=
  pairwise_lt_inj h.vis_sorted ((h.vis_mem a ha).mp haa) ((h.vis_mem b hb).mp hba) he

/-- The top of a call stack of length at least two is not the root: its parent is below it. -/
theorem nonroot_parent {N : Nat} {head target ord low ids it vis stk : Array Int} {now groups : Nat}
    (h : Inv N head target ord low ids it vis stk now groups) {s : List Nat} {v : Nat} (hs : vl stk = s ++ [v])
    (hlow : low[v]! < ord[v]!) : s ≠ [] := by
  intro hnil
  have hv : v ∈ vl stk := by rw [hs]; simp
  have hvN := stk_range' h hv
  have hva := (act_of_vis h (stk_mem_vis h hv)).2
  obtain ⟨x, hx, hxa, hxo, _⟩ := h.low_wit v hvN hva
  have h0 : 0 < (vl stk).length := by rw [hs]; simp
  have := h.phase_stk h0 x hx hxa
  have e : (vl stk)[0] = v := by simp [hs, hnil]
  rw [e] at this; omega

/-- Step D, not a root: the top `v` is finished with `low[v] < ord[v]`; its parent `p` takes the minimum. -/
theorem step_finish {N : Nat} {head target ord low ids it vis stk : Array Int} {now groups : Nat}
    (h : Inv N head target ord low ids it vis stk now groups) {s : List Nat} {v p : Nat} (hs : vl stk = s ++ [p, v])
    (hdone : ¬ it[v]! < head[v + 1]!) (hlow : low[v]! < ord[v]!) (L : Int)
    (hL : (low[v]! < low[p]! ∧ L = low[v]!) ∨ (¬ low[v]! < low[p]! ∧ L = low[p]!)) :
    Inv N head target ord (set low (p : Int) L) ids it vis stk.pop now groups := by
  have hv : v ∈ vl stk := by rw [hs]; simp
  have hp : p ∈ vl stk := by rw [hs]; simp
  have hvN := stk_range' h hv
  have hpN := stk_range' h hp
  have hva := (act_of_vis h (stk_mem_vis h hv)).2
  have hpa := (act_of_vis h (stk_mem_vis h hp)).2
  have hit : it[v]! = head[v + 1]! := by have := h.it_gray v hv; omega
  have hpop : vl stk.pop = s ++ [p] := by rw [vl_pop, hs]; simp
  have hsorted := stk_sorted h
  rw [hs] at hsorted
  have hpv : ord[p]! < ord[v]! := by
    have := (List.pairwise_append.mp hsorted).2.1
    simp at this; exact this
  have hpmax : ∀ g ∈ s ++ [p], ord[g]! ≤ ord[p]! := by
    intro g hg
    have := (List.pairwise_append.mp (show (s ++ [p] ++ [v]).Pairwise _ by simpa using hsorted))
    rcases List.mem_append.mp hg with hg | hg
    · have h2 := (List.pairwise_append.mp this.1).2.2 g hg p (by simp); omega
    · simp at hg; subst hg; exact le_refl _
  have hEpv : E head target p v := by
    have := h.stk_edge s.length (by rw [hs]; simp)
    simpa [hs] using this
  have hLle : L ≤ low[p]! := by rcases hL with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
  have hLv : L ≤ low[v]! := by rcases hL with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
  have hlo : ∀ u, (set low (p : Int) L)[u]! = if u = p then L else low[u]! :=
    fun u => set_get_int low p L u (by rw [h.szl]; exact hpN)
  have hvp : v ≠ p := fun e => by subst e; omega
  have hmem : ∀ g, g ∈ vl stk.pop → g ∈ vl stk := by
    intro g hg; rw [hpop] at hg; rw [hs]
    rcases List.mem_append.mp hg with hg | hg
    · exact List.mem_append_left _ hg
    · simp at hg; subst hg; simp
  refine { h with
    szl := (by simp [h.szl])
    stk_range := ?_
    stk_sub := ?_
    stk_edge := ?_
    it_gray := fun g hg => h.it_gray g (hmem g hg)
    it_fin := ?_
    scanned := ?_
    low_le := ?_
    low_fin := ?_
    low_wit := ?_
    prop := ?_
    gray_reach := fun g hg => h.gray_reach g (hmem g hg)
    phase_stk := ?_
    phase_empty := ?_ }
  · intro x hx
    simp only [Array.toList_pop] at hx
    exact h.stk_range x (List.dropLast_subset _ hx)
  · rw [hpop]
    have := h.stk_sub; rw [hs] at this
    exact List.Sublist.trans (by simpa using List.sublist_append_left (s ++ [p]) [v]) this
  · intro k hk; revert hk; simp only [hpop]; intro hk
    have := h.stk_edge k (by rw [hs]; simp only [List.length_append, List.length_cons, List.length_nil] at hk ⊢; omega)
    have e2 : s ++ [p, v] = (s ++ [p]) ++ [v] := by simp
    revert this; simp only [hs, e2]; intro this
    rw [List.getElem_append_left (by omega), List.getElem_append_left hk] at this
    exact this
  · intro u hu ho hns
    by_cases huv : u = v
    · subst huv; exact hit
    · exact h.it_fin u hu ho (fun hm => by
        rw [hs] at hm; rw [hpop] at hns
        rcases List.mem_append.mp hm with hm | hm
        · exact hns (List.mem_append_left _ hm)
        · simp at hm; rcases hm with rfl | rfl
          · exact hns (by simp)
          · exact huv rfl)
  · intro u hu ho k h1 h2
    rw [hlo]
    have := h.scanned u hu ho k h1 h2
    refine ⟨this.1, fun ha => ?_⟩
    split
    · rename_i e; subst e; exact le_trans hLle (this.2 ha)
    · exact this.2 ha
  · intro u hu ha; rw [hlo]; split
    · rename_i e; subst e; have := h.low_le u hu ha; omega
    · exact h.low_le u hu ha
  · intro u hu ha hns; rw [hlo]; split
    · rename_i e; subst e; exact absurd (by rw [hpop]; simp) hns
    · by_cases huv : u = v
      · subst huv; exact hlow
      · exact h.low_fin u hu ha (fun hm => by
          rw [hs] at hm; rw [hpop] at hns
          rcases List.mem_append.mp hm with hm | hm
          · exact hns (List.mem_append_left _ hm)
          · simp at hm; rcases hm with rfl | rfl
            · exact hns (by simp)
            · exact huv rfl)
  · intro u hu ha; rw [hlo]; split
    · rename_i e; subst e
      rcases hL with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · obtain ⟨x, hx, hxa, hxo, hr⟩ := h.low_wit v hvN hva
        exact ⟨x, hx, hxa, hxo, Reach.step hEpv hr⟩
      · exact h.low_wit u hu ha
    · exact h.low_wit u hu ha
  · intro u hu ha hns g hg hlt hnear
    rw [hlo, hlo]
    have hup : u ≠ p := fun e => hns (by rw [hpop, e]; simp)
    rw [if_neg hup]
    rw [hpop] at hg hns
    have hnear' : ∀ g' ∈ s ++ [p], ord[g']! < ord[u]! → ord[g']! ≤ ord[g]! := fun g' hg' => hnear g' (by rw [hpop]; exact hg')
    -- g is p when p is below u
    by_cases hgp : g = p
    · rw [if_pos hgp]
      subst hgp
      by_cases huv : u = v
      · subst huv; exact hLv
      · have hus : u ∉ vl stk := fun hm => by
          rw [hs] at hm
          rcases List.mem_append.mp hm with hm | hm
          · exact hns (List.mem_append_left _ hm)
          · simp at hm; rcases hm with rfl | rfl
            · exact hup rfl
            · exact huv rfl
        rcases lt_or_ge ord[v]! ord[u]! with hvu | hvu
        · have := h.prop u hu ha hus v hv hvu (fun g' hg' h' => by
            rw [hs] at hg'
            rcases List.mem_append.mp hg' with hg' | hg'
            · have := hpmax g' (List.mem_append_left _ hg'); omega
            · simp at hg'; rcases hg' with rfl | rfl <;> omega)
          omega
        · have hne : ord[v]! ≠ ord[u]! := fun e => huv (ord_inj h hu hvN ha hva e.symm)
          have := h.prop u hu ha hus g (by rw [hs]; simp) hlt (fun g' hg' h' => by
            rw [hs] at hg'
            rcases List.mem_append.mp hg' with hg' | hg'
            · exact hnear' g' (List.mem_append_left _ hg') h'
            · simp at hg'; rcases hg' with rfl | rfl
              · exact le_refl _
              · omega)
          exact le_trans hLle this
    · rw [if_neg hgp]
      have hgs : g ∈ s := by
        rcases List.mem_append.mp hg with hg | hg
        · exact hg
        · simp at hg; exact absurd hg hgp
      -- p is not below u, so v is not either
      have hpu : ¬ ord[p]! < ord[u]! := fun hpu => by
        have := hnear' p (by simp) hpu
        have h2 := hpmax g (List.mem_append_left _ hgs)
        have : ord[g]! = ord[p]! := by omega
        exact hgp (ord_inj h (stk_range' h (by rw [hs]; simp [hgs])) hpN
          (act_of_vis h (stk_mem_vis h (by rw [hs]; simp [hgs]))).2 hpa this)
      have huv : u ≠ v := fun e => by subst e; omega
      have hus : u ∉ vl stk := fun hm => by
        rw [hs] at hm
        rcases List.mem_append.mp hm with hm | hm
        · exact hns (List.mem_append_left _ hm)
        · simp at hm; rcases hm with rfl | rfl
          · exact hup rfl
          · exact huv rfl
      exact h.prop u hu ha hus g (by rw [hs]; simp [hgs]) hlt (fun g' hg' h' => by
        rw [hs] at hg'
        rcases List.mem_append.mp hg' with hg' | hg'
        · exact hnear' g' (List.mem_append_left _ hg') h'
        · simp at hg'; rcases hg' with rfl | rfl
          · exact absurd h' hpu
          · omega)
  · intro hl u hu ha
    revert hl; simp only [hpop]; intro hl
    have := h.phase_stk (by rw [hs]; simp only [List.length_append, List.length_cons]; omega) u hu ha
    have e2 : s ++ [p, v] = (s ++ [p]) ++ [v] := by simp
    revert this; simp only [hs, e2]; intro this
    rw [List.getElem_append_left hl] at this
    exact this
  · intro hl; rw [hpop] at hl; simp at hl

/-! ## Step D at a root: the component of `v` -/

section Root

variable {N : Nat} {head target ord low ids it vis stk : Array Int} {now groups : Nat}

theorem E_lt (h : Inv N head target ord low ids it vis stk now groups) {a b : Nat} (ha : a < N)
    (he : E head target a b) : b < N := by
  obtain ⟨k, h1, h2, h3⟩ := he
  have := h.tgt a ha k h1 h2
  rw [h3] at this; simpa using this.2

theorem reach_assigned (h : Inv N head target ord low ids it vis stk now groups) {a y : Nat} (ha : a < N)
    (hr : Reach head target a y) (ho : ord[a]! = N) : ord[y]! = N := by
  revert ha ho
  induction hr with
  | refl => intro _ ho; exact ho
  | @step x b c e _ ih =>
    intro ha ho
    have hb := E_lt h ha e
    exact ih hb (h.asg_closed x ha ho b hb e)

theorem reach_lt (h : Inv N head target ord low ids it vis stk now groups) {a y : Nat} (ha : a < N)
    (hr : Reach head target a y) : y < N := by
  revert ha
  induction hr with
  | refl => intro ha; exact ha
  | step e _ ih => intro ha; exact ih (E_lt h ha e)

/-- From a vertex of the component candidate `T` (active, `ord ≥ ord v`), everything reachable is visited, and the
active ones are in `T`, when `v` is a finished root (`low v = ord v`). -/
theorem root_reach (h : Inv N head target ord low ids it vis stk now groups) {s : List Nat} {v : Nat}
    (hs : vl stk = s ++ [v]) (hdone : ¬ it[v]! < head[v + 1]!) (hlow : low[v]! = ord[v]!)
    {a y : Nat} (haN : a < N) (haa : Act N ord a) (hav : ord[v]! ≤ ord[a]!) (hr : Reach head target a y) :
    ord[y]! ≠ -1 ∧ (Act N ord y → ord[v]! ≤ ord[y]!) := by
  have hv : v ∈ vl stk := by rw [hs]; simp
  have hvN := stk_range' h hv
  have hva := (act_of_vis h (stk_mem_vis h hv)).2
  revert haN haa hav
  induction hr with
  | refl => intro haN haa hav; exact ⟨by unfold Act at haa; omega, fun _ => hav⟩
  | @step x b c e hr' ih =>
    intro haN haa hav
    have hbN := E_lt h haN e
    obtain ⟨k, h1, h2, h3⟩ := e
    -- the arc is scanned
    have hxs : x = v ∨ x ∉ vl stk := by
      by_cases hm : x ∈ vl stk
      · left
        have := top_max h hs hm
        exact ord_inj h haN hvN haa hva (by omega)
      · right; exact hm
    have hit : it[x]! = head[x + 1]! := by
      rcases hxs with rfl | hm
      · have := h.it_gray x hv; omega
      · exact h.it_fin x haN (by unfold Act at haa; omega) hm
    have hsc := h.scanned x haN (by unfold Act at haa; omega) k h1 (by omega)
    rw [h3] at hsc; simp only [Int.toNat_natCast] at hsc
    rcases h.ord_range b hbN with hw | hb | hb
    · exact absurd hw hsc.1
    · by_cases hbv : ord[v]! ≤ ord[b]!
      · exact ih hbN ⟨hb.1, by have := h.now_le; omega⟩ hbv
      · exfalso
        have hl := hsc.2 ⟨hb.1, by have := h.now_le; omega⟩
        have hvx : low[v]! ≤ low[x]! := by
          rcases hxs with rfl | hm
          · exact le_refl _
          · rcases lt_or_eq_of_le hav with hlt | heq
            · exact h.prop x haN haa hm v hv hlt (fun g' hg' _ => top_max h hs hg')
            · exact absurd (ord_inj h haN hvN haa hva heq.symm) (fun e => hm (e ▸ hv))
        omega
    · have := reach_assigned h hbN hr' hb
      exact ⟨by omega, fun ha => by unfold Act at ha; omega⟩

theorem root_back (h : Inv N head target ord low ids it vis stk now groups) {s : List Nat} {v : Nat}
    (hs : vl stk = s ++ [v]) (hdone : ¬ it[v]! < head[v + 1]!) (hlow : low[v]! = ord[v]!) :
    ∀ d : Nat, ∀ u < N, Act N ord u → ord[v]! ≤ ord[u]! → (ord[u]! - ord[v]!).toNat = d → Reach head target u v := by
  have hv : v ∈ vl stk := by rw [hs]; simp
  have hvN := stk_range' h hv
  have hva := (act_of_vis h (stk_mem_vis h hv)).2
  intro d
  induction d using Nat.strongRecOn with
  | _ d ih =>
    intro u hu ha hle hd
    by_cases huv : u = v
    · subst huv; exact Reach.refl _
    · have hus : u ∉ vl stk := fun hm => by
        have := top_max h hs hm
        exact huv (ord_inj h hu hvN ha hva (by omega))
      have hlf := h.low_fin u hu ha hus
      obtain ⟨x, hx, hxa, hxo, hr⟩ := h.low_wit u hu ha
      have hxv := (root_reach h hs hdone hlow hu ha hle hr).2 hxa
      exact hr.trans (ih _ (by omega) x hx hxa hxv rfl)

theorem root_scc (h : Inv N head target ord low ids it vis stk now groups) {s : List Nat} {v : Nat}
    (hs : vl stk = s ++ [v]) (hdone : ¬ it[v]! < head[v + 1]!) (hlow : low[v]! = ord[v]!) {w : Nat} (hw : w < N) :
    (Act N ord w ∧ ord[v]! ≤ ord[w]!) ↔ (Reach head target v w ∧ Reach head target w v) := by
  have hv : v ∈ vl stk := by rw [hs]; simp
  have hvN := stk_range' h hv
  have hva := (act_of_vis h (stk_mem_vis h hv)).2
  constructor
  · rintro ⟨ha, hle⟩
    exact ⟨h.gray_reach v hv w hw ha hle, root_back h hs hdone hlow _ w hw ha hle rfl⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨hnw, hact⟩ := root_reach h hs hdone hlow hvN hva (le_refl _) h1
    have hna : ord[w]! ≠ N := fun e => by
      have := reach_assigned h hw h2 e
      unfold Act at hva; omega
    have ha : Act N ord w := by
      have := h.ord_range w hw; unfold Act; have := h.now_le; omega
    exact ⟨ha, hact ha⟩

theorem drop_iff (h : Inv N head target ord low ids it vis stk now groups) {q v : Nat}
    (hq : q < (vl vis).length) (hqv : (vl vis)[q] = v) {u : Nat} (hu : u < N) :
    u ∈ (vl vis).drop q ↔ Act N ord u ∧ ord[v]! ≤ ord[u]! := by
  have hsort := List.pairwise_iff_getElem.mp h.vis_sorted
  constructor
  · intro hm
    obtain ⟨i, hi, e⟩ := List.getElem_of_mem hm
    rw [List.getElem_drop] at e
    have hmem : u ∈ vl vis := e ▸ List.getElem_mem _
    refine ⟨(h.vis_mem u hu).mpr hmem, ?_⟩
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · subst h0; simp at e; rw [← e, ← hqv]
    · have := hsort q (q + i) hq (by simp at hi; omega) (by omega)
      rw [hqv, e] at this; omega
  · rintro ⟨ha, hle⟩
    have hmem := (h.vis_mem u hu).mp ha
    obtain ⟨j, hj, e⟩ := List.getElem_of_mem hmem
    rcases Nat.lt_or_ge j q with hjq | hjq
    · have := hsort j q hj hq hjq
      rw [hqv, e] at this; omega
    · rw [List.mem_iff_getElem]
      exact ⟨j - q, by simp; omega, by rw [List.getElem_drop]; simp only [show q + (j - q) = j by omega]; exact e⟩

theorem vis_nodup (h : Inv N head target ord low ids it vis stk now groups) : (vl vis).Nodup :=
  h.vis_sorted.imp (fun {a b} hab e => by subst e; omega)

end Root

/-- Step D at a root: `v` finished with `low[v] = ord[v]`; the vertices of `vis` from `v` on (its component) get
`ord = N` and the id `groups`. -/
theorem step_root_finish {N : Nat} {head target ord low ids it vis stk : Array Int} {now groups : Nat}
    (h : Inv N head target ord low ids it vis stk now groups) {s : List Nat} {v : Nat} (hs : vl stk = s ++ [v])
    (hdone : ¬ it[v]! < head[v + 1]!) (hlow : low[v]! = ord[v]!) {q : Nat} (hq : q < (vl vis).length)
    (hqv : (vl vis)[q] = v) (ord1 ids1 vis1 : Array Int) (hso : ord1.size = N) (hsi : ids1.size = N)
    (hord1 : ∀ u < N, ord1[u]! = if u ∈ (vl vis).drop q then (N : Int) else ord[u]!)
    (hids1 : ∀ u < N, ids1[u]! = if u ∈ (vl vis).drop q then (groups : Int) else ids[u]!)
    (hvis1 : vl vis1 = (vl vis).take q) (hvr : ∀ x ∈ vis1.toList, 0 ≤ x ∧ x < N) :
    Inv N head target ord1 low ids1 it vis1 stk.pop now (groups + 1) := by
  have hv : v ∈ vl stk := by rw [hs]; simp
  have hvN := stk_range' h hv
  have hva := (act_of_vis h (stk_mem_vis h hv)).2
  have hit : it[v]! = head[v + 1]! := by have := h.it_gray v hv; omega
  have hpop : vl stk.pop = s := by rw [vl_pop, hs]; simp
  have hT : ∀ u < N, u ∈ (vl vis).drop q ↔ Act N ord u ∧ ord[v]! ≤ ord[u]! := fun u hu => drop_iff h hq hqv hu
  have hvT : v ∈ (vl vis).drop q := (hT v hvN).mpr ⟨hva, le_refl _⟩
  have hact1 : ∀ u < N, Act N ord1 u ↔ Act N ord u ∧ u ∉ (vl vis).drop q := by
    intro u hu; unfold Act; rw [hord1 u hu]
    split
    · rename_i hm; simp only [hm, not_true_eq_false, and_false, iff_false]; omega
    · rename_i hm; simp [hm]
  have hasg1 : ∀ u < N, ord1[u]! = N ↔ (ord[u]! = N ∨ u ∈ (vl vis).drop q) := by
    intro u hu; rw [hord1 u hu]
    split
    · rename_i hm; simp [hm]
    · rename_i hm; simp [hm]
  have hsorted := stk_sorted h
  rw [hs] at hsorted
  have hslt : ∀ g ∈ s, ord[g]! < ord[v]! := fun g hg => (List.pairwise_append.mp hsorted).2.2 g hg v (by simp)
  have hsnT : ∀ g ∈ s, g ∉ (vl vis).drop q := by
    intro g hg hm
    have hgN := stk_range' h (show g ∈ vl stk by rw [hs]; simp [hg])
    have := ((hT g hgN).mp hm).2; have := hslt g hg; omega
  have hmems : ∀ g ∈ s, g ∈ vl stk := fun g hg => by rw [hs]; simp [hg]
  have hnw1 : ∀ u < N, ord1[u]! ≠ -1 → ord[u]! ≠ -1 := by
    intro u hu ho
    by_cases hm : u ∈ (vl vis).drop q
    · have := ((hT u hu).mp hm).1; unfold Act at this; omega
    · rw [hord1 u hu, if_neg hm] at ho; exact ho
  have hstknd : (s ++ [v]).Nodup := by
    have : (vl stk).Pairwise (· ≠ ·) :=
      (stk_sorted h).imp (fun {a b} (hab : ord[a]! < ord[b]!) => fun e : a = b => by subst e; omega)
    rw [hs] at this; exact this
  have hnotstk : ∀ u < N, Act N ord1 u → u ∉ s → u ∉ vl stk := by
    intro u hu ha hns hm
    rw [hs] at hm
    rcases List.mem_append.mp hm with hm | hm
    · exact hns hm
    · simp at hm; subst hm; exact ((hact1 u hu).mp ha).2 hvT
  refine { h with
    szo := hso
    szi := hsi
    ord_range := ?_
    vis_range := hvr
    stk_range := ?_
    vis_sorted := ?_
    vis_mem := ?_
    stk_sub := ?_
    stk_edge := ?_
    it_gray := fun g hg => h.it_gray g (by rw [hpop] at hg; exact hmems g hg)
    it_fin := ?_
    scanned := ?_
    low_le := ?_
    low_fin := ?_
    low_wit := ?_
    prop := ?_
    gray_reach := ?_
    asg_closed := ?_
    asg_ids := ?_
    asg_scc := ?_
    asg_topo := ?_
    asg_used := ?_
    now_cnt := ?_
    phase_stk := ?_
    phase_empty := ?_ }
  · intro u hu; rw [hord1 u hu]; split
    · right; right; rfl
    · exact h.ord_range u hu
  · intro x hx
    simp only [Array.toList_pop] at hx
    exact h.stk_range x (List.dropLast_subset _ hx)
  · rw [hvis1]
    refine (h.vis_sorted.sublist (List.take_sublist q _)).imp_of_mem (fun {a b} ha hb hab => ?_)
    have hnd := vis_nodup h
    have hna : a ∉ (vl vis).drop q := fun hm => by
      have := List.disjoint_take_drop hnd (le_refl q) ha hm; exact this
    have hnb : b ∉ (vl vis).drop q := fun hm => List.disjoint_take_drop hnd (le_refl q) hb hm
    have haN := (act_of_vis h (List.take_subset _ _ ha)).1
    have hbN := (act_of_vis h (List.take_subset _ _ hb)).1
    rw [hord1 a haN, hord1 b hbN, if_neg hna, if_neg hnb]; exact hab
  · intro u hu
    rw [hact1 u hu, hvis1, h.vis_mem u hu]
    have hnd := vis_nodup h
    constructor
    · rintro ⟨hm, hnm⟩
      rw [← List.take_append_drop q (vl vis)] at hm
      rcases List.mem_append.mp hm with hm | hm
      · exact hm
      · exact absurd hm hnm
    · intro hm
      exact ⟨List.take_subset _ _ hm, fun hd => List.disjoint_take_drop hnd (le_refl q) hm hd⟩
  · rw [hpop, hvis1]
    have hsub := h.stk_sub
    rw [hs, ← List.take_append_drop q (vl vis)] at hsub
    obtain ⟨l1, l2, e, h1, h2⟩ := List.sublist_append_iff.mp hsub
    have hl2 : ∀ x ∈ l2, x = v := by
      intro x hx
      have hxd := h2.subset hx
      have hxs : x ∈ s ++ [v] := by rw [e]; exact List.mem_append_right _ hx
      rcases List.mem_append.mp hxs with hxs | hxs
      · exact absurd hxd (hsnT x hxs)
      · simpa using hxs
    have : s.Sublist l1 := by
      have hl2' : l2 = [] ∨ l2 = [v] := by
        rcases l2 with _ | ⟨x, l2'⟩
        · left; rfl
        · right
          have hx := hl2 x (by simp)
          subst hx
          rcases l2' with _ | ⟨y, l2''⟩
          · rfl
          · exfalso
            have hy := hl2 y (by simp)
            subst hy
            have hnd := hstknd
            rw [e] at hnd
            simp [List.nodup_append, List.nodup_cons] at hnd
      rcases hl2' with rfl | rfl
      · simp at e; rw [← e]; exact List.sublist_append_left _ _
      · have : s = l1 := by simpa using e
        rw [this]
    exact this.trans h1
  · intro k hk; revert hk; simp only [hpop]; intro hk
    have := h.stk_edge k (by rw [hs]; simp only [List.length_append, List.length_singleton]; omega)
    revert this; simp only [hs]; intro this
    rw [List.getElem_append_left (by omega), List.getElem_append_left hk] at this
    exact this
  · intro u hu ho hns
    rw [hpop] at hns
    by_cases huv : u = v
    · subst huv; exact hit
    · exact h.it_fin u hu (hnw1 u hu ho) (fun hm => by
        rw [hs] at hm
        rcases List.mem_append.mp hm with hm | hm
        · exact hns hm
        · simp at hm; exact huv hm)
  · intro u hu ho k h1 h2
    have ho' := hnw1 u hu ho
    have hsc := h.scanned u hu ho' k h1 h2
    have hiu : it[u]! ≤ head[u + 1]! := by
      by_cases hm : u ∈ vl stk
      · exact (h.it_gray u hm).2
      · rw [h.it_fin u hu ho' hm]
    have htN := (h.tgt u hu k h1 (by omega)).2
    rw [hord1 _ htN]
    refine ⟨by split <;> first | omega | exact hsc.1, fun ha => ?_⟩
    rw [hact1 _ htN] at ha
    rw [if_neg ha.2]
    exact hsc.2 ha.1
  · intro u hu ha
    rw [hord1 u hu, if_neg ((hact1 u hu).mp ha).2]
    exact h.low_le u hu ((hact1 u hu).mp ha).1
  · intro u hu ha hns
    rw [hpop] at hns
    rw [hord1 u hu, if_neg ((hact1 u hu).mp ha).2]
    exact h.low_fin u hu ((hact1 u hu).mp ha).1 (hnotstk u hu ha hns)
  · intro u hu ha
    obtain ⟨ha0, hnT⟩ := (hact1 u hu).mp ha
    obtain ⟨x, hx, hxa, hxo, hr⟩ := h.low_wit u hu ha0
    have hxT : x ∉ (vl vis).drop q := fun hm => by
      have := ((hT x hx).mp hm).2
      have := h.low_le u hu ha0
      exact hnT ((hT u hu).mpr ⟨ha0, by omega⟩)
    exact ⟨x, hx, (hact1 x hx).mpr ⟨hxa, hxT⟩, by rw [hord1 x hx, if_neg hxT]; exact hxo, hr⟩
  · intro u hu ha hns g hg hlt hnear
    rw [hpop] at hg hns
    obtain ⟨ha0, hnT⟩ := (hact1 u hu).mp ha
    have hgN := stk_range' h (hmems g hg)
    rw [hord1 u hu, if_neg hnT, hord1 g hgN, if_neg (hsnT g hg)] at hlt
    have huv : ord[u]! < ord[v]! := by
      by_contra hc; exact hnT ((hT u hu).mpr ⟨ha0, by omega⟩)
    exact h.prop u hu ha0 (hnotstk u hu ha hns) g (hmems g hg) hlt (fun g' hg' h' => by
      rw [hs] at hg'
      rcases List.mem_append.mp hg' with hg' | hg'
      · have hg'N := stk_range' h (hmems g' hg')
        have := hnear g' (by rw [hpop]; exact hg') (by
          rw [hord1 u hu, if_neg hnT, hord1 g' hg'N, if_neg (hsnT g' hg')]; exact h')
        rwa [hord1 g' hg'N, if_neg (hsnT g' hg'), hord1 g hgN, if_neg (hsnT g hg)] at this
      · simp at hg'; subst hg'; omega)
  · intro g hg u hu ha hle
    rw [hpop] at hg
    obtain ⟨ha0, hnT⟩ := (hact1 u hu).mp ha
    have hgN := stk_range' h (hmems g hg)
    rw [hord1 u hu, if_neg hnT, hord1 g hgN, if_neg (hsnT g hg)] at hle
    exact h.gray_reach g (hmems g hg) u hu ha0 hle
  · intro u hu ho y hy he
    rw [hasg1 u hu] at ho
    rw [hasg1 y hy]
    rcases ho with ho | hm
    · exact Or.inl (h.asg_closed u hu ho y hy he)
    · obtain ⟨ha0, hle⟩ := (hT u hu).mp hm
      obtain ⟨hnw, hact⟩ := root_reach h hs hdone hlow hu ha0 hle (Reach.single he)
      rcases h.ord_range y hy with hw | hb | hb
      · exact absurd hw hnw
      · have hya : Act N ord y := ⟨hb.1, by have := h.now_le; omega⟩
        exact Or.inr ((hT y hy).mpr ⟨hya, hact hya⟩)
      · exact Or.inl hb
  · intro u hu ho
    rw [hasg1 u hu] at ho
    rw [hids1 u hu]
    split
    · omega
    · rename_i hm
      have := h.asg_ids u hu (ho.resolve_right hm); omega
  · intro u hu w hw hou how
    rw [hasg1 u hu] at hou; rw [hasg1 w hw] at how
    rw [hids1 u hu, hids1 w hw]
    have hscc := fun x hx => root_scc h hs hdone hlow (w := x) hx
    by_cases huT : u ∈ (vl vis).drop q <;> by_cases hwT : w ∈ (vl vis).drop q
    · simp only [huT, hwT, if_true, true_iff]
      have h1 := (hscc u hu).mp ((hT u hu).mp huT)
      have h2 := (hscc w hw).mp ((hT w hw).mp hwT)
      exact ⟨h1.2.trans h2.1, h2.2.trans h1.1⟩
    · simp only [huT, hwT, if_true, if_false]
      have hwo := how.resolve_right hwT
      have := h.asg_ids w hw hwo
      constructor
      · intro e; omega
      · rintro ⟨_, hr⟩
        have := reach_assigned h hw hr hwo
        have := ((hT u hu).mp huT).1; unfold Act at this; omega
    · simp only [huT, hwT, if_true, if_false]
      have huo := hou.resolve_right huT
      have := h.asg_ids u hu huo
      constructor
      · intro e; omega
      · rintro ⟨hr, _⟩
        have := reach_assigned h hu hr huo
        have := ((hT w hw).mp hwT).1; unfold Act at this; omega
    · simp only [huT, hwT, if_false]
      exact h.asg_scc u hu w hw (hou.resolve_right huT) (how.resolve_right hwT)
  · intro u hu y hy ho he
    rw [hasg1 u hu] at ho
    rw [hids1 u hu, hids1 y hy]
    by_cases huT : u ∈ (vl vis).drop q
    · rw [if_pos huT]
      split
      · exact le_refl _
      · rename_i hyT
        -- y is assigned (old) by closure
        obtain ⟨ha0, hle⟩ := (hT u hu).mp huT
        obtain ⟨hnw, hact⟩ := root_reach h hs hdone hlow hu ha0 hle (Reach.single he)
        rcases h.ord_range y hy with hw | hb | hb
        · exact absurd hw hnw
        · exact absurd ((hT y hy).mpr ⟨⟨hb.1, by have := h.now_le; omega⟩, hact ⟨hb.1, by have := h.now_le; omega⟩⟩) hyT
        · have := h.asg_ids y hy hb; omega
    · rw [if_neg huT]
      have huo := ho.resolve_right huT
      have hyo := h.asg_closed u hu huo y hy he
      have hyT : y ∉ (vl vis).drop q := fun hm => by have := ((hT y hy).mp hm).1; unfold Act at this; omega
      rw [if_neg hyT]
      exact h.asg_topo u hu y hy huo he
  · intro g hg
    rcases Nat.lt_succ_iff_lt_or_eq.mp hg with hg | hg
    · obtain ⟨u, hu, ho, hi⟩ := h.asg_used g hg
      have huT : u ∉ (vl vis).drop q := fun hm => by have := ((hT u hu).mp hm).1; unfold Act at this; omega
      exact ⟨u, hu, by rw [hord1 u hu, if_neg huT]; exact ho, by rw [hids1 u hu, if_neg huT]; exact hi⟩
    · exact ⟨v, hvN, by rw [hord1 v hvN, if_pos hvT], by rw [hids1 v hvN, if_pos hvT, hg]⟩
  · rw [h.now_cnt]
    congr 1
    apply List.filter_congr
    intro u hu
    simp at hu
    rw [hord1 u hu]
    split
    · rename_i hm
      have := ((hT u hu).mp hm).1; unfold Act at this; simp; omega
    · rfl
  · intro hl u hu ha
    revert hl; simp only [hpop]; intro hl
    obtain ⟨ha0, hnT⟩ := (hact1 u hu).mp ha
    have := h.phase_stk (by rw [hs]; simp) u hu ha0
    revert this; simp only [hs]; intro this
    rw [List.getElem_append_left hl] at this
    have hgN := stk_range' h (hmems _ (List.getElem_mem hl))
    rw [hord1 u hu, if_neg hnT, hord1 _ hgN, if_neg (hsnT _ (List.getElem_mem hl))]
    exact this
  · intro hl
    rw [hpop] at hl; subst hl
    rw [hvis1]
    -- v is the root: every active vertex has ord ≥ ord v, so q = 0
    have hq0 : q = 0 := by
      by_contra hq0
      have h0 : 0 < (vl vis).length := by omega
      have hxa := act_of_vis h (List.getElem_mem h0)
      have := h.phase_stk (by rw [hs]; simp) _ hxa.1 hxa.2
      revert this; simp only [hs]; intro this
      simp at this
      have hsort := List.pairwise_iff_getElem.mp h.vis_sorted 0 q h0 hq (by omega)
      rw [hqv] at hsort; omega
    subst hq0; simp

/-! ## The extraction loop -/

/-- One iteration of the extraction loop: the last of the first `j` vertices of `L` is popped and assigned. -/
theorem ext_step (N : Nat) (L : List Nat) (hL : ∀ x ∈ L, x < N) {j : Nat} (hj : 0 < j) (hjl : j ≤ L.length)
    (visc ordc idsc ord0 ids0 : Array Int) (x : Int) (gid : Int) (hso : ordc.size = N) (hsi : idsc.size = N)
    (hv : vl visc = L.take j)
    (ho : ∀ u < N, ordc[u]! = if u ∈ L.drop j then x else ord0[u]!)
    (hi : ∀ u < N, idsc[u]! = if u ∈ L.drop j then gid else ids0[u]!) :
    let u := L[j - 1]
    vl visc.pop = L.take (j - 1) ∧
    (set ordc (u : Int) x).size = N ∧ (set idsc (u : Int) gid).size = N ∧
    (∀ w < N, (set ordc (u : Int) x)[w]! = if w ∈ L.drop (j - 1) then x else ord0[w]!) ∧
    (∀ w < N, (set idsc (u : Int) gid)[w]! = if w ∈ L.drop (j - 1) then gid else ids0[w]!) := by
  intro u
  have huN : u < N := hL u (List.getElem_mem _)
  have hd : L.drop (j - 1) = u :: L.drop j := by
    rw [List.drop_eq_getElem_cons (by omega)]
    simp only [show j - 1 + 1 = j by omega]
    rfl
  refine ⟨?_, by simp [hso], by simp [hsi], fun w hw => ?_, fun w hw => ?_⟩
  · rw [vl_pop, hv, List.dropLast_take]
    congr 1
  · rw [set_get_int ordc u x w (by omega), hd]
    by_cases e : w = u
    · subst e; simp
    · rw [if_neg e, ho w hw]; simp [e]
  · rw [set_get_int idsc u gid w (by omega), hd]
    by_cases e : w = u
    · subst e; simp
    · rw [if_neg e, hi w hw]; simp [e]

end Proofs.Cpp.Scc
