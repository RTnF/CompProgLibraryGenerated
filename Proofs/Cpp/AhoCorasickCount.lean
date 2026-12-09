import Proofs.Math.AhoCorasickMath
import Proofs.Cpp.Gen.AhoCorasick
import Proofs.Cpp.Lib.Basic

open Std.Do Proofs.Cpp Proofs.Cpp.Gen Proofs.AhoCorasickMath

namespace Proofs.Cpp.AhoCorasick

/-- The node reached from `v` by the symbol `c`. -/
def step (a : cp.AhoCorasick) (v : Nat) (c : Int) : Nat := (a.next[v]![c.toNat]!).toNat

/-- The node after reading `l` from the root. -/
def stateAfter (a : cp.AhoCorasick) (l : List Int) : Nat := l.foldl (step a) 0

/-- The nodes after reading each prefix `l.take k`, `k = 0..|l|`. -/
def states (a : cp.AhoCorasick) (l : List Int) : List Nat :=
  (List.range (l.length + 1)).map (fun k => stateAfter a (l.take k))

theorem states_nil (a : cp.AhoCorasick) : states a [] = [0] := by simp [states, stateAfter]

theorem states_snoc (a : cp.AhoCorasick) (l : List Int) (c : Int) :
    states a (l ++ [c]) = states a l ++ [step a (stateAfter a l) c] := by
  simp only [states, List.length_append, List.length_singleton]
  rw [List.range_succ, List.map_append]
  congr 1
  · apply List.map_congr_left
    intro k hk
    simp at hk
    rw [List.take_append_of_le_length (by omega)]
  · simp [stateAfter, List.take_of_length_le (show l.length + 1 ≥ (l ++ [c]).length by simp), List.foldl_append]

/-- What the scan and the counting need from the built automaton. -/
structure Ready (a : cp.AhoCorasick) (σ : Nat) (P : List (List Int)) (lab : Nat → List Int) : Prop where
  nodes : Nodes a.next.size lab
  closed : PrefixClosed (Trie a.next.size lab)
  delta : ∀ v < a.next.size, ∀ c : Int, 0 ≤ c → c < σ →
    0 ≤ a.next[v]![c.toNat]! ∧ step a v c < a.next.size ∧
      Longest (Trie a.next.size lab) (lab v ++ [c]) (lab (step a v c))
  failNonneg : ∀ u < a.next.size, 0 ≤ a.fail[u]!
  fail : FailOk a.next.size lab (fun u => (a.fail[u]!).toNat)
  orderSize : a.order.size = a.next.size
  orderNonneg : ∀ q < a.next.size, 0 ≤ a.order[q]!
  order : OrderOk a.next.size lab (fun q => (a.order[q]!).toNat)
  nodeSize : a.node_of.size = P.length
  nodeOf : ∀ j < P.length, 0 ≤ a.node_of[j]! ∧ (a.node_of[j]!).toNat < a.next.size ∧
    lab (a.node_of[j]!).toNat = P[j]!

theorem fold_spec {a : cp.AhoCorasick} {σ : Nat} {P : List (List Int)} {lab : Nat → List Int}
    (h : Ready a σ P lab) (l : List Int) :
    ∀ (prev : List Int) (v : Nat), v < a.next.size → Longest (Trie a.next.size lab) prev (lab v) →
      (∀ c ∈ l, 0 ≤ c ∧ c < σ) →
      l.foldl (step a) v < a.next.size ∧ Longest (Trie a.next.size lab) (prev ++ l) (lab (l.foldl (step a) v)) := by
  induction l with
  | nil => intro prev v hv best _; simpa using ⟨hv, best⟩
  | cons c l ih =>
    intro prev v hv best hl
    have hc := hl c (by simp)
    obtain ⟨-, hs, trans⟩ := h.delta v hv c hc.1 hc.2
    have := ih (prev ++ [c]) (step a v c) hs (longest_append h.closed best trans)
      (fun x hx => hl x (by simp [hx]))
    simpa using this

theorem stateAfter_spec {a : cp.AhoCorasick} {σ : Nat} {P : List (List Int)} {lab : Nat → List Int}
    (h : Ready a σ P lab) (l : List Int) (hl : ∀ c ∈ l, 0 ≤ c ∧ c < σ) :
    stateAfter a l < a.next.size ∧ Longest (Trie a.next.size lab) l (lab (stateAfter a l)) := by
  have root : Longest (Trie a.next.size lab) [] (lab 0) := by
    rw [h.nodes.root]; exact root_longest ⟨0, h.nodes.pos, h.nodes.root⟩
  simpa [stateAfter] using fold_spec h l [] 0 h.nodes.pos root hl


/-- The number of end positions `k = 0..|text|` of an occurrence of `p` (`p` is a suffix of `text.take k`). -/
def occurrences (p text : List Int) : Nat := (List.range (text.length + 1)).countP (fun k => decide (p <:+ text.take k))

theorem states_length (a : cp.AhoCorasick) (l : List Int) : (states a l).length = l.length + 1 := by simp [states]

theorem states_lt {a : cp.AhoCorasick} {σ : Nat} {P : List (List Int)} {lab : Nat → List Int}
    (h : Ready a σ P lab) {l : List Int} (hl : ∀ c ∈ l, 0 ≤ c ∧ c < σ) : ∀ x ∈ states a l, x < a.next.size := by
  intro x hx
  simp only [states, List.mem_map, List.mem_range] at hx
  obtain ⟨k, -, rfl⟩ := hx
  exact (stateAfter_spec h _ (fun c hc => hl c (List.mem_of_mem_take hc))).1

theorem count_states {a : cp.AhoCorasick} {σ : Nat} {P : List (List Int)} {lab : Nat → List Int}
    (h : Ready a σ P lab) {l : List Int} (hl : ∀ c ∈ l, 0 ≤ c ∧ c < σ) {w : Nat} (hw : w < a.next.size) :
    (states a l).countP (fun x => decide (lab w <:+ lab x)) = occurrences (lab w) l := by
  simp only [states, occurrences, List.countP_map]
  apply List.countP_congr
  intro k hk
  have best := (stateAfter_spec h (l.take k) (fun c hc => hl c (List.mem_of_mem_take hc))).2
  simp only [Function.comp, decide_eq_true_eq]
  exact (output_at_position best ⟨w, hw, rfl⟩).symm

theorem rangeDown_cursor {a b cur : Int} {pref suff : List Int} (h : rangeDown a b = pref ++ cur :: suff) :
    cur = b - pref.length ∧ pref.length < (b - a + 1).toNat := by
  have hl : pref.length < (rangeDown a b).length := by rw [h]; simp
  have e := congrArg (fun l => l[pref.length]?) h
  simp only [List.getElem?_append_right (Nat.le_refl pref.length), Nat.sub_self, List.getElem?_cons_zero] at e
  simp only [rangeDown, List.length_map, List.length_range] at e hl
  rw [List.getElem?_map, List.getElem?_range hl] at e
  simp at e
  exact ⟨by omega, hl⟩

theorem below_top {N : Nat} {lab : Nat → List Int} {f ord : Nat → Nat} (s x : Nat) :
    Below N lab f ord N s x ↔ x = s := by
  constructor
  · rintro (e | ⟨q, h1, h2, -⟩)
    · exact e
    · omega
  · exact Or.inl

theorem count_all_spec (a : cp.AhoCorasick) (σ : Nat) (P : List (List Int)) (lab : Nat → List Int)
    (h : Ready a σ P lab) (text : Array Int) (ht : ∀ c ∈ text.toList, 0 ≤ c ∧ c < σ) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.AhoCorasick.count_all_vec a text
    ⦃⇓ r c => ⌜r.size = P.length ∧ (∀ j < P.length, r[j]! = (occurrences P[j]! text.toList : Int)) ∧
      c = t0 + 2 * a.next.size + text.size + 3 * P.length⌝⦄ := by
  have hN := h.nodes.pos
  mvcgen [cp.AhoCorasick.count_all_vec]
  case inv1 =>
    exact ⇓⟨xs, st⟩ c => ⌜st.1.size = a.next.size ∧ 0 ≤ st.2 ∧ st.2.toNat = stateAfter a xs.prefix ∧
      (∀ s < a.next.size, st.1[s]! = ((states a xs.prefix).count s : Int)) ∧
      c = t0 + 1 + a.next.size + xs.prefix.length⌝
  case inv2 =>
    exact ⇓⟨xs, vis⟩ c => ⌜vis.size = a.next.size ∧
      (∀ s < a.next.size, vis[s]! = ((states a text.toList).countP (fun x => decide
        (Below a.next.size lab (fun u => (a.fail[u]!).toNat) (fun q => (a.order[q]!).toNat)
          (a.next.size - xs.prefix.length) s x)) : Int)) ∧
      c = t0 + 1 + a.next.size + text.size + xs.prefix.length⌝
  case inv3 =>
    exact ⇓⟨xs, res⟩ c => ⌜res.size = P.length ∧
      (∀ j < xs.prefix.length, res[j]! = (occurrences P[j]! text.toList : Int)) ∧
      c = t0 + 2 * a.next.size + text.size + P.length + xs.prefix.length⌝
  case vc2.pre =>
    rename_i s0 h0 nx fl od no t1 vis0 vis1
    have hsz : vis0.size = a.next.size := by simp [vis0, t1, nx, replicate, size]
    refine ⟨by simp [vis1, hsz], le_refl _, by simp [stateAfter], ?_, by simp [t1, nx, size]; omega⟩
    intro s hs
    simp only [vis1, states_nil]
    rw [getElemBang_set _ _ _ _ (by simp [hsz]; omega)]
    by_cases e : s = 0
    · subst e; simp [vis0, get, replicate, t1, nx, size, hN]
    · rw [show Int.toNat 0 = 0 from rfl, if_neg e]
      have c0 : List.count s [0] = 0 := List.count_eq_zero.mpr (by simpa using e)
      simp [vis0, replicate, t1, nx, size, hs, c0]
  case vc1.step =>
    rename_i s0 h0 nx fl od no t1 vis0 vis1 pref cur suff hcur b visb vb sb hinv v vis
    obtain ⟨hsz, hv0, hv, hcnt, hc⟩ := hinv
    have hcur' := ht cur (by rw [hcur]; simp)
    have hpref : ∀ c ∈ pref, 0 ≤ c ∧ c < σ := fun c hc => ht c (by rw [hcur]; simp [hc])
    have hlt := (stateAfter_spec h pref hpref).1
    obtain ⟨hnn, hstep, -⟩ := h.delta _ hlt cur hcur'.1 hcur'.2
    have hvv : v = a.next[stateAfter a pref]![cur.toNat]! := by simp [v, get, nx, vb, hv]
    have hvs : v.toNat = step a (stateAfter a pref) cur := by rw [hvv]; rfl
    refine ⟨by simp [vis, visb, hsz], by rw [hvv]; exact hnn, ?_, ?_, by simp at hc ⊢; omega⟩
    · rw [hvs]; simp [stateAfter, List.foldl_append]
    · intro s hs
      simp only [vis, states_snoc]
      rw [getElemBang_set _ _ _ _ (by simp [visb, hsz, hvs]; omega)]
      simp only [List.count_append, visb]
      split
      · rename_i e
        have hsv : step a (stateAfter a pref) cur = s := by rw [← hvs, e]
        simp only [get, hsv, List.count_singleton_self, Nat.cast_add, Nat.cast_one]
        rw [← e, hcnt s hs]
      · rename_i e
        rw [hcnt s hs]
        have : step a (stateAfter a pref) cur ≠ s := by rw [← hvs]; exact Ne.symm e
        simp [List.count_singleton, this]
  case vc4.post.success.pre =>
    rename_i s0 h0 nx fl od no t1 vis0 vis1 r vis sr hinv
    obtain ⟨hsz, -, -, hcnt, hc⟩ := hinv
    refine ⟨hsz, fun s hs => ?_, by simp at hc ⊢; omega⟩
    rw [hcnt s hs]
    simp only [List.length_nil, Nat.sub_zero]
    congr 1
    rw [List.count_eq_countP]
    apply List.countP_congr
    intro x _
    simp [below_top]
  case vc3.step =>
    rename_i s0 h0 nx fl od no t1 vis0 vis1 r vis sr hinv1 pref cur suff hcur b sb hinv u vis'
    obtain ⟨hsz, hcnt, hc⟩ := hinv
    obtain ⟨hc1, hc2⟩ := rangeDown_cursor hcur
    simp only [od, size, h.orderSize] at hc1 hc2
    have hL := states_lt h ht
    have hi0 : 0 < cur.toNat := by omega
    have hiN : cur.toNat < a.next.size := by omega
    have hth : a.next.size - pref.length = cur.toNat + 1 := by omega
    have hth' : a.next.size - (pref ++ [cur]).length = cur.toNat := by simp; omega
    have hu : u = a.order[cur.toNat]! := by simp [u, get, od]
    have hult : (a.order[cur.toNat]!).toNat < a.next.size := h.order.lt _ hiN
    have hu00 : (a.order[cur.toNat]!).toNat ≠ 0 := fun e => by
      have := h.order.inj _ hiN 0 hN (by rw [e, h.order.first]); omega
    have hflt := (h.fail _ hult hu00).1
    refine ⟨by simp [vis', hsz], fun s hs => ?_, by simp at hc ⊢; omega⟩
    rw [hth']
    simp only [vis']
    rw [getElemBang_set _ _ _ _ (by simp [hsz, get, fl, hu]; omega)]
    have step := fun x (hx : x ∈ states a text.toList) =>
      below_step (s := s) h.nodes h.fail h.order hi0 hiN (hL x hx)
    have disj := fun x (hx : x ∈ states a text.toList) =>
      below_disjoint h.nodes h.fail h.order hi0 hiN (hL x hx)
    have g2 : get b u = ((states a text.toList).countP (fun x => decide (Below a.next.size lab
        (fun u => (a.fail[u]!).toNat) (fun q => (a.order[q]!).toNat) (cur.toNat + 1)
        (a.order[cur.toNat]!).toNat x)) : Int) := by
      simp only [get]; rw [show u.toNat = (a.order[cur.toNat]!).toNat by rw [hu], hcnt _ hult, hth]
    split
    · rename_i e
      have es : s = (a.fail[(a.order[cur.toNat]!).toNat]!).toNat := by rw [e]; simp [get, fl, hu]
      have g1 : get b (get fl u) = ((states a text.toList).countP (fun x => decide (Below a.next.size lab
          (fun u => (a.fail[u]!).toNat) (fun q => (a.order[q]!).toNat) (cur.toNat + 1) s x)) : Int) := by
        simp only [get]; rw [show (fl[u.toNat]!).toNat = s by rw [e]; rfl, hcnt s hs, hth]
      rw [g1, g2, ← Nat.cast_add, ← countP_or_disjoint]
      · congr 1
        apply List.countP_congr
        intro x hx
        simp only [decide_eq_true_eq]
        rw [step x hx]
        constructor
        · rintro (b | b)
          · exact Or.inl b
          · exact Or.inr ⟨es, b⟩
        · rintro (b | ⟨-, b⟩)
          · exact Or.inl b
          · exact Or.inr b
      · intro x hx
        rw [es]
        exact disj x hx
    · rename_i e
      rw [hcnt s hs, hth]
      congr 1
      apply List.countP_congr
      intro x hx
      simp only [decide_eq_true_eq]
      rw [step x hx]
      constructor
      · exact Or.inl
      · rintro (b | ⟨es, -⟩)
        · exact b
        · exact absurd (by rw [es]; simp [get, fl, hu]) e
  case vc6.post.success.post.success.pre =>
    rename_i s0 h0 nx fl od no t1 vis0 vis1 r1 vis sr hinv1 r2 t2 s2 hinv2 res0
    obtain ⟨-, -, hc⟩ := hinv2
    have hl : (rangeDown 1 (size od - 1)).length = a.next.size - 1 := by
      simp [rangeDown, od, size, h.orderSize] <;> omega
    refine ⟨by simp [res0, t2, no, replicate, size, h.nodeSize], fun j hj => by simp at hj, ?_⟩
    simp only [hl] at hc
    simp [t2, no, size, h.nodeSize]
    omega
  case vc5.step =>
    rename_i s0 h0 nx fl od no t1 vis0 vis1 r1 vis sr hinv1 r2 t2 s2 hinv2 res0 pref cur suff hcur b sb hinv res
    obtain ⟨hsz2, hcnt2, -⟩ := hinv2
    obtain ⟨hsz, hres, hc⟩ := hinv
    simp only at hres hc
    have hcur' := range_cursor hcur
    have hpl := range_prefix_length hcur
    simp only [no, size, h.nodeSize] at hpl hcur'
    have hl : (rangeDown 1 (size od - 1)).length = a.next.size - 1 := by
      simp [rangeDown, od, size, h.orderSize] <;> omega
    have hj : pref.length < P.length := by omega
    obtain ⟨hn0, hnlt, hnlab⟩ := h.nodeOf _ hj
    refine ⟨by simp [res, hsz], fun j hj' => ?_, by simp at hc ⊢; omega⟩
    simp only [List.length_append, List.length_singleton] at hj'
    simp only [res]
    rw [getElemBang_set _ _ _ _ (by rw [hsz]; omega)]
    split
    · rename_i e
      have ej : j = pref.length := by omega
      subst ej
      have hnode : (get no cur).toNat = (a.node_of[pref.length]!).toNat := by
        simp [get, no, hcur']
      simp only [get] at hnode ⊢
      rw [hnode, hcnt2 _ hnlt, hl, show a.next.size - (a.next.size - 1) = 1 by omega]
      congr 1
      rw [← hnlab, ← count_states h ht hnlt]
      apply List.countP_congr
      intro x hx
      simp only [decide_eq_true_eq]
      exact below_root h.nodes h.fail h.order hnlt (states_lt h ht x hx)
    · exact hres j (by omega)
  case vc7.post.success.post.success.post.success =>
    rename_i s0 h0 nx fl od no t1 vis0 vis1 r1 vis sr hinv1 r2 t2 s2 hinv2 res0 r3 s3 hinv3
    obtain ⟨hsz, hres, hc⟩ := hinv3
    have hl : (range 0 (size no)).length = P.length := by simp [range, no, size, h.nodeSize]
    refine ⟨hsz, fun j hj => hres j (by rw [hl]; exact hj), ?_⟩
    simp only [hl] at hc
    simp [hsz]
    omega
  all_goals simp

end Proofs.Cpp.AhoCorasick
