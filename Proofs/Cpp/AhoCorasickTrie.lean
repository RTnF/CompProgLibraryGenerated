import Proofs.Math.AhoCorasickMath
import Proofs.Cpp.Gen.AhoCorasick
import Proofs.Cpp.Lib.Basic

open Std.Do Proofs.Cpp Proofs.Cpp.Gen Proofs.AhoCorasickMath

namespace Proofs.Cpp.AhoCorasick

/-- The trie of the words `S`: node labels, `-1` for a missing child. -/
structure Shape (σ : Nat) (S : List (List Int)) (next : Array (Array Int)) (fail : Array Int)
    (lab : Nat → List Int) : Prop where
  failSize : fail.size = next.size
  rows : ∀ v < next.size, (next[v]!).size = σ
  nodes : Nodes next.size lab
  edge : ∀ v < next.size, ∀ c < σ, next[v]![c]! = -1 ∨
    (0 < next[v]![c]! ∧ (next[v]![c]!).toNat < next.size ∧ lab (next[v]![c]!).toNat = lab v ++ [(c : Int)])
  complete : ∀ v < next.size, ∀ c < σ, ∀ u < next.size, lab u = lab v ++ [(c : Int)] → next[v]![c]! = u
  labels : ∀ w, Trie next.size lab w ↔ TriePrefix S w
  failZero : ∀ v < next.size, fail[v]! = 0
  alpha : ∀ v < next.size, ∀ x ∈ lab v, 0 ≤ x ∧ x < σ

theorem triePrefix_nil (S : List (List Int)) (w : List Int) : TriePrefix (S ++ [[]]) w ↔ TriePrefix S w := by
  unfold TriePrefix
  constructor
  · rintro (h | ⟨word, hw, hp⟩)
    · exact Or.inl h
    · simp only [List.mem_append, List.mem_singleton] at hw
      rcases hw with hw | rfl
      · exact Or.inr ⟨word, hw, hp⟩
      · exact Or.inl (List.prefix_nil.mp hp)
  · rintro (h | ⟨word, hw, hp⟩)
    · exact Or.inl h
    · exact Or.inr ⟨word, by simp [hw], hp⟩

theorem triePrefix_snoc (S : List (List Int)) (l : List Int) (c : Int) (w : List Int) :
    TriePrefix (S ++ [l ++ [c]]) w ↔ TriePrefix (S ++ [l]) w ∨ w = l ++ [c] := by
  unfold TriePrefix
  simp only [List.mem_append, List.mem_singleton]
  constructor
  · rintro (h | ⟨word, hw | rfl, hp⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr ⟨word, Or.inl hw, hp⟩)
    · rcases List.prefix_concat_iff.mp hp with e | hp
      · exact Or.inr e
      · exact Or.inl (Or.inr ⟨l, Or.inr rfl, hp⟩)
  · rintro ((h | ⟨word, hw | hw, hp⟩) | rfl)
    · exact Or.inl h
    · exact Or.inr ⟨word, Or.inl hw, hp⟩
    · subst hw
      exact Or.inr ⟨word ++ [c], Or.inr rfl, hp.trans (List.prefix_append _ _)⟩
    · exact Or.inr ⟨l ++ [c], Or.inr rfl, List.prefix_refl _⟩

theorem Shape.closed {σ : Nat} {S : List (List Int)} {next : Array (Array Int)} {fail : Array Int}
    {lab : Nat → List Int} (h : Shape σ S next fail lab) : PrefixClosed (Trie next.size lab) := by
  intro xs ys hp hy
  exact (h.labels xs).mpr ((triePrefix_closed S) hp ((h.labels ys).mp hy))

theorem getBang_push {α : Type} [Inhabited α] (a : Array α) (x : α) (i : Nat) :
    (a.push x)[i]! = if i < a.size then a[i]! else if i = a.size then x else default := by
  by_cases h : i < a.size
  · simp [h, getElem!_pos, Array.getElem_push_lt, show i < a.size + 1 by omega]
  · by_cases e : i = a.size
    · subst e; simp [getElem!_pos]
    · simp [h, e, getElem!_neg, show ¬ i < a.size + 1 by omega]

theorem getBang_setBang {α : Type} [Inhabited α] (a : Array α) (i : Nat) (x : α) (k : Nat) (hi : i < a.size) :
    (a.set! i x)[k]! = if k = i then x else a[k]! := by
  have := getElemBang_set a (i : Int) x k (by simpa using hi)
  simpa [Proofs.Cpp.set] using this

theorem getBang_replicate {α : Type} [Inhabited α] (n : Nat) (x : α) (k : Nat) (hk : k < n) :
    (Array.replicate n x)[k]! = x := by
  simp [getElem!_pos, hk]

/-- Reading a missing child creates the node `N` labelled `l ++ [c]`. -/
theorem shape_new {σ : Nat} {S : List (List Int)} {next : Array (Array Int)} {fail : Array Int}
    {lab : Nat → List Int} {l : List Int} (h : Shape σ (S ++ [l]) next fail lab) {v c : Nat}
    (hv : v < next.size) (hl : lab v = l) (hc : c < σ) (miss : next[v]![c]! = -1) :
    Shape σ (S ++ [l ++ [(c : Int)]])
      ((next.set! v ((next[v]!).set! c (next.size : Int))).push (Array.replicate σ (-1))) (fail.push 0)
      (fun x => if x = next.size then l ++ [(c : Int)] else lab x) := by
  set next' := (next.set! v ((next[v]!).set! c (next.size : Int))).push (Array.replicate σ (-1)) with hnext'
  set lab' := fun x => if x = next.size then l ++ [(c : Int)] else lab x with hlab'
  have hsz : next'.size = next.size + 1 := by simp [next']
  have hrowv : (next[v]!).size = σ := h.rows v hv
  -- entries of the new table
  have get' : ∀ x, x < next.size + 1 → ∀ d, next'[x]![d]! =
      if x = next.size then (if d < σ then -1 else default) else if x = v ∧ d = c then (next.size : Int) else next[x]![d]! := by
    intro x hx d
    simp only [next']
    rw [getBang_push]
    by_cases ex : x = next.size
    · subst ex
      simp only [Array.size_set!, lt_irrefl, if_false, if_true]
      by_cases hd : d < σ
      · simp [hd, getBang_replicate]
      · simp [hd, getElem!_neg]
    · simp only [Array.size_set!, show x < next.size by omega, if_true, ex, if_false]
      rw [getBang_setBang _ _ _ _ hv]
      by_cases exv : x = v
      · subst exv
        rw [if_pos rfl, getBang_setBang _ _ _ _ (by omega)]
        by_cases ed : d = c
        · simp [ed]
        · simp [ed]
      · simp [exv]
  have labOld : ∀ x < next.size, lab' x = lab x := fun x hx => by simp [lab', show x ≠ next.size by omega]
  have fresh : ∀ u < next.size, lab u ≠ l ++ [(c : Int)] := by
    intro u hu e
    have := h.complete v hv c hc u hu (by rw [hl, e])
    rw [miss] at this; omega
  -- labels of the new trie: every old label and the new word
  have labels' : ∀ w, Trie (next.size + 1) lab' w ↔ TriePrefix (S ++ [l ++ [(c : Int)]]) w := by
    intro w
    rw [triePrefix_snoc, ← h.labels]
    constructor
    · rintro ⟨x, hx, rfl⟩
      by_cases ex : x = next.size
      · subst ex; exact Or.inr (by simp [lab'])
      · exact Or.inl ⟨x, by omega, (labOld x (by omega)).symm⟩
    · rintro (⟨x, hx, rfl⟩ | rfl)
      · exact ⟨x, by omega, labOld x hx⟩
      · exact ⟨next.size, by omega, by simp [lab']⟩
  refine ⟨by simp [h.failSize, hsz], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [hsz] at hx
    simp only [next']
    rw [getBang_push]
    by_cases ex : x = next.size
    · subst ex; simp
    · simp only [Array.size_set!, show x < next.size by omega, if_true]
      rw [getBang_setBang _ _ _ _ hv]
      by_cases exv : x = v
      · subst exv; simp [hrowv]
      · simp [exv, h.rows x (by omega)]
  · refine ⟨by omega, by simp [lab', h.nodes.root, show (0 : Nat) ≠ next.size by have := h.nodes.pos; omega], ?_⟩
    intro x hx y hy e
    rw [hsz] at hx hy
    by_cases ex : x = next.size <;> by_cases ey : y = next.size
    · omega
    · simp only [lab', ex, ey, if_true, if_false] at e
      exact absurd e.symm (fresh y (by omega))
    · simp only [lab', ex, ey, if_true, if_false] at e
      exact absurd e (fresh x (by omega))
    · simp only [lab', ex, ey, if_false] at e
      exact h.nodes.inj x (by omega) y (by omega) e
  · intro x hx d hd
    rw [hsz] at hx
    rw [get' x hx d]
    by_cases ex : x = next.size
    · simp [ex, hd]
    · simp only [ex, if_false]
      by_cases exd : x = v ∧ d = c
      · obtain ⟨rfl, rfl⟩ := exd
        refine Or.inr ⟨by omega, by simp; omega, ?_⟩
        simp [lab', labOld x (by omega), hl]
      · rw [if_neg exd]
        rcases h.edge x (by omega) d hd with e | ⟨p, q, r⟩
        · exact Or.inl e
        · refine Or.inr ⟨p, by omega, ?_⟩
          rw [labOld _ q, labOld x (by omega), r]
  · intro x hx d hd u hu e
    rw [hsz] at hx hu
    rw [get' x hx d]
    by_cases ex : x = next.size
    · -- the new node has no children: its child label would make `l ++ [c]` an old label
      exfalso
      subst ex
      by_cases eu : u = next.size
      · subst eu; simp [lab'] at e
      · have hlu : lab u = l ++ [(c : Int)] ++ [(d : Int)] := by
          rw [← labOld u (by omega), e]; simp [lab']
        have hold : Trie next.size lab (l ++ [(c : Int)]) :=
          h.closed (List.prefix_append _ _) ⟨u, by omega, hlu⟩
        obtain ⟨y, hy, ey⟩ := hold
        exact fresh y hy ey
    · simp only [ex, if_false]
      by_cases eu : u = next.size
      · subst eu
        have : lab' x ++ [(d : Int)] = l ++ [(c : Int)] := by rw [← e]; simp [lab']
        rw [labOld x (by omega)] at this
        have ⟨e1, e2⟩ := List.append_inj' this rfl
        have xv : x = v := h.nodes.inj x (by omega) v hv (by rw [e1, hl])
        have dc : d = c := by simp at e2; omega
        simp [xv, dc]
      · have hxd : ¬ (x = v ∧ d = c) := by
          rintro ⟨rfl, rfl⟩
          exact fresh u (by omega) (by rw [← labOld u (by omega), e, labOld x (by omega), hl])
        rw [if_neg hxd]
        exact h.complete x (by omega) d hd u (by omega)
          (by rw [← labOld u (by omega), e, labOld x (by omega)])
  · intro w; rw [hsz]; exact labels' w
  · intro x hx
    rw [hsz] at hx
    have hfs := h.failSize
    rw [getBang_push]
    by_cases ex : x < fail.size
    · rw [if_pos ex]; exact h.failZero x (by omega)
    · simp [ex, show x = fail.size by omega]
  · intro x hx y hy
    rw [hsz] at hx
    by_cases ex : x = next.size
    · simp only [lab', ex, if_true, List.mem_append, List.mem_singleton] at hy
      rcases hy with hy | rfl
      · exact h.alpha v hv y (by rw [hl]; exact hy)
      · omega
    · rw [labOld x (by omega)] at hy
      exact h.alpha x (by omega) y hy

/-- Reading an existing child keeps the trie and follows the edge. -/
theorem shape_old {σ : Nat} {S : List (List Int)} {next : Array (Array Int)} {fail : Array Int}
    {lab : Nat → List Int} {l : List Int} (h : Shape σ (S ++ [l]) next fail lab) {v c : Nat}
    (hv : v < next.size) (hl : lab v = l) (hc : c < σ) (hit : next[v]![c]! ≠ -1) :
    Shape σ (S ++ [l ++ [(c : Int)]]) next fail lab ∧ 0 < next[v]![c]! ∧ (next[v]![c]!).toNat < next.size ∧
      lab (next[v]![c]!).toNat = l ++ [(c : Int)] := by
  rcases h.edge v hv c hc with e | ⟨p, q, r⟩
  · exact absurd e hit
  rw [hl] at r
  refine ⟨⟨h.failSize, h.rows, h.nodes, h.edge, h.complete, fun w => ?_, h.failZero, h.alpha⟩, p, q, r⟩
  rw [triePrefix_snoc, ← h.labels]
  constructor
  · exact Or.inl
  · rintro (t | rfl)
    · exact t
    · exact ⟨_, q, r⟩

/-- The state after inserting the patterns `S` (before linking). -/
structure TInv (σ : Nat) (S : List (List Int)) (a : cp.AhoCorasick) (lab : Nat → List Int) : Prop where
  sigma : a.sigma = σ
  shape : Shape σ S a.next a.fail lab
  orderEmpty : a.order.size = 0
  nodeSize : a.node_of.size = S.length
  nodeOf : ∀ j < S.length, 0 ≤ a.node_of[j]! ∧ (a.node_of[j]!).toNat < a.next.size ∧
    lab (a.node_of[j]!).toNat = S[j]!

theorem add_spec (σ : Nat) (S : List (List Int)) (a : cp.AhoCorasick) (lab : Nat → List Int)
    (h : TInv σ S a lab) (p : Array Int) (hp : ∀ c ∈ p.toList, 0 ≤ c ∧ c < σ) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.AhoCorasick.add a p
    ⦃⇓ r c => ⌜(∃ lab', TInv σ (S ++ [p.toList]) r lab') ∧ r.base = a.base ∧ r.next.size ≤ a.next.size + p.size ∧
      c ≤ t0 + 2 + p.size * (σ + 3)⌝⦄ := by
  mvcgen [cp.AhoCorasick.add]
  case inv1 =>
    exact ⇓⟨xs, st⟩ c => ⌜∃ lab', Shape σ (S ++ [xs.prefix]) st.1 st.2.1 lab' ∧
      (∀ x < a.next.size, lab' x = lab x) ∧ a.next.size ≤ st.1.size ∧
      st.1.size ≤ a.next.size + xs.prefix.length ∧ 0 ≤ st.2.2 ∧ st.2.2.toNat < st.1.size ∧
      lab' st.2.2.toNat = xs.prefix ∧ c ≤ t0 + 1 + xs.prefix.length * (σ + 3)⌝
  case vc1.step.isTrue =>
    rename_i s0 h0 sg bs nx0 fl0 od no pref cur suff hcur b nxb bs2 flb vb sb hinv jp hmiss nx1 nx2 fl2 v2
    obtain ⟨lab', hS, hagree, hge, hle, hv0, hvlt, hvlab, hc⟩ := hinv
    simp only at hc hle
    have enx : nxb.size = b.1.size := rfl
    have hc' := hp cur (by rw [hcur]; simp)
    have hcσ : cur.toNat < σ := by omega
    have miss : nxb[vb.toNat]![cur.toNat]! = -1 := by
      simp only [get] at hmiss; exact of_decide_eq_true hmiss
    have hnew := shape_new hS hvlt hvlab hcσ miss
    have hcast : ((cur.toNat : Nat) : Int) = cur := by omega
    rw [hcast] at hnew
    have e2 : nx2 = (nxb.set! vb.toNat ((nxb[vb.toNat]!).set! cur.toNat (nxb.size : Int))).push
        (Array.replicate σ (-1)) := by
      simp [nx2, nx1, set, get, replicate, size, sg, h.sigma]
    have ev : v2 = (nxb.size : Int) := by
      simp only [v2, get, e2]
      rw [getBang_push, if_pos (by simp; omega), getBang_setBang _ _ _ _ hvlt, if_pos rfl,
        getBang_setBang _ _ _ _ (by rw [hS.rows _ hvlt]; exact hcσ), if_pos rfl]
    dsimp only
    refine ⟨fun x => if x = nxb.size then pref ++ [cur] else lab' x, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [e2]; simpa [fl2] using hnew
    · intro x hx; simp [show x ≠ nxb.size by omega, hagree x hx]
    · simp [e2]; omega
    · simp [e2]; omega
    · rw [ev]; omega
    · rw [ev, e2]; simp
    · rw [ev]; simp
    · simp only [List.length_append, List.length_singleton]
      have : sg.toNat = σ := by simp [sg, h.sigma]
      rw [this, Nat.add_mul]; omega
  case vc2.step.isFalse =>
    rename_i s0 h0 sg bs nx0 fl0 od no pref cur suff hcur b nxb bs2 flb vb sb hinv jp hhit v2
    obtain ⟨lab', hS, hagree, hge, hle, hv0, hvlt, hvlab, hc⟩ := hinv
    have hc' := hp cur (by rw [hcur]; simp)
    have hcσ : cur.toNat < σ := by omega
    have hit : nxb[vb.toNat]![cur.toNat]! ≠ -1 := by
      simp only [get] at hhit; exact fun e => hhit (decide_eq_true e)
    obtain ⟨hS', hp0, hplt, hplab⟩ := shape_old hS hvlt hvlab hcσ hit
    have hcast : ((cur.toNat : Nat) : Int) = cur := by omega
    rw [hcast] at hS' hplab
    have ev : v2 = nxb[vb.toNat]![cur.toNat]! := by simp [v2, get]
    dsimp only
    simp only at hc hle
    have enx : nxb.size = b.1.size := rfl
    refine ⟨lab', hS', hagree, hge, by simp; omega, by rw [ev]; exact Int.le_of_lt hp0, by rw [ev]; exact hplt,
      by rw [ev]; exact hplab, ?_⟩
    simp only [List.length_append, List.length_singleton]
    rw [Nat.add_mul]; omega
  case vc3.pre =>
    rename_i s0 h0 sg bs nx0 fl0 od no
    dsimp only
    refine ⟨lab, ?_, fun x _ => rfl, le_refl _, by simp [nx0], le_refl _, by simp [nx0]; exact h.shape.nodes.pos,
      by simp [h.shape.nodes.root], by simp; omega⟩
    have hs := h.shape
    exact ⟨hs.failSize, hs.rows, hs.nodes, hs.edge, hs.complete, fun w => by rw [triePrefix_nil]; exact hs.labels w,
      hs.failZero, hs.alpha⟩
  case vc4.post.success =>
    rename_i s0 h0 sg bs nx0 fl0 od no r nxr rs flr vr sr hinv no2
    obtain ⟨lab', hS, hagree, hge, hle, hv0, hvlt, hvlab, hc⟩ := hinv
    try simp only at hc
    try simp only at hle
    try simp only at hvlab
    have enx : nxr.size = r.1.size := rfl
    have hpl : p.toList.length = p.size := Array.length_toList
    rw [hpl] at hc hle
    refine ⟨⟨lab', ⟨by simp [sg, h.sigma], hS, by simp [od, h.orderEmpty], by simp [no2, no, h.nodeSize], ?_⟩⟩,
      rfl, by omega, by omega⟩
    intro j hj
    simp only [List.length_append, List.length_singleton] at hj
    simp only [no2, no]
    rw [getBang_push]
    by_cases hjs : j < S.length
    · have hjs' : j < a.node_of.size := by rw [h.nodeSize]; exact hjs
      obtain ⟨n0, nlt, nlab⟩ := h.nodeOf j hjs
      simp only [hjs', if_true]
      refine ⟨n0, by omega, ?_⟩
      rw [hagree _ nlt, nlab]
      simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_left hjs]
    · have e : j = a.node_of.size := by rw [h.nodeSize]; omega
      rw [if_neg (by omega), if_pos e]
      refine ⟨hv0, hvlt, ?_⟩
      rw [hvlab, e, h.nodeSize]
      simp [List.getElem!_eq_getElem?_getD]
  all_goals simp

end Proofs.Cpp.AhoCorasick
