import Proofs.Cpp.AhoCorasickTrie
import Proofs.Cpp.AhoCorasickCount

open Std.Do Proofs.Cpp Proofs.Cpp.Gen Proofs.AhoCorasickMath

namespace Proofs.Cpp.AhoCorasick

/-- The breadth-first linking after the rows of the first `i` queued nodes are complete. `next0` is the trie. -/
structure LInv (σ : Nat) (S : List (List Int)) (next0 : Array (Array Int)) (fail0 : Array Int)
    (lab : Nat → List Int) (i : Nat) (next : Array (Array Int)) (fail order : Array Int) : Prop where
  trie : Shape σ S next0 fail0 lab
  size : next.size = next0.size
  rows : ∀ v < next0.size, (next[v]!).size = σ
  failSize : fail.size = next0.size
  start : 1 ≤ i
  le : i ≤ order.size
  ordLt : ∀ q < order.size, 0 ≤ order[q]! ∧ (order[q]!).toNat < next0.size
  ordInj : ∀ p < order.size, ∀ q < order.size, (order[p]!).toNat = (order[q]!).toNat → p = q
  ordFirst : order[0]! = 0
  sorted : ∀ p q, p ≤ q → q < order.size → (lab (order[p]!).toNat).length ≤ (lab (order[q]!).toNat).length
  front : i < order.size → ∀ q < order.size,
    (lab (order[q]!).toNat).length ≤ (lab (order[i]!).toNat).length + 1
  mem : ∀ u < next0.size, (∃ q < order.size, (order[q]!).toNat = u) ↔
    (u = 0 ∨ ∃ p < i, ∃ c : Int, lab u = lab (order[p]!).toNat ++ [c])
  done : ∀ p < i, ∀ c < σ, 0 ≤ next[(order[p]!).toNat]![c]! ∧
    (next[(order[p]!).toNat]![c]!).toNat < next0.size ∧
    Longest (Trie next0.size lab) (lab (order[p]!).toNat ++ [(c : Int)]) (lab (next[(order[p]!).toNat]![c]!).toNat)
  orig : ∀ v < next0.size, (∀ p < i, (order[p]!).toNat ≠ v) → ∀ c < σ, next[v]![c]! = next0[v]![c]!
  failOk : ∀ q < order.size, (order[q]!).toNat ≠ 0 → 0 ≤ fail[(order[q]!).toNat]! ∧
    (fail[(order[q]!).toNat]!).toNat < next0.size ∧
    Failure (Trie next0.size lab) (lab (order[q]!).toNat) (lab (fail[(order[q]!).toNat]!).toNat)
  failRoot : fail[0]! = 0

/-- Every node shallower than the next queued node is already processed. -/
theorem LInv.shallow {σ : Nat} {S : List (List Int)} {next0 : Array (Array Int)} {fail0 : Array Int}
    {lab : Nat → List Int} {i : Nat} {next : Array (Array Int)} {fail order : Array Int}
    (h : LInv σ S next0 fail0 lab i next fail order) (hi : i < order.size) :
    ∀ n u, (lab u).length ≤ n → u < next0.size → (lab u).length < (lab (order[i]!).toNat).length →
      ∃ p < i, (order[p]!).toNat = u := by
  intro n
  induction n with
  | zero =>
    intro u hn hu _
    have : lab u = [] := List.eq_nil_of_length_eq_zero (by omega)
    have u0 : u = 0 := h.trie.nodes.inj u hu 0 h.trie.nodes.pos (by rw [this, h.trie.nodes.root])
    exact ⟨0, by have := h.start; omega, by rw [h.ordFirst, u0]; rfl⟩
  | succ n ih =>
    intro u hn hu hlt
    by_cases e : lab u = []
    · have u0 : u = 0 := h.trie.nodes.inj u hu 0 h.trie.nodes.pos (by rw [e, h.trie.nodes.root])
      exact ⟨0, by have := h.start; omega, by rw [h.ordFirst, u0]; rfl⟩
    · obtain ⟨l, c, hlc⟩ : ∃ l c, lab u = l ++ [c] := by
        obtain ⟨l, c, h'⟩ := List.eq_nil_or_concat (lab u) |>.resolve_left e
        exact ⟨l, c, by rw [h']; simp⟩
      have hT : Trie next0.size lab l := h.trie.closed (by rw [hlc]; exact List.prefix_append _ _) ⟨u, hu, rfl⟩
      obtain ⟨y, hy, rfl⟩ := hT
      have hyl : (lab y).length + 1 = (lab u).length := by rw [hlc]; simp
      obtain ⟨p, hp, hpy⟩ := ih y (by omega) hy (by omega)
      obtain ⟨q, hq, hqu⟩ := (h.mem u hu).mpr (Or.inr ⟨p, hp, c, by rw [hpy, hlc]⟩)
      refine ⟨q, ?_, hqu⟩
      apply Classical.byContradiction
      intro hqi
      have := h.sorted i q (by omega) hq
      rw [hqu] at this
      omega

theorem inj_le {n m : Nat} (f : Nat → Nat) (hf : ∀ q < n, f q < m)
    (inj : ∀ p < n, ∀ q < n, f p = f q → p = q) : n ≤ m := by
  have nd : ((List.range n).map f).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map]
    refine List.pairwise_lt_range.imp_of_mem ?_
    intro x y hx hy hxy e
    simp only [List.mem_range] at hx hy
    have := inj x hx y hy e
    omega
  have sub : (List.range n).map f ⊆ List.range m := by
    intro y hy
    simp only [List.mem_map, List.mem_range] at hy ⊢
    obtain ⟨x, hx, rfl⟩ := hy
    exact hf x hx
  have := nd.length_le_of_subset sub
  simpa using this

/-- Facts about the queued node `v = order[i]` that the row loop reads. -/
structure RowPre (σ : Nat) (next0 : Array (Array Int)) (lab : Nat → List Int)
    (next : Array (Array Int)) (fail : Array Int) (v : Nat) : Prop where
  lt : v < next0.size
  ne : v ≠ 0
  fnn : 0 ≤ fail[v]!
  flt : (fail[v]!).toNat < next0.size
  fok : Failure (Trie next0.size lab) (lab v) (lab (fail[v]!).toNat)
  fne : (fail[v]!).toNat ≠ v
  frow : ∀ c < σ, 0 ≤ next[(fail[v]!).toNat]![c]! ∧ (next[(fail[v]!).toNat]![c]!).toNat < next0.size ∧
    Longest (Trie next0.size lab) (lab (fail[v]!).toNat ++ [(c : Int)]) (lab (next[(fail[v]!).toNat]![c]!).toNat)
  orig : ∀ c < σ, next[v]![c]! = next0[v]![c]!

theorem LInv.rowPre {σ : Nat} {S : List (List Int)} {next0 : Array (Array Int)} {fail0 : Array Int}
    {lab : Nat → List Int} {i : Nat} {next : Array (Array Int)} {fail order : Array Int}
    (h : LInv σ S next0 fail0 lab i next fail order) (hi : i < order.size) :
    RowPre σ next0 lab next fail (order[i]!).toNat := by
  have hlt := (h.ordLt i hi).2
  have hne : (order[i]!).toNat ≠ 0 := by
    intro e
    have := h.ordInj i hi 0 (by omega) (by rw [e, h.ordFirst]; rfl)
    have := h.start; omega
  obtain ⟨fnn, flt, fok⟩ := h.failOk i hi hne
  have fshort := fok.2.2.1
  obtain ⟨p, hp, hpf⟩ := h.shallow hi _ _ (Nat.le_refl _) flt fshort
  refine ⟨hlt, hne, fnn, flt, fok, fun e => by rw [e] at fshort; omega, ?_, ?_⟩
  · intro c hc
    have := h.done p hp c hc
    rw [hpf] at this
    exact this
  · intro c hc
    refine h.orig _ hlt (fun q hq e => ?_) c hc
    have := h.ordInj q (by omega) i hi e
    omega

/-- The row loop of `link_row` after the first `k` symbols. -/
structure RInv (σ : Nat) (next0 : Array (Array Int)) (lab : Nat → List Int)
    (next : Array (Array Int)) (fail order : Array Int) (v k : Nat)
    (nx : Array (Array Int)) (fl od : Array Int) : Prop where
  size : nx.size = next0.size
  rows : ∀ x < next0.size, (nx[x]!).size = σ
  failSize : fl.size = next0.size
  other : ∀ x < next0.size, x ≠ v → nx[x]! = next[x]!
  rowDone : ∀ c < k, c < σ → 0 ≤ nx[v]![c]! ∧ (nx[v]![c]!).toNat < next0.size ∧
    Longest (Trie next0.size lab) (lab v ++ [(c : Int)]) (lab (nx[v]![c]!).toNat)
  rowRest : ∀ c, k ≤ c → c < σ → nx[v]![c]! = next[v]![c]!
  failOld : ∀ x < next0.size, (∀ c < k, lab x ≠ lab v ++ [(c : Int)]) → fl[x]! = fail[x]!
  failNew : ∀ x < next0.size, ∀ c < k, lab x = lab v ++ [(c : Int)] → 0 ≤ fl[x]! ∧ (fl[x]!).toNat < next0.size ∧
    Failure (Trie next0.size lab) (lab x) (lab (fl[x]!).toNat)
  ordLe : order.size ≤ od.size
  ordPre : ∀ q < order.size, od[q]! = order[q]!
  ordNew : ∀ q, order.size ≤ q → q < od.size → 0 ≤ od[q]! ∧ (od[q]!).toNat < next0.size ∧
    ∃ c < k, lab (od[q]!).toNat = lab v ++ [(c : Int)]
  ordAll : ∀ x < next0.size, ∀ c < k, lab x = lab v ++ [(c : Int)] →
    ∃ q, order.size ≤ q ∧ q < od.size ∧ (od[q]!).toNat = x
  ordInj : ∀ p, order.size ≤ p → p < od.size → ∀ q, order.size ≤ q → q < od.size →
    (od[p]!).toNat = (od[q]!).toNat → p = q

theorem rinv_start {σ : Nat} {next0 : Array (Array Int)} {lab : Nat → List Int}
    {next : Array (Array Int)} {fail order : Array Int} {v : Nat}
    (size : next.size = next0.size) (rows : ∀ x < next0.size, (next[x]!).size = σ)
    (failSize : fail.size = next0.size) :
    RInv σ next0 lab next fail order v 0 next fail order := by
  refine ⟨size, rows, failSize, fun _ _ _ => rfl, fun c hc => absurd hc (Nat.not_lt_zero _),
    fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ c hc => absurd hc (Nat.not_lt_zero _), Nat.le_refl _,
    fun _ _ => rfl, fun q h1 h2 => absurd h2 (by omega), fun _ _ c hc => absurd hc (Nat.not_lt_zero _),
    fun p h1 h2 => absurd h2 (by omega)⟩

section Step
variable {σ : Nat} {S : List (List Int)} {next0 : Array (Array Int)} {fail0 : Array Int}
    {lab : Nat → List Int} {next : Array (Array Int)} {fail order : Array Int}
    {vI cur : Int} {k : Nat} {nx : Array (Array Int)} {fl od : Array Int}

theorem rinv_read (trie : Shape σ S next0 fail0 lab) (pre : RowPre σ next0 lab next fail vI.toNat)
    (h : RInv σ next0 lab next fail order vI.toNat k nx fl od) (hk : k < σ) (hcur : cur = (k : Int)) :
    get (get nx vI) cur = next0[vI.toNat]![k]! ∧
    get (get nx (get fl vI)) cur = next[(fail[vI.toNat]!).toNat]![k]! := by
  have hck : cur.toNat = k := by omega
  have flv : fl[vI.toNat]! = fail[vI.toNat]! := by
    refine h.failOld _ pre.lt (fun c _ e => ?_)
    have := congrArg List.length e
    simp at this
  constructor
  · rw [get_eq, get_eq, hck, h.rowRest k (Nat.le_refl _) hk, pre.orig k hk]
  · rw [get_eq, get_eq, get_eq, hck, flv, h.other _ pre.flt pre.fne]

theorem rinv_missing (trie : Shape σ S next0 fail0 lab) (pre : RowPre σ next0 lab next fail vI.toNat)
    (h : RInv σ next0 lab next fail order vI.toNat k nx fl od) (hk : k < σ) (hcur : cur = (k : Int))
    (hmiss : get (get nx vI) cur = -1) :
    RInv σ next0 lab next fail order vI.toNat (k + 1)
      (set nx vI (set (get nx vI) cur (get (get nx (get fl vI)) cur))) fl od := by
  obtain ⟨ru, rw'⟩ := rinv_read trie pre h hk hcur
  have hck : cur.toNat = k := by omega
  set v := vI.toNat with hvdef
  set w := get (get nx (get fl vI)) cur with hw
  obtain ⟨w0, wlt, wlong⟩ := pre.frow k hk
  rw [← rw'] at w0 wlt wlong
  have hvs : vI.toNat < nx.size := by rw [h.size]; exact pre.lt
  have hrow : (get nx vI).size = σ := by rw [get_eq]; exact h.rows _ pre.lt
  have missing : ¬ Trie next0.size lab (lab v ++ [(k : Int)]) := by
    rintro ⟨x, hx, e⟩
    have := trie.complete v pre.lt k hk x hx e
    rw [ru] at hmiss
    omega
  have long : Longest (Trie next0.size lab) (lab v ++ [(k : Int)]) (lab w.toNat) :=
    missing_child_transition trie.closed pre.fok missing wlong
  have ent : ∀ x c, (set nx vI (set (get nx vI) cur w))[x]![c]! =
      if x = v then (if c = k then w else nx[v]![c]!) else nx[x]![c]! := by
    intro x c
    rw [getElemBang_set _ _ _ _ hvs]
    by_cases ex : x = v
    · rw [if_pos ex, if_pos ex, getElemBang_set _ _ _ _ (by rw [hrow, hck]; exact hk), hck]
      by_cases ec : c = k
      · simp [ec]
      · simp [ec, get_eq, hvdef]
    · rw [if_neg ex, if_neg ex]
  refine ⟨by simp [h.size], ?_, h.failSize, ?_, ?_, ?_, ?_, ?_, h.ordLe, h.ordPre, ?_, ?_, h.ordInj⟩
  · intro x hx
    rw [getElemBang_set _ _ _ _ hvs]
    by_cases ex : x = v
    · rw [if_pos ex]; simp [hrow]
    · rw [if_neg ex]; exact h.rows x hx
  · intro x hx ex
    rw [getElemBang_set _ _ _ _ hvs, if_neg ex]
    exact h.other x hx ex
  · intro c hc hcσ
    rw [ent, if_pos rfl]
    by_cases ec : c = k
    · subst ec; rw [if_pos rfl]; exact ⟨w0, wlt, long⟩
    · rw [if_neg ec]; exact h.rowDone c (by omega) hcσ
  · intro c hc hcσ
    rw [ent, if_pos rfl, if_neg (by omega)]
    exact h.rowRest c (by omega) hcσ
  · intro x hx hne
    exact h.failOld x hx (fun c hc => hne c (by omega))
  · intro x hx c hc e
    by_cases ec : c = k
    · subst ec; exact absurd ⟨x, hx, e⟩ missing
    · exact h.failNew x hx c (by omega) e
  · intro q h1 h2
    obtain ⟨a0, a1, c, hc, e⟩ := h.ordNew q h1 h2
    exact ⟨a0, a1, c, by omega, e⟩
  · intro x hx c hc e
    by_cases ec : c = k
    · subst ec; exact absurd ⟨x, hx, e⟩ missing
    · exact h.ordAll x hx c (by omega) e

theorem rinv_child (trie : Shape σ S next0 fail0 lab) (pre : RowPre σ next0 lab next fail vI.toNat)
    (h : RInv σ next0 lab next fail order vI.toNat k nx fl od) (hk : k < σ) (hcur : cur = (k : Int))
    (hhit : get (get nx vI) cur ≠ -1) :
    RInv σ next0 lab next fail order vI.toNat (k + 1) nx
      (set fl (get (get nx vI) cur) (get (get nx (get fl vI)) cur)) (od.push (get (get nx vI) cur)) := by
  obtain ⟨ru, rw'⟩ := rinv_read trie pre h hk hcur
  have hck : cur.toNat = k := by omega
  set v := vI.toNat with hvdef
  set w := get (get nx (get fl vI)) cur with hw
  set u := get (get nx vI) cur with hu
  obtain ⟨w0, wlt, wlong⟩ := pre.frow k hk
  rw [← rw'] at w0 wlt wlong
  obtain ⟨u0, ult, ulab⟩ : 0 < u ∧ u.toNat < next0.size ∧ lab u.toNat = lab v ++ [(k : Int)] := by
    rcases trie.edge v pre.lt k hk with e | e
    · rw [← ru] at e; exact absurd e hhit
    · rw [← ru] at e; exact e
  have fail' : Failure (Trie next0.size lab) (lab u.toNat) (lab w.toNat) := by
    rw [ulab]; exact failure_child trie.closed pre.fok wlong
  have hus : u.toNat < fl.size := by rw [h.failSize]; exact ult
  have fent : ∀ x, (set fl u w)[x]! = if x = u.toNat then w else fl[x]! := fun x =>
    getElemBang_set _ _ _ _ hus
  have oent : ∀ q, (od.push u)[q]! = if q < od.size then od[q]! else if q = od.size then u else default :=
    fun q => getBang_push _ _ _
  have labne : ∀ c < k, lab v ++ [(c : Int)] ≠ lab v ++ [(k : Int)] := by
    intro c hc e
    have := (List.append_inj' e rfl).2
    simp at this; omega
  have xu : ∀ x < next0.size, lab x = lab v ++ [(k : Int)] → x = u.toNat := fun x hx e =>
    trie.nodes.inj x hx _ ult (by rw [e, ulab])
  refine ⟨h.size, h.rows, by simp [h.failSize], h.other, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc hcσ
    by_cases ec : c = k
    · subst ec
      have e : nx[v]![c]! = u := by rw [hu, get_eq, get_eq, hck]
      rw [e]
      refine ⟨by omega, ult, ?_⟩
      rw [ulab]; exact child_transition ⟨u.toNat, ult, ulab⟩
    · exact h.rowDone c (by omega) hcσ
  · intro c hc hcσ
    exact h.rowRest c (by omega) hcσ
  · intro x hx hne
    rw [fent, if_neg (fun e => hne k (Nat.lt_succ_self k) (by rw [e, ulab]))]
    exact h.failOld x hx (fun c hc => hne c (by omega))
  · intro x hx c hc e
    by_cases ec : c = k
    · subst ec
      have := xu x hx e
      subst this
      rw [fent, if_pos rfl]
      exact ⟨w0, wlt, fail'⟩
    · have xne : x ≠ u.toNat := by
        intro ex; subst ex
        exact labne c (by omega) (by rw [← e, ulab])
      rw [fent, if_neg xne]
      exact h.failNew x hx c (by omega) e
  · simp; have := h.ordLe; omega
  · intro q hq
    rw [oent, if_pos (by have := h.ordLe; omega)]
    exact h.ordPre q hq
  · intro q h1 h2
    simp only [Array.size_push] at h2
    rw [oent]
    by_cases hq : q < od.size
    · rw [if_pos hq]
      obtain ⟨a0, a1, c, hc, e⟩ := h.ordNew q h1 hq
      exact ⟨a0, a1, c, by omega, e⟩
    · rw [if_neg hq, if_pos (by omega)]
      exact ⟨by omega, ult, k, Nat.lt_succ_self k, ulab⟩
  · intro x hx c hc e
    by_cases ec : c = k
    · subst ec
      refine ⟨od.size, h.ordLe, by simp, ?_⟩
      rw [oent, if_neg (Nat.lt_irrefl _), if_pos rfl]
      exact (xu x hx e).symm
    · obtain ⟨q, h1, h2, e2⟩ := h.ordAll x hx c (by omega) e
      refine ⟨q, h1, by simp; omega, ?_⟩
      rw [oent, if_pos h2]; exact e2
  · have key : ∀ q, order.size ≤ q → q < od.size → (od[q]!).toNat ≠ u.toNat := by
      intro q h1 h2 e
      obtain ⟨_, _, c, hc, el⟩ := h.ordNew q h1 h2
      exact labne c hc (by rw [← el, e, ulab])
    intro p h1 h2 q h3 h4 e
    simp only [Array.size_push] at h2 h4
    rw [oent, oent] at e
    by_cases hp : p < od.size <;> by_cases hq : q < od.size
    · rw [if_pos hp, if_pos hq] at e; exact h.ordInj p h1 hp q h3 hq e
    · rw [if_pos hp, if_neg hq, if_pos (by omega)] at e; exact absurd e (key p h1 hp)
    · rw [if_neg hp, if_pos (by omega), if_pos hq] at e; exact absurd e.symm (key q h3 hq)
    · omega
end Step

theorem link_row_spec {σ : Nat} {S : List (List Int)} {next0 : Array (Array Int)} {fail0 : Array Int}
    {lab : Nat → List Int} {i : Nat} (a : cp.AhoCorasick)
    (h : LInv σ S next0 fail0 lab i a.next a.fail a.order) (hsig : a.sigma = σ) (hi : i < a.order.size)
    (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.AhoCorasick.link_row a (a.order[i]!)
    ⦃⇓ r c => ⌜r.sigma = a.sigma ∧ r.base = a.base ∧ r.node_of = a.node_of ∧
      RInv σ next0 lab a.next a.fail a.order (a.order[i]!).toNat σ r.next r.fail r.order ∧
      c ≤ t0 + 1 + 2 * σ⌝⦄ := by
  have pre := h.rowPre hi
  have trie := h.trie
  mvcgen [cp.AhoCorasick.link_row]
  case inv1 =>
    exact ⇓⟨xs, st⟩ c => ⌜RInv σ next0 lab a.next a.fail a.order (a.order[i]!).toNat xs.prefix.length
      st.1 st.2.1 st.2.2 ∧ c ≤ t0 + 1 + 2 * xs.prefix.length⌝
  case vc1.step.isTrue =>
    rename_i s0 h0 sg bs nx0 fl0 od0 no pref cur suff hcur b nx bs2 fl od sb hinv u w hdec nx'
    obtain ⟨hR, hc⟩ := hinv
    simp only at hR hc
    have e1 := range_cursor hcur
    have e2 := range_prefix_length hcur
    simp only [sg, hsig] at e2
    have hk : pref.length < σ := by omega
    refine ⟨?_, ?_⟩
    · simp only [List.length_append, List.length_singleton]
      exact rinv_missing trie pre hR hk (by omega) (of_decide_eq_true hdec)
    · simp only [List.length_append, List.length_singleton]; omega
  case vc2.step.isFalse =>
    rename_i s0 h0 sg bs nx0 fl0 od0 no pref cur suff hcur b nx bs2 fl od sb hinv u w hdec fl' od'
    obtain ⟨hR, hc⟩ := hinv
    simp only at hR hc
    have e1 := range_cursor hcur
    have e2 := range_prefix_length hcur
    simp only [sg, hsig] at e2
    have hk : pref.length < σ := by omega
    refine ⟨?_, ?_⟩
    · simp only [List.length_append, List.length_singleton]
      exact rinv_child trie pre hR hk (by omega) (fun e => hdec (decide_eq_true e))
    · simp only [List.length_append, List.length_singleton]; omega
  case vc3.pre =>
    exact ⟨rinv_start h.size h.rows h.failSize, by simp; omega⟩
  case vc4.post.success =>
    rename_i s0 h0 sg bs nx0 fl0 od0 no r nx bs2 fl od sb hinv
    obtain ⟨hR, hc⟩ := hinv
    have hl : (range 0 sg).length = σ := by simp [range, sg, hsig]
    rw [hl] at hR hc
    exact ⟨rfl, rfl, rfl, hR, by omega⟩
  all_goals simp

/-- A child of the queued node is not yet queued. -/
theorem LInv.child_fresh {σ : Nat} {S : List (List Int)} {next0 : Array (Array Int)} {fail0 : Array Int}
    {lab : Nat → List Int} {i : Nat} {next : Array (Array Int)} {fail order : Array Int}
    (h : LInv σ S next0 fail0 lab i next fail order) (hi : i < order.size) :
    ∀ q < order.size, ∀ c : Int, lab (order[q]!).toNat ≠ lab (order[i]!).toNat ++ [c] := by
  intro q hq c e
  have hx := (h.ordLt q hq).2
  rcases (h.mem _ hx).mp ⟨q, hq, rfl⟩ with e0 | ⟨p, hp, c', e'⟩
  · rw [e0, h.trie.nodes.root] at e
    simp at e
  · rw [e'] at e
    have := (List.append_inj' e rfl).1
    have := h.ordInj p (by have := h.le; omega) i hi
      (h.trie.nodes.inj _ (h.ordLt p (by have := h.le; omega)).2 _ (h.ordLt i hi).2 this)
    omega

theorem link_advance {σ : Nat} {S : List (List Int)} {next0 : Array (Array Int)} {fail0 : Array Int}
    {lab : Nat → List Int} {i : Nat} {next : Array (Array Int)} {fail order : Array Int}
    {nx : Array (Array Int)} {fl od : Array Int}
    (h : LInv σ S next0 fail0 lab i next fail order) (hi : i < order.size)
    (R : RInv σ next0 lab next fail order (order[i]!).toNat σ nx fl od) :
    LInv σ S next0 fail0 lab (i + 1) nx fl od := by
  set v := (order[i]!).toNat with hv
  have fresh := h.child_fresh hi
  have hvN := (h.ordLt i hi).2
  have hOle := R.ordLe
  -- every entry is an old entry or a child of `v`
  have newLen : ∀ q, order.size ≤ q → q < od.size → (lab (od[q]!).toNat).length = (lab v).length + 1 := by
    intro q h1 h2
    obtain ⟨_, _, c, _, e⟩ := R.ordNew q h1 h2
    rw [e]; simp
  have allLe : ∀ q < od.size, (lab (od[q]!).toNat).length ≤ (lab v).length + 1 := by
    intro q hq
    by_cases ho : q < order.size
    · rw [R.ordPre q ho]; exact h.front hi q ho
    · rw [newLen q (by omega) hq]
  have odi : od[i]! = order[i]! := R.ordPre i hi
  refine ⟨h.trie, R.size, R.rows, R.failSize, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- ordLt
    intro q hq
    by_cases ho : q < order.size
    · rw [R.ordPre q ho]; exact h.ordLt q ho
    · obtain ⟨a0, a1, _⟩ := R.ordNew q (by omega) hq; exact ⟨a0, a1⟩
  · -- ordInj
    intro p hp q hq e
    by_cases po : p < order.size <;> by_cases qo : q < order.size
    · rw [R.ordPre p po, R.ordPre q qo] at e; exact h.ordInj p po q qo e
    · obtain ⟨_, _, c, _, el⟩ := R.ordNew q (by omega) hq
      rw [R.ordPre p po] at e
      exact absurd (by rw [e, el]) (fresh p po c)
    · obtain ⟨_, _, c, _, el⟩ := R.ordNew p (by omega) hp
      rw [R.ordPre q qo] at e
      exact absurd (by rw [← e, el]) (fresh q qo c)
    · exact R.ordInj p (by omega) hp q (by omega) hq e
  · -- ordFirst
    rw [R.ordPre 0 (by omega)]; exact h.ordFirst
  · -- sorted
    intro p q hpq hq
    by_cases qo : q < order.size
    · rw [R.ordPre p (by omega), R.ordPre q qo]; exact h.sorted p q hpq qo
    · rw [newLen q (by omega) hq]; exact allLe p (by omega)
  · -- front
    intro hi1 q hq
    have : (lab v).length ≤ (lab (od[i + 1]!).toNat).length := by
      by_cases ho : i + 1 < order.size
      · rw [R.ordPre _ ho]; exact h.sorted i (i + 1) (by omega) ho
      · rw [newLen _ (by omega) hi1]; omega
    have := allLe q hq
    omega
  · -- mem
    intro u hu
    constructor
    · rintro ⟨q, hq, rfl⟩
      by_cases qo : q < order.size
      · rw [R.ordPre q qo]
        rcases (h.mem _ (h.ordLt q qo).2).mp ⟨q, qo, rfl⟩ with e | ⟨p, hp, c, e⟩
        · exact Or.inl e
        · exact Or.inr ⟨p, by omega, c, by rw [e, R.ordPre p (by omega)]⟩
      · obtain ⟨_, _, c, _, el⟩ := R.ordNew q (by omega) hq
        exact Or.inr ⟨i, by omega, c, by rw [el, odi]⟩
    · rintro (e | ⟨p, hp, c, e⟩)
      · obtain ⟨q, hq, eq⟩ := (h.mem u hu).mpr (Or.inl e)
        exact ⟨q, by omega, by rw [R.ordPre q hq]; exact eq⟩
      · by_cases pi : p < i
        · rw [R.ordPre p (by omega)] at e
          obtain ⟨q, hq, eq⟩ := (h.mem u hu).mpr (Or.inr ⟨p, pi, c, e⟩)
          exact ⟨q, by omega, by rw [R.ordPre q hq]; exact eq⟩
        · have pe : p = i := by omega
          subst pe
          rw [odi] at e
          have hc := h.trie.alpha u hu c (by rw [e]; simp)
          have ec : c = ((c.toNat : Nat) : Int) := by omega
          rw [ec] at e
          obtain ⟨q, _, hq, eq⟩ := R.ordAll u hu c.toNat (by omega) e
          exact ⟨q, hq, eq⟩
  · -- done
    intro p hp c hc
    by_cases pi : p < i
    · rw [R.ordPre p (by omega)]
      have hne : (order[p]!).toNat ≠ v := fun e => by
        have := h.ordInj p (by omega) i hi e; omega
      rw [R.other _ (h.ordLt p (by omega)).2 hne]
      exact h.done p pi c hc
    · have pe : p = i := by omega
      subst pe
      rw [odi]
      exact R.rowDone c hc hc
  · -- orig
    intro x hx hnot c hc
    have xv : x ≠ v := fun e => hnot i (by omega) (by rw [odi, e])
    rw [R.other x hx xv]
    exact h.orig x hx (fun p hp e => hnot p (by omega) (by rw [R.ordPre p (by omega)]; exact e)) c hc
  · -- failOk
    intro q hq hne
    by_cases qo : q < order.size
    · rw [R.ordPre q qo] at hne ⊢
      rw [R.failOld _ (h.ordLt q qo).2 (fun c _ => fresh q qo c)]
      exact h.failOk q qo hne
    · obtain ⟨_, a1, c, hc, el⟩ := R.ordNew q (by omega) hq
      exact R.failNew _ a1 c hc el
  · rw [R.failOld 0 h.trie.nodes.pos (fun c _ e => by rw [h.trie.nodes.root] at e; simp at e)]
    exact h.failRoot

theorem failure_single (T : List Int → Prop) (root : T []) (c : Int) : Failure T [c] [] :=
  ⟨root, List.nil_suffix, by simp, fun p _ _ hl => by simp at hl ⊢; omega⟩

section Root
variable {σ : Nat} {S : List (List Int)} {next0 : Array (Array Int)} {fail0 : Array Int}
    {lab : Nat → List Int} {cur : Int} {k : Nat} {nx : Array (Array Int)} {fl od : Array Int}

theorem root_read (trie : Shape σ S next0 fail0 lab)
    (h : RInv σ next0 lab next0 fail0 ([0] : List Int).toArray 0 k nx fl od) (hk : k < σ) (hcur : cur = (k : Int)) :
    get (get nx 0) cur = next0[0]![k]! := by
  have hck : cur.toNat = k := by omega
  rw [get_eq, get_eq, hck]
  exact h.rowRest k (Nat.le_refl _) hk

theorem root_missing (trie : Shape σ S next0 fail0 lab)
    (h : RInv σ next0 lab next0 fail0 ([0] : List Int).toArray 0 k nx fl od) (hk : k < σ) (hcur : cur = (k : Int))
    (hmiss : get (get nx 0) cur = -1) :
    RInv σ next0 lab next0 fail0 ([0] : List Int).toArray 0 (k + 1) (set nx 0 (set (get nx 0) cur 0)) fl od := by
  have ru := root_read trie h hk hcur
  have hck : cur.toNat = k := by omega
  have pos := trie.nodes.pos
  have hvs : (0 : Int).toNat < nx.size := by rw [h.size]; exact pos
  have hrow : (get nx 0).size = σ := by rw [get_eq]; exact h.rows _ pos
  have missing : ¬ Trie next0.size lab (lab 0 ++ [(k : Int)]) := by
    rintro ⟨x, hx, e⟩
    have := trie.complete 0 pos k hk x hx e
    rw [ru] at hmiss
    omega
  have long : Longest (Trie next0.size lab) (lab 0 ++ [(k : Int)]) (lab (0 : Int).toNat) := by
    have e : lab (0 : Int).toNat = [] := trie.nodes.root
    rw [e, trie.nodes.root] at *
    exact missing_root_transition ⟨0, pos, trie.nodes.root⟩ missing
  have ent : ∀ x c, (set nx 0 (set (get nx 0) cur 0))[x]![c]! =
      if x = 0 then (if c = k then (0 : Int) else nx[0]![c]!) else nx[x]![c]! := by
    intro x c
    rw [getElemBang_set _ _ _ _ hvs]
    by_cases ex : x = 0
    · simp only [Int.toNat_zero, ex, if_true]
      rw [getElemBang_set _ _ _ _ (by rw [hrow, hck]; exact hk), hck]
      by_cases ec : c = k
      · simp [ec]
      · simp [ec, get_eq]
    · simp [ex]
  refine ⟨by simp [h.size], ?_, h.failSize, ?_, ?_, ?_, ?_, ?_, h.ordLe, h.ordPre, ?_, ?_, h.ordInj⟩
  · intro x hx
    rw [getElemBang_set _ _ _ _ hvs]
    by_cases ex : x = 0
    · simp [ex, hrow]
    · simp only [Int.toNat_zero, ex, if_false]; exact h.rows x hx
  · intro x hx ex
    rw [getElemBang_set _ _ _ _ hvs]
    simp only [Int.toNat_zero, ex, if_false]
    exact h.other x hx ex
  · intro c hc hcσ
    rw [ent, if_pos rfl]
    by_cases ec : c = k
    · subst ec; rw [if_pos rfl]; exact ⟨Int.le_refl _, pos, long⟩
    · rw [if_neg ec]; exact h.rowDone c (by omega) hcσ
  · intro c hc hcσ
    rw [ent, if_pos rfl, if_neg (by omega)]
    exact h.rowRest c (by omega) hcσ
  · intro x hx hne
    exact h.failOld x hx (fun c hc => hne c (by omega))
  · intro x hx c hc e
    by_cases ec : c = k
    · subst ec; exact absurd ⟨x, hx, e⟩ missing
    · exact h.failNew x hx c (by omega) e
  · intro q h1 h2
    obtain ⟨a0, a1, c, hc, e⟩ := h.ordNew q h1 h2
    exact ⟨a0, a1, c, by omega, e⟩
  · intro x hx c hc e
    by_cases ec : c = k
    · subst ec; exact absurd ⟨x, hx, e⟩ missing
    · exact h.ordAll x hx c (by omega) e

theorem root_child (trie : Shape σ S next0 fail0 lab)
    (h : RInv σ next0 lab next0 fail0 ([0] : List Int).toArray 0 k nx fl od) (hk : k < σ) (hcur : cur = (k : Int))
    (hhit : get (get nx 0) cur ≠ -1) :
    RInv σ next0 lab next0 fail0 ([0] : List Int).toArray 0 (k + 1) nx fl (od.push (get (get nx 0) cur)) := by
  have ru := root_read trie h hk hcur
  have hck : cur.toNat = k := by omega
  have pos := trie.nodes.pos
  set u := get (get nx 0) cur with hu
  obtain ⟨u0, ult, ulab⟩ : 0 < u ∧ u.toNat < next0.size ∧ lab u.toNat = lab 0 ++ [(k : Int)] := by
    rcases trie.edge 0 pos k hk with e | e
    · rw [← ru] at e; exact absurd e hhit
    · rw [← ru] at e; exact e
  have oent : ∀ q, (od.push u)[q]! = if q < od.size then od[q]! else if q = od.size then u else default :=
    fun q => getBang_push _ _ _
  have labne : ∀ c < k, lab 0 ++ [(c : Int)] ≠ lab 0 ++ [(k : Int)] := by
    intro c hc e
    have := (List.append_inj' e rfl).2
    simp at this; omega
  have xu : ∀ x < next0.size, lab x = lab 0 ++ [(k : Int)] → x = u.toNat := fun x hx e =>
    trie.nodes.inj x hx _ ult (by rw [e, ulab])
  have hsz1 : ([0] : List Int).toArray.size = 1 := rfl
  refine ⟨h.size, h.rows, h.failSize, h.other, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc hcσ
    by_cases ec : c = k
    · subst ec
      have e : nx[0]![c]! = u := by rw [hu, get_eq, get_eq, hck]; rfl
      rw [e]
      refine ⟨by omega, ult, ?_⟩
      rw [ulab]; exact child_transition ⟨u.toNat, ult, ulab⟩
    · exact h.rowDone c (by omega) hcσ
  · intro c hc hcσ
    exact h.rowRest c (by omega) hcσ
  · intro x hx hne
    exact h.failOld x hx (fun c hc => hne c (by omega))
  · intro x hx c hc e
    by_cases ec : c = k
    · subst ec
      have := xu x hx e
      subst this
      have fz : fl[u.toNat]! = fail0[u.toNat]! :=
        h.failOld _ ult (fun c hc el => labne c hc (by rw [← el, ulab]))
      rw [fz, trie.failZero _ ult]
      refine ⟨Int.le_refl _, pos, ?_⟩
      have e : lab (0 : Int).toNat = [] := trie.nodes.root
      rw [ulab, e, trie.nodes.root]
      exact failure_single (Trie next0.size lab) ⟨0, pos, trie.nodes.root⟩ _
    · exact h.failNew x hx c (by omega) e
  · simp only [Array.size_push]; have := h.ordLe; omega
  · intro q hq
    rw [oent, if_pos (by have := h.ordLe; omega)]
    exact h.ordPre q hq
  · intro q h1 h2
    simp only [Array.size_push] at h2
    rw [oent]
    by_cases hq : q < od.size
    · rw [if_pos hq]
      obtain ⟨a0, a1, c, hc, e⟩ := h.ordNew q h1 hq
      exact ⟨a0, a1, c, by omega, e⟩
    · rw [if_neg hq, if_pos (by omega)]
      exact ⟨by omega, ult, k, Nat.lt_succ_self k, ulab⟩
  · intro x hx c hc e
    by_cases ec : c = k
    · subst ec
      refine ⟨od.size, h.ordLe, by simp, ?_⟩
      rw [oent, if_neg (Nat.lt_irrefl _), if_pos rfl]
      exact (xu x hx e).symm
    · obtain ⟨q, h1, h2, e2⟩ := h.ordAll x hx c (by omega) e
      refine ⟨q, h1, by simp; omega, ?_⟩
      rw [oent, if_pos h2]; exact e2
  · have key : ∀ q, ([0] : List Int).toArray.size ≤ q → q < od.size → (od[q]!).toNat ≠ u.toNat := by
      intro q h1 h2 e
      obtain ⟨_, _, c, hc, el⟩ := h.ordNew q h1 h2
      exact labne c hc (by rw [← el, e, ulab])
    intro p h1 h2 q h3 h4 e
    simp only [Array.size_push] at h2 h4
    rw [oent, oent] at e
    by_cases hp : p < od.size <;> by_cases hq : q < od.size
    · rw [if_pos hp, if_pos hq] at e; exact h.ordInj p h1 hp q h3 hq e
    · rw [if_pos hp, if_neg hq, if_pos (by omega)] at e; exact absurd e (key p h1 hp)
    · rw [if_neg hp, if_pos (by omega), if_pos hq] at e; exact absurd e.symm (key q h3 hq)
    · omega

/-- After the root row the breadth-first invariant holds at `i = 1`. -/
theorem root_linv (trie : Shape σ S next0 fail0 lab)
    (R : RInv σ next0 lab next0 fail0 ([0] : List Int).toArray 0 σ nx fl od) :
    LInv σ S next0 fail0 lab 1 nx fl od := by
  have pos := trie.nodes.pos
  have hsz1 : ([0] : List Int).toArray.size = 1 := rfl
  have hOle := R.ordLe
  rw [hsz1] at hOle
  have od0 : od[0]! = 0 := R.ordPre 0 (by decide)
  have newLen : ∀ q, 1 ≤ q → q < od.size → (lab (od[q]!).toNat).length = 1 := by
    intro q h1 h2
    obtain ⟨_, _, c, _, e⟩ := R.ordNew q h1 h2
    rw [e, trie.nodes.root]; simp
  have len0 : (lab (od[0]!).toNat).length = 0 := by rw [od0]; simp [trie.nodes.root]
  have notRoot : ∀ q, 1 ≤ q → q < od.size → (od[q]!).toNat ≠ 0 := by
    intro q h1 h2 e
    have := newLen q h1 h2
    rw [e, trie.nodes.root] at this; simp at this
  refine ⟨trie, R.size, R.rows, R.failSize, Nat.le_refl _, hOle, ?_, ?_, od0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    by_cases q0 : q = 0
    · subst q0; rw [od0]; exact ⟨Int.le_refl _, pos⟩
    · obtain ⟨a0, a1, _⟩ := R.ordNew q (by omega) hq; exact ⟨a0, a1⟩
  · intro p hp q hq e
    by_cases p0 : p = 0 <;> by_cases q0 : q = 0
    · omega
    · subst p0; rw [od0] at e; exact absurd e.symm (notRoot q (by omega) hq)
    · subst q0; rw [od0] at e; exact absurd e (notRoot p (by omega) hp)
    · exact R.ordInj p (by omega) hp q (by omega) hq e
  · intro p q hpq hq
    by_cases q0 : q = 0
    · subst q0; have : p = 0 := by omega
      subst this; exact Nat.le_refl _
    · rw [newLen q (by omega) hq]
      by_cases p0 : p = 0
      · subst p0; rw [len0]; omega
      · rw [newLen p (by omega) (by omega)]
  · intro h1 q hq
    rw [newLen 1 (Nat.le_refl _) h1]
    by_cases q0 : q = 0
    · subst q0; rw [len0]; omega
    · rw [newLen q (by omega) hq]; omega
  · intro u hu
    constructor
    · rintro ⟨q, hq, rfl⟩
      by_cases q0 : q = 0
      · subst q0; rw [od0]; exact Or.inl rfl
      · obtain ⟨_, _, c, _, el⟩ := R.ordNew q (by omega) hq
        exact Or.inr ⟨0, by omega, c, by rw [el, od0]; rfl⟩
    · rintro (e | ⟨p, hp, c, e⟩)
      · exact ⟨0, by omega, by rw [od0, e]; rfl⟩
      · have : p = 0 := by omega
        subst this
        rw [od0] at e
        have hc := trie.alpha u hu c (by rw [e]; simp)
        have ec : c = ((c.toNat : Nat) : Int) := by omega
        rw [ec] at e
        obtain ⟨q, _, hq, eq⟩ := R.ordAll u hu c.toNat (by omega) e
        exact ⟨q, hq, eq⟩
  · intro p hp c hc
    have : p = 0 := by omega
    subst this
    rw [od0]
    exact R.rowDone c hc hc
  · intro x hx hnot c hc
    have x0 : x ≠ 0 := fun e => hnot 0 (by omega) (by rw [od0, e]; rfl)
    rw [R.other x hx x0]
  · intro q hq hne
    by_cases q0 : q = 0
    · subst q0; rw [od0] at hne; exact absurd rfl hne
    · obtain ⟨_, a1, c, hc, el⟩ := R.ordNew q (by omega) hq
      exact R.failNew _ a1 c hc el
  · rw [R.failOld 0 pos (fun c _ e => by rw [trie.nodes.root] at e; simp at e)]
    exact trie.failZero 0 pos
end Root

/-- When the queue is exhausted every node has been queued. -/
theorem LInv.all_in {σ : Nat} {S : List (List Int)} {next0 : Array (Array Int)} {fail0 : Array Int}
    {lab : Nat → List Int} {i : Nat} {next : Array (Array Int)} {fail order : Array Int}
    (h : LInv σ S next0 fail0 lab i next fail order) (hi : i = order.size) :
    ∀ u < next0.size, ∃ q < order.size, (order[q]!).toNat = u := by
  have main : ∀ n u, (lab u).length ≤ n → u < next0.size → ∃ q < order.size, (order[q]!).toNat = u := by
    intro n
    induction n with
    | zero =>
      intro u hn hu
      exact (h.mem u hu).mpr (Or.inl (h.trie.nodes.inj u hu 0 h.trie.nodes.pos
        (by rw [List.eq_nil_of_length_eq_zero (show (lab u).length = 0 by omega), h.trie.nodes.root])))
    | succ n ih =>
      intro u hn hu
      by_cases e : lab u = []
      · exact (h.mem u hu).mpr (Or.inl (h.trie.nodes.inj u hu 0 h.trie.nodes.pos (by rw [e, h.trie.nodes.root])))
      · obtain ⟨l, c, hlc⟩ : ∃ l c, lab u = l ++ [c] := by
          obtain ⟨l, c, h'⟩ := List.eq_nil_or_concat (lab u) |>.resolve_left e
          exact ⟨l, c, by rw [h']; simp⟩
        have hT : Trie next0.size lab l := h.trie.closed (by rw [hlc]; exact List.prefix_append _ _) ⟨u, hu, rfl⟩
        obtain ⟨y, hy, rfl⟩ := hT
        have hyl : (lab y).length + 1 = (lab u).length := by rw [hlc]; simp
        obtain ⟨p, hp, hpy⟩ := ih y (by omega) hy
        exact (h.mem u hu).mpr (Or.inr ⟨p, by omega, c, by rw [hpy, hlc]⟩)
  exact fun u hu => main _ u (Nat.le_refl _) hu

theorem linv_ready {σ : Nat} {S : List (List Int)} {lab : Nat → List Int} {i : Nat} {a r : cp.AhoCorasick}
    (T : TInv σ S a lab) (h : LInv σ S a.next a.fail lab i r.next r.fail r.order)
    (hi : i = r.order.size) (hno : r.node_of = a.node_of) : Ready r σ S lab := by
  have allIn := h.all_in hi
  have hs := h.size
  have trie := h.trie
  have ordle : r.order.size ≤ a.next.size :=
    inj_le (fun q => (r.order[q]!).toNat) (fun q hq => (h.ordLt q hq).2) h.ordInj
  have ordge : a.next.size ≤ r.order.size := by
    classical
    let g : Nat → Nat := fun t => if ht : t < a.next.size then Classical.choose (allIn t ht) else 0
    have gs : ∀ t (ht : t < a.next.size), g t < r.order.size ∧ (r.order[g t]!).toNat = t := by
      intro t ht
      simp only [g, dif_pos ht]
      exact Classical.choose_spec (allIn t ht)
    refine inj_le g (fun t ht => (gs t ht).1) ?_
    intro p hp q hq e
    rw [← (gs p hp).2, ← (gs q hq).2, e]
  have osz : r.order.size = a.next.size := by omega
  refine ⟨by rw [hs]; exact trie.nodes, by rw [hs]; exact trie.closed, ?_, ?_, ?_, by rw [hs, osz], ?_, ?_,
    by rw [hno]; exact T.nodeSize, ?_⟩
  · intro v hv c c0 cσ
    rw [hs] at hv ⊢
    obtain ⟨p, hp, hpv⟩ := allIn v hv
    have hc : c = ((c.toNat : Nat) : Int) := by omega
    have := h.done p (by omega) c.toNat (by omega)
    rw [hpv, ← hc] at this
    exact this
  · intro u hu
    rw [hs] at hu
    by_cases u0 : u = 0
    · subst u0; rw [h.failRoot]
    · obtain ⟨q, hq, hqu⟩ := allIn u hu
      have := h.failOk q hq (by rw [hqu]; exact u0)
      rw [hqu] at this
      exact this.1
  · intro u hu u0
    rw [hs] at hu ⊢
    obtain ⟨q, hq, hqu⟩ := allIn u hu
    have := h.failOk q hq (by rw [hqu]; exact u0)
    rw [hqu] at this
    exact ⟨this.2.1, this.2.2⟩
  · intro q hq
    rw [hs] at hq
    exact (h.ordLt q (by omega)).1
  · rw [hs]
    refine ⟨fun q hq => (h.ordLt q (by omega)).2, fun t ht => ?_, fun p hp q hq e => h.ordInj p (by omega) q (by omega) e,
      by rw [h.ordFirst]; rfl, fun p q hpq hq => h.sorted p q hpq (by omega)⟩
    obtain ⟨q, hq, e⟩ := allIn t ht
    exact ⟨q, by omega, e⟩
  · intro j hj
    rw [hno, hs]
    exact T.nodeOf j hj

theorem LInv.order_le {σ : Nat} {S : List (List Int)} {next0 : Array (Array Int)} {fail0 : Array Int}
    {lab : Nat → List Int} {i : Nat} {next : Array (Array Int)} {fail order : Array Int}
    (h : LInv σ S next0 fail0 lab i next fail order) : order.size ≤ next0.size :=
  inj_le (fun q => (order[q]!).toNat) (fun q hq => (h.ordLt q hq).2) h.ordInj

theorem link_spec {σ : Nat} {S : List (List Int)} {lab : Nat → List Int} (a : cp.AhoCorasick)
    (T : TInv σ S a lab) (hN : a.next.size + 1 < fuel) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.AhoCorasick.link a
    ⦃⇓ r c => ⌜Ready r σ S lab ∧ r.sigma = a.sigma ∧ r.base = a.base ∧
      c ≤ t0 + 3 + 2 * σ + a.next.size * (2 * σ + 2)⌝⦄ := by
  have trie := T.shape
  have hord : a.order.push 0 = ([0] : List Int).toArray := by
    rw [Array.eq_empty_of_size_eq_zero T.orderEmpty]; rfl
  mvcgen [cp.AhoCorasick.link]
  case inv1 =>
    exact ⇓⟨xs, nx, od⟩ c => ⌜RInv σ a.next lab a.next a.fail ([0] : List Int).toArray 0 xs.prefix.length nx a.fail od ∧
      c ≤ t0 + 2 + 2 * xs.prefix.length⌝
  case vc4.inv =>
    exact ⟨fun ⟨sg, bs, nx, fl, od, no, i⟩ t => ⌜sg = a.sigma ∧ bs = a.base ∧ no = a.node_of ∧ 1 ≤ i ∧
        LInv σ S a.next a.fail lab i.toNat nx fl od ∧
        t ≤ t0 + 2 + 2 * σ + (i.toNat - 1) * (2 * σ + 2)⌝,
      fun ⟨sg, bs, nx, fl, od, no, i⟩ t => ⌜Ready ⟨sg, bs, nx, fl, od, no⟩ σ S lab ∧ sg = a.sigma ∧ bs = a.base ∧
        t ≤ t0 + 3 + 2 * σ + a.next.size * (2 * σ + 2)⌝,
      fun ⟨_, _, _, _, _, _, i⟩ => a.next.size + 1 - i.toNat⟩
  case vc6.step.isFalse =>
    rename_i b _ _ _ _ _ _ _ _ _ _ _ _ s hinv hlt
    rcases b with ⟨sg, bs, nx, fl, od, no, i⟩
    simp +zetaDelta only [Prod.fst, Prod.snd] at *
    obtain ⟨hsg, hbs, hno, hi1, hL, hc⟩ := hinv
    have hlt0 : i < size od := by simpa using hlt
    have hlt' : i.toNat < od.size := by simp only [size] at hlt0; omega
    have hsig : (⟨sg, bs, nx, fl, od, no⟩ : cp.AhoCorasick).sigma = σ := by simp [hsg, T.sigma]
    refine (Triple.iff.mp (wp_of_triple (fun t => link_row_spec (⟨sg, bs, nx, fl, od, no⟩ : cp.AhoCorasick)
      hL hsig hlt' t))) (s + 1) ?_
    intro r c hr
    simp only [WP.pure]
    try dsimp only
    obtain ⟨e1, e2, e3, hR, hc2⟩ := hr
    have hA := link_advance hL hlt' hR
    have hle := hL.order_le
    have hi' : (i + 1).toNat = i.toNat + 1 := by omega
    have hK : (i.toNat - 1) * (2 * σ + 2) + (2 * σ + 2) = i.toNat * (2 * σ + 2) := by
      rw [← Nat.succ_mul]; congr 1; omega
    refine ⟨⟨by simp [e1, hsg], by simp [e2, hbs], by simp [e3, hno], by omega, ?_, ?_⟩, ?_⟩
    · rw [hi']; exact hA
    · rw [hi', Nat.add_sub_cancel]; omega
    · show a.next.size + 1 - (i + 1).toNat < a.next.size + 1 - i.toNat
      omega
  case vc1.step.isTrue =>
    rename_i s0 h0 sg bs nx0 fl0 od0 no od1 pref cur suff hcur b nx od sb hinv u hdec nx'
    obtain ⟨hR, hc⟩ := hinv
    simp only at hR hc
    have e1 := range_cursor hcur
    have e2 := range_prefix_length hcur
    simp only [sg, T.sigma] at e2
    have hk : pref.length < σ := by omega
    refine ⟨?_, ?_⟩
    · simp only [List.length_append, List.length_singleton]
      exact root_missing trie hR hk (by omega) (of_decide_eq_true hdec)
    · simp only [List.length_append, List.length_singleton]; omega
  case vc2.step.isFalse =>
    rename_i s0 h0 sg bs nx0 fl0 od0 no od1 pref cur suff hcur b nx od sb hinv u hdec od'
    obtain ⟨hR, hc⟩ := hinv
    simp only at hR hc
    have e1 := range_cursor hcur
    have e2 := range_prefix_length hcur
    simp only [sg, T.sigma] at e2
    have hk : pref.length < σ := by omega
    refine ⟨?_, ?_⟩
    · simp only [List.length_append, List.length_singleton]
      exact root_child trie hR hk (by omega) (fun e => hdec (decide_eq_true e))
    · simp only [List.length_append, List.length_singleton]; omega
  case vc3.pre =>
    rename_i s0 h0 sg bs nx0 fl0 od0 no od1
    refine ⟨?_, by simp; omega⟩
    have e : od1 = ([0] : List Int).toArray := hord
    rw [e]
    exact rinv_start rfl trie.rows trie.failSize
  case vc5.step.isTrue =>
    rename_i b _ _ _ _ _ _ _ _ _ _ _ _ s hinv hge
    rcases b with ⟨sg, bs, nx, fl, od, no, i⟩
    simp +zetaDelta only [Prod.fst, Prod.snd] at *
    obtain ⟨hsg, hbs, hno, hi1, hL, hc⟩ := hinv
    have hge0 : ¬ i < size od := by simpa using hge
    have hieq : i.toNat = od.size := by have := hL.le; simp only [size] at hge0; omega
    have hle := hL.order_le
    have hK : (i.toNat - 1) * (2 * σ + 2) ≤ a.next.size * (2 * σ + 2) :=
      Nat.mul_le_mul_right _ (by omega)
    refine ⟨linv_ready (r := ⟨sg, bs, nx, fl, od, no⟩) T hL hieq hno, hsg, hbs, by omega⟩
  case vc7.post.success.pre =>
    rename_i s0 h0 sg bs nx0 fl0 od0 no od1 r nx od s hinv
    obtain ⟨hR, hc⟩ := hinv
    simp only at hR hc
    have hl : (range 0 sg).length = σ := by simp [range, sg, T.sigma]
    rw [hl] at hR hc
    refine ⟨⟨rfl, rfl, rfl, by decide, root_linv trie hR, by simp; omega⟩, ?_⟩
    show a.next.size + 1 - (1 : Int).toNat < fuel
    omega
  case vc8.post.success.post.success =>
    rename_i r _ _ _ _ _ _ _ _ _ _ _ s hdone
    rcases r with ⟨sg, bs, nx, fl, od, no, i⟩
    simp +zetaDelta only [Prod.fst, Prod.snd] at *
    exact hdone
  all_goals simp

end Proofs.Cpp.AhoCorasick
