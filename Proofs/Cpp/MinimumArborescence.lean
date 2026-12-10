import Proofs.Cpp.Gen.MinimumArborescence
import Proofs.Math.ArborescenceMath
import Proofs.Cpp.EulerianTrail
import Proofs.Cpp.Lis

/-! # `minimum_arborescence` (library/graph/minimum_arborescence.hpp)

For integer weights. `Lv` are the levels of the contractions, `MI` the state of the loop that contracts the cycles, and
`BI` that of the loop that expands them. `minimum_arborescence_spec`: the result is `Opt`, in `O(n (n + m))` steps. -/

open Std.Do Proofs.Cpp Proofs.Cpp.Gen Proofs.Math.Arborescence Relation

namespace Proofs.Cpp.MinimumArborescence

section


/-- The elements of an array of numbers of vertices or edges. -/
def vx (a : Array Int) (x : Nat) : Nat := (a[x]!).toNat

/-- The elements of an array of weights. -/
def wg (a : Array Int) (x : Nat) : Int := a[x]!

/-- An array of vertices. -/
def Bd (n : Nat) (a : Array Int) : Prop := ∀ x < a.size, 0 ≤ a[x]! ∧ a[x]! < n

/-- `e` is an edge into the node `b` from another node. -/
def Cand (p fr to_ : Array Int) (b e : Nat) : Prop := vx p (vx fr e) ≠ b ∧ vx p (vx to_ e) = b

/-- `into` are the least ones of the first `i` edges. -/
def EI (n r : Nat) (p fr to_ w : Array Int) (i : Nat) (into : Array Int) : Prop :=
  into.size = n ∧ ∀ b < n, (into[b]! = -1 ∧ ∀ e < i, Cand p fr to_ b e → b = r) ∨
    (b ≠ r ∧ 0 ≤ into[b]! ∧ vx into b < i ∧ Cand p fr to_ b (vx into b) ∧
      ∀ e < i, Cand p fr to_ b e → w[vx into b]! ≤ w[e]!)

/-- The loop `for x < n: if (x is a node) res[x] = g x` started with the value `d`. -/
def NI (n r : Nat) (p : Array Int) (g : Nat → Int) (d : Int) (i : Nat) (res : Array Int) : Prop :=
  res.size = n ∧ ∀ x < n, res[x]! = if x < i ∧ p[x]! = x ∧ x ≠ r then g x else d

variable {n m r : Nat} {p fr to_ w into up : Array Int}


theorem size_nat {a : Array Int} (h : a.size = n) : size a = (n : Int) := congrArg Nat.cast h

theorem rget {a : Array Int} {i : Nat} : get a (i : Int) = a[i]! := by rw [get_eq, Int.toNat_natCast]

theorem rset {a : Array Int} {i : Nat} {y : Int} (h : i < a.size) (k : Nat) :
    (set a (i : Int) y)[k]! = if k = i then y else a[k]! := by
  rw [getElemBang_set _ _ _ _ (by rwa [Int.toNat_natCast]), Int.toNat_natCast]

theorem rrep {d : Int} {k : Nat} (h : k < n) : (Cpp.replicate (n : Int) d)[k]! = d := by simp [replicate, h]

theorem vx_get {a : Array Int} (ha : Bd n a) {x : Nat} (hx : x < a.size) : a[x]! = (vx a x : Int) ∧ vx a x < n := by
  have := ha x hx; unfold vx; omega

theorem pp_get {a : Array Int} (hp : Bd n p) (hs : p.size = n) (ha : Bd n a) {x : Nat} (hx : x < a.size) :
    get p (get a (x : Int)) = (vx p (vx a x) : Int) ∧ vx p (vx a x) < n := by
  obtain ⟨h1, h2⟩ := vx_get ha hx
  rw [rget, h1, rget]
  exact vx_get hp (by omega)

theorem ei_skip {i : Nat} (h : EI n r p fr to_ w i into) (hc : ∀ b < n, Cand p fr to_ b i → b = r) :
    EI n r p fr to_ w (i + 1) into := by
  refine ⟨h.1, fun b hb => ?_⟩
  rcases h.2 b hb with ⟨h1, h2⟩ | ⟨h1, h2, h3, h4, h5⟩
  · refine Or.inl ⟨h1, fun e he hce => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp he with he | rfl
    · exact h2 e he hce
    · exact hc b hb hce
  · refine Or.inr ⟨h1, h2, by omega, h4, fun e he hce => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp he with he | rfl
    · exact h5 e he hce
    · exact absurd (hc b hb hce) h1

theorem ei_keep {i b : Nat} (h : EI n r p fr to_ w i into) (hb : b < n) (hc : Cand p fr to_ b i) (h0 : 0 ≤ into[b]!)
    (hw : ¬ w[i]! < w[vx into b]!) : EI n r p fr to_ w (i + 1) into := by
  refine ⟨h.1, fun b' hb' => ?_⟩
  by_cases c : b' = b
  · subst c
    rcases h.2 b' hb with ⟨h1, h2⟩ | ⟨h1, h2, h3, h4, h5⟩
    · omega
    · refine Or.inr ⟨h1, h2, by omega, h4, fun e he hce => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp he with he | rfl
      · exact h5 e he hce
      · omega
  · have hn : ¬ Cand p fr to_ b' i := fun g => c (g.2.symm.trans hc.2)
    rcases h.2 b' hb' with ⟨h1, h2⟩ | ⟨h1, h2, h3, h4, h5⟩
    · refine Or.inl ⟨h1, fun e he hce => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp he with he | rfl
      · exact h2 e he hce
      · exact absurd hce hn
    · refine Or.inr ⟨h1, h2, by omega, h4, fun e he hce => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp he with he | rfl
      · exact h5 e he hce
      · exact absurd hce hn

theorem ei_set {i b : Nat} (h : EI n r p fr to_ w i into) (hb : b < n) (hr : b ≠ r) (hc : Cand p fr to_ b i)
    (hw : into[b]! < 0 ∨ w[i]! < w[vx into b]!) : EI n r p fr to_ w (i + 1) (set into (b : Int) (i : Int)) := by
  have hs : b < into.size := by rw [h.1]; exact hb
  refine ⟨by simp [h.1], fun b' hb' => ?_⟩
  by_cases c : b' = b
  · subst c
    have e1 : (set into (b' : Int) (i : Int))[b']! = i := by rw [rset hs, if_pos rfl]
    have e2 : vx (set into (b' : Int) (i : Int)) b' = i := by unfold vx; rw [e1]; rfl
    rw [e1, e2]
    refine Or.inr ⟨hr, by omega, by omega, hc, fun e he hce => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp he with he | rfl
    · rcases h.2 b' hb with ⟨h1, h2⟩ | ⟨h1, h2, h3, h4, h5⟩
      · exact absurd (h2 e he hce) hr
      · have := h5 e he hce; omega
    · exact le_refl _
  · have e1 : (set into (b : Int) (i : Int))[b']! = into[b']! := by rw [rset hs, if_neg c]
    have e2 : vx (set into (b : Int) (i : Int)) b' = vx into b' := by unfold vx; rw [e1]
    rw [e1, e2]
    have hn : ¬ Cand p fr to_ b' i := fun g => c (g.2.symm.trans hc.2)
    rcases h.2 b' hb' with ⟨h1, h2⟩ | ⟨h1, h2, h3, h4, h5⟩
    · refine Or.inl ⟨h1, fun e he hce => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp he with he | rfl
      · exact h2 e he hce
      · exact absurd hce hn
    · refine Or.inr ⟨h1, h2, by omega, h4, fun e he hce => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp he with he | rfl
      · exact h5 e he hce
      · exact absurd hce hn

/-- The edges `fr e → to e`, `e < m`, of a graph of `n` vertices. -/
structure Graph (n m r : Nat) (fr to_ cost : Array Int) : Prop where
  hr : r < n
  sf : fr.size = m
  st : to_.size = m
  sc : cost.size = m
  bf : Bd n fr
  bt : Bd n to_

/-- A contraction as an array. -/
def PA (n : Nat) (p : Array Int) : Prop := p.size = n ∧ Bd n p

theorem entering_spec {cost : Array Int} (hG : Graph n m r fr to_ cost) (hp : PA n p) (hw : w.size = m) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.entering_edges p (r : Int) fr to_ w
    ⦃⇓ a c => ⌜EI n r p fr to_ w m a ∧ c = t0 + 1 + 2 * n + m⌝⦄ := by
  have key : ∀ {pref suff : List Int} {cur : Int}, range 0 (size w) = pref ++ cur :: suff →
      cur = (pref.length : Int) ∧ get p (get fr cur) = (vx p (vx fr pref.length) : Int) ∧
      get p (get to_ cur) = (vx p (vx to_ pref.length) : Int) ∧ vx p (vx to_ pref.length) < n := fun {pref suff cur} h => by
    obtain ⟨h1, h2⟩ := Proofs.Cpp.EulerianTrail.range_at h
    have h2 : _ < w.size := h2
    rw [h1]
    have h3 := pp_get hp.2 hp.1 hG.bf (x := pref.length) (by rw [hG.sf]; omega)
    have h4 := pp_get hp.2 hp.1 hG.bt (x := pref.length) (by rw [hG.st]; omega)
    exact ⟨rfl, h3.1, h4.1, h4.2⟩
  mvcgen [cp.entering_edges]
  case inv1 => exact ⇓⟨xs, into⟩ c => ⌜EI n r p fr to_ w xs.prefix.length into ∧ c = t0 + 1 + n + xs.prefix.length⌝
  case vc1.step.isTrue.isTrue =>
    rename_i s0 h0 nn mm into0 pref cur suff hr b s hI a bb h1 h2 into1
    obtain ⟨hI, hc⟩ := hI
    dsimp only at hI hc
    obtain ⟨rfl, e1, e2, e3⟩ := key hr
    simp +zetaDelta only [e1, e2, rget, Bool.and_eq_true, decide_eq_true_eq] at h1 h2
    refine ⟨?_, by simp only [List.length_append, List.length_singleton]; omega⟩
    simp +zetaDelta only [List.length_append, List.length_singleton, e2]
    exact ei_set hI e3 (by omega) ⟨by omega, rfl⟩ (Or.inl h2)
  case vc2.step.isTrue.isFalse.isTrue =>
    rename_i s0 h0 nn mm into0 pref cur suff hr b s hI a bb h1 h2 h3 into1
    obtain ⟨hI, hc⟩ := hI
    dsimp only at hI hc
    obtain ⟨rfl, e1, e2, e3⟩ := key hr
    simp +zetaDelta only [e1, e2, rget, Bool.and_eq_true, decide_eq_true_eq] at h1 h2 h3
    refine ⟨?_, by simp only [List.length_append, List.length_singleton]; omega⟩
    simp +zetaDelta only [List.length_append, List.length_singleton, e2]
    exact ei_set hI e3 (by omega) ⟨by omega, rfl⟩ (Or.inr h3)
  case vc3.step.isTrue.isFalse.isFalse =>
    rename_i s0 h0 nn mm into0 pref cur suff hr b s hI a bb h1 h2 h3
    obtain ⟨hI, hc⟩ := hI
    dsimp only at hI hc
    obtain ⟨rfl, e1, e2, e3⟩ := key hr
    simp +zetaDelta only [e1, e2, rget, Bool.and_eq_true, decide_eq_true_eq] at h1 h2 h3
    refine ⟨?_, by simp only [List.length_append, List.length_singleton]; omega⟩
    simp +zetaDelta only [List.length_append, List.length_singleton]
    exact ei_keep hI e3 ⟨by omega, rfl⟩ (by omega) h3
  case vc4.step.isFalse =>
    rename_i s0 h0 nn mm into0 pref cur suff hr b s hI a bb h1
    obtain ⟨hI, hc⟩ := hI
    dsimp only at hI hc
    obtain ⟨rfl, e1, e2, e3⟩ := key hr
    simp +zetaDelta only [e1, e2, Bool.and_eq_true, decide_eq_true_eq] at h1
    refine ⟨?_, by simp only [List.length_append, List.length_singleton]; omega⟩
    simp +zetaDelta only [List.length_append, List.length_singleton]
    refine ei_skip hI (fun b _ hb => ?_)
    obtain ⟨g1, g2⟩ := hb
    by_contra hbr
    exact h1 ⟨fun g => g1 (by omega), fun g => hbr (by omega)⟩
  case vc5.pre =>
    rename_i s0 h0 nn mm into0
    have hn : nn = (n : Int) := size_nat hp.1
    refine ⟨⟨?_, fun b hb => Or.inl ⟨?_, fun e he => absurd he (by simp)⟩⟩, ?_⟩
    · simp [into0, hn, replicate]
    · simp only [into0, hn]; exact rrep hb
    · simp only [List.length_nil, hn]; omega
  case vc6.post.success =>
    rename_i s0 h0 nn mm into0 res s hI
    obtain ⟨hI, hc⟩ := hI
    have hl : (range 0 mm).length = m := by simp [range, mm, size, hw]
    dsimp only at hI hc
    rw [hl] at hI hc
    exact ⟨hI, by rw [hI.1]; omega⟩
  case vc7.post.except => simp

theorem entered_spec (hp : p.size = n) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.all_entered p (r : Int) into
    ⦃⇓ a c => ⌜(a = true ↔ ∀ x < n, p[x]! = x → x ≠ r → 0 ≤ into[x]!) ∧ c = t0 + 1 + n⌝⦄ := by
  have hn : size p = (n : Int) := size_nat hp
  mvcgen [cp.all_entered]
  case inv1 => exact ⇓⟨xs, ok⟩ c => ⌜(ok = true ↔ ∀ x < xs.prefix.length, p[x]! = x → x ≠ r → 0 ≤ into[x]!) ∧
      c = t0 + 1 + xs.prefix.length⌝
  case vc1.step.isTrue =>
    rename_i s0 h0 nn pref cur suff hr b s hI h1
    obtain ⟨hI, hc⟩ := hI
    dsimp only at hI hc
    obtain ⟨rfl, -⟩ := Proofs.Cpp.EulerianTrail.range_at hr
    simp only [rget, Bool.and_eq_true, decide_eq_true_eq] at h1
    refine ⟨?_, by simp only [List.length_append, List.length_singleton]; omega⟩
    simp only [List.length_append, List.length_singleton]
    refine ⟨fun h => absurd h (by simp), fun h => ?_⟩
    have := h pref.length (by omega) h1.1.1 (by omega)
    omega
  case vc2.step.isFalse =>
    rename_i s0 h0 nn pref cur suff hr b s hI h1
    obtain ⟨hI, hc⟩ := hI
    dsimp only at hI hc
    obtain ⟨rfl, -⟩ := Proofs.Cpp.EulerianTrail.range_at hr
    simp only [rget, Bool.and_eq_true, decide_eq_true_eq] at h1
    refine ⟨?_, by simp only [List.length_append, List.length_singleton]; omega⟩
    simp only [List.length_append, List.length_singleton]
    rw [hI]
    refine ⟨fun h x hx g1 g2 => ?_, fun h x hx => h x (by omega)⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hx with hx | rfl
    · exact h x hx g1 g2
    · by_contra g; exact h1 ⟨⟨g1, by omega⟩, by omega⟩
  case vc3.pre => exact ⟨by simp, by simp; omega⟩
  case vc4.post.success =>
    rename_i s0 h0 nn res s hI
    obtain ⟨hI, hc⟩ := hI
    have hl : (range 0 nn).length = n := by simp [range, nn, size, hp]
    dsimp only at hI hc
    rw [hl] at hI hc
    exact ⟨hI, hc⟩
  case vc5.post.except => simp

theorem ni_init {g : Nat → Int} {d : Int} : NI n r p g d 0 (Cpp.replicate (n : Int) d) :=
  ⟨by simp [replicate], fun x hx => by rw [rrep hx, if_neg (by omega)]⟩

theorem ni_set {g : Nat → Int} {d : Int} {i : Nat} {res : Array Int} (h : NI n r p g d i res) (hi : i < n)
    (h1 : p[i]! = i) (h2 : i ≠ r) : NI n r p g d (i + 1) (set res (i : Int) (g i)) := by
  refine ⟨by simp [h.1], fun x hx => ?_⟩
  rw [rset (by rw [h.1]; exact hi)]
  split
  · rename_i c; subst c; rw [if_pos ⟨by omega, h1, h2⟩]
  · rename_i c
    rw [h.2 x hx]
    by_cases e : x < i ∧ p[x]! = x ∧ x ≠ r
    · rw [if_pos e, if_pos ⟨by omega, e.2⟩]
    · rw [if_neg e, if_neg (fun g => e ⟨by omega, g.2⟩)]

theorem ni_skip {g : Nat → Int} {d : Int} {i : Nat} {res : Array Int} (h : NI n r p g d i res)
    (h1 : ¬ (p[i]! = i ∧ i ≠ r)) : NI n r p g d (i + 1) res := by
  refine ⟨h.1, fun x hx => ?_⟩
  rw [h.2 x hx]
  by_cases e : x < i ∧ p[x]! = x ∧ x ≠ r
  · rw [if_pos e, if_pos ⟨by omega, e.2⟩]
  · rw [if_neg e, if_neg (fun g => ?_)]
    by_cases c : x = i
    · subst c; exact h1 g.2
    · exact e ⟨by omega, g.2⟩

theorem parents_spec (hp : p.size = n) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.node_parents p (r : Int) fr into
    ⦃⇓ a c => ⌜NI n r p (fun x => p[vx fr (vx into x)]!) r n a ∧ c = t0 + 1 + 3 * n⌝⦄ := by
  have hn : size p = (n : Int) := size_nat hp
  mvcgen [cp.node_parents]
  case inv1 => exact ⇓⟨xs, up⟩ c => ⌜NI n r p (fun x => p[vx fr (vx into x)]!) r xs.prefix.length up ∧
      c = t0 + 1 + n + xs.prefix.length⌝
  case vc1.step.isTrue =>
    rename_i s0 h0 nn up0 pref cur suff hr b s hI h1 up1
    obtain ⟨hI, hc⟩ := hI
    dsimp only at hI hc
    obtain ⟨rfl, hlt⟩ := Proofs.Cpp.EulerianTrail.range_at hr
    simp only [rget, Bool.and_eq_true, decide_eq_true_eq] at h1
    refine ⟨?_, by simp only [List.length_append, List.length_singleton]; omega⟩
    simp only [List.length_append, List.length_singleton]
    exact ni_set hI (by omega) h1.1 (by omega)
  case vc2.step.isFalse =>
    rename_i s0 h0 nn up0 pref cur suff hr b s hI h1
    obtain ⟨hI, hc⟩ := hI
    dsimp only at hI hc
    obtain ⟨rfl, hlt⟩ := Proofs.Cpp.EulerianTrail.range_at hr
    simp only [rget, Bool.and_eq_true, decide_eq_true_eq] at h1
    refine ⟨?_, by simp only [List.length_append, List.length_singleton]; omega⟩
    simp only [List.length_append, List.length_singleton]
    exact ni_skip hI (fun g => h1 ⟨g.1, by omega⟩)
  case vc3.pre =>
    rename_i s0 h0 nn up0
    have hn : nn = (n : Int) := hn
    refine ⟨by simp only [up0, hn]; exact ni_init, by simp [hn]; omega⟩
  case vc4.post.success =>
    rename_i s0 h0 nn up0 res s hI
    obtain ⟨hI, hc⟩ := hI
    have hl : (range 0 nn).length = n := by simp [range, nn, size, hp]
    dsimp only at hI hc
    rw [hl] at hI hc
    exact ⟨hI, by rw [hI.1]; omega⟩
  case vc5.post.except => simp

/-- The edge into the node `x` after the expansion. -/
def ex (p into q e to_ : Array Int) (x : Nat) : Int :=
  if p[vx to_ (vx e (vx q x))]! = x then e[vx q x]! else into[x]!

theorem expand_spec {q e : Array Int} (hp : p.size = n) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.expand_cycle p into q e (r : Int) to_
    ⦃⇓ a c => ⌜NI n r p (ex p into q e to_) (-1) n a ∧ c = t0 + 1 + 3 * n⌝⦄ := by
  have hn : size p = (n : Int) := size_nat hp
  mvcgen [cp.expand_cycle]
  case inv1 => exact ⇓⟨xs, up⟩ c => ⌜NI n r p (ex p into q e to_) (-1) xs.prefix.length up ∧
      c = t0 + 1 + n + xs.prefix.length⌝
  case vc1.step.isTrue.isTrue =>
    rename_i s0 h0 nn up0 pref cur suff hr b s hI h1 f h2 up1
    obtain ⟨hI, hc⟩ := hI
    dsimp only at hI hc
    obtain ⟨rfl, hlt⟩ := Proofs.Cpp.EulerianTrail.range_at hr
    simp only [rget, Bool.and_eq_true, decide_eq_true_eq] at h1 h2
    refine ⟨?_, by simp only [List.length_append, List.length_singleton]; omega⟩
    simp only [List.length_append, List.length_singleton]
    have := ni_set hI (by omega) h1.1 (by omega)
    rwa [ex, if_pos (show p[vx to_ (vx e (vx q pref.length))]! = (pref.length : Int) from h2)] at this
  case vc2.step.isTrue.isFalse =>
    rename_i s0 h0 nn up0 pref cur suff hr b s hI h1 f h2 up1
    obtain ⟨hI, hc⟩ := hI
    dsimp only at hI hc
    obtain ⟨rfl, hlt⟩ := Proofs.Cpp.EulerianTrail.range_at hr
    simp only [rget, Bool.and_eq_true, decide_eq_true_eq] at h1 h2
    refine ⟨?_, by simp only [List.length_append, List.length_singleton]; omega⟩
    simp only [List.length_append, List.length_singleton]
    have := ni_set hI (by omega) h1.1 (by omega)
    rwa [ex, if_neg (show ¬ p[vx to_ (vx e (vx q pref.length))]! = (pref.length : Int) from h2)] at this
  case vc3.step.isFalse =>
    rename_i s0 h0 nn up0 pref cur suff hr b s hI h1
    obtain ⟨hI, hc⟩ := hI
    dsimp only at hI hc
    obtain ⟨rfl, hlt⟩ := Proofs.Cpp.EulerianTrail.range_at hr
    simp only [rget, Bool.and_eq_true, decide_eq_true_eq] at h1
    refine ⟨?_, by simp only [List.length_append, List.length_singleton]; omega⟩
    simp only [List.length_append, List.length_singleton]
    exact ni_skip hI (fun g => h1 ⟨g.1, by omega⟩)
  case vc4.pre =>
    rename_i s0 h0 nn up0
    have hn : nn = (n : Int) := hn
    refine ⟨by simp only [up0, hn]; exact ni_init, by simp [hn]; omega⟩
  case vc5.post.success =>
    rename_i s0 h0 nn up0 res s hI
    obtain ⟨hI, hc⟩ := hI
    have hl : (range 0 nn).length = n := by simp [range, nn, size, hp]
    dsimp only at hI hc
    rw [hl] at hI hc
    exact ⟨hI, by rw [hI.1]; omega⟩
  case vc6.post.except => simp

theorem reduced_spec {cost : Array Int} (hG : Graph n m r fr to_ cost) (hp : PA n p) (hw : w.size = m) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.reduced_weights p (r : Int) fr to_ into w
    ⦃⇓ a c => ⌜(a.size = m ∧ ∀ e < m, a[e]! = red r (vx fr) (vx to_) (vx p) (wg w) (vx into) e) ∧
      c = t0 + 1 + 2 * m⌝⦄ := by
  have key : ∀ {pref suff : List Int} {cur : Int}, range 0 (size w) = pref ++ cur :: suff →
      cur = (pref.length : Int) ∧ get p (get fr cur) = (vx p (vx fr pref.length) : Int) ∧
      get p (get to_ cur) = (vx p (vx to_ pref.length) : Int) ∧ pref.length < m := fun {pref suff cur} h => by
    obtain ⟨h1, h2⟩ := Proofs.Cpp.EulerianTrail.range_at h
    have h2 : _ < w.size := h2
    rw [h1]
    have h3 := pp_get hp.2 hp.1 hG.bf (x := pref.length) (by rw [hG.sf]; omega)
    have h4 := pp_get hp.2 hp.1 hG.bt (x := pref.length) (by rw [hG.st]; omega)
    exact ⟨rfl, h3.1, h4.1, by omega⟩
  have hn : size w = (m : Int) := size_nat hw
  mvcgen [cp.reduced_weights]
  case inv1 => exact ⇓⟨xs, a⟩ c => ⌜(a.size = m ∧ ∀ e < xs.prefix.length,
      a[e]! = red r (vx fr) (vx to_) (vx p) (wg w) (vx into) e) ∧ c = t0 + 1 + m + xs.prefix.length⌝
  case vc1.step.isTrue =>
    rename_i s0 h0 nn a0 pref cur suff hr b s hI a bb h1 a1
    obtain ⟨⟨hI1, hI⟩, hc⟩ := hI
    dsimp only at hI1 hI hc
    obtain ⟨rfl, e1, e2, e3⟩ := key hr
    simp +zetaDelta only [e1, e2, Bool.and_eq_true, decide_eq_true_eq] at h1
    refine ⟨⟨by simp [a1, hI1], fun e he => ?_⟩, by simp only [List.length_append, List.length_singleton]; omega⟩
    simp only [List.length_append, List.length_singleton] at he
    show (set b _ _)[e]! = _
    rw [rset (by omega)]
    split
    · rename_i c; subst c
      rw [red, if_pos (by omega), rget]
      show _ - get w (get into (get p (get to_ _))) = _
      rw [e2, rget]; rfl
    · exact hI e (by omega)
  case vc2.step.isFalse =>
    rename_i s0 h0 nn a0 pref cur suff hr b s hI a bb h1 a1
    obtain ⟨⟨hI1, hI⟩, hc⟩ := hI
    dsimp only at hI1 hI hc
    obtain ⟨rfl, e1, e2, e3⟩ := key hr
    simp +zetaDelta only [e1, e2, Bool.and_eq_true, decide_eq_true_eq] at h1
    refine ⟨⟨by simp [a1, hI1], fun e he => ?_⟩, by simp only [List.length_append, List.length_singleton]; omega⟩
    simp only [List.length_append, List.length_singleton] at he
    show (set b _ _)[e]! = _
    rw [rset (by omega)]
    split
    · rename_i c; subst c
      rw [red, if_neg (by omega), rget]; rfl
    · exact hI e (by omega)
  case vc3.pre =>
    rename_i s0 h0 nn a0
    have hn : nn = (m : Int) := hn
    refine ⟨⟨by simp [a0, hn, replicate], fun e he => by simp at he⟩, by simp [hn]; omega⟩
  case vc4.post.success =>
    rename_i s0 h0 nn a0 res s hI
    obtain ⟨hI, hc⟩ := hI
    have hl : (range 0 nn).length = m := by simp [range, nn, size, hw]
    dsimp only at hI hc
    rw [hl] at hI hc
    exact ⟨hI, by omega⟩
  case vc5.post.except => simp

theorem it_lt (hu : PA n up) {v : Nat} (hv : v < n) (i : Nat) : (vx up)^[i] v < n := by
  induction i with
  | zero => exact hv
  | succ i ih => rw [Function.iterate_succ_apply']; exact (vx_get hu.2 (by rw [hu.1]; exact ih)).2

open Classical in
theorem contract_spec (hp : PA n p) (hu : PA n up) {v : Nat} (hv : v < n) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.contract_cycle p up (v : Int)
    ⦃⇓ a c => ⌜(a.size = n ∧ ∀ x < n, a[x]! = if ∃ j < n, (vx up)^[j] v = vx p x then (v : Int) else p[x]!) ∧
      c = t0 + 1 + 5 * n⌝⦄ := by
  have hn : size p = (n : Int) := size_nat hp.1
  mvcgen [cp.contract_cycle]
  case inv1 => exact ⇓⟨xs, on, y⟩ c => ⌜(on.size = n ∧ y = ((vx up)^[xs.prefix.length] v : Nat) ∧
      ∀ x < n, (on[x]! ≠ 0 ↔ ∃ j < xs.prefix.length, (vx up)^[j] v = x)) ∧ c = t0 + 1 + n + xs.prefix.length⌝
  case inv2 => exact ⇓⟨xs, res⟩ c => ⌜(res.size = n ∧ ∀ x < xs.prefix.length,
      res[x]! = if ∃ j < n, (vx up)^[j] v = vx p x then (v : Int) else p[x]!) ∧ c = t0 + 1 + 3 * n + xs.prefix.length⌝
  case vc1.step =>
    rename_i s0 h0 nn on0 y0 pref cur suff hr b on y s hI on1 y1
    obtain ⟨bon, by_⟩ := b
    obtain ⟨⟨i1, i2, i3⟩, hc⟩ := hI
    dsimp only at i1 i2 i3 hc
    subst i2
    have hlt := it_lt hu hv pref.length
    refine ⟨⟨by show (set bon _ _).size = n; simp [i1], ?_, fun x hx => ?_⟩, by simp only [List.length_append, List.length_singleton]; omega⟩
    · simp only [List.length_append, List.length_singleton]
      rw [Function.iterate_succ_apply', ← (vx_get hu.2 (by rw [hu.1]; exact hlt)).1]
      exact rget
    · simp only [List.length_append, List.length_singleton]
      show (set bon _ _)[x]! ≠ 0 ↔ _
      rw [rset (by rw [i1]; exact hlt)]
      split
      · rename_i c
        exact ⟨fun _ => ⟨pref.length, by omega, c.symm⟩, fun _ => by omega⟩
      · rename_i c
        rw [i3 x hx]
        constructor
        · rintro ⟨j, hj, h⟩; exact ⟨j, by omega, h⟩
        · rintro ⟨j, hj, h⟩
          refine ⟨j, ?_, h⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
          · exact hj
          · exact absurd h.symm c
  case vc2.pre =>
    rename_i s0 h0 nn on0 y0
    have hn : nn = (n : Int) := hn
    refine ⟨⟨by simp [on0, hn, replicate], rfl, fun x hx => ?_⟩, by simp [hn]; omega⟩
    simp only [on0, hn]
    rw [rrep hx]; simp
  case vc3.step.isTrue =>
    rename_i s0 h0 nn on0 y0 rr on s1 hO res0 pref cur suff hr b s hI h1 res1
    obtain ⟨⟨o1, o2, o3⟩, -⟩ := hO
    obtain ⟨⟨i1, i3⟩, hc⟩ := hI
    dsimp only at i1 i3 hc o1 o3
    obtain ⟨rfl, hlt⟩ := Proofs.Cpp.EulerianTrail.range_at hr
    have hlt : pref.length < n := by omega
    have hg := vx_get hp.2 (x := pref.length) (by rw [hp.1]; exact hlt)
    have hl : (range 0 nn).length = n := by simp [range, nn, size, hp.1]
    rw [hl] at o3
    rw [rget, hg.1, rget] at h1
    have h1 := (o3 _ hg.2).mp (of_decide_eq_true h1)
    refine ⟨⟨by simp [res1, i1], fun x hx => ?_⟩, by simp only [List.length_append, List.length_singleton]; omega⟩
    simp only [List.length_append, List.length_singleton] at hx
    show (set b _ _)[x]! = _
    rw [rset (by omega)]
    split
    · rename_i c; subst c; rw [if_pos h1]
    · exact i3 x (by omega)
  case vc4.step.isFalse =>
    rename_i s0 h0 nn on0 y0 rr on s1 hO res0 pref cur suff hr b s hI h1 res1
    obtain ⟨⟨o1, o2, o3⟩, -⟩ := hO
    obtain ⟨⟨i1, i3⟩, hc⟩ := hI
    dsimp only at i1 i3 hc o1 o3
    obtain ⟨rfl, hlt⟩ := Proofs.Cpp.EulerianTrail.range_at hr
    have hlt : pref.length < n := by omega
    have hg := vx_get hp.2 (x := pref.length) (by rw [hp.1]; exact hlt)
    have hl : (range 0 nn).length = n := by simp [range, nn, size, hp.1]
    rw [hl] at o3
    rw [rget, hg.1, rget] at h1
    have h1 := fun g => h1 (decide_eq_true ((o3 _ hg.2).mpr g))
    refine ⟨⟨by simp [res1, i1], fun x hx => ?_⟩, by simp only [List.length_append, List.length_singleton]; omega⟩
    simp only [List.length_append, List.length_singleton] at hx
    show (set b _ _)[x]! = _
    rw [rset (by omega)]
    split
    · rename_i c; subst c; rw [if_neg h1, rget]
    · exact i3 x (by omega)
  case vc5.post.success.pre =>
    rename_i s0 h0 nn on0 y0 rr on s1 hO res0
    obtain ⟨-, hc⟩ := hO
    have hn : nn = (n : Int) := hn
    have hl : (range 0 nn).length = n := by simp [range, nn, size, hp.1]
    dsimp only at hc
    rw [hl] at hc
    refine ⟨⟨by simp [res0, hn, replicate], fun e he => by simp at he⟩, by simp [hn]; omega⟩
  case vc6.post.success.post.success =>
    rename_i s0 h0 nn on0 y0 rr on s1 hO res0 r s hI
    obtain ⟨hI, hc⟩ := hI
    have hl : (range 0 nn).length = n := by simp [range, nn, size, hp.1]
    dsimp only at hI hc
    rw [hl] at hI hc
    exact ⟨hI, by rw [hI.1]; omega⟩
  all_goals simp

end

section


variable {n r : Nat} {up : Array Int}

/-- `x` reaches `r`. -/
def To (up : Array Int) (r x : Nat) : Prop := ∃ j, (vx up)^[j] x = r

/-- The result of `cycle_vertex`. -/
def CR (n r : Nat) (up : Array Int) (v : Int) : Prop :=
  0 ≤ v ∧ v < n ∧ v ≠ r ∧ ∃ k, 1 ≤ k ∧ k ≤ n ∧ (vx up)^[k] v.toNat = v.toNat

/-- The vertices that have no color. -/
def cnt (n : Nat) (col : Array Int) : Nat := ((Finset.range n).filter (fun y => col[y]! = 0)).card

/-- The outer loop. -/
def CO (n r : Nat) (up : Array Int) (i : Nat) (col : Array Int) (v : Int) : Prop :=
  col.size = n ∧ (CR n r up v ∨ (v = -1 ∧ (∀ y < i, To up r y) ∧
    ∀ y < n, 0 ≤ col[y]! ∧ col[y]! ≤ i ∧ (col[y]! ≠ 0 → To up r y)))

/-- The walk from `b`. -/
def CI (n r : Nat) (up : Array Int) (b : Nat) (col : Array Int) (x : Int) : Prop :=
  col.size = n ∧ 0 ≤ x ∧ x < n ∧ ∃ s, (vx up)^[s] b = x.toNat ∧ s + cnt n col ≤ n ∧
    ∀ y < n, (0 ≤ col[y]! ∧ col[y]! ≤ b ∧ (col[y]! ≠ 0 → To up r y)) ∨
      (col[y]! = b + 1 ∧ ∃ j, 1 ≤ j ∧ j ≤ s ∧ (vx up)^[j] y = x.toNat)

theorem cnt_le (col : Array Int) : cnt n col ≤ n := by
  unfold cnt; exact (Finset.card_filter_le _ _).trans (by simp)

theorem cnt_set {col : Array Int} (hs : col.size = n) {x b : Nat} (hx : x < n) (h0 : col[x]! = 0) :
    cnt n (set col (x : Int) ((b : Int) + 1)) + 1 = cnt n col := by
  unfold cnt
  have : (Finset.range n).filter (fun y => (set col (x : Int) ((b : Int) + 1))[y]! = 0) =
      ((Finset.range n).filter (fun y => col[y]! = 0)).erase x := by
    ext y
    rw [Finset.mem_erase, Finset.mem_filter, Finset.mem_filter, rset (by omega)]
    split
    · rename_i c; constructor
      · intro h; omega
      · intro h; exact absurd c h.1
    · rename_i c; simp [c]
  rw [this]
  exact Finset.card_erase_add_one (by simp [hx, h0])

theorem to_of {s x : Nat} (h : To up r ((vx up)^[s] x)) : To up r x := by
  obtain ⟨j, h⟩ := h
  exact ⟨j + s, by rw [Function.iterate_add_apply]; exact h⟩

theorem ci_init {b : Nat} {col : Array Int} {v : Int} (h : CO n r up b col v) (hv : v < 0) (hb : b < n) :
    CI n r up b col (b : Int) := by
  rcases h.2 with g | ⟨-, -, g⟩
  · have := g.1; omega
  · exact ⟨h.1, by omega, by omega, 0, rfl, by have := cnt_le (n := n) col; omega, fun y hy => Or.inl (g y hy)⟩

theorem ci_step (hu : PA n up) {b : Nat} {col : Array Int} {x : Int} (h : CI n r up b col x)
    (h0 : col[x.toNat]! = 0) :
    CI n r up b (set col x ((b : Int) + 1)) (get up x) ∧ cnt n (set col x ((b : Int) + 1)) + 1 = cnt n col := by
  obtain ⟨h1, h2, h3, s, h4, h5, h6⟩ := h
  obtain ⟨X, rfl⟩ : ∃ X : Nat, x = X := ⟨x.toNat, by omega⟩
  rw [Int.toNat_natCast] at *
  have hX : X < n := by omega
  have hc := cnt_set (b := b) h1 hX h0
  obtain ⟨g1, g2⟩ := vx_get hu.2 (x := X) (by rw [hu.1]; exact hX)
  rw [rget, g1]
  refine ⟨⟨by simp [h1], by omega, by omega, s + 1, ?_, by omega, fun y hy => ?_⟩, hc⟩
  · rw [Function.iterate_succ_apply', h4]; rfl
  · rw [rset (by omega)]
    split
    · rename_i c; subst c
      exact Or.inr ⟨rfl, 1, le_refl _, by omega, rfl⟩
    · rcases h6 y hy with g | ⟨g, j, k1, k2, k3⟩
      · exact Or.inl g
      · exact Or.inr ⟨g, j + 1, by omega, by omega, by rw [Function.iterate_succ_apply', k3]; rfl⟩

theorem ci_cycle {b : Nat} {col : Array Int} {x : Int} (h : CI n r up b col x) (hr : x ≠ r)
    (hx : col[x.toNat]! = b + 1) : CO n r up (b + 1) col x := by
  obtain ⟨h1, h2, h3, s, h4, h5, h6⟩ := h
  refine ⟨h1, Or.inl ⟨h2, h3, hr, ?_⟩⟩
  rcases h6 x.toNat (by omega) with g | ⟨g, j, k1, k2, k3⟩
  · omega
  · exact ⟨j, k1, by omega, k3⟩

theorem ci_none {b : Nat} {col : Array Int} {x v : Int} (h : CI n r up b col x) (hO : ∀ y < b, To up r y) (hv : v = -1)
    (h0 : x = r ∨ col[x.toNat]! ≠ 0) (hx : x = r ∨ col[x.toNat]! ≠ b + 1) : CO n r up (b + 1) col v := by
  obtain ⟨h1, h2, h3, s, h4, h5, h6⟩ := h
  have ht : To up r x.toNat := by
    by_cases c : x = r
    · exact ⟨0, by rw [c]; rfl⟩
    · rcases h6 x.toNat (by omega) with g | ⟨g, _⟩
      · exact g.2.2 (by omega)
      · omega
  refine ⟨h1, Or.inr ⟨hv, fun y hy => ?_, fun y hy => ?_⟩⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hy with hy | rfl
    · exact hO y hy
    · exact to_of (s := s) (by rw [h4]; exact ht)
  · rcases h6 y hy with ⟨g1, g2, g3⟩ | ⟨g, j, k1, k2, k3⟩
    · exact ⟨g1, by omega, g3⟩
    · exact ⟨by omega, by omega, fun _ => to_of (s := j) (by rw [k3]; exact ht)⟩

theorem co_skip {i : Nat} {col : Array Int} {v : Int} (h : CO n r up i col v) (hv : ¬ v < 0) :
    CO n r up (i + 1) col v := by
  rcases h.2 with g | g
  · exact ⟨h.1, Or.inl g⟩
  · have := g.1; omega

/-- The outer loop and the number of the steps `c`. -/
def TO (n r : Nat) (up : Array Int) (t0 i : Nat) (col : Array Int) (v : Int) (c : Nat) : Prop :=
  CO n r up i col v ∧ c + cnt n col ≤ t0 + 1 + 2 * n + 2 * i

/-- The steps in the walk. -/
def TI (n t0 i : Nat) (col : Array Int) (c : Nat) : Prop := c + cnt n col ≤ t0 + 1 + 2 * n + 2 * i + 1

theorem cycle_spec (hu : PA n up) (hf : n < 2 ^ 63) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.cycle_vertex up (r : Int)
    ⦃⇓ v c => ⌜(CR n r up v ∨ (v = -1 ∧ ∀ y < n, To up r y)) ∧ c ≤ t0 + 1 + 4 * n⌝⦄ := by
  have hn : size up = (n : Int) := size_nat hu.1
  mvcgen [cp.cycle_vertex]
  case inv1 => exact ⇓⟨xs, col, v⟩ c => ⌜TO n r up t0 xs.prefix.length col v c⌝
  case vc1.inv =>
    rename_i s0 h0 nn col0 v0 pref cur suff hr b col v s hI hv
    exact ⟨fun ⟨col, x⟩ c => ⌜CI n r up pref.length col x ∧ TI n t0 pref.length col c⌝,
      fun ⟨col, x⟩ c => ⌜(CI n r up pref.length col x ∧ c + cnt n col ≤ t0 + 1 + 2 * n + 2 * pref.length + 2) ∧
        ¬ (x ≠ r ∧ col[x.toNat]! = 0)⌝, fun ⟨col, x⟩ => cnt n col⟩
  case vc2.step.isTrue =>
    rename_i s0 h0 nn col0 v0 pref cur suff hr b col v s hI hv b' col' x' s' hC hx
    obtain ⟨hC, hT⟩ := hC
    refine ⟨⟨hC, ?_⟩, fun g => ?_⟩
    · have : s' + cnt n col' ≤ _ := hT
      omega
    · have h2 : col'[x'.toNat]! = 0 := g.2
      have h1 : x' ≠ r := g.1
      simp [get_eq, h1, h2] at hx
  case vc3.step.isFalse =>
    rename_i s0 h0 nn col0 v0 pref cur suff hr b col v s hI hv b' col' x' s' hC hx col1 x1
    obtain ⟨rfl, hlt⟩ := Proofs.Cpp.EulerianTrail.range_at hr
    obtain ⟨hC, hT⟩ := hC
    have h2 : col'[x'.toNat]! = 0 := by
      simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, not_or, not_not, get_eq] at hx
      exact of_decide_eq_true (Bool.eq_true_of_not_eq_false hx.2)
    obtain ⟨g1, g2⟩ := ci_step hu hC h2
    have hT : s' + cnt n col' ≤ _ := hT
    have g2 : cnt n col1 + 1 = cnt n col' := g2
    refine ⟨⟨g1, ?_⟩, ?_⟩
    · show s' + 1 + cnt n col1 ≤ _
      omega
    · show cnt n col1 < cnt n col'
      omega
  case vc4.step.isTrue.pre =>
    rename_i s0 h0 nn col0 v0 pref cur suff hr b col v s hI hv
    obtain ⟨rfl, hlt⟩ := Proofs.Cpp.EulerianTrail.range_at hr
    have hc := cnt_le (n := n) col
    refine ⟨⟨ci_init hI.1 (of_decide_eq_true hv) (by omega), ?_⟩, ?_⟩
    · have : s + cnt n col ≤ _ := hI.2
      show s + 1 + cnt n col ≤ _
      dsimp only at this
      omega
    · show cnt n col < fuel
      unfold fuel; omega
  case vc5.step.isTrue.post.success.isTrue =>
    rename_i s0 h0 nn col0 v0 pref cur suff hr b col v s hI hv rr col' x' hx s' hC
    obtain ⟨rfl, hlt⟩ := Proofs.Cpp.EulerianTrail.range_at hr
    obtain ⟨⟨hC, hT⟩, -⟩ := hC
    have hT : s' + cnt n col' ≤ _ := hT
    simp only [Bool.and_eq_true, decide_eq_true_eq, get_eq] at hx
    unfold TO
    simp only [List.length_append, List.length_singleton]
    exact ⟨ci_cycle hC hx.1 (of_decide_eq_true hx.2), by omega⟩
  case vc6.step.isTrue.post.success.isFalse =>
    rename_i s0 h0 nn col0 v0 pref cur suff hr b col v s hI hv rr col' x' hx s' hC
    obtain ⟨rfl, hlt⟩ := Proofs.Cpp.EulerianTrail.range_at hr
    obtain ⟨⟨hC, hT⟩, hd⟩ := hC
    have hT : s' + cnt n col' ≤ _ := hT
    simp only [Bool.and_eq_true, decide_eq_true_eq, get_eq] at hx
    have hv := of_decide_eq_true hv
    unfold TO
    simp only [List.length_append, List.length_singleton]
    obtain ⟨-, g | ⟨g1, g2, -⟩⟩ := hI.1
    · have := g.1; omega
    · refine ⟨ci_none hC g2 g1 ?_ ?_, by omega⟩
      · by_contra g
        exact hd (by simpa [not_or] using g)
      · by_contra g
        rw [not_or, not_not] at g
        exact hx ⟨g.1, decide_eq_true g.2⟩
  case vc7.step.isFalse =>
    rename_i s0 h0 nn col0 v0 pref cur suff hr b col v s hI hv
    have h1 := co_skip hI.1 (fun g => hv (decide_eq_true g))
    have h2 : s + cnt n col ≤ _ := hI.2
    unfold TO
    simp only [List.length_append, List.length_singleton]
    dsimp only at h1 h2
    exact ⟨h1, by omega⟩
  case vc8.pre =>
    rename_i s0 h0 nn col0 v0
    have hn : nn = (n : Int) := hn
    have hc := cnt_le (n := n) col0
    refine ⟨⟨by simp [col0, hn, replicate], Or.inr ⟨rfl, fun y hy => by simp at hy, fun y hy => ?_⟩⟩, ?_⟩
    · simp only [col0, hn]; rw [rrep hy]; simp
    · simp only [List.length_nil]; omega
  case vc9.post.success =>
    rename_i s0 h0 nn col0 v0 rr v s hI
    obtain ⟨hI, hc⟩ := hI
    have hl : (range 0 nn).length = n := by simp [range, nn, size, hu.1]
    dsimp only at hI hc
    rw [hl] at hI hc
    refine ⟨?_, by omega⟩
    rcases hI.2 with g | g
    · exact Or.inl g
    · exact Or.inr ⟨g.1, g.2.1⟩
  case vc10.post.except => simp

end

section


variable {n m r : Nat} {p fr to_ w into up cost : Array Int} {ps bs : Array (Array Int)}

/-- One contraction: from the level `p0`, `w0` with the least edges `b0` to the level `p`, `w`. -/
def Step (n m r : Nat) (fr to_ : Nat → Nat) (p0 : Nat → Nat) (w0 : Nat → Int) (b0 : Array Int) (p : Nat → Nat)
    (w : Nat → Int) : Prop :=
  CV n r p0 ∧ Ent n m r fr to_ p0 w0 (vx b0) ∧ ((∀ x < n, p0 x = x) ∨ NN m r fr to_ w0) ∧
    (∀ b, Node n r p0 b → 0 ≤ b0[b]!) ∧ (∃ I v, Cyc n r fr p0 (vx b0) I v ∧ Merge n p0 I v p) ∧
    w = red r fr to_ p0 w0 (vx b0)

/-- `p`, `w` are the level `k`, after the contractions of the levels `ps`, `bs`. -/
def Lv (n m r : Nat) (fr to_ : Nat → Nat) (cost : Nat → Int) (ps bs : Array (Array Int)) :
    Nat → (Nat → Nat) → (Nat → Int) → Prop
  | 0, p, w => (∀ x < n, p x = x) ∧ w = cost
  | k + 1, p, w => ∃ w0, Lv n m r fr to_ cost ps bs k (vx ps[k]!) w0 ∧
      Step n m r fr to_ (vx ps[k]!) w0 bs[k]! p w

theorem lv_congr {fr to_ : Nat → Nat} {cost : Nat → Int} {ps' bs' : Array (Array Int)} : ∀ (k : Nat) (p : Nat → Nat)
    (w : Nat → Int), (∀ i < k, ps'[i]! = ps[i]! ∧ bs'[i]! = bs[i]!) → Lv n m r fr to_ cost ps bs k p w →
      Lv n m r fr to_ cost ps' bs' k p w := by
  intro k
  induction k with
  | zero => intro p w _ h; exact h
  | succ k ih =>
    intro p w hc h
    obtain ⟨w0, h1, h2⟩ := h
    obtain ⟨e1, e2⟩ := hc k (by omega)
    refine ⟨w0, ?_, ?_⟩
    · rw [e1]; exact ih _ _ (fun i hi => hc i (by omega)) h1
    · rw [e1, e2]; exact h2

theorem push_at {ps : Array (Array Int)} {x : Array Int} {i : Nat} (hi : i ≤ ps.size) :
    (ps.push x)[i]! = if i = ps.size then x else ps[i]! := by
  split
  · rename_i c; subst c; simp
  · rename_i c
    rw [getElem!_pos (ps.push x) i (by simp; omega), getElem!_pos ps i (by omega), Array.getElem_push_lt]

theorem pnn (hp : PA n p) (y : Nat) : 0 ≤ p[y]! := by
  by_cases c : y < p.size
  · exact (hp.2 y c).1
  · rw [getElem!_neg p y c]; exact le_refl _

theorem pvx (hp : PA n p) (y x : Nat) : p[y]! = (x : Int) ↔ vx p y = x := by
  have := pnn hp y; unfold vx; omega

theorem vx_lt (hp : PA n p) {x : Nat} (hx : x < n) : vx p x < n := (vx_get hp.2 (by rw [hp.1]; exact hx)).2

/-- The state of the first loop. -/
structure MI (n m r : Nat) (fr to_ cost p w : Array Int) (ps bs : Array (Array Int)) : Prop where
  pa : PA n p
  cv : CV n r (vx p)
  sw : w.size = m
  sb : bs.size = ps.size
  sp : ∀ k < ps.size, ps[k]!.size = n
  pp : ∀ k < ps.size, PA n ps[k]!
  lv : ∃ W, Lv n m r (vx fr) (vx to_) (wg cost) ps bs ps.size (vx p) W ∧ (∀ e < m, w[e]! = W e) ∧
    ((∀ x < n, vx p x = x) ∨ NN m r (vx fr) (vx to_) W)
  card : (nodes n r (vx p)).card + ps.size ≤ n

/-- The state of the second loop at the level `k`: the edges `into` are optimal. -/
structure BI (n m r : Nat) (fr to_ cost : Array Int) (ps bs : Array (Array Int)) (k : Nat) (p into : Array Int) : Prop where
  pa : PA n p
  cv : CV n r (vx p)
  sz : into.size = n
  rt : into[r]! = -1
  nn : ∀ b, Node n r (vx p) b → 0 ≤ into[b]!
  pp : ∀ i < k, PA n ps[i]!
  op : ∃ W Y, Lv n m r (vx fr) (vx to_) (wg cost) ps bs k (vx p) W ∧
    Ch n m r (vx fr) (vx to_) (vx p) W (vx into) Y ∧
    ∀ t, Arb n m r (vx fr) (vx to_) t → Y ≤ weight n r W t

theorem gf (hG : Graph n m r fr to_ cost) : ∀ e < m, vx fr e < n := fun e he =>
  (vx_get hG.bf (by rw [hG.sf]; exact he)).2

theorem gt (hG : Graph n m r fr to_ cost) : ∀ e < m, vx to_ e < n := fun e he =>
  (vx_get hG.bt (by rw [hG.st]; exact he)).2

theorem id_vx {p : Array Int} (hp : p.size = n) (h : ∀ x < n, p[x]! = x) : PA n p ∧ ∀ x < n, vx p x = x :=
  ⟨⟨hp, fun x hx => by rw [h x (by omega)]; omega⟩, fun x hx => by unfold vx; rw [h x hx]; rfl⟩

theorem mi_init (hG : Graph n m r fr to_ cost) (hp : p.size = n) (h : ∀ x < n, p[x]! = x) :
    MI n m r fr to_ cost p cost ([] : List (Array Int)).toArray ([] : List (Array Int)).toArray := by
  obtain ⟨h1, h2⟩ := id_vx hp h
  refine ⟨h1, ⟨fun x hx => by rw [h2 x hx]; exact hx, fun x hx => by rw [h2 x hx, h2 x hx], fun x hx => by rw [h2 x hx]⟩,
    hG.sc, rfl, fun k hk => absurd hk (by simp), fun k hk => absurd hk (by simp),
    ⟨wg cost, ⟨h2, rfl⟩, fun e _ => rfl, Or.inl h2⟩, ?_⟩
  simp only [List.size_toArray, List.length_nil, Nat.add_zero]
  unfold nodes
  exact (Finset.card_filter_le _ _).trans (by simp)

theorem mi_ent {W : Nat → Int} (hM : MI n m r fr to_ cost p w ps bs) (hW : ∀ e < m, w[e]! = W e)
    (hE : EI n r p fr to_ w m into) (hA : ∀ x < n, p[x]! = x → x ≠ r → 0 ≤ into[x]!) :
    Ent n m r (vx fr) (vx to_) (vx p) W (vx into) ∧ ∀ b, Node n r (vx p) b → 0 ≤ into[b]! := by
  have h0 : ∀ b, Node n r (vx p) b → 0 ≤ into[b]! := fun b hb => hA b hb.1 ((pvx hM.pa b b).mpr hb.2.1) hb.2.2
  refine ⟨fun b hb => ?_, h0⟩
  have hn := h0 b hb
  rcases hE.2 b hb.1 with ⟨h1, _⟩ | ⟨h1, h2, h3, h4, h5⟩
  · omega
  · refine ⟨h3, h4.2, h4.1, fun e he g1 g2 => ?_⟩
    rw [← hW e he, ← hW _ h3]
    exact h5 e he ⟨g2, g1⟩

/-- Some vertex cannot be reached. -/
theorem mi_none (hG : Graph n m r fr to_ cost) (hM : MI n m r fr to_ cost p w ps bs) (hE : EI n r p fr to_ w m into)
    (hA : ¬ ∀ x < n, p[x]! = x → x ≠ r → 0 ≤ into[x]!) (t : Nat → Nat) : ¬ Arb n m r (vx fr) (vx to_) t := by
  intro ht
  push_neg at hA
  obtain ⟨b, hb, h1, h2, h3⟩ := hA
  obtain ⟨x, hx, hxr, g1, g2⟩ := cross hM.cv (gf hG) ht ⟨hb, (pvx hM.pa b b).mp h1, h2⟩
  obtain ⟨k1, k2⟩ := ht.1 x hx hxr
  rcases hE.2 b hb with ⟨_, h⟩ | ⟨_, h, _⟩
  · exact h2 (h _ k1 ⟨g2, by rw [k2]; exact g1⟩)
  · omega

/-- `up` is the function of the parents. -/
theorem up_facts (hG : Graph n m r fr to_ cost) (hM : MI n m r fr to_ cost p w ps bs)
    (hU : NI n r p (fun x => p[vx fr (vx into x)]!) r n up)
    (hE : ∀ b, Node n r (vx p) b → vx into b < m) : PA n up ∧ vx up r = r ∧
      (∀ b, Node n r (vx p) b → vx up b = vx p (vx fr (vx into b))) ∧
      ∀ x < n, ¬ Node n r (vx p) x → vx up x = r := by
  have hr := hG.hr
  have h1 : ∀ x < n, (Node n r (vx p) x ∧ up[x]! = p[vx fr (vx into x)]!) ∨ (¬ Node n r (vx p) x ∧ up[x]! = r) := by
    intro x hx
    have := hU.2 x hx
    by_cases c : Node n r (vx p) x
    · rw [if_pos ⟨hx, (pvx hM.pa x x).mpr c.2.1, c.2.2⟩] at this
      exact Or.inl ⟨c, this⟩
    · rw [if_neg (fun g => c ⟨hx, (pvx hM.pa x x).mp g.2.1, g.2.2⟩)] at this
      exact Or.inr ⟨c, this⟩
  refine ⟨⟨hU.1, fun x hx => ?_⟩, ?_, fun b hb => ?_, fun x hx hn => ?_⟩
  · rw [hU.1] at hx
    rcases h1 x hx with ⟨g1, g2⟩ | ⟨g1, g2⟩
    · rw [g2]
      exact hM.pa.2 _ (by rw [hM.pa.1]; exact gf hG _ (hE x g1))
    · rw [g2]; omega
  · rcases h1 r hr with ⟨g1, g2⟩ | ⟨g1, g2⟩
    · exact absurd rfl g1.2.2
    · unfold vx; rw [g2]; rfl
  · rcases h1 b hb.1 with ⟨g1, g2⟩ | ⟨g1, g2⟩
    · unfold vx; rw [g2]; rfl
    · exact absurd hb g1
  · rcases h1 x hx with ⟨g1, g2⟩ | ⟨g1, g2⟩
    · exact absurd g1 hn
    · unfold vx; rw [g2]; rfl

/-- No cycle: the least edges are optimal. -/
theorem mi_done (hG : Graph n m r fr to_ cost) (hM : MI n m r fr to_ cost p w ps bs) (hE : EI n r p fr to_ w m into)
    (hA : ∀ x < n, p[x]! = x → x ≠ r → 0 ≤ into[x]!) (hU : NI n r p (fun x => p[vx fr (vx into x)]!) r n up)
    (hT : ∀ y < n, To up r y) : BI n m r fr to_ cost ps bs ps.size p into := by
  obtain ⟨W, hL, hW, h0⟩ := hM.lv
  obtain ⟨hEn, hnn⟩ := mi_ent hM hW hE hA
  obtain ⟨u1, u2, u3, u4⟩ := up_facts hG hM hU (fun b hb => (hEn b hb).1)
  have hrt : into[r]! = -1 := by
    rcases hE.2 r hG.hr with ⟨h, _⟩ | ⟨h, _⟩
    · exact h
    · exact absurd rfl h
  refine ⟨hM.pa, hM.cv, hE.1, hrt, hnn, hM.pp, W, low n r (vx p) W (vx into), hL, ⟨fun b hb => ⟨(hEn b hb).1, (hEn b hb).2.1⟩,
    fun b hb hpb => ?_, rfl⟩, fun t ht => ?_⟩
  · obtain ⟨j, hj⟩ := hT b hb
    induction j generalizing b with
    | zero => rw [show b = r from hj]; exact ReflTransGen.refl
    | succ j ih =>
      by_cases c : b = r
      · rw [c]; exact ReflTransGen.refl
      · have hbn : Node n r (vx p) b := ⟨hb, hpb, c⟩
        have hfb := gf hG _ (hEn b hbn).1
        refine ReflTransGen.head ⟨c, rfl⟩ (ih _ (hM.cv.lt _ hfb) (hM.cv.idem _ hfb) ?_)
        dsimp only
        rw [← u3 b hbn]; exact hj
  · have h1 := lower hG.hr hM.cv (gf hG) hEn h0 ht
    have h2 := weight_nonneg (nn_red hM.cv (gf hG) (gt hG) hEn h0) ht
    omega

theorem it_fix {f : Nat → Nat} {k x : Nat} (h : f^[k] x = x) (i : Nat) : f^[k * i] x = x := by
  rw [Function.iterate_mul]; exact Function.iterate_fixed h i

/-- The cycle through `v`. -/
theorem mi_cyc (hG : Graph n m r fr to_ cost) (hM : MI n m r fr to_ cost p w ps bs)
    (hU : NI n r p (fun x => p[vx fr (vx into x)]!) r n up) (hE : ∀ b, Node n r (vx p) b → vx into b < m) {v : Int}
    (hv : CR n r up v) :
    Cyc n r (vx fr) (vx p) (vx into) (fun y => ∃ i, (vx up)^[i] v.toNat = y) v.toNat := by
  obtain ⟨u1, u2, u3, u4⟩ := up_facts hG hM hU hE
  obtain ⟨v1, v2, v3, k, k1, k2, k3⟩ := hv
  have hV : v.toNat < n := by omega
  have hVr : v.toNat ≠ r := by omega
  have hne : ∀ i, (vx up)^[i] v.toNat ≠ r := by
    intro i hi
    have h1 := it_fix k3 i
    have h2 : k * i = (k - 1) * i + i := by
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rw [Nat.add_sub_cancel]; ring
    rw [h2, Function.iterate_add_apply, hi, Function.iterate_fixed u2] at h1
    exact hVr h1.symm
  have hnode : ∀ i, Node n r (vx p) ((vx up)^[i] v.toNat) := by
    intro i
    have hlt := it_lt u1 hV (i + k - 1)
    have e : vx up ((vx up)^[i + k - 1] v.toNat) = (vx up)^[i] v.toNat := by
      rw [← Function.iterate_succ_apply' (vx up), show (i + k - 1).succ = i + k by omega, Function.iterate_add_apply, k3]
    rw [← e]
    by_cases c : Node n r (vx p) ((vx up)^[i + k - 1] v.toNat)
    · have h2 := gf hG _ (hE _ c)
      refine ⟨by rw [u3 _ c]; exact hM.cv.lt _ h2, by rw [u3 _ c]; exact hM.cv.idem _ h2, by rw [e]; exact hne i⟩
    · exact absurd (e.symm.trans (u4 _ hlt c)) (hne i)
  have hnext : ∀ b, (∃ i, (vx up)^[i] v.toNat = b) → vx p (vx fr (vx into b)) = vx up b := by
    rintro b ⟨i, rfl⟩
    exact (u3 _ (hnode i)).symm
  have hup : ∀ b, (∃ i, (vx up)^[i] v.toNat = b) → ∃ i, (vx up)^[i] v.toNat = vx up b := by
    rintro b ⟨i, rfl⟩
    exact ⟨i + 1, Function.iterate_succ_apply' _ _ _⟩
  have hit : ∀ i b, (∃ i, (vx up)^[i] v.toNat = b) →
      (fun y => vx p (vx fr (vx into y)))^[i] b = (vx up)^[i] b := by
    intro i
    induction i with
    | zero => intro b _; rfl
    | succ i ih =>
      intro b hb
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
      show _ = _
      rw [hnext b hb]
      exact ih _ (hup b hb)
  refine ⟨⟨0, rfl⟩, ?_, fun b hb => ?_, fun b x hb hx => ?_⟩
  · rintro b ⟨i, rfl⟩; exact hnode i
  · rw [hnext b hb]; exact hup b hb
  · have hb' := hb
    obtain ⟨i, rfl⟩ := hb
    obtain ⟨j, rfl⟩ := hx
    refine ⟨j + (k - 1) * i, ?_⟩
    rw [hit _ _ hb', ← Function.iterate_add_apply]
    have : j + (k - 1) * i + i = j + k * i := by
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rw [Nat.add_sub_cancel]; ring
    rw [this, Function.iterate_add_apply, it_fix k3]

open Classical in
theorem mi_step (hG : Graph n m r fr to_ cost) (hM : MI n m r fr to_ cost p w ps bs) (hE : EI n r p fr to_ w m into)
    (hA : ∀ x < n, p[x]! = x → x ≠ r → 0 ≤ into[x]!) (hU : NI n r p (fun x => p[vx fr (vx into x)]!) r n up) {v : Int}
    (hv : CR n r up v) {w' p' : Array Int}
    (hw : w'.size = m ∧ ∀ e < m, w'[e]! = red r (vx fr) (vx to_) (vx p) (wg w) (vx into) e)
    (hp : p'.size = n ∧ ∀ x < n, p'[x]! = if ∃ j < n, (vx up)^[j] v.toNat = vx p x then (v.toNat : Int) else p[x]!) :
    MI n m r fr to_ cost p' w' (ps.push p) (bs.push into) ∧
      (nodes n r (vx p')).card < (nodes n r (vx p)).card := by
  obtain ⟨W, hL, hW, h0⟩ := hM.lv
  obtain ⟨hEn, hnn⟩ := mi_ent hM hW hE hA
  have hC := mi_cyc hG hM hU (fun b hb => (hEn b hb).1) hv
  have hvn := hC.node _ hC.mem
  have hPA : PA n p' := by
    refine ⟨hp.1, fun x hx => ?_⟩
    rw [hp.1] at hx
    rw [hp.2 x hx]
    split
    · have := hvn.1; omega
    · exact hM.pa.2 x (by rw [hM.pa.1]; exact hx)
  have hMe : Merge n (vx p) (fun y => ∃ i, (vx up)^[i] v.toNat = y) v.toNat (vx p') := by
    intro x hx
    have hx' := hp.2 x hx
    constructor
    · rintro ⟨i, hi⟩
      obtain ⟨-, -, -, k, k1, k2, k3⟩ := hv
      have : ∃ j < n, (vx up)^[j] v.toNat = vx p x := by
        refine ⟨i % k, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) k2, ?_⟩
        rw [← hi]
        conv_rhs => rw [← Nat.mod_add_div i k, Function.iterate_add_apply, it_fix k3]
      rw [if_pos this] at hx'
      exact (pvx hPA x _).mp hx'
    · intro hn
      rw [if_neg (fun ⟨j, _, h⟩ => hn ⟨j, h⟩)] at hx'
      show (p'[x]!).toNat = (p[x]!).toNat
      rw [hx']
  obtain ⟨hCV, -⟩ := merge_cv hM.cv hC hMe
  have hcard := merge_card hM.cv hEn hC hMe
  have hps : (ps.push p).size = ps.size + 1 := Array.size_push ..
  refine ⟨⟨hPA, hCV, hw.1, by rw [hps, Array.size_push, hM.sb], fun k hk => ?_, fun k hk => ?_, ?_, by rw [hps]; have := hM.card; omega⟩, hcard⟩
  · rw [push_at (by omega)]; split
    · exact hM.pa.1
    · exact hM.sp k (by omega)
  · rw [push_at (by omega)]; split
    · exact hM.pa
    · exact hM.pp k (by omega)
  · refine ⟨red r (vx fr) (vx to_) (vx p) W (vx into), ?_, fun e he => ?_, Or.inr (nn_red hM.cv (gf hG) (gt hG) hEn h0)⟩
    · rw [hps]
      have e1 : (ps.push p)[ps.size]! = p := by rw [push_at (le_refl _), if_pos rfl]
      have e2 : (bs.push into)[ps.size]! = into := by rw [push_at (by rw [hM.sb]), if_pos hM.sb.symm]
      refine ⟨W, ?_, ?_⟩
      · rw [e1]
        refine lv_congr _ _ _ (fun i hi => ?_) hL
        rw [push_at (by omega), push_at (by rw [hM.sb]; omega), if_neg (by omega), if_neg (by rw [hM.sb]; omega)]
        exact ⟨rfl, rfl⟩
      · rw [e1, e2]
        exact ⟨hM.cv, hEn, h0, hnn, ⟨_, _, hC, hMe⟩, rfl⟩
    · rw [hw.2 e he]
      have hx := gt hG e he
      unfold red wg
      by_cases c : vx p (vx fr e) ≠ vx p (vx to_ e) ∧ vx p (vx to_ e) ≠ r
      · rw [if_pos c, if_pos c, hW e he,
          hW _ (hEn _ ⟨hM.cv.lt _ hx, hM.cv.idem _ hx, c.2⟩).1]
      · rw [if_neg c, if_neg c, hW e he]

/-- The expansion of one cycle. -/
theorem bi_step (hG : Graph n m r fr to_ cost) {k : Nat} (hB : BI n m r fr to_ cost ps bs (k + 1) p into) {res : Array Int}
    (hR : NI n r ps[k]! (ex ps[k]! bs[k]! p into to_) (-1) n res) : BI n m r fr to_ cost ps bs k ps[k]! res := by
  obtain ⟨W, Y, ⟨w0, hL, hS⟩, hC, hY⟩ := hB.op
  obtain ⟨s1, s2, s3, s4, ⟨I, v, s5, s6⟩, rfl⟩ := hS
  have hP := hB.pp k (by omega)
  obtain ⟨hq, -⟩ := merge_cv s1 s5 s6
  have hval : ∀ b, Node n r (vx ps[k]!) b → res[b]! = ex ps[k]! bs[k]! p into to_ b := fun b hb => by
    rw [hR.2 b hb.1, if_pos ⟨hb.1, (pvx hP b b).mpr hb.2.1, hb.2.2⟩]
  have hnx : ∀ b, Node n r (vx ps[k]!) b → vx res b = if vx ps[k]! (vx to_ (vx into (vx p b))) = b then
      vx into (vx p b) else vx bs[k]! b := fun b hb => by
    show (res[b]!).toNat = _
    rw [hval b hb, ex]
    by_cases c : vx ps[k]! (vx to_ (vx into (vx p b))) = b
    · rw [if_pos c, if_pos ((pvx hP _ _).mpr c)]; rfl
    · rw [if_neg c, if_neg (fun g => c ((pvx hP _ _).mp g))]; rfl
  refine ⟨hP, s1, hR.1, ?_, fun b hb => ?_, fun i hi => hB.pp i (by omega), w0, _, hL,
    unwind s1 (gt hG) (gf hG) s2 s5 s6 hC hnx, fun t ht => ?_⟩
  · rw [hR.2 r hG.hr, if_neg (fun g => g.2.2 rfl)]
  · rw [hval b hb, ex]
    split
    · exact hB.nn _ ⟨hq.lt b hb.1, hq.idem b hb.1, fun h => hb.2.2 ((hq.root b hb.1).mp h)⟩
    · exact s4 b hb
  · have h1 := lower hG.hr s1 (gf hG) s2 s3 ht
    have h2 := hY t ht
    omega

/-- The result of `minimum_arborescence`: the edges `a[v]` of an arborescence of the least weight `c`, or there is no
arborescence. -/
def Opt (n m r : Nat) (fr to_ cost : Array Int) : Option (Int × Array Int) → Prop
  | none => ∀ t, ¬ Arb n m r (vx fr) (vx to_) t
  | some (c, a) => a.size = n ∧ a[r]! = -1 ∧ (∀ v < n, v ≠ r → 0 ≤ a[v]!) ∧ Arb n m r (vx fr) (vx to_) (vx a) ∧
      c = weight n r (wg cost) (vx a) ∧ ∀ t, Arb n m r (vx fr) (vx to_) t → c ≤ weight n r (wg cost) t

theorem bi_end (hG : Graph n m r fr to_ cost) (hB : BI n m r fr to_ cost ps bs 0 p into) :
    Opt n m r fr to_ cost (some (weight n r (wg cost) (vx into), into)) := by
  obtain ⟨W, Y, ⟨h1, rfl⟩, ⟨c1, c2, c3⟩, hY⟩ := hB.op
  have hN : ∀ v < n, v ≠ r → Node n r (vx p) v := fun v hv hr => ⟨hv, h1 v hv, hr⟩
  have e : weight n r (wg cost) (vx into) = Y := by
    rw [← c3]; unfold weight nodes
    congr 1
    exact Finset.filter_congr (fun x hx => ⟨fun h => ⟨h1 x (Finset.mem_range.mp hx), h⟩, fun h => h.2⟩)
  refine ⟨hB.sz, hB.rt, fun v hv hr => hB.nn v (hN v hv hr), ⟨fun v hv hr => ?_, fun v hv => ?_⟩, rfl, fun t ht => by rw [e]; exact hY t ht⟩
  · obtain ⟨g1, g2⟩ := c1 v (hN v hv hr)
    rw [h1 _ (gt hG _ g1)] at g2
    exact ⟨g1, g2⟩
  · have key : ∀ x, Rch r (fun x => vx p (vx fr (vx into x))) x r → x < n → Rch r (fun x => vx fr (vx into x)) x r := by
      intro x hx
      induction hx using ReflTransGen.head_induction_on with
      | refl => intro _; exact ReflTransGen.refl
      | head h hh ih =>
        rename_i x y
        intro hxn
        obtain ⟨hxr, rfl⟩ := h
        have g := gf hG _ (c1 x (hN x hxn hxr)).1
        refine ReflTransGen.head ⟨hxr, rfl⟩ ?_
        have ih := ih (vx_lt hB.pa g)
        dsimp only at ih ⊢
        rw [h1 _ g] at ih
        exact ih
    exact key v (c2 v hv (h1 v hv)) hv

end

section


variable {n m r : Nat} {p fr to_ w into up cost : Array Int} {ps bs : Array (Array Int)}

/-- The result of the first loop. -/
def D1 (n m r : Nat) (fr to_ cost p into : Array Int) (ps bs : Array (Array Int)) (ok : Bool) (t0 c : Nat) : Prop :=
  c ≤ t0 + 1 + 3 * n + m + (n + 1) * (15 * n + 3 * m + 10) ∧
    ((ok = false ∧ ∀ t, ¬ Arb n m r (vx fr) (vx to_) t) ∨
      (ok = true ∧ BI n m r fr to_ cost ps bs ps.size p into ∧ ps.size ≤ n ∧ ∀ k < ps.size, ps[k]!.size = n))

theorem weight_succ (i : Nat) (c : Nat → Int) (t : Nat → Nat) :
    weight (i + 1) r c t = weight i r c t + if i = r then 0 else c (t i) := by
  unfold weight
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_range_succ]
  by_cases h : i = r <;> simp [h]

theorem minimum_arborescence_spec (hG : Graph n m r fr to_ cost) (hf : n < 2 ^ 62) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.minimum_arborescence (n : Int) (r : Int) fr to_ cost
    ⦃⇓ a c => ⌜Opt n m r fr to_ cost a ∧ c ≤ t0 + 40 * ((n + 1) * (n + m + 1))⌝⦄ := by
  have h1 := fun (p w : Array Int) (hp : PA n p) (hw : w.size = m) => entering_spec (r := r) hG hp hw
  have h2 := fun (p into : Array Int) (hp : p.size = n) => entered_spec (n := n) (r := r) (into := into) hp
  have h3 := fun (p into : Array Int) (hp : p.size = n) => parents_spec (n := n) (r := r) (fr := fr) (into := into) hp
  have h4 := fun (up : Array Int) (hp : PA n up) => cycle_spec (r := r) hp (by omega)
  have h5 := fun (p w into : Array Int) (hp : PA n p) (hw : w.size = m) => reduced_spec (r := r) (into := into) hG hp hw
  have h6 := fun (p up : Array Int) (hp : PA n p) (hu : PA n up) (v : Int) (hv : 0 ≤ v ∧ v < n) (t0 : Nat) => by
    have := contract_spec hp hu (v := v.toNat) (by omega) t0
    rwa [Int.toNat_of_nonneg hv.1] at this
  have h7 := fun (p into q e : Array Int) (hp : p.size = n) =>
    expand_spec (n := n) (r := r) (to_ := to_) (into := into) (q := q) (e := e) hp
  mvcgen [cp.minimum_arborescence, h1, h2, h3, h4, h5, h6, h7]
  case inv1 => exact ⇓⟨xs, p⟩ c => ⌜p.size = n ∧ (∀ x < xs.prefix.length, p[x]! = x) ∧ c = t0 + 1 + n + xs.prefix.length⌝
  case inv2 =>
    rename_i s0 h0' r0 t1 p0 p1 s1 hp1 t3 into0 ps0 bs0 rr p x1 x2 into x3 ps x4 bs ok hok levels s hD
    exact ⇓⟨xs, p, into⟩ c => ⌜BI n m r fr to_ cost ps bs (ps.size - xs.prefix.length) p into ∧
      c ≤ s + xs.prefix.length * (4 * n + 2)⌝
  case inv3 =>
    rename_i s0 h0' r0 t1 p0 p1 s1 hp1 t3 into0 ps0 bs0 rr p x1 x2 into x3 ps x4 bs ok hok levels s hD rr2 into2 s2 hI2
    exact ⇓⟨xs, total⟩ c => ⌜total = weight xs.prefix.length r (wg cost) (vx into2) ∧ c = s2 + xs.prefix.length⌝
  case vc3.inv =>
    exact ⟨fun ⟨p, w, into, ps, bs, ok⟩ c => ⌜MI n m r fr to_ cost p w ps bs ∧ ok = true ∧
        c ≤ t0 + 1 + 3 * n + m + ps.size * (15 * n + 3 * m + 9)⌝,
      fun ⟨p, w, into, ps, bs, ok⟩ c => ⌜D1 n m r fr to_ cost p into ps bs ok t0 c⌝,
      fun ⟨p, w, into, ps, bs, ok⟩ => (nodes n r (vx p)).card⟩
  case vc1.step =>
    rename_i s0 h0 r0 t1 p0 pref cur suff hr b s hI p1
    obtain ⟨i1, i2, hc⟩ := hI
    dsimp only at i1 i2 hc
    obtain ⟨rfl, hlt⟩ := Proofs.Cpp.EulerianTrail.range_at hr
    refine ⟨by simp [p1, i1], fun x hx => ?_, by simp only [List.length_append, List.length_singleton]; omega⟩
    simp only [List.length_append, List.length_singleton] at hx
    show (set b _ _)[x]! = _
    rw [rset (by omega)]
    split
    · rename_i c; rw [c]
    · exact i2 x (by omega)
  case vc2.pre =>
    rename_i s0 h0 r0 t1 p0
    exact ⟨by simp [p0, t1, replicate], fun x hx => absurd hx (by simp), by simp [t1]; omega⟩
  case vc18.post.success.pre =>
    rename_i s0 h0 r0 t1 p0 p1 s hI t3 into0 ps0 bs0
    obtain ⟨i1, i2, hc⟩ := hI
    have hl : (range 0 (n : Int)).length = n := by simp [range]
    dsimp only at i1 i2 hc
    rw [hl] at i2 hc
    refine ⟨⟨mi_init hG i1 i2, rfl, ?_⟩, ?_⟩
    · have := hG.sc
      simp only [ps0, t3, List.size_toArray, List.length_nil, Nat.zero_mul, Int.toNat_natCast]; omega
    · show (nodes n r (vx p1)).card < fuel
      have : (nodes n r (vx p1)).card ≤ n := (Finset.card_filter_le _ _).trans (by simp)
      unfold fuel; omega
  case vc19.post.success.post.success.isTrue =>
    rename_i s0 h0 r0 t1 p0 p1 s hI t3 into0 ps0 bs0 rr p x1 x2 into x3 ps x4 bs ok hok s' hD
    obtain ⟨hc, hD⟩ := hD
    have hok' : ok = false := by simpa using hok
    rcases hD with ⟨_, hD⟩ | ⟨h, _⟩
    · exact ⟨hD, by nlinarith⟩
    · exact absurd (hok'.symm.trans h) (by simp)
  case vc5.hp =>
    rename_i s0 h0' r0 t1 p0 p1 s1 hp1 t3 into0 ps0 bs0 b p x1 w x2 into x3 ps x4 bs ok s hI hz
    have hM : MI n m r fr to_ cost p w ps bs := hI.1
    exact hM.pa
  case vc6.hw =>
    rename_i s0 h0' r0 t1 p0 p1 s1 hp1 t3 into0 ps0 bs0 b p x1 w x2 into x3 ps x4 bs ok s hI hz
    have hM : MI n m r fr to_ cost p w ps bs := hI.1
    exact hM.sw
  case vc7.hp =>
    rename_i s0 h0' r0 t1 p0 p1 s1 hp1 t3 into0 ps0 bs0 b p x1 w x2 into x3 ps x4 bs ok s hI hz e sa hE
    have hM : MI n m r fr to_ cost p w ps bs := hI.1
    exact hM.pa.1
  case vc8.step.isFalse.post.success.post.success.isTrue =>
    rename_i s0 h0' r0 t1 p0 p1 s1 hp1 t3 into0 ps0 bs0 b p x1 w x2 into x3 ps x4 bs ok s hI hz e sa hE ea hea sb hA
    have hM : MI n m r fr to_ cost p w ps bs := hI.1
    have hT : s ≤ t0 + 1 + 3 * n + m + ps.size * (15 * n + 3 * m + 9) := hI.2.2
    have hea : ea = false := by simpa using hea
    have hno := mi_none hG hM hE.1 (fun g => by have := hA.1.mpr g; rw [hea] at this; exact absurd this (by simp))
    have hK := Nat.mul_le_mul_right (15 * n + 3 * m + 9) (show ps.size ≤ n by have := hM.card; omega)
    refine ⟨?_, Or.inl ⟨rfl, hno⟩⟩
    rw [Nat.add_mul, Nat.one_mul]
    have : n * (15 * n + 3 * m + 9) ≤ n * (15 * n + 3 * m + 10) := Nat.mul_le_mul_left _ (by omega)
    have h1 := hE.2
    have h2 := hA.2
    omega
  case vc9.hp =>
    rename_i s0 h0' r0 t1 p0 p1 s1 hp1 t3 into0 ps0 bs0 b p x1 w x2 into x3 ps x4 bs ok s hI hz e sa hE ea hea sb hA
    have hM : MI n m r fr to_ cost p w ps bs := hI.1
    exact hM.pa.1
  case vc10.hp =>
    rename_i s0 h0' r0 t1 p0 p1 s1 hp1 t3 into0 ps0 bs0 b p x1 w x2 into x3 ps x4 bs ok s hI hz e sa hE ea hea sb hA up sc hU
    have hM : MI n m r fr to_ cost p w ps bs := hI.1
    obtain ⟨W, hL, hW, h0⟩ := hM.lv
    have hA' := hA.1.mp (by simpa using hea)
    exact (up_facts hG hM hU.1 (fun b hb => ((mi_ent hM hW hE.1 hA').1 b hb).1)).1
  case vc11.step.isFalse.post.success.post.success.isFalse.post.success.post.success.isTrue =>
    rename_i s0 h0' r0 t1 p0 p1 s1 hp1 t3 into0 ps0 bs0 b p x1 w x2 into x3 ps x4 bs ok s hI hz e sa hE ea hea sb hA up sc hU v hv sd hC
    have hM : MI n m r fr to_ cost p w ps bs := hI.1
    have hT : s ≤ t0 + 1 + 3 * n + m + ps.size * (15 * n + 3 * m + 9) := hI.2.2
    have hok : ok = true := hI.2.1
    have hA' := hA.1.mp (by simpa using hea)
    have hT2 : ∀ y < n, To up r y := by
      rcases hC.1 with g | g
      · have := g.1; have := of_decide_eq_true hv; omega
      · exact g.2
    have hK := Nat.mul_le_mul_right (15 * n + 3 * m + 9) (show ps.size ≤ n by have := hM.card; omega)
    refine ⟨?_, Or.inr ⟨hok, mi_done hG hM hE.1 hA' hU.1 hT2, by have := hM.card; omega, hM.sp⟩⟩
    rw [Nat.add_mul, Nat.one_mul]
    have : n * (15 * n + 3 * m + 9) ≤ n * (15 * n + 3 * m + 10) := Nat.mul_le_mul_left _ (by omega)
    have h1 := hE.2
    have h2 := hA.2
    have h3 := hU.2
    have h4 := hC.2
    omega
  case vc12.hp =>
    rename_i s0 h0' r0 t1 p0 p1 s1 hp1 t3 into0 ps0 bs0 b p x1 w x2 into x3 ps x4 bs ok s hI hz e sa hE ea hea sb hA up sc hU v hv sd hC
    have hM : MI n m r fr to_ cost p w ps bs := hI.1
    exact hM.pa
  case vc13.hw =>
    rename_i s0 h0' r0 t1 p0 p1 s1 hp1 t3 into0 ps0 bs0 b p x1 w x2 into x3 ps x4 bs ok s hI hz e sa hE ea hea sb hA up sc hU v hv sd hC
    have hM : MI n m r fr to_ cost p w ps bs := hI.1
    exact hM.sw
  case vc14.hp =>
    rename_i s0 h0' r0 t1 p0 p1 s1 hp1 t3 into0 ps0 bs0 b p x1 w x2 into x3 ps x4 bs ok s hI hz e sa hE ea hea sb hA up sc hU v hv sd hC w' se hR ps' bs'
    have hM : MI n m r fr to_ cost p w ps bs := hI.1
    exact hM.pa
  case vc15.hu =>
    rename_i s0 h0' r0 t1 p0 p1 s1 hp1 t3 into0 ps0 bs0 b p x1 w x2 into x3 ps x4 bs ok s hI hz e sa hE ea hea sb hA up sc hU v hv sd hC w' se hR ps' bs'
    have hM : MI n m r fr to_ cost p w ps bs := hI.1
    obtain ⟨W, hL, hW, h0⟩ := hM.lv
    have hA' := hA.1.mp (by simpa using hea)
    exact (up_facts hG hM hU.1 (fun b hb => ((mi_ent hM hW hE.1 hA').1 b hb).1)).1
  case vc16.hv =>
    rename_i s0 h0' r0 t1 p0 p1 s1 hp1 t3 into0 ps0 bs0 b p x1 w x2 into x3 ps x4 bs ok s hI hz e sa hE ea hea sb hA up sc hU v hv sd hC w' se hR ps' bs'
    rcases hC.1 with g | g
    · exact ⟨g.1, g.2.1⟩
    · exact absurd (decide_eq_true (by omega)) hv
  case vc17.step.isFalse.post.success.post.success.isFalse.post.success.post.success.isFalse.post.success.post.success =>
    rename_i s0 h0' r0 t1 p0 p1 s1 hp1 t3 into0 ps0 bs0 b p x1 w x2 into x3 ps x4 bs ok s hI hz e sa hE ea hea sb hA up sc hU v hv sd hC w' se hR ps' bs' p' sf hP
    have hM : MI n m r fr to_ cost p w ps bs := hI.1
    have hT : s ≤ t0 + 1 + 3 * n + m + ps.size * (15 * n + 3 * m + 9) := hI.2.2
    have hok : ok = true := hI.2.1
    have hA' := hA.1.mp (by simpa using hea)
    have hc : CR n r up v := by
      rcases hC.1 with g | g
      · exact g
      · exact absurd (decide_eq_true (by omega)) hv
    obtain ⟨g1, g2⟩ := mi_step hG hM hE.1 hA' hU.1 hc hR.1 (p' := p')
      (by rw [Int.toNat_of_nonneg hc.1]; exact hP.1)
    refine ⟨⟨g1, hok, ?_⟩, g2⟩
    have hps : ps'.size = ps.size + 1 := Array.size_push ..
    rw [hps, Nat.add_mul, Nat.one_mul]
    have h1 := hE.2
    have h2 := hA.2
    have h3 := hU.2
    have h4 := hC.2
    have h5 := hR.2
    have h6 := hP.2
    omega
  case vc20.hp =>
    rename_i s0 h0' r0 t1 p0 p1 s1 hp1 t3 into0 ps0 bs0 rr p x1 x2 into x3 ps x4 bs ok hok levels s hD pref cur suff hr b pp ii s2 hI
    obtain ⟨-, ⟨g, -⟩ | ⟨-, -, -, hD⟩⟩ := hD
    · exact absurd g (by simpa using hok)
    · have hD : ∀ k < ps.size, ps[k]!.size = n := hD
      obtain ⟨hc, hlt⟩ := Proofs.Cpp.Lis.rangeDown_cursor hr
      have hl : levels = (ps.size : Int) := rfl
      rw [get_eq]
      exact hD _ (by omega)
  case vc21.step.post.success =>
    rename_i s0 h0' r0 t1 p0 p1 s1 hp1 t3 into0 ps0 bs0 rr p x1 x2 into x3 ps x4 bs ok hok levels s hD pref cur suff hr b pp ii s2 hI res s3 hR p'
    obtain ⟨-, ⟨g, -⟩ | ⟨-, -, -, hD⟩⟩ := hD
    · exact absurd g (by simpa using hok)
    · have hD : ∀ k < ps.size, ps[k]!.size = n := hD
      obtain ⟨hc, hlt⟩ := Proofs.Cpp.Lis.rangeDown_cursor hr
      have hl : levels = (ps.size : Int) := rfl
      obtain ⟨k, hk⟩ : ∃ k, ps.size = k + 1 + pref.length := ⟨ps.size - 1 - pref.length, by omega⟩
      have hck : cur.toNat = k := by omega
      have hB : BI n m r fr to_ cost ps bs (ps.size - pref.length) pp ii := hI.1
      have hT : s2 ≤ s + pref.length * (4 * n + 2) := hI.2
      rw [show ps.size - pref.length = k + 1 by omega] at hB
      obtain ⟨hR, hT2⟩ := hR
      simp only [get_eq, hck] at hR hT2
      have hB' := bi_step hG hB hR
      have hsz := hD k (by omega)
      refine ⟨?_, ?_⟩
      · show BI n m r fr to_ cost ps bs (ps.size - (pref ++ [cur]).length) (get ps cur) res
        rw [List.length_append, List.length_singleton, show ps.size - (pref.length + 1) = k by omega, get_eq, hck]
        exact hB'
      · show s3 + (get ps cur).size ≤ s + (pref ++ [cur]).length * (4 * n + 2)
        rw [get_eq, hck, hsz, List.length_append, List.length_singleton]
        rw [Nat.add_mul, Nat.one_mul]
        omega
  case vc22.post.success.post.success.isFalse.pre =>
    rename_i s0 h0' r0 t1 p0 p1 s1 hp1 t3 into0 ps0 bs0 rr p x1 x2 into x3 ps x4 bs ok hok levels s hD
    obtain ⟨-, ⟨g, -⟩ | ⟨-, hB, -⟩⟩ := hD
    · exact absurd g (by simpa using hok)
    · exact ⟨hB, by simp⟩
  case vc23.step.isTrue =>
    rename_i s0 h0' r0 t1 p0 p1 s1 hp1 t3 into0 ps0 bs0 rr p x1 x2 into x3 ps x4 bs ok hok levels s hD rr2 into2 s2 hI2 pref cur suff hr b s3 hI hx total
    obtain ⟨rfl, hlt⟩ := Proofs.Cpp.EulerianTrail.range_at hr
    obtain ⟨i1, i2⟩ := hI
    have hx : pref.length ≠ r := by have := of_decide_eq_true hx; omega
    refine ⟨?_, by simp only [List.length_append, List.length_singleton]; dsimp only at i2; omega⟩
    simp only [List.length_append, List.length_singleton]
    rw [weight_succ, if_neg hx, ← i1]
    show b + get cost (get into2 _) = _
    rw [rget]; rfl
  case vc24.step.isFalse =>
    rename_i s0 h0' r0 t1 p0 p1 s1 hp1 t3 into0 ps0 bs0 rr p x1 x2 into x3 ps x4 bs ok hok levels s hD rr2 into2 s2 hI2 pref cur suff hr b s3 hI hx
    obtain ⟨rfl, hlt⟩ := Proofs.Cpp.EulerianTrail.range_at hr
    obtain ⟨i1, i2⟩ := hI
    have hx : pref.length = r := by by_contra g; exact hx (decide_eq_true (by omega))
    refine ⟨?_, by simp only [List.length_append, List.length_singleton]; dsimp only at i2; omega⟩
    simp only [List.length_append, List.length_singleton]
    rw [weight_succ, if_pos hx, ← i1, add_zero]
  case vc25.post.success.post.success.isFalse.post.success.pre =>
    exact ⟨by simp [weight], by simp⟩
  case vc26.post.success.post.success.isFalse.post.success.post.success =>
    rename_i s0 h0' r0 t1 p0 p1 s1 hp1 t3 into0 ps0 bs0 rr p x1 x2 into x3 ps x4 bs ok hok levels s hD rr2 into2 s2 hI2 total res s3 hI
    obtain ⟨hc, ⟨g, -⟩ | ⟨-, -, hK, -⟩⟩ := hD
    · exact absurd g (by simpa using hok)
    · have hl : (range 0 (n : Int)).length = n := by simp [range]
      have hl2 : (rangeDown 0 (levels - 1)).length = ps.size := by simp [rangeDown, levels, size]
      obtain ⟨i1, i2⟩ := hI
      obtain ⟨hB, hT⟩ := hI2
      dsimp only at i1 i2 hB hT
      rw [hl] at i1 i2
      rw [hl2] at hT hB
      rw [Nat.sub_self] at hB
      have hB' := bi_end hG hB
      rw [← i1] at hB'
      refine ⟨hB', ?_⟩
      have hK' := Nat.mul_le_mul_right (4 * n + 2) hK
      nlinarith
  all_goals simp

end

end Proofs.Cpp.MinimumArborescence
