import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Logic.Relation
import Mathlib.Tactic.Ring

/-! # Minimum arborescences (the mathematics of `cp::minimum_arborescence`, Chu-Liu and Edmonds)

The graph has the vertices `0, ..., n - 1` and the edges `fr e → dst e`, `e < m`. An arborescence of the root `r` is
given by its edge `t v` into each vertex `v ≠ r` (`Arb`).

A contraction is a function `p` from the vertices to the representatives of their nodes (`CV`). At a level of the
algorithm, `bst b` is a least edge into the node `b` (`Ent`), `red` the reduced weights, and a cycle of the edges `bst`
(`Cyc`) is contracted for the next level. `lower` bounds the weight of every arborescence from below, and `unwind` turns
an optimal choice of the next level (`Ch`) into one of this level. -/

open Relation

namespace Proofs.Math.Arborescence

variable (n m r : Nat) (fr dst : Nat → Nat)

/-- `f x`, `f (f x)`, ... reaches the root from `x`. -/
def Rch (f : Nat → Nat) (x y : Nat) : Prop := ReflTransGen (fun x y => x ≠ r ∧ y = f x) x y

/-- `t v` are the edges of an arborescence of the root `r`. -/
def Arb (t : Nat → Nat) : Prop :=
  (∀ v < n, v ≠ r → t v < m ∧ dst (t v) = v) ∧ ∀ v < n, Rch r (fun x => fr (t x)) v r

/-- The weight of an arborescence. -/
def weight (c : Nat → Int) (t : Nat → Nat) : Int := ∑ v ∈ (Finset.range n).filter (fun v => v ≠ r), c (t v)

/-- `p x` is the representative of the node of the vertex `x`. The root is alone in its node. -/
structure CV (p : Nat → Nat) : Prop where
  lt : ∀ x < n, p x < n
  idem : ∀ x < n, p (p x) = p x
  root : ∀ x < n, (p x = r ↔ x = r)

/-- `b` is a node other than the root. -/
def Node (p : Nat → Nat) (b : Nat) : Prop := b < n ∧ p b = b ∧ b ≠ r

/-- The nodes other than the root. -/
def nodes (p : Nat → Nat) : Finset Nat := (Finset.range n).filter (fun b => p b = b ∧ b ≠ r)

theorem mem_nodes (p : Nat → Nat) (b : Nat) : b ∈ nodes n r p ↔ Node n r p b := by
  unfold nodes Node; rw [Finset.mem_filter, Finset.mem_range]

/-- `bst b` is a least edge into the node `b`. -/
def Ent (p : Nat → Nat) (w : Nat → Int) (bst : Nat → Nat) : Prop :=
  ∀ b, Node n r p b → bst b < m ∧ p (dst (bst b)) = b ∧ p (fr (bst b)) ≠ b ∧
    ∀ e < m, p (dst e) = b → p (fr e) ≠ b → w (bst b) ≤ w e

/-- The reduced weights. -/
def red (p : Nat → Nat) (w : Nat → Int) (bst : Nat → Nat) (e : Nat) : Int :=
  if p (fr e) ≠ p (dst e) ∧ p (dst e) ≠ r then w e - w (bst (p (dst e))) else w e

/-- The total weight of the least edges. -/
def low (p : Nat → Nat) (w : Nat → Int) (bst : Nat → Nat) : Int := ∑ b ∈ nodes n r p, w (bst b)

/-- The edges other than loops and those into the root have nonnegative weights. -/
def NN (w : Nat → Int) : Prop := ∀ e < m, dst e ≠ r → fr e ≠ dst e → 0 ≤ w e

variable {n m r fr dst}

/-- An arborescence enters every node. -/
theorem cross {p : Nat → Nat} (hp : CV n r p) (hfr : ∀ e < m, fr e < n) {t : Nat → Nat} (ht : Arb n m r fr dst t)
    {b : Nat} (hb : Node n r p b) : ∃ x < n, x ≠ r ∧ p x = b ∧ p (fr (t x)) ≠ b := by
  have key : ∀ x, Rch r (fun x => fr (t x)) x r → x < n → p x = b → ∃ x < n, x ≠ r ∧ p x = b ∧ p (fr (t x)) ≠ b := by
    intro x hx
    induction hx using ReflTransGen.head_induction_on with
    | refl =>
      intro h1 h2
      exact absurd (h2.symm.trans ((hp.root r h1).mpr rfl)) hb.2.2
    | head h hh ih =>
      rename_i x y
      intro h1 h2
      obtain ⟨hx, rfl⟩ := h
      by_cases c : p (fr (t x)) = b
      · exact ih (hfr _ (ht.1 x h1 hx).1) c
      · exact ⟨x, h1, hx, h2, c⟩
  exact key b (ht.2 b hb.1) hb.1 hb.2.1

/-- One level of the lower bound. -/
theorem lower {p : Nat → Nat} {w : Nat → Int} {bst : Nat → Nat} (hr : r < n) (hp : CV n r p) (hfr : ∀ e < m, fr e < n)
    (hE : Ent n m r fr dst p w bst) (h0 : (∀ x < n, p x = x) ∨ NN m r fr dst w) {t : Nat → Nat} (ht : Arb n m r fr dst t) :
    low n r p w bst + weight n r (red r fr dst p w bst) t ≤ weight n r w t := by
  unfold low weight
  have hS : ∀ x ∈ (Finset.range n).filter (fun v => v ≠ r), w (t x) = red r fr dst p w bst (t x) +
      (if p (fr (t x)) ≠ p x then w (bst (p x)) else 0) := fun x hx => by
    rw [Finset.mem_filter, Finset.mem_range] at hx
    have h1 := ht.1 x hx.1 hx.2
    have h2 : p x ≠ r := fun h => hx.2 ((hp.root x hx.1).mp h)
    unfold red
    rw [h1.2]
    by_cases c : p (fr (t x)) = p x
    · rw [if_neg (fun h => h.1 c), if_neg (fun h => h c), add_zero]
    · rw [if_pos ⟨c, h2⟩, if_pos c]; ring
  rw [Finset.sum_congr rfl hS, Finset.sum_add_distrib, add_comm]
  apply Int.add_le_add_left
  have hm : ∀ x ∈ (Finset.range n).filter (fun v => v ≠ r), p x ∈ nodes n r p := fun x hx => by
    rw [Finset.mem_filter, Finset.mem_range] at hx
    rw [mem_nodes]
    exact ⟨hp.lt x hx.1, hp.idem x hx.1, fun h => hx.2 ((hp.root x hx.1).mp h)⟩
  rcases h0 with h0 | h0
  · have e : nodes n r p = (Finset.range n).filter (fun v => v ≠ r) := by
      unfold nodes
      exact Finset.filter_congr (fun x hx => ⟨fun h => h.2, fun h => ⟨h0 x (Finset.mem_range.mp hx), h⟩⟩)
    rw [e]
    refine Finset.sum_le_sum (fun x hx => ?_)
    rw [← e, mem_nodes] at hx
    obtain ⟨y, hy, hyr, h1, h2⟩ := cross hp hfr ht hx
    have hyx : y = x := (h0 y hy).symm.trans h1
    subst hyx
    rw [h1, if_pos h2]
  · rw [← Finset.sum_fiberwise_of_maps_to hm]
    refine Finset.sum_le_sum (fun b hb => ?_)
    rw [mem_nodes] at hb
    obtain ⟨y, hy, hyr, h1, h2⟩ := cross hp hfr ht hb
    obtain ⟨g1, g2, g3, -⟩ := hE b hb
    have hnn : 0 ≤ w (bst b) := by
      refine h0 _ g1 (fun h => ?_) (fun h => ?_)
      · rw [h] at g2
        exact hb.2.2 (g2.symm.trans ((hp.root r hr).mpr rfl))
      · rw [h] at g3; exact g3 g2
    have hym : y ∈ ((Finset.range n).filter (fun v => v ≠ r)).filter (fun x => p x = b) := by
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_range]; exact ⟨⟨hy, hyr⟩, h1⟩
    refine le_trans ?_ (Finset.single_le_sum (f := fun x => if p (fr (t x)) ≠ p x then w (bst (p x)) else 0)
      (fun x hx => ?_) hym)
    · show w (bst b) ≤ if p (fr (t y)) ≠ p y then w (bst (p y)) else 0
      rw [h1, if_pos h2]
    · rw [(Finset.mem_filter.mp hx).2]
      split
      · exact hnn
      · exact le_refl _

theorem arb_ne {t : Nat → Nat} (ht : Arb n m r fr dst t) {x : Nat} (hx : x < n) (hr : x ≠ r) : fr (t x) ≠ x := by
  intro hc
  have key : ∀ y, Rch r (fun x => fr (t x)) x y → y = x := by
    intro y hy
    induction hy with
    | refl => rfl
    | tail _ h ih => rw [h.2, ih]; exact hc
  exact hr (key r (ht.2 x hx)).symm

theorem weight_nonneg {w : Nat → Int} (h : NN m r fr dst w) {t : Nat → Nat} (ht : Arb n m r fr dst t) :
    0 ≤ weight n r w t := by
  refine Finset.sum_nonneg (fun x hx => ?_)
  rw [Finset.mem_filter, Finset.mem_range] at hx
  obtain ⟨h1, h2⟩ := ht.1 x hx.1 hx.2
  exact h _ h1 (by rw [h2]; exact hx.2) (by rw [h2]; exact arb_ne ht hx.1 hx.2)

theorem nn_red {p : Nat → Nat} {w : Nat → Int} {bst : Nat → Nat} (hp : CV n r p) (hfr : ∀ e < m, fr e < n)
    (hto : ∀ e < m, dst e < n) (hE : Ent n m r fr dst p w bst) (h0 : (∀ x < n, p x = x) ∨ NN m r fr dst w) :
    NN m r fr dst (red r fr dst p w bst) := by
  intro e he h1 h2
  unfold red
  split
  · rename_i h
    have hb : Node n r p (p (dst e)) := ⟨hp.lt _ (hto e he), hp.idem _ (hto e he), h.2⟩
    have := (hE _ hb).2.2.2 e he rfl h.1
    omega
  · rename_i h
    rcases h0 with h0 | h0
    · exact absurd ⟨by rw [h0 _ (hfr e he), h0 _ (hto e he)]; exact h2, by rw [h0 _ (hto e he)]; exact h1⟩ h
    · exact h0 e he h1 h2

/-! ## The choice of the edges -/

/-- `ch b` are the edges of an arborescence of the nodes, of the weight `Y`. -/
def Ch (n m r : Nat) (fr dst p : Nat → Nat) (w : Nat → Int) (ch : Nat → Nat) (Y : Int) : Prop :=
  (∀ b, Node n r p b → ch b < m ∧ p (dst (ch b)) = b) ∧ (∀ b < n, p b = b → Rch r (fun x => p (fr (ch x))) b r) ∧
    ∑ b ∈ nodes n r p, w (ch b) = Y

/-- `I` is the cycle of the edges `bst` through `v`. -/
structure Cyc (n r : Nat) (fr p bst : Nat → Nat) (I : Nat → Prop) (v : Nat) : Prop where
  mem : I v
  node : ∀ b, I b → Node n r p b
  next : ∀ b, I b → I (p (fr (bst b)))
  orbit : ∀ b x, I b → I x → ∃ i, (fun y => p (fr (bst y)))^[i] b = x

/-- `q` is `p` after the contraction of the cycle `I` into `v`. -/
def Merge (n : Nat) (p : Nat → Nat) (I : Nat → Prop) (v : Nat) (q : Nat → Nat) : Prop :=
  ∀ x < n, (I (p x) → q x = v) ∧ (¬ I (p x) → q x = p x)

theorem merge_cv {p q bst : Nat → Nat} {I : Nat → Prop} {v : Nat} (hp : CV n r p) (hI : Cyc n r fr p bst I v)
    (hM : Merge n p I v q) : CV n r q ∧ (∀ x < n, q (p x) = q x) ∧ q v = v ∧ ∀ b, Node n r q b → Node n r p b := by
  have hv := hI.node v hI.mem
  have hqv : q v = v := (hM v hv.1).1 (by rw [hv.2.1]; exact hI.mem)
  have hqp : ∀ x < n, q (p x) = q x := fun x hx => by
    have h1 := hM x hx
    have h2 := hM (p x) (hp.lt x hx)
    rw [hp.idem x hx] at h2
    by_cases c : I (p x)
    · rw [h1.1 c, h2.1 c]
    · rw [h1.2 c, h2.2 c]
  refine ⟨⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩, hqp, hqv, fun b hb => ?_⟩
  · by_cases c : I (p x)
    · rw [(hM x hx).1 c]; exact hv.1
    · rw [(hM x hx).2 c]; exact hp.lt x hx
  · by_cases c : I (p x)
    · rw [(hM x hx).1 c]; exact hqv
    · have h1 := hqp x hx
      rw [(hM x hx).2 c] at h1 ⊢; exact h1
  · by_cases c : I (p x)
    · rw [(hM x hx).1 c]
      constructor
      · intro h; exact absurd h hv.2.2
      · intro h; exact absurd ((hp.root x hx).mpr h) (hI.node _ c).2.2
    · rw [(hM x hx).2 c]; exact hp.root x hx
  · refine ⟨hb.1, ?_, hb.2.2⟩
    by_cases c : I (p b)
    · have : b = v := by rw [← hb.2.1]; exact (hM b hb.1).1 c
      rw [this]; exact hv.2.1
    · rw [← (hM b hb.1).2 c]; exact hb.2.1

/-- A contraction decreases the number of the nodes. -/
theorem merge_card {p q bst : Nat → Nat} {w : Nat → Int} {I : Nat → Prop} {v : Nat} (hp : CV n r p)
    (hE : Ent n m r fr dst p w bst) (hI : Cyc n r fr p bst I v) (hM : Merge n p I v q) :
    (nodes n r q).card < (nodes n r p).card := by
  obtain ⟨-, -, hqv, hqn⟩ := merge_cv hp hI hM
  have hv := hI.node v hI.mem
  have hu := hI.next v hI.mem
  have hun := hI.node _ hu
  have hne := (hE v hv).2.2.1
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨p (fr (bst v)), (mem_nodes _ _ _ _).mpr hun, fun h => ?_⟩
    have h2 := ((mem_nodes _ _ _ _).mp h).2.1
    rw [(hM _ hun.1).1 (by rw [hun.2.1]; exact hu)] at h2
    exact hne h2.symm
  · intro b hb
    rw [mem_nodes] at hb ⊢
    exact hqn b hb

/-- The edges of the nodes of `p` from those of `q`: the edge of a node of `q` enters one of its nodes of `p`, and the
other nodes of `p` keep their least edges. -/
theorem unwind {p q bst : Nat → Nat} {w : Nat → Int} {I : Nat → Prop} {v : Nat} (hp : CV n r p) (hto : ∀ e < m, dst e < n)
    (hfr : ∀ e < m, fr e < n) (hE : Ent n m r fr dst p w bst) (hI : Cyc n r fr p bst I v) (hM : Merge n p I v q)
    {ch nx : Nat → Nat} {Y : Int} (hC : Ch n m r fr dst q (red r fr dst p w bst) ch Y)
    (hnx : ∀ b, Node n r p b → nx b = if p (dst (ch (q b))) = b then ch (q b) else bst b) :
    Ch n m r fr dst p w nx (low n r p w bst + Y) := by
  obtain ⟨hq, hqp, hqv, hqn⟩ := merge_cv hp hI hM
  obtain ⟨c1, c2, c3⟩ := hC
  -- the node of `q` of a node of `p`
  have hB : ∀ b, Node n r p b → Node n r q (q b) := fun b hb =>
    ⟨hq.lt b hb.1, hq.idem b hb.1, fun h => hb.2.2 ((hq.root b hb.1).mp h)⟩
  have hnI : ∀ b, Node n r p b → ¬ I b → q b = b ∧ p (dst (ch (q b))) = b := fun b hb hn => by
    have e1 : q b = b := by rw [(hM b hb.1).2 (by rw [hb.2.1]; exact hn)]; exact hb.2.1
    refine ⟨e1, ?_⟩
    obtain ⟨g1, g2⟩ := c1 _ (hB b hb)
    have hx := hto _ g1
    by_cases c : I (p (dst (ch (q b))))
    · rw [(hM _ hx).1 c] at g2
      rw [e1] at g2; rw [← g2] at hn; exact absurd hI.mem hn
    · rw [(hM _ hx).2 c] at g2; rw [g2]; exact e1
  have hst : ∀ b, Node n r p b → nx b < m ∧ p (dst (nx b)) = b ∧ p (fr (nx b)) ≠ b := fun b hb => by
    obtain ⟨g1, g2⟩ := c1 _ (hB b hb)
    rw [hnx b hb]
    split
    · rename_i c
      refine ⟨g1, c, fun h => ?_⟩
      -- a loop of the node `q b` cannot reach the root
      have hloop : q (fr (ch (q b))) = q b := by
        rw [← hqp _ (hfr _ g1), h]
      have key : ∀ y, Rch r (fun x => q (fr (ch x))) (q b) y → y = q b := by
        intro y hy
        induction hy with
        | refl => rfl
        | tail _ h ih => rw [h.2, ih]; exact hloop
      exact (hB b hb).2.2 (key r (c2 _ (hB b hb).1 (hB b hb).2.1)).symm
    · have := hE b hb; exact ⟨this.1, this.2.1, this.2.2.1⟩
  refine ⟨fun b hb => ⟨(hst b hb).1, (hst b hb).2.1⟩, ?_, ?_⟩
  · -- every node reaches the root
    have key : ∀ B, Rch r (fun x => q (fr (ch x))) B r → B < n → q B = B → ∀ b < n, p b = b → q b = B →
        Rch r (fun x => p (fr (nx x))) b r := by
      intro B hBr
      induction hBr using ReflTransGen.head_induction_on with
      | refl =>
        intro h1 _ b hb _ hbr
        rw [(hq.root b hb).mp hbr]; exact ReflTransGen.refl
      | head h hh ih =>
        rename_i B B'
        intro h1 h2 b hb hpb hqb
        obtain ⟨hBr, hB'⟩ := h
        have hbr : b ≠ r := fun hc => hBr (hqb.symm.trans ((hq.root b hb).mpr hc))
        have hbn : Node n r p b := ⟨hb, hpb, hbr⟩
        obtain ⟨g1, g2⟩ := c1 B ⟨h1, h2, hBr⟩
        have hx := hto _ g1
        have hy := hfr _ g1
        -- leave the node `B` by its edge
        have leave : ∀ x, Node n r p x → q x = B → p (dst (ch B)) = x → Rch r (fun x => p (fr (nx x))) x r := by
          intro x hx1 hx2 hx3
          have e : nx x = ch B := by rw [hnx x hx1, hx2, if_pos hx3]
          refine ReflTransGen.head ⟨hx1.2.2, rfl⟩ ?_
          show ReflTransGen _ (p (fr (nx x))) r
          rw [e]
          have hB'' : B' = q (fr (ch B)) := hB'
          refine ih (by rw [hB'']; exact hq.lt _ hy) (by rw [hB'']; exact hq.idem _ hy) _ (hp.lt _ hy) (hp.idem _ hy) ?_
          rw [hqp _ hy, hB'']
        by_cases c : I b
        · have hBv : B = v := by rw [← hqb]; exact (hM b hb).1 (by rw [hpb]; exact c)
          have hx0 : I (p (dst (ch B))) := by
            by_contra hc
            have h3 := (hM _ hx).2 hc
            rw [g2] at h3
            rw [← h3, hBv] at hc; exact hc hI.mem
          have hx0n := hI.node _ hx0
          have walk : ∀ i y, I y → (fun y => p (fr (bst y)))^[i] y = p (dst (ch B)) →
              Rch r (fun x => p (fr (nx x))) y r := by
            intro i
            induction i with
            | zero =>
              intro y hy1 hy2
              have hyn := hI.node y hy1
              exact leave y hyn (by rw [(hM y hyn.1).1 (by rw [hyn.2.1]; exact hy1), hBv]) hy2.symm
            | succ i ihi =>
              intro y hy1 hy2
              have hyn := hI.node y hy1
              have hqy : q y = B := by rw [(hM y hyn.1).1 (by rw [hyn.2.1]; exact hy1), hBv]
              by_cases d : p (dst (ch B)) = y
              · exact leave y hyn hqy d
              · refine ReflTransGen.head ⟨hyn.2.2, rfl⟩ ?_
                show ReflTransGen _ (p (fr (nx y))) r
                rw [hnx y hyn, hqy, if_neg d]
                exact ihi _ (hI.next y hy1) hy2
          obtain ⟨i, hi⟩ := hI.orbit b _ c hx0
          exact walk i b c hi
        · obtain ⟨e1, e2⟩ := hnI b hbn c
          rw [hqb] at e2
          exact leave b hbn hqb e2
    intro b hb hpb
    by_cases c : b = r
    · rw [c]; exact ReflTransGen.refl
    · have h := hB b ⟨hb, hpb, c⟩
      exact key (q b) (c2 _ h.1 h.2.1) h.1 h.2.1 b hb hpb rfl
  · -- the weight
    have e1 : ∀ b ∈ nodes n r p, w (nx b) = w (bst b) + red r fr dst p w bst (nx b) := fun b hb => by
      rw [mem_nodes] at hb
      obtain ⟨-, h2, h3⟩ := hst b hb
      unfold red
      rw [h2, if_pos ⟨h3, hb.2.2⟩]; ring
    rw [Finset.sum_congr rfl e1, Finset.sum_add_distrib]
    unfold low
    congr 1
    rw [← c3]
    have e2 : ∀ b ∈ nodes n r p, red r fr dst p w bst (nx b) =
        if p (dst (ch (q b))) = b then red r fr dst p w bst (ch (q b)) else 0 := fun b hb => by
      rw [mem_nodes] at hb
      rw [hnx b hb]
      split
      · rfl
      · obtain ⟨-, h2, h3, -⟩ := hE b hb
        unfold red
        rw [h2, if_pos ⟨h3, hb.2.2⟩]; ring
    rw [Finset.sum_congr rfl e2, ← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun B _ => p (dst (ch B))) (fun B hB' => ?_) (fun B hB' C hC' he => ?_) (fun b hb => ?_) (fun B hB' => ?_)
    · rw [mem_nodes] at hB'
      obtain ⟨g1, g2⟩ := c1 B hB'
      have hx := hto _ g1
      rw [Finset.mem_filter, mem_nodes]
      have e : q (p (dst (ch B))) = B := by rw [hqp _ hx, g2]
      refine ⟨⟨hp.lt _ hx, hp.idem _ hx, fun h => ?_⟩, by rw [e]⟩
      rw [(hp.root _ hx).mp h] at g2
      exact hB'.2.2 (g2.symm.trans ((hq.root r (by rw [← (hp.root _ hx).mp h]; exact hx)).mpr rfl))
    · rw [mem_nodes] at hB' hC'
      obtain ⟨g1, g2⟩ := c1 B hB'
      obtain ⟨g3, g4⟩ := c1 C hC'
      have he : p (dst (ch B)) = p (dst (ch C)) := he
      rw [← g2, ← hqp _ (hto _ g1), he, hqp _ (hto _ g3), g4]
    · rw [Finset.mem_filter, mem_nodes] at hb
      exact ⟨q b, (mem_nodes _ _ _ _).mpr (hB b hb.1), hb.2⟩
    · rw [mem_nodes] at hB'
      obtain ⟨g1, g2⟩ := c1 B hB'
      show _ = red r fr dst p w bst (ch (q (p (dst (ch B)))))
      rw [hqp _ (hto _ g1), g2]

end Proofs.Math.Arborescence
