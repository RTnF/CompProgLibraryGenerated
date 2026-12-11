import Proofs.Cpp.Gen.SequenceTreap
import Proofs.Math.SequenceTreapMath
import Proofs.Cpp.Lib.Basic
import Proofs.Cpp.FenwickTree

/-! # `SequenceTreap` (library/array/sequence_treap.hpp)

`St s l`: `s` is the sequence of the nodes `l`, and `seq s l` are its elements. `insert_spec`, `erase_spec`,
`reverse_spec`, `sum_spec`, `get_spec`: the operations are those of a list, with a cost `O(1 + work)`. The expectation of
`work` is `O(log n)` (`Proofs/Math/SequenceTreapMath.lean`). `rc` counts the records of the priorities. -/

open Std.Do Proofs.Cpp Proofs.Cpp.Gen Proofs.Math.SequenceTreap
open scoped BigOperators

namespace Proofs.Cpp.SequenceTreap

/-! ## The trees -/

abbrev Nodes := Array cp.SequenceNode

def pr (a : Nodes) (j : Nat) : Nat := a[j]!.priority.toNat

def val (a : Nodes) (j : Nat) : Int := a[j]!.value

/-- The records of the priorities. -/
def rc (a : Nodes) (l : List Nat) : Nat := recs 0 (l.map (pr a))

/-- The sum of the elements. -/
def total (a : Nodes) (l : List Nat) : Int := (l.map (val a)).sum

/-- The tree `t` has the sequence `l` of nodes. -/
inductive Rep (a : Nodes) : Int → List Nat → Prop
  | nil : Rep a 0 []
  | node (i : Nat) (L R : List Nat) : 0 < i → i < a.size → Rep a a[i]!.left L → Rep a a[i]!.right R →
      a[i]!.size_ = ((L ++ i :: R).length : Int) → a[i]!.sum = total a (L ++ i :: R) →
      (∀ j ∈ L ++ R, pr a j ≤ pr a i) → (L ++ i :: R).Nodup →
      Rep a (i : Int) (if a[i]!.rev then (L ++ i :: R).reverse else L ++ i :: R)

/-- Only the nodes of `l` have changed, and no values and no priorities. -/
structure Same (a b : Nodes) (l : List Nat) : Prop where
  sz : b.size = a.size
  eq : ∀ j, j ∉ l → b[j]! = a[j]!
  vl : ∀ j, val b j = val a j
  pp : ∀ j, pr b j = pr a j

theorem Same.refl (a : Nodes) (l : List Nat) : Same a a l := ⟨rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩

theorem Same.sub {a b : Nodes} {l l' : List Nat} (h : Same a b l) (hl : ∀ j ∈ l, j ∈ l') : Same a b l' :=
  ⟨h.sz, fun j hj => h.eq j fun c => hj (hl j c), h.vl, h.pp⟩

theorem Same.trans {a b c : Nodes} {l : List Nat} (h : Same a b l) (g : Same b c l) : Same a c l :=
  ⟨g.sz.trans h.sz, fun j hj => (g.eq j hj).trans (h.eq j hj), fun j => (g.vl j).trans (h.vl j),
    fun j => (g.pp j).trans (h.pp j)⟩

theorem Same.rc {a b : Nodes} {l : List Nat} (h : Same a b l) (x : List Nat) : rc b x = rc a x := by
  unfold SequenceTreap.rc; rw [List.map_congr_left fun j _ => h.pp j]

theorem Same.total {a b : Nodes} {l : List Nat} (h : Same a b l) (x : List Nat) : total b x = total a x := by
  unfold SequenceTreap.total; rw [List.map_congr_left fun j _ => h.vl j]

theorem Rep.nodup {a : Nodes} {t : Int} {l : List Nat} (h : Rep a t l) : l.Nodup := by
  cases h with
  | nil => exact List.nodup_nil
  | node i L R _ _ _ _ _ _ _ hn => split; exacts [(List.reverse_perm _).nodup_iff.mpr hn, hn]

theorem Rep.mem {a : Nodes} {t : Int} {l : List Nat} (h : Rep a t l) : ∀ j ∈ l, 0 < j ∧ j < a.size := by
  induction h with
  | nil => simp
  | node i L R h0 hi _ _ _ _ _ _ ihL ihR =>
    intro j hj
    have hj : j ∈ L ++ i :: R := by
      split at hj
      · exact List.mem_reverse.mp hj
      · exact hj
    rcases List.mem_append.mp hj with hj | hj
    · exact ihL j hj
    · rcases List.mem_cons.mp hj with rfl | hj
      · exact ⟨h0, hi⟩
      · exact ihR j hj

theorem Rep.frame {a b : Nodes} {x l : List Nat} {t : Int} (h : Rep a t l) (hs : Same a b x) (hd : ∀ j ∈ l, j ∉ x) :
    Rep b t l := by
  induction h with
  | nil => exact .nil
  | node i L R h0 hi _ _ h3 h4 h5 h6 ihL ihR =>
    have hm : ∀ j ∈ L ++ i :: R, j ∉ x := fun j hj => hd j (by split; exacts [List.mem_reverse.mpr hj, hj])
    have e := hs.eq i (hm i (by simp))
    rw [← e] at ihL ihR h3 h4 ⊢
    refine .node i L R h0 (by rw [hs.sz]; exact hi) (ihL fun j hj => hm j (by simp [hj])) (ihR fun j hj => hm j (by simp [hj]))
      h3 (by rw [hs.total]; exact h4) (fun j hj => by rw [hs.pp, hs.pp]; exact h5 j hj) h6

/-- The empty tree. -/
structure Zero (a : Nodes) : Prop where
  sz : 0 < a.size
  z1 : a[0]!.size_ = 0
  z2 : a[0]!.sum = 0

theorem Zero.same {a b : Nodes} {l : List Nat} (h : Zero a) (hs : Same a b l) (hl : 0 ∉ l) : Zero b :=
  ⟨by rw [hs.sz]; exact h.sz, by rw [hs.eq 0 hl]; exact h.z1, by rw [hs.eq 0 hl]; exact h.z2⟩

theorem total_perm {a : Nodes} {l l' : List Nat} (h : l.Perm l') : total a l = total a l' := (h.map _).sum_eq

theorem Rep.size {a : Nodes} {t : Int} {l : List Nat} (h : Rep a t l) (hz : Zero a) : (get a t).size_ = (l.length : Int) := by
  cases h with
  | nil => exact hz.z1
  | node i L R _ _ _ _ h3 _ _ _ =>
    rw [get_eq, Int.toNat_natCast, h3]; split <;> simp; omega

theorem Rep.sum {a : Nodes} {t : Int} {l : List Nat} (h : Rep a t l) (hz : Zero a) : (get a t).sum = total a l := by
  cases h with
  | nil => exact hz.z2
  | node i L R _ _ _ _ _ h4 _ _ =>
    rw [get_eq, Int.toNat_natCast, h4]; split
    · exact total_perm (List.reverse_perm _).symm
    · rfl

theorem Rep.zero {a : Nodes} {l : List Nat} (h : Rep a 0 l) : l = [] := by
  generalize ht : (0 : Int) = t at h
  cases h with
  | nil => rfl
  | node i _ _ h0 => omega

theorem nget {a : Nodes} (i : Nat) : get a (i : Int) = a[i]! := by rw [get_eq, Int.toNat_natCast]

theorem nset {a : Nodes} {i : Nat} (h : i < a.size) (x : cp.SequenceNode) (j : Nat) :
    (set a (i : Int) x)[j]! = if j = i then x else a[j]! := by
  rw [getElemBang_set _ _ _ _ (by rwa [Int.toNat_natCast]), Int.toNat_natCast]

theorem same_set {a : Nodes} {i : Nat} (h : i < a.size) {x : cp.SequenceNode} (h1 : x.value = a[i]!.value)
    (h2 : x.priority = a[i]!.priority) : Same a (set a (i : Int) x) [i] := by
  refine ⟨by simp, fun j hj => ?_, fun j => ?_, fun j => ?_⟩
  · rw [nset h, ite_eq_right (by simpa using hj)]
  · unfold val; rw [nset h]; split
    · rename_i e; rw [e, h1]
    · rfl
  · unfold pr; rw [nset h]; split
    · rename_i e; rw [e, h2]
    · rfl

/-! ## `sequence_toggle`, `sequence_push`, `sequence_update` -/

theorem toggle_spec {a : Nodes} {t : Int} {l : List Nat} (h : Rep a t l) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.sequence_toggle a t
    ⦃⇓ r c => ⌜Rep r t l.reverse ∧ Same a r l ∧ c = t0 + 1⌝⦄ := by
  mvcgen [cp.sequence_toggle]
  case vc1.isTrue =>
    rename_i s hs hc a'
    have hc := of_decide_eq_true hc
    cases h with
    | nil => exact absurd rfl hc
    | node i L R h0 hi hL hR h3 h4 h5 h6 =>
      have hs' : Same a (set a (i : Int) { get a (i : Int) with rev := !(get a (i : Int)).rev }) [i] :=
        same_set hi (by rw [nget]) (by rw [nget])
      have hiL : i ∉ L := fun e => by
        rw [List.nodup_append] at h6; exact h6.2.2 _ e _ List.mem_cons_self rfl
      have hiR : i ∉ R := fun e => by
        rw [List.nodup_append] at h6; exact (List.nodup_cons.mp h6.2.1).1 e
      have e : (set a (i : Int) { get a (i : Int) with rev := !(get a (i : Int)).rev })[i]! =
          { a[i]! with rev := !a[i]!.rev } := by rw [nset hi, ite_eq_left rfl, nget]
      refine ⟨?_, hs'.sub ?_, by omega⟩
      · show Rep (set a (i : Int) { get a (i : Int) with rev := !(get a (i : Int)).rev }) _ _
        generalize set a (i : Int) { get a (i : Int) with rev := !(get a (i : Int)).rev } = b at *
        have hn := Rep.node (a := b) i L R h0 (by rw [hs'.sz]; exact hi)
          (by rw [e]; exact hL.frame hs' fun j hj c => hiL (by rw [List.mem_singleton] at c; exact c ▸ hj))
          (by rw [e]; exact hR.frame hs' fun j hj c => hiR (by rw [List.mem_singleton] at c; exact c ▸ hj))
          (by rw [e]; exact h3) (by rw [e, hs'.total]; exact h4) (fun j hj => by rw [hs'.pp, hs'.pp]; exact h5 j hj) h6
        rw [e] at hn
        cases hr : a[i]!.rev <;> simp only [hr] at hn ⊢ <;> simpa using hn
      · intro j hj
        rw [List.mem_singleton] at hj
        subst hj; split <;> simp
  case vc2.isFalse =>
    rename_i s hs hc
    have hc : t = 0 := by by_contra e; exact hc (decide_eq_true e)
    subst hc
    rw [h.zero]
    exact ⟨.nil, Same.refl _ _, by omega⟩

/-- The node `i` is the root of `L ++ i :: R`, without a reversal. -/
structure Nd (a : Nodes) (i : Nat) (L R : List Nat) : Prop where
  h0 : 0 < i
  hi : i < a.size
  rv : a[i]!.rev = false
  l : Rep a a[i]!.left L
  r : Rep a a[i]!.right R
  pp : ∀ j ∈ L ++ R, pr a j ≤ pr a i
  nd : (L ++ i :: R).Nodup

theorem Nd.nl {i : Nat} {L R : List Nat} (h : (L ++ i :: R).Nodup) : i ∉ L := fun e => by
  rw [List.nodup_append] at h; exact h.2.2 _ e _ List.mem_cons_self rfl

theorem Nd.nr {i : Nat} {L R : List Nat} (h : (L ++ i :: R).Nodup) : i ∉ R := fun e => by
  rw [List.nodup_append] at h; exact (List.nodup_cons.mp h.2.1).1 e

theorem Nd.lr {L R : List Nat} {i : Nat} (h : (L ++ i :: R).Nodup) : ∀ j ∈ L, j ∉ R := fun j hj e => by
  rw [List.nodup_append] at h; exact h.2.2 _ hj _ (List.mem_cons_of_mem _ e) rfl

theorem Rep.root {a : Nodes} {t : Int} {l : List Nat} (h : Rep a t l) (ht : t ≠ 0) :
    ∃ (i : Nat) (L R : List Nat), t = (i : Int) ∧ l = L ++ i :: R ∧ i < a.size ∧ 0 < i ∧ (∀ j ∈ L ++ R, pr a j ≤ pr a i) := by
  cases h with
  | nil => exact absurd rfl ht
  | node i L R h0 hi hL hR h3 h4 h5 h6 =>
    split
    · exact ⟨i, R.reverse, L.reverse, rfl, by simp, hi, h0, fun j hj => h5 j (by simpa [or_comm] using hj)⟩
    · exact ⟨i, L, R, rfl, rfl, hi, h0, h5⟩

theorem mid_inj {L R L' R' : List Nat} {i : Nat} (h : L ++ i :: R = L' ++ i :: R') (hi : i ∉ L) (hi' : i ∉ L') :
    L = L' ∧ R = R' := by
  induction L generalizing L' with
  | nil =>
    cases L' with
    | nil => exact ⟨rfl, by simpa using h⟩
    | cons x L' => simp at h; exact absurd (by simp [h.1]) hi'
  | cons x L ih =>
    cases L' with
    | nil => simp at h; exact absurd (by simp [h.1]) hi
    | cons y L' =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨e1, e2⟩ := ih h.2 (fun c => hi (List.mem_cons_of_mem _ c)) (fun c => hi' (List.mem_cons_of_mem _ c))
      exact ⟨by rw [h.1, e1], e2⟩

theorem push_spec {a : Nodes} {i : Nat} {L R : List Nat} (h : Rep a (i : Int) (L ++ i :: R)) (h0 : 0 < i) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.sequence_push a (i : Int)
    ⦃⇓ r c => ⌜Nd r i L R ∧ Same a r (L ++ i :: R) ∧ c ≤ t0 + 3⌝⦄ := by
  have hn := h.nodup
  generalize ht : (i : Int) = t at h
  generalize hl : L ++ i :: R = l at h
  cases h with
  | nil => simp at hl
  | node i' L' R' _ hi hL hR h3 h4 h5 h6 =>
    have : i' = i := by omega
    subst this
    have hnl := Nd.nl h6
    have hnr := Nd.nr h6
    have hne : ∀ {X : List Nat}, i' ∉ X → ∀ j ∈ X, j ∉ [i'] := fun hX j hj c => hX (by
      rw [List.mem_singleton] at c; exact c ▸ hj)
    have hs1 : Same a (set a (i' : Int) { get a (i' : Int) with left := (get a (i' : Int)).right }) [i'] := same_set hi (by rw [nget]) (by rw [nget])
    generalize e1 : set a (i' : Int) { get a (i' : Int) with left := (get a (i' : Int)).right } = a1 at hs1
    have hi1 : i' < a1.size := by rw [hs1.sz]; exact hi
    have v1 : a1[i']! = { a[i']! with left := a[i']!.right } := by rw [← e1, nset hi, ite_eq_left rfl, nget]
    have hs2 : Same a1 (set a1 (i' : Int) { get a1 (i' : Int) with right := (get a (i' : Int)).left }) [i'] := same_set hi1 (by rw [nget]) (by rw [nget])
    generalize e2 : set a1 (i' : Int) { get a1 (i' : Int) with right := (get a (i' : Int)).left } = a2 at hs2
    have hi2 : i' < a2.size := by rw [hs2.sz]; exact hi1
    have v2 : a2[i']! = { a[i']! with left := a[i']!.right, right := a[i']!.left } := by rw [← e2, nset hi1, ite_eq_left rfl, nget, nget, v1]
    have hs3 : Same a2 (set a2 (i' : Int) { get a2 (i' : Int) with rev := false }) [i'] := same_set hi2 (by rw [nget]) (by rw [nget])
    generalize e3 : set a2 (i' : Int) { get a2 (i' : Int) with rev := false } = a3 at hs3
    have v3 : a3[i']! = { a[i']! with left := a[i']!.right, right := a[i']!.left, rev := false } := by rw [← e3, nset hi2, ite_eq_left rfl, nget, v2]
    have hS := (hs1.trans hs2).trans hs3
    have hL3 := hL.frame hS (hne hnl)
    have hR3 := hR.frame hS (hne hnr)
    have hT := fun (b : Nodes) (hb : Rep b (get a (i' : Int)).left L') (t0 : Nat) => toggle_spec hb t0
    have hT2 := fun (b : Nodes) (hb : Rep b (get a (i' : Int)).right R') (t0 : Nat) => toggle_spec hb t0
    cases hr : a[i']!.rev
    · rw [hr] at hl
      obtain ⟨rfl, rfl⟩ := mid_inj hl (Nd.nl hn) hnl
      unfold cp.sequence_push
      simp only [nget, hr]
      mvcgen
      rename_i s hs
      exact ⟨⟨h0, hi, hr, hL, hR, h5, hn⟩, Same.refl _ _, by omega⟩
    · rw [hr] at hl
      have hl : L ++ i' :: R = R'.reverse ++ i' :: L'.reverse := by simpa using hl
      obtain ⟨rfl, rfl⟩ := mid_inj hl (Nd.nl hn) (by simpa using hnr)
      subst e3; subst e2; subst e1
      unfold cp.sequence_push
      mvcgen [hT, hT2]
      case vc2.hb =>
        rename_i s h jp hc l r b1 b2 b3 q s2 hq hl2
        exact hR3.frame hq.2.1 fun j hj c => Nd.lr h6 j c hj
      case vc3.node.true.isTrue.post.success.post.success =>
        rename_i s h jp hc l r b1 b2 b3 q s1 hq q2 s2 hq2 hl2
        obtain ⟨g1, g2, g3⟩ := hq
        obtain ⟨k1, k2, k3⟩ := hq2
        have m1 : ∀ j ∈ L', j ∈ R'.reverse ++ i' :: L'.reverse := fun j hj => by simp [hj]
        have m2 : ∀ j ∈ R', j ∈ R'.reverse ++ i' :: L'.reverse := fun j hj => by simp [hj]
        have m3 : ∀ j ∈ [i'], j ∈ R'.reverse ++ i' :: L'.reverse := fun j hj => by simp at hj; simp [hj]
        have w : Same a q2 (R'.reverse ++ i' :: L'.reverse) := ((hS.sub m3).trans (g2.sub m1)).trans (k2.sub m2)
        have v4 : q2[i']! = { a[i']! with left := a[i']!.right, right := a[i']!.left, rev := false } := by
          rw [k2.eq i' hnr, g2.eq i' hnl]; exact v3
        refine ⟨⟨h0, by rw [w.sz]; exact hi, by rw [v4], by rw [v4]; exact k1, ?_, fun j hj => ?_, hn⟩, ?_, by omega⟩
        · rw [v4]; exact g1.frame k2 fun j hj => Nd.lr h6 j (by simpa using hj)
        · rw [w.pp, w.pp]; exact h5 j (by simpa [or_comm] using hj)
        · simpa using w

theorem update_spec {a : Nodes} {i : Nat} {L R : List Nat} (hz : Zero a) (h : Nd a i L R) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.sequence_update a (i : Int)
    ⦃⇓ r c => ⌜Rep r (i : Int) (L ++ i :: R) ∧ Same a r [i] ∧ c = t0 + 1⌝⦄ := by
  have hL := h.l.size hz
  have hR := h.r.size hz
  have sL := h.l.sum hz
  have sR := h.r.sum hz
  have hi := h.hi
  have hnl := Nd.nl h.nd
  have hnr := Nd.nr h.nd
  have hlL := h.l
  have hrR := h.r
  mvcgen [cp.sequence_update]
  rename_i s hs l r a1 a2
  have hs1 : Same a a1 [i] := same_set hi (by rw [nget]) (by rw [nget])
  have hi1 : i < a1.size := by rw [hs1.sz]; exact hi
  have v1 : a1[i]! = { a[i]! with size_ := ((L ++ i :: R).length : Int) } := by
    show (set a (i : Int) _)[i]! = _
    rw [nset hi, ite_eq_left rfl, nget]
    have e : (get a l).size_ + 1 + (get a r).size_ = ((L ++ i :: R).length : Int) := by
      show (get a (get a (i : Int)).left).size_ + 1 + (get a (get a (i : Int)).right).size_ = _
      rw [nget, hL, hR]; simp; omega
    rw [e]
  have hs2 : Same a1 a2 [i] := same_set hi1 (by rw [nget]) (by rw [nget])
  have hS := hs1.trans hs2
  have hne : ∀ {X : List Nat}, i ∉ X → ∀ j ∈ X, j ∉ [i] := fun hX j hj c => hX (by
    rw [List.mem_singleton] at c; exact c ▸ hj)
  have z1 : Zero a1 := hz.same hs1 (by have := h.h0; simp; omega)
  have tL := (hlL.frame hs1 (hne hnl)).sum z1
  have tR := (hrR.frame hs1 (hne hnr)).sum z1
  have v2 : a2[i]! = { a[i]! with size_ := ((L ++ i :: R).length : Int), sum := total a (L ++ i :: R) } := by
    show (set a1 (i : Int) _)[i]! = _
    rw [nset hi1, ite_eq_left rfl, nget]
    have e : (get a1 l).sum + a1[i]!.value + (get a1 r).sum = total a (L ++ i :: R) := by
      show (get a1 (get a (i : Int)).left).sum + a1[i]!.value + (get a1 (get a (i : Int)).right).sum = _
      rw [nget, tL, tR, hs1.total, hs1.total]
      have : a1[i]!.value = val a i := hs1.vl i
      rw [this]
      unfold total
      simp; ring
    rw [e, v1]
  have hn := Rep.node (a := a2) i L R h.h0 (by rw [hS.sz]; exact hi) (by rw [v2]; exact hlL.frame hS (hne hnl))
    (by rw [v2]; exact hrR.frame hS (hne hnr)) (by rw [v2]) (by rw [v2, hS.total])
    (fun j hj => by rw [hS.pp, hS.pp]; exact h.pp j hj) h.nd
  have hr : a2[i]!.rev = false := by rw [v2]; exact h.rv
  rw [hr] at hn
  exact ⟨hn, hS, by omega⟩

theorem Nd.setR {a a' : Nodes} {i : Nat} {L R R' X : List Nat} {x : Int} (h : Nd a i L R) (hs : Same a a' X) (hX : i ∉ X)
    (hL : ∀ j ∈ L, j ∉ X) (hx : Rep a' x R') (hp : ∀ j ∈ R', pr a j ≤ pr a i) (hn : (L ++ i :: R').Nodup) :
    Nd (set a' (i : Int) { get a' (i : Int) with right := x }) i L R' ∧
      Same a' (set a' (i : Int) { get a' (i : Int) with right := x }) [i] := by
  have hi : i < a'.size := by rw [hs.sz]; exact h.hi
  have hS : Same a' (set a' (i : Int) { get a' (i : Int) with right := x }) [i] := same_set hi (by rw [nget]) (by rw [nget])
  have v : (set a' (i : Int) { get a' (i : Int) with right := x })[i]! = { a[i]! with right := x } := by
    rw [nset hi, ite_eq_left rfl, nget, hs.eq i hX]
  generalize set a' (i : Int) { get a' (i : Int) with right := x } = b at *
  have hne : ∀ {Y : List Nat}, i ∉ Y → ∀ j ∈ Y, j ∉ [i] := fun hY j hj c => hY (by
    rw [List.mem_singleton] at c; exact c ▸ hj)
  refine ⟨⟨h.h0, by rw [hS.sz]; exact hi, by rw [v]; exact h.rv, ?_, ?_, fun j hj => ?_, hn⟩, hS⟩
  · rw [v]; exact (h.l.frame hs hL).frame hS (hne (Nd.nl hn))
  · rw [v]; exact hx.frame hS (hne (Nd.nr hn))
  · rw [hS.pp, hS.pp, hs.pp, hs.pp]
    rcases List.mem_append.mp hj with hj | hj
    · exact h.pp j (List.mem_append_left _ hj)
    · exact hp j hj

theorem Nd.setL {a a' : Nodes} {i : Nat} {L R L' X : List Nat} {x : Int} (h : Nd a i L R) (hs : Same a a' X) (hX : i ∉ X)
    (hR : ∀ j ∈ R, j ∉ X) (hx : Rep a' x L') (hp : ∀ j ∈ L', pr a j ≤ pr a i) (hn : (L' ++ i :: R).Nodup) :
    Nd (set a' (i : Int) { get a' (i : Int) with left := x }) i L' R ∧
      Same a' (set a' (i : Int) { get a' (i : Int) with left := x }) [i] := by
  have hi : i < a'.size := by rw [hs.sz]; exact h.hi
  have hS : Same a' (set a' (i : Int) { get a' (i : Int) with left := x }) [i] := same_set hi (by rw [nget]) (by rw [nget])
  have v : (set a' (i : Int) { get a' (i : Int) with left := x })[i]! = { a[i]! with left := x } := by
    rw [nset hi, ite_eq_left rfl, nget, hs.eq i hX]
  generalize set a' (i : Int) { get a' (i : Int) with left := x } = b at *
  have hne : ∀ {Y : List Nat}, i ∉ Y → ∀ j ∈ Y, j ∉ [i] := fun hY j hj c => hY (by
    rw [List.mem_singleton] at c; exact c ▸ hj)
  refine ⟨⟨h.h0, by rw [hS.sz]; exact hi, by rw [v]; exact h.rv, ?_, ?_, fun j hj => ?_, hn⟩, hS⟩
  · rw [v]; exact hx.frame hS (hne (Nd.nl hn))
  · rw [v]; exact (h.r.frame hs hR).frame hS (hne (Nd.nr hn))
  · rw [hS.pp, hS.pp, hs.pp, hs.pp]
    rcases List.mem_append.mp hj with hj | hj
    · exact hp j hj
    · exact h.pp j (List.mem_append_right _ hj)

theorem Rep.zero_nm {a : Nodes} {t : Int} {l : List Nat} (h : Rep a t l) : 0 ∉ l := fun c => by
  have := (h.mem 0 c).1; omega

theorem rc_max (a : Nodes) (X Y : List Nat) (i : Nat) (h : ∀ j ∈ X, pr a j ≤ pr a i) :
    rc a X + 1 ≤ rc a (X ++ i :: Y) := by
  unfold rc
  rw [List.map_append, List.map_cons]
  refine recs_max _ _ _ (fun x hx => ?_) 0 (Nat.zero_le _)
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
  exact h j hj

/-! ## `sequence_split`, `sequence_merge` -/

theorem split_rec_spec : ∀ (fuel : Nat) (a : Nodes) (t : Int) (l : List Nat) (k : Nat), Zero a → Rep a t l →
    k ≤ l.length → l.length < fuel → ∀ (t0 : Nat),
    ⦃fun c => ⌜c = t0⌝⦄ cp.sequence_split_rec fuel a t (k : Int)
    ⦃⇓ r c => ⌜Rep r.2 r.1.1 (l.take k) ∧ Rep r.2 r.1.2 (l.drop k) ∧ Same a r.2 l ∧
      c ≤ t0 + 1 + 5 * (rc a (l.take k).reverse + rc a (l.drop k))⌝⦄ := by
  intro fuel
  induction fuel with
  | zero => intro a t l k _ _ _ h; omega
  | succ fuel ih =>
    intro a t l k hz hR hk hf t0
    by_cases ht : t = 0
    · subst ht
      rw [hR.zero] at hk ⊢
      simp only [cp.sequence_split_rec]
      mvcgen
      simp only [List.take_nil, List.drop_nil]
      refine ⟨.nil, .nil, Same.refl _ _, ?_⟩
      omega
    · obtain ⟨i, L, R, rfl, rfl, hi, h0, hp⟩ := hR.root ht
      have hn := hR.nodup
      have hP := push_spec hR h0
      have hnl := Nd.nl hn
      have hnr := Nd.nr hn
      have hlr := Nd.lr hn
      have z0 := hR.zero_nm
      have hZ : ∀ {b : Nodes}, Same a b (L ++ i :: R) → Zero b := fun h => hz.same h z0
      have mL : ∀ j ∈ L, j ∈ L ++ i :: R := fun j hj => by simp [hj]
      have mR : ∀ j ∈ R, j ∈ L ++ i :: R := fun j hj => by simp [hj]
      have mi : ∀ j ∈ [i], j ∈ L ++ i :: R := fun j hj => by simp at hj; simp [hj]
      simp only [List.length_append, List.length_cons] at hk hf
      have hlen : ∀ {b : Nodes}, Nd b i L R ∧ Same a b (L ++ i :: R) → (get b (get b (i : Int)).left).size_ = (L.length : Int) :=
        fun hb => by rw [nget]; exact hb.1.l.size (hZ hb.2)
      generalize e : cp.sequence_split_rec fuel = g at ih
      by_cases hc : k ≤ L.length
      · have hI := fun (b : Nodes) (hb : Nd b i L R ∧ Same a b (L ++ i :: R)) =>
          ih b (get b (i : Int)).left L k (hZ hb.2) (by rw [nget]; exact hb.1.l) hc (by omega)
        have hU := fun (b : Nodes) (hb : Nd b i (L.drop k) R ∧ Same a b (L ++ i :: R)) => update_spec (hZ hb.2) hb.1
        have hdn : (L.drop k ++ i :: R).Nodup := hn.sublist ((List.drop_sublist k L).append (List.Sublist.refl _))
        have key := fun {b b' : Nodes} {x : Int} (h1 : Nd b i L R) (h2 : Same b b' L) (h3 : Rep b' x (L.drop k)) =>
          h1.setL h2 hnl (fun j hj c => hlr j c hj) h3
            (fun j hj => h1.pp j (List.mem_append_left _ (List.mem_of_mem_drop hj))) hdn
        simp only [cp.sequence_split_rec, e]
        mvcgen [hP, hI, hU]
        case vc1.pos.isTrue =>
          rename_i s hs h
          exact absurd (of_decide_eq_true h) ht
        case vc2.hb =>
          rename_i s hs h b1 hc' s1 h1
          exact ⟨h1.1, h1.2.1⟩
        case vc3.hb =>
          rename_i s hs h b1 hc' s1 h1 q s2 h2
          obtain ⟨k1, k2⟩ := key h1.1 h2.2.2.1 h2.2.1
          exact ⟨k1, (h1.2.1.trans (h2.2.2.1.sub mL)).trans (k2.sub mi)⟩
        case vc4.pos.isFalse.post.success.isTrue.post.success.post.success =>
          rename_i s hs h b1 hc' s1 h1 q s2 h2 q2 s3 h3
          obtain ⟨k1, k2⟩ := key h1.1 h2.2.2.1 h2.2.1
          obtain ⟨u1, u2, u3⟩ := h3
          obtain ⟨w1, w2, w3⟩ := h1
          obtain ⟨y1, y2, y3, y4⟩ := h2
          rw [List.take_append_of_le_length hc, List.drop_append_of_le_length hc]
          refine ⟨y1.frame (k2.trans u2) fun j hj c => ?_, u1, ((w2.trans (y3.sub mL)).trans (k2.sub mi)).trans (u2.sub mi), ?_⟩
          · rw [List.mem_singleton] at c
            subst c; exact hnl (List.mem_of_mem_take hj)
          · rw [w2.rc, w2.rc] at y4
            have := rc_max a (L.drop k) R i (fun j hj => hp j (List.mem_append_left _ (List.mem_of_mem_drop hj)))
            omega
        case vc5.pos.isFalse.post.success.isFalse =>
          rename_i s hs h b1 hc' s1 h1
          refine absurd (decide_eq_true ?_) hc'
          rw [hlen (b := b1) h1.1 h1.2.1]; omega
      · obtain ⟨m, rfl⟩ : ∃ m, k = L.length + (m + 1) := ⟨k - L.length - 1, by omega⟩
        have hI := fun (b : Nodes) (z : Int) (hb : Nd b i L R ∧ Same a b (L ++ i :: R)) (hzm : z = (m : Int)) (t0 : Nat) =>
          (hzm ▸ ih b (get b (i : Int)).right R m (hZ hb.2) (by rw [nget]; exact hb.1.r) (by omega) (by omega) t0 :
            ⦃fun c => ⌜c = t0⌝⦄ g b (get b (i : Int)).right z
            ⦃⇓ r c => ⌜Rep r.2 r.1.1 (R.take m) ∧ Rep r.2 r.1.2 (R.drop m) ∧ Same b r.2 R ∧
              c ≤ t0 + 1 + 5 * (rc b (R.take m).reverse + rc b (R.drop m))⌝⦄)
        have hU := fun (b : Nodes) (hb : Nd b i L (R.take m) ∧ Same a b (L ++ i :: R)) => update_spec (hZ hb.2) hb.1
        have hdn : (L ++ i :: R.take m).Nodup := hn.sublist ((List.Sublist.refl _).append ((List.take_sublist m R).cons_cons i))
        have key := fun {b b' : Nodes} {x : Int} (h1 : Nd b i L R) (h2 : Same b b' R) (h3 : Rep b' x (R.take m)) =>
          h1.setR h2 hnr hlr h3
            (fun j hj => h1.pp j (List.mem_append_right _ (List.mem_of_mem_take hj))) hdn
        simp only [cp.sequence_split_rec, e]
        mvcgen [hP, hI, hU]
        case vc1.neg.isTrue =>
          rename_i s hs h
          exact absurd (of_decide_eq_true h) ht
        case vc2.neg.isFalse.post.success.isTrue =>
          rename_i s hs h b1 hc' s1 h1
          have hc' := of_decide_eq_true hc'
          rw [hlen (b := b1) h1.1 h1.2.1] at hc'; omega
        case vc3.hb =>
          rename_i s hs h b1 hc' s1 h1
          exact ⟨h1.1, h1.2.1⟩
        case vc4.hzm =>
          rename_i s hs h b1 hc' s1 h1
          rw [hlen (b := b1) h1.1 h1.2.1]; push_cast; omega
        case vc5.hb =>
          rename_i s hs h b1 hc' s1 h1 q s2 h2
          obtain ⟨k1, k2⟩ := key h1.1 h2.2.2.1 h2.1
          exact ⟨k1, (h1.2.1.trans (h2.2.2.1.sub mR)).trans (k2.sub mi)⟩
        case vc6.neg.isFalse.post.success.isFalse.post.success.post.success =>
          rename_i s hs h b1 hc' s1 h1 q s2 h2 q2 s3 h3
          obtain ⟨k1, k2⟩ := key h1.1 h2.2.2.1 h2.1
          obtain ⟨u1, u2, u3⟩ := h3
          obtain ⟨w1, w2, w3⟩ := h1
          obtain ⟨y1, y2, y3, y4⟩ := h2
          have e1 : (L ++ i :: R).take (L.length + (m + 1)) = L ++ i :: R.take m := by
            rw [List.take_length_add_append, List.take_succ_cons]
          have e2 : (L ++ i :: R).drop (L.length + (m + 1)) = R.drop m := by
            rw [List.drop_length_add_append, List.drop_succ_cons]
          rw [e1, e2]
          refine ⟨u1, y2.frame (k2.trans u2) fun j hj c => ?_, ((w2.trans (y3.sub mR)).trans (k2.sub mi)).trans (u2.sub mi), ?_⟩
          · rw [List.mem_singleton] at c
            subst c; exact hnr (List.mem_of_mem_drop hj)
          · rw [w2.rc, w2.rc] at y4
            have := rc_max a (R.take m).reverse L.reverse i (fun j hj => hp j (List.mem_append_right _ (List.mem_of_mem_take (List.mem_reverse.mp hj))))
            rw [show (L ++ i :: R.take m).reverse = (R.take m).reverse ++ i :: L.reverse by simp]
            omega

theorem merge_rec_spec : ∀ (fuel : Nat) (a : Nodes) (l r : Int) (A B : List Nat), Zero a → Rep a l A → Rep a r B →
    (A ++ B).Nodup → A.length + B.length < fuel → ∀ (t0 : Nat),
    ⦃fun c => ⌜c = t0⌝⦄ cp.sequence_merge_rec fuel a l r
    ⦃⇓ r c => ⌜Rep r.2 r.1 (A ++ B) ∧ Same a r.2 (A ++ B) ∧ c ≤ t0 + 1 + 5 * (rc a A.reverse + rc a B)⌝⦄ := by
  intro fuel
  induction fuel with
  | zero => intro a l r A B _ _ _ _ h; omega
  | succ fuel ih =>
    intro a l r A B hz hA hB hn hf t0
    by_cases hl0 : l = 0
    · subst hl0
      rw [hA.zero]
      simp only [cp.sequence_merge_rec]
      mvcgen
      refine ⟨hB, Same.refl _ _, ?_⟩
      omega
    by_cases hr0 : r = 0
    · subst hr0
      rw [hB.zero]
      simp only [cp.sequence_merge_rec, decide_eq_true_eq, hl0, List.append_nil]
      mvcgen
      refine ⟨hA, Same.refl _ _, ?_⟩
      omega
    obtain ⟨i, A1, A2, rfl, rfl, hi, hi0, hpi⟩ := hA.root hl0
    obtain ⟨j, B1, B2, rfl, rfl, hj, hj0, hpj⟩ := hB.root hr0
    have zA := hA.zero_nm
    have zB := hB.zero_nm
    have hd : ∀ x ∈ A1 ++ i :: A2, x ∉ B1 ++ j :: B2 := fun x hx c => (List.nodup_append.mp hn).2.2 x hx x c rfl
    have z0 : 0 ∉ A1 ++ i :: A2 ++ (B1 ++ j :: B2) := fun c => (List.mem_append.mp c).elim zA zB
    generalize e : cp.sequence_merge_rec fuel = g at ih
    simp only [List.length_append, List.length_cons] at hf
    by_cases hc : (get a (i : Int)).priority > (get a (j : Int)).priority
    · have hP := push_spec hA hi0
      have hprio : pr a j < pr a i := by rw [nget, nget] at hc; exact UInt64.lt_iff_toNat_lt.mp hc
      have hXn : i ∉ A2 ++ (B1 ++ j :: B2) := by
        intro c
        rcases List.mem_append.mp c with c | c
        · exact Nd.nr hA.nodup c
        · exact hd i (by simp) c
      have hXd : ∀ x ∈ A1, x ∉ A2 ++ (B1 ++ j :: B2) := by
        intro x hx c
        rcases List.mem_append.mp c with c | c
        · exact Nd.lr hA.nodup x hx c
        · exact hd x (by simp [hx]) c
      have hXX : ∀ x ∈ A2 ++ (B1 ++ j :: B2), x ∈ A1 ++ i :: A2 ++ (B1 ++ j :: B2) := fun x hx => by
        simp only [List.mem_append, List.mem_cons] at hx ⊢; tauto
      have hO : ∀ x ∈ A1 ++ i :: A2, x ∈ A1 ++ i :: A2 ++ (B1 ++ j :: B2) := fun x hx => by
        simp only [List.mem_append, List.mem_cons] at hx ⊢; tauto
      have hI1 : ∀ x ∈ [i], x ∈ A1 ++ i :: A2 ++ (B1 ++ j :: B2) := fun x hx => by
        rw [List.mem_singleton] at hx; subst hx; simp
      have eq : A1 ++ i :: (A2 ++ (B1 ++ j :: B2)) = A1 ++ i :: A2 ++ (B1 ++ j :: B2) := by simp
      have hpr : ∀ x ∈ A2 ++ (B1 ++ j :: B2), pr a x ≤ pr a i := fun x hx => by
        have hA' : ∀ x ∈ A1 ++ i :: A2, pr a x ≤ pr a i := fun x hx => by
          rcases List.mem_append.mp hx with c | c
          · exact hpi x (List.mem_append_left _ c)
          · rcases List.mem_cons.mp c with rfl | c
            · exact le_refl _
            · exact hpi x (List.mem_append_right _ c)
        have hB' : ∀ x ∈ B1 ++ j :: B2, pr a x ≤ pr a j := fun x hx => by
          rcases List.mem_append.mp hx with c | c
          · exact hpj x (List.mem_append_left _ c)
          · rcases List.mem_cons.mp c with rfl | c
            · exact le_refl _
            · exact hpj x (List.mem_append_right _ c)
        rcases List.mem_append.mp hx with c | c
        · exact hpi x (List.mem_append_right _ c)
        · exact (hB' x c).trans (Nat.le_of_lt hprio)
      have key := fun {b b' : Nodes} {x : Int} (h1 : Nd b i A1 A2) (hs : Same a b (A1 ++ i :: A2)) (h2 : Same b b' (A2 ++ (B1 ++ j :: B2))) (h3 : Rep b' x (A2 ++ (B1 ++ j :: B2))) =>
        h1.setR h2 hXn hXd h3 (fun x hx => by rw [hs.pp, hs.pp]; exact hpr x hx) (by rw [eq]; exact hn)
      simp only [cp.sequence_merge_rec, e]
      have hI := fun (b : Nodes) (hb : Nd b i A1 A2 ∧ Same a b (A1 ++ i :: A2)) =>
        ih b (get b (i : Int)).right (j : Int) A2 (B1 ++ j :: B2) (hz.same hb.2 zA) (by rw [nget]; exact hb.1.r)
          (hB.frame hb.2 fun x hx c => hd x c hx)
          (hn.sublist (by simpa using ((List.sublist_cons_self i A2).append (List.Sublist.refl (B1 ++ j :: B2))).trans (List.sublist_append_right A1 _)))
          (by simp; omega)
      have hU := fun (b : Nodes) (hb : Nd b i A1 (A2 ++ (B1 ++ j :: B2)) ∧ Zero b) => update_spec hb.2 hb.1
      mvcgen [hP, hI, hU]
      case vc1.pos.isTrue =>
        rename_i s hs h
        exact absurd (of_decide_eq_true h) hl0
      case vc2.pos.isFalse.isTrue =>
        rename_i s hs h h'
        exact absurd (of_decide_eq_true h') hr0
      case vc3.hb =>
        rename_i s hs h h' hc' b1 s1 h1
        exact ⟨h1.1, h1.2.1⟩
      case vc4.hb =>
        rename_i s hs h h' hc' b1 s1 h1 q s2 h2
        obtain ⟨k1, k2⟩ := key h1.1 h1.2.1 h2.2.1 h2.1
        exact ⟨k1, hz.same (((h1.2.1.sub hO).trans (h2.2.1.sub hXX)).trans (k2.sub hI1)) z0⟩
      case vc5.pos.isFalse.isFalse.isTrue.post.success.post.success.post.success =>
        rename_i s hs h h' hc' b1 s1 h1 q s2 h2 q2 s3 h3
        obtain ⟨k1, k2⟩ := key h1.1 h1.2.1 h2.2.1 h2.1
        obtain ⟨u1, u2, u3⟩ := h3
        obtain ⟨w1, w2, w3⟩ := h1
        obtain ⟨y1, y2, y3⟩ := h2
        rw [eq] at u1
        refine ⟨u1, (((w2.sub hO).trans (y2.sub hXX)).trans (k2.sub hI1)).trans (u2.sub hI1), ?_⟩
        · rw [w2.rc, w2.rc] at y3
          have := rc_max a A2.reverse A1.reverse i (fun x hx => hpi x (List.mem_append_right _ (List.mem_reverse.mp hx)))
          rw [show (A1 ++ i :: A2).reverse = A2.reverse ++ i :: A1.reverse by simp]
          omega
      case vc6.pos.isFalse.isFalse.isFalse =>
        rename_i s hs h h' hc'
        exact absurd (decide_eq_true hc) hc'
    · have hP := push_spec hB hj0
      have hprio : pr a i ≤ pr a j := by rw [nget, nget] at hc; exact Nat.le_of_not_lt fun h => hc (UInt64.lt_iff_toNat_lt.mpr h)
      have hXn : j ∉ (A1 ++ i :: A2) ++ B1 := by
        intro c
        rcases List.mem_append.mp c with c | c
        · exact hd j c (by simp)
        · exact Nd.nl hB.nodup c
      have hXd : ∀ x ∈ B2, x ∉ (A1 ++ i :: A2) ++ B1 := by
        intro x hx c
        rcases List.mem_append.mp c with c | c
        · exact hd x c (by simp [hx])
        · exact Nd.lr hB.nodup x c hx
      have hXX : ∀ x ∈ (A1 ++ i :: A2) ++ B1, x ∈ A1 ++ i :: A2 ++ (B1 ++ j :: B2) := fun x hx => by
        simp only [List.mem_append, List.mem_cons] at hx ⊢; tauto
      have hO : ∀ x ∈ B1 ++ j :: B2, x ∈ A1 ++ i :: A2 ++ (B1 ++ j :: B2) := fun x hx => by
        simp only [List.mem_append, List.mem_cons] at hx ⊢; tauto
      have hI1 : ∀ x ∈ [j], x ∈ A1 ++ i :: A2 ++ (B1 ++ j :: B2) := fun x hx => by
        rw [List.mem_singleton] at hx; subst hx; simp
      have eq : (A1 ++ i :: A2) ++ B1 ++ j :: B2 = A1 ++ i :: A2 ++ (B1 ++ j :: B2) := by simp
      have hpr : ∀ x ∈ (A1 ++ i :: A2) ++ B1, pr a x ≤ pr a j := fun x hx => by
        have hA' : ∀ x ∈ A1 ++ i :: A2, pr a x ≤ pr a i := fun x hx => by
          rcases List.mem_append.mp hx with c | c
          · exact hpi x (List.mem_append_left _ c)
          · rcases List.mem_cons.mp c with rfl | c
            · exact le_refl _
            · exact hpi x (List.mem_append_right _ c)
        have hB' : ∀ x ∈ B1 ++ j :: B2, pr a x ≤ pr a j := fun x hx => by
          rcases List.mem_append.mp hx with c | c
          · exact hpj x (List.mem_append_left _ c)
          · rcases List.mem_cons.mp c with rfl | c
            · exact le_refl _
            · exact hpj x (List.mem_append_right _ c)
        rcases List.mem_append.mp hx with c | c
        · exact (hA' x c).trans hprio
        · exact hpj x (List.mem_append_left _ c)
      have key := fun {b b' : Nodes} {x : Int} (h1 : Nd b j B1 B2) (hs : Same a b (B1 ++ j :: B2)) (h2 : Same b b' ((A1 ++ i :: A2) ++ B1)) (h3 : Rep b' x ((A1 ++ i :: A2) ++ B1)) =>
        h1.setL h2 hXn hXd h3 (fun x hx => by rw [hs.pp, hs.pp]; exact hpr x hx) (by rw [eq]; exact hn)
      simp only [cp.sequence_merge_rec, e]
      have hI := fun (b : Nodes) (hb : Nd b j B1 B2 ∧ Same a b (B1 ++ j :: B2)) =>
        ih b (i : Int) (get b (j : Int)).left (A1 ++ i :: A2) B1 (hz.same hb.2 zB)
          (hA.frame hb.2 fun x hx c => hd x hx c) (by rw [nget]; exact hb.1.l)
          (hn.sublist ((List.Sublist.refl _).append (List.sublist_append_left B1 _)))
          (by simp; omega)
      have hU := fun (b : Nodes) (hb : Nd b j ((A1 ++ i :: A2) ++ B1) B2 ∧ Zero b) => update_spec hb.2 hb.1
      mvcgen [hP, hI, hU]
      case vc1.neg.isTrue =>
        rename_i s hs h
        exact absurd (of_decide_eq_true h) hl0
      case vc2.neg.isFalse.isTrue =>
        rename_i s hs h h'
        exact absurd (of_decide_eq_true h') hr0
      case vc3.neg.isFalse.isFalse.isTrue =>
        rename_i s hs h h' hc'
        exact absurd (of_decide_eq_true hc') hc
      case vc4.hb =>
        rename_i s hs h h' hc' b1 s1 h1
        exact ⟨h1.1, h1.2.1⟩
      case vc5.hb =>
        rename_i s hs h h' hc' b1 s1 h1 q s2 h2
        obtain ⟨k1, k2⟩ := key h1.1 h1.2.1 h2.2.1 h2.1
        exact ⟨k1, hz.same (((h1.2.1.sub hO).trans (h2.2.1.sub hXX)).trans (k2.sub hI1)) z0⟩
      case vc6.neg.isFalse.isFalse.isFalse.post.success.post.success.post.success =>
        rename_i s hs h h' hc' b1 s1 h1 q s2 h2 q2 s3 h3
        obtain ⟨k1, k2⟩ := key h1.1 h1.2.1 h2.2.1 h2.1
        obtain ⟨u1, u2, u3⟩ := h3
        obtain ⟨w1, w2, w3⟩ := h1
        obtain ⟨y1, y2, y3⟩ := h2
        rw [eq] at u1
        refine ⟨u1, (((w2.sub hO).trans (y2.sub hXX)).trans (k2.sub hI1)).trans (u2.sub hI1), ?_⟩
        · rw [w2.rc, w2.rc] at y3
          have := rc_max a B1 B2 j (fun x hx => hpj x (List.mem_append_left _ hx))
          omega

/-! ## The operations -/

theorem rc_append (a : Nodes) (X Y : List Nat) : rc a (X ++ Y) ≤ rc a X + rc a Y := by
  unfold rc; rw [List.map_append]; exact recs_append _ _ 0

theorem rc_cons (a : Nodes) (x : Nat) (X : List Nat) : rc a (x :: X) ≤ 1 + rc a X := by
  unfold rc; rw [List.map_cons]; exact recs_cons _ _

theorem rc_one (a : Nodes) (x : Nat) : rc a [x] ≤ 1 := rc_cons a x []

theorem work_rc (a : Nodes) (A M B : List Nat) : work (pr a) A M B = rc a A.reverse + rc a M + rc a M.reverse + rc a B := rfl

theorem Rep.len {a : Nodes} {t : Int} {l : List Nat} (h : Rep a t l) : l.length ≤ a.size := by
  rw [← List.toFinset_card_of_nodup h.nodup]
  refine (Finset.card_le_card (t := Finset.range a.size) fun x hx => ?_).trans (by simp)
  exact Finset.mem_range.mpr (h.mem x (List.mem_toFinset.mp hx)).2

theorem split_spec {a : Nodes} {t k : Int} (A B : List Nat) (hz : Zero a) (hs : a.size < 2 ^ 31) (h : Rep a t (A ++ B))
    (hk : k = (A.length : Int)) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.sequence_split a t k
    ⦃⇓ r c => ⌜Rep r.2 r.1.1 A ∧ Rep r.2 r.1.2 B ∧ Same a r.2 (A ++ B) ∧ c ≤ t0 + 1 + 5 * (rc a A.reverse + rc a B)⌝⦄ := by
  subst hk
  have hl := h.len
  have := split_rec_spec fuel a t (A ++ B) A.length hz h (by simp) (by show _ < 2 ^ 64; omega) t0
  simp only [List.take_left', List.drop_left'] at this
  exact this

theorem merge_spec {a : Nodes} {l r : Int} (A B : List Nat) (hz : Zero a) (hs : a.size < 2 ^ 31) (hA : Rep a l A)
    (hB : Rep a r B) (hn : (A ++ B).Nodup) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.sequence_merge a l r
    ⦃⇓ r c => ⌜Rep r.2 r.1 (A ++ B) ∧ Same a r.2 (A ++ B) ∧ c ≤ t0 + 1 + 5 * (rc a A.reverse + rc a B)⌝⦄ :=
  merge_rec_spec fuel a l r A B hz hA hB hn (by
    have := hA.len; have := hB.len
    show _ < 2 ^ 64; omega) t0

/-- `s` is the sequence of the nodes `l`. -/
structure St (s : cp.SequenceTreap) (l : List Nat) : Prop where
  z : Zero s.a_
  r : Rep s.a_ s.root_ l
  b : s.a_.size < 2 ^ 31

/-- The elements. -/
def seq (s : cp.SequenceTreap) (l : List Nat) : List Int := l.map (val s.a_)

/-- `b` is `a` with a new node. -/
structure Ext (a b : Nodes) : Prop where
  sz : b.size = a.size + 1
  eq : ∀ j < a.size, b[j]! = a[j]!

theorem Ext.rep {a b : Nodes} {t : Int} {l : List Nat} (h : Ext a b) (hr : Rep a t l) : Rep b t l := by
  induction hr with
  | nil => exact .nil
  | node i L R h0 hi hL hR h3 h4 h5 h6 ihL ihR =>
    have e := h.eq i hi
    have hm : ∀ j ∈ L ++ i :: R, b[j]! = a[j]! := fun j hj => by
      rcases List.mem_append.mp hj with c | c
      · exact h.eq j (hL.mem j c).2
      · rcases List.mem_cons.mp c with rfl | c
        · exact e
        · exact h.eq j (hR.mem j c).2
    have ht : total b (L ++ i :: R) = total a (L ++ i :: R) := by
      unfold total; rw [List.map_congr_left fun j hj => by unfold val; rw [hm j hj]]; rfl
    rw [← e] at ihL ihR h3 h4 ⊢
    refine .node i L R h0 (by rw [h.sz]; omega) ihL ihR h3 (by rw [ht]; exact h4) (fun j hj => ?_) h6
    have := h5 j hj
    unfold pr at this ⊢
    rw [hm j (by simp only [List.mem_append, List.mem_cons] at hj ⊢; tauto), e]
    exact this

theorem Ext.zero {a b : Nodes} (h : Ext a b) (hz : Zero a) : Zero b :=
  ⟨by rw [h.sz]; omega, by rw [h.eq 0 hz.sz]; exact hz.z1, by rw [h.eq 0 hz.sz]; exact hz.z2⟩

theorem Ext.rc {a b : Nodes} (h : Ext a b) (l : List Nat) (hl : ∀ j ∈ l, j < a.size) : rc b l = rc a l := by
  unfold SequenceTreap.rc; rw [List.map_congr_left fun j hj => by unfold pr; rw [h.eq j (hl j hj)]]; rfl

theorem Ext.vals {a b : Nodes} (h : Ext a b) (l : List Nat) (hl : ∀ j ∈ l, j < a.size) : l.map (val b) = l.map (val a) :=
  List.map_congr_left fun j hj => by unfold val; rw [h.eq j (hl j hj)]

theorem make_spec (a : Nodes) (rt : Int) (st : UInt64) (x : Int) (hz : 0 < a.size) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.SequenceTreap.make ⟨a, rt, st⟩ x
    ⦃⇓ r c => ⌜r.1 = (a.size : Int) ∧ r.2.root_ = rt ∧ Ext a r.2.a_ ∧ Rep r.2.a_ (a.size : Int) [a.size] ∧
      val r.2.a_ a.size = x ∧ c = t0 + 3⌝⦄ := by
  have key : ∀ p : UInt64, Ext a (a.push ⟨0, 0, 1, false, x, x, p⟩) ∧ Rep (a.push ⟨0, 0, 1, false, x, x, p⟩) (a.size : Int) [a.size] ∧
      val (a.push ⟨0, 0, 1, false, x, x, p⟩) a.size = x := fun p => by
    have e : (a.push ⟨0, 0, 1, false, x, x, p⟩)[a.size]! = ⟨0, 0, 1, false, x, x, p⟩ := by simp
    have hv : val (a.push ⟨0, 0, 1, false, x, x, p⟩) a.size = x := by unfold val; rw [e]
    refine ⟨⟨by simp, fun j hj => ?_⟩, ?_, hv⟩
    · rw [getElem!_pos _ j (by simp; omega), getElem!_pos a j hj, Array.getElem_push_lt]
    · have := Rep.node (a := a.push ⟨0, 0, 1, false, x, x, p⟩) a.size [] [] hz (by simp) (by rw [e]; exact .nil)
        (by rw [e]; exact .nil) (by rw [e]; rfl) (by rw [e]; unfold total; simp [hv]) (by simp) (by simp)
      rw [e] at this; simpa using this
  mvcgen [cp.SequenceTreap.make, cp.SequenceNode.init]
  exact ⟨rfl, trivial, (key _).1, (key _).2.1, (key _).2.2, by omega⟩

/-- The specifications in sequence. -/
theorem chain {α β : Type} {x : M α} {f : α → M β} {t0 : Nat} {P : α → Nat → Prop} {Q : β → Nat → Prop}
    (hx : ⦃fun c => ⌜c = t0⌝⦄ x ⦃⇓ r c => ⌜P r c⌝⦄)
    (hf : ∀ r c, P r c → ⦃fun d => ⌜d = c⌝⦄ f r ⦃⇓ r c => ⌜Q r c⌝⦄) :
    ⦃fun c => ⌜c = t0⌝⦄ (x >>= f) ⦃⇓ r c => ⌜Q r c⌝⦄ :=
  Triple.bind _ _ hx (fun r => fun s h => hf r s h s rfl)

theorem chain_tick {β : Type} {f : Unit → M β} {t0 : Nat} {Q : β → Nat → Prop}
    (hf : ⦃fun d => ⌜d = t0 + 1⌝⦄ f () ⦃⇓ r c => ⌜Q r c⌝⦄) :
    ⦃fun c => ⌜c = t0⌝⦄ (tick >>= f) ⦃⇓ r c => ⌜Q r c⌝⦄ :=
  chain (P := fun _ c => c = t0 + 1) (by mvcgen; omega) (fun _ _ h => by subst h; exact hf)

theorem chain_pure {β : Type} {t0 : Nat} {r : β} {Q : β → Nat → Prop} (h : Q r t0) :
    ⦃fun c => ⌜c = t0⌝⦄ (pure r : M β) ⦃⇓ r c => ⌜Q r c⌝⦄ := by
  mvcgen
  rename_i h1
  rw [h1]; exact h

theorem size_spec (s : cp.SequenceTreap) (l : List Nat) (h : St s l) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.SequenceTreap.size_ s ⦃⇓ r c => ⌜r = ((seq s l).length : Int) ∧ c = t0 + 1⌝⦄ := by
  have := h.r.size h.z
  mvcgen [cp.SequenceTreap.size_]
  refine ⟨?_, by omega⟩
  simp only [seq, List.length_map]; exact this

/-- **Insertion** of `x` between `A` and `B`. The new node is `s.a_.size`. -/
theorem insert_spec (s : cp.SequenceTreap) (A B : List Nat) (h : St s (A ++ B)) (hs : s.a_.size + 1 < 2 ^ 31) (i x : Int)
    (hi : i = (A.length : Int)) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.SequenceTreap.insert s i x
    ⦃⇓ r c => ⌜St r (A ++ s.a_.size :: B) ∧ seq r (A ++ s.a_.size :: B) = seq s A ++ x :: seq s B ∧
      r.a_.size = s.a_.size + 1 ∧ (∀ j < s.a_.size, pr r.a_ j = pr s.a_ j) ∧
      c ≤ t0 + 17 + 15 * work (pr s.a_) A [] B⌝⦄ := by
  obtain ⟨a0, rt, st⟩ := s
  obtain ⟨z, r, b⟩ := h
  dsimp only at z r b hs ⊢
  have hS := split_spec A B z b r hi
  have hn := r.nodup
  have hm := r.mem
  have z0 := r.zero_nm
  have hA : ∀ j ∈ A, j < a0.size := fun j hj => (hm j (by simp [hj])).2
  have hB : ∀ j ∈ B, j < a0.size := fun j hj => (hm j (by simp [hj])).2
  unfold cp.SequenceTreap.insert
  refine chain_tick ?_
  dsimp only
  refine chain (hS _) ?_
  rintro ⟨⟨p1, p2⟩, a1⟩ c1 ⟨q1, q2, q3, q4⟩
  dsimp only at q1 q2 q3 q4 ⊢
  have z1 := z.same q3 z0
  refine chain (make_spec a1 rt st x z1.sz _) ?_
  rintro ⟨t, ⟨a2, rt2, st2⟩⟩ c2 ⟨w1, w2, w3, w4, w5, w6⟩
  dsimp only at w1 w2 w3 w4 w5 ⊢
  rw [q3.sz] at w1 w4 w5
  subst w1
  have z2 := w3.zero z1
  have s2 : a2.size = a0.size + 1 := by rw [w3.sz, q3.sz]
  have nA : a0.size ∉ A := fun c => absurd (hA _ c) (lt_irrefl _)
  have nB : a0.size ∉ B := fun c => absurd (hB _ c) (lt_irrefl _)
  have nall : (A ++ a0.size :: B).Nodup := by
    rw [List.nodup_append] at hn ⊢
    refine ⟨hn.1, List.nodup_cons.mpr ⟨nB, hn.2.1⟩, fun x hx y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · exact fun e => nA (e ▸ hx)
    · exact hn.2.2 x hx y hy
  have nl : (A ++ [a0.size]).Nodup := nall.sublist (by simp)
  refine chain (merge_spec A [a0.size] z2 (by omega) (w3.rep q1) w4 nl _) ?_
  rintro ⟨l, a3⟩ c3 ⟨x1, x2, x3⟩
  dsimp only at x1 x2 x3 ⊢
  have z3 := z2.same x2 (by
    have := z.sz
    intro c
    rcases List.mem_append.mp c with c | c
    · exact z0 (by simp [c])
    · simp at c; omega)
  have hB3 : Rep a3 p2 B := (w3.rep q2).frame x2 fun j hj c => by
    rcases List.mem_append.mp c with c | c
    · exact (List.nodup_append.mp hn).2.2 j c j hj rfl
    · rw [List.mem_singleton] at c; subst c; exact nB hj
  refine chain (merge_spec (A ++ [a0.size]) B z3 (by rw [x2.sz]; omega) x1 hB3 (by simpa using nall) _) ?_
  rintro ⟨t4, a4⟩ c4 ⟨y1, y2, y3⟩
  dsimp only at y1 y2 y3 ⊢
  refine chain_pure ?_
  have el : A ++ [a0.size] ++ B = A ++ a0.size :: B := by simp
  rw [el] at y1 y2
  have hv : ∀ l : List Nat, (∀ j ∈ l, j < a0.size) → l.map (val a4) = l.map (val a0) := fun l hl => by
    rw [List.map_congr_left fun j _ => y2.vl j, List.map_congr_left fun j _ => x2.vl j, w3.vals l (fun j hj => by rw [q3.sz]; exact hl j hj),
      List.map_congr_left fun j _ => q3.vl j]
  have hr : ∀ l : List Nat, (∀ j ∈ l, j < a0.size) → rc a2 l = rc a0 l := fun l hl => by
    rw [w3.rc l (fun j hj => by rw [q3.sz]; exact hl j hj), q3.rc]
  refine ⟨⟨z3.same y2 (by
      have := z.sz
      intro c
      simp only [List.mem_append, List.mem_cons] at c z0
      rcases c with c | c | c
      · exact z0 (Or.inl c)
      · omega
      · exact z0 (Or.inr c)), y1, by show a4.size < _; rw [y2.sz, x2.sz]; omega⟩, ?_, by show a4.size = _; rw [y2.sz, x2.sz]; exact s2, fun j hj => ?_, ?_⟩
  · unfold seq
    dsimp only
    rw [List.map_append, List.map_cons, hv A hA, hv B hB, y2.vl, x2.vl, w5]
  · show pr a4 j = pr a0 j
    rw [y2.pp, x2.pp]
    unfold pr
    rw [w3.eq j (by rw [q3.sz]; exact hj)]
    exact q3.pp j
  · rw [work_rc]
    rw [x2.rc, x2.rc, hr B hB] at y3
    rw [hr _ (fun j hj => hA j (List.mem_reverse.mp hj))] at x3
    have e1 := rc_one a2 a0.size
    have e2 : rc a2 (A ++ [a0.size]).reverse ≤ 1 + rc a0 A.reverse := by
      rw [List.reverse_append, List.reverse_singleton, List.singleton_append, ← hr _ (fun j hj => hA j (List.mem_reverse.mp hj))]
      exact rc_cons _ _ _
    omega

theorem St.len {s : cp.SequenceTreap} {l : List Nat} (h : St s l) : 0 ∉ l := h.r.zero_nm

/-- **Deletion** of the element after `A`. -/
theorem erase_spec (s : cp.SequenceTreap) (A B : List Nat) (y : Nat) (h : St s (A ++ y :: B)) (i : Int)
    (hi : i = (A.length : Int)) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.SequenceTreap.erase s i
    ⦃⇓ r c => ⌜St r (A ++ B) ∧ seq r (A ++ B) = seq s A ++ seq s B ∧ Same s.a_ r.a_ (A ++ y :: B) ∧
      c ≤ t0 + 14 + 15 * work (pr s.a_) A [y] B⌝⦄ := by
  obtain ⟨a0, rt, st⟩ := s
  obtain ⟨z, r, b⟩ := h
  dsimp only at z r b ⊢
  have hn := r.nodup
  have z0 := r.zero_nm
  have hnA := List.nodup_append.mp hn
  unfold cp.SequenceTreap.erase
  refine chain_tick ?_
  dsimp only
  refine chain (split_spec A (y :: B) z b r hi _) ?_
  rintro ⟨⟨p1, p2⟩, a1⟩ c1 ⟨q1, q2, q3, q4⟩
  dsimp only at q1 q2 q3 q4 ⊢
  have z1 := z.same q3 z0
  refine chain (split_spec [y] B z1 (by rw [q3.sz]; exact b) q2 rfl _) ?_
  rintro ⟨⟨u1, u2⟩, a2⟩ c2 ⟨w1, w2, w3, w4⟩
  dsimp only at w1 w2 w3 w4 ⊢
  have w3' : Same a1 a2 (A ++ y :: B) := w3.sub fun j hj => by simp at hj ⊢; tauto
  have z2 := z1.same w3' z0
  have nAB : (A ++ B).Nodup := hn.sublist ((List.Sublist.refl _).append (List.sublist_cons_self _ _))
  refine chain (merge_spec A B z2 (by rw [w3.sz, q3.sz]; exact b) (q1.frame w3 fun j hj c => hnA.2.2 j hj j (by simpa using c) rfl) w2 nAB _) ?_
  rintro ⟨t4, a4⟩ c4 ⟨y1, y2, y3⟩
  dsimp only at y1 y2 y3 ⊢
  refine chain_pure ?_
  have y2' : Same a2 a4 (A ++ y :: B) := y2.sub fun j hj => by simp at hj ⊢; tauto
  have hS := (q3.trans w3').trans y2'
  refine ⟨⟨z.same hS z0, y1, by show a4.size < _; rw [hS.sz]; exact b⟩, ?_, hS, ?_⟩
  · unfold seq
    dsimp only
    rw [List.map_append, List.map_congr_left fun j _ => hS.vl j, List.map_congr_left (l := B) fun j _ => hS.vl j]
  · rw [work_rc]
    rw [(q3.trans w3').rc, (q3.trans w3').rc] at y3
    rw [q3.rc, q3.rc] at w4
    have e1 := rc_cons a0 y B
    have e2 := rc_one a0 y
    rw [List.reverse_singleton] at w4
    omega

/-- **Reversal** of `M`. -/
theorem reverse_spec (s : cp.SequenceTreap) (A M B : List Nat) (h : St s (A ++ M ++ B)) (l r : Int)
    (hl : l = (A.length : Int)) (hr : r = (A.length + M.length : Nat)) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.SequenceTreap.reverse s l r
    ⦃⇓ r c => ⌜St r (A ++ M.reverse ++ B) ∧ seq r (A ++ M.reverse ++ B) = seq s A ++ (seq s M).reverse ++ seq s B ∧
      Same s.a_ r.a_ (A ++ M ++ B) ∧ c ≤ t0 + 6 + 20 * work (pr s.a_) A M B⌝⦄ := by
  obtain ⟨a0, rt, st⟩ := s
  obtain ⟨z, r0, b⟩ := h
  dsimp only at z r0 b ⊢
  have hn := r0.nodup
  have z0 := r0.zero_nm
  have hnB := List.nodup_append.mp hn
  have hnA := List.nodup_append.mp hnB.1
  unfold cp.SequenceTreap.reverse
  refine chain_tick ?_
  dsimp only
  refine chain (split_spec (A ++ M) B z b r0 (by rw [hr, List.length_append]) _) ?_
  rintro ⟨⟨p1, p2⟩, a1⟩ c1 ⟨q1, q2, q3, q4⟩
  dsimp only at q1 q2 q3 q4 ⊢
  have z1 := z.same q3 z0
  refine chain (split_spec A M z1 (by rw [q3.sz]; exact b) q1 hl _) ?_
  rintro ⟨⟨u1, u2⟩, a2⟩ c2 ⟨w1, w2, w3, w4⟩
  dsimp only at w1 w2 w3 w4 ⊢
  have sAM : ∀ j ∈ A ++ M, j ∈ A ++ M ++ B := fun j hj => List.mem_append_left _ hj
  have S2 := q3.trans (w3.sub sAM)
  have z2 := z.same S2 z0
  refine chain (toggle_spec w2 _) ?_
  rintro a3 c3 ⟨x1, x2, x3⟩

  have S3 := S2.trans (x2.sub fun j hj => by simp [hj])
  have z3 := z.same S3 z0
  have hp : (A ++ M.reverse).Perm (A ++ M) := (List.reverse_perm M).append_left A
  refine chain (merge_spec A M.reverse z3 (by rw [S3.sz]; exact b) (w1.frame x2 fun j hj c => hnA.2.2 j hj j c rfl) x1
    (hp.nodup_iff.mpr hnB.1) _) ?_
  rintro ⟨t4, a4⟩ c4 ⟨y1, y2, y3⟩
  dsimp only at y1 y2 y3 ⊢
  have y2' : Same a3 a4 (A ++ M ++ B) := y2.sub fun j hj => sAM j (hp.mem_iff.mp hj)
  have S4 := S3.trans y2'
  have hB4 : Rep a4 p2 B := ((q2.frame w3 fun j hj c => hnB.2.2 j c j hj rfl).frame x2 fun j hj c => hnB.2.2 j (by simp [c]) j hj rfl).frame y2
    fun j hj c => hnB.2.2 j (hp.mem_iff.mp c) j hj rfl
  have hp5 : (A ++ M.reverse ++ B).Perm (A ++ M ++ B) := hp.append_right B
  refine chain (merge_spec (A ++ M.reverse) B (z.same S4 z0) (by rw [S4.sz]; exact b) y1 hB4 (hp5.nodup_iff.mpr hn) _) ?_
  rintro ⟨t5, a5⟩ c5 ⟨v1, v2, v3⟩
  dsimp only at v1 v2 v3 ⊢
  refine chain_pure ?_
  have hS := S4.trans (v2.sub fun j hj => hp5.mem_iff.mp hj)
  refine ⟨⟨z.same hS z0, v1, by show a5.size < _; rw [hS.sz]; exact b⟩, ?_, hS, ?_⟩
  · unfold seq
    dsimp only
    rw [List.map_congr_left fun j _ => hS.vl j]
    simp
  · rw [work_rc]
    rw [S4.rc, S4.rc] at v3
    rw [S3.rc, S3.rc] at y3
    rw [q3.rc, q3.rc] at w4
    have e1 : rc a0 (A ++ M).reverse ≤ rc a0 M.reverse + rc a0 A.reverse := by rw [List.reverse_append]; exact rc_append _ _ _
    have e2 : rc a0 (A ++ M.reverse).reverse ≤ rc a0 M + rc a0 A.reverse := by
      rw [List.reverse_append, List.reverse_reverse]; exact rc_append _ _ _
    omega

/-- **The sum** of `M`. The sequence does not change. -/
theorem sum_spec (s : cp.SequenceTreap) (A M B : List Nat) (h : St s (A ++ M ++ B)) (l r : Int)
    (hl : l = (A.length : Int)) (hr : r = (A.length + M.length : Nat)) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.SequenceTreap.sum s l r
    ⦃⇓ r c => ⌜r.1 = (seq s M).sum ∧ St r.2 (A ++ M ++ B) ∧ seq r.2 (A ++ M ++ B) = seq s (A ++ M ++ B) ∧
      Same s.a_ r.2.a_ (A ++ M ++ B) ∧ c ≤ t0 + 5 + 20 * work (pr s.a_) A M B⌝⦄ := by
  obtain ⟨a0, rt, st⟩ := s
  obtain ⟨z, r0, b⟩ := h
  dsimp only at z r0 b ⊢
  have hn := r0.nodup
  have z0 := r0.zero_nm
  have hnB := List.nodup_append.mp hn
  have hnA := List.nodup_append.mp hnB.1
  unfold cp.SequenceTreap.sum
  refine chain_tick ?_
  dsimp only
  refine chain (split_spec (A ++ M) B z b r0 (by rw [hr, List.length_append]) _) ?_
  rintro ⟨⟨p1, p2⟩, a1⟩ c1 ⟨q1, q2, q3, q4⟩
  dsimp only at q1 q2 q3 q4 ⊢
  have z1 := z.same q3 z0
  refine chain (split_spec A M z1 (by rw [q3.sz]; exact b) q1 hl _) ?_
  rintro ⟨⟨u1, u2⟩, a3⟩ c2 ⟨w1, w2, w3, w4⟩
  dsimp only at w1 w2 w3 w4 ⊢
  have sAM : ∀ j ∈ A ++ M, j ∈ A ++ M ++ B := fun j hj => List.mem_append_left _ hj
  have S3 := q3.trans (w3.sub sAM)
  have z3 := z.same S3 z0
  have hs := w2.sum z3
  rw [S3.total] at hs
  refine chain (merge_spec A M z3 (by rw [S3.sz]; exact b) w1 w2 hnB.1 _) ?_
  rintro ⟨t4, a4⟩ c4 ⟨y1, y2, y3⟩
  dsimp only at y1 y2 y3 ⊢
  have S4 := S3.trans (y2.sub sAM)
  have hB4 : Rep a4 p2 B := (q2.frame w3 fun j hj c => hnB.2.2 j c j hj rfl).frame y2 fun j hj c => hnB.2.2 j c j hj rfl
  refine chain (merge_spec (A ++ M) B (z.same S4 z0) (by rw [S4.sz]; exact b) y1 hB4 hn _) ?_
  rintro ⟨t5, a5⟩ c5 ⟨v1, v2, v3⟩
  dsimp only at v1 v2 v3 ⊢
  refine chain_pure ?_
  have hS := S4.trans v2
  refine ⟨hs, ⟨z.same hS z0, v1, by show a5.size < _; rw [hS.sz]; exact b⟩, ?_, hS, ?_⟩
  · unfold seq
    dsimp only
    rw [List.map_congr_left fun j _ => hS.vl j]
  · rw [work_rc]
    rw [S4.rc, S4.rc] at v3
    rw [S3.rc, S3.rc] at y3
    rw [q3.rc, q3.rc] at w4
    have e1 : rc a0 (A ++ M).reverse ≤ rc a0 M.reverse + rc a0 A.reverse := by rw [List.reverse_append]; exact rc_append _ _ _
    omega

/-- The element after `A`. The sequence does not change. -/
theorem get_spec (s : cp.SequenceTreap) (A B : List Nat) (y : Nat) (h : St s (A ++ [y] ++ B)) (i : Int)
    (hi : i = (A.length : Int)) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.SequenceTreap.get_ s i
    ⦃⇓ r c => ⌜(seq s (A ++ [y] ++ B))[A.length]? = some r.1 ∧ St r.2 (A ++ [y] ++ B) ∧
      seq r.2 (A ++ [y] ++ B) = seq s (A ++ [y] ++ B) ∧ Same s.a_ r.2.a_ (A ++ [y] ++ B) ∧
      c ≤ t0 + 6 + 20 * work (pr s.a_) A [y] B⌝⦄ := by
  obtain ⟨a0, rt, st⟩ := s
  unfold cp.SequenceTreap.get_
  refine chain_tick ?_
  dsimp only
  refine chain (sum_spec _ A [y] B h i (i + 1) hi (by rw [hi]; simp) _) ?_
  rintro ⟨x, ⟨a1, rt1, st1⟩⟩ c1 ⟨q1, q2, q3, q4, q5⟩
  dsimp only at q1 q2 q3 q4 q5 ⊢
  refine chain_pure ⟨?_, q2, q3, q4, by omega⟩
  rw [q1]
  simp [seq]

theorem init_spec (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.SequenceTreap.init_0 ⦃⇓ r c => ⌜St r [] ∧ r.a_.size = 1 ∧ c = t0 + 3⌝⦄ := by
  mvcgen [cp.SequenceTreap.init_0, cp.SequenceNode.init]
  exact ⟨⟨⟨Nat.one_pos, rfl, rfl⟩, .nil, by show 1 < 2 ^ 31; omega⟩, rfl, by omega⟩

/-- The sequence of `v`. Its nodes are `1, ..., n`. -/
theorem init_vec_spec (v : Array Int) (hv : v.size + 1 < 2 ^ 31) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.SequenceTreap.init_vec v
    ⦃⇓ r c => ⌜St r (List.range' 1 v.size) ∧ seq r (List.range' 1 v.size) = v.toList ∧ r.a_.size = v.size + 1 ∧
      c ≤ t0 + 3 + ∑ k ∈ Finset.range v.size, (10 + 5 * rc r.a_ (List.range' 1 k).reverse)⌝⦄ := by
  have hM := fun (a : Nodes) (rt : Int) (st : UInt64) (x : Int) (hz : 0 < a.size) => make_spec a rt st x hz
  have hG := fun (a : Nodes) (l r : Int) (h : Zero a ∧ a.size < 2 ^ 31 ∧ 2 ≤ a.size ∧ Rep a l (List.range' 1 (a.size - 2)) ∧
      Rep a r [a.size - 1]) => merge_spec (List.range' 1 (a.size - 2)) [a.size - 1] h.1 h.2.1 h.2.2.2.1 h.2.2.2.2 (by
    rw [List.nodup_append]
    refine ⟨List.nodup_range', by simp, fun x hx y hy e => ?_⟩
    rw [List.mem_range'_1] at hx
    rw [List.mem_singleton] at hy
    omega)
  have hpo : ∀ {pref suff : List Int} {cur : Int}, v.toList = pref ++ cur :: suff → pref.length < v.size := fun h => by
    rw [← Array.length_toList, h]; simp
  mvcgen [cp.SequenceTreap.init_vec, cp.SequenceNode.init, hM, hG]
  case inv1 =>
    exact ⇓⟨xs, a, rt, st⟩ c => ⌜Zero a ∧ a.size = xs.prefix.length + 1 ∧ Rep a rt (List.range' 1 xs.prefix.length) ∧
      (List.range' 1 xs.prefix.length).map (val a) = xs.prefix ∧
      c ≤ t0 + 3 + ∑ k ∈ Finset.range xs.prefix.length, (10 + 5 * rc a (List.range' 1 k).reverse)⌝
  case vc1.hz =>
    rename_i s0 h0 a00 a01 pref cur suff hr q a q2 rt st s1 hI
    exact hI.1.sz
  case vc2.h =>
    rename_i s0 h0 a00 a01 pref cur suff hr q a q2 rt st s1 hI r a2 rt2 st2 t s2 hq
    obtain ⟨z, sz, hR, hv2, hc⟩ := hI
    obtain ⟨w1, w2, w3, w4, w5, w6⟩ := hq
    have hl := hpo hr
    have sz : a.size = pref.length + 1 := sz
    have hR : Rep a rt (List.range' 1 pref.length) := hR
    have w2 : rt2 = rt := w2
    have w1 : t = (a.size : Int) := w1
    have w3 : Ext a a2 := w3
    have s2 : a2.size = pref.length + 2 := by rw [w3.sz, sz]
    rw [s2, w2, w1]
    refine ⟨w3.zero z, by omega, by omega, w3.rep hR, ?_⟩
    rw [show pref.length + 2 - 1 = a.size by omega]
    exact w4
  case vc3.step.post.success.post.success =>
    rename_i s0 h0 a00 a01 pref cur suff hr q a q2 rt st s1 hI r a2 rt2 st2 t s2 hq r3 a3 rt3 s3 hq3
    obtain ⟨z, sz, hR, hv2, hc⟩ := hI
    obtain ⟨w1, w2, w3, w4, w5, w6⟩ := hq
    obtain ⟨y1, y2, y3⟩ := hq3
    have hl := hpo hr
    have sz : a.size = pref.length + 1 := sz
    have hv2 : (List.range' 1 pref.length).map (val a) = pref := hv2
    have w3 : Ext a a2 := w3
    have y2 : Same a2 a3 _ := y2
    have y1 : Rep a3 rt3 _ := y1
    have sa2 : a2.size = pref.length + 2 := by rw [w3.sz, sz]
    have hc : s1 ≤ t0 + 3 + ∑ k ∈ Finset.range pref.length, (10 + 5 * rc a (List.range' 1 k).reverse) := hc
    have el : List.range' 1 (a2.size - 2) ++ [a2.size - 1] = List.range' 1 (pref.length + 1) := by
      rw [sa2, List.range'_1_concat]
      simp [Nat.add_comm]
    rw [el] at y1 y2
    have z2 := w3.zero z
    have z3 : Zero a3 := z2.same y2 (by rw [List.mem_range'_1]; omega)
    have hk : ∀ k ≤ pref.length, rc a3 (List.range' 1 k).reverse = rc a (List.range' 1 k).reverse := fun k hk => by
      rw [y2.rc, w3.rc _ fun j hj => by
        rw [List.mem_reverse, List.mem_range'_1] at hj; omega]
    simp only [List.length_append, List.length_singleton]
    refine ⟨z3, by rw [y2.sz, sa2], y1, ?_, ?_⟩
    · rw [List.map_congr_left fun j _ => y2.vl j, List.range'_1_concat, List.map_append, w3.vals _ fun j hj => by
        rw [List.mem_range'_1] at hj; omega]
      rw [hv2, List.map_singleton, show 1 + pref.length = a.size by omega]
      rw [show val a2 a.size = cur from w5]
    · rw [Finset.sum_range_succ, hk _ (le_refl _), Finset.sum_congr rfl fun k hk' => by
        rw [hk k (Nat.le_of_lt (Finset.mem_range.mp hk'))]]
      rw [sa2, show pref.length + 2 - 2 = pref.length by omega] at y3
      have e1 := rc_one a2 (pref.length + 2 - 1)
      have e2 : rc a2 (List.range' 1 pref.length).reverse = rc a (List.range' 1 pref.length).reverse := w3.rc _ fun j hj => by
        rw [List.mem_reverse, List.mem_range'_1] at hj; omega
      rw [e2] at y3
      omega
  case vc4.pre =>
    rename_i s0 h0 a00 a01
    exact ⟨⟨Nat.one_pos, rfl, rfl⟩, rfl, .nil, rfl, by simp; omega⟩
  case vc5.post.success =>
    rename_i s0 h0 a00 a01 r a q2 rt st s1 hI
    obtain ⟨z, sz, hR, hv2, hc⟩ := hI
    have sz : a.size = v.size + 1 := sz
    exact ⟨⟨z, hR, by show a.size < _; omega⟩, hv2, sz, hc⟩
  all_goals exact ExceptConds.entails_false

end Proofs.Cpp.SequenceTreap
