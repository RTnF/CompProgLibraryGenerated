import Proofs.Cpp.Gen.Kruskal
import Proofs.Cpp.DisjointSet
import Proofs.Cpp.Lib.Basic
import Proofs.Math.KruskalMath

/-! # `kruskal` (library/graph/kruskal.hpp)

Kruskal's algorithm on the edge list `edges[i] = (u, v, cost)`. The sorted list `L` of `(cost, index)` is scanned with
the disjoint set of library/union_find/disjoint_set.hpp; the loop invariant `Inv` says that two vertices have the
same root iff the chosen edges connect them, that the chosen edges form a forest, and that every processed edge is
spanned by the chosen edges of at most its cost (the cycle property). `KruskalMath.msf_of_cycle` then gives a minimum
spanning forest (`kruskal_spec`). `T` is any linearly ordered additive monoid (`int`, `long long`). -/

open Std.Do Proofs.Cpp Proofs.Cpp.Gen Proofs.KruskalMath
open Proofs.Cpp.UnionFind (RootOf IsRoot rootOf_unique rootOf_comp Comp root_reach_eq)
open Proofs.Cpp.DisjointSet (Valid ExactSizes)

namespace Proofs.Cpp.Kruskal

variable {T : Type} [LinearOrder T] [AddCommMonoid T] [IsOrderedAddMonoid T] [Inhabited T]

def endsOf (edges : Array (Int × Int × T)) (i : Nat) : Nat × Nat := ((edges[i]!.1).toNat, (edges[i]!.2.1).toNat)
def costOf (edges : Array (Int × Int × T)) (i : Nat) : T := edges[i]!.2.2

/-- A triple with a pure precondition from one with the start cost only. -/
theorem triple_pre {α : Type} {x : M α} {t0 : Nat} {P : Prop} {Q : α → Nat → Prop}
    (h : P → ⦃fun c => ⌜c = t0⌝⦄ x ⦃⇓ r c => ⌜Q r c⌝⦄) : ⦃fun c => ⌜c = t0 ∧ P⌝⦄ x ⦃⇓ r c => ⌜Q r c⌝⦄ := by
  apply Triple.iff.mpr
  intro st hst
  simp at hst
  obtain ⟨h1, h2⟩ := hst
  exact Triple.iff.mp (h h2) st (by simp [h1])

/-- The state of a disjoint set on `0 .. n-1`. -/
def DS (n : Nat) (st : cp.DisjointSet) : Prop :=
  (∃ sz, Valid st sz) ∧ ExactSizes st._ps ∧ st._n = n ∧ st._ps.size = n

theorem ds_init (n : Int) (t0 : Nat) :
    ⦃fun c => ⌜c = t0 ∧ (0 ≤ n ∧ n < 2 ^ 31)⌝⦄ cp.DisjointSet.init n
    ⦃⇓ st c => ⌜DS n.toNat st ∧ (∀ i < n.toNat, IsRoot st._ps i) ∧ c = t0 + 1 + n.toNat⌝⦄ := by
  apply triple_pre
  rintro ⟨h0, h1⟩
  obtain ⟨st, hrun, hv, hex, hn, -⟩ := DisjointSet.construct_cardinal n h0 h1 t0
  obtain ⟨st', hrun', -, -, -, hroot⟩ := DisjointSet.construct n h0 h1 t0
  rw [hrun] at hrun'
  simp only [Option.some.injEq, Prod.mk.injEq] at hrun'
  obtain ⟨rfl, -⟩ := hrun'
  have hsz : st._ps.size = n.toNat := by have := hv.vertices; omega
  exact triple_of_run _ _ hrun ⟨⟨⟨_, hv⟩, hex, by omega, hsz⟩, fun i hi => hroot i (by omega), rfl⟩

theorem ds_same (n : Nat) (st : cp.DisjointSet) (a b : Int) (t0 : Nat) :
    ⦃fun c => ⌜c = t0 ∧ (DS n st ∧ 0 ≤ a ∧ a < n ∧ 0 ≤ b ∧ b < n)⌝⦄ cp.DisjointSet.same st a b
    ⦃⇓ r c => ⌜∃ x y : Int, r.1 = decide (x = y) ∧ RootOf st._ps a.toNat x.toNat ∧ RootOf st._ps b.toNat y.toNat ∧
      0 ≤ x ∧ 0 ≤ y ∧ DS n r.2 ∧ Comp st._ps r.2._ps ∧ c ≤ t0 + 3 + 2 * n.log2⌝⦄ := by
  apply triple_pre
  rintro ⟨⟨⟨sz, hv⟩, hex, hn, hps⟩, ha0, ha1, hb0, hb1⟩
  obtain ⟨x, y, after, stop, hrun, hx, hy, hx0, hy0, hva, hexa, hcomp, hc⟩ :=
    DisjointSet.same_cardinal st sz hv hex a b ⟨ha0, by omega⟩ ⟨hb0, by omega⟩ t0
  have hsz : after._ps.size = n := by rw [hcomp.size, hps]
  refine triple_of_run _ _ hrun ⟨x, y, rfl, hx, hy, hx0, hy0, ⟨⟨sz, hva⟩, hexa, by rw [hva.vertices, hsz], hsz⟩, hcomp, ?_⟩
  rw [hps] at hc; exact hc

theorem ds_unite (n : Nat) (st : cp.DisjointSet) (a b : Int) (t0 : Nat) :
    ⦃fun c => ⌜c = t0 ∧ (DS n st ∧ 0 ≤ a ∧ a < n ∧ 0 ≤ b ∧ b < n)⌝⦄ cp.DisjointSet.unite st a b
    ⦃⇓ r c => ⌜∃ x y : Int, RootOf st._ps a.toNat x.toNat ∧ RootOf st._ps b.toNat y.toNat ∧ DS n r.2 ∧
      (∀ v z, v < n → RootOf st._ps v z →
        RootOf r.2._ps v (if x = y then z
          else if z = (if DisjointSet.unionRoot st._ps x y = x then y else x).toNat
            then (DisjointSet.unionRoot st._ps x y).toNat else z)) ∧
      c ≤ t0 + 3 + 2 * n.log2⌝⦄ := by
  apply triple_pre
  rintro ⟨⟨⟨sz, hv⟩, hex, hn, hps⟩, ha0, ha1, hb0, hb1⟩
  obtain ⟨x, y, after, asz, stop, hrun, hx, hy, hva, hexa, han, -, hroots, hc⟩ :=
    DisjointSet.unite_cardinal st sz hv hex a b ⟨ha0, by omega⟩ ⟨hb0, by omega⟩ t0
  have hsz : after._ps.size = n := by have := hva.vertices; omega
  have hna : after._n = n := by omega
  refine triple_of_run _ _ hrun ⟨x, y, hx, hy, ⟨⟨asz, hva⟩, hexa, hna, hsz⟩,
    fun v z hv' hz => hroots v z (by omega) hz, ?_⟩
  rw [hps] at hc; exact hc

/-- `!(b < a)` for the lexicographic order on pairs is the lexicographic `≤`. -/
theorem not_lexLt (a b : T × Int) : ¬ Prod.lexLt b a ↔ (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2)) := by
  simp only [Prod.lexLt, not_or, not_and, not_lt]
  constructor
  · rintro ⟨h1, h2⟩
    rcases lt_or_eq_of_le h1 with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, h2 h.symm⟩
  · rintro (h | ⟨h, h'⟩)
    · exact ⟨le_of_lt h, fun e => absurd e (ne_of_gt h)⟩
    · exact ⟨le_of_eq h, fun _ => h'⟩

theorem sorted_firsts (v : Array (T × Int)) :
    List.Pairwise (fun a b => a.1 ≤ b.1) (sortLex v).toList := by
  have hp := List.pairwise_mergeSort (le := fun a b => !decide (Prod.lexLt b a)) ?_ ?_ v.toList
  · simp only [sortLex, List.toList_toArray]
    refine hp.imp fun {a b} h => ?_
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h
    rcases (not_lexLt a b).mp h with h | ⟨h, _⟩
    · exact le_of_lt h
    · exact le_of_eq h
  · intro a b c hab hbc
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at *
    rw [not_lexLt] at *
    rcases hab with h | ⟨h, h'⟩ <;> rcases hbc with g | ⟨g, g'⟩
    · exact Or.inl (lt_trans h g)
    · exact Or.inl (g ▸ h)
    · exact Or.inl (h ▸ g)
    · exact Or.inr ⟨h.trans g, le_trans h' g'⟩
  · intro a b
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lexLt]
    rcases lt_trichotomy a.1 b.1 with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases le_total a.2 b.2 with g | g
      · exact Or.inl (Or.inr ⟨h, g⟩)
      · exact Or.inr (Or.inr ⟨h.symm, g⟩)
    · exact Or.inr (Or.inl h)

theorem mem_sortLex (v : Array (T × Int)) (q : T × Int) : q ∈ (sortLex v).toList ↔ q ∈ v.toList := by
  simp only [sortLex, List.toList_toArray]
  exact (List.mergeSort_perm _ _).mem_iff

theorem length_sortLex (v : Array (T × Int)) : (sortLex v).toList.length = v.size := by
  simp only [sortLex, List.toList_toArray]
  rw [(List.mergeSort_perm _ _).length_eq]; simp

/-- Roots are unchanged by path compression. -/
theorem rootOf_after (n : Nat) (st st' : cp.DisjointSet) (h' : DS n st') (hc : Comp st._ps st'._ps) (x r : Nat)
    (hx : x < n) : RootOf st'._ps x r ↔ RootOf st._ps x r := by
  constructor
  · exact rootOf_comp _ _ hc x r
  · intro h
    obtain ⟨sz, hv⟩ := h'.1
    obtain ⟨r', hr'⟩ := DisjointSet.vertex_has_root st' sz hv x (by rw [h'.2.2.2]; exact hx)
    have := rootOf_unique _ _ _ _ h (rootOf_comp _ _ hc x r' hr')
    rw [this]; exact hr'

/-- Redirecting the root `l` to `w` (with `{w, l} = {x, y}`) merges exactly the classes of `x` and `y`. -/
theorem merge_iff (x y w l z1 z2 : Nat) (hxy : x ≠ y) (hwl : (w = x ∧ l = y) ∨ (w = y ∧ l = x)) :
    (if z1 = l then w else z1) = (if z2 = l then w else z2) ↔
      z1 = z2 ∨ (z1 = x ∧ z2 = y) ∨ (z1 = y ∧ z2 = x) := by
  rcases hwl with ⟨hw, hl⟩ | ⟨hw, hl⟩ <;> subst hw hl <;> split_ifs <;> constructor <;> intro hh <;> omega

/-- The chosen edges as indices. -/
def KK (chosen : Array Int) : List Nat := chosen.toList.map Int.toNat

/-- The main loop after `p` edges of the sorted list `L`: the disjoint set represents the connectivity of the chosen
edges, which form a forest; every chosen edge was processed; every processed edge is spanned by the chosen edges
that cost at most as much; `total` is their cost. -/
def Inv (n : Nat) (edges : Array (Int × Int × T)) (L : List (T × Int)) (p : Nat) (st : cp.DisjointSet) (total : T)
    (chosen : Array Int) : Prop :=
  DS n st ∧ (∀ x ∈ chosen.toList, 0 ≤ x) ∧ Forest ((KK chosen).map (endsOf edges)) ∧
  (∀ x y rx ry, x < n → y < n → RootOf st._ps x rx → RootOf st._ps y ry →
    (rx = ry ↔ Conn ((KK chosen).map (endsOf edges)) x y)) ∧
  (∀ k ∈ KK chosen, ∃ q ∈ L.take p, q.2.toNat = k) ∧
  (∀ q ∈ L.take p, Conn (((KK chosen).filter (fun j => decide (costOf edges j ≤ costOf edges q.2.toNat))).map
      (endsOf edges)) (endsOf edges q.2.toNat).1 (endsOf edges q.2.toNat).2) ∧
  total = ((KK chosen).map (costOf edges)).sum

theorem inv_init (n : Nat) (edges : Array (Int × Int × T)) (L : List (T × Int)) (st : cp.DisjointSet)
    (hds : DS n st) (hroot : ∀ i < n, IsRoot st._ps i) :
    Inv n edges L 0 st 0 (List.toArray []) := by
  refine ⟨hds, by simp, by simp [KK]; exact Forest.nil, fun x y rx ry hx hy hrx hry => ?_, by simp [KK], by simp,
    by simp [KK]⟩
  have e1 := root_reach_eq _ _ _ (hroot x hx).2 hrx.1
  have e2 := root_reach_eq _ _ _ (hroot y hy).2 hry.1
  subst e1 e2
  simp only [KK, List.toList_toArray, List.map_nil]
  exact ⟨fun h => h ▸ Conn.refl _, fun h => Conn.nil h⟩

section Step

variable (n : Nat) (edges : Array (Int × Int × T)) (L : List (T × Int))
  (hL : L.Pairwise (fun a b => a.1 ≤ b.1))
  (hLm : ∀ q ∈ L, 0 ≤ q.2 ∧ q.2 < edges.size ∧ q.1 = costOf edges q.2.toNat)

include hL hLm in
/-- Every chosen edge costs at most the edge at position `p`. -/
theorem chosen_le (p : Nat) (hp : p < L.length) (chosen : Array Int)
    (hin : ∀ k ∈ KK chosen, ∃ q ∈ L.take p, q.2.toNat = k) :
    ∀ k ∈ KK chosen, costOf edges k ≤ costOf edges (L[p]).2.toNat := by
  intro k hk
  obtain ⟨q, hq, rfl⟩ := hin k hk
  have hsplit := List.take_append_drop p L
  rw [← hsplit, List.pairwise_append] at hL
  have hmem : L[p] ∈ L.drop p := by
    rw [List.mem_iff_getElem]; exact ⟨0, by simp; omega, by simp⟩
  have h1 := hL.2.2 q hq L[p] hmem
  rw [← (hLm q (List.mem_of_mem_take hq)).2.2, ← (hLm L[p] (List.getElem_mem hp)).2.2]
  exact h1

theorem take_succ_mem {p : Nat} (hp : p < L.length) (q : T × Int) :
    q ∈ L.take (p + 1) ↔ q ∈ L.take p ∨ q = L[p] := by
  rw [List.take_succ_eq_append_getElem hp, List.mem_append, List.mem_singleton]

include hL hLm in
theorem inv_step_same (p : Nat) (hp : p < L.length) (st st' : cp.DisjointSet) (total : T) (chosen : Array Int)
    (hI : Inv n edges L p st total chosen) (h' : DS n st') (hc : Comp st._ps st'._ps)
    (hconn : Conn ((KK chosen).map (endsOf edges)) (endsOf edges (L[p]).2.toNat).1
      (endsOf edges (L[p]).2.toNat).2) :
    Inv n edges L (p + 1) st' total chosen := by
  obtain ⟨hds, hnn, hF, hroot, hin, hcyc, htot⟩ := hI
  refine ⟨h', hnn, hF, fun x y rx ry hx hy hrx hry => ?_, fun k hk => ?_, fun q hq => ?_, htot⟩
  · exact hroot x y rx ry hx hy ((rootOf_after n st st' h' hc x rx hx).mp hrx)
      ((rootOf_after n st st' h' hc y ry hy).mp hry)
  · obtain ⟨q, hq, e⟩ := hin k hk
    exact ⟨q, (take_succ_mem L hp q).mpr (Or.inl hq), e⟩
  · rcases (take_succ_mem L hp q).mp hq with hq | rfl
    · exact hcyc q hq
    · rw [List.filter_eq_self.mpr (fun k hk => by
        simpa using chosen_le edges L hL hLm p hp chosen hin k hk)]
      exact hconn

theorem kk_push (chosen : Array Int) (x : Int) : KK (chosen.push x) = KK chosen ++ [x.toNat] := by
  simp [KK]

include hL hLm in
theorem inv_step_unite (p : Nat) (hp : p < L.length) (st st1 st2 : cp.DisjointSet) (total : T)
    (chosen : Array Int) (hI : Inv n edges L p st total chosen)
    (hu : (endsOf edges (L[p]).2.toNat).1 < n) (hv : (endsOf edges (L[p]).2.toNat).2 < n)
    (x y : Int) (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hxy : x ≠ y)
    (hrx : RootOf st._ps (endsOf edges (L[p]).2.toNat).1 x.toNat)
    (hry : RootOf st._ps (endsOf edges (L[p]).2.toNat).2 y.toNat)
    (h1 : DS n st1) (hc : Comp st._ps st1._ps)
    (x' y' : Int) (hrx' : RootOf st1._ps (endsOf edges (L[p]).2.toNat).1 x'.toNat)
    (hry' : RootOf st1._ps (endsOf edges (L[p]).2.toNat).2 y'.toNat) (h2 : DS n st2)
    (hmap : ∀ v z, v < n → RootOf st1._ps v z →
        RootOf st2._ps v (if x' = y' then z
          else if z = (if DisjointSet.unionRoot st1._ps x' y' = x' then y' else x').toNat
            then (DisjointSet.unionRoot st1._ps x' y').toNat else z)) :
    Inv n edges L (p + 1) st2 (total + costOf edges (L[p]).2.toNat) (chosen.push (L[p]).2) := by
  obtain ⟨hds, hnn, hF, hroot, hin, hcyc, htot⟩ := hI
  set i := (L[p]).2.toNat with hi
  set u := (endsOf edges i).1
  set v := (endsOf edges i).2
  -- the roots seen by `unite` are those seen by `same`
  have ex : x'.toNat = x.toNat := rootOf_unique _ _ _ _ ((rootOf_after n st st1 h1 hc _ _ hu).mp hrx') hrx
  have ey : y'.toNat = y.toNat := rootOf_unique _ _ _ _ ((rootOf_after n st st1 h1 hc _ _ hv).mp hry') hry
  have hxy' : x'.toNat ≠ y'.toNat := by rw [ex, ey]; omega
  have hxy'' : x' ≠ y' := fun e => hxy' (e ▸ rfl)
  have hnc : ¬ Conn ((KK chosen).map (endsOf edges)) u v := fun h =>
    hxy' (by rw [ex, ey]; exact (hroot u v _ _ hu hv hrx hry).mpr h)
  have hK' : (KK (chosen.push (L[p]).2)).map (endsOf edges) = (KK chosen).map (endsOf edges) ++ [(u, v)] := by
    rw [kk_push, List.map_append]; rfl
  have hp0 := (hLm L[p] (List.getElem_mem hp)).1
  refine ⟨h2, ?_, ?_, fun a b ra rb ha hb hra hrb => ?_, fun k hk => ?_, fun q hq => ?_, ?_⟩
  · intro z hz
    simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hz
    rcases hz with hz | rfl
    · exact hnn z hz
    · exact hp0
  · rw [hK']; exact Forest.snoc hF hnc
  · -- the roots of `a`, `b` before the union
    obtain ⟨sz1, hv1⟩ := h1.1
    obtain ⟨za, hza⟩ := DisjointSet.vertex_has_root st1 sz1 hv1 a (by rw [h1.2.2.2]; exact ha)
    obtain ⟨zb, hzb⟩ := DisjointSet.vertex_has_root st1 sz1 hv1 b (by rw [h1.2.2.2]; exact hb)
    have ea := rootOf_unique _ _ _ _ hra (hmap a za ha hza)
    have eb := rootOf_unique _ _ _ _ hrb (hmap b zb hb hzb)
    rw [if_neg hxy''] at ea eb
    rw [ea, eb, hK', Conn.snoc_iff]
    have hW : (DisjointSet.unionRoot st1._ps x' y' = x' ∨ DisjointSet.unionRoot st1._ps x' y' = y') := by
      unfold DisjointSet.unionRoot; split <;> simp
    rw [merge_iff x'.toNat y'.toNat _ _ za zb hxy' (by
      rcases hW with hW | hW
      · left; rw [hW]; simp
      · right; rw [hW]; refine ⟨rfl, ?_⟩
        by_cases e : y' = x'
        · exact absurd e.symm hxy''
        · simp [e])]
    have hza' := (rootOf_after n st st1 h1 hc a za ha).mp hza
    have hzb' := (rootOf_after n st st1 h1 hc b zb hb).mp hzb
    have hrx1 := (rootOf_after n st st1 h1 hc _ _ hu).mp hrx'
    have hry1 := (rootOf_after n st st1 h1 hc _ _ hv).mp hry'
    rw [← hroot a b za zb ha hb hza' hzb', ← hroot a u za _ ha hu hza' hrx1, ← hroot v b _ zb hv hb hry1 hzb',
      ← hroot a v za _ ha hv hza' hry1, ← hroot u b _ zb hu hb hrx1 hzb']
    constructor <;> intro h <;> omega
  · rw [kk_push, List.mem_append, List.mem_singleton] at hk
    rcases hk with hk | rfl
    · obtain ⟨q, hq, e⟩ := hin k hk
      exact ⟨q, (take_succ_mem L hp q).mpr (Or.inl hq), e⟩
    · exact ⟨L[p], (take_succ_mem L hp _).mpr (Or.inr rfl), rfl⟩
  · have hmono : ∀ w : T, ∀ e ∈ ((KK chosen).filter (fun j => decide (costOf edges j ≤ w))).map (endsOf edges),
        e ∈ ((KK (chosen.push (L[p]).2)).filter (fun j => decide (costOf edges j ≤ w))).map (endsOf edges) := by
      intro w e he
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp he
      rw [kk_push, List.filter_append, List.map_append]
      exact List.mem_append_left _ (List.mem_map_of_mem hj)
    rcases (take_succ_mem L hp q).mp hq with hq | rfl
    · exact Conn.mono (hcyc q hq) (hmono _)
    · rw [List.filter_eq_self.mpr (fun k hk => by
        rw [kk_push, List.mem_append, List.mem_singleton] at hk
        rcases hk with hk | rfl
        · simpa using chosen_le edges L hL hLm p hp chosen hin k hk
        · simp), hK']
      exact Conn.edge (Or.inl (List.mem_append_right _ (List.mem_singleton_self _)))
  · rw [htot, kk_push, List.map_append, List.sum_append]; simp [i]

end Step

theorem sorted_facts (edges : Array (Int × Int × T)) (r : Array (T × Int)) (hr1 : r.size = edges.size)
    (hr2 : ∀ k < edges.size, r[k]! = (costOf edges k, (k : Int))) :
    (sortLex r).toList.length = edges.size ∧ (sortLex r).toList.Pairwise (fun a b => a.1 ≤ b.1) ∧
    (∀ q ∈ (sortLex r).toList, 0 ≤ q.2 ∧ q.2 < edges.size ∧ q.1 = costOf edges q.2.toNat) ∧
    (∀ k < edges.size, ∃ q ∈ (sortLex r).toList, q.2.toNat = k) := by
  have hmem : ∀ q, q ∈ (sortLex r).toList ↔ ∃ k < edges.size, q = (costOf edges k, (k : Int)) := by
    intro q
    rw [mem_sortLex, Array.mem_toList_iff, Array.mem_iff_getElem]
    constructor
    · rintro ⟨k, hk, rfl⟩
      refine ⟨k, by omega, ?_⟩
      rw [← hr2 k (by omega), getElem!_pos r k hk]
    · rintro ⟨k, hk, rfl⟩
      refine ⟨k, by omega, ?_⟩
      rw [← hr2 k hk, getElem!_pos r k (by omega)]
  refine ⟨by rw [length_sortLex, hr1], sorted_firsts r, fun q hq => ?_, fun k hk => ?_⟩
  · obtain ⟨k, hk, rfl⟩ := (hmem q).mp hq
    simp; omega
  · exact ⟨_, (hmem _).mpr ⟨k, hk, rfl⟩, by simp⟩

theorem kruskal_spec (n : Int) (edges : Array (Int × Int × T)) (hn : 0 ≤ n) (hn2 : n < 2 ^ 31)
    (hm : edges.size < 2 ^ 31)
    (hE : ∀ i < edges.size, 0 ≤ edges[i]!.1 ∧ edges[i]!.1 < n ∧ 0 ≤ edges[i]!.2.1 ∧ edges[i]!.2.1 < n) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.kruskal n edges
    ⦃⇓ r c => ⌜(∀ x ∈ r.2.toList, 0 ≤ x) ∧
      IsMSF edges.size (endsOf edges) (costOf edges) (r.2.toList.map Int.toNat) ∧
      r.1 = ((r.2.toList.map Int.toNat).map (costOf edges)).sum ∧
      c ≤ t0 + 2 + n.toNat + 2 * edges.size + sortCost edges.size + edges.size * (8 + 4 * n.toNat.log2)⌝⦄ := by
  have hs := ds_same (n.toNat)
  have hu := ds_unite (n.toNat)
  mvcgen [cp.kruskal, ds_init, hs, hu]
  case inv1 =>
    exact ⇓⟨xs, ord⟩ c => ⌜ord.size = edges.size ∧
      (∀ k < xs.prefix.length, ord[k]! = (costOf edges k, (k : Int))) ∧ c = t0 + 1 + edges.size + xs.prefix.length⌝
  case inv2 =>
    rename_i s0 h0 m0 ord0 r s1 hfill ord ds ch0 s2 hinit
    exact ⇓⟨xs, b⟩ c => ⌜Inv n.toNat edges (sortLex r).toList xs.prefix.length b.1 b.2.1 b.2.2 ∧
      c ≤ s2 + xs.prefix.length * (8 + 4 * n.toNat.log2)⌝
  case vc1.step =>
    rename_i s0 h0 m0 ord0 pref cur suff hr b s1 hinv t2 c ord
    have hcur := range_cursor hr
    have hplen := range_prefix_length hr
    simp only [m0, size] at hplen hcur
    simp at hinv ⊢
    obtain ⟨h1, h2, h3⟩ := hinv
    refine ⟨by simp [ord, set, h1], fun k hk => ?_, by omega⟩
    simp only [ord]
    rw [getElemBang_set _ _ _ _ (by omega)]
    split
    · rename_i e
      simp only [c, t2, costOf, get, hcur]
      congr 1 <;> simp_all <;> omega
    · exact h2 k (by omega)
  case vc2.pre =>
    rename_i s0 h0 m0 ord0
    simp [ord0, m0, replicate, size]; omega
  case vc8.post.success.post.success.pre =>
    rename_i s0 h0 m0 ord0 r s1 hfill ord ds0 ch0 s2 hinit
    obtain ⟨hds, hroot, hc⟩ := hinit
    simp only [ch0]
    exact ⟨inv_init n.toNat edges _ ds0 hds hroot, by omega⟩
  case vc4.step.pre =>
    rename_i s0 h0 m0 ord0 r s1 hfill ord ds0 ch0 s2 hinit pref cur suff hr b ds ss tot ch s3 hinv i t4 u v c
    simp only [range_length, m0, size] at hfill
    obtain ⟨hr1, hr2, hs1⟩ := hfill
    obtain ⟨hlen, hpw, hLm, -⟩ := sorted_facts edges r hr1 (fun k hk => hr2 k (by simpa using hk))
    have hcur := range_cursor hr
    have hplen := range_prefix_length hr
    simp only [m0, size] at hplen hcur
    simp at hinv
    obtain ⟨hI, hc3⟩ := hinv
    have hp : pref.length < (sortLex r).toList.length := by rw [hlen]; omega
    have hq : (sortLex r)[cur.toNat]! = (sortLex r).toList[pref.length] := by
      rw [show cur.toNat = pref.length by omega, getElem!_pos _ _ (by simpa using hp)]; simp
    have hq2 := hLm _ (List.getElem_mem hp)
    have hEi := hE _ (by omega : ((sortLex r).toList[pref.length]).2.toNat < edges.size)
    have hu : u = (endsOf edges ((sortLex r).toList[pref.length]).2.toNat).1 := by
      simp only [u, t4, i, ord, get, hq, endsOf]; omega
    have hv : v = (endsOf edges ((sortLex r).toList[pref.length]).2.toNat).2 := by
      simp only [v, t4, i, ord, get, hq, endsOf]; omega
    refine ⟨trivial, hI.1, ?_⟩
    have := hEi
    simp only [endsOf] at hu hv
    omega
  case vc5.step.post.success.isTrue.pre =>
    rename_i s0 h0 m0 ord0 r s1 hfill ord ds0 ch0 s2 hinit pref cur suff hr b ds ss tot ch s3 hinv i t4 u v c r1 ds1 hns s4 hsame
    simp only [range_length, m0, size] at hfill
    obtain ⟨hr1, hr2, hs1⟩ := hfill
    obtain ⟨hlen, hpw, hLm, -⟩ := sorted_facts edges r hr1 (fun k hk => hr2 k (by simpa using hk))
    have hcur := range_cursor hr
    have hplen := range_prefix_length hr
    simp only [m0, size] at hplen hcur
    simp at hinv
    obtain ⟨hI, hc3⟩ := hinv
    have hp : pref.length < (sortLex r).toList.length := by rw [hlen]; omega
    have hq : (sortLex r)[cur.toNat]! = (sortLex r).toList[pref.length] := by
      rw [show cur.toNat = pref.length by omega, getElem!_pos _ _ (by simpa using hp)]; simp
    have hq2 := hLm _ (List.getElem_mem hp)
    have hEi := hE _ (by omega : ((sortLex r).toList[pref.length]).2.toNat < edges.size)
    have hu : u = (endsOf edges ((sortLex r).toList[pref.length]).2.toNat).1 := by
      simp only [u, t4, i, ord, get, hq, endsOf]; omega
    have hv : v = (endsOf edges ((sortLex r).toList[pref.length]).2.toNat).2 := by
      simp only [v, t4, i, ord, get, hq, endsOf]; omega
    obtain ⟨x, y, -, -, -, -, -, hds1, -, -⟩ := hsame
    refine ⟨trivial, hds1, ?_⟩
    have := hEi
    simp only [endsOf] at hu hv
    omega
  case vc7.step.post.success.isFalse =>
    rename_i s0 h0 m0 ord0 r s1 hfill ord ds0 ch0 s2 hinit pref cur suff hr b ds ss tot ch s3 hinv i t4 u v c r1 ds1 hns s4 hsame
    simp only [range_length, m0, size] at hfill
    obtain ⟨hr1, hr2, hs1⟩ := hfill
    obtain ⟨hlen, hpw, hLm, -⟩ := sorted_facts edges r hr1 (fun k hk => hr2 k (by simpa using hk))
    have hcur := range_cursor hr
    have hplen := range_prefix_length hr
    simp only [m0, size] at hplen hcur
    simp at hinv
    obtain ⟨hI, hc3⟩ := hinv
    have hp : pref.length < (sortLex r).toList.length := by rw [hlen]; omega
    have hq : (sortLex r)[cur.toNat]! = (sortLex r).toList[pref.length] := by
      rw [show cur.toNat = pref.length by omega, getElem!_pos _ _ (by simpa using hp)]; simp
    have hq2 := hLm _ (List.getElem_mem hp)
    have hEi := hE _ (by omega : ((sortLex r).toList[pref.length]).2.toNat < edges.size)
    have hu : u = (endsOf edges ((sortLex r).toList[pref.length]).2.toNat).1 := by
      simp only [u, t4, i, ord, get, hq, endsOf]; omega
    have hv : v = (endsOf edges ((sortLex r).toList[pref.length]).2.toNat).2 := by
      simp only [v, t4, i, ord, get, hq, endsOf]; omega
    obtain ⟨x, y, hxy, hrx, hry, hx0, hy0, hds1, hcomp, hc4⟩ := hsame
    have hns' : r1.1 = true := by simpa using hns
    rw [hns'] at hxy
    have exy : x = y := of_decide_eq_true hxy.symm
    subst exy
    have hu' : u.toNat = (endsOf edges ((sortLex r).toList[pref.length]).2.toNat).1 := by rw [hu]; simp
    have hv' : v.toNat = (endsOf edges ((sortLex r).toList[pref.length]).2.toNat).2 := by rw [hv]; simp
    rw [hu'] at hrx
    rw [hv'] at hry
    have hun : (endsOf edges ((sortLex r).toList[pref.length]).2.toNat).1 < n.toNat := by
      simp only [endsOf]; omega
    have hvn : (endsOf edges ((sortLex r).toList[pref.length]).2.toNat).2 < n.toNat := by
      simp only [endsOf]; omega
    have hconn := (hI.2.2.2.1 _ _ _ _ hun hvn hrx hry).mp rfl
    simp only [List.length_append, List.length_singleton]
    refine ⟨inv_step_same n.toNat edges _ hpw hLm _ hp ds ds1 tot ch hI hds1 hcomp hconn, ?_⟩
    rw [Nat.add_mul]; omega
  case vc6.step.post.success.isTrue.post.success =>
    rename_i s0 h0 m0 ord0 r s1 hfill ord ds0 ch0 s2 hinit pref cur suff hr b ds ss tot ch s3 hinv i t4 u v c r1 ds1 hns s4 hsame r2 ds2 tot2 s5 hunite ch2
    simp only [range_length, m0, size] at hfill
    obtain ⟨hr1, hr2, hs1⟩ := hfill
    obtain ⟨hlen, hpw, hLm, -⟩ := sorted_facts edges r hr1 (fun k hk => hr2 k (by simpa using hk))
    have hcur := range_cursor hr
    have hplen := range_prefix_length hr
    simp only [m0, size] at hplen hcur
    simp at hinv
    obtain ⟨hI, hc3⟩ := hinv
    have hp : pref.length < (sortLex r).toList.length := by rw [hlen]; omega
    have hq : (sortLex r)[cur.toNat]! = (sortLex r).toList[pref.length] := by
      rw [show cur.toNat = pref.length by omega, getElem!_pos _ _ (by simpa using hp)]; simp
    have hq2 := hLm _ (List.getElem_mem hp)
    have hEi := hE _ (by omega : ((sortLex r).toList[pref.length]).2.toNat < edges.size)
    have hu : u = (endsOf edges ((sortLex r).toList[pref.length]).2.toNat).1 := by
      simp only [u, t4, i, ord, get, hq, endsOf]; omega
    have hv : v = (endsOf edges ((sortLex r).toList[pref.length]).2.toNat).2 := by
      simp only [v, t4, i, ord, get, hq, endsOf]; omega
    obtain ⟨x, y, hxy, hrx, hry, hx0, hy0, hds1, hcomp, hc4⟩ := hsame
    obtain ⟨x', y', hrx', hry', hds2, hmap, hc5⟩ := hunite
    simp only [Bool.not_eq_true'] at hns
    rw [hns] at hxy
    have exy : x ≠ y := of_decide_eq_false hxy.symm
    have hu' : u.toNat = (endsOf edges ((sortLex r).toList[pref.length]).2.toNat).1 := by rw [hu]; simp
    have hv' : v.toNat = (endsOf edges ((sortLex r).toList[pref.length]).2.toNat).2 := by rw [hv]; simp
    rw [hu'] at hrx hrx'
    rw [hv'] at hry hry'
    have hun : (endsOf edges ((sortLex r).toList[pref.length]).2.toNat).1 < n.toNat := by
      simp only [endsOf]; omega
    have hvn : (endsOf edges ((sortLex r).toList[pref.length]).2.toNat).2 < n.toNat := by
      simp only [endsOf]; omega
    have hst := inv_step_unite n.toNat edges _ hpw hLm _ hp ds ds1 ds2 tot ch hI hun hvn x y hx0 hy0 exy hrx hry
      hds1 hcomp x' y' hrx' hry' hds2 hmap
    have hcq : c = costOf edges ((sortLex r).toList[pref.length]).2.toNat := by
      simp only [c, t4, i, ord, get, hq, costOf]
    have hiq : i = ((sortLex r).toList[pref.length]).2 := by simp only [i, ord, get, hq]
    simp only [tot2, ch2, hcq, hiq]
    simp only [List.length_append, List.length_singleton]
    refine ⟨hst, ?_⟩
    rw [Nat.add_mul]; omega
  case vc9.post.success.post.success.post.success =>
    rename_i s0 h0 m0 ord0 r s1 hfill ord ds0 ch0 s2 hinit b ss tot ch s3 hinv
    simp only [range_length, m0, size] at hfill hinv
    obtain ⟨hr1, hr2, hs1⟩ := hfill
    obtain ⟨hlen, hpw, hLm, hall⟩ := sorted_facts edges r hr1 (fun k hk => hr2 k (by simpa using hk))
    obtain ⟨hds, hc2⟩ := hinit
    simp at hinv
    obtain ⟨⟨-, hnn, hF, -, hin, hcyc, htot⟩, hc3⟩ := hinv
    have htake : (sortLex r).toList.take edges.size = (sortLex r).toList := by
      rw [List.take_of_length_le (by omega)]
    rw [htake] at hin hcyc
    refine ⟨hnn, ?_, htot, ?_⟩
    · apply msf_of_cycle n.toNat edges.size (endsOf edges) (costOf edges)
      · intro i hi
        have := hE i hi
        simp only [endsOf]; omega
      · intro k hk
        obtain ⟨q, hq, rfl⟩ := hin k hk
        have := hLm q hq
        omega
      · exact hF
      · intro i hi
        obtain ⟨q, hq, rfl⟩ := hall i hi
        exact hcyc q hq
    · rw [hr1] at hc2
      omega
  all_goals simp

end Proofs.Cpp.Kruskal
