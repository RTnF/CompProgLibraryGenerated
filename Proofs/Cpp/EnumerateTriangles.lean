import Proofs.Cpp.Gen.EnumerateTriangles
import Proofs.Math.TriMath
import Proofs.Cpp.MinimumArborescence
import Proofs.Cpp.OfflineDynamicConnectivity

/-! # `enumerate_triangles` (library/graph/enumerate_triangles.hpp)

`enumerate_triangles_spec`: the sets of the vertices of the result are the triangles of the graph, each once, in
`O(n + m sqrt m)` steps (`Proofs/Math/TriMath.lean`). -/

open Std.Do Proofs.Cpp Proofs.Cpp.Gen Proofs.Math.Triangles
open Proofs.Cpp.MinimumArborescence (rget rset rrep size_nat)
open Proofs.Cpp.EulerianTrail (range_at)
open Proofs.Cpp.OfflineDynamicConnectivity (push_get)

namespace Proofs.Cpp.EnumerateTriangles

/-- A vertex of the input. -/
def vx (a : Array Int) (e : Nat) : Nat := a[e]!.toNat

def ints (l : List Nat) : Array Int := (l.map (fun x : Nat => (x : Int))).toArray

def tri (x : Nat × Nat × Nat) : Array Int := ints [x.1, x.2.1, x.2.2]

theorem ints_push (l : List Nat) (x : Nat) : (ints l).push (x : Int) = ints (l ++ [x]) := by simp [ints]

/-- The triangles of `u`, `v` and the third vertices `l`. -/
def thr (f t : Nat → Nat) (m u v : Nat) (l : List Nat) : List (Nat × Nat × Nat) :=
  (l.filter fun w => decide (w ∈ L f t m m u)).map fun w => (u, v, w)

theorem cursor {l : List Nat} {pref suff : List Int} {cur : Int} (h : (ints l).toList = pref ++ cur :: suff) :
    ∃ (p s : List Nat) (c : Nat), l = p ++ c :: s ∧ pref = p.map (fun x : Nat => (x : Int)) ∧ cur = (c : Int) := by
  have h : l.map (fun x : Nat => (x : Int)) = pref ++ cur :: suff := by simpa [ints] using h
  obtain ⟨p, q, rfl, h1, h2⟩ := List.map_eq_append_iff.mp h
  obtain ⟨c, s, rfl, h3, _⟩ := List.map_eq_cons_iff.mp h2
  exact ⟨p, s, c, rfl, h1.symm, h3.symm⟩

def nats (l : List Int) : List Nat := l.map Int.toNat

theorem nats_map (p : List Nat) : nats (p.map (fun x : Nat => (x : Int))) = p := by
  unfold nats; rw [List.map_map]; simp [Function.comp_def]

theorem nats_append (l : List Int) (x : Nat) : nats (l ++ [(x : Int)]) = nats l ++ [x] := by simp [nats]

theorem nats_ints (l : List Nat) : nats (ints l).toList = l := nats_map l

theorem sum_split (l : List Nat) (g : Nat → Nat) : (l.map fun v => 1 + 5 * g v).sum = l.length + 5 * (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega

theorem tri_eq (u v w : Nat) : set (set (replicate 3 (u : Int)) 1 (v : Int)) 2 (w : Int) = tri (u, v, w) := by
  simp [set, replicate, tri, ints, Array.setIfInBounds]
  rfl

variable {from_ to_ : Array Int} {n m : Nat}

theorem enumerate_triangles_spec (hf : from_.size = m) (ht : to_.size = m)
    (hp : ∀ e < m, 0 ≤ from_[e]! ∧ 0 ≤ to_[e]!) (hG : Simple (vx from_) (vx to_) m n) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.enumerate_triangles (n : Int) from_ to_
    ⦃⇓ r c => ⌜∃ T : List (Nat × Nat × Nat), r.toList = T.map tri ∧ (T.map key).Nodup ∧
      (∀ S, S ∈ T.map key ↔ Triangle (vx from_) (vx to_) m S) ∧
      c ≤ t0 + 1 + 5 * n + 7 * m + 10 * (m * Nat.sqrt (2 * m))⌝⦄ := by
  generalize ef : vx from_ = f at hG ⊢
  generalize et : vx to_ = t at hG ⊢
  have hz : size from_ = (m : Int) := size_nat hf
  have hr1 : ∀ {pref suff : List Int} {cur : Int}, range 0 (size from_) = pref ++ cur :: suff →
      cur = (pref.length : Int) ∧ pref.length < m ∧ get from_ cur = (f pref.length : Int) ∧ get to_ cur = (t pref.length : Int) ∧
        f pref.length < n ∧ t pref.length < n := fun {pref suff cur} e => by
    rw [hz] at e
    have h1 := range_at e
    rw [Int.toNat_natCast] at h1
    have h2 := hp _ h1.2
    refine ⟨h1.1, h1.2, ?_, ?_, hG.lt _ h1.2⟩
    · rw [h1.1, rget, ← ef]; unfold vx; omega
    · rw [h1.1, rget, ← et]; unfold vx; omega
  have hr2 : ∀ {pref suff : List Int} {cur : Int}, range 0 (n : Int) = pref ++ cur :: suff →
      cur = (pref.length : Int) ∧ pref.length < n := fun {pref suff cur} e => by
    simpa using range_at e
  have hlen : (range 0 (size from_)).length = m := by rw [range_length, hz]; simp
  have hlen2 : (range 0 (n : Int)).length = n := by rw [range_length]; simp
  mvcgen [cp.enumerate_triangles]
  case inv1 =>
    exact ⇓⟨xs, dg⟩ c => ⌜dg.size = n ∧ (∀ v < n, dg[v]! = (deg f t xs.prefix.length v : Int)) ∧ c ≤ t0 + 1 + n + xs.prefix.length⌝
  case inv2 =>
    exact ⇓⟨xs, out⟩ c => ⌜out.size = n ∧ (∀ v < n, out[v]! = ints (L f t m xs.prefix.length v)) ∧
      c ≤ t0 + 1 + 2 * n + m + 2 * xs.prefix.length⌝
  case inv3 =>
    exact ⇓⟨xs, res, mk⟩ c => ⌜mk.size = n ∧ (∀ w < n, mk[w]! < (xs.prefix.length : Int)) ∧
      res.toList = (tris f t m xs.prefix.length).map tri ∧ c ≤ t0 + 1 + 3 * n + 3 * m + steps f t m xs.prefix.length ∧
      res.size ≤ steps f t m xs.prefix.length⌝
  case inv4 =>
    rename_i s0 h0 m0 t1 dg0 dg t2 s1 h1 out0 out res0 t3 s2 h2 mk0 pref cur suff hr q res mk s3 hI
    exact ⇓⟨xs, mk'⟩ c => ⌜mk'.size = n ∧ (∀ w < n, (mk'[w]! = (pref.length : Int) ∧ w ∈ nats xs.prefix) ∨
      (mk'[w]! < (pref.length : Int) ∧ w ∉ nats xs.prefix)) ∧ c ≤ s3 + 1 + xs.prefix.length⌝
  case inv5 =>
    rename_i s0 h0 m0 t1 dg0 dg t2 s1 h1 out0 out res0 t3 s2 h2 mk0 pref cur suff hr q res mk s3 hI mk2 s4 h4
    exact ⇓⟨xs, res'⟩ c => ⌜res'.toList = (tris f t m pref.length ++ (nats xs.prefix).flatMap (third f t m pref.length)).map tri ∧
      c ≤ s4 + ((nats xs.prefix).map fun v => 1 + 5 * (L f t m m v).length).sum ∧
      res'.size ≤ steps f t m pref.length + ((nats xs.prefix).map fun v => 1 + 5 * (L f t m m v).length).sum⌝
  case inv6 =>
    rename_i s0 h0 m0 t1 dg0 dg t2 s1 h1 out0 out res0 t3 s2 h2 mk0 pref cur suff hr q res mk s3 hI mk2 s4 h4 p2 c2 sf2 hr2' res5 s5 h5
    exact ⇓⟨xs, res'⟩ c => ⌜res'.toList = (tris f t m pref.length ++ (nats p2).flatMap (third f t m pref.length) ++
      thr f t m pref.length c2.toNat (nats xs.prefix)).map tri ∧
      c ≤ s5 + 1 + 5 * xs.prefix.length ∧ res'.size ≤ res5.size + xs.prefix.length⌝
  case vc1.step =>
    rename_i s0 h0 m0 t1 dg0 pref cur suff hr b s1 hI dg1 dg2
    obtain ⟨a1, a2, a3⟩ := hI
    have a3 : s1 ≤ t0 + 1 + n + pref.length := a3
    obtain ⟨rfl, hk, g1, g2, l1, l2⟩ := hr1 hr
    have hg : ∀ {a : Array Int} {i : Nat} (_ : i < a.size) (v : Nat), (set a (i : Int) (get a (i : Int) + 1))[v]! = a[v]! + if i = v then 1 else 0 :=
      fun {a i} hi v => by
        rw [rset hi, rget]
        by_cases e : v = i
        · subst e; simp
        · rw [ite_eq_right e, ite_eq_right (fun h => e h.symm)]; omega
    have e1 : dg1 = set b (f pref.length : Int) (get b (f pref.length : Int) + 1) := by show set b (get from_ _) _ = _; rw [g1]
    have e2 : dg2 = set dg1 (t pref.length : Int) (get dg1 (t pref.length : Int) + 1) := by show set dg1 (get to_ _) _ = _; rw [g2]
    have s1' : dg1.size = n := by rw [e1]; simpa using a1
    refine ⟨by rw [e2]; simpa using s1', fun v hv => ?_, by simp only [List.length_append, List.length_singleton]; omega⟩
    simp only [List.length_append, List.length_singleton, deg]
    rw [e2, hg (by rw [s1']; exact l2), e1, hg (by rw [a1]; exact l1), a2 v hv]
    push_cast; rfl
  case vc2.pre =>
    rename_i s0 h0 m0 t1 dg0
    exact ⟨by simp [dg0, t1, replicate], fun v hv => by
      show (replicate (n : Int) (0 : Int))[v]! = _
      rw [rrep hv]; simp [deg], by simp [t1]; omega⟩
  case vc3.step.isTrue =>
    rename_i s0 h0 m0 t1 dg0 dg t2 s1 h1 out0 pref cur suff hr b s2 hI a b' hc out1
    obtain ⟨a1, a2, a3⟩ := hI
    have a3 : s2 ≤ t0 + 1 + 2 * n + m + 2 * pref.length := a3
    obtain ⟨rfl, hk, g1, g2, l1, l2⟩ := hr1 hr
    obtain ⟨d1, d2, d3⟩ := h1
    simp only [m0, hlen] at d2
    have hl : Lt f t m (f pref.length) (t pref.length) := by
      simp only [a, b', g1, g2, rget, d2 _ l1, d2 _ l2, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
      unfold Lt; omega
    have eo : out1 = set b (f pref.length : Int) ((get b (f pref.length : Int)).push (t pref.length : Int)) := by
      show set b (get from_ _) ((get b (get from_ _)).push (get to_ _)) = _; rw [g1, g2]
    refine ⟨by rw [eo]; simpa using a1, fun v hv => ?_, by simp only [List.length_append, List.length_singleton]; omega⟩
    simp only [List.length_append, List.length_singleton, L, src, dst, ite_eq_left hl]
    rw [eo, push_get (by rw [a1]; exact l1)]
    by_cases e : v = f pref.length
    · subst e; rw [ite_eq_left rfl, ite_eq_left rfl, a2 _ hv, ints_push]
    · rw [ite_eq_right e, ite_eq_right (fun h => e h.symm), a2 _ hv, List.append_nil]
  case vc4.step.isFalse =>
    rename_i s0 h0 m0 t1 dg0 dg t2 s1 h1 out0 pref cur suff hr b s2 hI a b' hc out1
    obtain ⟨a1, a2, a3⟩ := hI
    have a3 : s2 ≤ t0 + 1 + 2 * n + m + 2 * pref.length := a3
    obtain ⟨rfl, hk, g1, g2, l1, l2⟩ := hr1 hr
    obtain ⟨d1, d2, d3⟩ := h1
    simp only [m0, hlen] at d2
    have hl : ¬ Lt f t m (f pref.length) (t pref.length) := by
      simp only [a, b', g1, g2, rget, d2 _ l1, d2 _ l2, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
      unfold Lt; omega
    have eo : out1 = set b (t pref.length : Int) ((get b (t pref.length : Int)).push (f pref.length : Int)) := by
      show set b (get to_ _) ((get b (get to_ _)).push (get from_ _)) = _; rw [g1, g2]
    refine ⟨by rw [eo]; simpa using a1, fun v hv => ?_, by simp only [List.length_append, List.length_singleton]; omega⟩
    simp only [List.length_append, List.length_singleton, L, src, dst, ite_eq_right hl]
    rw [eo, push_get (by rw [a1]; exact l2)]
    by_cases e : v = t pref.length
    · subst e; rw [ite_eq_left rfl, ite_eq_left rfl, a2 _ hv, ints_push]
    · rw [ite_eq_right e, ite_eq_right (fun h => e h.symm), a2 _ hv, List.append_nil]
  case vc5.post.success.pre =>
    rename_i s0 h0 m0 t1 dg0 dg t2 s1 h1 out0
    obtain ⟨d1, d2, d3⟩ := h1
    simp only [m0, hlen] at d3
    exact ⟨by simp [out0, t2, replicate], fun v hv => by
      show (replicate (n : Int) (([] : List Int).toArray))[v]! = _
      simp [replicate, hv, L, ints], by simp [t2]; omega⟩
  case vc17.post.success.post.success.pre =>
    rename_i s0 h0 m0 t1 dg0 dg t2 s1 h1 out0 out res0 t3 s2 h2 mk0
    obtain ⟨d1, d2, d3⟩ := h2
    simp only [m0, hlen] at d3
    exact ⟨by simp [mk0, t3, replicate], fun v hv => by
      show (replicate (n : Int) (-1 : Int))[v]! < _
      rw [rrep hv]; simp, by simp [res0, tris], by simp [t3, steps]; omega, by simp [res0]⟩
  case vc18.post.success.post.success.post.success =>
    rename_i s0 h0 m0 t1 dg0 dg t2 s1 h1 out0 out res0 t3 s2 h2 mk0 r res s3 hI
    obtain ⟨a1, a2, a3, a4, a5⟩ := hI
    simp only [hlen2] at a3 a4 a5
    have hb := steps_le hG
    refine ⟨tris f t m n, a3, tris_nodup hG n, mem_tris hG, ?_⟩
    have a4 : s3 ≤ t0 + 1 + 3 * n + 3 * m + steps f t m n := a4
    have a5 : res.size ≤ steps f t m n := a5
    omega
  case vc7.step.pre =>
    rename_i s0 h0 m0 t1 dg0 dg t2 s1 h1 out0 out res0 t3 s2 h2 mk0 pref cur suff hr q res mk s3 hI
    obtain ⟨a1, a2, a3, a4, a5⟩ := hI
    exact ⟨a1, fun w hw => Or.inr ⟨a2 w hw, by simp [nats]⟩, by simp⟩
  case vc13.step.post.success.pre =>
    rename_i s0 h0 m0 t1 dg0 dg t2 s1 h1 out0 out res0 t3 s2 h2 mk0 pref cur suff hr q res mk s3 hI mk2 s4 h4
    obtain ⟨a1, a2, a3, a4, a5⟩ := hI
    refine ⟨?_, by simp [nats], by simp [nats]; exact a5⟩
    rw [show res.toList = _ from a3]; simp [nats]
  case vc6.step =>
    rename_i s0 h0 m0 t1 dg0 dg t2 s1 h1 out0 out res0 t3 s2 h2 mk0 pref cur suff hr q res mk s3 hI p2 c2 sf2 hr2' b s5 h5 mk2
    obtain ⟨rfl, hk⟩ := hr2 hr
    obtain ⟨d1, d2, d3⟩ := h2
    simp only [m0, hlen] at d2
    have ho : ∀ u < n, get out (u : Int) = ints (L f t m m u) := fun u hu => by rw [get_eq, Int.toNat_natCast]; exact d2 u hu
    obtain ⟨y1, y2, y3⟩ := h5
    rw [ho _ hk] at hr2'
    obtain ⟨p, sf, c, el, rfl, rfl⟩ := cursor hr2'
    have hcm : c ∈ L f t m m pref.length := by rw [el]; simp
    have hcn : c < n := (adj_lt hG ((mem_L hG).mp hcm).1).2
    have y2 : ∀ w < n, (b[w]! = (pref.length : Int) ∧ w ∈ nats (p.map (fun x : Nat => (x : Int)))) ∨
      (b[w]! < (pref.length : Int) ∧ w ∉ nats (p.map (fun x : Nat => (x : Int)))) := y2
    have y3 : s5 ≤ s3 + 1 + (p.map (fun x : Nat => (x : Int))).length := y3
    refine ⟨by simpa [mk2] using y1, fun w hw => ?_, by simp only [List.length_append, List.length_singleton]; omega⟩
    have hy := y2 w hw
    rw [nats_map] at hy
    simp only [nats_append, nats_map]
    show (_ ∧ _) ∨ (_ ∧ _)
    have em : mk2[w]! = if w = c then (pref.length : Int) else b[w]! := rset (by rw [y1]; exact hcn) w
    rw [em]
    by_cases e : w = c
    · left; simp [e]
    · rw [ite_eq_right e]
      simp only [List.mem_append, List.mem_singleton, e, or_false]
      exact hy
  case vc8.step.isTrue =>
    rename_i s0 h0 m0 t1 dg0 dg t2 s1 h1 out0 out res0 t3 s2 h2 mk0 pref cur suff hr q res mk s3 hI mk2 s4 h4 p2 c2 sf2 hr2' res5 s5 h5 p3 c3 sf3 hr3 b6 s6 h6 hc ta tb tc res'
    obtain ⟨rfl, hk⟩ := hr2 hr
    obtain ⟨d1, d2, d3⟩ := h2
    simp only [m0, hlen] at d2
    have ho : ∀ u < n, get out (u : Int) = ints (L f t m m u) := fun u hu => by rw [get_eq, Int.toNat_natCast]; exact d2 u hu
    rw [ho _ hk] at hr2'
    obtain ⟨p, sf, c, el, rfl, rfl⟩ := cursor hr2'
    have hcm : c ∈ L f t m m pref.length := by rw [el]; simp
    have hcn : c < n := (adj_lt hG ((mem_L hG).mp hcm).1).2
    rw [ho c hcn] at hr3
    obtain ⟨p', sf', w, el', rfl, rfl⟩ := cursor hr3
    have hwm : w ∈ L f t m m c := by rw [el']; simp
    have hwn : w < n := (adj_lt hG ((mem_L hG).mp hwm).1).2
    obtain ⟨k1, k2, k3⟩ := h4
    simp only [ho _ hk, nats_ints] at k2
    obtain ⟨y1, y2, y3⟩ := h6
    have y1 : _ = List.map tri (_ ++ thr f t m pref.length c (nats (p'.map (fun x : Nat => (x : Int))))) := y1
    have y2 : s6 ≤ s5 + 1 + 5 * (p'.map (fun x : Nat => (x : Int))).length := y2
    have y3 : _ ≤ res5.size + (p'.map (fun x : Nat => (x : Int))).length := y3
    rw [nats_map] at y1
    have hc : (get mk2 (w : Int) = (pref.length : Int)) := of_decide_eq_true hc
    rw [rget] at hc
    have hwL : w ∈ L f t m m pref.length := by
      rcases k2 w hwn with ⟨x1, x2⟩ | ⟨x1, x2⟩
      · exact x2
      · rw [hc] at x1; exact absurd x1 (lt_irrefl _)
    have ht : thr f t m pref.length c (p' ++ [w]) = thr f t m pref.length c p' ++ [(pref.length, c, w)] := by
      simp [thr, hwL]
    have hres : res' = b6.push (tri (pref.length, c, w)) := by rw [← tri_eq]
    simp only [nats_append, nats_map, Int.toNat_natCast, List.length_append, List.length_singleton]
    rw [nats_map] at y1
    refine ⟨?_, by show s6 + 1 + 3 + 1 ≤ _; omega, by rw [hres, Array.size_push]; omega⟩
    rw [hres, Array.toList_push, y1, ht, ← List.append_assoc, List.map_append (l₁ := _ ++ thr f t m pref.length c p')]
    rfl
  case vc9.step.isFalse =>
    rename_i s0 h0 m0 t1 dg0 dg t2 s1 h1 out0 out res0 t3 s2 h2 mk0 pref cur suff hr q res mk s3 hI mk2 s4 h4 p2 c2 sf2 hr2' res5 s5 h5 p3 c3 sf3 hr3 b6 s6 h6 hc
    obtain ⟨rfl, hk⟩ := hr2 hr
    obtain ⟨d1, d2, d3⟩ := h2
    simp only [m0, hlen] at d2
    have ho : ∀ u < n, get out (u : Int) = ints (L f t m m u) := fun u hu => by rw [get_eq, Int.toNat_natCast]; exact d2 u hu
    rw [ho _ hk] at hr2'
    obtain ⟨p, sf, c, el, rfl, rfl⟩ := cursor hr2'
    have hcm : c ∈ L f t m m pref.length := by rw [el]; simp
    have hcn : c < n := (adj_lt hG ((mem_L hG).mp hcm).1).2
    rw [ho c hcn] at hr3
    obtain ⟨p', sf', w, el', rfl, rfl⟩ := cursor hr3
    have hwm : w ∈ L f t m m c := by rw [el']; simp
    have hwn : w < n := (adj_lt hG ((mem_L hG).mp hwm).1).2
    obtain ⟨k1, k2, k3⟩ := h4
    simp only [ho _ hk, nats_ints] at k2
    obtain ⟨y1, y2, y3⟩ := h6
    have y1 : _ = List.map tri (_ ++ thr f t m pref.length c (nats (p'.map (fun x : Nat => (x : Int))))) := y1
    have y2 : s6 ≤ s5 + 1 + 5 * (p'.map (fun x : Nat => (x : Int))).length := y2
    have y3 : _ ≤ res5.size + (p'.map (fun x : Nat => (x : Int))).length := y3
    rw [nats_map] at y1
    have hc : ¬ (get mk2 (w : Int) = (pref.length : Int)) := fun h => hc (decide_eq_true h)
    rw [rget] at hc
    have hwL : ¬ w ∈ L f t m m pref.length := by
      rcases k2 w hwn with ⟨x1, x2⟩ | ⟨x1, x2⟩
      · exact absurd x1 hc
      · exact x2
    have ht : thr f t m pref.length c (p' ++ [w]) = thr f t m pref.length c p' ++ [] := by
      simp [thr, hwL]
    simp only [nats_append, nats_map, Int.toNat_natCast, List.length_append, List.length_singleton]
    rw [nats_map] at y1
    refine ⟨?_, by omega, by omega⟩
    rw [y1, ht, List.append_nil]
  case vc10.step.pre =>
    rename_i s0 h0 m0 t1 dg0 dg t2 s1 h1 out0 out res0 t3 s2 h2 mk0 pref cur suff hr q res mk s3 hI mk2 s4 h4 p2 c2 sf2 hr2' res5 s5 h5
    obtain ⟨y1, y2, y3⟩ := h5
    refine ⟨?_, by simp, by simp⟩
    rw [y1]; simp [nats, thr]
  case vc11.step.post.success =>
    rename_i s0 h0 m0 t1 dg0 dg t2 s1 h1 out0 out res0 t3 s2 h2 mk0 pref cur suff hr q res mk s3 hI mk2 s4 h4 p2 c2 sf2 hr2' res5 s5 h5 r6 s6 h6
    obtain ⟨rfl, hk⟩ := hr2 hr
    obtain ⟨d1, d2, d3⟩ := h2
    simp only [m0, hlen] at d2
    have ho : ∀ u < n, get out (u : Int) = ints (L f t m m u) := fun u hu => by rw [get_eq, Int.toNat_natCast]; exact d2 u hu
    rw [ho _ hk] at hr2'
    obtain ⟨p, sf, c, el, rfl, rfl⟩ := cursor hr2'
    have hcm : c ∈ L f t m m pref.length := by rw [el]; simp
    have hcn : c < n := (adj_lt hG ((mem_L hG).mp hcm).1).2
    obtain ⟨x1, x2, x3⟩ := h5
    obtain ⟨y1, y2, y3⟩ := h6
    simp only [ho _ hcn, nats_ints, Int.toNat_natCast] at y1 y2 y3
    have el2 : (ints (L f t m m c)).toList.length = (L f t m m c).length := by simp [ints]
    rw [el2] at y2 y3
    have x2 : s5 ≤ s4 + ((nats (p.map (fun x : Nat => (x : Int)))).map fun v => 1 + 5 * (L f t m m v).length).sum := x2
    have x3 : res5.size ≤ steps f t m pref.length + ((nats (p.map (fun x : Nat => (x : Int)))).map fun v => 1 + 5 * (L f t m m v).length).sum := x3
    rw [nats_map] at y1 x2 x3
    simp only [nats_append, nats_map, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    refine ⟨?_, by omega, by omega⟩
    rw [y1, List.flatMap_append, List.flatMap_singleton]
    simp [thr, third]
  case vc14.step.post.success.post.success =>
    rename_i s0 h0 m0 t1 dg0 dg t2 s1 h1 out0 out res0 t3 s2 h2 mk0 pref cur suff hr q res mk s3 hI mk2 s4 h4 res5 s5 h5
    obtain ⟨a1, a2, a3, a4, a5⟩ := hI
    obtain ⟨rfl, hk⟩ := hr2 hr
    obtain ⟨d1, d2, d3⟩ := h2
    simp only [m0, hlen] at d2
    have ho : ∀ u < n, get out (u : Int) = ints (L f t m m u) := fun u hu => by rw [get_eq, Int.toNat_natCast]; exact d2 u hu
    obtain ⟨k1, k2, k3⟩ := h4
    obtain ⟨y1, y2, y3⟩ := h5
    simp only [ho _ hk, nats_ints, sum_split] at k2 k3 y1 y2 y3
    have el2 : (ints (L f t m m pref.length)).toList.length = (L f t m m pref.length).length := by simp [ints]
    rw [el2] at k3
    have a4 : s3 ≤ t0 + 1 + 3 * n + 3 * m + steps f t m pref.length := a4
    simp only [List.length_append, List.length_singleton, steps]
    refine ⟨k1, fun w hw => ?_, ?_, by omega, by omega⟩
    · rcases k2 w hw with ⟨x, _⟩ | ⟨x, _⟩ <;> push_cast <;> omega
    · rw [y1]; rfl
  all_goals exact ExceptConds.entails_false

end Proofs.Cpp.EnumerateTriangles
