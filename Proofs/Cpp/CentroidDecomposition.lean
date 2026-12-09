import Proofs.Cpp.CentroidDecomposition.Spec
import Proofs.Cpp.Gen.CentroidDecomposition

open Std.Do Proofs.Cpp Proofs.Cpp.Gen Proofs.HldMath Proofs.CentroidMath

namespace Proofs.Cpp.CentroidDecomposition

abbrev St9 := Array Int × Array Int × Array Int × Array Int × Array Int × Array Int × Array Int × Array Int × Array Int

/-- The main loop state `(par, dep, removed, bp, sz, que, st, sp, sd)` after cost `c`, with budget `B`. -/
def MainI (n : Nat) (p : Nat → Nat) (head target : Array Int) (B : Nat) (b : St9) (c : Nat) : Prop :=
  Adj n p head target ∧ b.2.2.2.1.size = n ∧ b.2.2.2.2.1.size = n ∧ b.2.2.2.2.2.1.size = n ∧
  ∃ comp up lev, MInv n p b.1 b.2.1 b.2.2.1 b.2.2.2.2.2.2.1 b.2.2.2.2.2.2.2.1 b.2.2.2.2.2.2.2.2 comp up lev ∧
    c + pot n n.log2 head b.2.2.1 lev ≤ B

open Classical in
theorem centroid_decomposition_spec (N : Nat) (p d : Nat → Nat) (edges : Array (Int × Int))
    (E : TreeEdges N p d edges) (hn : N < 2 ^ 30) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.centroid_decomposition N edges
    ⦃⇓ r c => ⌜CDPost N p r.1 r.2 ∧ c ≤ t0 + 20 * (N + edges.size) * (N.log2 + 2)⌝⦄ := by
  have T := E.rooted
  have fs := @find_spec' N p d E.rooted hn
  mvcgen [cp.centroid_decomposition, Proofs.Cpp.CsrBuild.csr_build_spec, fs]
  case inv1 =>
    rename_i s0 h0 nI mI t1 fr1 t2 to1
    exact ⇓⟨xs, fa⟩ c => ⌜fa.1.size = 2 * edges.size ∧ fa.2.size = 2 * edges.size ∧
      (∀ e < xs.prefix.length, fa.1[2 * e]! = edges[e]!.1 ∧ fa.2[2 * e]! = edges[e]!.2 ∧
        fa.1[2 * e + 1]! = edges[e]!.2 ∧ fa.2[2 * e + 1]! = edges[e]!.1) ∧
      c = t0 + 1 + 4 * edges.size + xs.prefix.length⌝
  case vc1.step =>
    rename_i s0 h0 nI mI t1 fr1 t2 to1 pref cur suff hr b fa ta s hinv f1 tt1 f2 tt2
    simp only [fa, ta, f1, tt1, f2, tt2, mI] at hinv hr ⊢
    obtain ⟨h1, h2, h3, h4⟩ := hinv
    have hc : cur = pref.length := by simpa using range_cursor hr
    have hl : (range 0 (size edges)).length = pref.length + 1 + suff.length := by rw [hr]; simp; omega
    rw [range_length] at hl
    simp only [size] at hl
    subst hc
    refine ⟨by simp [h1], by simp [h2], fun e he => ?_, by simp; omega⟩
    simp only [List.length_append, List.length_singleton] at he
    simp (disch := (simp; omega)) only [getElemBang_set]
    by_cases hep : e < pref.length
    · have := h3 e hep
      simp only [show ¬ 2 * e = (2 * (pref.length : Int) + 1).toNat by omega,
        show ¬ 2 * e = (2 * (pref.length : Int)).toNat by omega,
        show ¬ 2 * e + 1 = (2 * (pref.length : Int) + 1).toNat by omega,
        show ¬ 2 * e + 1 = (2 * (pref.length : Int)).toNat by omega, if_false]
      exact this
    · have he' : e = pref.length := by omega
      subst he'
      simp only [show 2 * pref.length = (2 * (pref.length : Int)).toNat by omega,
        show 2 * pref.length + 1 = (2 * (pref.length : Int) + 1).toNat by omega, if_true, if_false]
      simp [get]
      refine ⟨fun h => by omega, fun h => by omega, fun h => absurd ?_ h, fun h => absurd ?_ h⟩ <;> omega
  case vc2.pre =>
    rename_i s0 h0 nI mI t1 fr1 t2 to1
    simp [fr1, to1, t1, t2, mI, size, h0, replicate]
    omega
  case vc3.hn =>
    rename_i s0 h0 nI mI t1 fr1 t2 to1 rC fr toA t3 s1 hcopy head1 t4 target1 pos
    simp only [nI]; omega
  case vc4.hto =>
    rename_i s0 h0 nI mI t1 fr1 t2 to1 rC fr toA t3 s1 hcopy head1 t4 target1 pos
    obtain ⟨a1, a2, -⟩ := hcopy; simp only [fr, toA]; omega
  case vc5.ht =>
    rename_i s0 h0 nI mI t1 fr1 t2 to1 rC fr toA t3 s1 hcopy head1 t4 target1 pos
    obtain ⟨a1, a2, -⟩ := hcopy; simp [fr, target1, t4, mI, size, replicate]; omega
  case vc6.hh =>
    rename_i s0 h0 nI mI t1 fr1 t2 to1 rC fr toA t3 s1 hcopy head1 t4 target1 pos
    simp [head1, t3, nI, replicate]
  case vc7.hh0 =>
    rename_i s0 h0 nI mI t1 fr1 t2 to1 rC fr toA t3 s1 hcopy head1 t4 target1 pos
    intro k
    simp only [head1, t3, replicate]
    by_cases hk : k < (nI + 1).toNat
    · rw [getElem!_pos _ _ (by simpa using hk)]; simp
    · rw [getElem!_neg _ _ (by simpa using hk)]; rfl
  case vc8.hp =>
    rename_i s0 h0 nI mI t1 fr1 t2 to1 rC fr toA t3 s1 hcopy head1 t4 target1 pos
    simp [pos, nI, replicate]
  case vc9.hF =>
    rename_i s0 h0 nI mI t1 fr1 t2 to1 rC fr toA t3 s1 hcopy head1 t4 target1 pos
    obtain ⟨a1, a2, a3, -⟩ := hcopy
    simp only [range_length, mI, size, sub_zero, Int.toNat_natCast] at a3
    have R : Arcs edges fr toA := ⟨a1, a2, fun e he => ⟨(a3 e he).1, (a3 e he).2.1⟩,
      fun e he => ⟨(a3 e he).2.2.1, (a3 e he).2.2.2⟩⟩
    intro i hi
    obtain ⟨c, hc, -⟩ := arc_tedge E R i hi
    have := tedge_range T hc
    simp only [nI]; omega
  case vc10.inv =>
    rename_i s0 h0 nI mI t1 fr1 t2 to1 rC fr toA t3 s1 hcopy head1 t4 target1 pos rB head target s2 hcsr par0 dep0 rem0 bp0 sz0 que0 st00 sp00 sd00 st0 sp0 sd0
    exact ⟨fun b c => ⌜MainI N p head target (s2 + 6 * N + 3 + pot N N.log2 head rem0 (fun _ => 0)) b c⌝,
      fun b c => ⌜MainI N p head target (s2 + 6 * N + 3 + pot N N.log2 head rem0 (fun _ => 0) + 1) b c ∧
        b.2.2.2.2.2.2.1.size = 0⌝,
      fun b => alive N b.2.2.1⟩
  case vc11.step.isTrue =>
    rename_i s0 h0 nI mI t1 fr1 t2 to1 rC fr toA t3 s1 hcopy head1 t4 target1 pos rB head target s2 hcsr par0 dep0 rem0 bp0 sz0 que0 st00 sp00 sd00 st0 sp0 sd0 b parB ss6 depB ss5 remB ss4 bpB ss3 szB ss2' queB ss1 stB ss spB sdB sB hcont hcond
    simp only [parB, ss6, depB, ss5, remB, ss4, bpB, ss3, szB, ss2', queB, ss1, stB, ss, spB, sdB] at hcont hcond ⊢
    obtain ⟨hA, hb, hs, hq, comp, up, lev, hI, hc⟩ := hcont
    simp only [Bool.not_not, decide_eq_true_eq] at hcond
    exact ⟨⟨hA, hb, hs, hq, comp, up, lev, hI, by dsimp only; omega⟩, hcond⟩
  case vc12.A =>
    rename_i s0 h0 nI mI t1 fr1 t2 to1 rC fr toA t3 s1 hcopy head1 t4 target1 pos rB head target s2 hcsr par0 dep0 rem0 bp0 sz0 que0 st00 sp00 sd00 st0 sp0 sd0 b parB ss6 depB ss5 remB ss4 bpB ss3 szB ss2' queB ss1 stB ss spB sdB sB hcont hcond t pp dd stP spP sdP
    exact hcont.1
  case vc13.hrs =>
    rename_i s0 h0 nI mI t1 fr1 t2 to1 rC fr toA t3 s1 hcopy head1 t4 target1 pos rB head target s2 hcsr par0 dep0 rem0 bp0 sz0 que0 st00 sp00 sd00 st0 sp0 sd0 b parB ss6 depB ss5 remB ss4 bpB ss3 szB ss2' queB ss1 stB ss spB sdB sB hcont hcond t pp dd stP spP sdP
    obtain ⟨hA, hb, hs, hq, comp, up, lev, hI, hc⟩ := hcont
    exact hI.szrem
  case vc14.ht =>
    rename_i s0 h0 nI mI t1 fr1 t2 to1 rC fr toA t3 s1 hcopy head1 t4 target1 pos rB head target s2 hcsr par0 dep0 rem0 bp0 sz0 que0 st00 sp00 sd00 st0 sp0 sd0 b parB ss6 depB ss5 remB ss4 bpB ss3 szB ss2' queB ss1 stB ss spB sdB sB hcont hcond t pp dd stP spP sdP
    simp only [parB, ss6, depB, ss5, remB, ss4, bpB, ss3, szB, ss2', queB, ss1, stB, ss, spB, sdB, t] at hcont hcond ⊢
    obtain ⟨hA, hb, hs, hq, comp, up, lev, hI, hc⟩ := hcont
    simp only [Bool.not_not, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at hcond
    have := hI.ent (b.2.2.2.2.2.2.1.size - 1) (by omega)
    rw [back_get]; exact this
  case vc15.hb =>
    rename_i s0 h0 nI mI t1 fr1 t2 to1 rC fr toA t3 s1 hcopy head1 t4 target1 pos rB head target s2 hcsr par0 dep0 rem0 bp0 sz0 que0 st00 sp00 sd00 st0 sp0 sd0 b parB ss6 depB ss5 remB ss4 bpB ss3 szB ss2' queB ss1 stB ss spB sdB sB hcont hcond t pp dd stP spP sdP
    exact hcont.2.1
  case vc16.hs =>
    rename_i s0 h0 nI mI t1 fr1 t2 to1 rC fr toA t3 s1 hcopy head1 t4 target1 pos rB head target s2 hcsr par0 dep0 rem0 bp0 sz0 que0 st00 sp00 sd00 st0 sp0 sd0 b parB ss6 depB ss5 remB ss4 bpB ss3 szB ss2' queB ss1 stB ss spB sdB sB hcont hcond t pp dd stP spP sdP
    exact hcont.2.2.1
  case vc17.hq =>
    rename_i s0 h0 nI mI t1 fr1 t2 to1 rC fr toA t3 s1 hcopy head1 t4 target1 pos rB head target s2 hcsr par0 dep0 rem0 bp0 sz0 que0 st00 sp00 sd00 st0 sp0 sd0 b parB ss6 depB ss5 remB ss4 bpB ss3 szB ss2' queB ss1 stB ss spB sdB sB hcont hcond t pp dd stP spP sdP
    exact hcont.2.2.2.1
  case vc23.post.success.post.success.pre =>
    rename_i s0 h0 nI mI t1 fr1 t2 to1 rC fr toA t3 s1 hcopy head1 t4 target1 pos rB head target s2 hcsr par0 dep0 rem0 bp0 sz0 que0 st00 sp00 sd00 st0 sp0 sd0
    obtain ⟨a1, a2, a3, -⟩ := hcopy
    simp only [range_length, mI, size, sub_zero, Int.toNat_natCast] at a3
    have R : Arcs edges fr toA := ⟨a1, a2, fun e he => ⟨(a3 e he).1, (a3 e he).2.1⟩,
      fun e he => ⟨(a3 e he).2.2.1, (a3 e he).2.2.2⟩⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := hcsr
    have hA : Adj N p head target := adj_of_csr E R (by simpa [nI] using h1) (by simpa [nI] using h2)
      (by simpa using h3) h4
    have h00 : ∀ x : Nat, rem0[x]! = 0 := by
      intro x; simp only [rem0, replicate]
      by_cases hk : x < (nI).toNat
      · rw [getElem!_pos _ _ (by simpa using hk)]; simp
      · rw [getElem!_neg _ _ (by simpa using hk)]; rfl
    refine ⟨⟨hA, by simp [bp0, nI, replicate], by simp [sz0, nI, replicate], by simp [que0, nI, replicate],
      fun _ _ => False, fun _ => -1, fun _ => 0, ?_, ?_⟩, ?_⟩
    · simp only [st0, sp0, sd0, st00, sp00, sd00]
      exact minv_init T (by simp [par0, nI, replicate]) (by simp [dep0, nI, replicate])
        (by simp [rem0, nI, replicate]) h00
    · simp only [nI, Int.toNat_natCast]; omega
    · have := alive_le N rem0
      simp only [fuel]; omega
  case inv2 =>
    rename_i s0 h0 nI mI t1 fr1 t2 to1 rC fr toA t3 s1 hcopy head1 t4 target1 pos rB head target s2 hcsr par0 dep0 rem0 bp0 sz0 que0 st00 sp00 sd00 st0 sp0 sd0 b parB ss6 depB ss5 remB ss4 bpB ss3 szB ss2' queB ss1 stB ss spB sdB sB hcont hcond t pp dd stP spP sdP rF bpF szF queF cF parN depN remN sF hF
    exact ⇓⟨xs, bI⟩ c => ⌜bI.1.toList = stP.toList ++ pushL target remN (get bpF cF) t xs.prefix ∧
      bI.2.1.toList = spP.toList ++ List.replicate (pushL target remN (get bpF cF) t xs.prefix).length cF ∧
      bI.2.2.toList = sdP.toList ++ List.replicate (pushL target remN (get bpF cF) t xs.prefix).length (dd + 1) ∧
      c = sF + xs.prefix.length + 3 * (pushL target remN (get bpF cF) t xs.prefix).length⌝
  case vc18.step.isTrue =>
    rename_i s0 h0 nI mI t1 fr1 t2 to1 rC fr toA t3 s1 hcopy head1 t4 target1 pos rB head target s2 hcsr par0 dep0 rem0 bp0 sz0 que0 st00 sp00 sd00 st0 sp0 sd0 b parB ss6 depB ss5 remB ss4 bpB ss3 szB ss2' queB ss1 stB ss spB sdB sB hcont hcond t pp dd stP spP sdP rF bpF szF queF cF parN depN remN sF hF pref cur suff hr bI stI ssI spI sdI sI hinv w hcond stN spN sdN
    simp only [stI, ssI, spI, sdI, w, stN, spN, sdN] at hinv hcond ⊢
    obtain ⟨h1, h2, h3, h4⟩ := hinv
    have hc : get remN (get target cur) = 0 := by simpa using hcond
    simp only [pushL_append, hc, if_true, List.length_append, List.length_singleton, Array.toList_push, h1, h2, h3,
      List.replicate_succ', List.append_assoc]
    refine ⟨?_, trivial, trivial, by omega⟩
    congr 2
    by_cases hw : get target cur = get bpF cF <;> simp [hw]
  case vc19.step.isFalse =>
    rename_i s0 h0 nI mI t1 fr1 t2 to1 rC fr toA t3 s1 hcopy head1 t4 target1 pos rB head target s2 hcsr par0 dep0 rem0 bp0 sz0 que0 st00 sp00 sd00 st0 sp0 sd0 b parB ss6 depB ss5 remB ss4 bpB ss3 szB ss2' queB ss1 stB ss spB sdB sB hcont hcond t pp dd stP spP sdP rF bpF szF queF cF parN depN remN sF hF pref cur suff hr bI stI ssI spI sdI sI hinv w hcond
    simp only [stI, ssI, spI, sdI, w] at hinv hcond ⊢
    obtain ⟨h1, h2, h3, h4⟩ := hinv
    have hc : ¬ get remN (get target cur) = 0 := by simpa using hcond
    simp only [pushL_append, hc, if_false, List.append_nil, List.length_append, List.length_singleton]
    exact ⟨h1, h2, h3, by omega⟩
  case vc20.step.isFalse.post.success.pre =>
    rename_i s0 h0 nI mI t1 fr1 t2 to1 rC fr toA t3 s1 hcopy head1 t4 target1 pos rB head target s2 hcsr par0 dep0 rem0 bp0 sz0 que0 st00 sp00 sd00 st0 sp0 sd0 b parB ss6 depB ss5 remB ss4 bpB ss3 szB ss2' queB ss1 stB ss spB sdB sB hcont hcond t pp dd stP spP sdP rF bpF szF queF cF parN depN remN sF hF
    simp [pushL]
  case vc24.post.success.post.success.post.success =>
    rename_i s0 h0 nI mI t1 fr1 t2 to1 rC fr toA t3 s1 hcopy head1 t4 target1 pos rB head target s2 hcsr par0 dep0 rem0 bp0 sz0 que0 st00 sp00 sd00 st0 sp0 sd0 rW parW ssW depW sW hdone
    simp only [parW, ssW, depW] at hdone ⊢
    obtain ⟨⟨hA, hb, hs, hq, comp, up, lev, hI, hc⟩, h0'⟩ := hdone
    refine ⟨post_of_minv T hI h0', ?_⟩
    obtain ⟨a1, a2, a3, a4⟩ := hcopy
    obtain ⟨c1, c2, c3, c4, c5⟩ := hcsr
    have h00 : ∀ x : Nat, rem0[x]! = 0 := by
      intro x; simp only [rem0, replicate]
      by_cases hk : x < (nI).toNat
      · rw [getElem!_pos _ _ (by simpa using hk)]; simp
      · rw [getElem!_neg _ _ (by simpa using hk)]; rfl
    have hP := pot_init (head := head) h00 N.log2 (n := N)
    have hS := sum_deg hA.h0 hA.mono N (le_refl _)
    have hhd0 : head[0]! = 0 := by
      have := c2 0 (by omega); simp only [head] at this ⊢; rw [this]; rfl
    rw [hA.hn, hhd0] at hS
    have htsz : target.size = 2 * edges.size := by simp only [target]; rw [c3]; exact a1
    rw [htsz] at hS
    have hS' : ((List.range N).map (deg head)).sum = 2 * edges.size := by omega
    rw [hS'] at hP
    simp only [range_length, mI, size, sub_zero, Int.toNat_natCast] at a4
    simp only [t3, t4, nI, mI, size] at c5
    have hN := T.root_lt
    have k1 : (N.log2 + 1) * (3 * N + 2 * edges.size) ≤ (N.log2 + 1) * (3 * (N + edges.size)) :=
      Nat.mul_le_mul_left _ (by omega)
    have k2 : (N.log2 + 1) * (3 * (N + edges.size)) + 20 * (N + edges.size) ≤
        20 * (N + edges.size) * (N.log2 + 2) := by nlinarith
    simp only [Int.toNat_natCast] at c5
    rw [show (2 * (edges.size : Int)).toNat = 2 * edges.size by omega,
      show ((N : Int) + 1).toNat = N + 1 by omega] at c5
    have a1' : fr.size = 2 * edges.size := a1
    omega
  case vc21.step.isFalse.post.success.post.success =>
    rename_i s0 h0 nI mI t1 fr1 t2 to1 rC fr toA t3 s1 hcopy head1 t4 target1 pos rB head target s2 hcsr par0 dep0 rem0 bp0 sz0 que0 st00 sp00 sd00 st0 sp0 sd0 b parB ss6 depB ss5 remB ss4 bpB ss3 szB ss2' queB ss1 stB ss spB sdB sB hcont hcond t pp dd stP spP sdP rF bpF szF queF cF parN depN remN sF hF rI stI ssI spI sdI sI hinv
    simp only [parB, ss6, depB, ss5, remB, ss4, bpB, ss3, szB, ss2', queB, ss1, stB, ss, spB, sdB, t, pp, dd, stP,
      spP, sdP, bpF, szF, queF, cF, parN, depN, remN, stI, ssI, spI, sdI] at *

    obtain ⟨hA, hb, hs, hq, comp, up, lev, hI, hc⟩ := hcont
    obtain ⟨hFP, hcost⟩ := hF
    obtain ⟨h1, h2, h3, h4⟩ := hinv
    have hne : b.2.2.2.2.2.2.1.size ≠ 0 := by simpa using hcond
    have H := main_step T hA hI hne rF hFP rI.1 rI.2.1 rI.2.2 h1 h2 h3
    have hM := step_minv T hA H
    have hP := step_pot T hA H
    obtain ⟨f1, f2, f3, f4, f5, -⟩ := hFP
    have hcn : rF.1.toNat < N := f5.1
    have hal : Al b.2.2.1 rF.1.toNat := inK_al f5
    have hlen : (range (get head rF.1) (get head (rF.1 + 1))).length = deg head rF.1.toNat := by
      rw [range_length]; unfold deg get; congr 3; omega
    have hNT : (pushL target (set b.2.2.1 rF.1 1) (get rF.2.1 rF.1) (back b.2.2.2.2.2.2.1)
        (range (get head rF.1) (get head (rF.1 + 1)))).length ≤ deg head rF.1.toNat := by
      rw [← hlen]; unfold pushL; rw [List.length_map]; exact List.length_filter_le _ _
    rw [hlen] at h4
    refine ⟨⟨hA, f1, f2, f3, _, _, _, hM, ?_⟩, ?_⟩
    · dsimp only; omega
    ·
      have := alive_set hI.szrem hcn hal
      have e : ((rF.1.toNat : Nat) : Int) = rF.1 := by omega
      rw [e] at this; omega
  all_goals first | (exact ExceptConds.entails.refl _) | simp | trivial

end Proofs.Cpp.CentroidDecomposition
