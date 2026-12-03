import Proofs.Cpp.Gen.TwoSat
import Proofs.Cpp.Scc
import Proofs.Math.TwoSatMath

/-! # `TwoSat` (library/graph/two_sat.hpp)

The object keeps the edge list of the implication graph of the clauses added so far (`Valid n cl S`). `satisfiable_spec`:
the result is `true` iff some assignment satisfies every clause, and then `answer_` is one; derived from `scc_spec`
(components = mutual reachability, topological order) with `Proofs.TwoSatMath`. -/

open Std.Do Proofs.Cpp Proofs.Cpp.Gen Proofs.TwoSatMath

namespace Proofs.Cpp.TwoSat

/-- The object for `n` variables and the clauses `cl`. -/
def Valid (n : Nat) (cl : List Clause) (S : cp.TwoSat) : Prop :=
  S.n_ = n ∧ S.edges_.toList = edgesOf cl ∧ S.answer_.size = n

/-- Every clause uses variables below `n`. -/
def ClOk (n : Nat) (cl : List Clause) : Prop := ∀ c ∈ cl, c.i < n ∧ c.j < n

theorem init_spec (n : Nat) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.TwoSat.init (n : Int) ⦃⇓ S c => ⌜Valid n [] S ∧ c = t0 + 1 + n⌝⦄ := by
  mvcgen [cp.TwoSat.init]
  simp_all +zetaDelta [Valid, edgesOf, replicate]

theorem add_clause_spec (n : Nat) (cl : List Clause) (S : cp.TwoSat) (h : Valid n cl S) (i j : Nat) (f g : Bool)
    (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ S.add_clause (i : Int) f (j : Int) g
    ⦃⇓ S' c => ⌜Valid n (cl ++ [⟨i, f, j, g⟩]) S' ∧ c = t0 + 3⌝⦄ := by
  mvcgen [cp.TwoSat.add_clause]
  obtain ⟨h1, h2, h3⟩ := h
  simp only [Valid]
  refine ⟨⟨by simp_all +zetaDelta, ?_, by simp_all +zetaDelta⟩, by simp_all +zetaDelta⟩
  simp +zetaDelta only [Array.toList_push, h2, edgesOf, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, arcs]
  cases f <;> cases g <;> simp

theorem answer_spec (n : Nat) (cl : List Clause) (S : cp.TwoSat) (h : Valid n cl S) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ S.answer ⦃⇓ r c => ⌜r = S.answer_ ∧ c = t0 + 1 + n⌝⦄ := by
  mvcgen [cp.TwoSat.answer]
  obtain ⟨h1, h2, h3⟩ := h
  simp_all +zetaDelta

theorem scc_spec_int (n : Int) (hn : 0 ≤ n) (edges : Array (Int × Int)) (hNm : n.toNat + edges.size < 2 ^ 31)
    (hE : ∀ e < edges.size, 0 ≤ (edges[e]!).1 ∧ (edges[e]!).1 < n ∧ 0 ≤ (edges[e]!).2 ∧ (edges[e]!).2 < n)
    (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.scc n edges
    ⦃⇓ res c => ⌜∃ comp : Nat → Nat, (∀ v < n.toNat, comp v < res.size) ∧
      (∀ g < res.size, res[g]!.toList = ((List.range n.toNat).filter (fun v => decide (comp v = g))).map (fun v : Nat => (v : Int))) ∧
      (∀ u < n.toNat, ∀ w < n.toNat, (comp u = comp w ↔ SccCsr.Path edges u w ∧ SccCsr.Path edges w u)) ∧
      (∀ u w, SccCsr.Adj edges u w → comp u ≤ comp w) ∧
      (∀ g < res.size, ∃ v < n.toNat, comp v = g) ∧
      c ≤ t0 + 3 + 8 * edges.size + 23 * n.toNat⌝⦄ := by
  have := Proofs.Cpp.Scc.scc_spec n.toNat edges hNm (fun e he => by have := hE e he; omega) t0
  rwa [Int.toNat_of_nonneg hn] at this

theorem sum_ind (x K : Nat) : ((List.range K).map (fun g => if x = g then 1 else 0)).sum = if x < K then 1 else 0 := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih]
    by_cases h1 : x < K
    · simp [h1, show x < K + 1 by omega, show x ≠ K by omega]
    · by_cases h2 : x = K
      · simp [h2]
      · simp [h1, h2, show ¬ x < K + 1 by omega]

/-- The groups of a partition have total size at most the number of elements. -/
theorem sum_filter_le (f : Nat → Nat) (K : Nat) :
    ∀ l : List Nat, ((List.range K).map (fun g => (l.filter (fun v => decide (f v = g))).length)).sum ≤ l.length := by
  intro l
  induction l with
  | nil => simp
  | cons x l ih =>
    have e : ∀ g, ((x :: l).filter (fun v => decide (f v = g))).length =
        (l.filter (fun v => decide (f v = g))).length + (if f x = g then 1 else 0) := by
      intro g; simp only [List.filter_cons]; split <;> simp_all
    simp only [e]
    have := sum_ind (f x) K
    have h2 : ((List.range K).map (fun g => (l.filter (fun v => decide (f v = g))).length + (if f x = g then 1 else 0))).sum
        = ((List.range K).map (fun g => (l.filter (fun v => decide (f v = g))).length)).sum +
          ((List.range K).map (fun g => if f x = g then 1 else 0)).sum := by
      clear this ih e
      induction K with
      | zero => simp
      | succ K ihK => rw [List.range_succ, List.map_append, List.map_append, List.map_append, List.sum_append,
          List.sum_append, List.sum_append, ihK]; simp; omega
    rw [h2, this]; simp; split <;> omega

theorem set_get_gen {α : Type} [Inhabited α] (v : Array α) (i : Nat) (x : α) (k : Nat) (hi : i < v.size) :
    (set v (i : Int) x)[k]! = if k = i then x else v[k]! := by
  rw [getElemBang_set v i x k (by simpa using hi)]; simp

theorem set_get_int (v : Array Int) (i : Nat) (x : Int) (k : Nat) (hi : i < v.size) :
    (set v (i : Int) x)[k]! = if k = i then x else v[k]! := set_get_gen v i x k hi

theorem edgesOf_length (cl : List Clause) : (edgesOf cl).length = 2 * cl.length := by
  induction cl with
  | nil => simp [edgesOf]
  | cons c cl ih => simp [edgesOf, arcs] at ih ⊢; omega

theorem edgesOf_range (n : Nat) (cl : List Clause) (hok : ClOk n cl) :
    ∀ e ∈ edgesOf cl, 0 ≤ e.1 ∧ e.1 < 2 * (n : Int) ∧ 0 ≤ e.2 ∧ e.2 < 2 * (n : Int) := by
  intro e he
  unfold edgesOf at he
  obtain ⟨c, hc, he⟩ := List.mem_flatMap.mp he
  have := hok c hc
  simp only [arcs, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl <;> simp <;> split <;> split <;> omega

theorem sum_ge (K : Nat) (f : Nat → Nat) (h : ∀ g < K, 1 ≤ f g) : K ≤ ((List.range K).map f).sum := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    have := ih (fun g hg => h g (by omega)); have := h K (by omega); simp; omega

theorem sat_congr {σ τ : Nat → Bool} {cl : List Clause} (n : Nat) (hok : ClOk n cl) (he : ∀ k < n, σ k = τ k)
    (hs : Sat σ cl) : Sat τ cl := by
  intro c hc
  have := hok c hc
  rw [← he c.i this.1, ← he c.j this.2]; exact hs c hc

set_option maxHeartbeats 4000000 in
theorem satisfiable_spec (n : Nat) (cl : List Clause) (S : cp.TwoSat) (h : Valid n cl S) (hok : ClOk n cl)
    (hsz : 2 * n + 2 * cl.length < 2 ^ 31) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ S.satisfiable
    ⦃⇓ r c => ⌜Valid n cl r.2 ∧ (r.1 = true ↔ ∃ σ, Sat σ cl) ∧ (r.1 = true → Sat (fun k => r.2.answer_[k]!) cl) ∧
      c ≤ t0 + 4 + 16 * cl.length + 53 * n⌝⦄ := by
  mvcgen [cp.TwoSat.satisfiable, scc_spec_int]
  case inv1 =>
    rename_i s0 h0 n0 e0 a0 r k t2 s1 hscc id0
    exact ⇓⟨xs, id⟩ c => ⌜id.size = 2 * n ∧
      (∀ v < 2 * n, ∀ g < xs.prefix.length, (v : Int) ∈ r[g]!.toList → id[v]! = g) ∧
      c = s1 + 2 * n + xs.prefix.length + ((List.range xs.prefix.length).map (fun g => r[g]!.size)).sum⌝
  case inv2 =>
    rename_i s0 h0 n0 e0 a0 r k t2 s1 hscc id0 pref cur suff hr b s hinv len
    exact ⇓⟨xs, id⟩ c => ⌜id.size = 2 * n ∧
      (∀ v < 2 * n, (∀ g < pref.length, (v : Int) ∈ r[g]!.toList → id[v]! = g) ∧
        ((v : Int) ∈ r[pref.length]!.toList.take xs.prefix.length → id[v]! = pref.length)) ∧
      c = s + 1 + xs.prefix.length⌝
  case inv3 =>
    rename_i s0 h0 n0 e0 a0 r k t2 s1 hscc id0 rid s2 hinv1
    exact ⇓⟨xs, (ret, ans)⟩ c => ⌜((ret = none ∧ ans.size = n ∧
        ∀ i < xs.prefix.length, rid[2 * i]! ≠ rid[2 * i + 1]! ∧ ans[i]! = decide (rid[2 * i]! < rid[2 * i + 1]!)) ∨
      (∃ T : cp.TwoSat, ret = some (false, T) ∧ T.n_ = S.n_ ∧ T.edges_ = S.edges_ ∧ T.answer_.size = n ∧
        xs.suffix = [] ∧ ∃ i < n, rid[2 * i]! = rid[2 * i + 1]!)) ∧ c ≤ s2 + xs.prefix.length⌝
  case vc1.hn =>
    rename_i s0 h0 n0 e0 a0
    obtain ⟨h1, -, -⟩ := h; simp [n0, h1]
  case vc2.hNm =>
    rename_i s0 h0 n0 e0 a0
    obtain ⟨h1, h2, -⟩ := h
    simp only [n0, e0, h1]
    have := congrArg List.length h2
    simp [edgesOf_length] at this; omega
  case vc3.hE =>
    rename_i s0 h0 n0 e0 a0
    obtain ⟨h1, h2, -⟩ := h
    intro e he
    simp only [n0, e0, h1] at he ⊢
    have hm : S.edges_[e]! ∈ edgesOf cl := by
      rw [← h2, getElem!_pos _ e he]; exact Array.getElem_mem_toList he
    exact edgesOf_range n cl hok _ hm
  case vc8.post.success.pre =>
    rename_i s0 h0 n0 e0 a0 r k t2 s1 hscc id0
    simp only [id0, t2, n0, replicate]
    obtain ⟨hv1, -, -⟩ := h
    simp [hv1]; omega
  case vc5.step.pre =>
    rename_i s0 h0 n0 e0 a0 r k t2 s1 hscc id0 pref cur suff hr b s hinv len
    simp at hinv
    obtain ⟨hb1, hb2, hb3⟩ := hinv
    have hcur := range_cursor hr
    simp
    exact ⟨hb1, hb2⟩
  case vc4.step =>
    rename_i s0 h0 n0 e0 a0 r k t2 s1 hscc id0 pref cur suff hr b s hinv len pref2 cur2 suff2 hr2 b2 s3 hinv2 id'
    obtain ⟨hv1, hv2, hv3⟩ := h
    simp only [n0, hv1] at hscc
    simp at hscc
    obtain ⟨comp, hc1, hc2, hc3, hc4, hc5, hc6⟩ := hscc
    have h2n : (2 * (n : Int)).toNat = 2 * n := by omega
    rw [h2n] at hc2 hc6
    have hc1' : ∀ v < 2 * n, comp v < r.size := fun v hv => hc1 v (by omega)
    have hc3' : ∀ u < 2 * n, ∀ w < 2 * n, (comp u = comp w ↔ SccCsr.Path e0 u w ∧ SccCsr.Path e0 w u) :=
      fun u hu w hw => hc3 u (by omega) w (by omega)
    have hc5' : ∀ g < r.size, ∃ v < 2 * n, comp v = g := fun g hg => by
      obtain ⟨v, h1, h2⟩ := hc5 g hg; exact ⟨v, by omega, h2⟩
    have hmem : ∀ g < r.size, ∀ x : Int, x ∈ r[g]!.toList ↔ ∃ v < 2 * n, comp v = g ∧ (v : Int) = x := by
      intro g hg x
      rw [hc2 g hg]
      simp only [List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
      constructor
      · rintro ⟨v, ⟨h1, h2⟩, h3⟩; exact ⟨v, h1, h2, h3⟩
      · rintro ⟨v, h1, h2, h3⟩; exact ⟨v, ⟨h1, h2⟩, h3⟩
    have hcur := range_cursor hr
    have hlen := range_prefix_length hr
    have hcur2 := range_cursor hr2
    have hlen2 := range_prefix_length hr2
    simp only [k, size] at hlen
    simp only [len, size, get] at hlen2
    have hci : cur = (pref.length : Int) := by omega
    have hci2 : cur2 = (pref2.length : Int) := by omega
    subst hci hci2
    simp only [Int.toNat_natCast] at hlen2
    simp at hinv2
    obtain ⟨hb1, hb2, hb3⟩ := hinv2
    have hpl : pref.length < r.size := by omega
    have hl2 : pref2.length < r[pref.length]!.toList.length := by simpa using hlen2
    have hx : r[pref.length]!.toList[pref2.length]! ∈ r[pref.length]!.toList := by
      rw [getElem!_pos r[pref.length]!.toList pref2.length hl2]; exact List.getElem_mem _
    obtain ⟨x, hx1, hx2, hx3⟩ := (hmem _ hpl _).mp hx
    simp only [id', get, Int.toNat_natCast]
    have hxe : r[pref.length]![pref2.length]! = (x : Int) := by
      rw [hx3, getElem!_pos r[pref.length]!.toList pref2.length hl2,
        getElem!_pos r[pref.length]! pref2.length (by simpa using hlen2)]
      simp
    rw [hxe]
    try simp only [Int.toNat_natCast]
    refine ⟨by simp [hb1], fun v hv => ⟨fun g hg hm => ?_, fun hm => ?_⟩, by simp; omega⟩
    · rw [set_get_int _ _ _ _ (by omega)]
      split
      · rename_i e
        obtain ⟨w, hw1, hw2, hw3⟩ := (hmem g (by omega) _).mp hm
        have hwv : w = v := by exact_mod_cast hw3
        rw [hwv, e, hx2] at hw2
        omega
      · exact (hb2 v hv).1 g hg (Array.mem_def.mpr hm)
    · rw [set_get_int _ _ _ _ (by omega)]
      split
      · rfl
      · rename_i e
        apply (hb2 v hv).2
        simp only [List.length_append, List.length_singleton] at hm
        rw [List.take_add_one] at hm
        rcases List.mem_append.mp hm with hm | hm
        · exact hm
        · exfalso; apply e
          rw [List.getElem?_eq_getElem hl2] at hm
          simp at hm
          rw [getElem!_pos r[pref.length]!.toList pref2.length hl2] at hx3
          simp only [Array.getElem_toList] at hx3
          omega
  case vc6.step.post.success =>
    rename_i s0 h0 n0 e0 a0 r k t2 s1 hscc id0 pref cur suff hr b s hinv len r2 s3 hinv2
    have hcur := range_cursor hr
    have hci : cur = (pref.length : Int) := by omega
    subst hci
    simp at hinv hinv2
    obtain ⟨hb1, hb2, hb3⟩ := hinv
    obtain ⟨hr1, hr2, hr3⟩ := hinv2
    simp [range_length, len, size, get] at hr2 hr3
    simp
    refine ⟨hr1, fun v hv g hg hm => ?_, ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hg with hg | hg
      · exact (hr2 v hv).1 g hg hm
      · subst hg
        exact (hr2 v hv).2 (by rw [List.take_of_length_le (by simp)]; exact Array.mem_def.mp hm)
    · rw [List.range_succ, List.map_append, List.sum_append]; simp; omega
  case vc11.post.success.post.success.pre =>
    rename_i s0 h0 n0 e0 a0 r k t2 s1 hscc id0 rid s2 hinv1
    obtain ⟨hv1, -, hv3⟩ := h
    simp [a0, hv3]
  case vc9.step.isTrue =>
    rename_i s0 h0 n0 e0 a0 r k t2 s1 hscc id0 rid s2 hinv1 pref cur suff hr b ans s hinv hc
    obtain ⟨hv1, -, hv3⟩ := h
    have hcur := range_cursor hr
    have hlen := range_prefix_length hr
    simp only [n0, hv1] at hlen
    have hci : cur = (pref.length : Int) := by omega
    subst hci
    simp at hinv
    obtain ⟨⟨hn, hsz', -⟩, hc'⟩ := hinv
    simp only [get, show (2 * (pref.length : Int)).toNat = 2 * pref.length by omega,
      show (2 * (pref.length : Int) + 1).toNat = 2 * pref.length + 1 by omega] at hc
    simp
    refine ⟨⟨by simp [n0], by simp [e0], by simpa [ans] using hsz', ⟨pref.length, by omega,
      of_decide_eq_true hc⟩⟩, by simp [range_length, n0, hv1]; omega⟩
  case vc10.step.isFalse =>
    rename_i s0 h0 n0 e0 a0 r k t2 s1 hscc id0 rid s2 hinv1 pref cur suff hr b ans s hinv hc ans'
    obtain ⟨hv1, -, hv3⟩ := h
    have hcur := range_cursor hr
    have hlen := range_prefix_length hr
    simp only [n0, hv1] at hlen
    have hci : cur = (pref.length : Int) := by omega
    subst hci
    simp at hinv
    obtain ⟨⟨hn, hsz', hall⟩, hc'⟩ := hinv
    simp only [get, show (2 * (pref.length : Int)).toNat = 2 * pref.length by omega,
      show (2 * (pref.length : Int) + 1).toNat = 2 * pref.length + 1 by omega] at hc
    simp only [ans', ans, get, Int.toNat_natCast, show (2 * (pref.length : Int)).toNat = 2 * pref.length by omega,
      show (2 * (pref.length : Int) + 1).toNat = 2 * pref.length + 1 by omega]
    simp
    refine ⟨⟨by simpa [ans] using hsz', fun i hi => ?_⟩, by omega⟩
    have hb2 : b.2.size = n := by simpa [ans] using hsz'
    rw [set_get_gen _ _ _ _ (by omega)]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
    · rw [if_neg (by omega)]; exact hall i hi
    · subst hi; rw [if_pos rfl]; exact ⟨fun e => hc (decide_eq_true e), rfl⟩
  case vc12.post.success.post.success.post.success.h_1 =>
    rename_i s0 h0 n0 e0 a0 r k t2 s1 hscc id0 rid s2 hinv1 rr ret ans a hx s hinv
    obtain ⟨hv1, hv2, hv3⟩ := h
    simp only [n0, hv1] at hscc
    simp at hscc
    obtain ⟨comp, hc1, hc2, hc3, hc4, hc5, hc6⟩ := hscc
    have h2n : (2 * (n : Int)).toNat = 2 * n := by omega
    rw [h2n] at hc2 hc6
    have hc1' : ∀ v < 2 * n, comp v < r.size := fun v hv => hc1 v (by omega)
    have hc3' : ∀ u < 2 * n, ∀ w < 2 * n, (comp u = comp w ↔ SccCsr.Path e0 u w ∧ SccCsr.Path e0 w u) :=
      fun u hu w hw => hc3 u (by omega) w (by omega)
    have hc5' : ∀ g < r.size, ∃ v < 2 * n, comp v = g := fun g hg => by
      obtain ⟨v, h1, h2⟩ := hc5 g hg; exact ⟨v, by omega, h2⟩
    have hmem : ∀ g < r.size, ∀ x : Int, x ∈ r[g]!.toList ↔ ∃ v < 2 * n, comp v = g ∧ (v : Int) = x := by
      intro g hg x
      rw [hc2 g hg]
      simp only [List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
      constructor
      · rintro ⟨v, ⟨h1, h2⟩, h3⟩; exact ⟨v, h1, h2, h3⟩
      · rintro ⟨v, h1, h2, h3⟩; exact ⟨v, ⟨h1, h2⟩, h3⟩
    have hedges : e0 = (edgesOf cl).toArray := by
      simp only [e0]; rw [← hv2]
    simp [range_length, k, size] at hinv1
    obtain ⟨hi1, hi2, hi3⟩ := hinv1
    have hrid : ∀ v < 2 * n, rid[v]! = comp v := fun v hv =>
      hi2 v hv (comp v) (hc1' v hv) (Array.mem_def.mpr ((hmem _ (hc1' v hv) _).mpr ⟨v, hv, rfl, rfl⟩))
    have hsizes : ∀ g < r.size, r[g]!.size = ((List.range (2 * n)).filter (fun v => decide (comp v = g))).length := by
      intro g hg
      have := congrArg List.length (hc2 g hg); simpa using this
    have hsum : ((List.range r.size).map (fun g => r[g]!.size)).sum ≤ 2 * n := by
      have e : ((List.range r.size).map (fun g => r[g]!.size)) =
          ((List.range r.size).map (fun g => ((List.range (2 * n)).filter (fun v => decide (comp v = g))).length)) :=
        List.map_congr_left (fun g hg => hsizes g (by simpa using hg))
      rw [e]
      have := sum_filter_le comp r.size (List.range (2 * n))
      simpa using this
    have hkle : r.size ≤ ((List.range r.size).map (fun g => r[g]!.size)).sum := by
      apply sum_ge
      intro g hg
      obtain ⟨v, hv, hcv⟩ := hc5' g hg
      rw [hsizes g hg]
      exact List.length_pos_of_mem (by simp; exact ⟨hv, hcv⟩)
    simp only [n0, hv1] at hinv
    simp at hinv
    simp only [ret] at hx
    obtain ⟨⟨hn, -, -⟩ | ⟨T, hT, hTn, hTe, hTa, i, hi, hieq⟩, hc'⟩ := hinv
    · rw [hn] at hx; simp at hx
    rw [hT] at hx; simp at hx; subst hx
    refine ⟨⟨hTn, by rw [hTe]; exact hv2, hTa⟩, ?_, by simp, ?_⟩
    · simp only [Bool.false_eq_true, false_iff]
      have hp := (hc3' (2 * i) (by omega) (2 * i + 1) (by omega)).mp
        (by have := hrid (2 * i) (by omega); have := hrid (2 * i + 1) (by omega); omega)
      rw [hedges] at hp
      exact unsat_of_scc cl i hp.1 hp.2
    have he0 : e0.size = 2 * cl.length := by
      rw [hedges]; simp [edgesOf_length]
    generalize ((List.range r.size).map (fun g => r[g]!.size)).sum = SS at *
    omega
  case vc13.post.success.post.success.post.success.h_2 =>
    rename_i s0 h0 n0 e0 a0 r k t2 s1 hscc id0 rid s2 hinv1 rr ret ans hx s hinv
    obtain ⟨hv1, hv2, hv3⟩ := h
    simp only [n0, hv1] at hscc
    simp at hscc
    obtain ⟨comp, hc1, hc2, hc3, hc4, hc5, hc6⟩ := hscc
    have h2n : (2 * (n : Int)).toNat = 2 * n := by omega
    rw [h2n] at hc2 hc6
    have hc1' : ∀ v < 2 * n, comp v < r.size := fun v hv => hc1 v (by omega)
    have hc3' : ∀ u < 2 * n, ∀ w < 2 * n, (comp u = comp w ↔ SccCsr.Path e0 u w ∧ SccCsr.Path e0 w u) :=
      fun u hu w hw => hc3 u (by omega) w (by omega)
    have hc5' : ∀ g < r.size, ∃ v < 2 * n, comp v = g := fun g hg => by
      obtain ⟨v, h1, h2⟩ := hc5 g hg; exact ⟨v, by omega, h2⟩
    have hmem : ∀ g < r.size, ∀ x : Int, x ∈ r[g]!.toList ↔ ∃ v < 2 * n, comp v = g ∧ (v : Int) = x := by
      intro g hg x
      rw [hc2 g hg]
      simp only [List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
      constructor
      · rintro ⟨v, ⟨h1, h2⟩, h3⟩; exact ⟨v, h1, h2, h3⟩
      · rintro ⟨v, h1, h2, h3⟩; exact ⟨v, ⟨h1, h2⟩, h3⟩
    have hedges : e0 = (edgesOf cl).toArray := by
      simp only [e0]; rw [← hv2]
    simp [range_length, k, size] at hinv1
    obtain ⟨hi1, hi2, hi3⟩ := hinv1
    have hrid : ∀ v < 2 * n, rid[v]! = comp v := fun v hv =>
      hi2 v hv (comp v) (hc1' v hv) (Array.mem_def.mpr ((hmem _ (hc1' v hv) _).mpr ⟨v, hv, rfl, rfl⟩))
    have hsizes : ∀ g < r.size, r[g]!.size = ((List.range (2 * n)).filter (fun v => decide (comp v = g))).length := by
      intro g hg
      have := congrArg List.length (hc2 g hg); simpa using this
    have hsum : ((List.range r.size).map (fun g => r[g]!.size)).sum ≤ 2 * n := by
      have e : ((List.range r.size).map (fun g => r[g]!.size)) =
          ((List.range r.size).map (fun g => ((List.range (2 * n)).filter (fun v => decide (comp v = g))).length)) :=
        List.map_congr_left (fun g hg => hsizes g (by simpa using hg))
      rw [e]
      have := sum_filter_le comp r.size (List.range (2 * n))
      simpa using this
    have hkle : r.size ≤ ((List.range r.size).map (fun g => r[g]!.size)).sum := by
      apply sum_ge
      intro g hg
      obtain ⟨v, hv, hcv⟩ := hc5' g hg
      rw [hsizes g hg]
      exact List.length_pos_of_mem (by simp; exact ⟨hv, hcv⟩)
    simp only [n0, hv1] at hinv
    simp at hinv
    simp only [ret] at hx
    obtain ⟨⟨hn, hsz', hall⟩ | ⟨T, hT, -⟩, hc'⟩ := hinv
    swap; · rw [hT] at hx; simp at hx
    have hsep : ∀ c ∈ cl, comp (2 * c.i) ≠ comp (2 * c.i + 1) ∧ comp (2 * c.j) ≠ comp (2 * c.j + 1) := by
      intro c hc
      have := hok c hc
      refine ⟨?_, ?_⟩
      · have := (hall c.i this.1).1; have := hrid (2 * c.i) (by omega); have := hrid (2 * c.i + 1) (by omega); omega
      · have := (hall c.j this.2).1; have := hrid (2 * c.j) (by omega); have := hrid (2 * c.j + 1) (by omega); omega
    have hsat0 := sat_of_order cl comp hsep (fun u w hadj => hc4 u w (by rw [hedges]; exact hadj))
    have hans : ∀ k < n, decide (comp (2 * k) < comp (2 * k + 1)) = rr.2[k]! := by
      intro k hk
      rw [(hall k hk).2, hrid _ (by omega), hrid _ (by omega)]; simp
    have hsat1 := sat_congr n hok hans hsat0
    refine ⟨⟨by simp [n0, hv1], by simp [e0, hv2], by simpa [ans] using hsz'⟩, ⟨fun _ => ⟨_, hsat0⟩, fun _ => trivial⟩,
      fun c hc => hsat1 c hc, ?_⟩
    have he0 : e0.size = 2 * cl.length := by
      rw [hedges]; simp [edgesOf_length]
    generalize ((List.range r.size).map (fun g => r[g]!.size)).sum = SS at *
    omega
  all_goals simp

end Proofs.Cpp.TwoSat
