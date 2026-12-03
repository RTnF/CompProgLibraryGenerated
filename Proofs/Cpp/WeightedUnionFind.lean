import Mathlib.Tactic.Abel
import Proofs.Cpp.Gen.WeightedUnionFind
import Proofs.Cpp.DisjointSet
import Proofs.Cpp.Lib.Basic
import Proofs.Math.WufMath

/-! # `WeightedUnionFind` (library/union_find/weighted_union_find.hpp)

The state invariant `VS n C sz pot`: the parent array is a size-certified forest with exact component sizes (the
lemmas of `Proofs.Cpp.DisjointSet` apply to the same array layout), `diff` holds the potential differences of `pot`
to the parents, `pot` solves the accepted constraints `C`, and two vertices have the same root iff `C` connects them.
`root` (two passes, no recursion) keeps `pot`; `unite` links the smaller root and shifts the potentials of its
component (`link_vs`). Every operation takes `O(log n)` steps. -/

open Std.Do Proofs.Cpp Proofs.Cpp.Gen Proofs.WufMath
open Proofs.Cpp.UnionFind (Parent Reach IsRoot RootOf Comp compress_comp rootOf_unique root_reach_eq)
open Proofs.Cpp.DisjointSet (SizeCertificate ExactSizes rootMass rootWeight componentSize belongs weightSum)

namespace Proofs.Cpp.WeightedUnionFind

variable {T : Type} [AddCommGroup T] [Inhabited T] [DecidableEq T]

/-- `diff` holds the potential differences to the parents. -/
def WVal (par : Array Int) (diff : Array T) (pot : Nat → T) : Prop :=
  ∀ v, v < par.size → 0 ≤ par[v]! → diff[v]! = pot v - pot par[v]!.toNat

/-- The state invariant used by `root`: a size-certified forest with consistent potential differences. -/
structure Pre (st : cp.WeightedUnionFind T) (n : Nat) (sz : Nat → Nat) (pot : Nat → T) : Prop where
  szP : st.par_.size = n
  szD : st.diff_.size = n
  cert : SizeCertificate st.par_ sz
  wval : WVal st.par_ st.diff_ pot
  fits : n < 2 ^ 31

theorem pow_le_log2' {k m : Nat} (h : 2 ^ k ≤ m) : k ≤ Nat.log2 m :=
  (Nat.le_log2 (by have := Nat.one_le_two_pow (n := k); omega)).mpr h

theorem reach_snoc {ps : Array Int} {a b c : Nat} (h : Reach ps a b) (hp : Parent ps b c) : Reach ps a c := by
  induction h with
  | refl x => exact Reach.step x c c hp (Reach.refl c)
  | step x y z hxy _ ih => exact Reach.step x y c hxy (ih hp)

theorem root_spec (st : cp.WeightedUnionFind T) (n : Nat) (sz : Nat → Nat) (pot : Nat → T) (hP : Pre st n sz pot)
    (a : Nat) (ha : a < n) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.WeightedUnionFind.root st a
    ⦃⇓ res c => ⌜0 ≤ res.1 ∧ RootOf st.par_ a res.1.toNat ∧ res.2.par_.size = n ∧ res.2.diff_.size = n ∧
      Comp st.par_ res.2.par_ ∧
      (∀ i, (res.2.par_[i]! = st.par_[i]! ∧ res.2.diff_[i]! = st.diff_[i]!) ∨
        (Reach st.par_ a i ∧ i ≠ res.1.toNat ∧ res.2.par_[i]! = res.1 ∧ res.2.diff_[i]! = pot i - pot res.1.toNat)) ∧
      (a = res.1.toNat ∨ (res.2.par_[a]! = res.1 ∧ res.2.diff_[a]! = pot a - pot res.1.toNat)) ∧
      c ≤ t0 + 3 + 2 * Nat.log2 n⌝⦄ := by
  have hF := hP.cert.forest
  mvcgen [cp.WeightedUnionFind.root]
  case vc1.inv =>
    rename_i s0 h0 par dif r0
    exact ⟨fun q c => ⌜0 ≤ q.1 ∧ Reach st.par_ a q.1.toNat ∧ q.2 = pot a - pot q.1.toNat ∧
        ∃ k, 2 ^ k ≤ sz q.1.toNat ∧ c = s0 + 1 + k⌝,
      fun q c => ⌜0 ≤ q.1 ∧ Reach st.par_ a q.1.toNat ∧ st.par_[q.1.toNat]! < 0 ∧ q.2 = pot a - pot q.1.toNat ∧
        ∃ k, 2 ^ k ≤ sz q.1.toNat ∧ c = s0 + 2 + k⌝,
      fun q => Proofs.Cpp.DisjointSet.heightRank st.par_.size sz q.1.toNat⟩
  case vc4.pre =>
    rename_i s0 h0 par dif r0
    simp only [r0, Int.toNat_natCast]
    have hpos := hP.cert.positive a (by rw [hP.szP]; exact ha)
    refine ⟨⟨by omega, Reach.refl a, by simp, 0, by simp; omega, by omega⟩, ?_⟩
    have := Proofs.Cpp.DisjointSet.heightRank_bounds st.par_.size sz a
    have : st.par_.size.log2 ≤ st.par_.size := Nat.log2_le_self _
    have := hP.fits
    simp only [fuel]; rw [hP.szP] at *; omega
  case vc2.step.isTrue =>
    rename_i s0 h0 par dif r0 b rr ww s1 hc hbrk
    simp only [rr, ww, par] at hc hbrk ⊢
    obtain ⟨h1, h2, h3, k, hk, hcost⟩ := hc
    have hbrk : st.par_[b.1.toNat]! < 0 := by simpa [get] using hbrk
    exact ⟨h1, h2, hbrk, h3, k, hk, by omega⟩
  case vc3.step.isFalse =>
    rename_i s0 h0 par dif r0 b rr ww s1 hc hcond w1 r1
    simp only [rr, ww, par, dif, w1, r1] at hc hcond ⊢
    obtain ⟨h1, h2, h3, k, hk, hcost⟩ := hc
    simp only [Bool.not_eq_true', Bool.not_eq_false', decide_eq_true_eq, get] at hcond
    have hcond : 0 ≤ st.par_[b.1.toNat]! := by simpa using hcond
    have hin := hP.cert.reach_inside h2 (by rw [hP.szP]; exact ha)
    have hpar : Parent st.par_ b.1.toNat st.par_[b.1.toNat]!.toNat := ⟨hin, hcond, rfl⟩
    have hw := hP.wval b.1.toNat hin hcond
    have hdbl := hP.cert.doubles _ _ hpar
    have hdec := hF.decrease b.1.toNat hin hcond
    simp only [get]
    refine ⟨⟨hcond, reach_snoc h2 hpar, ?_, k + 1, ?_, by omega⟩, hdec⟩
    · rw [h3, hw]; exact sub_add_sub_cancel _ _ _
    · rw [pow_succ]; omega
  case vc5.inv =>
    rename_i s0 h0 par dif r0 q rr ww x0 s1 hdone
    exact ⟨fun z c => ⌜z.1.size = n ∧ z.2.1.size = n ∧ 0 ≤ z.2.2.2 ∧ Reach st.par_ a z.2.2.2.toNat ∧
        Reach st.par_ z.2.2.2.toNat q.1.toNat ∧ z.2.2.1 = pot z.2.2.2.toNat - pot q.1.toNat ∧
        (∀ i, (z.1[i]! = st.par_[i]! ∧ z.2.1[i]! = st.diff_[i]!) ∨
          (Reach st.par_ a i ∧ Reach st.par_ i z.2.2.2.toNat ∧ i ≠ z.2.2.2.toNat ∧ z.1[i]! = q.1 ∧
            z.2.1[i]! = pot i - pot q.1.toNat)) ∧
        (a = z.2.2.2.toNat ∨ (z.1[a]! = q.1 ∧ z.2.1[a]! = pot a - pot q.1.toNat)) ∧
        ∃ k, 2 ^ k ≤ sz z.2.2.2.toNat ∧ c = s1 + k⌝,
      fun z c => ⌜z.1.size = n ∧ z.2.1.size = n ∧ z.2.2.2.toNat = q.1.toNat ∧
        (∀ i, (z.1[i]! = st.par_[i]! ∧ z.2.1[i]! = st.diff_[i]!) ∨
          (Reach st.par_ a i ∧ i ≠ q.1.toNat ∧ z.1[i]! = q.1 ∧ z.2.1[i]! = pot i - pot q.1.toNat)) ∧
        (a = q.1.toNat ∨ (z.1[a]! = q.1 ∧ z.2.1[a]! = pot a - pot q.1.toNat)) ∧
        ∃ k, 2 ^ k ≤ sz z.2.2.2.toNat ∧ c = s1 + 1 + k⌝,
      fun z => Proofs.Cpp.DisjointSet.heightRank st.par_.size sz z.2.2.2.toNat⟩
  case vc8.post.success.pre =>
    rename_i s0 h0 par dif r0 q rr ww x0 s1 hdone
    simp only [rr, ww, x0, par, dif] at hdone ⊢
    obtain ⟨hq0, hqa, hqr, hqw, k, hk, hc⟩ := hdone
    simp only [Int.toNat_natCast]
    have hpos := hP.cert.positive a (by rw [hP.szP]; exact ha)
    refine ⟨⟨hP.szP, hP.szD, by omega, Reach.refl a, hqa, hqw, fun i => Or.inl (by simp), Or.inl (by simp), 0, by simp; omega, by simp⟩, ?_⟩
    have := Proofs.Cpp.DisjointSet.heightRank_bounds st.par_.size sz a
    have : st.par_.size.log2 ≤ st.par_.size := Nat.log2_le_self _
    have := hP.fits
    simp only [fuel]; rw [hP.szP] at *; omega
  case vc6.step.isTrue =>
    rename_i s0 h0 par dif r0 q rr ww x0 s1 hdone b P1 sa D1 sb W1 X1 s2 hc hbrk
    simp only [rr, ww, P1, sa, D1, sb, W1, X1] at hc hbrk ⊢
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, k, hk, hcost⟩ := hc
    have hbrk : b.1[b.2.2.2.toNat]! < 0 := by simpa [get] using hbrk
    -- the entry at `x` was not changed, so `x` is a root: the root `q.1`
    have hx : b.1[b.2.2.2.toNat]! = st.par_[b.2.2.2.toNat]! := by
      rcases h7 b.2.2.2.toNat with ⟨e, -⟩ | ⟨-, -, hne, -⟩
      · exact e
      · exact absurd rfl hne
    have hxr : b.2.2.2.toNat = q.1.toNat := root_reach_eq _ _ _ (by rw [← hx]; exact hbrk) h5 ▸ rfl
    refine ⟨h1, h2, hxr, fun i => ?_, by rw [hxr] at h8; exact h8, k, hk, by omega⟩
    rcases h7 i with e | ⟨a1, a2, a3, a4, a5⟩
    · exact Or.inl e
    · exact Or.inr ⟨a1, by rw [← hxr]; exact a3, a4, a5⟩
  case vc7.step.isFalse =>
    rename_i s0 h0 par dif r0 q rr ww x0 s1 hdone b P1 sa D1 sb W1 X1 s2 hc hcond nx wx P2 D2 W2
    simp only [rr, ww, P1, sa, D1, sb, W1, X1, nx, wx, P2, D2, W2] at hc hcond ⊢
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, k, hk, hcost⟩ := hc
    have hxu : b.1[b.2.2.2.toNat]! = st.par_[b.2.2.2.toNat]! ∧ b.2.1[b.2.2.2.toNat]! = st.diff_[b.2.2.2.toNat]! := by
      rcases h7 b.2.2.2.toNat with e | ⟨-, -, hne, -⟩
      · exact e
      · exact absurd rfl hne
    have hcond : 0 ≤ st.par_[b.2.2.2.toNat]! := by rw [← hxu.1]; simpa [get] using hcond
    have hxin := hP.cert.reach_inside h4 (by rw [hP.szP]; exact ha)
    have hpar : Parent st.par_ b.2.2.2.toNat st.par_[b.2.2.2.toNat]!.toNat := ⟨hxin, hcond, rfl⟩
    have hw := hP.wval _ hxin hcond
    have hdbl := hP.cert.doubles _ _ hpar
    have hdec := hF.decrease _ hxin hcond
    have hxr : b.2.2.2.toNat ≠ q.1.toNat := by
      intro e; obtain ⟨-, -, hqr, -⟩ := hdone; rw [← e] at hqr; omega
    have hnr := Proofs.Cpp.UnionFind.reach_next _ _ _ _ h5 hxr hpar
    have hnot : ∀ i, Reach st.par_ i b.2.2.2.toNat → i ≠ st.par_[b.2.2.2.toNat]!.toNat := by
      intro i hi e
      subst e
      rcases Proofs.Cpp.UnionFind.reach_rank _ _ hF _ _ hi with e | e
      · rw [e] at hdec; omega
      · omega
    have hxn : b.2.2.2.toNat < b.1.size := by rw [h1, ← hP.szP]; exact hxin
    have hxn' : b.2.2.2.toNat < b.2.1.size := by rw [h2, ← hP.szP]; exact hxin
    simp only [get, hxu.1, hxu.2]
    refine ⟨⟨by simp [set, h1], by simp [set, h2], hcond, reach_snoc h4 hpar, hnr, ?_, fun i => ?_, ?_, k + 1, ?_, ?_⟩, hdec⟩
    · rw [h6, hw]; exact sub_sub_sub_cancel_left _ _ _
    · rw [getElemBang_set _ _ _ _ (by omega)]
      have hD : (set b.2.1 b.2.2.2 b.2.2.1)[i]! = if i = b.2.2.2.toNat then b.2.2.1 else b.2.1[i]! :=
        getElemBang_set _ _ _ _ hxn'
      rw [hD]
      by_cases hix : i = b.2.2.2.toNat
      · subst hix; simp only [if_true]
        exact Or.inr ⟨h4, Reach.step _ _ _ hpar (Reach.refl _), fun e => hnot _ (Reach.refl _) e, by simp, h6⟩
      · simp only [hix, if_false]
        rcases h7 i with e | ⟨a1, a2, a3, a4, a5⟩
        · exact Or.inl e
        · exact Or.inr ⟨a1, reach_snoc a2 hpar, hnot i a2, a4, a5⟩
    · right
      rw [getElemBang_set _ _ _ _ (by omega), getElemBang_set _ _ _ _ hxn']
      by_cases hax : a = b.2.2.2.toNat
      · simp only [hax, if_true]; exact ⟨by simp, h6⟩
      · simp only [hax, if_false]
        rcases h8 with e | e
        · exact absurd e hax
        · exact e
    · rw [pow_succ]; omega
    · omega
  case vc9.post.success.post.success =>
    rename_i s0 h0 par dif r0 q rr ww x0 s1 hdone rs P3 sc D3 s3 hfin
    simp only [rr, P3, sc, D3] at hdone hfin ⊢
    obtain ⟨hq0, hqa, hqr, hqw, k1, hk1, hc1⟩ := hdone
    obtain ⟨f1, f2, f3, f4, f5, k2, hk2, hc2⟩ := hfin
    have hqin := hP.cert.reach_inside hqa (by rw [hP.szP]; exact ha)
    have hb1 := pow_le_log2' (le_trans hk1 (hP.cert.bounded _ hqin))
    have hb2 := pow_le_log2' (le_trans hk2 (hP.cert.bounded _ (by rw [f3]; exact hqin)))
    rw [hP.szP] at hb1 hb2
    refine ⟨hq0, ⟨hqa, hqin, hqr⟩, f1, f2, ?_, f4, f5, by omega⟩
    exact compress_comp st.par_ rs.1 a q.1 hq0 hqa ⟨hqin, hqr⟩ (by rw [f1, hP.szP]) (fun i => by
      rcases f4 i with ⟨e, -⟩ | ⟨a1, a2, a3, -⟩
      · exact Or.inl e
      · exact Or.inr ⟨a1, a2, a3⟩)
  all_goals simp

theorem forest_root {ps : Array Int} {rank : Nat → Nat} (hF : Proofs.Cpp.UnionFind.Forest ps rank) :
    ∀ v < ps.size, ∃ r, RootOf ps v r := by
  intro v
  induction h : rank v using Nat.strong_induction_on generalizing v with
  | _ k ih =>
    intro hv
    by_cases hr : ps[v]! < 0
    · exact ⟨v, Reach.refl v, hv, hr⟩
    · have h0 : 0 ≤ ps[v]! := by omega
      have hin := hF.inside v hv h0
      have hdec := hF.decrease v hv h0
      obtain ⟨r, hr1, hr2⟩ := ih _ (by omega) (ps[v]!.toNat) rfl hin
      exact ⟨r, Reach.step v _ r ⟨hv, h0, rfl⟩ hr1, hr2⟩

/-- The full state invariant for the constraints `C` (accepted so far), the size certificate `sz` and the potential
`pot`: `pot` meets `C`, `diff` matches `pot`, and two vertices have the same root iff `C` connects them. -/
structure VS (n : Nat) (C : List (Nat × Nat × T)) (sz : Nat → Nat) (pot : Nat → T) (st : cp.WeightedUnionFind T) :
    Prop where
  pre : Pre st n sz pot
  mass : rootMass st.par_ = n
  exact : ExactSizes st.par_
  sat : Sat pot C
  cin : ∀ c ∈ C, c.1 < n ∧ c.2.1 < n
  conn : ∀ a < n, ∀ b < n, ∀ ra rb, RootOf st.par_ a ra → RootOf st.par_ b rb → (ra = rb ↔ Conn C a b)

/-- Path compression keeps the roots of all vertices. -/
theorem rootOf_comp_iff {ps ps1 : Array Int} {sz : Nat → Nat} (hc : SizeCertificate ps1 sz) (h : Comp ps ps1)
    (v r : Nat) (hv : v < ps.size) : RootOf ps1 v r ↔ RootOf ps v r := by
  constructor
  · exact Proofs.Cpp.UnionFind.rootOf_comp _ _ h v r
  · intro hr
    obtain ⟨r', hr'⟩ := forest_root hc.forest v (by rw [h.size]; exact hv)
    have := rootOf_unique _ _ _ _ hr (Proofs.Cpp.UnionFind.rootOf_comp _ _ h v r' hr')
    rw [this]; exact hr'

theorem exactSizes_comp {ps ps1 : Array Int} {sz : Nat → Nat} (hc : SizeCertificate ps1 sz) (h : Comp ps ps1)
    (he : ExactSizes ps) : ExactSizes ps1 := by
  classical
  intro r hr
  have hr0 := (h.root_iff r).mp hr
  unfold rootWeight componentSize belongs
  rw [h.root_val r hr0]
  have := he r hr0
  unfold rootWeight componentSize belongs at this
  rw [this, h.size]
  apply Proofs.Cpp.DisjointSet.weightSum_equal
  intro i hi
  rw [rootOf_comp_iff hc h i r hi]

theorem vs_comp {n : Nat} {C : List (Nat × Nat × T)} {sz : Nat → Nat} {pot : Nat → T} {st st' : cp.WeightedUnionFind T}
    (hV : VS n C sz pot st) (hP' : st'.par_.size = n) (hD' : st'.diff_.size = n) (hc : Comp st.par_ st'.par_)
    (hcert : SizeCertificate st'.par_ sz) (hw : WVal st'.par_ st'.diff_ pot) : VS n C sz pot st' := by
  refine ⟨⟨hP', hD', hcert, hw, hV.pre.fits⟩, ?_, exactSizes_comp hcert hc hV.exact, hV.sat, hV.cin, ?_⟩
  · rw [← hV.mass]; exact Proofs.Cpp.DisjointSet.rootMass_compress hc
  · intro a ha b hb ra rb hra hrb
    rw [rootOf_comp_iff hcert hc a ra (by rw [hV.pre.szP]; exact ha)] at hra
    rw [rootOf_comp_iff hcert hc b rb (by rw [hV.pre.szP]; exact hb)] at hrb
    exact hV.conn a ha b hb ra rb hra hrb

theorem triple_pre {α : Type} {x : M α} {t0 : Nat} {P : Prop} {Q : α → Nat → Prop}
    (h : P → ⦃fun c => ⌜c = t0⌝⦄ x ⦃⇓ r c => ⌜Q r c⌝⦄) : ⦃fun c => ⌜c = t0 ∧ P⌝⦄ x ⦃⇓ r c => ⌜Q r c⌝⦄ := by
  apply Triple.iff.mpr
  intro st hst
  simp at hst
  obtain ⟨h1, h2⟩ := hst
  exact Triple.iff.mp (h h2) st (by simp [h1])

theorem root_vs (n : Nat) (C : List (Nat × Nat × T)) (sz : Nat → Nat) (pot : Nat → T) (st : cp.WeightedUnionFind T)
    (a : Int) (t0 : Nat) :
    ⦃fun c => ⌜c = t0 ∧ (VS n C sz pot st ∧ 0 ≤ a ∧ a < n)⌝⦄ cp.WeightedUnionFind.root st a
    ⦃⇓ res c => ⌜0 ≤ res.1 ∧ RootOf st.par_ a.toNat res.1.toNat ∧ RootOf res.2.par_ a.toNat res.1.toNat ∧
      VS n C sz pot res.2 ∧ (∀ v < n, ∀ r, RootOf res.2.par_ v r ↔ RootOf st.par_ v r) ∧
      (a.toNat = res.1.toNat ∨ (res.2.par_[a.toNat]! = res.1 ∧ res.2.diff_[a.toNat]! = pot a.toNat - pot res.1.toNat)) ∧
      c ≤ t0 + 3 + 2 * Nat.log2 n⌝⦄ := by
  apply triple_pre
  rintro ⟨hV, ha0, han⟩
  have hspec := root_spec st n sz pot hV.pre a.toNat (by omega) t0
  rw [show ((a.toNat : Nat) : Int) = a by omega] at hspec
  obtain ⟨res, c, hrun, h0, hroot, hP', hD', hcomp, hent, ha, hc⟩ := run_of_triple hspec
  apply triple_of_run res c hrun
  have hF := hV.pre.cert.forest
  -- the compressed array keeps a size certificate and the potentials
  have hpaths : ∀ i j, Parent res.2.par_ i j → Reach st.par_ i j ∧ i ≠ j := by
    intro i j hij
    rcases hent i with ⟨e, -⟩ | ⟨hai, hir, e, -⟩
    · have hij' : Parent st.par_ i j := ⟨by have := hij.1; rw [hP'] at this; rw [hV.pre.szP]; exact this,
        by rw [← e]; exact hij.2.1, by rw [← e]; exact hij.2.2⟩
      refine ⟨Reach.step i j j hij' (Reach.refl j), fun h => ?_⟩
      subst h
      have := hF.decrease i hij'.1 hij'.2.1; rw [hij'.2.2] at this; omega
    · have hj : j = res.1.toNat := by rw [← hij.2.2, e]
      subst hj
      exact ⟨Proofs.Cpp.UnionFind.reach_to_root _ _ _ _ hai hroot.1 hroot.2.2, hir⟩
  have hcert := hV.pre.cert.compress hcomp hpaths
  have hw : WVal res.2.par_ res.2.diff_ pot := by
    intro v hv hv0
    rcases hent v with ⟨e1, e2⟩ | ⟨-, -, e1, e2⟩
    · rw [e1, e2]; rw [e1] at hv0; exact hV.pre.wval v (by rw [hV.pre.szP, ← hP']; exact hv) hv0
    · rw [e1, e2]
  have hV' := vs_comp hV hP' hD' hcomp hcert hw
  refine ⟨h0, hroot, (rootOf_comp_iff hcert hcomp _ _ (by rw [hV.pre.szP]; omega)).mpr hroot, hV',
    fun v hv r => rootOf_comp_iff hcert hcomp v r (by rw [hV.pre.szP]; exact hv), ha, hc⟩

theorem weight_vs (n : Nat) (C : List (Nat × Nat × T)) (sz : Nat → Nat) (pot : Nat → T) (st : cp.WeightedUnionFind T)
    (a : Int) (t0 : Nat) :
    ⦃fun c => ⌜c = t0 ∧ (VS n C sz pot st ∧ 0 ≤ a ∧ a < n)⌝⦄ cp.WeightedUnionFind.weight st a
    ⦃⇓ res c => ⌜(∃ r, RootOf st.par_ a.toNat r ∧ res.1 = pot a.toNat - pot r) ∧ VS n C sz pot res.2 ∧
      (∀ v < n, ∀ r, RootOf res.2.par_ v r ↔ RootOf st.par_ v r) ∧ c ≤ t0 + 4 + 2 * Nat.log2 n⌝⦄ := by
  have hr := root_vs (T := T) n C sz pot
  apply triple_pre
  rintro ⟨hV, ha0, han⟩
  mvcgen [cp.WeightedUnionFind.weight, hr]
  rename_i s0 h0 par dif r par1 dif1 s1 hpost
  obtain ⟨h0', hro, hro', hV', hkeep, hwa, hc⟩ := hpost
  have eta : ({ par_ := par1, diff_ := dif1 } : cp.WeightedUnionFind T) = r.2 := rfl
  rw [eta]
  refine ⟨⟨r.1.toNat, hro, ?_⟩, hV', hkeep, by omega⟩
  rcases hwa with e | ⟨e1, e2⟩
  · have hroot : r.2.par_[a.toNat]! < 0 := by rw [e]; exact hro'.2.2
    simp [get, par1, dif1, e]
    intro h; have := hro'.2.2; omega
  · have : ¬ r.1 < 0 := by omega
    simp [get, par1, dif1, e1, e2, this]

/-- `same(a, b)`: whether the accepted constraints connect `a` and `b`. -/
theorem same_vs (n : Nat) (C : List (Nat × Nat × T)) (sz : Nat → Nat) (pot : Nat → T) (st : cp.WeightedUnionFind T)
    (a b : Int) (t0 : Nat) :
    ⦃fun c => ⌜c = t0 ∧ (VS n C sz pot st ∧ 0 ≤ a ∧ a < n ∧ 0 ≤ b ∧ b < n)⌝⦄ cp.WeightedUnionFind.same st a b
    ⦃⇓ res c => ⌜(res.1 = true ↔ Conn C a.toNat b.toNat) ∧ VS n C sz pot res.2 ∧
      (∀ v < n, ∀ r, RootOf res.2.par_ v r ↔ RootOf st.par_ v r) ∧ c ≤ t0 + 7 + 4 * Nat.log2 n⌝⦄ := by
  have hr := root_vs (T := T) n C sz pot
  apply triple_pre
  rintro ⟨hV, ha0, han, hb0, hbn⟩
  mvcgen [cp.WeightedUnionFind.same, hr]
  · rename_i s0 h0 par dif r1 par1 dif1 s1 hp1
    obtain ⟨-, -, -, hV1, -, -, -⟩ := hp1
    have eta : ({ par_ := par1, diff_ := dif1 } : cp.WeightedUnionFind T) = r1.2 := rfl
    rw [eta]
    exact ⟨trivial, hV1, hb0, hbn⟩
  · rename_i s0 h0 par dif r1 par1 dif1 s1 hp1 r2 par2 dif2 s2 hp2
    obtain ⟨h10, hra, hra', hV1, hk1, -, hc1⟩ := hp1
    obtain ⟨h20, hrb, hrb', hV2, hk2, -, hc2⟩ := hp2
    have eta : ({ par_ := par1, diff_ := dif1 } : cp.WeightedUnionFind T) = r1.2 := rfl
    have eta2 : ({ par_ := par2, diff_ := dif2 } : cp.WeightedUnionFind T) = r2.2 := rfl
    rw [eta2]
    refine ⟨?_, hV2, fun v hv r => (hk2 v hv r).trans (hk1 v hv r), by omega⟩
    have hrb0 := (hk1 b.toNat (by omega) _).mp hrb
    simp only [decide_eq_true_eq]
    constructor
    · intro e
      exact (hV.conn _ (by omega) _ (by omega) _ _ hra (by rw [show r1.1.toNat = r2.1.toNat by rw [e]]; exact hrb0)).mp rfl
    · intro hc
      have := (hV.conn _ (by omega) _ (by omega) _ _ hra hrb0).mpr hc
      omega

/-- `diff(a, b)`: for connected `a`, `b`, the difference `f b - f a` shared by every solution `f` of `C`. -/
theorem diff_vs (n : Nat) (C : List (Nat × Nat × T)) (sz : Nat → Nat) (pot : Nat → T) (st : cp.WeightedUnionFind T)
    (a b : Int) (t0 : Nat) :
    ⦃fun c => ⌜c = t0 ∧ (VS n C sz pot st ∧ 0 ≤ a ∧ a < n ∧ 0 ≤ b ∧ b < n)⌝⦄ cp.WeightedUnionFind.diff st a b
    ⦃⇓ res c => ⌜(Conn C a.toNat b.toNat → res.1 = pot b.toNat - pot a.toNat) ∧ VS n C sz pot res.2 ∧
      (∀ v < n, ∀ r, RootOf res.2.par_ v r ↔ RootOf st.par_ v r) ∧ c ≤ t0 + 9 + 4 * Nat.log2 n⌝⦄ := by
  have hw := weight_vs (T := T) n C sz pot
  apply triple_pre
  rintro ⟨hV, ha0, han, hb0, hbn⟩
  mvcgen [cp.WeightedUnionFind.diff, hw]
  · rename_i s0 h0 par dif r1 par1 dif1 s1 hp1
    obtain ⟨-, hV1, -, -⟩ := hp1
    have eta : ({ par_ := par1, diff_ := dif1 } : cp.WeightedUnionFind T) = r1.2 := rfl
    rw [eta]
    exact ⟨trivial, hV1, ha0, han⟩
  · rename_i s0 h0 par dif r1 par1 dif1 s1 hp1 r2 par2 dif2 s2 hp2
    obtain ⟨⟨rb, hrb, hwb⟩, hV1, hk1, hc1⟩ := hp1
    obtain ⟨⟨ra, hra, hwa⟩, hV2, hk2, hc2⟩ := hp2
    have eta2 : ({ par_ := par2, diff_ := dif2 } : cp.WeightedUnionFind T) = r2.2 := rfl
    rw [eta2]
    refine ⟨fun hc => ?_, hV2, fun v hv r => (hk2 v hv r).trans (hk1 v hv r), by omega⟩
    have hra0 := (hk1 a.toNat (by omega) _).mp hra
    have e := (hV.conn _ (by omega) _ (by omega) _ _ hra0 hrb).mpr hc
    rw [hwb, hwa, e]
    exact sub_sub_sub_cancel_right _ _ _

open Classical in
theorem weightSum_countP (P : Nat → Prop) (n : Nat) :
    weightSum (fun i => if P i then 1 else 0) n = (List.range n).countP (fun i => decide (P i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.countP_append]
    simp only [weightSum, ih, List.countP_cons, List.countP_nil]
    split <;> simp_all

open Classical in
/-- `size(a)`: the number of vertices connected to `a`. -/
theorem size_vs (n : Nat) (C : List (Nat × Nat × T)) (sz : Nat → Nat) (pot : Nat → T) (st : cp.WeightedUnionFind T)
    (a : Int) (t0 : Nat) :
    ⦃fun c => ⌜c = t0 ∧ (VS n C sz pot st ∧ 0 ≤ a ∧ a < n)⌝⦄ cp.WeightedUnionFind.size_ st a
    ⦃⇓ res c => ⌜res.1 = ((List.range n).countP (fun v => decide (Conn C a.toNat v)) : Nat) ∧ VS n C sz pot res.2 ∧
      (∀ v < n, ∀ r, RootOf res.2.par_ v r ↔ RootOf st.par_ v r) ∧ c ≤ t0 + 4 + 2 * Nat.log2 n⌝⦄ := by
  have hr := root_vs (T := T) n C sz pot
  apply triple_pre
  rintro ⟨hV, ha0, han⟩
  mvcgen [cp.WeightedUnionFind.size_, hr]
  rename_i s0 h0 par dif r par1 dif1 s1 hpost
  obtain ⟨h0', hro, hro', hV', hkeep, -, hc⟩ := hpost
  have eta : ({ par_ := par1, diff_ := dif1 } : cp.WeightedUnionFind T) = r.2 := rfl
  rw [eta]
  refine ⟨?_, hV', hkeep, by omega⟩
  have hex := hV'.exact r.1.toNat hro'.2
  unfold rootWeight componentSize belongs at hex
  simp only [get, par1]
  have hroot := hro'.2.2
  have e1 : -r.2.par_[r.1.toNat]! = ((-r.2.par_[r.1.toNat]!).toNat : Int) := by omega
  rw [e1, hex, hV'.pre.szP, weightSum_countP]
  congr 1
  apply List.countP_congr
  intro v hv
  rw [List.mem_range] at hv
  simp only [decide_eq_true_eq]
  rw [hkeep v hv]
  exact ⟨fun h => (hV.conn _ (by omega) _ hv _ _ hro h).mp rfl, fun h => by
    obtain ⟨rv, hrv⟩ := forest_root hV.pre.cert.forest v (by rw [hV.pre.szP]; exact hv)
    have := (hV.conn _ (by omega) _ hv _ _ hro hrv).mpr h
    rw [this]; exact hrv⟩

/-- The parent of a non-root has the same root. -/
theorem rootOf_parent {ps : Array Int} {v r : Nat} (hv : v < ps.size) (h0 : 0 ≤ ps[v]!) :
    RootOf ps v r ↔ RootOf ps ps[v]!.toNat r := by
  constructor
  · rintro ⟨hr1, hr2⟩
    exact ⟨Proofs.Cpp.UnionFind.reach_next _ _ _ _ hr1 (by intro e; subst e; have := hr2.2; omega) ⟨hv, h0, rfl⟩, hr2⟩
  · rintro ⟨hr1, hr2⟩
    exact ⟨Reach.step _ _ _ ⟨hv, h0, rfl⟩ hr1, hr2⟩

theorem merge_iff' (x y L S z1 z2 : Nat) (hxy : L ≠ S) (hxy' : (x = L ∧ y = S) ∨ (x = S ∧ y = L)) :
    (if z1 = S then L else z1) = (if z2 = S then L else z2) ↔
      z1 = z2 ∨ (z1 = x ∧ z2 = y) ∨ (z1 = y ∧ z2 = x) := by
  rcases hxy' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> split_ifs <;> constructor <;> intro hh <;> omega

open Classical in
/-- Linking the root `S` under the root `L` for a new constraint `(a, b, w)` between their components: shifting the
potentials of the component of `S` by `δ` keeps everything consistent. -/
theorem link_vs {n : Nat} {C : List (Nat × Nat × T)} {sz : Nat → Nat} {pot : Nat → T} {st : cp.WeightedUnionFind T}
    (hV : VS n C sz pot st) (L S : Int) (hL0 : 0 ≤ L) (hS0 : 0 ≤ S) (hLr : IsRoot st.par_ L.toNat)
    (hSr : IsRoot st.par_ S.toNat) (hLS : L ≠ S) (hord : sz S.toNat ≤ sz L.toNat) (a b : Nat) (ha : a < n)
    (hb : b < n) (w : T)
    (hab : (RootOf st.par_ a L.toNat ∧ RootOf st.par_ b S.toNat) ∨ (RootOf st.par_ a S.toNat ∧ RootOf st.par_ b L.toNat))
    (δ dv : T) (hd : dv = pot S.toNat + δ - pot L.toNat)
    (hnew : (if RootOf st.par_ b S.toNat then pot b + δ else pot b) -
      (if RootOf st.par_ a S.toNat then pot a + δ else pot a) = w) :
    VS n (C ++ [(a, b, w)]) (Proofs.Cpp.DisjointSet.joinedSize sz L.toNat S.toNat)
      (fun v => if RootOf st.par_ v S.toNat then pot v + δ else pot v)
      ⟨Proofs.Cpp.UnionFind.link st.par_ L S, set st.diff_ S dv⟩ := by
  classical
  have hn := hV.pre.szP
  have hLS' : L.toNat ≠ S.toNat := by omega
  have hdata := Proofs.Cpp.UnionFind.link_get st.par_ L S hL0 hS0 hLr.1 hSr.1 hLS
  have hsz : (Proofs.Cpp.UnionFind.link st.par_ L S).size = n := by simp [Proofs.Cpp.UnionFind.link, set, hn]
  have hpair := Proofs.Cpp.DisjointSet.rootMass_pair_bound hV.pre.cert (by rw [hV.mass, hn]) hLr hSr hLS'
  have hcert := hV.pre.cert.link L S hL0 hS0 hLr hSr hLS hord hpair
  -- the roots after linking
  have hnewroot : ∀ v < n, ∀ r, RootOf st.par_ v r →
      RootOf (Proofs.Cpp.UnionFind.link st.par_ L S) v (if r = S.toNat then L.toNat else r) :=
    fun v _ r hr => Proofs.Cpp.DisjointSet.link_root hL0 hS0 hLr hSr hLS hr
  have hroot_ex : ∀ v < n, ∃ r, RootOf st.par_ v r := fun v hv => forest_root hV.pre.cert.forest v (by rw [hn]; exact hv)
  -- a shadow disjoint set, for the exact component sizes
  let ds : cp.DisjointSet := ⟨st.par_, Proofs.Cpp.DisjointSet.rootCount st.par_, st.par_.size⟩
  have hds : Proofs.Cpp.DisjointSet.Valid ds sz := ⟨hV.pre.cert, by rw [hV.mass, hn], rfl, rfl, by rw [hn]; exact hV.pre.fits⟩
  have hexact := Proofs.Cpp.DisjointSet.exactSizes_link ds sz hds hV.exact L S hL0 hS0 hLr hSr hLS
  refine ⟨⟨hsz, by simp [set, hV.pre.szD], hcert, ?_, hV.pre.fits⟩, ?_, hexact, ?_, ?_, ?_⟩
  · -- potentials
    intro v hv hv0
    have hvn : v < n := by rw [← hsz]; exact hv
    simp only
    rw [getElemBang_set _ _ _ _ (by rw [hV.pre.szD, ← hn]; exact hSr.1)]
    rw [hdata] at hv0 ⊢
    by_cases hvS : v = S.toNat
    · simp only [hvS, if_true]
      have h1 : RootOf st.par_ S.toNat S.toNat := ⟨Reach.refl _, hSr⟩
      have h2 : ¬ RootOf st.par_ L.toNat S.toNat := fun h => hLS' (rootOf_unique _ _ _ _ ⟨Reach.refl _, hLr⟩ h)
      rw [if_pos h1, if_neg h2, hd]
    · by_cases hvL : v = L.toNat
      · rw [if_neg hvS, if_pos hvL] at hv0; have := hLr.2; have := hSr.2; omega
      · rw [if_neg hvS, if_neg hvL] at hv0
        simp only [hvS, hvL, if_false]
        rw [hV.pre.wval v (by rw [hn]; exact hvn) hv0]
        have hp := rootOf_parent (r := S.toNat) (by rw [hn]; exact hvn) hv0
        by_cases hr : RootOf st.par_ v S.toNat
        · rw [if_pos hr, if_pos (hp.mp hr), add_sub_add_right_eq_sub]
        · rw [if_neg hr, if_neg (fun h => hr (hp.mpr h))]
  · rw [Proofs.Cpp.DisjointSet.rootMass_link hV.pre.cert L S hL0 hS0 hLr hSr hLS, hV.mass]
  · -- every constraint still holds
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · have h := hV.sat c hc
      obtain ⟨ca, cb⟩ := hV.cin c hc
      obtain ⟨r1, hr1⟩ := hroot_ex _ ca
      obtain ⟨r2, hr2⟩ := hroot_ex _ cb
      have e : r1 = r2 := (hV.conn _ ca _ cb _ _ hr1 hr2).mpr (Conn.step (Conn.refl _) ⟨c.2.2, Or.inl hc⟩)
      subst e
      simp only
      by_cases hs : r1 = S.toNat
      · subst hs; rw [if_pos hr1, if_pos hr2, add_sub_add_right_eq_sub]; exact h
      · rw [if_neg (fun h' => hs (rootOf_unique _ _ _ _ hr1 h')), if_neg (fun h' => hs (rootOf_unique _ _ _ _ hr2 h'))]
        exact h
    · simp only [List.mem_singleton] at hc; subst hc; exact hnew
  · intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact hV.cin c hc
    · simp only [List.mem_singleton] at hc; subst hc; exact ⟨ha, hb⟩
  · -- the components merge
    intro u hu v hv ru rv hru hrv
    obtain ⟨ou, hou⟩ := hroot_ex u hu
    obtain ⟨ov, hov⟩ := hroot_ex v hv
    have e1 := rootOf_unique _ _ _ _ hru (hnewroot u hu ou hou)
    have e2 := rootOf_unique _ _ _ _ hrv (hnewroot v hv ov hov)
    rw [e1, e2, Conn.snoc_iff]
    obtain ⟨oa, hoa⟩ := hroot_ex a ha
    obtain ⟨ob, hob⟩ := hroot_ex b hb
    have hcab : (oa = L.toNat ∧ ob = S.toNat) ∨ (oa = S.toNat ∧ ob = L.toNat) := by
      rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨rootOf_unique _ _ _ _ hoa h1, rootOf_unique _ _ _ _ hob h2⟩
      · exact Or.inr ⟨rootOf_unique _ _ _ _ hoa h1, rootOf_unique _ _ _ _ hob h2⟩
    rw [merge_iff' oa ob L.toNat S.toNat ou ov hLS' hcab]
    rw [← hV.conn u hu v hv _ _ hou hov, ← hV.conn u hu a ha _ _ hou hoa, ← hV.conn b hb v hv _ _ hob hov,
      ← hV.conn u hu b hb _ _ hou hob, ← hV.conn a ha v hv _ _ hoa hov]
    constructor <;> intro hh <;> omega

/-- An implied constraint can be added without changing the state. -/
theorem vs_add_implied {n : Nat} {C : List (Nat × Nat × T)} {sz : Nat → Nat} {pot : Nat → T}
    {st : cp.WeightedUnionFind T} (hV : VS n C sz pot st) {a b : Nat} (ha : a < n) (hb : b < n) (w : T)
    (hc : Conn C a b) (hw : pot b - pot a = w) : VS n (C ++ [(a, b, w)]) sz pot st := by
  refine ⟨hV.pre, hV.mass, hV.exact, fun c hcm => ?_, fun c hcm => ?_, fun u hu v hv ru rv hru hrv => ?_⟩
  · rcases List.mem_append.mp hcm with h | h
    · exact hV.sat c h
    · simp only [List.mem_singleton] at h; subst h; exact hw
  · rcases List.mem_append.mp hcm with h | h
    · exact hV.cin c h
    · simp only [List.mem_singleton] at h; subst h; exact ⟨ha, hb⟩
  · rw [hV.conn u hu v hv ru rv hru hrv, Conn.snoc_iff]
    constructor
    · intro h; exact Or.inl h
    · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact h
      · exact Conn.trans (Conn.trans h1 hc) h2
      · exact Conn.trans (Conn.trans h1 (Conn.symm hc)) h2

/-- `unite(a, b, w)`: accepts `pot b - pot a = w` unless it contradicts the accepted constraints (then `false`, and
nothing changes). -/
theorem unite_vs (n : Nat) (C : List (Nat × Nat × T)) (sz : Nat → Nat) (pot : Nat → T) (st : cp.WeightedUnionFind T)
    (a b : Int) (w : T) (t0 : Nat) :
    ⦃fun c => ⌜c = t0 ∧ (VS n C sz pot st ∧ 0 ≤ a ∧ a < n ∧ 0 ≤ b ∧ b < n)⌝⦄ cp.WeightedUnionFind.unite st a b w
    ⦃⇓ res c => ⌜(res.1 = true ↔ (¬ Conn C a.toNat b.toNat ∨ pot b.toNat - pot a.toNat = w)) ∧
      (res.1 = true → ∃ sz' pot', VS n (C ++ [(a.toNat, b.toNat, w)]) sz' pot' res.2) ∧
      (res.1 = false → VS n C sz pot res.2) ∧ c ≤ t0 + 20 + 8 * Nat.log2 n⌝⦄ := by
  have hw := weight_vs (T := T) n C sz pot
  have hr := root_vs (T := T) n C sz pot
  apply triple_pre
  rintro ⟨hV, ha0, han, hb0, hbn⟩
  mvcgen [cp.WeightedUnionFind.unite, hw, hr]
  · rename_i s0 h0 par dif r1 par1 dif1 wa s1 hp1
    obtain ⟨-, hV1, -, -⟩ := hp1
    have eta1 : ({ par_ := par1, diff_ := dif1 } : cp.WeightedUnionFind T) = r1.2 := rfl
    rw [eta1]; exact ⟨trivial, hV1, hb0, hbn⟩
  · rename_i s0 h0 par dif r1 par1 dif1 wa s1 hp1 r2 par2 dif2 wb s2 hp2
    obtain ⟨-, hV2, -, -⟩ := hp2
    have eta2 : ({ par_ := par2, diff_ := dif2 } : cp.WeightedUnionFind T) = r2.2 := rfl
    rw [eta2]; exact ⟨trivial, hV2, ha0, han⟩
  · rename_i s0 h0 par dif r1 par1 dif1 wa s1 hp1 r2 par2 dif2 wb s2 hp2 r3 par3 dif3 x s3 hp3
    obtain ⟨-, -, -, hV3, -, -, -⟩ := hp3
    have eta3 : ({ par_ := par3, diff_ := dif3 } : cp.WeightedUnionFind T) = r3.2 := rfl
    rw [eta3]; exact ⟨trivial, hV3, hb0, hbn⟩
  · rename_i s0 h0 par dif r1 par1 dif1 wa s1 hp1 r2 par2 dif2 wb s2 hp2 r3 par3 dif3 x s3 hp3 r4 par4 dif4 y hxy s4 hp4
    obtain ⟨⟨ra, hra, hwa⟩, hV1, hk1, hc1⟩ := hp1
    obtain ⟨⟨rb, hrb, hwb⟩, hV2, hk2, hc2⟩ := hp2
    obtain ⟨h30, hra3, hra3', hV3, hk3, -, hc3⟩ := hp3
    obtain ⟨h40, hrb4, hrb4', hV4, hk4, -, hc4⟩ := hp4
    have eta1 : ({ par_ := par1, diff_ := dif1 } : cp.WeightedUnionFind T) = r1.2 := rfl
    have eta2 : ({ par_ := par2, diff_ := dif2 } : cp.WeightedUnionFind T) = r2.2 := rfl
    have eta3 : ({ par_ := par3, diff_ := dif3 } : cp.WeightedUnionFind T) = r3.2 := rfl
    try simp only [eta1, eta2, eta3] at hV2 hk2 hrb hV3 hk3 hra3 hV4 hk4 hrb4
    -- the roots seen by the calls are the roots in `st`
    have hxa : r3.1.toNat = ra :=
      rootOf_unique _ _ _ _ ((hk1 _ (by omega) _).mp ((hk2 _ (by omega) _).mp hra3)) hra
    have hyb : r4.1.toNat = rb := by
      have := (hk2 _ (by omega) _).mp ((hk3 _ (by omega) _).mp hrb4)
      exact rootOf_unique _ _ _ _ this hrb
    have hrb0 := (hk1 _ (by omega) _).mp hrb
    simp only [x, y, decide_eq_true_eq] at hxy
    have hconn : Conn C a.toNat b.toNat := (hV.conn _ (by omega) _ (by omega) _ _ hra hrb0).mp (by rw [← hxa, ← hyb, hxy])
    have hdiff : wb - wa = pot b.toNat - pot a.toNat := by
      simp only [wa, wb]; rw [hwb, hwa, ← hxa, ← hyb, hxy]; abel
    have eta4 : ({ par_ := par4, diff_ := dif4 } : cp.WeightedUnionFind T) = r4.2 := rfl
    rw [eta4]
    simp only [decide_eq_true_eq, hdiff]
    refine ⟨⟨fun h => Or.inr h, fun h => h.resolve_left (fun hn => hn hconn)⟩,
      fun h => ⟨sz, pot, vs_add_implied hV4 (by omega) (by omega) w hconn h⟩, fun _ => hV4, by omega⟩
  · rename_i s0 h0 par dif r1 par1 dif1 wa s1 hp1 r2 par2 dif2 wb s2 hp2 r3 par3 dif3 x s3 hp3 r4 par4 dif4 y hxy d jp hcmp P5 P6 D6 s4 hp4
    obtain ⟨⟨ra, hra, hwa⟩, hV1, hk1, hc1⟩ := hp1
    obtain ⟨⟨rb, hrb, hwb⟩, hV2, hk2, hc2⟩ := hp2
    obtain ⟨h30, hra3, hra3', hV3, hk3, -, hc3⟩ := hp3
    obtain ⟨h40, hrb4, hrb4', hV4, hk4, -, hc4⟩ := hp4
    have eta1 : ({ par_ := par1, diff_ := dif1 } : cp.WeightedUnionFind T) = r1.2 := rfl
    have eta2 : ({ par_ := par2, diff_ := dif2 } : cp.WeightedUnionFind T) = r2.2 := rfl
    have eta3 : ({ par_ := par3, diff_ := dif3 } : cp.WeightedUnionFind T) = r3.2 := rfl
    try simp only [eta1, eta2, eta3] at hV2 hk2 hrb hV3 hk3 hra3 hV4 hk4 hrb4
    -- the roots seen by the calls are the roots in `st`
    have hxa : r3.1.toNat = ra :=
      rootOf_unique _ _ _ _ ((hk1 _ (by omega) _).mp ((hk2 _ (by omega) _).mp hra3)) hra
    have hyb : r4.1.toNat = rb := by
      have := (hk2 _ (by omega) _).mp ((hk3 _ (by omega) _).mp hrb4)
      exact rootOf_unique _ _ _ _ this hrb
    have hrb0 := (hk1 _ (by omega) _).mp hrb
    simp only [x, y, decide_eq_true_eq] at hxy
    have hra4 : RootOf r4.2.par_ a.toNat r3.1.toNat := (hk4 _ (by omega) _).mpr hra3'
    have hxyN : r3.1.toNat ≠ r4.1.toNat := by omega
    have hcert := hV4.pre.cert
    have hxr := hra4.2
    have hyr := hrb4'.2
    have hsx := hcert.rootSize _ hxr
    have hsy := hcert.rootSize _ hyr
    have hnc : ¬ Conn C a.toNat b.toNat := fun hc => hxyN (by
      have := (hV.conn _ (by omega) _ (by omega) _ _ hra hrb0).mpr hc
      omega)
    have hcmp' : -r4.2.par_[r3.1.toNat]! < -r4.2.par_[r4.1.toNat]! := by simpa [get, par4, x, y] using hcmp
    have haS : RootOf r4.2.par_ a.toNat r3.1.toNat := hra4
    have hbS : ¬ RootOf r4.2.par_ b.toNat r3.1.toNat := fun h => hxyN (rootOf_unique _ _ _ _ h hrb4')
    have hlink := link_vs hV4 r4.1 r3.1 (by omega) (by omega) hyr hxr (by omega)
      (by omega) a.toNat b.toNat (by omega) (by omega) w (Or.inr ⟨hra4, hrb4'⟩) (pot b.toNat - pot a.toNat - w) (-d)
      (by simp only [d, wa, wb]; rw [hwa, hwb, ← hxa, ← hyb]; abel) (by rw [if_neg hbS, if_pos haS]; abel)
    refine ⟨by simp [hnc], ⟨_, _, hlink⟩, fun h => absurd h (by simp), by omega⟩
  · rename_i s0 h0 par dif r1 par1 dif1 wa s1 hp1 r2 par2 dif2 wb s2 hp2 r3 par3 dif3 x s3 hp3 r4 par4 dif4 y hxy d jp hcmp P5 P6 D6 s4 hp4
    obtain ⟨⟨ra, hra, hwa⟩, hV1, hk1, hc1⟩ := hp1
    obtain ⟨⟨rb, hrb, hwb⟩, hV2, hk2, hc2⟩ := hp2
    obtain ⟨h30, hra3, hra3', hV3, hk3, -, hc3⟩ := hp3
    obtain ⟨h40, hrb4, hrb4', hV4, hk4, -, hc4⟩ := hp4
    have eta1 : ({ par_ := par1, diff_ := dif1 } : cp.WeightedUnionFind T) = r1.2 := rfl
    have eta2 : ({ par_ := par2, diff_ := dif2 } : cp.WeightedUnionFind T) = r2.2 := rfl
    have eta3 : ({ par_ := par3, diff_ := dif3 } : cp.WeightedUnionFind T) = r3.2 := rfl
    try simp only [eta1, eta2, eta3] at hV2 hk2 hrb hV3 hk3 hra3 hV4 hk4 hrb4
    -- the roots seen by the calls are the roots in `st`
    have hxa : r3.1.toNat = ra :=
      rootOf_unique _ _ _ _ ((hk1 _ (by omega) _).mp ((hk2 _ (by omega) _).mp hra3)) hra
    have hyb : r4.1.toNat = rb := by
      have := (hk2 _ (by omega) _).mp ((hk3 _ (by omega) _).mp hrb4)
      exact rootOf_unique _ _ _ _ this hrb
    have hrb0 := (hk1 _ (by omega) _).mp hrb
    simp only [x, y, decide_eq_true_eq] at hxy
    have hra4 : RootOf r4.2.par_ a.toNat r3.1.toNat := (hk4 _ (by omega) _).mpr hra3'
    have hxyN : r3.1.toNat ≠ r4.1.toNat := by omega
    have hcert := hV4.pre.cert
    have hxr := hra4.2
    have hyr := hrb4'.2
    have hsx := hcert.rootSize _ hxr
    have hsy := hcert.rootSize _ hyr
    have hnc : ¬ Conn C a.toNat b.toNat := fun hc => hxyN (by
      have := (hV.conn _ (by omega) _ (by omega) _ _ hra hrb0).mpr hc
      omega)
    have hcmp' : ¬ -r4.2.par_[r3.1.toNat]! < -r4.2.par_[r4.1.toNat]! := by simpa [get, par4, x, y] using hcmp
    have haS : ¬ RootOf r4.2.par_ a.toNat r4.1.toNat := fun h => hxyN (rootOf_unique _ _ _ _ hra4 h)
    have hbS : RootOf r4.2.par_ b.toNat r4.1.toNat := hrb4'
    have hlink := link_vs hV4 r3.1 r4.1 (by omega) (by omega) hxr hyr (by omega)
      (by omega) a.toNat b.toNat (by omega) (by omega) w (Or.inl ⟨hra4, hrb4'⟩) (w - pot b.toNat + pot a.toNat) (d)
      (by simp only [d, wa, wb]; rw [hwa, hwb, ← hxa, ← hyb]; abel) (by rw [if_pos hbS, if_neg haS]; abel)
    refine ⟨by simp [hnc], ⟨_, _, hlink⟩, fun h => absurd h (by simp), by omega⟩
  all_goals simp

theorem weightSum_single (r n : Nat) (hr : r < n) : weightSum (fun i => if i = r then 1 else 0) n = 1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [weightSum]
    by_cases h : r = n
    · subst h
      have : weightSum (fun i => if i = r then 1 else 0) r = 0 := by
        rw [Proofs.Cpp.DisjointSet.weightSum_equal (right := fun _ => 0) (fun i hi => by simp; omega)]
        clear hr ih; induction r with
        | zero => rfl
        | succ k ihk => simp [weightSum, ihk]
      simp [this]
    · rw [ih (by omega)]; simp [Ne.symm h]

theorem init_vs (n : Int) (hn0 : 0 ≤ n) (hn : n < 2 ^ 31) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.WeightedUnionFind.init (T := T) n
    ⦃⇓ st c => ⌜VS n.toNat [] (fun _ => 1) (fun _ => 0) st ∧ c = t0 + 1 + 2 * n.toNat⌝⦄ := by
  classical
  mvcgen [cp.WeightedUnionFind.init]
  rename_i s0 h0 par dif
  simp only [par, dif]
  have hget : ∀ i < n.toNat, (replicate n (-1 : Int))[i]! = -1 := by
    intro i hi; simp [replicate, getElem!_pos, hi]
  have hroot : ∀ v r, v < n.toNat → (RootOf (replicate n (-1 : Int)) v r ↔ r = v) := by
    intro v r hv
    constructor
    · intro h; exact (root_reach_eq _ _ _ (by rw [hget v hv]; omega) h.1)
    · intro e; subst e; exact ⟨Reach.refl _, by simp [replicate]; omega, by rw [hget r hv]; omega⟩
  have hsize : (replicate n (-1 : Int)).size = n.toNat := by simp [replicate]
  have hpar : ∀ i j, ¬ Parent (replicate n (-1 : Int)) i j := by
    rintro i j ⟨hi, h0, -⟩; rw [hsize] at hi; rw [hget i hi] at h0; omega
  refine ⟨⟨⟨hsize, by simp [replicate], ⟨fun i j h => absurd h (hpar i j), fun _ _ => by omega,
    fun i hi => by rw [hsize]; rw [hsize] at hi; omega, fun i j h => absurd h (hpar i j),
    fun i hi => by rw [hget i (by rw [← hsize]; exact hi.1)]; rfl⟩,
    fun v hv h0 => by rw [hsize] at hv; rw [hget v hv] at h0; omega, by omega⟩, ?_, ?_, fun c hc => by simp at hc,
    fun c hc => by simp at hc, fun a ha b hb ra rb hra hrb => ?_⟩, by omega⟩
  · unfold rootMass rootWeight
    rw [hsize, Proofs.Cpp.DisjointSet.weightSum_equal (right := fun _ => 1) (fun i hi => by rw [hget i hi]; rfl),
      Proofs.Cpp.DisjointSet.weightSum_ones]
  · intro r hr
    have hrn : r < n.toNat := by rw [← hsize]; exact hr.1
    unfold rootWeight componentSize belongs
    rw [hget r hrn, hsize]
    rw [Proofs.Cpp.DisjointSet.weightSum_equal (right := fun i => if i = r then 1 else 0) (fun i hi => by
      simp only [hroot i r hi]; by_cases h : r = i <;> simp [h, eq_comm]), weightSum_single r _ hrn]
    rfl
  · rw [(hroot a ra ha).mp hra, (hroot b rb hb).mp hrb]
    constructor
    · rintro rfl; exact Conn.refl _
    · intro h
      cases h with
      | refl => rfl
      | step _ he => obtain ⟨w, hw⟩ := he; simp at hw

end Proofs.Cpp.WeightedUnionFind
