import Proofs.Cpp.Gen.RollbackUnionFind
import Proofs.Cpp.WeightedUnionFind

/-! # `RollbackUnionFind` (library/union_find/rollback_union_find.hpp)

`Hist n E st`: `st` is the state after the merges `E` (latest first), and the stacks `child_` / `old_` undo them one
by one. Two vertices have the same root iff `E` links them (`Linked`, `linked_iff`). The forest facts are those of
`Proofs.Cpp.WeightedUnionFind` with trivial potentials (all 0). -/

open Std.Do Proofs.Cpp Proofs.Cpp.Gen Proofs.WufMath
open Proofs.Cpp.UnionFind (Parent Reach IsRoot RootOf rootOf_unique link link_get)
open Proofs.Cpp.DisjointSet (SizeCertificate ExactSizes rootMass rootWeight componentSize belongs weightSum rootCount)
open Proofs.Cpp.WeightedUnionFind (VS link_vs forest_root reach_snoc pow_le_log2' weightSum_countP weightSum_single)

namespace Proofs.Cpp.RollbackUnionFind

/-- The merges as constraints with trivial weights, oldest first. -/
def tri (E : List (Nat × Nat)) : List (Nat × Nat × Int) := (E.map (fun e => (e.1, e.2, 0))).reverse

/-- `x` and `y` are in the same component of the graph with the edges `E`. -/
def Linked (E : List (Nat × Nat)) (x y : Nat) : Prop := Conn (tri E) x y

theorem linked_iff (E : List (Nat × Nat)) (x y : Nat) :
    Linked E x y ↔ Relation.EqvGen (fun a b => (a, b) ∈ E) x y := by
  have hm : ∀ a b w, (a, b, w) ∈ tri E → (a, b) ∈ E := by
    intro a b w h
    simp only [tri, List.mem_reverse, List.mem_map] at h
    obtain ⟨e, he, h⟩ := h
    simp only [Prod.mk.injEq] at h
    rw [← h.1, ← h.2.1]; exact he
  have hm' : ∀ a b, (a, b) ∈ E → (a, b, 0) ∈ tri E := fun a b h => by simp [tri, h]
  constructor
  · intro h
    induction h with
    | refl => exact Relation.EqvGen.refl _
    | step _ he ih =>
      obtain ⟨w, hw | hw⟩ := he
      · exact ih.trans _ _ _ (Relation.EqvGen.rel _ _ (hm _ _ _ hw))
      · exact ih.trans _ _ _ ((Relation.EqvGen.rel _ _ (hm _ _ _ hw)).symm _ _)
  · intro h
    induction h with
    | rel a b h => exact Conn.step (Conn.refl _) ⟨0, Or.inl (hm' _ _ h)⟩
    | refl => exact Conn.refl _
    | symm _ _ _ ih => exact Conn.symm ih
    | trans _ _ _ _ _ ih1 ih2 => exact Conn.trans ih1 ih2

/-- The parent array represents the components of `E`, and every merge removed one root. -/
def Good (n : Nat) (E : List (Nat × Nat)) (par : Array Int) : Prop :=
  (∃ sz d, VS n (tri E) sz (fun _ => 0) ⟨par, d⟩) ∧ rootCount par + E.length = n

/-- `st` is the state after the merges `E` (latest first). -/
def Hist (n : Nat) : List (Nat × Nat) → cp.RollbackUnionFind → Prop
  | [], st => st.child_ = ([] : List Int).toArray ∧ st.old_ = ([] : List Int).toArray ∧ Good n [] st.par_
  | e :: E, st => Good n (e :: E) st.par_ ∧ ∃ p0 c0 o0 L S, Hist n E ⟨p0, c0, o0⟩ ∧ 0 ≤ L ∧ 0 ≤ S ∧
      L.toNat < p0.size ∧ S.toNat < p0.size ∧ L ≠ S ∧ st = ⟨link p0 L S, c0.push S, o0.push (get p0 S)⟩

theorem Hist.good {n : Nat} {E : List (Nat × Nat)} {st : cp.RollbackUnionFind} (h : Hist n E st) :
    Good n E st.par_ := by
  cases E with
  | nil => exact h.2.2
  | cons e E => exact h.1

theorem Hist.size {n : Nat} {E : List (Nat × Nat)} {st : cp.RollbackUnionFind} (h : Hist n E st) :
    st.child_.size = E.length := by
  induction E generalizing st with
  | nil => rw [h.1]; rfl
  | cons e E ih =>
    obtain ⟨-, p0, c0, o0, L, S, h0, -, -, -, -, -, rfl⟩ := h
    have := ih h0
    simpa using this

theorem root_spec (n : Nat) (E : List (Nat × Nat)) (st : cp.RollbackUnionFind) (hG : Good n E st.par_) (a : Int)
    (ha0 : 0 ≤ a) (ha : a < n) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.RollbackUnionFind.root st a
    ⦃⇓ r c => ⌜0 ≤ r ∧ RootOf st.par_ a.toNat r.toNat ∧ c ≤ t0 + 2 + Nat.log2 n⌝⦄ := by
  obtain ⟨⟨sz, d, hV⟩, -⟩ := hG
  have hP := hV.pre
  have hn : st.par_.size = n := hP.szP
  have hc : SizeCertificate st.par_ sz := hP.cert
  have hF := hc.forest
  have han : a.toNat < st.par_.size := by omega
  mvcgen [cp.RollbackUnionFind.root]
  case vc1.inv =>
    exact ⟨fun q c => ⌜0 ≤ q ∧ Reach st.par_ a.toNat q.toNat ∧ ∃ k, 2 ^ k ≤ sz q.toNat ∧ c = t0 + 1 + k⌝,
      fun q c => ⌜0 ≤ q ∧ Reach st.par_ a.toNat q.toNat ∧ st.par_[q.toNat]! < 0 ∧
        ∃ k, 2 ^ k ≤ sz q.toNat ∧ c = t0 + 2 + k⌝,
      fun q => Proofs.Cpp.DisjointSet.heightRank st.par_.size sz q.toNat⟩
  case vc4.pre =>
    have hpos := hc.positive a.toNat han
    refine ⟨⟨ha0, Reach.refl _, 0, by simp; omega, by omega⟩, ?_⟩
    have := Proofs.Cpp.DisjointSet.heightRank_bounds st.par_.size sz a.toNat
    have : st.par_.size.log2 ≤ st.par_.size := Nat.log2_le_self _
    have := hP.fits
    simp only [fuel]; omega
  case vc2.step.isTrue =>
    rename_i s0 h0 par b s1 hcon hbrk
    obtain ⟨h1, h2, k, hk, hcost⟩ := hcon
    have hbrk : st.par_[b.toNat]! < 0 := by simpa [get, par] using hbrk
    exact ⟨h1, h2, hbrk, k, hk, by omega⟩
  case vc3.step.isFalse =>
    rename_i s0 h0 par b s1 hcon hcond r1
    obtain ⟨h1, h2, k, hk, hcost⟩ := hcon
    have hcond : 0 ≤ st.par_[b.toNat]! := by simpa [get, par] using hcond
    have hin := hc.reach_inside h2 han
    have hpar : Parent st.par_ b.toNat st.par_[b.toNat]!.toNat := ⟨hin, hcond, rfl⟩
    have hdbl := hc.doubles _ _ hpar
    have hdec := hF.decrease b.toNat hin hcond
    simp only [r1, par, get]
    exact ⟨⟨hcond, reach_snoc h2 hpar, k + 1, by rw [pow_succ]; omega, by omega⟩, hdec⟩
  case vc5.post.success =>
    rename_i s0 h0 par q s1 hd
    obtain ⟨h1, h2, h3, k, hk, hcost⟩ := hd
    have hin := hc.reach_inside h2 han
    have hb := pow_le_log2' (le_trans hk (hc.bounded _ hin))
    rw [hn] at hb
    exact ⟨h1, ⟨h2, hin, h3⟩, by omega⟩
  all_goals simp

theorem root_pre (n : Nat) (E : List (Nat × Nat)) (st : cp.RollbackUnionFind) (a : Int) (t0 : Nat) :
    ⦃fun c => ⌜c = t0 ∧ (Good n E st.par_ ∧ 0 ≤ a ∧ a < n)⌝⦄ cp.RollbackUnionFind.root st a
    ⦃⇓ r c => ⌜0 ≤ r ∧ RootOf st.par_ a.toNat r.toNat ∧ c ≤ t0 + 2 + Nat.log2 n⌝⦄ :=
  Proofs.Cpp.WeightedUnionFind.triple_pre (fun h => root_spec n E st h.1 a h.2.1 h.2.2 t0)

/-- Two vertices have the same root iff they are linked. -/
theorem Good.conn {n : Nat} {E : List (Nat × Nat)} {par : Array Int} (h : Good n E par) {a b ra rb : Nat}
    (ha : a < n) (hb : b < n) (hra : RootOf par a ra) (hrb : RootOf par b rb) : ra = rb ↔ Linked E a b := by
  obtain ⟨⟨sz, d, hV⟩, -⟩ := h
  exact hV.conn a ha b hb ra rb hra hrb

theorem hist_merge {n : Nat} {E : List (Nat × Nat)} {st : cp.RollbackUnionFind} (hH : Hist n E st) {a b : Nat}
    (ha : a < n) (hb : b < n) {L S : Int} (hL0 : 0 ≤ L) (hS0 : 0 ≤ S) (hLS : L ≠ S)
    (hab : (RootOf st.par_ a L.toNat ∧ RootOf st.par_ b S.toNat) ∨
      (RootOf st.par_ a S.toNat ∧ RootOf st.par_ b L.toNat))
    (hord : st.par_[L.toNat]! ≤ st.par_[S.toNat]!) :
    ¬ Linked E a b ∧ Hist n ((a, b) :: E)
      ⟨link st.par_ L S, st.child_.push S, st.old_.push (get st.par_ S)⟩ := by
  have hG := hH.good
  have hLr : IsRoot st.par_ L.toNat := by rcases hab with h | h; exacts [h.1.2, h.2.2]
  have hSr : IsRoot st.par_ S.toNat := by rcases hab with h | h; exacts [h.2.2, h.1.2]
  refine ⟨fun hl => ?_, ⟨?_, st.par_, st.child_, st.old_, L, S, hH, hL0, hS0, hLr.1, hSr.1, hLS, rfl⟩⟩
  · rcases hab with h | h
    · have := (hG.conn ha hb h.1 h.2).2 hl; omega
    · have := (hG.conn ha hb h.1 h.2).2 hl; omega
  · obtain ⟨⟨sz, d, hV⟩, hcnt⟩ := hG
    have hc : SizeCertificate st.par_ sz := hV.pre.cert
    have hsz : sz S.toNat ≤ sz L.toNat := by
      rw [hc.rootSize _ hLr, hc.rootSize _ hSr]; omega
    have h := link_vs hV L S hL0 hS0 hLr hSr hLS hsz a b ha hb 0 hab 0 0 (by simp) (by simp)
    have hk := Proofs.Cpp.DisjointSet.rootCount_link hc L S hL0 hS0 hLr hSr hLS
    refine ⟨⟨Proofs.Cpp.DisjointSet.joinedSize sz L.toNat S.toNat, set d S 0, ?_⟩, ?_⟩
    · have e : tri ((a, b) :: E) = tri E ++ [(a, b, 0)] := by simp [tri]
      rw [e]
      simpa using h
    · simp only [List.length_cons]; omega

theorem hist_undo {n : Nat} {E : List (Nat × Nat)} {par ch ol : Array Int} (hH : Hist n E ⟨par, ch, ol⟩)
    (hE : 0 < E.length) :
    Hist n (E.drop 1) ⟨set (set par (get par (back ch)) (get par (get par (back ch)) - back ol)) (back ch) (back ol),
      ch.pop, ol.pop⟩ := by
  cases E with
  | nil => simp at hE
  | cons e E =>
    obtain ⟨-, p0, c0, o0, L, S, h0, hL0, hS0, hL, hS, hne, heq⟩ := hH
    simp only [cp.RollbackUnionFind.mk.injEq] at heq
    obtain ⟨rfl, rfl, rfl⟩ := heq
    have hb1 : back (c0.push S) = S := by simp [back]
    have hb2 : back (o0.push (get p0 S)) = get p0 S := by simp [back]
    have hg := link_get p0 L S hL0 hS0 hL hS hne
    have hgS : get (link p0 L S) S = L := by rw [get_eq, hg, if_pos rfl]
    have hgL : get (link p0 L S) L = p0[L.toNat]! + p0[S.toNat]! := by
      rw [get_eq, hg, if_neg (by omega), if_pos rfl]
    have hls : (link p0 L S).size = p0.size := by simp [link]
    have hp : set (set (link p0 L S) L (p0[L.toNat]! + p0[S.toNat]! - p0[S.toNat]!)) S p0[S.toNat]! = p0 := by
      apply Array.ext
      · simp [hls]
      · intro i h1 h2
        have h3 := getElemBang_set (set (link p0 L S) L (p0[L.toNat]! + p0[S.toNat]! - p0[S.toNat]!)) S p0[S.toNat]! i
          (by simp [hls]; omega)
        rw [getElemBang_set (link p0 L S) L _ _ (by rw [hls]; exact hL), hg] at h3
        rw [← getElem!_pos _ i h1, ← getElem!_pos _ i h2, h3]
        split
        · next e => rw [e]
        · split
          · next e => rw [e]; omega
          · rfl
    rw [hb1, hb2, hgS, hgL, get_eq, hp]
    simpa using h0

theorem same_spec (n : Nat) (E : List (Nat × Nat)) (st : cp.RollbackUnionFind) (hH : Hist n E st) (a b : Int)
    (ha0 : 0 ≤ a) (ha : a < n) (hb0 : 0 ≤ b) (hb : b < n) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.RollbackUnionFind.same st a b
    ⦃⇓ r c => ⌜(r = true ↔ Linked E a.toNat b.toNat) ∧ c ≤ t0 + 5 + 2 * Nat.log2 n⌝⦄ := by
  have hG := hH.good
  have hA := root_pre n E
  mvcgen [cp.RollbackUnionFind.same, hA]
  case vc3.post.success.post.success =>
    rename_i s0 h0 par ch ol x s1 hx y s2 hy
    have hcn := hG.conn (by omega) (by omega) hx.2.1 hy.2.1
    refine ⟨?_, by omega⟩
    rw [← hcn, decide_eq_true_eq]
    omega
  all_goals first | exact ⟨trivial, hG, ha0, ha⟩ | exact ⟨trivial, hG, hb0, hb⟩ | simp

open Classical in
theorem size_spec (n : Nat) (E : List (Nat × Nat)) (st : cp.RollbackUnionFind) (hH : Hist n E st) (a : Int)
    (ha0 : 0 ≤ a) (ha : a < n) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.RollbackUnionFind.size_ st a
    ⦃⇓ r c => ⌜r = ((List.range n).countP (fun v => decide (Linked E a.toNat v)) : Nat) ∧
      c ≤ t0 + 3 + Nat.log2 n⌝⦄ := by
  have hG := hH.good
  have hA := root_pre n E
  mvcgen [cp.RollbackUnionFind.size_, hA]
  case vc2.post.success =>
    rename_i s0 h0 par ch ol x s1 hx
    obtain ⟨hx0, hxr, hxc⟩ := hx
    have hxr : RootOf st.par_ a.toNat x.toNat := hxr
    refine ⟨?_, by omega⟩
    have hG' := hG
    obtain ⟨⟨sz, d, hV⟩, -⟩ := hG'
    have hn : st.par_.size = n := hV.pre.szP
    have hex := hV.exact x.toNat hxr.2
    unfold rootWeight componentSize belongs at hex
    have hroot := hxr.2.2
    change -st.par_[x.toNat]! = _
    have e1 : -st.par_[x.toNat]! = ((-st.par_[x.toNat]!).toNat : Int) := by omega
    rw [e1, hex, hn, weightSum_countP]
    congr 1
    apply List.countP_congr
    intro v hv
    rw [List.mem_range] at hv
    simp only [decide_eq_true_eq]
    exact ⟨fun h => (hG.conn (by omega) hv hxr h).mp rfl, fun h => by
      obtain ⟨rv, hrv⟩ := forest_root hV.pre.cert.forest v (by rw [hn]; exact hv)
      rw [(hG.conn (by omega) hv hxr hrv).mpr h]; exact hrv⟩
  all_goals first | exact ⟨trivial, hG, ha0, ha⟩ | simp

theorem unite_spec (n : Nat) (E : List (Nat × Nat)) (st : cp.RollbackUnionFind) (hH : Hist n E st) (a b : Int)
    (ha0 : 0 ≤ a) (ha : a < n) (hb0 : 0 ≤ b) (hb : b < n) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.RollbackUnionFind.unite st a b
    ⦃⇓ r c => ⌜(r.1 = true ↔ ¬ Linked E a.toNat b.toNat) ∧
      Hist n (if r.1 then (a.toNat, b.toNat) :: E else E) r.2 ∧ c ≤ t0 + 7 + 2 * Nat.log2 n⌝⦄ := by
  have hG := hH.good
  have hA := root_pre n E
  mvcgen [cp.RollbackUnionFind.unite, hA]
  case vc3.post.success.post.success.isTrue =>
    rename_i s0 h0 par ch ol x s1 hx y hxy s2 hy
    have hcn := hG.conn (by omega) (by omega) hx.2.1 hy.2.1
    simp only [decide_eq_true_eq] at hxy
    refine ⟨?_, by simpa [par, ch, ol] using hH, by omega⟩
    have : Linked E a.toNat b.toNat := hcn.1 (by rw [hxy])
    simp [this]
  case vc4.post.success.post.success.isFalse.isTrue =>
    rename_i s0 h0 par ch ol x s1 hx y hxy jp hgt s2 hy ch2 ol2 par1 par2
    simp only [decide_eq_true_eq] at hxy hgt
    obtain ⟨m1, m2⟩ := hist_merge hH (a := a.toNat) (b := b.toNat) (by omega) (by omega) hy.1 hx.1 (Ne.symm hxy)
      (Or.inr ⟨hx.2.1, hy.2.1⟩) (le_of_lt hgt)
    refine ⟨by simp [m1], ?_, by omega⟩
    rw [if_pos trivial]
    exact m2
  case vc5.post.success.post.success.isFalse.isFalse =>
    rename_i s0 h0 par ch ol x s1 hx y hxy jp hgt s2 hy ch2 ol2 par1 par2
    simp only [decide_eq_true_eq] at hxy hgt
    obtain ⟨m1, m2⟩ := hist_merge hH (a := a.toNat) (b := b.toNat) (by omega) (by omega) hx.1 hy.1 hxy
      (Or.inl ⟨hx.2.1, hy.2.1⟩) (not_lt.1 hgt)
    refine ⟨by simp [m1], ?_, by omega⟩
    rw [if_pos trivial]
    exact m2
  all_goals first | exact ⟨trivial, hG, ha0, ha⟩ | exact ⟨trivial, hG, hb0, hb⟩ | simp

theorem snapshot_spec (n : Nat) (E : List (Nat × Nat)) (st : cp.RollbackUnionFind) (hH : Hist n E st) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.RollbackUnionFind.snapshot st ⦃⇓ r c => ⌜r = E.length ∧ c = t0 + 1⌝⦄ := by
  have hs := hH.size
  mvcgen [cp.RollbackUnionFind.snapshot]
  rename_i s0 h0 ch
  have e : size ch = E.length := by simp only [size, ch, hs]
  exact ⟨e, by omega⟩

theorem rollback_spec (n : Nat) (E : List (Nat × Nat)) (st : cp.RollbackUnionFind) (hH : Hist n E st) (s : Int)
    (hs0 : 0 ≤ s) (hs : s ≤ E.length) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.RollbackUnionFind.rollback st s
    ⦃⇓ r c => ⌜Hist n (E.drop (E.length - s.toNat)) r ∧ c = t0 + 2 + (E.length - s.toNat)⌝⦄ := by
  mvcgen [cp.RollbackUnionFind.rollback]
  case vc1.inv =>
    exact ⟨fun q c => ⌜∃ k, k + s.toNat ≤ E.length ∧ Hist n (E.drop k) ⟨q.1, q.2.1, q.2.2⟩ ∧ c = t0 + 1 + k⌝,
      fun q c => ⌜Hist n (E.drop (E.length - s.toNat)) ⟨q.1, q.2.1, q.2.2⟩ ∧ c = t0 + 2 + (E.length - s.toNat)⌝,
      fun q => q.2.1.size⟩
  case vc2.step.isTrue =>
    rename_i s0 h0 par0 ch0 ol0 b par ss ch ol s1 hc hcond
    obtain ⟨k, hk, hk2, hk3⟩ := hc
    have hsz := hk2.size
    simp only [List.length_drop] at hsz
    have hcond : ¬ (b.2.1.size : Int) > s := by simpa [size, ch, ss] using hcond
    have e : E.length - s.toNat = k := by omega
    rw [e]
    exact ⟨hk2, by omega⟩
  case vc3.step.isFalse =>
    rename_i s0 h0 par0 ch0 ol0 b par ss ch ol s1 hc hcond y w ch2 ol2 x par1 par2
    obtain ⟨k, hk, hk2, hk3⟩ := hc
    have hsz := hk2.size
    simp only [List.length_drop] at hsz
    have hcond : (b.2.1.size : Int) > s := by simpa [size, ch, ss] using hcond
    have hu := hist_undo hk2 (by simp; omega)
    rw [List.drop_drop] at hu
    refine ⟨⟨k + 1, by omega, hu, by omega⟩, ?_⟩
    simp only [ch2, ch, ss, Array.size_pop]
    omega
  case vc4.pre =>
    refine ⟨⟨0, by omega, hH, by omega⟩, ?_⟩
    have hsz := hH.size
    obtain ⟨⟨sz, d, hV⟩, hcnt⟩ := hH.good
    have := hV.pre.fits
    have hm : st.child_.size < fuel := by simp only [fuel]; omega
    exact hm
  case vc5.post.success =>
    rename_i s0 h0 par0 ch0 ol0 b par ss ch ol s1 hd
    exact hd
  all_goals simp

theorem good_init (n : Int) (hn : n < 2 ^ 31) : Good n.toNat [] (replicate n (-1)) := by
  classical
  have hget : ∀ i < n.toNat, (replicate n (-1 : Int))[i]! = -1 := by
    intro i hi; simp [replicate, getElem!_pos, hi]
  have hroot : ∀ v r, v < n.toNat → (RootOf (replicate n (-1 : Int)) v r ↔ r = v) := by
    intro v r hv
    constructor
    · intro h; exact (Proofs.Cpp.UnionFind.root_reach_eq _ _ _ (by rw [hget v hv]; omega) h.1)
    · intro e; subst e; exact ⟨Reach.refl _, by simp [replicate]; omega, by rw [hget r hv]; omega⟩
  have hsize : (replicate n (-1 : Int)).size = n.toNat := by simp [replicate]
  have hpar : ∀ i j, ¬ Parent (replicate n (-1 : Int)) i j := by
    rintro i j ⟨hi, h0, -⟩; rw [hsize] at hi; rw [hget i hi] at h0; omega
  refine ⟨⟨fun _ => 1, replicate n (0 : Int), ⟨⟨hsize, by simp [replicate], ⟨fun i j h => absurd h (hpar i j), fun _ _ => by omega,
    fun i hi => by rw [hsize]; rw [hsize] at hi; omega, fun i j h => absurd h (hpar i j),
    fun i hi => by rw [hget i (by rw [← hsize]; exact hi.1)]; rfl⟩,
    fun v hv h0 => by rw [hsize] at hv; rw [hget v hv] at h0; omega, by omega⟩, ?_, ?_, fun c hc => by simp [tri] at hc,
    fun c hc => by simp [tri] at hc, fun a ha b hb ra rb hra hrb => ?_⟩⟩, ?_⟩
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
      | step _ he => obtain ⟨w, hw⟩ := he; simp [tri] at hw
  · unfold rootCount
    rw [hsize, Proofs.Cpp.DisjointSet.weightSum_equal (right := fun _ => 1) (fun i hi => by
      unfold Proofs.Cpp.DisjointSet.isRootCount; rw [hget i hi]; rfl), Proofs.Cpp.DisjointSet.weightSum_ones]
    rfl

theorem init_spec (n : Int) (hn0 : 0 ≤ n) (hn : n < 2 ^ 31) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.RollbackUnionFind.init n
    ⦃⇓ st c => ⌜Hist n.toNat [] st ∧ c = t0 + 1 + n.toNat⌝⦄ := by
  mvcgen [cp.RollbackUnionFind.init]
  case vc1 =>
    rename_i s0 h0 par ch ol
    exact ⟨⟨rfl, rfl, good_init n hn⟩, by omega⟩

end Proofs.Cpp.RollbackUnionFind
