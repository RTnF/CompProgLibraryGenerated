import Proofs.Cpp.Gen.AuxiliaryTree
import Proofs.Cpp.Hld
import Proofs.Cpp.SortUtil
import Proofs.Cpp.EulerianTrail

/-! # The auxiliary tree (library/tree/auxiliary_tree.hpp)

The vertices are handled by their positions (`vx`: the vertex at a position). `InS`: the vertices of the positions `P`
and the lowest common ancestors of neighbours; `inS_closed`: this set is closed under the lowest common ancestor.
`AuxTree` is the contract; `auxiliary_tree_spec` proves it, with the number of steps. -/

open Std.Do Proofs.Cpp Proofs.Cpp.Gen Proofs.HldMath Proofs.Cpp.Hld

namespace Proofs.Cpp.AuxiliaryTree

variable {n root : Nat} {p d : Nat → Nat} {h : cp.HLD}

theorem lca_int (T : Rooted n root p d) (V : Valid n root p d h) (hn : n < 2 ^ 30) (u v : Int)
    (hu : 0 ≤ u ∧ u.toNat < n) (hv : 0 ≤ v ∧ v.toNat < n) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.HLD.lca h u v
    ⦃⇓ r c => ⌜(0 ≤ r ∧ IsLca p u.toNat v.toNat r.toNat) ∧ c ≤ t0 + 2 + 2 * Nat.log2 n⌝⦄ := by
  have h := lca_spec T V hn u.toNat v.toNat hu.2 hv.2 t0
  rw [Int.toNat_of_nonneg hu.1, Int.toNat_of_nonneg hv.1] at h
  mvcgen [h]
  exact fun a b c => ⟨⟨a, b⟩, c⟩

theorem pos_int (V : Valid n root p d h) (v : Int) (hv : 0 ≤ v ∧ v.toNat < n) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.HLD.pos h v
    ⦃⇓ r c => ⌜r = h.pos_[v.toNat]! ∧ c = t0 + 1⌝⦄ := by
  have h := pos_spec V v.toNat hv.2 t0
  rw [Int.toNat_of_nonneg hv.1] at h
  mvcgen [h]
  exact fun a b c e f => ⟨a, f⟩

/-! ## Lowest common ancestors -/

theorem lca_unique (T : Rooted n root p d) {u v a b : Nat} (hu : u < n) (ha : IsLca p u v a) (hb : IsLca p u v b) :
    a = b := by
  have h1 : Desc p a b := hb.2.2 a ha.1 ha.2.1
  have h2 : Desc p b a := ha.2.2 b hb.1 hb.2.1
  have e1 := (desc_depth T (desc_lt T hu hb.1) h1).1
  have e2 := (desc_depth T (desc_lt T hu ha.1) h2).1
  exact desc_unique T (desc_lt T hu ha.1) (desc_refl a) h2 (by omega)

theorem comparable (T : Rooted n root p d) {a b x : Nat} (hx : x < n) (ha : Desc p a x) (hb : Desc p b x) :
    Desc p a b ∨ Desc p b a := by
  rcases Nat.le_total (d a) (d b) with e | e
  · exact Or.inl (anc_comparable T hx ha hb e)
  · exact Or.inr (anc_comparable T hx hb ha e)

/-- The lowest common ancestor of `u` and `w` is that of `u` and `m` or of `m` and `w`, for `m` between them. -/
theorem three (T : Rooted n root p d) (V : Valid n root p d h) {u m w a : Nat} (hu : u < n) (hm : m < n) (hw : w < n)
    (h1 : h.pos_[u]!.toNat ≤ h.pos_[m]!.toNat) (h2 : h.pos_[m]!.toNat ≤ h.pos_[w]!.toNat) (ha : IsLca p u w a) :
    IsLca p u m a ∨ IsLca p m w a := by
  have han := desc_lt T hu ha.1
  have e1 := (V.posSub a han u hu).mp ha.1
  have e2 := (V.posSub a han w hw).mp ha.2.1
  have ham : Desc p a m := (V.posSub a han m hm).mpr (by omega)
  obtain ⟨b, hb⟩ := lca_exists T hu hm
  obtain ⟨c, hc⟩ := lca_exists T hm hw
  rcases comparable T hm hb.2.1 hc.1 with e | e
  · have hba : Desc p b a := ha.2.2 b hb.1 (desc_trans e hc.2.1)
    exact Or.inl ⟨ha.1, ham, fun x x1 x2 => desc_trans (hb.2.2 x x1 x2) hba⟩
  · have hca : Desc p c a := ha.2.2 c (desc_trans e hb.1) hc.2.1
    exact Or.inr ⟨ham, ha.2.1, fun x x1 x2 => desc_trans (hc.2.2 x x1 x2) hca⟩

/-! ## Positions -/

/-- The vertex at the position `x`. -/
def vx (h : cp.HLD) (x : Int) : Nat := h.order_[x.toNat]!.toNat

/-- `x` is the position of a vertex. -/
def Posn (n : Nat) (h : cp.HLD) (x : Int) : Prop := ∃ v < n, x = h.pos_[v]!

theorem vx_pos (V : Valid n root p d h) {v : Nat} (hv : v < n) : vx h (h.pos_[v]!) = v := by
  unfold vx; rw [V.ord v hv]; simp

theorem posn_facts (V : Valid n root p d h) {x : Int} (hx : Posn n h x) :
    vx h x < n ∧ h.pos_[vx h x]! = x ∧ h.order_[x.toNat]! = (vx h x : Int) ∧ 0 ≤ x := by
  obtain ⟨v, hv, rfl⟩ := hx
  rw [vx_pos V hv]
  exact ⟨hv, rfl, V.ord v hv, V.posNN v hv⟩

/-- Positions in strictly increasing order. -/
def SP (n : Nat) (h : cp.HLD) (P : Array Int) : Prop :=
  P.toList.Pairwise (· < ·) ∧ ∀ i < P.size, Posn n h P[i]!

theorem sp_lt {P : Array Int} (hP : SP n h P) {i j : Nat} (hij : i < j) (hj : j < P.size) : P[i]! < P[j]! :=
  Proofs.Cpp.SortUtil.strict_idx P hP.1 i j hij hj

theorem sp_pos (V : Valid n root p d h) {P : Array Int} (hP : SP n h P) {i j : Nat} (hij : i < j) (hj : j < P.size) :
    h.pos_[vx h P[i]!]!.toNat < h.pos_[vx h P[j]!]!.toNat := by
  have h1 := posn_facts V (hP.2 i (by omega))
  have h2 := posn_facts V (hP.2 j hj)
  have := sp_lt hP hij hj
  rw [h1.2.1, h2.2.1]
  omega

theorem mem_idx (P : Array Int) (x : Int) : x ∈ P.toList ↔ ∃ i < P.size, P[i]! = x := by
  constructor
  · intro hx
    obtain ⟨i, hi, e⟩ := List.getElem_of_mem hx
    simp only [Array.length_toList] at hi
    exact ⟨i, hi, by rw [getElem!_pos P i hi]; simpa using e⟩
  · rintro ⟨i, hi, rfl⟩
    rw [getElem!_pos P i hi]
    exact Array.getElem_mem_toList hi

/-- The sorted distinct values of positions. -/
theorem sp_unique (q : Array Int) (hq : ∀ i < q.size, Posn n h q[i]!) :
    SP n h (unique (sort q)) ∧ (∀ x, x ∈ (unique (sort q)).toList ↔ x ∈ q.toList) ∧
      (unique (sort q)).size ≤ q.size := by
  have hu := Proofs.Cpp.SortUtil.unique_sorted (sort q) (Proofs.Cpp.SortUtil.sort_sorted q)
  have hm : ∀ x, x ∈ (unique (sort q)).toList ↔ x ∈ q.toList := fun x => by
    rw [hu.2, (Proofs.Cpp.SortUtil.sort_perm q).mem_iff]
  refine ⟨⟨hu.1, fun i hi => ?_⟩, hm, ?_⟩
  · obtain ⟨j, hj, e⟩ := (mem_idx q _).mp ((hm _).mp ((mem_idx _ _).mpr ⟨i, hi, rfl⟩))
    rw [← e]; exact hq j hj
  · have := Proofs.Cpp.SortUtil.unique_size (sort q)
    rw [Proofs.Cpp.SortUtil.sort_size] at this
    exact this

/-- The vertices of `P` and the lowest common ancestors of neighbours. -/
def InS (p : Nat → Nat) (h : cp.HLD) (P : Array Int) (a : Nat) : Prop :=
  (∃ i < P.size, a = vx h P[i]!) ∨ ∃ i, i + 1 < P.size ∧ IsLca p (vx h P[i]!) (vx h P[i + 1]!) a

theorem inS_lt (T : Rooted n root p d) (V : Valid n root p d h) {P : Array Int} (hP : SP n h P) {a : Nat}
    (ha : InS p h P a) : a < n := by
  rcases ha with ⟨i, hi, rfl⟩ | ⟨i, hi, ha⟩
  · exact (posn_facts V (hP.2 i hi)).1
  · exact desc_lt T (posn_facts V (hP.2 i (by omega))).1 ha.1

theorem consecutive (T : Rooted n root p d) (V : Valid n root p d h) {P : Array Int} (hP : SP n h P) :
    ∀ k i, i + (k + 1) < P.size → ∀ a, IsLca p (vx h P[i]!) (vx h P[i + (k + 1)]!) a →
      ∃ j, j + 1 < P.size ∧ IsLca p (vx h P[j]!) (vx h P[j + 1]!) a := by
  intro k
  induction k with
  | zero => intro i hi a ha; exact ⟨i, hi, ha⟩
  | succ k ih =>
    intro i hi a ha
    have e1 := sp_pos V hP (show i < i + 1 by omega) (by omega)
    have e2 := sp_pos V hP (show i + 1 < i + (k + 1 + 1) by omega) hi
    rcases three T V (posn_facts V (hP.2 i (by omega))).1 (posn_facts V (hP.2 (i + 1) (by omega))).1
      (posn_facts V (hP.2 _ hi)).1 e1.le e2.le ha with c | c
    · exact ⟨i, by omega, c⟩
    · exact ih (i + 1) (by omega) a (by rw [show i + 1 + (k + 1) = i + (k + 1 + 1) by omega]; exact c)

theorem inS_below {P : Array Int} {s : Nat} (hs : InS p h P s) : ∃ i < P.size, Desc p s (vx h P[i]!) := by
  rcases hs with ⟨i, hi, rfl⟩ | ⟨i, hi, hs⟩
  · exact ⟨i, hi, desc_refl _⟩
  · exact ⟨i, by omega, hs.1⟩

theorem inS_closed (T : Rooted n root p d) (V : Valid n root p d h) {P : Array Int} (hP : SP n h P) {s t c : Nat}
    (hs : InS p h P s) (ht : InS p h P t) (hc : IsLca p s t c) : InS p h P c := by
  have hsn := inS_lt T V hP hs
  have htn := inS_lt T V hP ht
  by_cases h1 : Desc p s t
  · rw [lca_unique T hsn hc ⟨desc_refl s, h1, fun b x _ => x⟩]; exact hs
  by_cases h2 : Desc p t s
  · rw [lca_unique T hsn hc ⟨h2, desc_refl t, fun b _ x => x⟩]; exact ht
  obtain ⟨i, hi, hsi⟩ := inS_below hs
  obtain ⟨j, hj, htj⟩ := inS_below ht
  have hin := (posn_facts V (hP.2 i hi)).1
  have hjn := (posn_facts V (hP.2 j hj)).1
  have hno : ¬ Desc p s (vx h P[j]!) := fun e => by
    rcases comparable T hjn e htj with g | g
    · exact h1 g
    · exact h2 g
  have hno2 : ¬ Desc p t (vx h P[i]!) := fun e => by
    rcases comparable T hin hsi e with g | g
    · exact h1 g
    · exact h2 g
  have hl : IsLca p (vx h P[i]!) (vx h P[j]!) c := by
    refine ⟨desc_trans hc.1 hsi, desc_trans hc.2.1 htj, fun b b1 b2 => ?_⟩
    have g1 : Desc p b s := (comparable T hin b1 hsi).resolve_right (fun g => hno (desc_trans g b2))
    have g2 : Desc p b t := (comparable T hjn b2 htj).resolve_right (fun g => hno2 (desc_trans g b1))
    exact hc.2.2 b g1 g2
  rcases Nat.lt_trichotomy i j with e | e | e
  · obtain ⟨k, rfl⟩ : ∃ k, j = i + (k + 1) := ⟨j - i - 1, by omega⟩
    exact Or.inr (consecutive T V hP k i hj c hl)
  · subst e; exact absurd hsi hno
  · obtain ⟨k, rfl⟩ : ∃ k, i = j + (k + 1) := ⟨i - j - 1, by omega⟩
    exact Or.inr (consecutive T V hP k j hi c (isLca_symm.mp hl))

/-! ## The contract -/

/-- A set of vertices closed under the lowest common ancestor. -/
def Closed (p : Nat → Nat) (S : Nat → Prop) : Prop := ∀ a b c, S a → S b → IsLca p a b c → S c

/-- `(vertices, parents)` is the auxiliary tree of `vs`. -/
structure AuxTree (n : Nat) (p : Nat → Nat) (h : cp.HLD) (vs vertices parents : Array Int) : Prop where
  size : parents.size = vertices.size
  size_le : vertices.size ≤ 2 * vs.size - 1
  valid : ∀ j < vertices.size, 0 ≤ vertices[j]! ∧ vertices[j]!.toNat < n
  /-- in preorder -/
  preorder : ∀ i j, i < j → j < vertices.size → h.pos_[vertices[i]!.toNat]! < h.pos_[vertices[j]!.toNat]!
  contains : ∀ v ∈ vs.toList, v ∈ vertices.toList
  closed : Closed p (fun a => (a : Int) ∈ vertices.toList)
  minimal : ∀ S : Nat → Prop, Closed p S → (∀ v ∈ vs.toList, S v.toNat) → ∀ a : Nat, (a : Int) ∈ vertices.toList → S a
  /-- the first vertex is an ancestor of all -/
  first : ∀ j < vertices.size, Desc p vertices[0]!.toNat vertices[j]!.toNat
  parent0 : 0 < vertices.size → parents[0]! = -1
  /-- the parent is the nearest proper ancestor among the vertices -/
  parent : ∀ j < vertices.size, 0 < j → 0 ≤ parents[j]! ∧ parents[j]!.toNat < j ∧
    Desc p vertices[parents[j]!.toNat]!.toNat vertices[j]!.toNat ∧
    ∀ i < vertices.size, i ≠ j → Desc p vertices[i]!.toNat vertices[j]!.toNat →
      Desc p vertices[i]!.toNat vertices[parents[j]!.toNat]!.toNat

/-- The result from the sorted positions `Q` of the closed set of `P`. -/
theorem auxTree_of (T : Rooted n root p d) (V : Valid n root p d h) {vs vertices parents P Q : Array Int}
    (hvs : ∀ v ∈ vs.toList, 0 ≤ v ∧ v.toNat < n)
    (hP : SP n h P) (hQ : SP n h Q) (hPm : ∀ x, x ∈ P.toList ↔ ∃ v ∈ vs.toList, h.pos_[v.toNat]! = x)
    (hQm : ∀ x, x ∈ Q.toList ↔ ∃ a, InS p h P a ∧ h.pos_[a]! = x) (hs : Q.size ≤ 2 * vs.size - 1)
    (h1 : vertices.size = Q.size) (h2 : parents.size = Q.size) (h3 : ∀ j < Q.size, vertices[j]! = (vx h Q[j]! : Int))
    (h4 : 0 < Q.size → parents[0]! = -1)
    (h5 : ∀ j < Q.size, 0 < j → ∃ a, IsLca p (vx h Q[j - 1]!) (vx h Q[j]!) a ∧ 0 ≤ parents[j]! ∧
      parents[j]!.toNat < Q.size ∧ Q[parents[j]!.toNat]! = h.pos_[a]!) : AuxTree n p h vs vertices parents := by
  have hf : ∀ j < Q.size, vertices[j]!.toNat = vx h Q[j]! ∧ vx h Q[j]! < n ∧ h.pos_[vx h Q[j]!]! = Q[j]! := by
    intro j hj
    have := posn_facts V (hQ.2 j hj)
    exact ⟨by rw [h3 j hj]; simp, this.1, this.2.1⟩
  have hmem : ∀ a : Nat, (a : Int) ∈ vertices.toList ↔ InS p h P a := by
    intro a
    rw [mem_idx]
    constructor
    · rintro ⟨j, hj, e⟩
      rw [h3 j (by omega)] at e
      obtain ⟨b, hb, e2⟩ := (hQm _).mp ((mem_idx Q _).mpr ⟨j, by omega, rfl⟩)
      have : vx h Q[j]! = b := by rw [← e2]; exact vx_pos V (inS_lt T V hP hb)
      rw [this] at e
      have : b = a := by exact_mod_cast e
      rw [← this]; exact hb
    · intro ha
      obtain ⟨j, hj, e⟩ := (mem_idx Q _).mp ((hQm _).mpr ⟨a, ha, rfl⟩)
      exact ⟨j, by omega, by rw [h3 j hj, e, vx_pos V (inS_lt T V hP ha)]⟩
  have hidx : ∀ j < Q.size, InS p h P (vx h Q[j]!) := fun j hj =>
    (hmem _).mp ((mem_idx _ _).mpr ⟨j, by omega, h3 j hj⟩)
  have hclosed : Closed p (fun a => (a : Int) ∈ vertices.toList) := by
    intro a b c ha hb hc
    exact (hmem c).mpr (inS_closed T V hP ((hmem a).mp ha) ((hmem b).mp hb) hc)
  have hfind : ∀ a, InS p h P a → ∃ j < Q.size, vx h Q[j]! = a := by
    intro a ha
    obtain ⟨j, hj, e⟩ := (mem_idx Q _).mp ((hQm _).mpr ⟨a, ha, rfl⟩)
    exact ⟨j, hj, by rw [e, vx_pos V (inS_lt T V hP ha)]⟩
  -- ancestors come first
  have hanc : ∀ i j, i < Q.size → j < Q.size → Desc p (vx h Q[i]!) (vx h Q[j]!) → i ≤ j := by
    intro i j hi hj hd
    by_contra hc
    have e := sp_pos V hQ (show j < i by omega) hi
    have := (V.posSub _ (hf i hi).2.1 _ (hf j hj).2.1).mp hd
    omega
  refine ⟨by omega, by omega, fun j hj => ?_, fun i j hij hj => ?_, fun v hv => ?_, hclosed, fun S hS hX a ha => ?_, fun j hj => ?_,
    fun hj => h4 (by omega), fun j hj hj0 => ?_⟩
  · have := hf j (by omega)
    exact ⟨by rw [h3 j (by omega)]; omega, by rw [this.1]; exact this.2.1⟩
  · rw [(hf i (by omega)).1, (hf j (by omega)).1, (hf i (by omega)).2.2, (hf j (by omega)).2.2]
    exact sp_lt hQ hij (by omega)
  · obtain ⟨b1, b2⟩ := hvs v hv
    obtain ⟨i, hi, e⟩ := (mem_idx P _).mp ((hPm _).mpr ⟨v, hv, rfl⟩)
    have := (hmem v.toNat).mpr (Or.inl ⟨i, hi, by rw [e, vx_pos V b2]⟩)
    rwa [Int.toNat_of_nonneg b1] at this
  · have hPS : ∀ i < P.size, S (vx h P[i]!) := by
      intro i hi
      obtain ⟨v, hv, e⟩ := (hPm _).mp ((mem_idx P _).mpr ⟨i, hi, rfl⟩)
      rw [← e, vx_pos V (hvs v hv).2]; exact hX v hv
    rcases (hmem a).mp ha with ⟨i, hi, rfl⟩ | ⟨i, hi, hl⟩
    · exact hPS i hi
    · exact hS _ _ _ (hPS i (by omega)) (hPS (i + 1) hi) hl
  · have g0 := hf 0 (by omega)
    have gj := hf j (by omega)
    rw [g0.1, gj.1]
    obtain ⟨a, ha⟩ := lca_exists T g0.2.1 gj.2.1
    obtain ⟨k, hk, e⟩ := hfind a (inS_closed T V hP (hidx 0 (by omega)) (hidx j (by omega)) ha)
    have := hanc k 0 hk (by omega) (by rw [e]; exact ha.1)
    obtain rfl : k = 0 := by omega
    rw [e]; exact ha.2.1
  · have hj : j < Q.size := by omega
    obtain ⟨a, ha, g1, g2, g3⟩ := h5 j hj hj0
    have gp := hf _ g2
    have ea : vx h Q[parents[j]!.toNat]! = a := by
      rw [g3]; exact vx_pos V (desc_lt T (hf j hj).2.1 ha.2.1)
    have hle := hanc parents[j]!.toNat (j - 1) g2 (by omega) (by rw [ea]; exact ha.1)
    rw [gp.1, ea, (hf j hj).1]
    refine ⟨g1, by omega, ha.2.1, fun i hi hij hd => ?_⟩
    have hi : i < Q.size := by omega
    rw [(hf i hi).1] at hd ⊢
    have hij2 := hanc i j hi hj hd
    refine ha.2.2 _ ?_ hd
    have e1 := (V.posSub _ (hf i hi).2.1 _ (hf j hj).2.1).mp hd
    have e2 := sp_pos V hQ (show j - 1 < j by omega) hj
    refine (V.posSub _ (hf i hi).2.1 _ (hf (j - 1) (by omega)).2.1).mpr ⟨?_, by omega⟩
    rcases Nat.lt_or_ge i (j - 1) with e | e
    · exact (sp_pos V hQ e (by omega)).le
    · rw [show i = j - 1 by omega]

/-! ## The loops -/

/-- The positions `q`: those of `P`, and the lowest common ancestors of the first `i` neighbours. -/
def Lc (n : Nat) (p : Nat → Nat) (h : cp.HLD) (P : Array Int) (i : Nat) (q : Array Int) : Prop :=
  q.size = P.size + i ∧ (∀ j < P.size, q[j]! = P[j]!) ∧
    ∀ j < i, ∃ a < n, q[P.size + j]! = h.pos_[a]! ∧ IsLca p (vx h P[j]!) (vx h P[j + 1]!) a

theorem lc_step {P q : Array Int} {i : Nat} (hq : Lc n p h P i q) {a : Nat} (ha : a < n)
    (hl : IsLca p (vx h P[i]!) (vx h P[i + 1]!) a) : Lc n p h P (i + 1) (q.push h.pos_[a]!) := by
  obtain ⟨h1, h2, h3⟩ := hq
  refine ⟨by simp [h1]; omega, fun j hj => ?_, fun j hj => ?_⟩
  · rw [getElemBang_push, if_pos (by omega)]; exact h2 j hj
  · rw [getElemBang_push]
    by_cases c : j < i
    · rw [if_pos (by omega)]; exact h3 j c
    · obtain rfl : j = i := by omega
      rw [if_neg (by omega), if_pos (by omega)]
      exact ⟨a, ha, rfl, hl⟩

theorem lc_done (T : Rooted n root p d) (V : Valid n root p d h) {P q : Array Int} (hP : SP n h P)
    (hq : Lc n p h P (P.size - 1) q) :
    (∀ i < q.size, Posn n h q[i]!) ∧ ∀ x, x ∈ q.toList ↔ ∃ a, InS p h P a ∧ h.pos_[a]! = x := by
  obtain ⟨h1, h2, h3⟩ := hq
  constructor
  · intro i hi
    by_cases c : i < P.size
    · rw [h2 i c]; exact hP.2 i c
    · obtain ⟨a, ha, e, -⟩ := h3 (i - P.size) (by omega)
      rw [show P.size + (i - P.size) = i by omega] at e
      exact ⟨a, ha, e⟩
  · intro x
    rw [mem_idx]
    constructor
    · rintro ⟨i, hi, rfl⟩
      by_cases c : i < P.size
      · exact ⟨vx h P[i]!, Or.inl ⟨i, c, rfl⟩, by rw [h2 i c]; exact (posn_facts V (hP.2 i c)).2.1⟩
      · obtain ⟨a, ha, e, hl⟩ := h3 (i - P.size) (by omega)
        rw [show P.size + (i - P.size) = i by omega] at e
        exact ⟨a, Or.inr ⟨i - P.size, by omega, hl⟩, e.symm⟩
    · rintro ⟨a, ⟨i, hi, rfl⟩ | ⟨i, hi, hl⟩, rfl⟩
      · exact ⟨i, by omega, by rw [h2 i hi]; exact (posn_facts V (hP.2 i hi)).2.1.symm⟩
      · obtain ⟨b, hb, e, hl2⟩ := h3 i (by omega)
        refine ⟨P.size + i, by omega, ?_⟩
        rw [e, lca_unique T (posn_facts V (hP.2 i (by omega))).1 hl hl2]

/-- The first `i` vertices and parents. -/
def Out (p : Nat → Nat) (h : cp.HLD) (Q : Array Int) (i : Nat) (vs ps : Array Int) : Prop :=
  vs.size = i ∧ ps.size = i ∧ (∀ j < i, vs[j]! = (vx h Q[j]! : Int)) ∧ (0 < i → ps[0]! = -1) ∧
    ∀ j < i, 0 < j → ∃ a, IsLca p (vx h Q[j - 1]!) (vx h Q[j]!) a ∧ 0 ≤ ps[j]! ∧
      ps[j]!.toNat < Q.size ∧ Q[ps[j]!.toNat]! = h.pos_[a]!

theorem out_step {Q vs ps : Array Int} {i : Nat} (ho : Out p h Q i vs ps) {v q : Int} (hv : v = (vx h Q[i]! : Int))
    (h0 : i = 0 → q = -1)
    (h1 : 0 < i → ∃ a, IsLca p (vx h Q[i - 1]!) (vx h Q[i]!) a ∧ 0 ≤ q ∧ q.toNat < Q.size ∧
      Q[q.toNat]! = h.pos_[a]!) : Out p h Q (i + 1) (vs.push v) (ps.push q) := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := ho
  refine ⟨by simp [a1], by simp [a2], fun j hj => ?_, fun _ => ?_, fun j hj hj0 => ?_⟩
  · rw [getElemBang_push]
    by_cases c : j < i
    · rw [if_pos (by omega)]; exact a3 j c
    · obtain rfl : j = i := by omega
      rw [if_neg (by omega), if_pos (by omega)]; exact hv
  · rw [getElemBang_push]
    by_cases c : 0 < i
    · rw [if_pos (by omega)]; exact a4 c
    · rw [if_neg (by omega), if_pos (by omega)]; exact h0 (by omega)
  · rw [getElemBang_push]
    by_cases c : j < i
    · rw [if_pos (by omega)]; exact a5 j c hj0
    · obtain rfl : j = i := by omega
      rw [if_neg (by omega), if_pos (by omega)]; exact h1 hj0

/-- The bound on the number of steps. -/
theorem cost_le (k K m N : Nat) (hK : K ≤ k) (hm : m ≤ 2 * k) (c : Nat)
    (h : c ≤ 2 + 4 * k + sortCost k + (K - 1) * (5 + 2 * N) + sortCost (K + (K - 1)) + (K + (K - 1)) +
      m * (7 + 2 * N + Nat.log2 m)) : c ≤ 2 + k * (28 + 5 * Nat.log2 (2 * k) + 6 * N) := by
  have l1 := log2_mono2 k (2 * k) (by omega)
  have l2 := log2_mono2 (K + (K - 1)) (2 * k) (by omega)
  have l3 := log2_mono2 m (2 * k) (by omega)
  generalize Nat.log2 (2 * k) = L at *
  have g1 : sortCost k ≤ k * (L + 1) := Nat.mul_le_mul_left _ (by omega)
  have g2 : sortCost (K + (K - 1)) ≤ 2 * k * (L + 1) := Nat.mul_le_mul (by omega) (by omega)
  have g3 : (K - 1) * (5 + 2 * N) ≤ k * (5 + 2 * N) := Nat.mul_le_mul_right _ (by omega)
  have g4 : m * (7 + 2 * N + Nat.log2 m) ≤ 2 * k * (7 + 2 * N + L) := Nat.mul_le_mul hm (by omega)
  have : k * (28 + 5 * L + 6 * N) = 6 * k + k * (L + 1) + 2 * k * (L + 1) + k * (5 + 2 * N) + 2 * k * (7 + 2 * N + L) := by
    ring
  omega

theorem auxiliary_tree_spec (T : Rooted n root p d) (V : Valid n root p d h) (hn : n < 2 ^ 30) (vs : Array Int)
    (hvs : ∀ v ∈ vs.toList, 0 ≤ v ∧ v.toNat < n) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.auxiliary_tree h vs
    ⦃⇓ r c => ⌜AuxTree n p h vs r.1 r.2 ∧
      c ≤ t0 + (2 + vs.size * (28 + 5 * Nat.log2 (2 * vs.size) + 6 * Nat.log2 n))⌝⦄ := by
  have hl := lca_int T V hn
  have hp := pos_int V
  have ho : ∀ t0 : Nat, ⦃fun c => ⌜c = t0⌝⦄ cp.HLD.order h ⦃⇓ r c => ⌜r = h.order_ ∧ c = t0 + 1⌝⦄ := by
    intro t0; mvcgen [cp.HLD.order]; exact ⟨rfl, by omega⟩
  -- the first positions
  have hfirst : ∀ q : Array Int, q.toList = vs.toList.map (fun v => h.pos_[v.toNat]!) →
      q.size = vs.size ∧ SP n h (unique (sort q)) ∧ (unique (sort q)).size ≤ vs.size ∧
        ∀ x, x ∈ (unique (sort q)).toList ↔ ∃ v ∈ vs.toList, h.pos_[v.toNat]! = x := by
    intro q hq
    have hs : q.size = vs.size := by
      have := congrArg List.length hq; simpa using this
    have hposn : ∀ i < q.size, Posn n h q[i]! := by
      intro i hi
      have : q[i]! ∈ q.toList := (mem_idx q _).mpr ⟨i, hi, rfl⟩
      rw [hq] at this
      obtain ⟨v, hv, e⟩ := List.mem_map.mp this
      exact ⟨v.toNat, (hvs v hv).2, e.symm⟩
    obtain ⟨a1, a2, a3⟩ := sp_unique q hposn
    refine ⟨hs, a1, by omega, fun x => ?_⟩
    rw [a2, hq, List.mem_map]
  mvcgen [cp.auxiliary_tree, hl, hp, ho]
  case inv1 =>
    exact ⇓⟨xs, q⟩ c => ⌜q.toList = xs.prefix.map (fun v => h.pos_[v.toNat]!) ∧ c = t0 + 1 + 3 * xs.prefix.length⌝
  case inv2 =>
    rename_i s0 h0 ps0 q1 s1 h1 ps1 P ord k s2 h2
    exact ⇓⟨xs, q⟩ c => ⌜Lc n p h P xs.prefix.length q ∧ c ≤ s2 + xs.prefix.length * (5 + 2 * Nat.log2 n)⌝
  case inv3 =>
    rename_i s0 h0 ps0 q1 s1 h1 ps1 P ord k s2 h2 q2 s3 h3 ps2 Q m vts prs
    exact ⇓⟨xs, q⟩ c => ⌜Out p h Q xs.prefix.length q.1 q.2 ∧
      c ≤ s3 + sortCost q2.size + q2.size + xs.prefix.length * (7 + 2 * Nat.log2 n + Nat.log2 Q.size)⌝
  case vc1.hv =>
    rename_i s0 h0 ps0 pref cur suff hr q s1 hJ
    exact hvs cur (by rw [hr]; simp)
  case vc2.step.post.success =>
    rename_i s0 h0 ps0 pref cur suff hr q s1 hJ r s2 h2 ps1
    obtain ⟨hJ, hc⟩ := hJ
    dsimp only at hJ hc
    refine ⟨?_, by simp; omega⟩
    show (q.push r).toList = _
    rw [Array.toList_push, hJ, h2.1]
    simp
  case vc3.pre =>
    rename_i s0 h0 ps0
    refine ⟨rfl, by simp; omega⟩
  case vc4.hu =>
    rename_i s0 h0 ps0 q1 s1 h1 ps1 P ord k s2 h2 pref cur suff hr q s3 hJ
    obtain ⟨f1, f2, f3, f4⟩ := hfirst q1 h1.1
    replace f2 : SP n h P := f2
    replace f3 : P.size ≤ vs.size := f3
    replace f4 : ∀ x, x ∈ P.toList ↔ ∃ v ∈ vs.toList, h.pos_[v.toNat]! = x := f4
    obtain ⟨hJ, hc⟩ := hJ
    dsimp only at hJ hc
    obtain ⟨hcur, hlt⟩ := Proofs.Cpp.EulerianTrail.range_at hr
    have hkP : k = (P.size : Int) := rfl
    have hlt : pref.length + 1 < P.size := by omega
    have hord := h2.1
    subst hord
    subst hcur
    have e1 : get q (pref.length : Int) = P[pref.length]! := by
      rw [get_eq, Int.toNat_natCast]; exact hJ.2.1 _ (by omega)
    have e2 : get q ((pref.length : Int) + 1) = P[pref.length + 1]! := by
      rw [get_eq, show ((pref.length : Int) + 1).toNat = pref.length + 1 by omega]; exact hJ.2.1 _ (by omega)
    have p1 := posn_facts V (f2.2 pref.length (by omega))
    have p2 := posn_facts V (f2.2 (pref.length + 1) (by omega))
    rw [e1, get_eq, p1.2.2.1]
    exact ⟨by omega, by simpa using p1.1⟩
  case vc5.hv =>
    rename_i s0 h0 ps0 q1 s1 h1 ps1 P ord k s2 h2 pref cur suff hr q s3 hJ
    obtain ⟨f1, f2, f3, f4⟩ := hfirst q1 h1.1
    replace f2 : SP n h P := f2
    replace f3 : P.size ≤ vs.size := f3
    replace f4 : ∀ x, x ∈ P.toList ↔ ∃ v ∈ vs.toList, h.pos_[v.toNat]! = x := f4
    obtain ⟨hJ, hc⟩ := hJ
    dsimp only at hJ hc
    obtain ⟨hcur, hlt⟩ := Proofs.Cpp.EulerianTrail.range_at hr
    have hkP : k = (P.size : Int) := rfl
    have hlt : pref.length + 1 < P.size := by omega
    have hord := h2.1
    subst hord
    subst hcur
    have e1 : get q (pref.length : Int) = P[pref.length]! := by
      rw [get_eq, Int.toNat_natCast]; exact hJ.2.1 _ (by omega)
    have e2 : get q ((pref.length : Int) + 1) = P[pref.length + 1]! := by
      rw [get_eq, show ((pref.length : Int) + 1).toNat = pref.length + 1 by omega]; exact hJ.2.1 _ (by omega)
    have p1 := posn_facts V (f2.2 pref.length (by omega))
    have p2 := posn_facts V (f2.2 (pref.length + 1) (by omega))
    rw [e2, get_eq, p2.2.2.1]
    exact ⟨by omega, by simpa using p2.1⟩
  case vc6.hv =>
    rename_i s0 h0 ps0 q1 s1 h1 ps1 P ord k s2 h2 pref cur suff hr q s3 hJ r s4 h4
    obtain ⟨f1, f2, f3, f4⟩ := hfirst q1 h1.1
    replace f2 : SP n h P := f2
    replace f3 : P.size ≤ vs.size := f3
    replace f4 : ∀ x, x ∈ P.toList ↔ ∃ v ∈ vs.toList, h.pos_[v.toNat]! = x := f4
    obtain ⟨hJ, hc⟩ := hJ
    dsimp only at hJ hc
    obtain ⟨hcur, hlt⟩ := Proofs.Cpp.EulerianTrail.range_at hr
    have hkP : k = (P.size : Int) := rfl
    have hlt : pref.length + 1 < P.size := by omega
    have hord := h2.1
    subst hord
    subst hcur
    have e1 : get q (pref.length : Int) = P[pref.length]! := by
      rw [get_eq, Int.toNat_natCast]; exact hJ.2.1 _ (by omega)
    have e2 : get q ((pref.length : Int) + 1) = P[pref.length + 1]! := by
      rw [get_eq, show ((pref.length : Int) + 1).toNat = pref.length + 1 by omega]; exact hJ.2.1 _ (by omega)
    have p1 := posn_facts V (f2.2 pref.length (by omega))
    have p2 := posn_facts V (f2.2 (pref.length + 1) (by omega))
    obtain ⟨⟨h4, h5⟩, -⟩ := h4
    rw [e1, get_eq, p1.2.2.1, Int.toNat_natCast] at h5
    exact ⟨h4, desc_lt T p1.1 h5.1⟩
  case vc7.step.post.success.post.success =>
    rename_i s0 h0 ps0 q1 s1 h1 ps1 P ord k s2 h2 pref cur suff hr q s3 hJ r s4 h4 r2 s5 h5 ps2
    obtain ⟨f1, f2, f3, f4⟩ := hfirst q1 h1.1
    replace f2 : SP n h P := f2
    replace f3 : P.size ≤ vs.size := f3
    replace f4 : ∀ x, x ∈ P.toList ↔ ∃ v ∈ vs.toList, h.pos_[v.toNat]! = x := f4
    obtain ⟨hJ, hc⟩ := hJ
    dsimp only at hJ hc
    obtain ⟨hcur, hlt⟩ := Proofs.Cpp.EulerianTrail.range_at hr
    have hkP : k = (P.size : Int) := rfl
    have hlt : pref.length + 1 < P.size := by omega
    have hord := h2.1
    subst hord
    subst hcur
    have e1 : get q (pref.length : Int) = P[pref.length]! := by
      rw [get_eq, Int.toNat_natCast]; exact hJ.2.1 _ (by omega)
    have e2 : get q ((pref.length : Int) + 1) = P[pref.length + 1]! := by
      rw [get_eq, show ((pref.length : Int) + 1).toNat = pref.length + 1 by omega]; exact hJ.2.1 _ (by omega)
    have p1 := posn_facts V (f2.2 pref.length (by omega))
    have p2 := posn_facts V (f2.2 (pref.length + 1) (by omega))
    obtain ⟨⟨h4, h6⟩, h7⟩ := h4
    rw [e1, e2, get_eq, get_eq, p1.2.2.1, p2.2.2.1, Int.toNat_natCast, Int.toNat_natCast] at h6
    simp only [List.length_append, List.length_singleton]
    have h5' := h5.2
    refine ⟨?_, by rw [Nat.add_mul]; omega⟩
    show Lc n p h P (pref.length + 1) (q.push r2)
    rw [h5.1]
    exact lc_step hJ (desc_lt T p1.1 h6.1) h6
  case vc8.post.success.post.success.pre =>
    rename_i s0 h0 ps0 q1 s1 h1 ps1 P ord k s2 h2
    exact ⟨⟨by simp, fun _ _ => rfl, fun j hj => by simp at hj⟩, by simp⟩
  case vc9.hu =>
    rename_i s0 h0 ps0 q1 s1 h1 ps1 P ord k s2 h2 q2 s3 h3 ps2 Q m vts prs pref cur suff hr bst vt pr s4 hJ v1 par jp hpos
    obtain ⟨f1, f2, f3, f4⟩ := hfirst q1 h1.1
    replace f2 : SP n h P := f2
    replace f3 : P.size ≤ vs.size := f3
    replace f4 : ∀ x, x ∈ P.toList ↔ ∃ v ∈ vs.toList, h.pos_[v.toNat]! = x := f4
    obtain ⟨hL, hc3⟩ := h3
    have hrl : (range 0 (k - 1)).length = P.size - 1 := by
      rw [range_length]; show ((P.size : Int) - 1 - 0).toNat = _; omega
    dsimp only at hL hc3
    rw [hrl] at hL hc3
    obtain ⟨g1, g2⟩ := lc_done T V f2 hL
    obtain ⟨hQ, hQm, hQs⟩ := sp_unique q2 g1
    replace hQ : SP n h Q := hQ
    replace hQm : ∀ x, x ∈ Q.toList ↔ x ∈ q2.toList := hQm
    replace hQs : Q.size ≤ q2.size := hQs
    have hqs : q2.size = P.size + (P.size - 1) := hL.1
    have hc1 := h1.2
    dsimp only at hc1
    simp only [Array.length_toList] at hc1
    have hord := h2.1
    subst hord
    obtain ⟨hJ, hc⟩ := hJ
    dsimp only at hJ hc
    obtain ⟨hcur, hlt⟩ := Proofs.Cpp.EulerianTrail.range_at hr
    have hmQ : m = (Q.size : Int) := rfl
    have hlt : pref.length < Q.size := by omega
    subst hcur
    have hv1 : v1 = (vx h Q[pref.length]! : Int) := (posn_facts V (hQ.2 pref.length hlt)).2.2.1
    have hvn := (posn_facts V (hQ.2 pref.length hlt)).1
    have hgt : 0 < pref.length := by
      have := of_decide_eq_true hpos; omega
    have hprev : get vt ((pref.length : Int) - 1) = (vx h Q[pref.length - 1]! : Int) := by
      rw [get_eq, show ((pref.length : Int) - 1).toNat = pref.length - 1 by omega]
      exact hJ.2.2.1 _ (by omega)
    have hpn := (posn_facts V (hQ.2 (pref.length - 1) (by omega))).1
    rw [hprev]
    exact ⟨by omega, by simpa using hpn⟩
  case vc10.hv =>
    rename_i s0 h0 ps0 q1 s1 h1 ps1 P ord k s2 h2 q2 s3 h3 ps2 Q m vts prs pref cur suff hr bst vt pr s4 hJ v1 par jp hpos
    obtain ⟨f1, f2, f3, f4⟩ := hfirst q1 h1.1
    replace f2 : SP n h P := f2
    replace f3 : P.size ≤ vs.size := f3
    replace f4 : ∀ x, x ∈ P.toList ↔ ∃ v ∈ vs.toList, h.pos_[v.toNat]! = x := f4
    obtain ⟨hL, hc3⟩ := h3
    have hrl : (range 0 (k - 1)).length = P.size - 1 := by
      rw [range_length]; show ((P.size : Int) - 1 - 0).toNat = _; omega
    dsimp only at hL hc3
    rw [hrl] at hL hc3
    obtain ⟨g1, g2⟩ := lc_done T V f2 hL
    obtain ⟨hQ, hQm, hQs⟩ := sp_unique q2 g1
    replace hQ : SP n h Q := hQ
    replace hQm : ∀ x, x ∈ Q.toList ↔ x ∈ q2.toList := hQm
    replace hQs : Q.size ≤ q2.size := hQs
    have hqs : q2.size = P.size + (P.size - 1) := hL.1
    have hc1 := h1.2
    dsimp only at hc1
    simp only [Array.length_toList] at hc1
    have hord := h2.1
    subst hord
    obtain ⟨hJ, hc⟩ := hJ
    dsimp only at hJ hc
    obtain ⟨hcur, hlt⟩ := Proofs.Cpp.EulerianTrail.range_at hr
    have hmQ : m = (Q.size : Int) := rfl
    have hlt : pref.length < Q.size := by omega
    subst hcur
    have hv1 : v1 = (vx h Q[pref.length]! : Int) := (posn_facts V (hQ.2 pref.length hlt)).2.2.1
    have hvn := (posn_facts V (hQ.2 pref.length hlt)).1
    rw [hv1]
    exact ⟨by omega, by simpa using hvn⟩
  case vc11.hv =>
    rename_i s0 h0 ps0 q1 s1 h1 ps1 P ord k s2 h2 q2 s3 h3 ps2 Q m vts prs pref cur suff hr bst vt pr s4 hJ v1 par jp hpos r s5 h5
    obtain ⟨f1, f2, f3, f4⟩ := hfirst q1 h1.1
    replace f2 : SP n h P := f2
    replace f3 : P.size ≤ vs.size := f3
    replace f4 : ∀ x, x ∈ P.toList ↔ ∃ v ∈ vs.toList, h.pos_[v.toNat]! = x := f4
    obtain ⟨hL, hc3⟩ := h3
    have hrl : (range 0 (k - 1)).length = P.size - 1 := by
      rw [range_length]; show ((P.size : Int) - 1 - 0).toNat = _; omega
    dsimp only at hL hc3
    rw [hrl] at hL hc3
    obtain ⟨g1, g2⟩ := lc_done T V f2 hL
    obtain ⟨hQ, hQm, hQs⟩ := sp_unique q2 g1
    replace hQ : SP n h Q := hQ
    replace hQm : ∀ x, x ∈ Q.toList ↔ x ∈ q2.toList := hQm
    replace hQs : Q.size ≤ q2.size := hQs
    have hqs : q2.size = P.size + (P.size - 1) := hL.1
    have hc1 := h1.2
    dsimp only at hc1
    simp only [Array.length_toList] at hc1
    have hord := h2.1
    subst hord
    obtain ⟨hJ, hc⟩ := hJ
    dsimp only at hJ hc
    obtain ⟨hcur, hlt⟩ := Proofs.Cpp.EulerianTrail.range_at hr
    have hmQ : m = (Q.size : Int) := rfl
    have hlt : pref.length < Q.size := by omega
    subst hcur
    have hv1 : v1 = (vx h Q[pref.length]! : Int) := (posn_facts V (hQ.2 pref.length hlt)).2.2.1
    have hvn := (posn_facts V (hQ.2 pref.length hlt)).1
    have hgt : 0 < pref.length := by
      have := of_decide_eq_true hpos; omega
    have hprev : get vt ((pref.length : Int) - 1) = (vx h Q[pref.length - 1]! : Int) := by
      rw [get_eq, show ((pref.length : Int) - 1).toNat = pref.length - 1 by omega]
      exact hJ.2.2.1 _ (by omega)
    have hpn := (posn_facts V (hQ.2 (pref.length - 1) (by omega))).1
    obtain ⟨⟨h5, h6⟩, -⟩ := h5
    rw [hprev, hv1, Int.toNat_natCast, Int.toNat_natCast] at h6
    exact ⟨h5, desc_lt T hpn h6.1⟩
  case vc12.step.isTrue.post.success.post.success =>
    rename_i s0 h0 ps0 q1 s1 h1 ps1 P ord k s2 h2 q2 s3 h3 ps2 Q m vts prs pref cur suff hr bst vt pr s4 hJ v1 par jp hpos r s5 h5 r2 s6 h6 par2 vt2 pr2
    obtain ⟨f1, f2, f3, f4⟩ := hfirst q1 h1.1
    replace f2 : SP n h P := f2
    replace f3 : P.size ≤ vs.size := f3
    replace f4 : ∀ x, x ∈ P.toList ↔ ∃ v ∈ vs.toList, h.pos_[v.toNat]! = x := f4
    obtain ⟨hL, hc3⟩ := h3
    have hrl : (range 0 (k - 1)).length = P.size - 1 := by
      rw [range_length]; show ((P.size : Int) - 1 - 0).toNat = _; omega
    dsimp only at hL hc3
    rw [hrl] at hL hc3
    obtain ⟨g1, g2⟩ := lc_done T V f2 hL
    obtain ⟨hQ, hQm, hQs⟩ := sp_unique q2 g1
    replace hQ : SP n h Q := hQ
    replace hQm : ∀ x, x ∈ Q.toList ↔ x ∈ q2.toList := hQm
    replace hQs : Q.size ≤ q2.size := hQs
    have hqs : q2.size = P.size + (P.size - 1) := hL.1
    have hc1 := h1.2
    dsimp only at hc1
    simp only [Array.length_toList] at hc1
    have hord := h2.1
    subst hord
    obtain ⟨hJ, hc⟩ := hJ
    dsimp only at hJ hc
    obtain ⟨hcur, hlt⟩ := Proofs.Cpp.EulerianTrail.range_at hr
    have hmQ : m = (Q.size : Int) := rfl
    have hlt : pref.length < Q.size := by omega
    subst hcur
    have hv1 : v1 = (vx h Q[pref.length]! : Int) := (posn_facts V (hQ.2 pref.length hlt)).2.2.1
    have hvn := (posn_facts V (hQ.2 pref.length hlt)).1
    have hgt : 0 < pref.length := by
      have := of_decide_eq_true hpos; omega
    have hprev : get vt ((pref.length : Int) - 1) = (vx h Q[pref.length - 1]! : Int) := by
      rw [get_eq, show ((pref.length : Int) - 1).toNat = pref.length - 1 by omega]
      exact hJ.2.2.1 _ (by omega)
    have hpn := (posn_facts V (hQ.2 (pref.length - 1) (by omega))).1
    obtain ⟨⟨h5, h7⟩, h8⟩ := h5
    rw [hprev, hv1, Int.toNat_natCast, Int.toNat_natCast] at h7
    have h6' := h6.2
    simp only [List.length_append, List.length_singleton]
    refine ⟨?_, by rw [Nat.add_mul]; omega⟩
    refine out_step hJ hv1 (fun e => by omega) (fun _ => ?_)
    have hin : r2 ∈ Q.toList := by
      refine (hQm _).mpr ((g2 _).mpr ⟨r.toNat, ?_, h6.1.symm⟩)
      have hS : ∀ j < Q.size, InS p h P (vx h Q[j]!) := fun j hj => by
        obtain ⟨b, hb, e⟩ := (g2 _).mp ((hQm _).mp ((mem_idx Q _).mpr ⟨j, hj, rfl⟩))
        rw [← e, vx_pos V (inS_lt T V f2 hb)]; exact hb
      exact inS_closed T V f2 (hS _ (by omega)) (hS _ hlt) h7
    obtain ⟨b1, b2, b3⟩ := Proofs.Cpp.SortUtil.lowerBound_found Q hQ.1 r2 hin
    exact ⟨r.toNat, h7, b1, b2, b3.trans h6.1⟩
  case vc13.step.isFalse =>
    rename_i s0 h0 ps0 q1 s1 h1 ps1 P ord k s2 h2 q2 s3 h3 ps2 Q m vts prs pref cur suff hr bst vt pr s4 hJ v1 par jp hpos vt2 pr2
    obtain ⟨f1, f2, f3, f4⟩ := hfirst q1 h1.1
    replace f2 : SP n h P := f2
    replace f3 : P.size ≤ vs.size := f3
    replace f4 : ∀ x, x ∈ P.toList ↔ ∃ v ∈ vs.toList, h.pos_[v.toNat]! = x := f4
    obtain ⟨hL, hc3⟩ := h3
    have hrl : (range 0 (k - 1)).length = P.size - 1 := by
      rw [range_length]; show ((P.size : Int) - 1 - 0).toNat = _; omega
    dsimp only at hL hc3
    rw [hrl] at hL hc3
    obtain ⟨g1, g2⟩ := lc_done T V f2 hL
    obtain ⟨hQ, hQm, hQs⟩ := sp_unique q2 g1
    replace hQ : SP n h Q := hQ
    replace hQm : ∀ x, x ∈ Q.toList ↔ x ∈ q2.toList := hQm
    replace hQs : Q.size ≤ q2.size := hQs
    have hqs : q2.size = P.size + (P.size - 1) := hL.1
    have hc1 := h1.2
    dsimp only at hc1
    simp only [Array.length_toList] at hc1
    have hord := h2.1
    subst hord
    obtain ⟨hJ, hc⟩ := hJ
    dsimp only at hJ hc
    obtain ⟨hcur, hlt⟩ := Proofs.Cpp.EulerianTrail.range_at hr
    have hmQ : m = (Q.size : Int) := rfl
    have hlt : pref.length < Q.size := by omega
    subst hcur
    have hv1 : v1 = (vx h Q[pref.length]! : Int) := (posn_facts V (hQ.2 pref.length hlt)).2.2.1
    have hvn := (posn_facts V (hQ.2 pref.length hlt)).1
    have h00 : pref.length = 0 := by
      by_contra hne
      exact hpos (decide_eq_true (by omega))
    simp only [List.length_append, List.length_singleton]
    refine ⟨?_, by rw [Nat.add_mul]; omega⟩
    exact out_step hJ hv1 (fun _ => rfl) (fun e => by omega)
  case vc14.post.success.post.success.post.success.pre =>
    rename_i s0 h0 ps0 q1 s1 h1 ps1 P ord k s2 h2 q2 s3 h3 ps2 Q m vts prs
    refine ⟨⟨rfl, rfl, fun j hj => by simp at hj, fun hj => by simp at hj, fun j hj => by simp at hj⟩, ?_⟩
    have : ps2.size = q2.size := Proofs.Cpp.SortUtil.sort_size q2
    simp only [List.length_nil, Nat.zero_mul]
    omega
  case vc15.post.success.post.success.post.success.post.success =>
    rename_i s0 h0 ps0 q1 s1 h1 ps1 P ord k s2 h2 q2 s3 h3 ps2 Q m vts prs r vt pr s4 hJ
    obtain ⟨f1, f2, f3, f4⟩ := hfirst q1 h1.1
    replace f2 : SP n h P := f2
    replace f3 : P.size ≤ vs.size := f3
    replace f4 : ∀ x, x ∈ P.toList ↔ ∃ v ∈ vs.toList, h.pos_[v.toNat]! = x := f4
    obtain ⟨hL, hc3⟩ := h3
    have hrl : (range 0 (k - 1)).length = P.size - 1 := by
      rw [range_length]; show ((P.size : Int) - 1 - 0).toNat = _; omega
    dsimp only at hL hc3
    rw [hrl] at hL hc3
    obtain ⟨g1, g2⟩ := lc_done T V f2 hL
    obtain ⟨hQ, hQm, hQs⟩ := sp_unique q2 g1
    replace hQ : SP n h Q := hQ
    replace hQm : ∀ x, x ∈ Q.toList ↔ x ∈ q2.toList := hQm
    replace hQs : Q.size ≤ q2.size := hQs
    have hqs : q2.size = P.size + (P.size - 1) := hL.1
    have hc1 := h1.2
    dsimp only at hc1
    simp only [Array.length_toList] at hc1
    have hord := h2.1
    subst hord
    obtain ⟨hJ, hc⟩ := hJ
    have hrl2 : (range 0 m).length = Q.size := by
      rw [range_length]; show ((Q.size : Int) - 0).toNat = _; omega
    dsimp only at hJ hc
    rw [hrl2] at hJ hc
    obtain ⟨a1, a2, a3, a4, a5⟩ := hJ
    have hQs' : Q.size ≤ P.size + (P.size - 1) := by omega
    refine ⟨auxTree_of T V hvs f2 hQ f4 (fun x => by rw [hQm, g2]) (by omega) a1 a2 a3 a4 a5, ?_⟩
    have hps1 : ps1.size = vs.size := by rw [← f1]; exact Proofs.Cpp.SortUtil.sort_size q1
    have hk := cost_le vs.size P.size Q.size (Nat.log2 n) f3 (by omega) (s4 - t0) (by
      rw [← hqs]
      have := h2.2
      rw [f1] at *
      omega)
    omega
  all_goals simp

end Proofs.Cpp.AuxiliaryTree
