import Proofs.Cpp.Gen.FenwickTree2d
import Proofs.Cpp.FenwickTree
import Proofs.Cpp.EulerianTrail

/-! # `FenwickTree2D<T>` (library/segment_tree/fenwick_tree_2d.hpp)

A Fenwick tree whose nodes are Fenwick trees. The table is a function `A : Nat → (Nat → T)` from the row to the row,
so `seg A lo hi` (`Proofs.Cpp.FenwickTree.seg` with rows as the elements) is the sum of the rows `lo .. hi - 1` as a
row, and the lemmas of the one-dimensional tree apply to the rows. `Rep t h w A`: the node `k` is the tree of the row
`seg A (k - lowb k) k`. -/

open Std.Do Proofs.Cpp Proofs.Cpp.Gen Proofs.FenwickMath Proofs.Cpp.FenwickTree

namespace Proofs.Cpp.FenwickTree2d

variable {T : Type} [AddCommMonoid T] [Inhabited T]

theorem seg_apply (A : Nat → Nat → T) (lo hi j : Nat) : seg A lo hi j = seg (fun i => A i j) lo hi := by
  unfold seg
  induction List.range' lo (hi - lo) with
  | nil => rfl
  | cons x l ih => rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ← ih]; rfl

theorem seg_add (F G : Nat → T) (lo hi : Nat) : seg (F + G) lo hi = seg F lo hi + seg G lo hi := by
  unfold seg
  induction List.range' lo (hi - lo) with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons, ih, Pi.add_apply]
    ac_rfl

theorem seg_zero (lo hi : Nat) : seg (0 : Nat → T) lo hi = 0 := by
  unfold seg
  induction List.range' lo (hi - lo) with
  | nil => rfl
  | cons x l ih => simp only [List.map_cons, List.sum_cons, ih, Pi.zero_apply, add_zero]

theorem seg_congr {F G : Nat → T} {n : Nat} (h : ∀ j < n, F j = G j) {lo hi : Nat} (hh : hi ≤ n) :
    seg F lo hi = seg G lo hi := by
  unfold seg
  congr 1
  refine List.map_congr_left (fun j hj => h j ?_)
  have := List.mem_range'_1.mp hj
  omega

theorem rep_congr {t : cp.FenwickTree T} {n : Nat} {F G : Nat → T} (ht : FenwickTree.Rep t n F)
    (h : ∀ j < n, F j = G j) : FenwickTree.Rep t n G :=
  ⟨ht.bound, ht.size, fun k hk hkn => by rw [ht.node k hk hkn]; exact seg_congr h hkn⟩

/-- The tree of the table `A` of `h` rows and `w` columns. -/
structure Rep (t : cp.FenwickTree2D T) (h w : Nat) (A : Nat → Nat → T) : Prop where
  bound : h < 2 ^ 31
  size : t.rows.size = h + 1
  node : ∀ k, 0 < k → k ≤ h → FenwickTree.Rep t.rows[k]! w (seg A (k - lowb k) k)

/-- The sum over the rectangle `[i1, i2) x [j1, j2)`. -/
def rect (A : Nat → Nat → T) (i1 j1 i2 j2 : Nat) : T := seg (fun i => seg (A i) j1 j2) i1 i2

theorem seg_rows (A : Nat → Nat → T) (i1 i2 j1 j2 : Nat) : seg (seg A i1 i2) j1 j2 = rect A i1 j1 i2 j2 := by
  unfold rect
  conv_rhs => unfold seg
  conv_lhs => unfold seg
  induction List.range' i1 (i2 - i1) with
  | nil => exact seg_zero j1 j2
  | cons x l ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
    exact (seg_add (A x) _ j1 j2).trans (congrArg _ ih)

theorem stepsA_le (len : Nat) : ∀ m k, len - k ≤ m → 0 < k → k < len → stepsA len k + Nat.log2 (lowb k) ≤ Nat.log2 len + 1 := by
  intro m
  induction m with
  | zero => intro k h1 _ h3; omega
  | succ m ih =>
    intro k h1 h2 h3
    have hl := lowb_pos k h2
    rw [stepsA_succ len k h2 h3]
    by_cases hc : k + lowb k < len
    · have h4 := ih (k + lowb k) (by omega) (by omega) hc
      have h5 := lowb_next k h2
      have h6 := log2_mono1 (2 * lowb k) (lowb (k + lowb k)) (by omega)
      rw [Nat.log2_two_mul (by omega)] at h6
      omega
    · rw [stepsA_stop _ _ (by omega)]
      have := log2_mono1 (lowb k) len (by have := lowb_le k h2; omega)
      omega

theorem stepsA_le_log (len k : Nat) (hk : 0 < k) : stepsA len k ≤ Nat.log2 len + 1 := by
  by_cases h : k < len
  · have := stepsA_le len _ k (le_refl _) hk h; omega
  · rw [stepsA_stop _ _ (by omega)]; omega

theorem update_single (F : Nat → T) (j : Nat) (x : T) : Function.update F j (F j + x) = F + Pi.single j x := by
  funext i
  by_cases c : i = j
  · subst c; simp
  · simp [c]

/-- The node of one more row, for `add`. -/
theorem node_step {h w : Nat} {A : Nat → Nat → T} {rows : Array (cp.FenwickTree T)} {p q j : Nat} {x : T}
    {r : cp.FenwickTree T} (hs : rows.size = h + 1) (hq0 : 0 < q) (hq : q < h + 1) (hc : Covers p q)
    (hn : ∀ k, 0 < k → k ≤ h → FenwickTree.Rep rows[k]! w (seg A (k - lowb k) k +
      if k < q ∧ Covers p k then Pi.single j x else 0))
    (hr : FenwickTree.Rep r w (seg A (q - lowb q) q + Pi.single j x)) :
    ∀ k, 0 < k → k ≤ h → FenwickTree.Rep (set rows (q : Int) r)[k]! w (seg A (k - lowb k) k +
      if k < q + lowb q ∧ Covers p k then Pi.single j x else 0) := by
  intro k hk hkh
  rw [getElemBang_set _ _ _ _ (by rw [hs]; simpa using hq)]
  simp only [Int.toNat_natCast]
  by_cases e : k = q
  · subst e
    have := lowb_pos k hk
    rw [if_pos rfl, if_pos ⟨by omega, hc⟩]
    exact hr
  · rw [if_neg e]
    have h1 := hn k hk hkh
    have h2 : (k < q + lowb q ∧ Covers p k) ↔ (k < q ∧ Covers p k) := by
      have hl := lowb_pos q hq0
      constructor
      · rintro ⟨a, b⟩
        refine ⟨?_, b⟩
        by_contra hge
        exact covers_gap p q k hq0 hc (by omega) a b
      · rintro ⟨a, b⟩; exact ⟨by omega, b⟩
    rw [if_congr h2 rfl rfl]
    exact h1

/-! ## The construction -/

/-- The column `j` of the rows `b`. -/
def col (b : Array (Array T)) (j : Nat) : Array T := b.map (fun r => r[j]!)

theorem col_size (b : Array (Array T)) (j : Nat) : (col b j).size = b.size := by simp [col]

theorem col_get (b : Array (Array T)) (j : Nat) {t : Nat} (ht : t < b.size) : (col b j)[t]! = (b[t]!)[j]! := by
  simp [col, getElem!_pos, ht]

/-- The rows before the row `k` is added to its parent. -/
def Rows (a : Array (Array T)) (w k : Nat) (b : Array (Array T)) : Prop :=
  b.size = a.size + 1 ∧ (b[0]!).size = 0 ∧ (∀ t, 0 < t → t ≤ a.size → (b[t]!).size = w) ∧
    ∀ j < w, BuildInv (fun i => (a[i]!)[j]!) a.size k (col b j)

theorem rows_first {a b : Array (Array T)} {w : Nat} (ha : ∀ i < a.size, (a[i]!).size = w) (h1 : b.size = a.size + 1)
    (h2 : (b[0]!).size = 0) (h3 : ∀ i < a.size, b[i + 1]! = a[i]!) : Rows a w 1 b := by
  refine ⟨h1, h2, fun t ht hta => ?_, fun j hj t ht hta => ?_⟩
  · have := h3 (t - 1) (by omega)
    rw [show t - 1 + 1 = t by omega] at this
    rw [this]; exact ha _ (by omega)
  · rw [col_get _ _ (by omega), if_neg (by omega), Proofs.FenwickBuildMath.Wc_one t ht]
    have := h3 (t - 1) (by omega)
    rw [show t - 1 + 1 = t by omega] at this
    rw [this]
    simp [seg]

/-- Adding the row `i` to the row `K`, after the columns below `m`. -/
def Adding (b : Array (Array T)) (w i K m : Nat) (b' : Array (Array T)) : Prop :=
  b'.size = b.size ∧ (∀ t, t ≠ K → b'[t]! = b[t]!) ∧ (b'[K]!).size = w ∧
    ∀ j < w, (b'[K]!)[j]! = if j < m then (b[K]!)[j]! + (b[i]!)[j]! else (b[K]!)[j]!

theorem adding_step {b b' : Array (Array T)} {w i K m : Nat} (h : Adding b w i K m b') (hK : K < b.size) (hm : m < w)
    (hi : i ≠ K) {iI KI mI : Int} (e1 : iI = i) (e2 : KI = K) (e3 : mI = m) :
    Adding b w i K (m + 1)
      (set b' KI (set (get b' KI) mI (get (get b' KI) mI + get (get b' iI) mI))) := by
  subst e1 e2 e3
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only [get_eq, Int.toNat_natCast]
  have hb : ∀ t v, (set b' (K : Int) v)[t]! = if t = K then v else b'[t]! := fun t v => by
    rw [getElemBang_set _ _ _ _ (by rw [h1]; simpa using hK)]; simp
  refine ⟨by simp [h1], fun t ht => ?_, ?_, fun j hj => ?_⟩
  · rw [hb, if_neg ht]; exact h2 t ht
  · rw [hb, if_pos rfl]; simp [h3]
  · rw [hb, if_pos rfl, getElemBang_set _ _ _ _ (by rw [h3]; simpa using hm)]
    simp only [Int.toNat_natCast]
    by_cases e : j = m
    · subst e
      rw [if_pos rfl, if_pos (by omega), h4 j hj, if_neg (by omega), h2 i hi]
    · rw [if_neg e, h4 j hj, if_congr (show j < m + 1 ↔ j < m by omega) rfl rfl]

theorem rows_add {a b b' : Array (Array T)} {w i : Nat} (h : Rows a w i b) (hi : 0 < i) (hia : i < a.size)
    (hK : i + lowb i < a.size + 1) (h' : Adding b w i (i + lowb i) w b') : Rows a w (i + 1) b' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨k1, k2, k3, k4⟩ := h'
  have hl := lowb_pos i hi
  refine ⟨by omega, by rw [k2 0 (by omega)]; exact h2, fun t ht hta => ?_, fun j hj t ht hta => ?_⟩
  · by_cases e : t = i + lowb i
    · rw [e]; exact k3
    · rw [k2 t e]; exact h3 t ht hta
  · have st := build_step _ a.size i (col b j) (by rw [col_size, h1]) hi hia (h4 j hj) t ht hta
    rw [if_pos hK] at st
    rw [← st, col_get _ _ (by omega), getElemBang_set _ _ _ _ (by rw [col_size, h1, Int.toNat_natCast]; exact hK)]
    simp only [Int.toNat_natCast, get_eq]
    by_cases e : t = i + lowb i
    · subst e
      rw [if_pos rfl, k4 j hj, if_pos hj, col_get _ _ (by omega), col_get _ _ (by omega)]
    · rw [if_neg e, k2 t e, col_get _ _ (by omega)]

theorem rows_skip {a b : Array (Array T)} {w i : Nat} (h : Rows a w i b) (hi : 0 < i) (hia : i < a.size)
    (hK : ¬ i + lowb i < a.size + 1) : Rows a w (i + 1) b := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2, h3, fun j hj => ?_⟩
  have st := build_step _ a.size i (col b j) (by rw [col_size, h1]) hi hia (h4 j hj)
  rwa [if_neg hK] at st

theorem rows_done {a b : Array (Array T)} {w : Nat} (ha : 0 < a.size) (h : Rows a w (a.size - 1 + 1) b) {t : Nat}
    (ht : 0 < t) (hta : t ≤ a.size) : ∀ j < w, (b[t]!)[j]! = seg (fun i j => (a[i]!)[j]! : Nat → Nat → T) (t - lowb t) t j := by
  intro j hj
  obtain ⟨h1, -, -, h4⟩ := h
  have e := h4 j hj t ht hta
  rw [col_get _ _ (by omega)] at e
  rw [e, seg_apply, show a.size - 1 + 1 = a.size by omega]
  by_cases hlt : t < a.size
  · rw [if_pos hlt]
  · have : t = a.size := by omega
    subst this
    rw [if_neg hlt, Proofs.FenwickBuildMath.Wc_self _ ht]
    exact seg_last (fun i => (a[i]!)[j]!) _ _ (by have := lowb_pos a.size ht; omega)

/-! ## The member functions -/

/-- `sum(i, j)`: the sum over `[0, i) x [0, j)`. -/
theorem sum_spec (t : cp.FenwickTree2D T) (h w : Nat) (A : Nat → Nat → T) (hr : Rep t h w A) (i j : Int) (h0 : 0 ≤ i)
    (hi : i ≤ h) (j0 : 0 ≤ j) (hj : j ≤ w) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.FenwickTree2D.sum_int_int t i j
    ⦃⇓ s c => ⌜s = rect A 0 0 i.toNat j.toNat ∧ c ≤ t0 + 2 + (Nat.log2 h + 1) * (Nat.log2 w + 4)⌝⦄ := by
  have hs := fun (r : cp.FenwickTree T) F hrep => FenwickTree.sum_spec r w F hrep j j0 hj
  mvcgen [cp.FenwickTree2D.sum_int_int, hs]
  case vc1.inv =>
    exact ⟨fun ⟨q, s⟩ c => ⌜0 ≤ q ∧ q ≤ i ∧ s + seg (seg A 0 q.toNat) 0 j.toNat = seg (seg A 0 i.toNat) 0 j.toNat ∧
        c + stepsS q.toNat * (Nat.log2 w + 4) ≤ t0 + 1 + stepsS i.toNat * (Nat.log2 w + 4)⌝,
      fun ⟨_, s⟩ c => ⌜s = seg (seg A 0 i.toNat) 0 j.toNat ∧ c ≤ t0 + 2 + stepsS i.toNat * (Nat.log2 w + 4)⌝,
      fun ⟨q, _⟩ => q.toNat⟩
  case vc2.step.isTrue =>
    rename_i s0 h0' rows b iv sv s1 hI hq
    obtain ⟨q, v⟩ := b
    obtain ⟨h1, h2, h3, h4⟩ := hI
    have hq : ¬ q > 0 := by simpa using hq
    obtain rfl : q = 0 := by omega
    refine ⟨?_, by simp only [stepsS, Int.toNat_zero, Nat.zero_mul] at h4; omega⟩
    have e : seg (seg A 0 (0 : Int).toNat) 0 j.toNat = 0 := by
      have : seg A 0 (0 : Int).toNat = 0 := rfl
      rw [this]; exact seg_zero _ _
    show v = _
    rw [← h3, e, add_zero]
  case vc3.F =>
    rename_i s0 h0' rows b iv sv s1 hI hq
    exact seg A (iv.toNat - lowb iv.toNat) iv.toNat
  case vc4.hrep =>
    rename_i s0 h0' rows b iv sv s1 hI hq
    obtain ⟨q, v⟩ := b
    obtain ⟨h1, h2, h3, h4⟩ := hI
    have hq : q > 0 := by simpa using hq
    exact hr.node q.toNat (by omega) (by omega)
  case vc5.step.isFalse.post.success =>
    rename_i s0 h0' rows b iv sv s1 hI hq r v2 i2 s2 h2'
    obtain ⟨q, v⟩ := b
    obtain ⟨h1, h2, h3, h4⟩ := hI
    obtain ⟨g1, g2⟩ := h2'
    have hq : q > 0 := by simpa using hq
    have hl := lowb_pos q.toNat (by omega)
    have hl' := lowb_le q.toNat (by omega)
    have ei : i2 = q - (lowb q.toNat : Int) := by
      show q - land q (-q) = _
      rw [land_neg q hq]
    have en : i2.toNat = q.toNat - lowb q.toNat := by omega
    have e3 := stepsS_succ q.toNat (by omega)
    have e4 := stepsS_le_log j.toNat
    have e5 := log2_mono1 j.toNat w (by omega)
    show (0 ≤ i2 ∧ i2 ≤ i ∧ _ ∧ _) ∧ i2.toNat < q.toNat
    refine ⟨⟨by omega, by omega, ?_, ?_⟩, by omega⟩
    · rw [en, ← h3, ← seg_consecutive A (Nat.zero_le _) (Nat.sub_le q.toNat (lowb q.toNat))]
      show v + r + _ = v + _
      rw [seg_add, g1, add_assoc]
      congr 1
      exact add_comm _ _
    · rw [en]
      rw [e3, Nat.add_mul, Nat.one_mul] at h4
      omega
  case vc6.pre =>
    refine ⟨⟨h0, le_refl _, zero_add _, by omega⟩, ?_⟩
    have := hr.bound
    show i.toNat < fuel
    simp only [fuel]
    omega
  case vc7.post.success =>
    rename_i s0 h0' rows r v s1 hI
    obtain ⟨h1, h2⟩ := hI
    refine ⟨h1.trans (seg_rows _ _ _ _ _), h2.trans ?_⟩
    have := stepsS_le_log i.toNat
    have := log2_mono1 i.toNat h (by omega)
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _

/-- `add(i, j, x)`: `A i j += x`. -/
theorem add_spec (t : cp.FenwickTree2D T) (h w : Nat) (A : Nat → Nat → T) (hr : Rep t h w A) (i j : Int) (h0 : 0 ≤ i)
    (hi : i < h) (j0 : 0 ≤ j) (hj : j < w) (x : T) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.FenwickTree2D.add t i j x
    ⦃⇓ t' c => ⌜Rep t' h w (Function.update A i.toNat (Function.update (A i.toNat) j.toNat (A i.toNat j.toNat + x))) ∧
      c ≤ t0 + 2 + (Nat.log2 (h + 1) + 1) * (Nat.log2 (w + 1) + 5)⌝⦄ := by
  have hs := fun (r : cp.FenwickTree T) F hrep => FenwickTree.add_spec r w F hrep j j0 hj x
  mvcgen [cp.FenwickTree2D.add, hs]
  case vc1.inv =>
    exact ⟨fun ⟨rows, q⟩ c => ⌜rows.size = h + 1 ∧ i < q ∧ (q.toNat < h + 1 → Covers (i.toNat + 1) q.toNat) ∧
        (∀ k, 0 < k → k ≤ h → FenwickTree.Rep rows[k]! w (seg A (k - lowb k) k +
          if k < q.toNat ∧ Covers (i.toNat + 1) k then Pi.single j.toNat x else 0)) ∧
        c + stepsA (h + 1) q.toNat * (Nat.log2 (w + 1) + 5) ≤
          t0 + 1 + stepsA (h + 1) (i.toNat + 1) * (Nat.log2 (w + 1) + 5)⌝,
      fun ⟨rows, _⟩ c => ⌜Rep ⟨rows⟩ h w (Function.update A i.toNat (A i.toNat + Pi.single j.toNat x)) ∧
        c ≤ t0 + 2 + stepsA (h + 1) (i.toNat + 1) * (Nat.log2 (w + 1) + 5)⌝,
      fun ⟨_, q⟩ => (h + 1 - q).toNat⟩
  case vc2.step.isTrue =>
    rename_i s0 h0' rows0 i1 b rows iv s1 hI hq
    obtain ⟨rw', q⟩ := b
    obtain ⟨h1, h2, h3, h4, h5⟩ := hI
    have hq : ¬ q < size rw' := by simpa using hq
    simp only [size] at hq
    refine ⟨⟨hr.bound, h1, fun k hk hkh => ?_⟩, by omega⟩
    have g := h4 k hk hkh
    rw [if_congr (show (k < q.toNat ∧ Covers (i.toNat + 1) k) ↔ (k - lowb k ≤ i.toNat ∧ i.toNat < k) by
      unfold Covers; omega) rfl rfl] at g
    show FenwickTree.Rep rw'[k]! w _
    rw [seg_update]
    exact g
  case vc3.F =>
    rename_i s0 h0' rows0 i1 b rows iv s1 hI hq
    exact seg A (iv.toNat - lowb iv.toNat) iv.toNat
  case vc4.hrep =>
    rename_i s0 h0' rows0 i1 b rows iv s1 hI hq
    obtain ⟨rw', q⟩ := b
    obtain ⟨h1, h2, h3, h4, h5⟩ := hI
    have hq : q < size rw' := by simpa using hq
    simp only [size] at hq
    have g := h4 q.toNat (by omega) (by omega)
    rw [if_neg (by omega), add_zero] at g
    exact g
  case vc5.step.isFalse.post.success =>
    rename_i s0 h0' rows0 i1 b rows iv s1 hI hq r rows2 i2 s2 h2'
    obtain ⟨rw', q⟩ := b
    obtain ⟨h1, h2, h3, h4, h5⟩ := hI
    obtain ⟨g1, g2⟩ := h2'
    have hq : q < size rw' := by simpa using hq
    simp only [size] at hq
    have hl := lowb_pos q.toNat (by omega)
    have ei : i2 = q + (lowb q.toNat : Int) := by
      show q + land q (-q) = _
      rw [land_neg q (by omega)]
    have en : i2.toNat = q.toNat + lowb q.toNat := by omega
    have hc := h3 (by omega)
    have e3 := stepsA_succ (h + 1) q.toNat (by omega) (by omega)
    have g := h4 q.toNat (by omega) (by omega)
    have hw : (get rw' q).tree.size = w + 1 := rep_size_pos (t := rw'[q.toNat]!) g (by rcases g.size with c | c <;> omega)
    have g2 : s2 = s1 + 1 + 2 + stepsA (w + 1) (j.toNat + 1) := by rw [← hw]; exact g2
    have e4 := stepsA_le_log (w + 1) (j.toNat + 1) (by omega)
    rw [update_single] at g1
    have st := node_step (p := i.toNat + 1) h1 (show 0 < q.toNat by omega) (by omega) hc h4 g1
    rw [show ((q.toNat : Nat) : Int) = q by omega] at st
    show (_ ∧ i < i2 ∧ _ ∧ _ ∧ _) ∧ (h + 1 - i2 : Int).toNat < (h + 1 - q : Int).toNat
    refine ⟨⟨?_, by omega, fun _ => ?_, ?_, ?_⟩, by omega⟩
    · show (set rw' q r).size = _
      simp [h1]
    · rw [en]; exact covers_next _ _ (by omega) hc
    · rw [en]; exact st
    · rw [en]
      rw [e3, Nat.add_mul, Nat.one_mul] at h5
      omega
  case vc6.pre =>
    rename_i s0 h0' rows0 i1
    have e : (i + 1).toNat = i.toNat + 1 := by omega
    have hb := hr.bound
    show (_ ∧ i < i + 1 ∧ _ ∧ _ ∧ _) ∧ (h + 1 - (i + 1) : Int).toNat < fuel
    refine ⟨⟨hr.size, by omega, fun _ => ?_, fun k hk hkh => ?_, ?_⟩, by simp only [fuel]; omega⟩
    · have := lowb_pos (i.toNat + 1) (by omega)
      show Covers (i.toNat + 1) (i + 1).toNat
      rw [e]; unfold Covers; omega
    · show FenwickTree.Rep t.rows[k]! w (seg A (k - lowb k) k +
        if k < (i + 1).toNat ∧ Covers (i.toNat + 1) k then Pi.single j.toNat x else 0)
      rw [if_neg (by unfold Covers; omega), add_zero]
      exact hr.node k hk hkh
    · show _ + stepsA (h + 1) (i + 1).toNat * _ ≤ _
      rw [e]; omega
  case vc7.post.success =>
    rename_i s0 h0' rows0 i1 r rows2 s1 hI
    obtain ⟨h1, h2⟩ := hI
    rw [update_single]
    refine ⟨h1, h2.trans ?_⟩
    have := stepsA_le_log (h + 1) (i.toNat + 1) (by omega)
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _

/-- `FenwickTree2D(h, w)`: the table of zeros. -/
theorem init_int_spec (hd : (default : T) = 0) (h w : Int) (h0 : 0 ≤ h) (hn : h + 1 < 2 ^ 31) (w0 : 0 ≤ w)
    (hw : w + 1 < 2 ^ 31) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ (cp.FenwickTree2D.init_int_int h w : Cpp.M (cp.FenwickTree2D T))
    ⦃⇓ t c => ⌜Rep t h.toNat w.toNat (fun _ _ => 0) ∧ c = t0 + 1 + (h.toNat + 1) * (w.toNat + 4)⌝⦄ := by
  have hs := fun t0 => FenwickTree.init_int_spec (T := T) hd w w0 hw t0
  mvcgen [cp.FenwickTree2D.init_int_int, hs]
  case inv1 =>
    exact ⇓⟨xs, rows⟩ c => ⌜rows.size = xs.prefix.length ∧
      (∀ k < xs.prefix.length, FenwickTree.Rep rows[k]! w.toNat (0 : Nat → T)) ∧
      c = t0 + 1 + xs.prefix.length * (w.toNat + 4)⌝
  case vc1.step.post.success =>
    rename_i s0 h0' rows0 pref cur suff hr rs s1 hI r s2 hR rows
    obtain ⟨h1, h2, h3⟩ := hI
    obtain ⟨g1, g2⟩ := hR
    simp only [List.length_append, List.length_singleton]
    refine ⟨by simp +zetaDelta [h1], fun k hk => ?_, by rw [Nat.add_mul]; dsimp only at h3; omega⟩
    simp only [rows]
    rw [getElemBang_push]
    by_cases c : k < pref.length
    · rw [if_pos (by rw [h1]; exact c)]; exact h2 k c
    · rw [if_neg (by rw [h1]; exact c), if_pos (by rw [h1]; show k = pref.length; omega)]
      exact g1
  case vc2.pre =>
    exact ⟨rfl, fun k hk => by simp at hk, by simp; omega⟩
  case vc3.post.success =>
    rename_i s0 h0' rows0 r s1 hI
    obtain ⟨h1, h2, h3⟩ := hI
    have hl : (range 0 (h + 1)).length = h.toNat + 1 := by rw [range_length]; omega
    dsimp only at h1 h2 h3
    rw [hl] at h1 h2 h3
    refine ⟨⟨by omega, h1, fun k hk hkh => ?_⟩, h3⟩
    rw [show (fun _ _ => 0 : Nat → Nat → T) = 0 from rfl, seg_zero]
    exact h2 k (by omega)
  all_goals simp

/-- `FenwickTree2D(a)`: the table `a`, whose rows have the same length `w`. -/
theorem init_vec_spec (a : Array (Array T)) (w : Nat) (ha : ∀ i < a.size, (a[i]!).size = w) (hn : a.size + 1 < 2 ^ 31)
    (hw : w + 1 < 2 ^ 31) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.FenwickTree2D.init_vec a
    ⦃⇓ t c => ⌜Rep t a.size w (fun i j => (a[i]!)[j]!) ∧ c ≤ t0 + 10 * (a.size + 1) * (w + 1)⌝⦄ := by
  have hs := fun (v : Array T) h => FenwickTree.init_vec_spec v h
  mvcgen [cp.FenwickTree2D.init_vec, hs]
  case inv1 =>
    rename_i s0 h0' rows0 hI0 b0 un b1
    exact ⇓⟨xs, q⟩ c => ⌜q.size = xs.prefix.length + 1 ∧ (q[0]!).size = 0 ∧ (∀ i < xs.prefix.length, q[i + 1]! = a[i]!) ∧
      c = t0 + 2 + xs.prefix.length * (w + 2)⌝
  case inv2 =>
    rename_i s0 h0' rows0 hI0 b0 un b1 r1 s1 hL1
    exact ⇓⟨xs, q⟩ c => ⌜Rows a w (xs.prefix.length + 1) q ∧ c ≤ s1 + xs.prefix.length * (w + 1)⌝
  case inv3 =>
    rename_i s0 h0' rows0 hI0 b0 un b1 r1 s1 hL1 pref cur suff hr b2 s2 hL2 kk hk wI
    exact ⇓⟨xs, q⟩ c => ⌜Adding b2 w cur.toNat kk.toNat xs.prefix.length q ∧ c = s2 + 1 + xs.prefix.length⌝
  case inv4 =>
    rename_i s0 h0' rows0 hI0 b0 un b1 r1 s1 hL1 r2 s2 hL2
    exact ⇓⟨xs, q⟩ c => ⌜q.size = xs.prefix.length ∧
      (∀ k < xs.prefix.length, 0 < k → FenwickTree.Rep q[k]! w
        (seg (fun i j => (a[i]!)[j]! : Nat → Nat → T) (k - lowb k) k)) ∧
      c ≤ s2 + xs.prefix.length * (4 * w + 4)⌝
  case vc1.step =>
    rename_i s0 h0' rows0 hI0 b0 un b1 pref cur suff hr b2 s1 hL t1 b3
    obtain ⟨h1, h2, h3, h4⟩ := hL
    dsimp only at h1 h2 h3 h4
    obtain ⟨hcur, hlt⟩ := Proofs.Cpp.EulerianTrail.range_at hr
    have hlt : pref.length < a.size := by simpa +zetaDelta [size] using hlt
    subst hcur
    have ht1 : t1 = a[pref.length]! := by show get a _ = _; rw [get_eq, Int.toNat_natCast]
    simp only [List.length_append, List.length_singleton]
    refine ⟨by simp +zetaDelta [h1], ?_, fun i hi => ?_, ?_⟩
    · simp only [b3]; rw [getElemBang_push, if_pos (by omega)]; exact h2
    · simp only [b3]; rw [getElemBang_push]
      by_cases c : i < pref.length
      · rw [if_pos (by omega)]; exact h3 i c
      · rw [if_neg (by omega), if_pos (by omega), ht1]
        congr 1; omega
    · rw [ht1, ha _ hlt, Nat.add_mul]; omega
  case vc2.pre =>
    exact ⟨rfl, rfl, fun i hi => by simp at hi, by simp; omega⟩
  case vc3.step =>
    rename_i s0 h0' rows0 hI0 b0 un b1 r1 s1 hL1 pref cur suff hr b2 s2 hL2 kk hk wI pref2 cur2 suff2 hr2 b3 s3 hL3 b4
    have hH : hI0 = (a.size : Int) := rfl
    obtain ⟨hR, hc⟩ := hL2
    dsimp only at hR hc
    have hcur : cur = 1 + (pref.length : Int) := by simpa using range_cursor hr
    have hl := congrArg List.length hr
    simp only [range_length, List.length_append, List.length_cons] at hl
    have hlt : pref.length + 1 < a.size := by omega
    have hkk : kk = ((pref.length + 1 + lowb (pref.length + 1) : Nat) : Int) := by
      show cur + land cur (-cur) = _
      rw [land_neg cur (by omega), show cur.toNat = pref.length + 1 by omega, hcur]
      push_cast; ring
    have hlb := lowb_pos (pref.length + 1) (by omega)
    have hk : kk ≤ hI0 := of_decide_eq_true hk
    obtain ⟨hA, hc2⟩ := hL3
    dsimp only at hA hc2
    obtain ⟨hcur2, hlt2⟩ := Proofs.Cpp.EulerianTrail.range_at hr2
    have hwI : wI = (w : Int) := by
      show size (get b2 cur) = _
      rw [size, get_eq, hR.2.2.1 cur.toNat (by omega) (by omega)]
    simp only [List.length_append, List.length_singleton]
    exact ⟨adding_step hA (by rw [hR.1]; omega) (by omega) (by omega) (by omega) (by omega) hcur2, by omega⟩
  case vc4.step.isTrue.pre =>
    rename_i s0 h0' rows0 hI0 b0 un b1 r1 s1 hL1 pref cur suff hr b2 s2 hL2 kk hk wI
    have hH : hI0 = (a.size : Int) := rfl
    obtain ⟨hR, hc⟩ := hL2
    dsimp only at hR hc
    have hcur : cur = 1 + (pref.length : Int) := by simpa using range_cursor hr
    have hl := congrArg List.length hr
    simp only [range_length, List.length_append, List.length_cons] at hl
    have hlt : pref.length + 1 < a.size := by omega
    have hkk : kk = ((pref.length + 1 + lowb (pref.length + 1) : Nat) : Int) := by
      show cur + land cur (-cur) = _
      rw [land_neg cur (by omega), show cur.toNat = pref.length + 1 by omega, hcur]
      push_cast; ring
    have hlb := lowb_pos (pref.length + 1) (by omega)
    have hk : kk ≤ hI0 := of_decide_eq_true hk
    exact ⟨⟨rfl, fun _ _ => rfl, hR.2.2.1 _ (by omega) (by omega), fun j hj => by simp⟩, by simp⟩
  case vc5.step.isTrue.post.success =>
    rename_i s0 h0' rows0 hI0 b0 un b1 r1 s1 hL1 pref cur suff hr b2 s2 hL2 kk hk wI r3 s3 hL3
    have hH : hI0 = (a.size : Int) := rfl
    obtain ⟨hR, hc⟩ := hL2
    dsimp only at hR hc
    have hcur : cur = 1 + (pref.length : Int) := by simpa using range_cursor hr
    have hl := congrArg List.length hr
    simp only [range_length, List.length_append, List.length_cons] at hl
    have hlt : pref.length + 1 < a.size := by omega
    have hkk : kk = ((pref.length + 1 + lowb (pref.length + 1) : Nat) : Int) := by
      show cur + land cur (-cur) = _
      rw [land_neg cur (by omega), show cur.toNat = pref.length + 1 by omega, hcur]
      push_cast; ring
    have hlb := lowb_pos (pref.length + 1) (by omega)
    have hk : kk ≤ hI0 := of_decide_eq_true hk
    have hwI : wI = (w : Int) := by
      show size (get b2 cur) = _
      rw [size, get_eq, hR.2.2.1 cur.toNat (by omega) (by omega)]
    obtain ⟨hA, hc2⟩ := hL3
    have hl2 : (range 0 wI).length = w := by rw [range_length]; omega
    dsimp only at hA hc2
    rw [hl2] at hA hc2
    rw [show cur.toNat = pref.length + 1 by omega, show kk.toNat = pref.length + 1 + lowb (pref.length + 1) by omega] at hA
    simp only [List.length_append, List.length_singleton]
    exact ⟨rows_add hR (by omega) hlt (by omega) hA, by rw [Nat.add_mul]; omega⟩
  case vc7.step.isFalse =>
    rename_i s0 h0' rows0 hI0 b0 un b1 r1 s1 hL1 pref cur suff hr b2 s2 hL2 kk hk
    have hH : hI0 = (a.size : Int) := rfl
    obtain ⟨hR, hc⟩ := hL2
    dsimp only at hR hc
    have hcur : cur = 1 + (pref.length : Int) := by simpa using range_cursor hr
    have hl := congrArg List.length hr
    simp only [range_length, List.length_append, List.length_cons] at hl
    have hlt : pref.length + 1 < a.size := by omega
    have hkk : kk = ((pref.length + 1 + lowb (pref.length + 1) : Nat) : Int) := by
      show cur + land cur (-cur) = _
      rw [land_neg cur (by omega), show cur.toNat = pref.length + 1 by omega, hcur]
      push_cast; ring
    have hlb := lowb_pos (pref.length + 1) (by omega)
    have hk : ¬ kk ≤ hI0 := by simpa using hk
    simp only [List.length_append, List.length_singleton]
    exact ⟨rows_skip hR (by omega) hlt (by omega), by rw [Nat.add_mul]; omega⟩
  case vc8.post.success.pre =>
    rename_i s0 h0' rows0 hI0 b0 un b1 r1 s1 hL1
    obtain ⟨h1, h2, h3, h4⟩ := hL1
    have hl : (range 0 hI0).length = a.size := by rw [range_length]; simp +zetaDelta [size]
    dsimp only at h1 h2 h3 h4
    rw [hl] at h1 h3
    exact ⟨rows_first ha h1 h2 h3, by simp⟩
  case vc9.h =>
    rename_i s0 h0' rows0 hI0 b0 un b1 r1 s1 hL1 r2 s2 hL2 pref cur suff hr rs s3 hL3 t2
    obtain ⟨⟨hR1, hR2, hR3, -⟩, hc⟩ := hL2
    have hH : hI0 = (a.size : Int) := rfl
    obtain ⟨hcur, hlt⟩ := Proofs.Cpp.EulerianTrail.range_at hr
    have : t2 = r2[pref.length]! := by show get r2 cur = _; rw [hcur, get_eq, Int.toNat_natCast]
    rw [this]
    rcases Nat.eq_zero_or_pos pref.length with e | e
    · rw [e, hR2]; norm_num
    · rw [hR3 _ e (by omega)]; exact hw
  case vc10.step.post.success =>
    rename_i s0 h0' rows0 hI0 b0 un b1 r1 s1 hL1 r2 s2 hL2 pref cur suff hr rs s3 hL3 t2 r s4 hr4 rows
    obtain ⟨hR, hc⟩ := hL2
    have hH : hI0 = (a.size : Int) := rfl
    obtain ⟨hcur, hlt⟩ := Proofs.Cpp.EulerianTrail.range_at hr
    have ht2 : t2 = r2[pref.length]! := by show get r2 cur = _; rw [hcur, get_eq, Int.toNat_natCast]
    have hsz : t2.size ≤ w := by
      rw [ht2]
      rcases Nat.eq_zero_or_pos pref.length with e | e
      · rw [e, hR.2.1]; omega
      · rw [hR.2.2.1 _ e (by omega)]
    obtain ⟨h1, h2, h3⟩ := hL3
    obtain ⟨g1, g2⟩ := hr4
    dsimp only at h1 h2 h3
    simp only [List.length_append, List.length_singleton]
    refine ⟨by simp +zetaDelta [h1], fun k hk hk0 => ?_, by rw [Nat.add_mul]; omega⟩
    simp only [rows]
    rw [getElemBang_push]
    by_cases c : k < pref.length
    · rw [if_pos (by omega)]; exact h2 k c hk0
    · rw [if_neg (by omega), if_pos (by omega)]
      obtain rfl : k = pref.length := by omega
      rw [ht2, hR.2.2.1 _ hk0 (by omega)] at g1
      have hl : (range 1 hI0).length = a.size - 1 := by rw [range_length]; omega
      dsimp only at hR
      rw [hl] at hR
      exact rep_congr g1 (rows_done (by omega) hR hk0 (by omega))
  case vc11.post.success.post.success.pre =>
    exact ⟨rfl, fun k hk => by simp at hk, by simp⟩
  case vc12.post.success.post.success.post.success =>
    rename_i s0 h0' rows0 hI0 b0 un b1 r1 s1 hL1 r2 s2 hL2 r3 s3 hL3
    have hH : hI0 = (a.size : Int) := rfl
    obtain ⟨h1, h2, h3⟩ := hL3
    have c1 := hL1.2.2.2
    have c2 := hL2.2
    have hl : (range 0 hI0).length = a.size := by rw [range_length]; omega
    have hl2 : (range 1 hI0).length = a.size - 1 := by rw [range_length]; omega
    have hl3 : (range 0 (hI0 + 1)).length = a.size + 1 := by rw [range_length]; omega
    dsimp only at h1 h2 h3 c1 c2
    rw [hl3] at h1 h2 h3
    rw [hl] at c1
    rw [hl2] at c2
    refine ⟨⟨by omega, h1, fun k hk hkh => h2 k (by omega) hk⟩, ?_⟩
    have e1 : (a.size - 1) * (w + 1) ≤ (a.size + 1) * (w + 1) := Nat.mul_le_mul_right _ (by omega)
    have e2 : a.size * (w + 2) ≤ (a.size + 1) * (2 * (w + 1)) := Nat.mul_le_mul (by omega) (by omega)
    have e3 : (a.size + 1) * (2 * (w + 1)) = 2 * ((a.size + 1) * (w + 1)) := by ring
    have e4 : (a.size + 1) * (4 * w + 4) = 4 * ((a.size + 1) * (w + 1)) := by ring
    have e5 : 10 * (a.size + 1) * (w + 1) = 10 * ((a.size + 1) * (w + 1)) := by ring
    have e6 : 1 ≤ (a.size + 1) * (w + 1) := Nat.mul_pos (by omega) (by omega)
    omega
  all_goals simp

end Proofs.Cpp.FenwickTree2d

namespace Proofs.Cpp.FenwickTree2d

variable {T : Type} [AddCommGroup T] [Inhabited T]

theorem rect_split (A : Nat → Nat → T) {i1 j1 i2 j2 : Nat} (hi : i1 ≤ i2) (hj : j1 ≤ j2) :
    rect A 0 0 i2 j2 - rect A 0 0 i1 j2 - rect A 0 0 i2 j1 + rect A 0 0 i1 j1 = rect A i1 j1 i2 j2 := by
  simp only [← seg_rows]
  rw [← seg_consecutive A (Nat.zero_le i1) hi]
  simp only [seg_add]
  rw [← seg_consecutive (seg A i1 i2) (Nat.zero_le j1) hj]
  rw [add_sub_cancel_left, add_comm (seg (seg A 0 i1) 0 j1), ← sub_sub, add_sub_cancel_left, sub_add_cancel]

/-- `sum(i1, j1, i2, j2)`: the sum over `[i1, i2) x [j1, j2)`. -/
theorem sum_rect_spec (t : cp.FenwickTree2D T) (h w : Nat) (A : Nat → Nat → T) (hr : Rep t h w A) (i1 j1 i2 j2 : Int)
    (h0 : 0 ≤ i1) (hi : i1 ≤ i2) (h2 : i2 ≤ h) (j0 : 0 ≤ j1) (hj : j1 ≤ j2) (hw : j2 ≤ w) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.FenwickTree2D.sum_int_int_int_int t i1 j1 i2 j2
    ⦃⇓ s c => ⌜s = rect A i1.toNat j1.toNat i2.toNat j2.toNat ∧
      c ≤ t0 + 9 + 4 * ((Nat.log2 h + 1) * (Nat.log2 w + 4))⌝⦄ := by
  obtain ⟨s1, c1, e1, p1⟩ := run_of_triple (sum_spec t h w A hr i2 j2 (by omega) h2 (by omega) hw (t0 + 1))
  obtain ⟨s2, c2, e2, p2⟩ := run_of_triple (sum_spec t h w A hr i1 j2 h0 (by omega) (by omega) hw c1)
  obtain ⟨s3, c3, e3, p3⟩ := run_of_triple (sum_spec t h w A hr i2 j1 (by omega) h2 j0 (by omega) c2)
  obtain ⟨s4, c4, e4, p4⟩ := run_of_triple (sum_spec t h w A hr i1 j1 h0 (by omega) j0 (by omega) c3)
  apply triple_of_run (s1 - s2 - s3 + s4) c4
  · simp [cp.FenwickTree2D.sum_int_int_int_int, tick, e1, e2, e3, e4]
  · refine ⟨?_, by omega⟩
    rw [p1.1, p2.1, p3.1, p4.1]
    exact rect_split A (by omega) (by omega)

end Proofs.Cpp.FenwickTree2d
