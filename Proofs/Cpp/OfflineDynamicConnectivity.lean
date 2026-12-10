import Proofs.Cpp.Gen.OfflineDynamicConnectivity
import Proofs.Math.OfflineConnectivityMath
import Proofs.Cpp.RollbackUnionFind
import Proofs.Cpp.FenwickTree
import Proofs.Cpp.NearestSmaller

/-! # `OfflineDynamicConnectivity` (library/graph/offline_dynamic_connectivity.hpp)

`Valid n ops st`: `st` is the state after the calls `ops`. `solve_spec`: the result of `solve` is `answers ops`
(`Proofs/Math/OfflineConnectivityMath.lean`), in `O(n + q log q log n)` steps for `q` calls. -/

open Std.Do Proofs.Cpp Proofs.Cpp.Gen Relation Proofs.Math.OfflineConnectivity
open Proofs.Cpp.RollbackUnionFind (Hist Linked linked_iff)

namespace Proofs.Cpp.OfflineDynamicConnectivity


/-- `z` is in a node of the segment tree above the leaf `τ`. -/
def cov (seg : Array (Array Int)) (H : Nat) (z : Int) (τ : Nat) : Prop := ∃ j ≤ H, z ∈ seg[(2 ^ H + τ) / 2 ^ j]!

/-- The total size of the nodes. -/
def tot (seg : Array (Array Int)) (H : Nat) : Nat := ∑ v ∈ Finset.range (2 ^ (H + 1)), seg[v]!.size

theorem push_get {seg : Array (Array Int)} {v : Nat} (hv : v < seg.size) (e : Int) (w : Nat) :
    (set seg (v : Int) ((get seg (v : Int)).push e))[w]! = if w = v then seg[v]!.push e else seg[w]! := by
  rw [getElemBang_set _ _ _ _ (by rw [Int.toNat_natCast]; exact hv), Int.toNat_natCast]; rfl

theorem cov_push {seg : Array (Array Int)} {H v : Nat} (hv : v < seg.size) (e z : Int) (τ : Nat) :
    cov (set seg (v : Int) ((get seg (v : Int)).push e)) H z τ ↔
      cov seg H z τ ∨ (z = e ∧ ∃ j ≤ H, (2 ^ H + τ) / 2 ^ j = v) := by
  unfold cov
  simp only [push_get hv]
  constructor
  · rintro ⟨j, hj, h⟩
    split at h
    · rename_i c
      rcases Array.mem_push.mp h with h | h
      · left; exact ⟨j, hj, by rw [c]; exact h⟩
      · right; exact ⟨h, j, hj, c⟩
    · left; exact ⟨j, hj, h⟩
  · rintro (⟨j, hj, h⟩ | ⟨rfl, j, hj, h⟩)
    · refine ⟨j, hj, ?_⟩
      split
      · rename_i c; rw [c] at h; exact Array.mem_push.mpr (Or.inl h)
      · exact h
    · refine ⟨j, hj, ?_⟩
      rw [if_pos h]; exact Array.mem_push_self

theorem tot_push {seg : Array (Array Int)} {H v : Nat} (hv : v < seg.size) (e : Int) (hs : seg.size = 2 ^ (H + 1)) :
    tot (set seg (v : Int) ((get seg (v : Int)).push e)) H = tot seg H + 1 := by
  unfold tot
  have : ∀ w ∈ Finset.range (2 ^ (H + 1)), (set seg (v : Int) ((get seg (v : Int)).push e))[w]!.size =
      seg[w]!.size + if w = v then 1 else 0 := fun w _ => by
    rw [push_get hv]; split
    · rename_i c; rw [c, Array.size_push]
    · rfl
  rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_ite_eq' (Finset.range _) v (fun _ => 1),
    if_pos (Finset.mem_range.mpr (by omega))]

/-- The loop of `cover_interval` at the height `i`, after `T` additions. -/
structure CS (seg0 : Array (Array Int)) (H L R : Nat) (e : Int) (seg : Array (Array Int)) (i X Y T : Nat) : Prop where
  sz : seg.size = 2 ^ (H + 1)
  lo : 2 ^ H ≤ X * 2 ^ i
  hi : Y * 2 ^ i ≤ 2 ^ (H + 1)
  cv : ∀ z τ, τ < 2 ^ H → ((cov seg H z τ ∨ (z = e ∧ X ≤ (2 ^ H + τ) / 2 ^ i ∧ (2 ^ H + τ) / 2 ^ i < Y)) ↔
    (cov seg0 H z τ ∨ (z = e ∧ L ≤ τ ∧ τ < R)))
  mem : ∀ v : Nat, ∀ z : Int, z ∈ seg[v]! → z ∈ seg0[v]! ∨ z = e
  tt : tot seg H ≤ tot seg0 H + T

theorem cs_height {X Y H i : Nat} (lo : 2 ^ H ≤ X * 2 ^ i) (hi : Y * 2 ^ i ≤ 2 ^ (H + 1)) (h : X < Y) :
    i ≤ H ∧ 0 < X ∧ (X + 1) * 2 ^ i ≤ 2 ^ (H + 1) ∧ X < 2 ^ (H + 1) := by
  have hp := Nat.two_pow_pos i
  have hq := Nat.two_pow_pos H
  have hX : 0 < X := by
    rcases Nat.eq_zero_or_pos X with c | c
    · subst c; omega
    · exact c
  have h2 : (X + 1) * 2 ^ i ≤ 2 ^ (H + 1) := le_trans (Nat.mul_le_mul_right _ h) hi
  refine ⟨?_, hX, h2, ?_⟩
  · by_contra hc
    have h3 : 2 ^ (H + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
    have h4 : 2 * 2 ^ i ≤ (X + 1) * 2 ^ i := Nat.mul_le_mul_right _ (by omega)
    omega
  · have : X + 1 ≤ (X + 1) * 2 ^ i := Nat.le_mul_of_pos_right _ hp
    omega

theorem leaf_range {H τ : Nat} (h : τ < 2 ^ H) : 2 ^ H ≤ 2 ^ H + τ ∧ 2 ^ H + τ < 2 ^ (H + 1) := by
  rw [pow_succ]; omega

theorem cs_x {seg0 seg : Array (Array Int)} {H L R i X Y T : Nat} {e : Int} (h : CS seg0 H L R e seg i X Y T)
    (hXY : X < Y) : CS seg0 H L R e (set seg (X : Int) ((get seg (X : Int)).push e)) i (X + 1) Y (T + 1) := by
  obtain ⟨hi, -, h2, hX⟩ := cs_height h.lo h.hi hXY
  have hv : X < seg.size := by rw [h.sz]; exact hX
  refine ⟨by simp [h.sz], ?_, h.hi, fun z τ hτ => ?_, fun v z hz => ?_, ?_⟩
  · have := h.lo
    rw [Nat.add_mul]; omega
  · rw [← h.cv z τ hτ, cov_push hv, at_level (leaf_range hτ) hi h.lo h2]
    generalize (2 ^ H + τ) / 2 ^ i = w
    have key : (X ≤ w ∧ w < Y) ↔ (w = X ∨ (X + 1 ≤ w ∧ w < Y)) := by omega
    rw [key]; tauto
  · rw [push_get hv] at hz
    split at hz
    · rename_i c
      rcases Array.mem_push.mp hz with hz | hz
      · rw [c]; exact h.mem X z hz
      · exact Or.inr hz
    · exact h.mem v z hz
  · rw [tot_push hv e h.sz]; have := h.tt; omega

theorem cs_y {seg0 seg : Array (Array Int)} {H L R i X Y T : Nat} {e : Int} (h : CS seg0 H L R e seg i X (Y + 1) T)
    (hXY : X ≤ Y) : CS seg0 H L R e (set seg (Y : Int) ((get seg (Y : Int)).push e)) i X Y (T + 1) := by
  have hlo : 2 ^ H ≤ Y * 2 ^ i := le_trans h.lo (Nat.mul_le_mul_right _ hXY)
  obtain ⟨hi, -, h2, hY⟩ := cs_height hlo h.hi (Nat.lt_succ_self Y)
  have hv : Y < seg.size := by rw [h.sz]; exact hY
  refine ⟨by simp [h.sz], h.lo, ?_, fun z τ hτ => ?_, fun v z hz => ?_, ?_⟩
  · have := h.hi
    rw [Nat.add_mul] at this; omega
  · rw [← h.cv z τ hτ, cov_push hv, at_level (leaf_range hτ) hi hlo h2]
    generalize (2 ^ H + τ) / 2 ^ i = w
    have key : (X ≤ w ∧ w < Y + 1) ↔ (w = Y ∨ (X ≤ w ∧ w < Y)) := by omega
    rw [key]; tauto
  · rw [push_get hv] at hz
    split at hz
    · rename_i c
      rcases Array.mem_push.mp hz with hz | hz
      · rw [c]; exact h.mem Y z hz
      · exact Or.inr hz
    · exact h.mem v z hz
  · rw [tot_push hv e h.sz]; have := h.tt; omega

theorem cs_half {seg0 seg : Array (Array Int)} {H L R i X Y T : Nat} {e : Int}
    (h : CS seg0 H L R e seg i X Y T) (hX : X % 2 = 0) (hY : Y % 2 = 0) :
    CS seg0 H L R e seg (i + 1) (X / 2) (Y / 2) T := by
  obtain ⟨A, rfl⟩ : ∃ A, X = 2 * A := ⟨X / 2, by omega⟩
  obtain ⟨B, rfl⟩ : ∃ B, Y = 2 * B := ⟨Y / 2, by omega⟩
  rw [show 2 * A / 2 = A by omega, show 2 * B / 2 = B by omega]
  have e2 : ∀ Z, Z * 2 ^ (i + 1) = 2 * Z * 2 ^ i := fun Z => by rw [pow_succ]; ring
  refine ⟨h.sz, by rw [e2]; exact h.lo, by rw [e2]; exact h.hi, fun z τ hτ => ?_, h.mem, h.tt⟩
  rw [← h.cv z τ hτ, pow_succ, ← Nat.div_div_eq_div_mul]
  generalize (2 ^ H + τ) / 2 ^ i = w
  have : (A ≤ w / 2 ∧ w / 2 < B) ↔ (2 * A ≤ w ∧ w < 2 * B) := by omega
  rw [this]

/-- The state of the loop of `cover_interval`. -/
def CI (seg0 : Array (Array Int)) (H L R t0 : Nat) (e : Int) (seg : Array (Array Int)) (x y : Int) (c : Nat) : Prop :=
  ∃ i X Y : Nat, x = X ∧ y = Y ∧ i ≤ H + 1 ∧ CS seg0 H L R e seg i X Y (2 * i) ∧ c ≤ t0 + 1 + 3 * i

theorem ci_step {seg0 seg s1 s2 : Array (Array Int)} {H L R t0 c c' : Nat} {e x y x1 y1 : Int}
    (h : CI seg0 H L R t0 e seg x y c) (hlt : x < y) (hc : c' ≤ c + 3)
    (h1 : (Cpp.mod x 2 = 1 ∧ s1 = set seg x ((get seg x).push e) ∧ x1 = x + 1) ∨ (¬ Cpp.mod x 2 = 1 ∧ s1 = seg ∧ x1 = x))
    (h2 : (Cpp.mod y 2 = 1 ∧ s2 = set s1 (y - 1) ((get s1 (y - 1)).push e) ∧ y1 = y - 1) ∨
      (¬ Cpp.mod y 2 = 1 ∧ s2 = s1 ∧ y1 = y)) :
    CI seg0 H L R t0 e s2 (Cpp.div x1 2) (Cpp.div y1 2) c' ∧ (Cpp.div y1 2).toNat < y.toNat := by
  obtain ⟨i, X, Y, rfl, rfl, -, hS, hcc⟩ := h
  have hXY : X < Y := by omega
  have hi := (cs_height hS.lo hS.hi hXY).1
  have mX : Cpp.mod (X : Int) 2 = ((X % 2 : Nat) : Int) := rfl
  have mY : Cpp.mod (Y : Int) 2 = ((Y % 2 : Nat) : Int) := rfl
  rw [mX] at h1
  rw [mY] at h2
  obtain ⟨X1, T1, hx1, hS1, hT1, hp1, hl1⟩ : ∃ X1 T1 : Nat, x1 = X1 ∧ CS seg0 H L R e s1 i X1 Y T1 ∧ T1 ≤ 2 * i + 1 ∧
      X1 % 2 = 0 ∧ X1 ≤ Y := by
    rcases h1 with ⟨a, rfl, rfl⟩ | ⟨a, rfl, rfl⟩
    · exact ⟨X + 1, 2 * i + 1, rfl, cs_x hS hXY, le_refl _, by omega, by omega⟩
    · exact ⟨X, 2 * i, rfl, hS, by omega, by omega, by omega⟩
  obtain ⟨Y1, T2, hy1, hS2, hT2, hp2, hl2⟩ : ∃ Y1 T2 : Nat, y1 = Y1 ∧ CS seg0 H L R e s2 i X1 Y1 T2 ∧ T2 ≤ 2 * i + 2 ∧
      Y1 % 2 = 0 ∧ Y1 ≤ Y := by
    rcases h2 with ⟨a, rfl, rfl⟩ | ⟨a, rfl, rfl⟩
    · obtain ⟨Z, rfl⟩ : ∃ Z, Y = Z + 1 := ⟨Y - 1, by omega⟩
      have ez : ((Z + 1 : Nat) : Int) - 1 = (Z : Int) := by push_cast; ring
      rw [ez]
      exact ⟨Z, T1 + 1, rfl, cs_y hS1 (by omega), by omega, by omega, by omega⟩
    · exact ⟨Y, T1, rfl, hS1, by omega, by omega, by omega⟩
  subst hx1; subst hy1
  have dX : Cpp.div (X1 : Int) 2 = ((X1 / 2 : Nat) : Int) := rfl
  have dY : Cpp.div (Y1 : Int) 2 = ((Y1 / 2 : Nat) : Int) := rfl
  rw [dX, dY]
  refine ⟨⟨i + 1, X1 / 2, Y1 / 2, rfl, rfl, by omega, ?_, by omega⟩, by omega⟩
  have hf := cs_half hS2 hp1 hp2
  exact ⟨hf.sz, hf.lo, hf.hi, hf.cv, hf.mem, by have := hf.tt; omega⟩

theorem cover_spec (seg : Array (Array Int)) (l r e : Int) (H : Nat) (hH : H ≤ 40) (t0 : Nat) :
    ⦃fun c => ⌜c = t0 ∧ (seg.size = 2 ^ (H + 1) ∧ 0 ≤ l ∧ 0 ≤ r ∧ r ≤ 2 ^ H)⌝⦄ cp.cover_interval seg l r e
    ⦃⇓ q c => ⌜q.size = 2 ^ (H + 1) ∧
      (∀ z τ, τ < 2 ^ H → (cov q H z τ ↔ cov seg H z τ ∨ (z = e ∧ l ≤ (τ : Int) ∧ (τ : Int) < r))) ∧
      (∀ v : Nat, ∀ z : Int, z ∈ q[v]! → z ∈ seg[v]! ∨ z = e) ∧ tot q H ≤ tot seg H + 2 * (H + 1) ∧ c ≤ t0 + 3 * H + 5⌝⦄ := by
  apply Proofs.Cpp.WeightedUnionFind.triple_pre
  rintro ⟨hs, hl, hr, hrH⟩
  obtain ⟨L, rfl⟩ := Int.eq_ofNat_of_zero_le hl
  obtain ⟨R, rfl⟩ := Int.eq_ofNat_of_zero_le hr
  have hp : (2 : Nat) ^ (H + 1) = 2 * 2 ^ H := by rw [pow_succ]; ring
  have hRH : R ≤ 2 ^ H := by exact_mod_cast hrH
  mvcgen [cp.cover_interval]
  case vc1.inv =>
    exact ⟨fun b c => ⌜CI seg H L R t0 e b.1 b.2.1 b.2.2 c⌝,
      fun b c => ⌜∃ c0, CI seg H L R t0 e b.1 b.2.1 b.2.2 c0 ∧ c = c0 + 1 ∧ ¬ b.2.1 < b.2.2⌝, fun b => b.2.2.toNat⟩
  case vc2.step.isTrue =>
    rename_i s0 h0 sz x0 y0 b seg' z x y s hI hlt
    refine ⟨s, hI, rfl, fun h => ?_⟩
    simp [x, y, h] at hlt
  case vc3.step.isFalse.isTrue.isTrue =>
    rename_i s0 h0 sz x0 y0 b seg1 z x y s hI hlt jp hx seg2 x2 jp2 hy y2 seg3 x3 y3
    refine ci_step hI ?_ (by omega) (Or.inl ⟨of_decide_eq_true hx, rfl, rfl⟩) (Or.inl ⟨of_decide_eq_true hy, rfl, rfl⟩)
    simpa using hlt
  case vc4.step.isFalse.isTrue.isFalse =>
    rename_i s0 h0 sz x0 y0 b seg1 z x y s hI hlt jp hx seg2 x2 jp2 hy x3 y3
    refine ci_step hI ?_ (by omega) (Or.inl ⟨of_decide_eq_true hx, rfl, rfl⟩) (Or.inr ⟨fun h => hy (decide_eq_true h), rfl, rfl⟩)
    simpa using hlt
  case vc5.step.isFalse.isFalse.isTrue =>
    rename_i s0 h0 sz x0 y0 b seg1 z x y s hI hlt jp hx jp2 hy y2 seg3 x3 y3
    refine ci_step hI ?_ (by omega) (Or.inr ⟨fun h => hx (decide_eq_true h), rfl, rfl⟩) (Or.inl ⟨of_decide_eq_true hy, rfl, rfl⟩)
    simpa using hlt
  case vc6.step.isFalse.isFalse.isFalse =>
    rename_i s0 h0 sz x0 y0 b seg1 z x y s hI hlt jp hx jp2 hy x3 y3
    refine ci_step hI ?_ (by omega) (Or.inr ⟨fun h => hx (decide_eq_true h), rfl, rfl⟩)
      (Or.inr ⟨fun h => hy (decide_eq_true h), rfl, rfl⟩)
    simpa using hlt
  case vc7.pre =>
    rename_i s0 h0 sz x y
    have hsz : Cpp.div sz 2 = ((2 ^ H : Nat) : Int) := by
      show Cpp.div (seg.size : Int) 2 = _
      rw [hs, hp]
      show ((2 * 2 ^ H / 2 : Nat) : Int) = _
      rw [Nat.mul_div_cancel_left _ (by omega)]
    have ex : x = ((L + 2 ^ H : Nat) : Int) := by show (L : Int) + Cpp.div sz 2 = _; rw [hsz]; rfl
    have ey : y = ((R + 2 ^ H : Nat) : Int) := by show (R : Int) + Cpp.div sz 2 = _; rw [hsz]; rfl
    rw [ex, ey]
    have hq : 2 ^ H ≤ 2 ^ 40 := Nat.pow_le_pow_right (by omega) hH
    refine ⟨⟨0, _, _, rfl, rfl, by omega, ⟨hs, by omega, by omega, fun z τ hτ => ?_, fun v z h => Or.inl h, Nat.le_add_right _ _⟩, by omega⟩, ?_⟩
    · rw [pow_zero, Nat.div_one]
      have : (L + 2 ^ H ≤ 2 ^ H + τ ∧ 2 ^ H + τ < R + 2 ^ H) ↔ (L ≤ τ ∧ τ < R) := by omega
      rw [this]
    · show (((R + 2 ^ H : Nat) : Int)).toNat < 2 ^ 64
      rw [Int.toNat_natCast]; omega
  case vc8.post.success =>
    rename_i s0 h0 sz x y b s hd
    obtain ⟨c0, ⟨i, X, Y, hx, hy, hi, hS, hc0⟩, hc, hlt⟩ := hd
    rw [hx, hy] at hlt
    refine ⟨hS.sz, fun z τ hτ => ?_, hS.mem, le_trans hS.tt (by omega), by omega⟩
    rw [Int.ofNat_le, Int.ofNat_lt, ← hS.cv z τ hτ]
    constructor
    · exact Or.inl
    · rintro (h | h)
      · exact h
      · omega
  all_goals simp

/-! ## The calls -/

/-- The key of a pair of vertices in the map. -/
def ky (n : Nat) (st : cp.OfflineDynamicConnectivity) (i : Nat) : Int := st.a_[i]! * n + st.b_[i]!

/-- `st` is the state after the calls `ops`. -/
structure Valid (n : Nat) (ops : List (Int × Nat × Nat)) (st : cp.OfflineDynamicConnectivity) : Prop where
  nn : st.n_ = n
  sk : st.kind_.size = ops.length
  sa : st.a_.size = ops.length
  sb : st.b_.size = ops.length
  si : st.id_.size = ops.length
  lt : ∀ i < ops.length, ops[i]!.2.1 < n ∧ ops[i]!.2.2 < n
  hk : ∀ i < ops.length, st.kind_[i]! = ops[i]!.1
  ha : ∀ i < ops.length, st.a_[i]! = ((min ops[i]!.2.1 ops[i]!.2.2 : Nat) : Int)
  hb : ∀ i < ops.length, st.b_[i]! = ((max ops[i]!.2.1 ops[i]!.2.2 : Nat) : Int)
  hi : ∀ i < ops.length, 0 ≤ st.id_[i]! ∧ st.id_[i]! ≤ i
  key : ∀ i < ops.length, st.a_[(st.id_[i]!).toNat]! = st.a_[i]! ∧ st.b_[(st.id_[i]!).toNat]! = st.b_[i]!
  eq : ∀ i < ops.length, ∀ j < ops.length, st.a_[i]! = st.a_[j]! → st.b_[i]! = st.b_[j]! → st.id_[i]! = st.id_[j]!
  sorted : st.first_.Pairwise (fun p q => p.1 < q.1)
  len : st.first_.length ≤ ops.length
  sound : ∀ p ∈ st.first_, ∃ i < ops.length, p.1 = ky n st i ∧ p.2 = st.id_[i]!
  complete : ∀ i < ops.length, (ky n st i, st.id_[i]!) ∈ st.first_

theorem Valid.ids {n : Nat} {ops : List (Int × Nat × Nat)} {st : cp.OfflineDynamicConnectivity} (h : Valid n ops st) :
    Ids ops (fun i => (st.a_[i]!).toNat) (fun i => (st.b_[i]!).toNat) (fun i => (st.id_[i]!).toNat) := by
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi j hj e1 e2 => ?_⟩
  · show (st.a_[i]!).toNat = _; rw [h.ha i hi, Int.toNat_natCast]
  · show (st.b_[i]!).toNat = _; rw [h.hb i hi, Int.toNat_natCast]
  · have := h.hi i hi; show (st.id_[i]!).toNat ≤ i; omega
  · have := h.key i hi; show _ = (st.a_[i]!).toNat ∧ _ = (st.b_[i]!).toNat; rw [← this.1, ← this.2]; exact ⟨rfl, rfl⟩
  · show (st.id_[i]!).toNat = (st.id_[j]!).toNat
    rw [h.eq i hi j hj]
    · have e1 : (st.a_[i]!).toNat = (st.a_[j]!).toNat := e1
      rw [h.ha i hi, h.ha j hj] at *; omega
    · have e2 : (st.b_[i]!).toNat = (st.b_[j]!).toNat := e2
      rw [h.hb i hi, h.hb j hj] at *; omega

theorem key_inj {n a b a' b' : Nat} (hb : b < n) (hb' : b' < n)
    (h : (a : Int) * n + b = (a' : Int) * n + b') : a = a' ∧ b = b' := by
  have h : a * n + b = a' * n + b' := by exact_mod_cast h
  have hd : ∀ x y, y < n → (x * n + y) / n = x ∧ (x * n + y) % n = y := fun x y hy => by
    rw [Nat.mul_comm]
    exact ⟨by rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hy, add_zero], by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hy]⟩
  have h1 := hd a b hb
  have h2 := hd a' b' hb'
  rw [h] at h1
  exact ⟨h1.1.symm.trans h2.1, h1.2.symm.trans h2.2⟩

/-- The lookup by `lower_bound`. -/
theorem lower_found {m : List (Int × Int)} (hs : m.Pairwise (fun p q => p.1 < q.1)) (k : Int) :
    let it := m.findIdx (fun p => !(decide (p.1 < k)))
    (it < m.length → (m[it]!).1 = k → m[it]! ∈ m) ∧
    ((∃ p ∈ m, p.1 = k) → it < m.length ∧ (m[it]!).1 = k) := by
  intro it
  constructor
  · intro h _
    rw [getElem!_pos m it h]; exact List.getElem_mem _
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
    have hle : it ≤ j := by
      by_contra hc
      have := List.not_of_lt_findIdx (p := fun q : Int × Int => !(decide (q.1 < (m[j]).1))) (show j < it by omega)
      simp at this
    have hl : it < m.length := by omega
    refine ⟨hl, ?_⟩
    rw [getElem!_pos m it hl]
    have h1 : (!(decide ((m[it]).1 < (m[j]).1))) = true := List.findIdx_getElem (w := hl)
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h1
    rcases Nat.lt_or_ge it j with c | c
    · exact absurd (List.pairwise_iff_getElem.mp hs it j hl hj c) h1
    · have : it = j := by omega
      simp only [this]

theorem put_spec {m : List (Int × Int)} {k v : Int} (hs : m.Pairwise (fun p q => p.1 < q.1)) (hk : ∀ p ∈ m, p.1 ≠ k) :
    (omapPut (fun a b : Int => decide (a < b)) k v m).Pairwise (fun p q => p.1 < q.1) ∧
    (∀ p, p ∈ omapPut (fun a b : Int => decide (a < b)) k v m ↔ p = (k, v) ∨ p ∈ m) ∧
    (omapPut (fun a b : Int => decide (a < b)) k v m).length = m.length + 1 := by
  induction m with
  | nil => simp [omapPut]
  | cons q m ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp hs
    obtain ⟨g1, g2, g3⟩ := ih h2 (fun p hp => hk p (List.mem_cons_of_mem _ hp))
    have hq : q.1 ≠ k := hk q List.mem_cons_self
    unfold omapPut
    by_cases c : k < q.1
    · rw [if_pos (by simpa using c)]
      refine ⟨List.pairwise_cons.mpr ⟨fun p hp => ?_, hs⟩, fun p => List.mem_cons, rfl⟩
      rcases List.mem_cons.mp hp with rfl | hp
      · exact c
      · exact lt_trans c (h1 p hp)
    · rw [if_neg (by simpa using c), if_pos (by simp; omega)]
      refine ⟨List.pairwise_cons.mpr ⟨fun p hp => ?_, g1⟩, fun p => ?_, by simp [g3]⟩
      · rcases (g2 p).mp hp with rfl | hp
        · show q.1 < k; omega
        · exact h1 p hp
      · rw [List.mem_cons, g2, List.mem_cons]; tauto

theorem get_snoc {α : Type} [Inhabited α] (v : Array α) (x : α) {m i : Nat} (hv : v.size = m) :
    (i < m → (v.push x)[i]! = v[i]!) ∧ (i = m → (v.push x)[i]! = x) := by
  subst hv
  rw [getElemBang_push]
  refine ⟨fun h => if_pos h, fun h => ?_⟩
  rw [if_neg (by omega), if_pos h]

theorem ops_snoc (ops : List (Int × Nat × Nat)) (o : Int × Nat × Nat) (i : Nat) :
    (i < ops.length → (ops ++ [o])[i]! = ops[i]!) ∧ (i = ops.length → (ops ++ [o])[i]! = o) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [getElem!_pos (ops ++ [o]) i (by simp; omega), getElem!_pos ops i h, List.getElem_append_left h]
  · subst h; rw [getElem!_pos (ops ++ [o]) ops.length (by simp)]; simp

theorem valid_push {n : Nat} {ops : List (Int × Nat × Nat)} {st : cp.OfflineDynamicConnectivity} (h : Valid n ops st)
    (k : Int) {u v : Nat} (hu : u < n) (hv : v < n) {a b e : Int} {f : OMap Int Int}
    (ha : a = ((min u v : Nat) : Int)) (hb : b = ((max u v : Nat) : Int))
    (hf : ((a * n + b, e) ∈ st.first_ ∧ f = st.first_) ∨ ((∀ p ∈ st.first_, p.1 ≠ a * n + b) ∧ e = (ops.length : Int) ∧
      f = omapPut (fun a b : Int => decide (a < b)) (a * n + b) e st.first_)) :
    Valid n (ops ++ [(k, u, v)])
      ⟨n, st.kind_.push k, st.a_.push a, st.b_.push b, st.id_.push e, f⟩ := by
  have hl : (ops ++ [(k, u, v)]).length = ops.length + 1 := by simp
  have S : ∀ i, i < ops.length + 1 → i < ops.length ∨ i = ops.length := fun i hi => by omega
  have O := fun i => ops_snoc ops (k, u, v) i
  have K := fun i => get_snoc st.kind_ k (i := i) h.sk
  have A := fun i => get_snoc st.a_ a (i := i) h.sa
  have B := fun i => get_snoc st.b_ b (i := i) h.sb
  have I := fun i => get_snoc st.id_ e (i := i) h.si
  -- the entry of the new call
  have hE : (e = (ops.length : Int) ∧ ∀ j < ops.length, ¬ (st.a_[j]! = a ∧ st.b_[j]! = b)) ∨
      ∃ i < ops.length, st.a_[i]! = a ∧ st.b_[i]! = b ∧ st.id_[i]! = e := by
    rcases hf with ⟨hm, -⟩ | ⟨hm, he, -⟩
    · right
      obtain ⟨i, hi, h1, h2⟩ := h.sound _ hm
      refine ⟨i, hi, ?_⟩
      have h1 : a * n + b = ky n st i := h1
      unfold ky at h1
      have hlt := h.lt i hi
      rw [ha, hb, h.ha i hi, h.hb i hi] at h1
      have := key_inj (by omega) (by omega) h1
      rw [h.ha i hi, h.hb i hi, ha, hb, this.1, this.2]
      exact ⟨rfl, rfl, h2.symm⟩
    · left
      refine ⟨he, fun j hj hc => ?_⟩
      refine hm _ (h.complete j hj) ?_
      show ky n st j = _
      unfold ky; rw [hc.1, hc.2]
  have hky : ∀ i < ops.length, ky n ⟨n, st.kind_.push k, st.a_.push a, st.b_.push b, st.id_.push e, f⟩ i = ky n st i :=
    fun i hi => by unfold ky; simp only [(A i).1 hi, (B i).1 hi]
  have hkl : ky n ⟨n, st.kind_.push k, st.a_.push a, st.b_.push b, st.id_.push e, f⟩ ops.length = a * n + b := by
    unfold ky; simp only [(A _).2 rfl, (B _).2 rfl]
  refine ⟨rfl, by simp [h.sk], by simp [h.sa], by simp [h.sb], by simp [h.si], fun i hi => ?_, fun i hi => ?_,
    fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi j hj => ?_, ?_, ?_, fun p hp => ?_, fun i hi => ?_⟩
  · rw [hl] at hi
    rcases S i hi with c | c
    · rw [(O i).1 c]; exact h.lt i c
    · rw [(O i).2 c]; exact ⟨hu, hv⟩
  · rw [hl] at hi; simp only
    rcases S i hi with c | c
    · rw [(O i).1 c, (K i).1 c]; exact h.hk i c
    · rw [(O i).2 c, (K i).2 c]
  · rw [hl] at hi; simp only
    rcases S i hi with c | c
    · rw [(O i).1 c, (A i).1 c]; exact h.ha i c
    · rw [(O i).2 c, (A i).2 c]; exact ha
  · rw [hl] at hi; simp only
    rcases S i hi with c | c
    · rw [(O i).1 c, (B i).1 c]; exact h.hb i c
    · rw [(O i).2 c, (B i).2 c]; exact hb
  · rw [hl] at hi; simp only
    rcases S i hi with c | c
    · rw [(I i).1 c]; exact h.hi i c
    · rw [(I i).2 c]
      rcases hE with ⟨he, -⟩ | ⟨j, hj, -, -, hje⟩
      · omega
      · have := h.hi j hj; omega
  · rw [hl] at hi; simp only
    rcases S i hi with c | c
    · have h1 := h.hi i c
      have h2 : (st.id_[i]!).toNat < ops.length := by omega
      rw [(I i).1 c, (A i).1 c, (B i).1 c, (A _).1 h2, (B _).1 h2]; exact h.key i c
    · rw [(I i).2 c, (A i).2 c, (B i).2 c]
      rcases hE with ⟨he, -⟩ | ⟨j, hj, hja, hjb, hje⟩
      · have : e.toNat = ops.length := by omega
        rw [(A _).2 this, (B _).2 this]; exact ⟨rfl, rfl⟩
      · have h1 := h.hi j hj
        have h2 : (st.id_[j]!).toNat < ops.length := by omega
        rw [← hje, (A _).1 h2, (B _).1 h2, ← hja, ← hjb]; exact h.key j hj
  · rw [hl] at hi hj; simp only
    have hnew : ∀ j < ops.length, a = st.a_[j]! → b = st.b_[j]! → e = st.id_[j]! := fun j hj e1 e2 => by
      rcases hE with ⟨-, hn⟩ | ⟨i, hi, hia, hib, hie⟩
      · exact absurd ⟨e1.symm, e2.symm⟩ (hn j hj)
      · rw [← hie]; exact h.eq i hi j hj (hia.trans e1) (hib.trans e2)
    rcases S i hi with c | c <;> rcases S j hj with d | d
    · rw [(I i).1 c, (A i).1 c, (B i).1 c, (I j).1 d, (A j).1 d, (B j).1 d]; exact h.eq i c j d
    · rw [(I i).1 c, (A i).1 c, (B i).1 c, (I j).2 d, (A j).2 d, (B j).2 d]
      exact fun e1 e2 => (hnew i c e1.symm e2.symm).symm
    · rw [(I i).2 c, (A i).2 c, (B i).2 c, (I j).1 d, (A j).1 d, (B j).1 d]; exact hnew j d
    · rw [(I i).2 c, (I j).2 d]; exact fun _ _ => rfl
  · rcases hf with ⟨-, rfl⟩ | ⟨hm, -, rfl⟩
    · exact h.sorted
    · exact (put_spec h.sorted hm).1
  · rw [hl]
    have := h.len
    rcases hf with ⟨-, rfl⟩ | ⟨hm, -, rfl⟩
    · simp only; omega
    · simp only [(put_spec h.sorted hm).2.2]; omega
  · rw [hl]
    have hp : p = (a * n + b, e) ∨ p ∈ st.first_ := by
      rcases hf with ⟨-, rfl⟩ | ⟨hm, -, rfl⟩
      · exact Or.inr hp
      · exact ((put_spec h.sorted hm).2.1 p).mp hp
    rcases hp with rfl | hp
    · refine ⟨ops.length, by omega, hkl.symm, ?_⟩
      simp only [(I _).2 rfl]
    · obtain ⟨i, hi, h1, h2⟩ := h.sound p hp
      refine ⟨i, by omega, by rw [hky i hi]; exact h1, ?_⟩
      simp only [(I _).1 hi]; exact h2
  · rw [hl] at hi
    rcases S i hi with c | c
    · rw [hky i c]
      simp only [(I i).1 c]
      have := h.complete i c
      rcases hf with ⟨-, rfl⟩ | ⟨hm, -, rfl⟩
      · exact this
      · exact ((put_spec h.sorted hm).2.1 _).mpr (Or.inr this)
    · subst c
      rw [hkl]
      simp only [(I _).2 rfl]
      rcases hf with ⟨hm, rfl⟩ | ⟨hm, -, rfl⟩
      · exact hm
      · exact ((put_spec h.sorted hm).2.1 _).mpr (Or.inl rfl)

theorem found_iff {m : List (Int × Int)} (hs : m.Pairwise (fun p q => p.1 < q.1)) {k it : Int}
    (hit : it = ((m.findIdx (fun p => !(decide (p.1 < k))) : Nat) : Int)) :
    ((!(decide (it = omapEnd m)) && decide (omapFirst m it = k)) = true → (k, omapSecond m it) ∈ m) ∧
    (¬ (!(decide (it = omapEnd m)) && decide (omapFirst m it = k)) = true → ∀ p ∈ m, p.1 ≠ k) := by
  have hL := lower_found hs k
  subst hit
  have hle : m.findIdx (fun p => !(decide (p.1 < k))) ≤ m.length := List.findIdx_le_length
  generalize m.findIdx (fun p => !(decide (p.1 < k))) = j at *
  constructor
  · intro h
    rw [Bool.and_eq_true] at h
    have h1 : ¬ ((j : Int) = omapEnd m) := by have := h.1; simpa using this
    have h2 : (m[j]!).1 = k := of_decide_eq_true h.2
    have h3 : ((j : Nat) : Int) ≠ (m.length : Int) := h1
    have := hL.1 (by omega) h2
    rw [← h2]; exact this
  · intro h p hp hc
    obtain ⟨h1, h2⟩ := hL.2 ⟨p, hp, hc⟩
    apply h
    rw [Bool.and_eq_true]
    refine ⟨?_, decide_eq_true h2⟩
    have h3 : ¬ ((j : Int) = omapEnd m) := by show ¬ ((j : Int) = (m.length : Int)); omega
    simpa using h3

theorem push_spec (n : Nat) (ops : List (Int × Nat × Nat)) (st : cp.OfflineDynamicConnectivity) (hV : Valid n ops st)
    (k u v : Int) (hu0 : 0 ≤ u) (hu : u < n) (hv0 : 0 ≤ v) (hv : v < n) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.OfflineDynamicConnectivity.push st k u v
    ⦃⇓ r c => ⌜Valid n (ops ++ [(k, u.toNat, v.toNat)]) r ∧ c ≤ t0 + 7 + 2 * Nat.log2 (ops.length + 1)⌝⦄ := by
  have hlog : Nat.log2 (st.first_.length + 1) ≤ Nat.log2 (ops.length + 1) := Proofs.Cpp.FenwickTree.log2_mono1 _ _ (by have := hV.len; omega)
  mvcgen [cp.OfflineDynamicConnectivity.push, omapLower, omapSet]
  case vc1.isTrue.isTrue =>
    rename_i s0 h0 n_ kind_ a_ b_ id_ first_ jp huv key e jp2 hc e2 k2 a2 b2 i2
    have huv := of_decide_eq_true huv
    refine ⟨?_, by simp only [first_, omapLookupCost]; omega⟩
    have := valid_push hV k (u := u.toNat) (v := v.toNat) (by omega) (by omega) (a := v) (b := u) (e := e2) (f := st.first_)
      (by omega) (by omega) (Or.inl ⟨by rw [← hV.nn]; exact (found_iff hV.sorted rfl).1 hc, rfl⟩)
    rw [← hV.nn] at this
    exact this
  case vc2.isTrue.isFalse =>
    rename_i s0 h0 n_ kind_ a_ b_ id_ first_ jp huv key e jp2 hc k2 a2 b2 i2
    have huv := of_decide_eq_true huv
    refine ⟨?_, by simp only [first_, omapLookupCost]; omega⟩
    have := valid_push hV k (u := u.toNat) (v := v.toNat) (by omega) (by omega) (a := v) (b := u) (e := (ops.length : Int))
      (f := omapPut (fun a b : Int => decide (a < b)) (v * (n : Int) + u) (ops.length : Int) st.first_)
      (by omega) (by omega) (Or.inr ⟨by rw [← hV.nn]; exact (found_iff hV.sorted rfl).2 hc, rfl, rfl⟩)
    rw [← hV.nn] at this
    have he : (ops.length : Int) = size st.kind_ := by simp only [size, hV.sk]
    rw [he] at this
    exact this
  case vc3.isFalse.isTrue =>
    rename_i s0 h0 n_ kind_ a_ b_ id_ first_ jp huv key e jp2 hc e2 k2 a2 b2 i2
    have huv : ¬ u > v := fun h => huv (decide_eq_true h)
    refine ⟨?_, by simp only [first_, omapLookupCost]; omega⟩
    have := valid_push hV k (u := u.toNat) (v := v.toNat) (by omega) (by omega) (a := u) (b := v) (e := e2) (f := st.first_)
      (by omega) (by omega) (Or.inl ⟨by rw [← hV.nn]; exact (found_iff hV.sorted rfl).1 hc, rfl⟩)
    rw [← hV.nn] at this
    exact this
  case vc4.isFalse.isFalse =>
    rename_i s0 h0 n_ kind_ a_ b_ id_ first_ jp huv key e jp2 hc k2 a2 b2 i2
    have huv : ¬ u > v := fun h => huv (decide_eq_true h)
    refine ⟨?_, by simp only [first_, omapLookupCost]; omega⟩
    have := valid_push hV k (u := u.toNat) (v := v.toNat) (by omega) (by omega) (a := u) (b := v) (e := (ops.length : Int))
      (f := omapPut (fun a b : Int => decide (a < b)) (u * (n : Int) + v) (ops.length : Int) st.first_)
      (by omega) (by omega) (Or.inr ⟨by rw [← hV.nn]; exact (found_iff hV.sorted rfl).2 hc, rfl, rfl⟩)
    rw [← hV.nn] at this
    have he : (ops.length : Int) = size st.kind_ := by simp only [size, hV.sk]
    rw [he] at this
    exact this


theorem push_pre (n : Nat) (ops : List (Int × Nat × Nat)) (st : cp.OfflineDynamicConnectivity) (k u v : Int) (t0 : Nat) :
    ⦃fun c => ⌜c = t0 ∧ (Valid n ops st ∧ 0 ≤ u ∧ u < n ∧ 0 ≤ v ∧ v < n)⌝⦄ cp.OfflineDynamicConnectivity.push st k u v
    ⦃⇓ r c => ⌜Valid n (ops ++ [(k, u.toNat, v.toNat)]) r ∧ c ≤ t0 + 7 + 2 * Nat.log2 (ops.length + 1)⌝⦄ :=
  Proofs.Cpp.WeightedUnionFind.triple_pre (fun h => push_spec n ops st h.1 k u v h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 t0)

theorem init_spec (n : Nat) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.OfflineDynamicConnectivity.init n ⦃⇓ r c => ⌜Valid n [] r ∧ c = t0 + 1⌝⦄ := by
  mvcgen [cp.OfflineDynamicConnectivity.init]
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, List.Pairwise.nil, le_refl _, fun p hp => absurd hp List.not_mem_nil, ?_⟩, by omega⟩ <;>
    intro i hi <;> simp at hi

theorem add_spec (n : Nat) (ops : List (Int × Nat × Nat)) (st : cp.OfflineDynamicConnectivity) (hV : Valid n ops st)
    (u v : Int) (hu0 : 0 ≤ u) (hu : u < n) (hv0 : 0 ≤ v) (hv : v < n) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.OfflineDynamicConnectivity.add st u v
    ⦃⇓ r c => ⌜Valid n (ops ++ [(0, u.toNat, v.toNat)]) r ∧ c ≤ t0 + 8 + 2 * Nat.log2 (ops.length + 1)⌝⦄ := by
  have hP := push_pre n ops
  mvcgen [cp.OfflineDynamicConnectivity.add, hP]
  case vc2.post.success =>
    rename_i r n_ kind_ a_ b_ id_ first_ s h
    exact ⟨h.1, by omega⟩

theorem erase_spec (n : Nat) (ops : List (Int × Nat × Nat)) (st : cp.OfflineDynamicConnectivity) (hV : Valid n ops st)
    (u v : Int) (hu0 : 0 ≤ u) (hu : u < n) (hv0 : 0 ≤ v) (hv : v < n) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.OfflineDynamicConnectivity.erase st u v
    ⦃⇓ r c => ⌜Valid n (ops ++ [(1, u.toNat, v.toNat)]) r ∧ c ≤ t0 + 8 + 2 * Nat.log2 (ops.length + 1)⌝⦄ := by
  have hP := push_pre n ops
  mvcgen [cp.OfflineDynamicConnectivity.erase, hP]
  case vc2.post.success =>
    rename_i r n_ kind_ a_ b_ id_ first_ s h
    exact ⟨h.1, by omega⟩

theorem same_spec (n : Nat) (ops : List (Int × Nat × Nat)) (st : cp.OfflineDynamicConnectivity) (hV : Valid n ops st)
    (u v : Int) (hu0 : 0 ≤ u) (hu : u < n) (hv0 : 0 ≤ v) (hv : v < n) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.OfflineDynamicConnectivity.same st u v
    ⦃⇓ r c => ⌜Valid n (ops ++ [(2, u.toNat, v.toNat)]) r ∧ c ≤ t0 + 8 + 2 * Nat.log2 (ops.length + 1)⌝⦄ := by
  have hP := push_pre n ops
  mvcgen [cp.OfflineDynamicConnectivity.same, hP]
  case vc2.post.success =>
    rename_i r n_ kind_ a_ b_ id_ first_ s h
    exact ⟨h.1, by omega⟩

/-! ## The lifetimes -/

/-- The weights and the first calls. -/
abbrev W (ops : List (Int × Nat × Nat)) : Nat → Int := fun j => wt ops[j]!.1
abbrev Id (st : cp.OfflineDynamicConnectivity) : Nat → Nat := fun j => (st.id_[j]!).toNat

/-- The nodes contain calls only. -/
def Mem (seg : Array (Array Int)) (q : Nat) : Prop := ∀ v : Nat, ∀ z : Int, z ∈ seg[v]! → 0 ≤ z ∧ z < q

/-- The result of `cover_interval`. -/
def Cover (seg seg' : Array (Array Int)) (H : Nat) (l r e : Int) : Prop :=
  seg'.size = 2 ^ (H + 1) ∧
    (∀ z τ, τ < 2 ^ H → (cov seg' H z τ ↔ cov seg H z τ ∨ (z = e ∧ l ≤ (τ : Int) ∧ (τ : Int) < r))) ∧
    (∀ v : Nat, ∀ z : Int, z ∈ seg'[v]! → z ∈ seg[v]! ∨ z = e) ∧ tot seg' H ≤ tot seg H + 2 * (H + 1)

/-- The first loop of `lifetimes`. -/
def L1 (ops : List (Int × Nat × Nat)) (st : cp.OfflineDynamicConnectivity) (H c0 : Nat) (seg : Array (Array Int))
    (count since : Array Int) (t : Int) (c : Nat) : Prop :=
  ∃ T : Nat, t = T ∧ T ≤ ops.length ∧ seg.size = 2 ^ (H + 1) ∧ count.size = ops.length ∧ since.size = ops.length ∧
    LI (W ops) (Id st) ops.length T (fun e τ => cov seg H (e : Int) τ) (fun e => count[e]!) (fun e => since[e]!) ∧
    Mem seg ops.length ∧ tot seg H ≤ T * (2 * (H + 1)) ∧ c ≤ c0 + T * (3 * H + 6)

section
variable {n : Nat} {ops : List (Int × Nat × Nat)} {st : cp.OfflineDynamicConnectivity} {H c0 c c' : Nat}
  {seg seg' : Array (Array Int)} {count since since' : Array Int} {t : Int}

theorem w_cases (k : Int) : wt k = 0 ∨ wt k = 1 ∨ wt k = -1 := by
  unfold wt; split
  · exact Or.inr (Or.inl rfl)
  · split
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl rfl

theorem l1_add (hV : Valid n ops st) (h : L1 ops st H c0 seg count since t c) (ht : t < ops.length)
    (hk : get st.kind_ t = 0) (hc : c' ≤ c + 1)
    (hs : since' = if get count (get st.id_ t) = 0 then set since (get st.id_ t) t else since) :
    L1 ops st H c0 seg (set count (get st.id_ t) (get count (get st.id_ t) + 1)) since' (t + 1) c' := by
  obtain ⟨T, rfl, -, h1, h2, h3, h4, h5, h6, h7⟩ := h
  have hT : T < ops.length := by omega
  have hid := hV.hi T hT
  have hE : (get st.id_ (T : Int)).toNat = Id st T := rfl
  have hEl : Id st T < ops.length := by show (st.id_[T]!).toNat < _; omega
  have hw : W ops T = 1 := by
    have : get st.kind_ (T : Int) = ops[T]!.1 := hV.hk T hT
    rw [this] at hk; show wt _ = 1; rw [hk]; rfl
  have e1 : (T + 1) * (2 * (H + 1)) = T * (2 * (H + 1)) + 2 * (H + 1) := by ring
  have e2 : (T + 1) * (3 * H + 6) = T * (3 * H + 6) + (3 * H + 6) := by ring
  refine ⟨T + 1, by push_cast; rfl, hT, h1, by simp [h2], by rw [hs]; split <;> simp [h3],
    li_step h4 hT (fun e he => ?_) (fun e he => ?_) (w_cases _) (fun e he τ hτ => ?_), h5, by omega, by omega⟩
  · rw [getElemBang_set _ _ _ _ (by rw [hE]; omega), hE, hw, get_eq, hE]
    split
    · rename_i c; rw [c]
    · rfl
  · rw [hs, get_eq count, hE, hw]
    by_cases c1 : count[Id st T]! = 0
    · rw [if_pos c1, getElemBang_set _ _ _ _ (by rw [hE]; omega), hE]
      by_cases c2 : e = Id st T
      · rw [if_pos c2, if_pos ⟨c2, rfl, by rw [c2]; exact c1⟩]
      · rw [if_neg c2, if_neg (fun h => c2 h.1)]
    · rw [if_neg c1, if_neg (fun h => c1 (by rw [← h.1]; exact h.2.2))]
  · rw [hw]
    constructor
    · exact Or.inl
    · rintro (h | h)
      · exact h
      · have := h.2.1; omega

theorem l1_erase (hV : Valid n ops st) (hq : ops.length ≤ 2 ^ H) (h : L1 ops st H c0 seg count since t c)
    (ht : t < ops.length) (hk0 : ¬ get st.kind_ t = 0) (hk : get st.kind_ t = 1) (hc : c' ≤ c + 3 * H + 6)
    (hs : (get (set count (get st.id_ t) (get count (get st.id_ t) - 1)) (get st.id_ t) = 0 ∧
        Cover seg seg' H (get since (get st.id_ t)) t (get st.id_ t)) ∨
      (¬ get (set count (get st.id_ t) (get count (get st.id_ t) - 1)) (get st.id_ t) = 0 ∧ seg' = seg)) :
    L1 ops st H c0 seg' (set count (get st.id_ t) (get count (get st.id_ t) - 1)) since (t + 1) c' := by
  obtain ⟨T, rfl, -, h1, h2, h3, h4, h5, h6, h7⟩ := h
  have hT : T < ops.length := by omega
  have hid := hV.hi T hT
  have hE : (get st.id_ (T : Int)).toNat = Id st T := rfl
  have hEl : Id st T < ops.length := by show (st.id_[T]!).toNat < _; omega
  have hEi : get st.id_ (T : Int) = ((Id st T : Nat) : Int) := by
    show st.id_[T]! = (((st.id_[T]!).toNat : Nat) : Int); omega
  have hw : W ops T = -1 := by
    have : get st.kind_ (T : Int) = ops[T]!.1 := hV.hk T hT
    rw [this] at hk; show wt _ = -1; rw [hk]; rfl
  have e1 : (T + 1) * (2 * (H + 1)) = T * (2 * (H + 1)) + 2 * (H + 1) := by ring
  have e2 : (T + 1) * (3 * H + 6) = T * (3 * H + 6) + (3 * H + 6) := by ring
  have hset : ∀ e, (set count (get st.id_ (T : Int)) (get count (get st.id_ (T : Int)) - 1))[e]! =
      if e = Id st T then count[Id st T]! - 1 else count[e]! := fun e => by
    rw [getElemBang_set _ _ _ _ (by rw [hE]; omega), hE, get_eq, hE]
  rw [get_eq (set count _ _), hE, hset, if_pos rfl, get_eq since, hE] at hs
  have hs' : seg'.size = 2 ^ (H + 1) ∧ Mem seg' ops.length ∧ tot seg' H ≤ tot seg H + 2 * (H + 1) ∧
      ∀ e < ops.length, ∀ τ < ops.length, (cov seg' H (e : Int) τ ↔ cov seg H (e : Int) τ ∨
        (e = Id st T ∧ W ops T = -1 ∧ count[e]! = 1 ∧ since[e]! ≤ (τ : Int) ∧ τ < T)) := by
    rcases hs with ⟨c1, g1, g2, g3, g4⟩ | ⟨c1, rfl⟩
    · refine ⟨g1, fun v z hz => ?_, g4, fun e he τ hτ => ?_⟩
      · rcases g3 v z hz with hz | hz
        · exact h5 v z hz
        · rw [hz, hEi]; omega
      · rw [g2 e τ (by omega), hEi]
        by_cases c2 : e = Id st T
        · have hc1 : count[e]! = 1 := by rw [c2]; omega
          rw [hw, hc1, c2]
          simp only [true_and, Int.ofNat_lt]
        · have : ¬ ((e : Int) = ((Id st T : Nat) : Int)) := by omega
          simp only [c2, this, false_and]
    · refine ⟨h1, h5, by omega, fun e he τ hτ => ?_⟩
      constructor
      · exact Or.inl
      · rintro (h | h)
        · exact h
        · exact absurd (show count[Id st T]! - 1 = 0 by rw [← h.1, h.2.2.1]; rfl) c1
  refine ⟨T + 1, by push_cast; rfl, hT, hs'.1, by simp [h2], h3,
    li_step h4 hT (fun e he => ?_) (fun e he => ?_) (w_cases _) hs'.2.2.2, hs'.2.1, by have := hs'.2.2.1; omega, by omega⟩
  · rw [hset, hw]
    split
    · rename_i c; rw [c]; rfl
    · rfl
  · rw [if_neg]; intro h; have := h.2.1; omega

theorem l1_none (hV : Valid n ops st) (h : L1 ops st H c0 seg count since t c) (ht : t < ops.length)
    (hk0 : ¬ get st.kind_ t = 0) (hk : ¬ get st.kind_ t = 1) (hc : c' ≤ c + 1) :
    L1 ops st H c0 seg count since (t + 1) c' := by
  obtain ⟨T, rfl, -, h1, h2, h3, h4, h5, h6, h7⟩ := h
  have hT : T < ops.length := by omega
  have hw : W ops T = 0 := by
    have : get st.kind_ (T : Int) = ops[T]!.1 := hV.hk T hT
    rw [this] at hk hk0; show wt _ = 0; unfold wt; rw [if_neg hk0, if_neg hk]
  have e1 : (T + 1) * (2 * (H + 1)) = T * (2 * (H + 1)) + 2 * (H + 1) := by ring
  have e2 : (T + 1) * (3 * H + 6) = T * (3 * H + 6) + (3 * H + 6) := by ring
  refine ⟨T + 1, by push_cast; rfl, hT, h1, h2, h3,
    li_step h4 hT (fun e he => ?_) (fun e he => ?_) (w_cases _) (fun e he τ hτ => ?_), h5, by omega, by omega⟩
  · rw [hw]; split
    · rw [add_zero]
    · rfl
  · rw [if_neg]; intro h; have := h.2.1; omega
  · constructor
    · exact Or.inl
    · rintro (h | h)
      · exact h
      · have := h.2.1; omega

/-- The second loop of `lifetimes`. -/
def L2 (ops : List (Int × Nat × Nat)) (st : cp.OfflineDynamicConnectivity) (H c0 : Nat) (count since : Array Int)
    (seg : Array (Array Int)) (t : Int) (c : Nat) : Prop :=
  ∃ T : Nat, t = T ∧ T ≤ ops.length ∧ seg.size = 2 ^ (H + 1) ∧ (∀ e < ops.length, 0 ≤ since[e]!) ∧
    (∀ e < ops.length, ∀ τ < ops.length, (cov seg H (e : Int) τ ∨ (T ≤ e ∧ 0 < count[e]! ∧ since[e]! ≤ (τ : Int))) ↔
      0 < cntN (W ops) (Id st) (τ + 1) e) ∧
    Mem seg ops.length ∧ tot seg H ≤ (ops.length + T) * (2 * (H + 1)) ∧ c ≤ c0 + (ops.length + T) * (3 * H + 6)

theorem l2_step (hq : ops.length ≤ 2 ^ H) (h : L2 ops st H c0 count since seg t c) (ht : t < ops.length)
    (hc : c' ≤ c + 3 * H + 6)
    (hs : (get count t > 0 ∧ Cover seg seg' H (get since t) ops.length t) ∨ (¬ get count t > 0 ∧ seg' = seg)) :
    L2 ops st H c0 count since seg' (t + 1) c' := by
  obtain ⟨T, rfl, -, h1, h2, h3, h4, h5, h6⟩ := h
  have hT : T < ops.length := by omega
  have e1 : (ops.length + (T + 1)) * (2 * (H + 1)) = (ops.length + T) * (2 * (H + 1)) + 2 * (H + 1) := by ring
  have e2 : (ops.length + (T + 1)) * (3 * H + 6) = (ops.length + T) * (3 * H + 6) + (3 * H + 6) := by ring
  rw [get_eq count, get_eq since, Int.toNat_natCast] at hs
  rcases hs with ⟨c1, g1, g2, g3, g4⟩ | ⟨c1, rfl⟩
  · refine ⟨T + 1, by push_cast; rfl, hT, g1, h2, fun e he τ hτ => ?_, fun v z hz => ?_, by omega, by omega⟩
    · rw [← h3 e he τ hτ, g2 e τ (by omega)]
      by_cases c2 : e = T
      · subst c2
        have a1 : ((τ : Int) < (ops.length : Int)) := by omega
        simp only [a1, and_true, true_and, le_refl]
        have a2 : ¬ (e + 1 ≤ e) := by omega
        simp only [a2, false_and, or_false, c1, gt_iff_lt, true_and]
      · have a1 : ¬ ((e : Int) = (T : Int)) := by omega
        have a2 : T + 1 ≤ e ↔ T ≤ e := by omega
        simp only [a1, a2, false_and, or_false]
    · rcases g3 v z hz with hz | hz
      · exact h4 v z hz
      · rw [hz]; omega
  · refine ⟨T + 1, by push_cast; rfl, hT, h1, h2, fun e he τ hτ => ?_, h4, by omega, by omega⟩
    rw [← h3 e he τ hτ]
    by_cases c2 : e = T
    · subst c2
      have a2 : ¬ (e + 1 ≤ e) := by omega
      have a3 : ¬ 0 < count[e]! := c1
      simp only [a2, a3, false_and, and_false]
    · have a2 : T + 1 ≤ e ↔ T ≤ e := by omega
      simp only [a2]

theorem l1_init (hcs : (replicate (ops.length : Int) (0 : Int)).size = ops.length)
    (hs : seg = replicate ((2 ^ (H + 1) : Nat) : Int) ([] : List Int).toArray) :
    L1 ops st H c0 seg (replicate (ops.length : Int) 0) (replicate (ops.length : Int) 0) 0 c0 := by
  have hz : ∀ v : Nat, seg[v]! = ([] : List Int).toArray := fun v => by
    subst hs
    by_cases c : v < 2 ^ (H + 1)
    · rw [getElem!_pos _ _ (by simp only [replicate, Array.size_replicate, Int.toNat_natCast]; exact c)]
      simp only [replicate, Array.getElem_replicate]
    · rw [getElem!_neg _ _ (by simp only [replicate, Array.size_replicate, Int.toNat_natCast]; exact c)]; rfl
  have h0 : ∀ e < ops.length, (replicate (ops.length : Int) (0 : Int))[e]! = 0 := fun e he => by simp [replicate, he]
  have hc : ∀ e τ, ¬ cov seg H e τ := fun e τ h => by
    obtain ⟨j, -, h⟩ := h; rw [hz] at h; simp at h
  refine ⟨0, rfl, Nat.zero_le _, by rw [hs]; simp only [replicate, Array.size_replicate, Int.toNat_natCast], hcs, hcs,
    ⟨fun e he => ?_, fun e he => ?_, fun e he τ hτ => absurd hτ (by omega), fun e he τ _ _ => hc e τ⟩, fun v z h => ?_, ?_, by omega⟩
  · simp only [h0 e he]; unfold cntN; simp
  · simp only [h0 e he]; omega
  · rw [hz] at h; simp at h
  · unfold tot; simp [hz]

end

theorem lifetimes_spec (n : Nat) (ops : List (Int × Nat × Nat)) (st : cp.OfflineDynamicConnectivity) (hV : Valid n ops st)
    (H : Nat) (hH : H ≤ 40) (hq : ops.length ≤ 2 ^ H) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.OfflineDynamicConnectivity.lifetimes st ((2 ^ H : Nat) : Int)
    ⦃⇓ seg c => ⌜seg.size = 2 ^ (H + 1) ∧ Mem seg ops.length ∧ tot seg H ≤ ops.length * (4 * (H + 1)) ∧
      (∀ e < ops.length, ∀ τ < ops.length, (cov seg H (e : Int) τ ↔ 0 < cntN (W ops) (Id st) (τ + 1) e)) ∧
      c ≤ t0 + 3 + 4 * 2 ^ H + ops.length * (6 * H + 14)⌝⦄ := by
  have hp : (2 : Nat) ^ (H + 1) = 2 * 2 ^ H := by rw [pow_succ]; ring
  have hcov := fun seg l r e => cover_spec seg l r e H hH
  have hqs : size st.kind_ = (ops.length : Int) := by simp only [size, hV.sk]
  have hfu : ops.length < fuel := by
    have : 2 ^ H ≤ 2 ^ 40 := Nat.pow_le_pow_right (by omega) hH
    unfold fuel; omega
  have hqi : (ops.length : Int) ≤ 2 ^ H := by exact_mod_cast hq
  mvcgen [cp.OfflineDynamicConnectivity.lifetimes, hcov]
  case vc1.inv =>
    exact ⟨fun b c => ⌜L1 ops st H (t0 + 1 + 2 * 2 ^ H + 2 * ops.length) b.1 b.2.1 b.2.2.1 b.2.2.2 c⌝,
      fun b c => ⌜L1 ops st H (t0 + 1 + 2 * 2 ^ H + 2 * ops.length) b.1 b.2.1 b.2.2.1 ops.length (c - 1) ∧ 0 < c⌝,
      fun b => (ops.length - b.2.2.2).toNat⟩
  case vc10.inv =>
    rename_i s0 h0 kind_ id_ q t1 seg0 count0 since0 r seg1 z1 count z2 since s hd
    exact ⟨fun b c => ⌜L2 ops st H ((t0 + 1 + 2 * 2 ^ H + 2 * ops.length) + 1) count since b.1 b.2 c⌝,
      fun b c => ⌜L2 ops st H ((t0 + 1 + 2 * 2 ^ H + 2 * ops.length) + 1) count since b.1 ops.length (c - 1) ∧ 0 < c⌝,
      fun b => (ops.length - b.2).toNat⟩
  case vc2.step.isTrue =>
    rename_i s0 h0 kind_ id_ q t1 seg0 count0 since0 b seg z1 count z2 since t s hI hlt
    have hlt' : ¬ (t < size st.kind_) := by simpa using hlt
    rw [hqs] at hlt'
    have hI : L1 ops st H (t0 + 1 + 2 * 2 ^ H + 2 * ops.length) seg count since t s := hI
    have ht : t = ops.length := by obtain ⟨T, hT, hT2, -⟩ := hI; omega
    rw [ht] at hI
    exact ⟨hI, by omega⟩
  case vc3.step.isFalse.isTrue.isTrue =>
    rename_i s0 h0 kind_ id_ q t1 seg0 count0 since0 b seg z1 count z2 since t s hI hlt e jp hk jp2 hce since2 count2 t2
    have hlt' : ¬ ¬ (t < size st.kind_) := fun h => hlt (by simpa using h)
    rw [hqs] at hlt'
    have hI : L1 ops st H (t0 + 1 + 2 * 2 ^ H + 2 * ops.length) seg count since t s := hI
    refine ⟨l1_add hV hI (by omega) (of_decide_eq_true hk) (le_refl _) ?_, by simp only [t2, t, z1, z2] at *; omega⟩
    rw [if_pos (of_decide_eq_true hce)]
  case vc4.step.isFalse.isTrue.isFalse =>
    rename_i s0 h0 kind_ id_ q t1 seg0 count0 since0 b seg z1 count z2 since t s hI hlt e jp hk jp2 hce count2 t2
    have hlt' : ¬ ¬ (t < size st.kind_) := fun h => hlt (by simpa using h)
    rw [hqs] at hlt'
    have hI : L1 ops st H (t0 + 1 + 2 * 2 ^ H + 2 * ops.length) seg count since t s := hI
    refine ⟨l1_add hV hI (by omega) (of_decide_eq_true hk) (le_refl _) ?_, by simp only [t2, t, z1, z2] at *; omega⟩
    rw [if_neg (fun h => hce (decide_eq_true h))]
  case vc5.step.isFalse.isFalse.isTrue.isTrue.pre =>
    rename_i s0 h0 kind_ id_ q t1 seg0 count0 since0 b seg z1 count z2 since t s hI hlt e jp hk0 hk count2 hce
    have hlt' : ¬ ¬ (t < size st.kind_) := fun h => hlt (by simpa using h)
    rw [hqs] at hlt'
    have hI : L1 ops st H (t0 + 1 + 2 * 2 ^ H + 2 * ops.length) seg count since t s := hI
    obtain ⟨T, hT, -, g1, -, -, g4, -⟩ := hI
    have hid := hV.hi T (by omega)
    refine ⟨trivial, g1, ?_, by omega, by omega⟩
    have := (g4.2.1 (Id st T) (by show (st.id_[T]!).toNat < _; omega)).1
    show 0 ≤ get since (get st.id_ t)
    rw [hT]; exact this
  case vc6.step.isFalse.isFalse.isTrue.isTrue.post.success =>
    rename_i s0 h0 kind_ id_ q t1 seg0 count0 since0 b seg z1 count z2 since t s hI hlt e jp hk0 hk count2 hce r t2 s2 hr
    have hlt' : ¬ ¬ (t < size st.kind_) := fun h => hlt (by simpa using h)
    rw [hqs] at hlt'
    have hI : L1 ops st H (t0 + 1 + 2 * 2 ^ H + 2 * ops.length) seg count since t s := hI
    obtain ⟨g1, g2, g3, g4, g5⟩ := hr
    refine ⟨l1_erase hV hq hI (by omega) (fun h => hk0 (decide_eq_true h)) (of_decide_eq_true hk) (by omega)
      (Or.inl ⟨of_decide_eq_true hce, g1, g2, g3, g4⟩), by simp only [t2, t, z1, z2] at *; omega⟩
  case vc7.step.isFalse.isFalse.isTrue.isFalse =>
    rename_i s0 h0 kind_ id_ q t1 seg0 count0 since0 b seg z1 count z2 since t s hI hlt e jp hk0 hk count2 hce t2
    have hlt' : ¬ ¬ (t < size st.kind_) := fun h => hlt (by simpa using h)
    rw [hqs] at hlt'
    have hI : L1 ops st H (t0 + 1 + 2 * 2 ^ H + 2 * ops.length) seg count since t s := hI
    refine ⟨l1_erase hV hq hI (by omega) (fun h => hk0 (decide_eq_true h)) (of_decide_eq_true hk) (by omega)
      (Or.inr ⟨fun h => hce (decide_eq_true h), rfl⟩), by simp only [t2, t, z1, z2] at *; omega⟩
  case vc8.step.isFalse.isFalse.isFalse =>
    rename_i s0 h0 kind_ id_ q t1 seg0 count0 since0 b seg z1 count z2 since t s hI hlt e jp hk0 hk t2
    have hlt' : ¬ ¬ (t < size st.kind_) := fun h => hlt (by simpa using h)
    rw [hqs] at hlt'
    have hI : L1 ops st H (t0 + 1 + 2 * 2 ^ H + 2 * ops.length) seg count since t s := hI
    refine ⟨l1_none hV hI (by omega) (fun h => hk0 (decide_eq_true h)) (fun h => hk (decide_eq_true h)) (le_refl _), by simp only [t2, t, z1, z2] at *; omega⟩
  case vc9.pre =>
    rename_i s0 h0 kind_ id_ q t1 seg0 count0 since0
    have ht1 : t1 = ((2 ^ (H + 1) : Nat) : Int) := by rw [hp]; rfl
    have hc : s0 + 1 + t1.toNat + q.toNat + q.toNat = (t0 + 1 + 2 * 2 ^ H + 2 * ops.length) := by
      have hq2 : q = (ops.length : Int) := hqs
      rw [ht1, hq2, Int.toNat_natCast, Int.toNat_natCast]; omega
    rw [hc]
    refine ⟨?_, by show ((ops.length : Int) - 0).toNat < fuel; omega⟩
    have hq2 : q = (ops.length : Int) := hqs
    have hcn : count0 = replicate (ops.length : Int) 0 := by show replicate q 0 = _; rw [hq2]
    have hsn : since0 = replicate (ops.length : Int) 0 := by show replicate q 0 = _; rw [hq2]
    rw [hcn, hsn]
    exact l1_init (by simp [replicate]) (by rw [← ht1])
  case vc11.step.isTrue =>
    rename_i s0 h0 kind_ id_ q t1 seg0 count0 since0 r seg1 z1 count z2 since s1 hd b seg t s hI hlt
    have hlt' : ¬ (t < size st.kind_) := by simpa using hlt
    rw [hqs] at hlt'
    have hI : L2 ops st H ((t0 + 1 + 2 * 2 ^ H + 2 * ops.length) + 1) count since seg t s := hI
    have ht : t = ops.length := by obtain ⟨T, hT, hT2, -⟩ := hI; omega
    rw [ht] at hI
    exact ⟨hI, by omega⟩
  case vc12.step.isFalse.isTrue.pre =>
    rename_i s0 h0 kind_ id_ q t1 seg0 count0 since0 r seg1 z1 count z2 since s1 hd b seg t s hI hlt jp hc
    have hlt' : ¬ ¬ (t < size st.kind_) := fun h => hlt (by simpa using h)
    rw [hqs] at hlt'
    have hI : L2 ops st H ((t0 + 1 + 2 * 2 ^ H + 2 * ops.length) + 1) count since seg t s := hI
    obtain ⟨T, hT, -, g1, g2, -⟩ := hI
    have hq2 : q = (ops.length : Int) := hqs
    refine ⟨trivial, g1, ?_, by omega, by omega⟩
    show 0 ≤ since[t.toNat]!
    exact g2 _ (by omega)
  case vc13.step.isFalse.isTrue.post.success =>
    rename_i s0 h0 kind_ id_ q t1 seg0 count0 since0 r seg1 z1 count z2 since s1 hd b seg t s hI hlt jp hc r2 t2 s2 hr
    have hlt' : ¬ ¬ (t < size st.kind_) := fun h => hlt (by simpa using h)
    rw [hqs] at hlt'
    have hI : L2 ops st H ((t0 + 1 + 2 * 2 ^ H + 2 * ops.length) + 1) count since seg t s := hI
    have hq2 : q = (ops.length : Int) := hqs
    rw [hq2] at hr
    obtain ⟨g1, g2, g3, g4, g5⟩ := hr
    exact ⟨l2_step hq hI (by omega) (by omega) (Or.inl ⟨of_decide_eq_true hc, g1, g2, g3, g4⟩), by simp only [t2, t, z1, z2] at *; omega⟩
  case vc14.step.isFalse.isFalse =>
    rename_i s0 h0 kind_ id_ q t1 seg0 count0 since0 r seg1 z1 count z2 since s1 hd b seg t s hI hlt jp hc t2
    have hlt' : ¬ ¬ (t < size st.kind_) := fun h => hlt (by simpa using h)
    rw [hqs] at hlt'
    have hI : L2 ops st H ((t0 + 1 + 2 * 2 ^ H + 2 * ops.length) + 1) count since seg t s := hI
    exact ⟨l2_step hq hI (by omega) (by omega) (Or.inr ⟨fun h => hc (decide_eq_true h), rfl⟩), by simp only [t2, t, z1, z2] at *; omega⟩
  case vc15.post.success.pre =>
    rename_i s0 h0 kind_ id_ q t1 seg0 count0 since0 r seg1 z1 count z2 since s hd
    obtain ⟨hd, hs⟩ := hd
    refine ⟨?_, by show ((ops.length : Int) - 0).toNat < fuel; omega⟩
    obtain ⟨T, hT, -, g1, g2, g3, g4, g5, g6, g7⟩ := hd
    have hT : ops.length = T := by omega
    subst hT
    refine ⟨0, rfl, Nat.zero_le _, g1, fun e he => (g4.2.1 e he).1, fun e he τ hτ => ?_, g5, g6, ?_⟩
    · rw [← g4.2.2.1 e he τ hτ]
      simp only [Nat.zero_le, true_and]; rfl
    · rw [add_zero]; omega
  case vc16.post.success.post.success =>
    rename_i s0 h0 kind_ id_ q t1 seg0 count0 since0 r seg1 z1 count z2 since s1 hd1 r2 seg s hd
    obtain ⟨hd, hs⟩ := hd
    obtain ⟨T, hT, -, g1, g2, g3, g4, g5, g6⟩ := hd
    have hT : ops.length = T := by omega
    subst hT
    have g1 : seg.size = 2 ^ (H + 1) := g1
    have e1 : (ops.length + ops.length) * (2 * (H + 1)) = ops.length * (4 * (H + 1)) := by ring
    have e2 : (ops.length + ops.length) * (3 * H + 6) = ops.length * (6 * H + 12) := by ring
    have e3 : ops.length * (6 * H + 14) = ops.length * (6 * H + 12) + 2 * ops.length := by ring
    rw [e1] at g5; rw [e2] at g6
    refine ⟨g1, g4, g5, fun e he τ hτ => ?_, by omega⟩
    rw [← g3 e he τ hτ]
    constructor
    · exact Or.inl
    · rintro (h | h)
      · exact h
      · omega
  all_goals simp


theorem triple_all {α ι : Type} {x : M α} {t0 : Nat} {P : ι → Prop} {Q : ι → α → Nat → Prop}
    (h : ∀ i, P i → ⦃fun c => ⌜c = t0⌝⦄ x ⦃⇓ r c => ⌜Q i r c⌝⦄) :
    ⦃fun c => ⌜c = t0 ∧ ∃ i, P i⌝⦄ x ⦃⇓ r c => ⌜∀ i, P i → Q i r c⌝⦄ := by
  apply Proofs.Cpp.WeightedUnionFind.triple_pre
  rintro ⟨i, hi⟩
  obtain ⟨r, c, hr, -⟩ := run_of_triple (h i hi)
  refine triple_of_run r c hr ?_
  intro j hj
  obtain ⟨r', c', hr', hq⟩ := run_of_triple (h j hj)
  rw [hr] at hr'
  cases hr'
  exact hq

theorem lifetimes_pre (n : Nat) (ops : List (Int × Nat × Nat)) (st : cp.OfflineDynamicConnectivity) (s : Int) (t0 : Nat) :
    ⦃fun c => ⌜c = t0 ∧ (Valid n ops st ∧ ∃ H, s = ((2 ^ H : Nat) : Int) ∧ H ≤ 40 ∧ ops.length ≤ 2 ^ H)⌝⦄
    cp.OfflineDynamicConnectivity.lifetimes st s
    ⦃⇓ seg c => ⌜∀ H, s = ((2 ^ H : Nat) : Int) ∧ H ≤ 40 ∧ ops.length ≤ 2 ^ H → seg.size = 2 ^ (H + 1) ∧
      Mem seg ops.length ∧ tot seg H ≤ ops.length * (4 * (H + 1)) ∧
      (∀ e < ops.length, ∀ τ < ops.length, (cov seg H (e : Int) τ ↔ 0 < cntN (W ops) (Id st) (τ + 1) e)) ∧
      c ≤ t0 + 3 + 4 * 2 ^ H + ops.length * (6 * H + 14)⌝⦄ := by
  apply Proofs.Cpp.WeightedUnionFind.triple_pre
  rintro ⟨hV, hH⟩
  have := triple_all (t0 := t0) (x := cp.OfflineDynamicConnectivity.lifetimes st s)
    (P := fun H => s = ((2 ^ H : Nat) : Int) ∧ H ≤ 40 ∧ ops.length ≤ 2 ^ H)
    (Q := fun H seg c => seg.size = 2 ^ (H + 1) ∧
      Mem seg ops.length ∧ tot seg H ≤ ops.length * (4 * (H + 1)) ∧
      (∀ e < ops.length, ∀ τ < ops.length, (cov seg H (e : Int) τ ↔ 0 < cntN (W ops) (Id st) (τ + 1) e)) ∧
      c ≤ t0 + 3 + 4 * 2 ^ H + ops.length * (6 * H + 14))
    (fun H h => by obtain ⟨rfl, h2, h3⟩ := h; exact lifetimes_spec n ops st hV H h2 h3 t0)
  simpa only [hH, and_true] using this

theorem roll_all (n : Nat) (st : cp.RollbackUnionFind) (s : Int) (t0 : Nat) :
    ⦃fun c => ⌜c = t0 ∧ ∃ E, (Hist n E st ∧ 0 ≤ s ∧ s ≤ E.length)⌝⦄ cp.RollbackUnionFind.rollback st s
    ⦃⇓ r c => ⌜∀ E, (Hist n E st ∧ 0 ≤ s ∧ s ≤ E.length) →
      Hist n (E.drop (E.length - s.toNat)) r ∧ c = t0 + 2 + (E.length - s.toNat)⌝⦄ :=
  triple_all (fun E h => Proofs.Cpp.RollbackUnionFind.rollback_spec n E st h.1 s h.2.1 h.2.2 t0)

theorem snap_all (n : Nat) (st : cp.RollbackUnionFind) (t0 : Nat) :
    ⦃fun c => ⌜c = t0 ∧ ∃ E, Hist n E st⌝⦄ cp.RollbackUnionFind.snapshot st
    ⦃⇓ r c => ⌜∀ E, Hist n E st → r = E.length ∧ c = t0 + 1⌝⦄ :=
  triple_all (fun E h => Proofs.Cpp.RollbackUnionFind.snapshot_spec n E st h t0)

theorem unite_all (n : Nat) (st : cp.RollbackUnionFind) (a b : Int) (t0 : Nat) :
    ⦃fun c => ⌜c = t0 ∧ ∃ E, (Hist n E st ∧ 0 ≤ a ∧ a < n ∧ 0 ≤ b ∧ b < n)⌝⦄ cp.RollbackUnionFind.unite st a b
    ⦃⇓ r c => ⌜∀ E, (Hist n E st ∧ 0 ≤ a ∧ a < n ∧ 0 ≤ b ∧ b < n) → (r.1 = true ↔ ¬ Linked E a.toNat b.toNat) ∧
      Hist n (if r.1 then (a.toNat, b.toNat) :: E else E) r.2 ∧ c ≤ t0 + 7 + 2 * Nat.log2 n⌝⦄ :=
  triple_all (fun E h => Proofs.Cpp.RollbackUnionFind.unite_spec n E st h.1 a b h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 t0)

theorem same_all (n : Nat) (st : cp.RollbackUnionFind) (a b : Int) (t0 : Nat) :
    ⦃fun c => ⌜c = t0 ∧ ∃ E, (Hist n E st ∧ 0 ≤ a ∧ a < n ∧ 0 ≤ b ∧ b < n)⌝⦄ cp.RollbackUnionFind.same st a b
    ⦃⇓ r c => ⌜∀ E, (Hist n E st ∧ 0 ≤ a ∧ a < n ∧ 0 ≤ b ∧ b < n) → (r = true ↔ Linked E a.toNat b.toNat) ∧
      c ≤ t0 + 5 + 2 * Nat.log2 n⌝⦄ :=
  triple_all (fun E h => Proofs.Cpp.RollbackUnionFind.same_spec n E st h.1 a b h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 t0)

theorem init_all (n : Int) (t0 : Nat) :
    ⦃fun c => ⌜c = t0 ∧ (0 ≤ n ∧ n < 2 ^ 31)⌝⦄ cp.RollbackUnionFind.init n
    ⦃⇓ st c => ⌜Hist n.toNat [] st ∧ c = t0 + 1 + n.toNat⌝⦄ :=
  Proofs.Cpp.WeightedUnionFind.triple_pre (fun h => Proofs.Cpp.RollbackUnionFind.init_spec n h.1 h.2 t0)


/-! ## The state of the union-find structure -/

/-- The edge of the call `z`. -/
def Ed (st : cp.OfflineDynamicConnectivity) (z : Int) (x y : Nat) : Prop :=
  x = (st.a_[z.toNat]!).toNat ∧ y = (st.b_[z.toNat]!).toNat

/-- The edges in the nodes of the heights `j, ..., H` above the leaf `τ`. -/
def Gs (st : cp.OfflineDynamicConnectivity) (sg : Array (Array Int)) (H τ j : Nat) (x y : Nat) : Prop :=
  ∃ i, j ≤ i ∧ i ≤ H ∧ ∃ z : Int, z ∈ sg[(2 ^ H + τ) / 2 ^ i]! ∧ Ed st z x y

/-- The merges `E` are those of the nodes of the heights `j, ..., H` above the leaf `τ`, and `saved[i]` is the number of
the merges above the height `i`. -/
structure State (st : cp.OfflineDynamicConnectivity) (sg : Array (Array Int)) (H τ j : Nat) (E : List (Nat × Nat))
    (saved : Array Int) : Prop where
  lk : ∀ x y, Linked E x y ↔ EqvGen (Gs st sg H τ j) x y
  sv : ∀ i, j ≤ i → i ≤ H → 0 ≤ saved[i]! ∧ saved[i]! ≤ E.length ∧ (∀ i', j ≤ i' → i' ≤ i → saved[i]! ≤ saved[i']!) ∧
    ∀ x y, Linked (E.drop (E.length - (saved[i]!).toNat)) x y ↔ EqvGen (Gs st sg H τ (i + 1)) x y

/-- The state before the leaf `t`. -/
def Ready (st : cp.OfflineDynamicConnectivity) (sg : Array (Array Int)) (H t : Nat) (E : List (Nat × Nat))
    (saved : Array Int) : Prop :=
  ∀ k ≤ H, (k = H ∨ ¬ 2 ^ (k + 1) ∣ t) → 0 ≤ saved[k]! ∧ saved[k]! ≤ E.length ∧
    State st sg H t (k + 1) (E.drop (E.length - (saved[k]!).toNat)) saved

section
variable {n : Nat} {ops : List (Int × Nat × Nat)} {st : cp.OfflineDynamicConnectivity} {sg : Array (Array Int)}
  {H t j k p c c' K0 : Nat} {E E1 D : List (Nat × Nat)} {saved : Array Int} {uf uf' : cp.RollbackUnionFind}

theorem drop_drop' (E : List (Nat × Nat)) {a b : Nat} (hb : b ≤ a) (ha : a ≤ E.length) :
    (E.drop (E.length - a)).length = a ∧ (E.drop (E.length - a)).drop ((E.drop (E.length - a)).length - b) =
      E.drop (E.length - b) := by
  have h : (E.drop (E.length - a)).length = a := by rw [List.length_drop]; omega
  refine ⟨h, ?_⟩
  rw [h, List.drop_drop]; congr 1; omega

theorem state_drop (h : State st sg H t j E saved) {i : Nat} (hji : j ≤ i) (hi : i ≤ H) :
    State st sg H t (i + 1) (E.drop (E.length - (saved[i]!).toNat)) saved := by
  have hs := h.sv i hji hi
  refine ⟨hs.2.2.2, fun i' h1 h2 => ?_⟩
  have hs' := h.sv i' (by omega) h2
  have hle := hs'.2.2.1 i hji (by omega)
  have hd := drop_drop' E (a := (saved[i]!).toNat) (b := (saved[i']!).toNat) (by omega) (by omega)
  refine ⟨hs'.1, by rw [hd.1]; omega, fun i'' g1 g2 => hs'.2.2.1 i'' (by omega) g2, fun x y => ?_⟩
  rw [hd.2]; exact hs'.2.2.2 x y

theorem gs_shift {t' j' : Nat} (h : ∀ i, j ≤ i → i ≤ H → (2 ^ H + t) / 2 ^ i = (2 ^ H + t') / 2 ^ i) (hj : j ≤ j') :
    Gs st sg H t j' = Gs st sg H t' j' := by
  funext x y
  apply propext
  constructor
  · rintro ⟨i, h1, h2, r⟩; rw [h i (by omega) h2] at r; exact ⟨i, h1, h2, r⟩
  · rintro ⟨i, h1, h2, r⟩; rw [← h i (by omega) h2] at r; exact ⟨i, h1, h2, r⟩

theorem state_shift {t' : Nat} (hs : State st sg H t j E saved)
    (h : ∀ i, j ≤ i → i ≤ H → (2 ^ H + t) / 2 ^ i = (2 ^ H + t') / 2 ^ i) : State st sg H t' j E saved := by
  refine ⟨fun x y => ?_, fun i h1 h2 => ?_⟩
  · rw [← gs_shift h (le_refl _)]; exact hs.lk x y
  · rw [← gs_shift h (show j ≤ i + 1 by omega)]; exact hs.sv i h1 h2

theorem state_enter (h : State st sg H t (j + 1) E1 saved) (hj : j ≤ H) (hsz : saved.size = H + 1)
    (hE : E = D ++ E1) (hl : ∀ x y, Linked E x y ↔
      EqvGen (fun x y => Gs st sg H t (j + 1) x y ∨ ∃ z ∈ (sg[(2 ^ H + t) / 2 ^ j]!).toList, Ed st z x y) x y) :
    State st sg H t j E (set saved (j : Int) (E1.length : Int)) := by
  have hset : ∀ i, (set saved (j : Int) (E1.length : Int))[i]! = if i = j then (E1.length : Int) else saved[i]! := fun i => by
    rw [getElemBang_set _ _ _ _ (by rw [Int.toNat_natCast]; omega), Int.toNat_natCast]
  have hlen : E.length = D.length + E1.length := by rw [hE, List.length_append]
  have hG : Gs st sg H t j = fun x y => Gs st sg H t (j + 1) x y ∨ ∃ z ∈ (sg[(2 ^ H + t) / 2 ^ j]!).toList, Ed st z x y := by
    funext x y
    apply propext
    constructor
    · rintro ⟨i, h1, h2, z, hz, r⟩
      by_cases ci : i = j
      · subst ci; exact Or.inr ⟨z, Array.mem_toList_iff.mpr hz, r⟩
      · exact Or.inl ⟨i, by omega, h2, z, hz, r⟩
    · rintro (⟨i, h1, h2, r⟩ | ⟨z, hz, r⟩)
      · exact ⟨i, by omega, h2, r⟩
      · exact ⟨j, le_refl _, hj, z, Array.mem_toList_iff.mp hz, r⟩
  have hdrop : ∀ s, s ≤ E1.length → E.drop (E.length - s) = E1.drop (E1.length - s) := fun s hs => by
    rw [hlen, hE, show D.length + E1.length - s = D.length + (E1.length - s) by omega, List.drop_append,
      List.drop_eq_nil_of_le (by omega), Nat.add_sub_cancel_left, List.nil_append]
  refine ⟨fun x y => by rw [hG]; exact hl x y, fun i h1 h2 => ?_⟩
  by_cases ci : i = j
  · subst ci
    rw [hset, if_pos rfl]
    refine ⟨by omega, by omega, fun i' g1 g2 => ?_, fun x y => ?_⟩
    · rw [hset, if_pos (by omega)]
    · rw [Int.toNat_natCast, hdrop _ (le_refl _), Nat.sub_self, List.drop_zero]; exact h.lk x y
  · have hs := h.sv i (by omega) h2
    rw [hset, if_neg ci]
    refine ⟨hs.1, by omega, fun i' g1 g2 => ?_, fun x y => ?_⟩
    · rw [hset]; split
      · exact hs.2.1
      · exact hs.2.2.1 i' (by omega) g2
    · rw [hdrop _ (by omega)]; exact hs.2.2.2 x y

theorem ready_succ (h : State st sg H t 0 E saved) : Ready st sg H (t + 1) E saved := by
  intro k hk hd
  have hs := h.sv k (Nat.zero_le _) hk
  refine ⟨hs.1, hs.2.1, state_shift (state_drop h (Nat.zero_le _) hk) (fun i h1 h2 => ?_)⟩
  rcases hd with hd | hd
  · omega
  · rw [pred_div hd (by omega) h2, Nat.add_sub_cancel]

theorem linked_nil (x y : Nat) : Linked [] x y ↔ x = y := by
  rw [linked_iff]
  constructor
  · intro h
    induction h with
    | rel x y h => simp at h
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ h1 h2 => exact h1.trans h2
  · rintro rfl; exact EqvGen.refl _

theorem ready_zero : Ready st sg H 0 [] (replicate ((H + 1 : Nat) : Int) 0) := by
  intro k hk hd
  have hkH : k = H := by
    rcases hd with h | h
    · exact h
    · exact absurd (dvd_zero _) h
  subst hkH
  have h0 : (replicate ((k + 1 : Nat) : Int) (0 : Int))[k]! = 0 := by
    rw [getElem!_pos _ _ (by simp [replicate])]; simp [replicate]
  rw [h0]
  refine ⟨le_refl _, le_refl _, fun x y => ?_, fun i h1 h2 => by omega⟩
  rw [List.drop_nil, linked_nil]
  constructor
  · rintro rfl; exact EqvGen.refl _
  · intro h
    induction h with
    | rel x y h => obtain ⟨i, h1, h2, -⟩ := h; omega
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ h1 h2 => exact h1.trans h2

theorem link_add {R : Nat → Nat → Prop} (h : ∀ x y, Linked E x y ↔ EqvGen R x y) {a b : Nat} {r : Bool}
    (hr : r = true ↔ ¬ Linked E a b) (x y : Nat) :
    Linked (if r = true then (a, b) :: E else E) x y ↔ EqvGen (fun x y => R x y ∨ (x = a ∧ y = b)) x y := by
  have hR : ∀ {S : Nat → Nat → Prop}, (∀ x y, R x y → S x y) → ∀ x y, Linked E x y → EqvGen S x y := fun hS x y hL =>
    eqv_le (fun x y hxy => EqvGen.rel _ _ (hS x y hxy)) ((h x y).mp hL)
  by_cases c : r = true
  · rw [if_pos c, linked_iff]
    refine eqv_congr (fun x y hxy => ?_) (fun x y hxy => ?_) x y
    · rcases List.mem_cons.mp hxy with e | hm
      · cases e; exact EqvGen.rel _ _ (Or.inr ⟨rfl, rfl⟩)
      · exact hR (fun _ _ => Or.inl) x y ((linked_iff E x y).mpr (EqvGen.rel _ _ hm))
    · rcases hxy with hxy | ⟨rfl, rfl⟩
      · have := (linked_iff E x y).mp ((h x y).mpr (EqvGen.rel _ _ hxy))
        exact eqv_le (fun x y hxy => EqvGen.rel _ _ (List.mem_cons_of_mem _ hxy)) this
      · exact EqvGen.rel _ _ List.mem_cons_self
  · rw [if_neg c, h]
    have hab : EqvGen R a b := by
      rw [← h]; by_contra hc; exact c (hr.mpr hc)
    refine eqv_congr (fun x y hxy => EqvGen.rel _ _ (Or.inl hxy)) (fun x y hxy => ?_) x y
    rcases hxy with hxy | ⟨rfl, rfl⟩
    · exact EqvGen.rel _ _ hxy
    · exact hab

/-! ## The loops of `solve` -/

open Classical in
/-- The answers of the queries among the calls `0, ..., t - 1`. -/
noncomputable def ansTo (ops : List (Int × Nat × Nat)) (t : Nat) : List Bool :=
  ((List.range t).filter (fun t => ops[t]!.1 = 2)).map (fun t => decide (Connected (ops.take t) ops[t]!.2.1 ops[t]!.2.2))

open Classical in
theorem ansTo_succ (ops : List (Int × Nat × Nat)) (t : Nat) (r : Bool)
    (hr : ops[t]!.1 = 2 → (r = true ↔ Connected (ops.take t) ops[t]!.2.1 ops[t]!.2.2)) :
    ansTo ops (t + 1) = if ops[t]!.1 = 2 then ansTo ops t ++ [r] else ansTo ops t := by
  unfold ansTo
  rw [List.range_succ, List.filter_append, List.map_append]
  by_cases h : ops[t]!.1 = 2
  · rw [if_pos h, List.filter_cons_of_pos (p := fun t : Nat => decide (ops[t]!.1 = 2)) (decide_eq_true h), List.filter_nil, List.map_cons, List.map_nil]
    congr 2
    rw [Bool.eq_iff_iff, decide_eq_true_iff]; exact (hr h).symm
  · rw [if_neg h, List.filter_cons_of_neg (p := fun t : Nat => decide (ops[t]!.1 = 2)) (fun hc => h (of_decide_eq_true hc)), List.filter_nil, List.map_nil,
      List.append_nil]

/-- The outer loop. -/
def I1 (n : Nat) (ops : List (Int × Nat × Nat)) (st : cp.OfflineDynamicConnectivity) (sg : Array (Array Int)) (H K0 t : Nat)
    (uf : cp.RollbackUnionFind) (saved : Array Int) (res : Array Bool) (c : Nat) : Prop :=
  ∃ E, Hist n E uf ∧ saved.size = H + 1 ∧ Ready st sg H t E saved ∧ res.toList = ansTo ops t ∧
    c + E.length ≤ K0 + t * (3 * H + 12 + 2 * Nat.log2 n) +
      (9 + 2 * Nat.log2 n) * visits (fun v => (sg[v]!).size) H t

/-- The loop over the heights, after `p` of them. -/
def I2 (n : Nat) (st : cp.OfflineDynamicConnectivity) (sg : Array (Array Int)) (H B t k p : Nat)
    (uf : cp.RollbackUnionFind) (saved : Array Int) (c : Nat) : Prop :=
  ∃ E, Hist n E uf ∧ saved.size = H + 1 ∧ State st sg H t (k + 1 - p) E saved ∧
    c + E.length ≤ B + (k + 4) + 2 * p +
      (9 + 2 * Nat.log2 n) * ∑ i ∈ Finset.range p, (sg[(2 ^ H + t) / 2 ^ (k - i)]!).size

/-- The loop over the calls of a node, after `l`. -/
def I3 (n : Nat) (st : cp.OfflineDynamicConnectivity) (sg : Array (Array Int)) (H B t k p : Nat) (saved : Array Int)
    (l : List Int) (uf : cp.RollbackUnionFind) (c : Nat) : Prop :=
  ∃ E E1 D sv0, Hist n E uf ∧ E = D ++ E1 ∧ saved = set sv0 ((k - p : Nat) : Int) (E1.length : Int) ∧ sv0.size = H + 1 ∧
    State st sg H t (k + 1 - p) E1 sv0 ∧
    (∀ x y, Linked E x y ↔ EqvGen (fun x y => Gs st sg H t (k + 1 - p) x y ∨ ∃ z ∈ l, Ed st z x y) x y) ∧
    c + E.length ≤ B + (k + 4) + 2 * (p + 1) +
      (9 + 2 * Nat.log2 n) * (∑ i ∈ Finset.range p, (sg[(2 ^ H + t) / 2 ^ (k - i)]!).size + l.length)

variable {B : Nat}

theorem i3_start (h : I2 n st sg H B t k p uf saved c) {r : Int} (hr : ∀ E, Hist n E uf → r = E.length ∧ c' = c + 1 + 1) :
    I3 n st sg H B t k p (set saved ((k - p : Nat) : Int) r) [] uf c' := by
  obtain ⟨E, h1, h2, h3, h4⟩ := h
  obtain ⟨rfl, hc⟩ := hr E h1
  refine ⟨E, E, [], saved, h1, rfl, rfl, h2, h3, fun x y => ?_, ?_⟩
  · rw [h3.lk]; simp
  · rw [List.length_nil, add_zero]; omega

theorem i3_step {l : List Int} {z : Int} (h : I3 n st sg H B t k p saved l uf c) {r : Bool}
    (hr : ∀ E, Hist n E uf → (r = true ↔ ¬ Linked E (st.a_[z.toNat]!).toNat (st.b_[z.toNat]!).toNat) ∧
      Hist n (if r = true then ((st.a_[z.toNat]!).toNat, (st.b_[z.toNat]!).toNat) :: E else E) uf' ∧
      c' ≤ c + 1 + 7 + 2 * Nat.log2 n) : I3 n st sg H B t k p saved (l ++ [z]) uf' c' := by
  obtain ⟨E, E1, D, sv0, h1, rfl, h3, h4, h5, h6, h7⟩ := h
  obtain ⟨g1, g2, g3⟩ := hr _ h1
  have hL := link_add h6 g1
  refine ⟨_, E1, if r = true then ((st.a_[z.toNat]!).toNat, (st.b_[z.toNat]!).toNat) :: D else D, sv0, g2, ?_, h3, h4, h5,
    fun x y => ?_, ?_⟩
  · split <;> rfl
  · rw [hL x y]
    have : (fun x y => (Gs st sg H t (k + 1 - p) x y ∨ ∃ z ∈ l, Ed st z x y) ∨
        (x = (st.a_[z.toNat]!).toNat ∧ y = (st.b_[z.toNat]!).toNat)) =
        (fun x y => Gs st sg H t (k + 1 - p) x y ∨ ∃ z' ∈ l ++ [z], Ed st z' x y) := by
      funext x y
      apply propext
      simp only [List.mem_append, List.mem_singleton]
      constructor
      · rintro ((h | ⟨z', hz, h⟩) | h)
        · exact Or.inl h
        · exact Or.inr ⟨z', Or.inl hz, h⟩
        · exact Or.inr ⟨z, Or.inr rfl, h⟩
      · rintro (h | ⟨z', hz | rfl, h⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr ⟨z', hz, h⟩)
        · exact Or.inr h
    rw [this]
  · have hlen : (if r = true then ((st.a_[z.toNat]!).toNat, (st.b_[z.toNat]!).toNat) :: (D ++ E1) else D ++ E1).length ≤
        (D ++ E1).length + 1 := by split <;> simp
    have e : ∀ S, (9 + 2 * Nat.log2 n) * (S + (l ++ [z]).length) = (9 + 2 * Nat.log2 n) * (S + l.length) + (9 + 2 * Nat.log2 n) :=
      fun S => by rw [List.length_append, List.length_singleton]; ring
    rw [e]
    omega

theorem i3_end (hp : p ≤ k) (hk : k ≤ H) (h : I3 n st sg H B t k p saved (sg[(2 ^ H + t) / 2 ^ (k - p)]!).toList uf c) :
    I2 n st sg H B t k (p + 1) uf saved c := by
  obtain ⟨E, E1, D, sv0, h1, h2, rfl, h4, h5, h6, h7⟩ := h
  have e : k + 1 - p = k - p + 1 := by omega
  rw [e] at h5 h6
  refine ⟨E, h1, by simp [h4], ?_, ?_⟩
  · rw [show k + 1 - (p + 1) = k - p by omega]
    exact state_enter h5 (by omega) h4 h2 h6
  · rw [Finset.sum_range_succ]
    rw [Array.length_toList] at h7
    exact h7

theorem i1_roll {res : Array Bool} (h : I1 n ops st sg H K0 t uf saved res c) (hk : k ≤ H) (hd : k = H ∨ ¬ 2 ^ (k + 1) ∣ t)
    (hr : ∀ E, Hist n E uf ∧ 0 ≤ saved[k]! ∧ saved[k]! ≤ E.length →
      Hist n (E.drop (E.length - (saved[k]!).toNat)) uf' ∧ c' = c + 1 + (k + 1) + 2 + (E.length - (saved[k]!).toNat)) :
    I2 n st sg H (K0 + t * (3 * H + 12 + 2 * Nat.log2 n) + (9 + 2 * Nat.log2 n) * visits (fun v => (sg[v]!).size) H t)
      t k 0 uf' saved c' := by
  obtain ⟨E, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨g1, g2, g3⟩ := h3 k hk hd
  obtain ⟨g4, g5⟩ := hr E ⟨h1, g1, g2⟩
  refine ⟨_, g4, h2, g3, ?_⟩
  rw [List.length_drop, Finset.sum_range_zero]
  omega

theorem sum_rev (f : Nat → Nat) (k : Nat) : ∑ i ∈ Finset.range (k + 1), f (k - i) = ∑ i ∈ Finset.range (k + 1), f i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ', Finset.sum_range_succ (fun i => f i) (k + 1), ← ih]
    congr 1
    exact Finset.sum_congr rfl (fun i _ => by rw [Nat.add_sub_add_right])

theorem i2_end {res' : Array Bool} {saved' : Array Int} (hk : k ≤ H) (hd : 2 ^ k ∣ t)
    (ht : t < 2 ^ H)
    (h : I2 n st sg H (K0 + t * (3 * H + 12 + 2 * Nat.log2 n) + (9 + 2 * Nat.log2 n) * visits (fun v => (sg[v]!).size) H t)
      t k (k + 1) uf' saved' c') {c'' : Nat} (hc : c'' ≤ c' + 6 + 2 * Nat.log2 n) (hres : res'.toList = ansTo ops (t + 1)) :
    I1 n ops st sg H K0 (t + 1) uf' saved' res' c'' := by
  obtain ⟨E, g1, g2, g3, g4⟩ := h
  rw [Nat.sub_self] at g3
  refine ⟨E, g1, g2, ready_succ g3, hres, ?_⟩
  have hv := visits_step (fun v => (sg[v]!).size) ht hk hd
  rw [sum_rev (fun i => (sg[(2 ^ H + t) / 2 ^ i]!).size)] at g4
  have e1 : (t + 1) * (3 * H + 12 + 2 * Nat.log2 n) = t * (3 * H + 12 + 2 * Nat.log2 n) + (3 * H + 12 + 2 * Nat.log2 n) := by ring
  have hm := Nat.mul_le_mul_left (9 + 2 * Nat.log2 n) hv
  rw [Nat.mul_add] at hm
  omega

/-- The answer of a query. -/
theorem query (hV : Valid n ops st) (hM : Mem sg ops.length)
    (hC : ∀ e < ops.length, ∀ τ < ops.length, (cov sg H (e : Int) τ ↔ 0 < cntN (W ops) (Id st) (τ + 1) e))
    (ht : t < ops.length) (hk : ops[t]!.1 = 2) (hL : ∀ x y, Linked E x y ↔ EqvGen (Gs st sg H t 0) x y) :
    Linked E (st.a_[t]!).toNat (st.b_[t]!).toNat ↔ Connected (ops.take t) ops[t]!.2.1 ops[t]!.2.2 := by
  have hG : Gs st sg H t 0 = fun x y => ∃ e < ops.length, 0 < cntN (W ops) (Id st) t e ∧
      x = (st.a_[e]!).toNat ∧ y = (st.b_[e]!).toNat := by
    funext x y
    apply propext
    have hw : ∀ e, cntN (W ops) (Id st) (t + 1) e = cntN (W ops) (Id st) t e := fun e => by
      rw [cntN_succ]
      have : W ops t = 0 := by show wt _ = 0; rw [hk]; rfl
      rw [this]; simp
    constructor
    · rintro ⟨i, -, hi, z, hz, r⟩
      have hm := hM _ z hz
      obtain ⟨e, rfl⟩ := Int.eq_ofNat_of_zero_le hm.1
      have he : e < ops.length := by omega
      refine ⟨e, he, ?_, r⟩
      rw [← hw]; exact (hC e he t ht).mp ⟨i, hi, hz⟩
    · rintro ⟨e, he, hp, r⟩
      rw [← hw] at hp
      obtain ⟨i, hi, hz⟩ := (hC e he t ht).mpr hp
      exact ⟨i, Nat.zero_le _, hi, _, hz, r⟩
  rw [hL, hG, ← connected_iff hV.ids (by omega)]
  rw [hV.ha t ht, hV.hb t ht, Int.toNat_natCast, Int.toNat_natCast]
  rcases Nat.le_total ops[t]!.2.1 ops[t]!.2.2 with c | c
  · rw [Nat.min_eq_left c, Nat.max_eq_right c]
  · rw [Nat.min_eq_right c, Nat.max_eq_left c]; exact ⟨fun h => EqvGen.symm _ _ h, fun h => EqvGen.symm _ _ h⟩

end


theorem not_of {b : Bool} (h : (!b) = true) : ¬ b = true := by cases b <;> simp_all

theorem of_not {b : Bool} (h : ¬ (!b) = true) : b = true := by cases b <;> simp_all

theorem cost_final {q H L t0 n s1 s2 s3 s4 m v e : Nat} (hqH : q ≤ 2 ^ H) (hmin : H = 0 ∨ 2 ^ (H - 1) < q)
    (h : s4 + e ≤ s3 + (H + 1) + q * (3 * H + 12 + 2 * L) + (9 + 2 * L) * v) (hv : v ≤ q * (4 * (H + 1)))
    (h1 : s1 ≤ t0 + 2 + H) (h2 : s2 ≤ s1 + 3 + 4 * 2 ^ H + q * (6 * H + 14)) (h3 : s3 ≤ s2 + 1 + n) (hm : m ≤ q) :
    s4 + m ≤ t0 + n + 70 * ((q + 1) * ((Nat.log2 q + 2) * (L + 1))) := by
  have hH : H ≤ Nat.log2 q + 1 ∧ 2 ^ H ≤ 2 * q + 1 := by
    rcases hmin with rfl | hm
    · simp
    · rcases Nat.eq_zero_or_pos H with rfl | hp
      · simp
      · have : H - 1 ≤ Nat.log2 q := (Nat.le_log2 (Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) hm))).mpr (le_of_lt hm)
        obtain ⟨G, rfl⟩ : ∃ G, H = G + 1 := ⟨H - 1, by omega⟩
        rw [Nat.add_sub_cancel] at hm
        refine ⟨by omega, by rw [pow_succ]; omega⟩
  obtain ⟨hH1, hH2⟩ := hH
  generalize Nat.log2 q = G at *
  have x1 : (G + 2) * 1 ≤ (G + 2) * (L + 1) := Nat.mul_le_mul_left _ (by omega)
  have x2 : 2 * (L + 1) ≤ (G + 2) * (L + 1) := Nat.mul_le_mul_right _ (by omega)
  have x3 : (9 + 2 * L) * (H + 1) ≤ (9 * (L + 1)) * (G + 2) := Nat.mul_le_mul (by omega) (by omega)
  have x4 : (9 * (L + 1)) * (G + 2) = 9 * ((G + 2) * (L + 1)) := by ring
  rw [x4] at x3
  generalize (G + 2) * (L + 1) = X at *
  have y1 : (9 + 2 * L) * v ≤ (9 + 2 * L) * (q * (4 * (H + 1))) := Nat.mul_le_mul_left _ hv
  have y2 : (9 + 2 * L) * (q * (4 * (H + 1))) = q * (4 * ((9 + 2 * L) * (H + 1))) := by ring
  have y3 : q * (4 * ((9 + 2 * L) * (H + 1))) ≤ q * (4 * (9 * X)) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ x3)
  have y4 : q * (4 * (9 * X)) = 36 * (q * X) := by ring
  have y5 : q * (3 * H + 12 + 2 * L) + q * (6 * H + 14) + q * 9 = q * (9 * H + 35 + 2 * L) := by ring
  have y6 : q * (9 * H + 35 + 2 * L) ≤ q * (23 * X) := Nat.mul_le_mul_left _ (by omega)
  have y7 : q * (23 * X) = 23 * (q * X) := by ring
  have y8 : (q + 1) * X = q * X + X := by ring
  rw [y8]
  omega

/-- The answers of the queries. -/
theorem solve_spec (n : Nat) (hn : n < 2 ^ 31) (ops : List (Int × Nat × Nat)) (st : cp.OfflineDynamicConnectivity)
    (hV : Valid n ops st) (hq : ops.length ≤ 2 ^ 29) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.OfflineDynamicConnectivity.solve st
    ⦃⇓ r c => ⌜r.toList = answers ops ∧
      c ≤ t0 + n + 70 * ((ops.length + 1) * ((Nat.log2 ops.length + 2) * (Nat.log2 n + 1)))⌝⦄ := by
  have hL := lifetimes_pre n ops
  have hR := roll_all n
  have hS := snap_all n
  have hU := unite_all n
  have hM := same_all n
  have hI := init_all
  have hqs : size st.kind_ = (ops.length : Int) := by simp only [size, hV.sk]
  mvcgen [cp.OfflineDynamicConnectivity.solve, hL, hR, hS, hU, hM, hI]
  case vc1.inv =>
    rename_i s0 h0 n_ kind_ a_ b_ id_ first_ q
    exact ⟨fun b c => ⌜∃ H : Nat, b.1 = H ∧ b.2 = ((2 ^ H : Nat) : Int) ∧ (H = 0 ∨ 2 ^ (H - 1) < ops.length) ∧ c = t0 + 1 + H⌝,
      fun b c => ⌜∃ H : Nat, b.1 = H ∧ b.2 = ((2 ^ H : Nat) : Int) ∧ (H = 0 ∨ 2 ^ (H - 1) < ops.length) ∧
        ops.length ≤ 2 ^ H ∧ c = t0 + 2 + H⌝, fun b => (ops.length - b.2).toNat⟩
  case inv1 =>
    rename_i s0 h0 n_ kind_ a_ b_ id_ first_ q rw hh sz s1 hd sg s2 uf0 t3 s3 hi saved0 res0 hl
    exact ⇓⟨xs, z⟩ c => ⌜I1 n ops st sg hh.toNat (s3 + t3.toNat) xs.prefix.length z.1 z.2.1 z.2.2 c⌝
  case vc7.inv =>
    rename_i s0 h0 n_ kind_ a_ b_ id_ first_ q rw hh sz s1 hd sg s2 hl uf0 t3 s3 hi saved0 res0 pref cur suff hr b uf z1 saved res s4 hI
    exact ⟨fun b c => ⌜∃ K : Nat, b.1 = K ∧ b.2 = ((2 ^ (K + 1) : Nat) : Int) ∧ K ≤ hh.toNat ∧ 2 ^ K ∣ cur.toNat ∧ c = s4 + 1 + K⌝,
      fun b c => ⌜∃ K : Nat, b.1 = K ∧ K ≤ hh.toNat ∧ 2 ^ K ∣ cur.toNat ∧ (K = hh.toNat ∨ ¬ 2 ^ (K + 1) ∣ cur.toNat) ∧
        c = s4 + 2 + K⌝, fun b => (hh - b.1).toNat⟩
  case inv2 =>
    rename_i s0 h0 n_ kind_ a_ b_ id_ first_ q rw hh sz s1 hd sg s2 hl uf0 t3 s3 hi saved0 res0 pref cur suff hr b uf z1 saved res s4 hI rk k s5 hW uf1 s6 hroll
    exact ⇓⟨xs, z⟩ c => ⌜I2 n st sg hh.toNat ((s3 + t3.toNat) + cur.toNat * (3 * hh.toNat + 12 + 2 * Nat.log2 n) + (9 + 2 * Nat.log2 n) * visits (fun v => (sg[v]!).size) hh.toNat cur.toNat) cur.toNat k.toNat xs.prefix.length z.1 z.2 c⌝
  case inv3 =>
    rename_i s0 h0 n_ kind_ a_ b_ id_ first_ q rw hh sz s1 hd sg s2 hl uf0 t3 s3 hi saved0 res0 pref cur suff hr b uf z1 saved res s4 hI rk k s5 hW uf1 s6 hroll pref2 cur2 suff2 hr2 b2 uf2 saved2 s7 hI2 rs saved3 s8 hsnap
    exact ⇓⟨xs, z⟩ c => ⌜I3 n st sg hh.toNat ((s3 + t3.toNat) + cur.toNat * (3 * hh.toNat + 12 + 2 * Nat.log2 n) + (9 + 2 * Nat.log2 n) * visits (fun v => (sg[v]!).size) hh.toNat cur.toNat) cur.toNat k.toNat pref2.length saved3 xs.prefix z c⌝
  case vc2.step.isTrue =>
    rename_i s0 h0 n_ kind_ a_ b_ id_ first_ q b h1 sz s1 hI hlt
    have hlt' : ¬ (sz < size st.kind_) := by simpa using hlt
    rw [hqs] at hlt'
    obtain ⟨H, e1, e2, e3, e4⟩ := hI
    have e2' : sz = ((2 ^ H : Nat) : Int) := e2
    exact ⟨H, e1, e2, e3, by omega, by omega⟩
  case vc3.step.isFalse =>
    rename_i s0 h0 n_ kind_ a_ b_ id_ first_ q b h1 sz s1 hI hlt h2 sz2
    have hlt' : ¬ ¬ (sz < size st.kind_) := fun h => hlt (by simpa using h)
    rw [hqs] at hlt'
    obtain ⟨H, e1, e2, e3, e4⟩ := hI
    have e1' : h1 = H := e1
    have e2' : sz = ((2 ^ H : Nat) : Int) := e2
    have hp := Nat.two_pow_pos H
    have e5 : sz2 = ((2 ^ (H + 1) : Nat) : Int) := by
      show sz * 2 = _; rw [e2', pow_succ]; push_cast; ring
    refine ⟨⟨H + 1, by show h1 + 1 = _; rw [e1']; push_cast; rfl, e5, Or.inr (by rw [Nat.add_sub_cancel]; omega), by omega⟩, ?_⟩
    show ((ops.length : Int) - sz2).toNat < ((ops.length : Int) - sz).toNat
    rw [e5, e2'] at *
    rw [pow_succ]; omega
  case vc4.pre =>
    rename_i s0 h0 n_ kind_ a_ b_ id_ first_ q
    refine ⟨⟨0, rfl, rfl, Or.inl rfl, by omega⟩, ?_⟩
    show ((ops.length : Int) - 1).toNat < 2 ^ 64
    omega
  case vc5.post.success.pre =>
    rename_i s0 h0 n_ kind_ a_ b_ id_ first_ q rw hh sz s1 hd
    obtain ⟨H, hH, hsz, hmin, hqH, hcost⟩ := hd
    have hH : hh = (H : Int) := hH
    have hsz : sz = ((2 ^ H : Nat) : Int) := hsz
    have hHn : hh.toNat = H := by rw [hH, Int.toNat_natCast]
    have hH40 : H ≤ 40 := by
      rcases hmin with h | h
      · omega
      · by_contra hc
        have : 2 ^ 29 ≤ 2 ^ (H - 1) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
    exact ⟨trivial, hV, H, hsz, hH40, hqH⟩
  case vc6.post.success.post.success.pre =>
    rename_i s0 h0 n_ kind_ a_ b_ id_ first_ q rw hh sz s1 hd sg s2 hl
    have : n_ = (n : Int) := hV.nn
    exact ⟨trivial, by omega, by omega⟩
  case vc8.step.isTrue =>
    rename_i s0 h0 n_ kind_ a_ b_ id_ first_ q rw hh sz s1 hd sg s2 hl uf0 t3 s3 hi saved0 res0 pref cur suff hr b uf z1 saved res s4 hI bw k p s5 hW hlt
    obtain ⟨K, e1, e2, e3, e4, e5⟩ := hW
    have e1' : k = (K : Int) := e1
    have e2' : p = ((2 ^ (K + 1) : Nat) : Int) := e2
    have hmod : Cpp.mod cur p = ((cur.toNat % 2 ^ (K + 1) : Nat) : Int) := by
      rw [e2']
      obtain ⟨hcur, -⟩ := Proofs.Cpp.NearestSmaller.range_cursor' hr
      rw [hcur, Int.toNat_natCast]; rfl
    have hbool : ((decide (k < hh)) && (decide ((Cpp.mod cur p) = 0))) = true ↔ (k < hh ∧ cur.toNat % 2 ^ (K + 1) = 0) := by
      rw [Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff, hmod]; omega
    have hno : ¬ (k < hh ∧ cur.toNat % 2 ^ (K + 1) = 0) := fun h => not_of hlt (hbool.mpr h)
    refine ⟨K, e1, e3, e4, ?_, by omega⟩
    rw [Nat.dvd_iff_mod_eq_zero]
    by_cases c1 : k < hh
    · exact Or.inr (fun h => hno ⟨c1, h⟩)
    · left; omega
  case vc9.step.isFalse =>
    rename_i s0 h0 n_ kind_ a_ b_ id_ first_ q rw hh sz s1 hd sg s2 hl uf0 t3 s3 hi saved0 res0 pref cur suff hr b uf z1 saved res s4 hI bw k p s5 hW hlt k2 p2
    obtain ⟨K, e1, e2, e3, e4, e5⟩ := hW
    have e1' : k = (K : Int) := e1
    have e2' : p = ((2 ^ (K + 1) : Nat) : Int) := e2
    have hmod : Cpp.mod cur p = ((cur.toNat % 2 ^ (K + 1) : Nat) : Int) := by
      rw [e2']
      obtain ⟨hcur, -⟩ := Proofs.Cpp.NearestSmaller.range_cursor' hr
      rw [hcur, Int.toNat_natCast]; rfl
    have hbool : ((decide (k < hh)) && (decide ((Cpp.mod cur p) = 0))) = true ↔ (k < hh ∧ cur.toNat % 2 ^ (K + 1) = 0) := by
      rw [Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff, hmod]; omega
    have hyes : k < hh ∧ cur.toNat % 2 ^ (K + 1) = 0 := hbool.mp (of_not hlt)
    refine ⟨⟨K + 1, by show k + 1 = _; rw [e1']; push_cast; rfl, ?_, by omega, Nat.dvd_of_mod_eq_zero hyes.2, by omega⟩, ?_⟩
    · show p * 2 = _; rw [e2', pow_succ _ (K + 1)]; push_cast; ring
    · show (hh - k2).toNat < (hh - k).toNat
      have : k2 = k + 1 := rfl
      omega
  case vc10.step.pre =>
    rename_i s0 h0 n_ kind_ a_ b_ id_ first_ q rw hh sz s1 hd sg s2 hl uf0 t3 s3 hi saved0 res0 pref cur suff hr b uf z1 saved res s4 hI
    obtain ⟨H, hH, hsz, hmin, hqH, hcost⟩ := hd
    have hH : hh = (H : Int) := hH
    have hsz : sz = ((2 ^ H : Nat) : Int) := hsz
    have hHn : hh.toNat = H := by rw [hH, Int.toNat_natCast]
    have hH40 : H ≤ 40 := by
      rcases hmin with h | h
      · omega
      · by_contra hc
        have : 2 ^ 29 ≤ 2 ^ (H - 1) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
    refine ⟨⟨0, rfl, rfl, Nat.zero_le _, by rw [pow_zero]; exact one_dvd _, by omega⟩, ?_⟩
    show (hh - 0).toNat < 2 ^ 64
    omega
  case vc11.step.post.success.pre =>
    rename_i s0 h0 n_ kind_ a_ b_ id_ first_ q rw hh sz s1 hd sg s2 hl uf0 t3 s3 hi saved0 res0 pref cur suff hr b uf z1 saved res s4 hI rk k s5 hW
    obtain ⟨K, e1, e3, e4, e5, e6⟩ := hW
    have e1' : k = (K : Int) := e1
    obtain ⟨hcur, htq⟩ := Proofs.Cpp.NearestSmaller.range_cursor' hr
    obtain ⟨E, g1, g2, g3, -⟩ := hI
    have g3' : Ready st sg hh.toNat pref.length E saved := g3
    rw [hcur, Int.toNat_natCast] at e5
    obtain ⟨g4, g5, -⟩ := g3' K e3 e5
    refine ⟨trivial, E, g1, ?_⟩
    rw [e1', get_eq, Int.toNat_natCast]
    exact ⟨g4, g5⟩
  case vc12.step.pre =>
    rename_i s0 h0 n_ kind_ a_ b_ id_ first_ q rw hh sz s1 hd sg s2 hl uf0 t3 s3 hi saved0 res0 pref cur suff hr b uf z1 saved res s4 hI rk k s5 hW uf1 s6 hroll pref2 cur2 suff2 hr2 b2 uf2 saved2 s7 hI2
    obtain ⟨E, g1, -⟩ := hI2
    exact ⟨trivial, E, g1⟩
  case vc13.step.pre =>
    rename_i s0 h0 n_ kind_ a_ b_ id_ first_ q rw hh sz s1 hd sg s2 hl uf0 t3 s3 hi saved0 res0 pref cur suff hr b uf z1 saved res s4 hI rk k s5 hW uf1 s6 hroll pref2 cur2 suff2 hr2 b2 uf2 saved2 s7 hI2 rs saved3 s8 hsnap pref3 cur3 suff3 hr3 b3 s9 hI3
    obtain ⟨H, hH, hsz, hmin, hqH, hcost⟩ := hd
    have hH : hh = (H : Int) := hH
    have hsz : sz = ((2 ^ H : Nat) : Int) := hsz
    have hHn : hh.toNat = H := by rw [hH, Int.toNat_natCast]
    have hH40 : H ≤ 40 := by
      rcases hmin with h | h
      · omega
      · by_contra hc
        have : 2 ^ 29 ≤ 2 ^ (H - 1) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
    obtain ⟨hgs, hM, htot, hC, hlc⟩ := hl H ⟨hsz, hH40, hqH⟩
    have hz : cur3 ∈ get sg (shr (cur + sz) cur2) := by
      rw [← Array.mem_toList_iff, hr3]; simp
    have hz := hM _ cur3 hz
    have hzn : cur3.toNat < ops.length := by omega
    have hA : get st.a_ cur3 = ((min ops[cur3.toNat]!.2.1 ops[cur3.toNat]!.2.2 : Nat) : Int) := hV.ha _ hzn
    have hB : get st.b_ cur3 = ((max ops[cur3.toNat]!.2.1 ops[cur3.toNat]!.2.2 : Nat) : Int) := hV.hb _ hzn
    have hlt := hV.lt _ hzn
    have hab : 0 ≤ get st.a_ cur3 ∧ get st.a_ cur3 < n ∧ 0 ≤ get st.b_ cur3 ∧ get st.b_ cur3 < n := by rw [hA, hB]; omega
    obtain ⟨E, E1, D, sv0, g1, -⟩ := hI3
    exact ⟨trivial, E, g1, hab⟩
  case vc14.step.post.success =>
    rename_i s0 h0 n_ kind_ a_ b_ id_ first_ q rw hh sz s1 hd sg s2 hl uf0 t3 s3 hi saved0 res0 pref cur suff hr b uf z1 saved res s4 hI rk k s5 hW uf1 s6 hroll pref2 cur2 suff2 hr2 b2 uf2 saved2 s7 hI2 rs saved3 s8 hsnap pref3 cur3 suff3 hr3 b3 s9 hI3 r4 uf4 s10 hun
    obtain ⟨H, hH, hsz, hmin, hqH, hcost⟩ := hd
    have hH : hh = (H : Int) := hH
    have hsz : sz = ((2 ^ H : Nat) : Int) := hsz
    have hHn : hh.toNat = H := by rw [hH, Int.toNat_natCast]
    have hH40 : H ≤ 40 := by
      rcases hmin with h | h
      · omega
      · by_contra hc
        have : 2 ^ 29 ≤ 2 ^ (H - 1) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
    obtain ⟨hgs, hM, htot, hC, hlc⟩ := hl H ⟨hsz, hH40, hqH⟩
    have hz : cur3 ∈ get sg (shr (cur + sz) cur2) := by
      rw [← Array.mem_toList_iff, hr3]; simp
    have hz := hM _ cur3 hz
    have hzn : cur3.toNat < ops.length := by omega
    have hA : get st.a_ cur3 = ((min ops[cur3.toNat]!.2.1 ops[cur3.toNat]!.2.2 : Nat) : Int) := hV.ha _ hzn
    have hB : get st.b_ cur3 = ((max ops[cur3.toNat]!.2.1 ops[cur3.toNat]!.2.2 : Nat) : Int) := hV.hb _ hzn
    have hlt := hV.lt _ hzn
    have hab : 0 ≤ get st.a_ cur3 ∧ get st.a_ cur3 < n ∧ 0 ≤ get st.b_ cur3 ∧ get st.b_ cur3 < n := by rw [hA, hB]; omega
    refine i3_step (r := r4.1) hI3 (fun E hE => ?_)
    obtain ⟨g1, g2, g3⟩ := hun E hE hab.1 hab.2.1 hab.2.2.1 hab.2.2.2
    exact ⟨g1, g2, by omega⟩
  case vc15.step.post.success.pre =>
    rename_i s0 h0 n_ kind_ a_ b_ id_ first_ q rw hh sz s1 hd sg s2 hl uf0 t3 s3 hi saved0 res0 pref cur suff hr b uf z1 saved res s4 hI rk k s5 hW uf1 s6 hroll pref2 cur2 suff2 hr2 b2 uf2 saved2 s7 hI2 rs saved3 s8 hsnap
    obtain ⟨H, hH, hsz, hmin, hqH, hcost⟩ := hd
    have hH : hh = (H : Int) := hH
    have hsz : sz = ((2 ^ H : Nat) : Int) := hsz
    have hHn : hh.toNat = H := by rw [hH, Int.toNat_natCast]
    have hH40 : H ≤ 40 := by
      rcases hmin with h | h
      · omega
      · by_contra hc
        have : 2 ^ 29 ≤ 2 ^ (H - 1) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
    obtain ⟨hgs, hM, htot, hC, hlc⟩ := hl H ⟨hsz, hH40, hqH⟩
    obtain ⟨hcur, htq⟩ := Proofs.Cpp.NearestSmaller.range_cursor' hr
    obtain ⟨K, e1, e3, e4, e5, e6⟩ := hW
    have e1' : k = (K : Int) := e1
    have hkn : k.toNat = K := by omega
    obtain ⟨hcur2, hp2⟩ := Proofs.Cpp.NearestSmaller.rangeDown_cursor hr2
    have hp2 : pref2.length ≤ K := by omega
    have hc2 : cur2 = ((K - pref2.length : Nat) : Int) := by omega
    have hnode : get sg (shr (cur + sz) cur2) = sg[(2 ^ hh.toNat + cur.toNat) / 2 ^ (k.toNat - pref2.length)]! := by
      rw [hkn, hHn, hc2, hcur, hsz, get_eq, Int.toNat_natCast]
      congr 1
      unfold shr
      rw [Int.toNat_natCast, Int.shiftRight_eq_div_pow, Nat.add_comm (2 ^ H)]
      rw [← Nat.cast_add, ← Int.natCast_ediv, Int.toNat_natCast]
    have hg := i3_start hI2 hsnap
    show I3 n st sg hh.toNat ((s3 + t3.toNat) + cur.toNat * (3 * hh.toNat + 12 + 2 * Nat.log2 n) + (9 + 2 * Nat.log2 n) * visits (fun v => (sg[v]!).size) hh.toNat cur.toNat) cur.toNat k.toNat pref2.length (set saved2 cur2 rs) [] uf2 s8
    rw [hkn] at hg ⊢
    rw [hc2]
    exact hg
  case vc16.step.post.success.post.success =>
    rename_i s0 h0 n_ kind_ a_ b_ id_ first_ q rw hh sz s1 hd sg s2 hl uf0 t3 s3 hi saved0 res0 pref cur suff hr b uf z1 saved res s4 hI rk k s5 hW uf1 s6 hroll pref2 cur2 suff2 hr2 b2 uf2 saved2 s7 hI2 rs saved3 s8 hsnap uf4 s9 hI3
    obtain ⟨H, hH, hsz, hmin, hqH, hcost⟩ := hd
    have hH : hh = (H : Int) := hH
    have hsz : sz = ((2 ^ H : Nat) : Int) := hsz
    have hHn : hh.toNat = H := by rw [hH, Int.toNat_natCast]
    have hH40 : H ≤ 40 := by
      rcases hmin with h | h
      · omega
      · by_contra hc
        have : 2 ^ 29 ≤ 2 ^ (H - 1) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
    obtain ⟨hgs, hM, htot, hC, hlc⟩ := hl H ⟨hsz, hH40, hqH⟩
    obtain ⟨hcur, htq⟩ := Proofs.Cpp.NearestSmaller.range_cursor' hr
    obtain ⟨K, e1, e3, e4, e5, e6⟩ := hW
    have e1' : k = (K : Int) := e1
    have hkn : k.toNat = K := by omega
    obtain ⟨hcur2, hp2⟩ := Proofs.Cpp.NearestSmaller.rangeDown_cursor hr2
    have hp2 : pref2.length ≤ K := by omega
    have hc2 : cur2 = ((K - pref2.length : Nat) : Int) := by omega
    have hnode : get sg (shr (cur + sz) cur2) = sg[(2 ^ hh.toNat + cur.toNat) / 2 ^ (k.toNat - pref2.length)]! := by
      rw [hkn, hHn, hc2, hcur, hsz, get_eq, Int.toNat_natCast]
      congr 1
      unfold shr
      rw [Int.toNat_natCast, Int.shiftRight_eq_div_pow, Nat.add_comm (2 ^ H)]
      rw [← Nat.cast_add, ← Int.natCast_ediv, Int.toNat_natCast]
    have hI3 : I3 n st sg hh.toNat ((s3 + t3.toNat) + cur.toNat * (3 * hh.toNat + 12 + 2 * Nat.log2 n) + (9 + 2 * Nat.log2 n) * visits (fun v => (sg[v]!).size) hh.toNat cur.toNat) cur.toNat k.toNat pref2.length saved3 (get sg (shr (cur + sz) cur2)).toList uf4 s9 := hI3
    rw [hnode] at hI3
    have := i3_end (by omega) (by omega) hI3
    show I2 n st sg hh.toNat ((s3 + t3.toNat) + cur.toNat * (3 * hh.toNat + 12 + 2 * Nat.log2 n) + (9 + 2 * Nat.log2 n) * visits (fun v => (sg[v]!).size) hh.toNat cur.toNat) cur.toNat k.toNat (pref2 ++ [cur2]).length uf4 saved3 s9
    rw [List.length_append, List.length_singleton]; exact this
  case vc18.step.post.success.post.success.pre =>
    rename_i s0 h0 n_ kind_ a_ b_ id_ first_ q rw hh sz s1 hd sg s2 hl uf0 t3 s3 hi saved0 res0 pref cur suff hr b uf z1 saved res s4 hI rk k s5 hW uf1 s6 hroll
    obtain ⟨H, hH, hsz, hmin, hqH, hcost⟩ := hd
    have hH : hh = (H : Int) := hH
    have hsz : sz = ((2 ^ H : Nat) : Int) := hsz
    have hHn : hh.toNat = H := by rw [hH, Int.toNat_natCast]
    have hH40 : H ≤ 40 := by
      rcases hmin with h | h
      · omega
      · by_contra hc
        have : 2 ^ 29 ≤ 2 ^ (H - 1) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
    obtain ⟨hgs, hM, htot, hC, hlc⟩ := hl H ⟨hsz, hH40, hqH⟩
    obtain ⟨hcur, htq⟩ := Proofs.Cpp.NearestSmaller.range_cursor' hr
    obtain ⟨K, e1, e3, e4, e5, e6⟩ := hW
    have e1' : k = (K : Int) := e1
    have hkn : k.toNat = K := by omega
    have hcn : cur.toNat = pref.length := by omega
    rw [hcn] at e4 e5
    have hI : I1 n ops st sg hh.toNat (s3 + t3.toNat) pref.length uf saved res s4 := hI
    show I2 n st sg hh.toNat ((s3 + t3.toNat) + cur.toNat * (3 * hh.toNat + 12 + 2 * Nat.log2 n) + (9 + 2 * Nat.log2 n) * visits (fun v => (sg[v]!).size) hh.toNat cur.toNat) cur.toNat k.toNat 0 uf1 saved s6
    rw [hkn, hcn]
    refine i1_roll hI e3 e5 (fun E hE => ?_)
    have hsv : get saved k = saved[K]! := by rw [e1', get_eq, Int.toNat_natCast]
    have hg := hroll E (by rw [hsv]; exact hE)
    rw [hsv] at hg
    exact ⟨hg.1, by omega⟩
  case vc19.step.post.success.post.success.post.success.isTrue.pre =>
    rename_i s0 h0 n_ kind_ a_ b_ id_ first_ q rw hh sz s1 hd sg s2 hl uf0 t3 s3 hi saved0 res0 pref cur suff hr b uf z1 saved res s4 hI rk k s5 hW uf1 s6 hroll r4 uf4 saved4 hk2 s9 hI2
    obtain ⟨hcur, htq⟩ := Proofs.Cpp.NearestSmaller.range_cursor' hr
    have hqq : q = (ops.length : Int) := hqs
    have htq : pref.length < ops.length := by omega
    have hcn : cur.toNat = pref.length := by omega
    have hkd : get st.kind_ cur = ops[pref.length]!.1 := by rw [hcur]; exact hV.hk _ htq
    obtain ⟨K, e1, e3, e4, e5, e6⟩ := hW
    have e1' : k = (K : Int) := e1
    have hkn : k.toNat = K := by omega
    have hrl : (rangeDown 0 k).length = K + 1 := by simp [rangeDown]; omega
    have hI2 : I2 n st sg hh.toNat ((s3 + t3.toNat) + cur.toNat * (3 * hh.toNat + 12 + 2 * Nat.log2 n) + (9 + 2 * Nat.log2 n) * visits (fun v => (sg[v]!).size) hh.toNat cur.toNat) cur.toNat k.toNat (rangeDown 0 k).length uf4 saved4 s9 := hI2
    rw [hrl, hkn, hcn] at hI2
    rw [hcn] at e4
    have hlt := hV.lt _ htq
    have hA : get st.a_ cur = ((min ops[pref.length]!.2.1 ops[pref.length]!.2.2 : Nat) : Int) := by rw [hcur]; exact hV.ha _ htq
    have hB : get st.b_ cur = ((max ops[pref.length]!.2.1 ops[pref.length]!.2.2 : Nat) : Int) := by rw [hcur]; exact hV.hb _ htq
    have hab : 0 ≤ get st.a_ cur ∧ get st.a_ cur < n ∧ 0 ≤ get st.b_ cur ∧ get st.b_ cur < n := by rw [hA, hB]; omega
    obtain ⟨E, g1, -⟩ := hI2
    exact ⟨trivial, E, g1, hab⟩
  case vc20.step.post.success.post.success.post.success.isTrue.post.success =>
    rename_i s0 h0 n_ kind_ a_ b_ id_ first_ q rw hh sz s1 hd sg s2 hl uf0 t3 s3 hi saved0 res0 pref cur suff hr b uf z1 saved res s4 hI rk k s5 hW uf1 s6 hroll r4 uf4 saved4 hk2 s9 hI2 r5 s10 res5 hsame
    obtain ⟨H, hH, hsz, hmin, hqH, hcost⟩ := hd
    have hH : hh = (H : Int) := hH
    have hsz : sz = ((2 ^ H : Nat) : Int) := hsz
    have hHn : hh.toNat = H := by rw [hH, Int.toNat_natCast]
    have hH40 : H ≤ 40 := by
      rcases hmin with h | h
      · omega
      · by_contra hc
        have : 2 ^ 29 ≤ 2 ^ (H - 1) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
    obtain ⟨hgs, hM, htot, hC, hlc⟩ := hl H ⟨hsz, hH40, hqH⟩
    obtain ⟨hcur, htq⟩ := Proofs.Cpp.NearestSmaller.range_cursor' hr
    have hqq : q = (ops.length : Int) := hqs
    have htq : pref.length < ops.length := by omega
    have hcn : cur.toNat = pref.length := by omega
    have hkd : get st.kind_ cur = ops[pref.length]!.1 := by rw [hcur]; exact hV.hk _ htq
    obtain ⟨K, e1, e3, e4, e5, e6⟩ := hW
    have e1' : k = (K : Int) := e1
    have hkn : k.toNat = K := by omega
    have hrl : (rangeDown 0 k).length = K + 1 := by simp [rangeDown]; omega
    have hI2 : I2 n st sg hh.toNat ((s3 + t3.toNat) + cur.toNat * (3 * hh.toNat + 12 + 2 * Nat.log2 n) + (9 + 2 * Nat.log2 n) * visits (fun v => (sg[v]!).size) hh.toNat cur.toNat) cur.toNat k.toNat (rangeDown 0 k).length uf4 saved4 s9 := hI2
    rw [hrl, hkn, hcn] at hI2
    rw [hcn] at e4
    have hlt := hV.lt _ htq
    have hA : get st.a_ cur = ((min ops[pref.length]!.2.1 ops[pref.length]!.2.2 : Nat) : Int) := by rw [hcur]; exact hV.ha _ htq
    have hB : get st.b_ cur = ((max ops[pref.length]!.2.1 ops[pref.length]!.2.2 : Nat) : Int) := by rw [hcur]; exact hV.hb _ htq
    have hab : 0 ≤ get st.a_ cur ∧ get st.a_ cur < n ∧ 0 ≤ get st.b_ cur ∧ get st.b_ cur < n := by rw [hA, hB]; omega
    have hk2 := of_decide_eq_true hk2
    have hk2 : ops[pref.length]!.1 = 2 := hkd.symm.trans hk2
    rw [hHn] at *
    obtain ⟨E, g1, g2, g3, g4⟩ := id hI2
    rw [Nat.sub_self] at g3
    obtain ⟨j1, j2⟩ := hsame E g1 hab.1 hab.2.1 hab.2.2.1 hab.2.2.2
    have hquery := query hV hM hC htq hk2 g3.lk
    rw [hcur] at j1
    obtain ⟨E0, -, -, -, hres, -⟩ := hI
    have hres : res.toList = ansTo ops pref.length := hres
    show I1 n ops st sg H (s3 + t3.toNat) (pref ++ [cur]).length uf4 saved4 (res.push r5) (s10 + 1)
    rw [List.length_append, List.length_singleton]
    refine i2_end e3 e4 (by omega) hI2 (by omega) ?_
    show (res.push r5).toList = _
    rw [ansTo_succ ops pref.length r5 (fun _ => j1.trans hquery), if_pos hk2, Array.toList_push, hres]
  case vc21.step.post.success.post.success.post.success.isFalse =>
    rename_i s0 h0 n_ kind_ a_ b_ id_ first_ q rw hh sz s1 hd sg s2 hl uf0 t3 s3 hi saved0 res0 pref cur suff hr b uf z1 saved res s4 hI rk k s5 hW uf1 s6 hroll r4 uf4 saved4 hk2 s9 hI2
    obtain ⟨H, hH, hsz, hmin, hqH, hcost⟩ := hd
    have hH : hh = (H : Int) := hH
    have hsz : sz = ((2 ^ H : Nat) : Int) := hsz
    have hHn : hh.toNat = H := by rw [hH, Int.toNat_natCast]
    have hH40 : H ≤ 40 := by
      rcases hmin with h | h
      · omega
      · by_contra hc
        have : 2 ^ 29 ≤ 2 ^ (H - 1) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
    obtain ⟨hgs, hM, htot, hC, hlc⟩ := hl H ⟨hsz, hH40, hqH⟩
    obtain ⟨hcur, htq⟩ := Proofs.Cpp.NearestSmaller.range_cursor' hr
    have hqq : q = (ops.length : Int) := hqs
    have htq : pref.length < ops.length := by omega
    have hcn : cur.toNat = pref.length := by omega
    have hkd : get st.kind_ cur = ops[pref.length]!.1 := by rw [hcur]; exact hV.hk _ htq
    obtain ⟨K, e1, e3, e4, e5, e6⟩ := hW
    have e1' : k = (K : Int) := e1
    have hkn : k.toNat = K := by omega
    have hrl : (rangeDown 0 k).length = K + 1 := by simp [rangeDown]; omega
    have hI2 : I2 n st sg hh.toNat ((s3 + t3.toNat) + cur.toNat * (3 * hh.toNat + 12 + 2 * Nat.log2 n) + (9 + 2 * Nat.log2 n) * visits (fun v => (sg[v]!).size) hh.toNat cur.toNat) cur.toNat k.toNat (rangeDown 0 k).length uf4 saved4 s9 := hI2
    rw [hrl, hkn, hcn] at hI2
    rw [hcn] at e4
    have hk2 : ¬ ops[pref.length]!.1 = 2 := fun h => hk2 (decide_eq_true (hkd.trans h))
    rw [hHn] at *
    obtain ⟨E0, -, -, -, hres, -⟩ := hI
    have hres : res.toList = ansTo ops pref.length := hres
    show I1 n ops st sg H (s3 + t3.toNat) (pref ++ [cur]).length uf4 saved4 res s9
    rw [List.length_append, List.length_singleton]
    refine i2_end e3 e4 (by omega) hI2 (by omega) ?_
    show res.toList = _
    rw [ansTo_succ ops pref.length false (fun h => absurd h hk2), if_neg hk2, hres]
  case vc23.post.success.post.success.post.success.pre =>
    rename_i s0 h0 n_ kind_ a_ b_ id_ first_ q rw hh sz s1 hd sg s2 hl uf0 t3 s3 hi saved0 res0
    obtain ⟨H, hH, hsz, hmin, hqH, hcost⟩ := hd
    have hH : hh = (H : Int) := hH
    have hsz : sz = ((2 ^ H : Nat) : Int) := hsz
    have hHn : hh.toNat = H := by rw [hH, Int.toNat_natCast]
    have hH40 : H ≤ 40 := by
      rcases hmin with h | h
      · omega
      · by_contra hc
        have : 2 ^ 29 ≤ 2 ^ (H - 1) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
    have ht3 : t3 = ((H + 1 : Nat) : Int) := by show hh + 1 = _; rw [hH]; push_cast; rfl
    have hn2 : n_ = (n : Int) := hV.nn
    refine ⟨[], by have := hi.1; rw [hn2, Int.toNat_natCast] at this; exact this, ?_, ?_, rfl, ?_⟩
    · show (replicate t3 0).size = _; rw [ht3, hHn]; simp [replicate]
    · show Ready st sg hh.toNat 0 [] (replicate t3 0); rw [ht3, hHn]; exact ready_zero
    · simp
  case vc24.post.success.post.success.post.success.post.success =>
    rename_i s0 h0 n_ kind_ a_ b_ id_ first_ q rw hh sz s1 hd sg s2 hl uf0 t3 s3 hi saved0 res0 r4 z1 res s4 hI
    obtain ⟨H, hH, hsz, hmin, hqH, hcost⟩ := hd
    have hH : hh = (H : Int) := hH
    have hsz : sz = ((2 ^ H : Nat) : Int) := hsz
    have hHn : hh.toNat = H := by rw [hH, Int.toNat_natCast]
    have hH40 : H ≤ 40 := by
      rcases hmin with h | h
      · omega
      · by_contra hc
        have : 2 ^ 29 ≤ 2 ^ (H - 1) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
    obtain ⟨hgs, hM, htot, hC, hlc⟩ := hl H ⟨hsz, hH40, hqH⟩
    have hqq : q = (ops.length : Int) := hqs
    have hrl : (range 0 q).length = ops.length := by rw [range_length, hqq]; omega
    have hI : I1 n ops st sg hh.toNat (s3 + t3.toNat) (range 0 q).length r4.1 r4.2.1 res s4 := hI
    rw [hrl, hHn] at hI
    obtain ⟨E, -, g2, -, g4, g5⟩ := hI
    have hn2 : n_ = (n : Int) := hV.nn
    have hi2 := hi.2
    rw [hn2, Int.toNat_natCast] at hi2
    have ht3 : t3.toNat = H + 1 := by show (hh + 1).toNat = _; omega
    have hsz2 : res.size ≤ ops.length := by
      rw [← Array.length_toList, g4]; unfold ansTo
      rw [List.length_map]
      exact le_trans (List.length_filter_le _ _) (by rw [List.length_range])
    refine ⟨g4, ?_⟩
    have hvis := visits_le (fun v => (sg[v]!).size) H ops.length
    have hvis : visits (fun v => (sg[v]!).size) H ops.length ≤ ops.length * (4 * (H + 1)) := le_trans hvis htot
    rw [ht3] at g5
    exact cost_final (s1 := s1) (s2 := s2) (s3 := s3) hqH hmin g5 hvis (by omega) hlc (by omega) hsz2
  all_goals simp

end Proofs.Cpp.OfflineDynamicConnectivity
