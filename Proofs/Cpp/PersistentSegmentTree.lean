import Proofs.Cpp.Gen.PersistentSegmentTree
import Proofs.Cpp.SegmentTree

/-! # `PersistentSegmentTree<M>` (library/segment_tree/persistent_segment_tree.hpp)

The monoid `M` is as in `Proofs/Cpp/SegmentTree.lean` (`Mon`, `Ops`). `Valid m st N vs` says that `st` holds the versions
`vs`, each an array of `N` values. Every member is proved for all inputs that satisfy its preconditions. -/

open Std.Do Proofs.Cpp Proofs.Cpp.Gen Proofs.Cpp.SegmentTreeMath
open Proofs.Cpp.SegmentTree (Ops)

namespace Proofs.Cpp.PersistentSegmentTree

section Math

variable {M : Type} [Inhabited M]

theorem push_lt {α : Type} [Inhabited α] (v : Array α) (x : α) {j : Nat} (h : j < v.size) : (v.push x)[j]! = v[j]! := by
  rw [getElemBang_push, if_pos h]

theorem push_eq {α : Type} [Inhabited α] (v : Array α) (x : α) {j : Nat} (h : j = v.size) : (v.push x)[j]! = x := by
  rw [getElemBang_push, if_neg (by omega), if_pos h]

/-- `node` is the root of a tree of height `d` over the values `a i`, `i / 2^d = o`. -/
def Rep (m : Mon M) (lc rc : Array Int) (val : Array M) (a : Nat → M) : Nat → Int → Nat → Prop
  | 0, node, o => 0 ≤ node ∧ node.toNat < val.size ∧ val[node.toNat]! = a o
  | d + 1, node, o => 0 ≤ node ∧ node.toNat < val.size ∧
      val[node.toNat]! = m.op val[lc[node.toNat]!.toNat]! val[rc[node.toNat]!.toNat]! ∧
      Rep m lc rc val a d lc[node.toNat]! (2 * o) ∧ Rep m lc rc val a d rc[node.toNat]! (2 * o + 1)

theorem rep_lt {m : Mon M} {lc rc : Array Int} {val : Array M} {a : Nat → M} {d : Nat} {node : Int} {o : Nat}
    (h : Rep m lc rc val a d node o) : 0 ≤ node ∧ node.toNat < val.size := by
  cases d <;> exact ⟨h.1, h.2.1⟩

theorem rep_push {m : Mon M} {lc rc : Array Int} {val : Array M} {a : Nat → M} (x y : Int) (w : M)
    (hl : lc.size = val.size) (hr : rc.size = val.size) : ∀ {d : Nat} {node : Int} {o : Nat},
    Rep m lc rc val a d node o → Rep m (lc.push x) (rc.push y) (val.push w) a d node o := by
  intro d
  induction d with
  | zero =>
    rintro node o ⟨h1, h2, h3⟩
    refine ⟨h1, by simp; omega, ?_⟩
    rw [push_lt _ _ (by omega)]; exact h3
  | succ d ih =>
    rintro node o ⟨h1, h2, h3, h4, h5⟩
    have e1 : (lc.push x)[node.toNat]! = lc[node.toNat]! := by rw [push_lt _ _ (by omega)]
    have e2 : (rc.push y)[node.toNat]! = rc[node.toNat]! := by rw [push_lt _ _ (by omega)]
    have l1 := rep_lt h4
    have l2 := rep_lt h5
    refine ⟨h1, by simp; omega, ?_, ?_, ?_⟩
    · rw [e1, e2, push_lt _ _ (by omega), push_lt _ _ (by omega), push_lt _ _ (by omega)]
      exact h3
    · rw [e1]; exact ih h4
    · rw [e2]; exact ih h5

theorem rep_congr {m : Mon M} {lc rc : Array Int} {val : Array M} {a b : Nat → M} : ∀ {d : Nat} {node : Int} {o : Nat},
    (∀ j, j / 2 ^ d = o → a j = b j) → Rep m lc rc val a d node o → Rep m lc rc val b d node o := by
  intro d
  induction d with
  | zero =>
    rintro node o h ⟨h1, h2, h3⟩
    exact ⟨h1, h2, by rw [h3]; exact h o (by simp)⟩
  | succ d ih =>
    rintro node o h ⟨h1, h2, h3, h4, h5⟩
    have e : ∀ j, j / 2 ^ (d + 1) = j / 2 ^ d / 2 := fun j => by rw [pow_succ, Nat.div_div_eq_div_mul]
    exact ⟨h1, h2, h3, ih (fun j hj => h j (by rw [e, hj]; omega)) h4, ih (fun j hj => h j (by rw [e, hj]; omega)) h5⟩

/-- The product of the values in `[l, r)`. -/
def pr (m : Mon M) (a : Nat → M) (l r : Nat) : M := rf m a l (r - l)

theorem pr_V {m : Mon M} {a : Nat → M} (ha : ∀ i, m.V (a i)) (l r : Nat) : m.V (pr m a l r) :=
  rf_V m a (l + (r - l)) (fun i _ => ha i) _ _ (le_refl _)

theorem pr_join {m : Mon M} {a : Nat → M} (ha : ∀ i, m.V (a i)) {l x r : Nat} (h1 : l ≤ x) (h2 : x ≤ r) :
    m.op (pr m a l x) (pr m a x r) = pr m a l r := by
  unfold pr
  have := rf_add m a r (fun i _ => ha i) (x - l) (r - x) l (by omega)
  rw [show x - l + (r - x) = r - l by omega, show l + (x - l) = x by omega] at this
  exact this.symm

theorem pr_one {m : Mon M} {a : Nat → M} (ha : ∀ i, m.V (a i)) (l : Nat) : pr m a l (l + 1) = a l := by
  unfold pr
  rw [show l + 1 - l = 1 by omega]; exact rf_one m a l (ha l)

theorem pr_self {m : Mon M} {a : Nat → M} (l : Nat) : pr m a l l = m.e := by
  unfold pr; rw [Nat.sub_self]; rfl

theorem rep_val {m : Mon M} {lc rc : Array Int} {val : Array M} {a : Nat → M} (ha : ∀ i, m.V (a i)) :
    ∀ {d : Nat} {node : Int} {o : Nat}, Rep m lc rc val a d node o →
    val[node.toNat]! = pr m a (o * 2 ^ d) ((o + 1) * 2 ^ d) := by
  intro d
  induction d with
  | zero =>
    rintro node o ⟨_, _, h⟩
    rw [h, pow_zero, Nat.mul_one, Nat.mul_one, pr_one ha]
  | succ d ih =>
    rintro node o ⟨_, _, h3, h4, h5⟩
    rw [h3, ih h4, ih h5]
    have e1 : 2 * o * 2 ^ d = o * 2 ^ (d + 1) := by ring
    have e2 : (2 * o + 1 + 1) * 2 ^ d = (o + 1) * 2 ^ (d + 1) := by ring
    rw [e1, e2, pr_join ha]
    · rw [← e1]; exact Nat.mul_le_mul_right _ (by omega)
    · rw [← e2]; exact Nat.mul_le_mul_right _ (by omega)

/-- Going down towards the leaf `i`. -/
theorem rep_child {m : Mon M} {lc rc : Array Int} {val : Array M} {a : Nat → M} {d : Nat} {node : Int} {i : Nat}
    (h : Rep m lc rc val a (d + 1) node (i / 2 ^ (d + 1))) :
    (i / 2 ^ d % 2 = 0 → Rep m lc rc val a d lc[node.toNat]! (i / 2 ^ d) ∧
      Rep m lc rc val a d rc[node.toNat]! (i / 2 ^ d + 1)) ∧
    (i / 2 ^ d % 2 = 1 → Rep m lc rc val a d rc[node.toNat]! (i / 2 ^ d) ∧
      Rep m lc rc val a d lc[node.toNat]! (i / 2 ^ d - 1)) := by
  obtain ⟨_, _, _, h4, h5⟩ := h
  have e : i / 2 ^ (d + 1) = i / 2 ^ d / 2 := by rw [pow_succ, Nat.div_div_eq_div_mul]
  rw [e] at h4 h5
  generalize i / 2 ^ d = q at *
  refine ⟨fun hq => ?_, fun hq => ?_⟩
  · rw [show 2 * (q / 2) = q by omega] at h4 h5
    exact ⟨h4, h5⟩
  · rw [show 2 * (q / 2) = q - 1 by omega] at h4 h5
    rw [show q - 1 + 1 = q by omega] at h5
    exact ⟨h5, h4⟩

theorem shr_nat (i d : Nat) : Cpp.shr (i : Int) (d : Int) = ((i / 2 ^ d : Nat) : Int) := by
  simp [shr, Int.shiftRight_eq_div_pow]

theorem bit_iff (i d : Nat) : Cpp.mod (Cpp.shr (i : Int) (d : Int)) 2 = 0 ↔ i / 2 ^ d % 2 = 0 := by
  rw [shr_nat]
  show ((i / 2 ^ d % 2 : Nat) : Int) = 0 ↔ _
  omega

/-- The values of a list, followed by `e`. -/
def pad (m : Mon M) (v : List M) (i : Nat) : M := if i < v.length then v[i]! else m.e

theorem pad_V {m : Mon M} {v : List M} (h : ∀ x ∈ v, m.V x) (i : Nat) : m.V (pad m v i) := by
  unfold pad
  split
  · next hi => rw [getElem!_pos v i hi]; exact h _ (List.getElem_mem _)
  · exact m.he

/-- The tree after `set(ver, i, x)`: a new node above `id` and the sibling in the old tree. -/
theorem rep_up {m : Mon M} {lc rc : Array Int} {val : Array M} {a b : Nat → M} {d : Nat} {old id : Int} {i : Nat}
    (hl : lc.size = val.size) (hr : rc.size = val.size) (hab : ∀ j, j ≠ i → a j = b j)
    (ho : Rep m lc rc val a (d + 1) old (i / 2 ^ (d + 1))) (hid : Rep m lc rc val b d id (i / 2 ^ d)) {l r : Int} {y : M}
    (hlr : (i / 2 ^ d % 2 = 0 ∧ l = id ∧ r = rc[old.toNat]!) ∨ (i / 2 ^ d % 2 = 1 ∧ l = lc[old.toNat]! ∧ r = id))
    (hy : y = m.op val[l.toNat]! val[r.toNat]!) :
    Rep m (lc.push l) (rc.push r) (val.push y) b (d + 1) (val.size : Int) (i / 2 ^ (d + 1)) := by
  have hc := rep_child ho
  have e : i / 2 ^ (d + 1) = i / 2 ^ d / 2 := by rw [pow_succ, Nat.div_div_eq_div_mul]
  have key : Rep m lc rc val b d l (2 * (i / 2 ^ (d + 1))) ∧ Rep m lc rc val b d r (2 * (i / 2 ^ (d + 1)) + 1) := by
    rw [e]
    rcases hlr with ⟨h0, rfl, rfl⟩ | ⟨h0, rfl, rfl⟩
    · rw [show 2 * (i / 2 ^ d / 2) = i / 2 ^ d by omega]
      exact ⟨hid, rep_congr (fun j hj => hab j (by rintro rfl; omega)) (hc.1 h0).2⟩
    · rw [show 2 * (i / 2 ^ d / 2) = i / 2 ^ d - 1 by omega, Nat.sub_add_cancel (Nat.pos_of_ne_zero (fun h => by rw [h] at h0; simp at h0))]
      exact ⟨rep_congr (fun j hj => hab j (by rintro rfl; omega)) (hc.2 h0).2, hid⟩
  have l1 := rep_lt key.1
  have l2 := rep_lt key.2
  have e1 : (lc.push l)[val.size]! = l := by rw [push_eq _ _ (by omega)]
  have e2 : (rc.push r)[val.size]! = r := by rw [push_eq _ _ (by omega)]
  refine ⟨by omega, by simp, ?_, ?_, ?_⟩ <;> rw [Int.toNat_natCast]
  · rw [e1, e2, push_eq _ _ rfl, push_lt _ _ (by omega), push_lt _ _ (by omega), hy]
  · rw [e1]; exact rep_push l r y hl hr key.1
  · rw [e2]; exact rep_push l r y hl hr key.2

/-- The tree of the constructor is a heap. -/
theorem rep_heap {m : Mon M} {lc rc : Array Int} {val : Array M} {a : Nat → M} {h : Nat} (hs : val.size = 2 * 2 ^ h)
    (hleaf : ∀ i < 2 ^ h, val[2 ^ h + i]! = a i)
    (hin : ∀ k, 1 ≤ k → k < 2 ^ h → lc[k]! = ((2 * k : Nat) : Int) ∧ rc[k]! = ((2 * k + 1 : Nat) : Int) ∧
      val[k]! = m.op val[2 * k]! val[2 * k + 1]!) :
    ∀ d ≤ h, ∀ o < 2 ^ (h - d), Rep m lc rc val a d ((2 ^ (h - d) + o : Nat) : Int) o := by
  intro d
  induction d with
  | zero =>
    intro _ o ho
    rw [Nat.sub_zero] at ho ⊢
    refine ⟨by omega, by rw [Int.toNat_natCast]; omega, ?_⟩
    rw [Int.toNat_natCast]; exact hleaf o ho
  | succ d ih =>
    intro hd o ho
    have e : 2 ^ (h - d) = 2 * 2 ^ (h - (d + 1)) := by
      rw [show h - d = h - (d + 1) + 1 by omega, pow_succ]; ring
    have hle : 2 * 2 ^ (h - (d + 1)) ≤ 2 ^ h := by rw [← e]; exact Nat.pow_le_pow_right (by omega) (by omega)
    have hp := Nat.one_le_two_pow (n := h - (d + 1))
    obtain ⟨i1, i2, i3⟩ := hin (2 ^ (h - (d + 1)) + o) (by omega) (by omega)
    refine ⟨by omega, by rw [Int.toNat_natCast]; omega, ?_, ?_, ?_⟩ <;> rw [Int.toNat_natCast]
    · rw [i1, i2, i3, Int.toNat_natCast, Int.toNat_natCast]
    · rw [i1, show 2 * (2 ^ (h - (d + 1)) + o) = 2 ^ (h - d) + 2 * o by rw [e]; ring]
      exact ih (by omega) (2 * o) (by omega)
    · rw [i2, show 2 * (2 ^ (h - (d + 1)) + o) + 1 = 2 ^ (h - d) + (2 * o + 1) by rw [e]; ring]
      exact ih (by omega) (2 * o + 1) (by omega)

end Math

variable {M : Type} [Inhabited M]

/-- `st` holds the versions `vs` of an array of `N` values. -/
structure Valid (m : Mon M) (st : cp.PersistentSegmentTree M) (N : Nat) (vs : List (List M)) : Prop where
  n : st.n = N
  h0 : 0 ≤ st.h
  hN : N ≤ 2 ^ st.h.toNat
  hh : st.h.toNat = 0 ∨ 2 ^ (st.h.toNat - 1) < N
  lc : st.lc.size = st.val.size
  rc : st.rc.size = st.val.size
  roots : st.roots.size = vs.length
  len : ∀ k < vs.length, vs[k]!.length = N
  vals : ∀ k < vs.length, ∀ x ∈ vs[k]!, m.V x
  rep : ∀ k < vs.length, Rep m st.lc st.rc st.val (pad m vs[k]!) st.h.toNat st.roots[k]! 0

theorem down_at {h cur : Int} {pref suff : List Int} (hr : rangeDown 0 (h - 1) = pref ++ cur :: suff) :
    ∃ d : Nat, cur = d ∧ d + pref.length + 1 = h.toNat := by
  have hl : pref.length < (rangeDown 0 (h - 1)).length := by rw [hr]; simp
  have e := congrArg (fun l => l[pref.length]?) hr
  simp only [List.getElem?_append_right (Nat.le_refl pref.length), Nat.sub_self, List.getElem?_cons_zero] at e
  simp only [rangeDown, List.length_map, List.length_range] at e hl
  rw [List.getElem?_map, List.getElem?_range hl] at e
  simp at e
  exact ⟨h.toNat - 1 - pref.length, by omega, by omega⟩

theorem down_length (h : Int) : (rangeDown 0 (h - 1)).length = h.toNat := by simp [rangeDown]

omit [Inhabited M] in
theorem Valid.ck [Inhabited M] {m : Mon M} {st : cp.PersistentSegmentTree M} {N : Nat} {vs : List (List M)}
    (hv : Valid m st N vs) {ver : Nat} (hver : ver < vs.length) :
    (decide ((0 : Int) ≤ ver) && decide ((ver : Int) < size st.roots)) = true := by
  simp [size, hv.roots, hver]

theorem Valid.ci {m : Mon M} {st : cp.PersistentSegmentTree M} {N : Nat} {vs : List (List M)}
    (hv : Valid m st N vs) {i : Nat} (hi : i < N) : (decide ((0 : Int) ≤ i) && decide ((i : Int) < st.n)) = true := by
  simp [hv.n, hi]

theorem get_spec (m : Mon M) (st : cp.PersistentSegmentTree M) (N : Nat) (vs : List (List M)) (hv : Valid m st N vs)
    (ver i : Nat) (hver : ver < vs.length) (hi : i < N) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.PersistentSegmentTree.get_ st ver i
    ⦃⇓ r c => ⌜r.1 = vs[ver]![i]! ∧ r.2 = st ∧ c = t0 + 1 + st.h.toNat⌝⦄ := by
  have hck := hv.ck hver
  have hci := hv.ci hi
  mvcgen [cp.PersistentSegmentTree.get_]
  case inv1 =>
    exact ⇓⟨xs, q⟩ c => ⌜Rep m st.lc st.rc st.val (pad m vs[ver]!) (st.h.toNat - xs.prefix.length) q
      (i / 2 ^ (st.h.toNat - xs.prefix.length)) ∧ c = t0 + 1 + xs.prefix.length⌝
  case vc1.step.isTrue =>
    rename_i pref cur suff hr b s hI hb _
    simp only [SPred.down_pure, List.length_append, List.length_singleton] at hI ⊢
    obtain ⟨d, rfl, hd⟩ := down_at hr
    have hd : d + pref.length + 1 = st.h.toNat := hd
    rw [decide_eq_true_eq, bit_iff] at hb
    rw [show st.h.toNat - pref.length = d + 1 by omega] at hI
    rw [show st.h.toNat - (pref.length + 1) = d by omega]
    exact ⟨((rep_child hI.1).1 hb).1, by omega⟩
  case vc2.step.isFalse =>
    rename_i pref cur suff hr b s hI hb _
    simp only [SPred.down_pure, List.length_append, List.length_singleton] at hI ⊢
    obtain ⟨d, rfl, hd⟩ := down_at hr
    have hd : d + pref.length + 1 = st.h.toNat := hd
    rw [decide_eq_true_eq, bit_iff] at hb
    rw [show st.h.toNat - pref.length = d + 1 by omega] at hI
    rw [show st.h.toNat - (pref.length + 1) = d by omega]
    exact ⟨((rep_child hI.1).2 (by omega)).1, by omega⟩
  case vc3.isTrue.isTrue.pre =>
    refine ⟨?_, by simp only [List.length_nil]; omega⟩
    simp only [List.length_nil, Nat.sub_zero]
    rw [Nat.div_eq_of_lt (by have := hv.hN; omega)]
    exact hv.rep ver hver
  case vc4.isTrue.isTrue.post.success =>
    rename_i q s hI
    have hI : Rep m st.lc st.rc st.val (pad m vs[ver]!) (st.h.toNat - (rangeDown 0 (st.h - 1)).length) q
      (i / 2 ^ (st.h.toNat - (rangeDown 0 (st.h - 1)).length)) ∧ s = t0 + 1 + (rangeDown 0 (st.h - 1)).length := hI
    rw [down_length, Nat.sub_self, pow_zero, Nat.div_one] at hI
    refine ⟨?_, rfl, hI.2⟩
    rw [get_eq]
    refine hI.1.2.2.trans ?_
    unfold pad
    rw [if_pos (by rw [hv.len ver hver]; exact hi)]
  all_goals simp

/-- The state of the second loop of `set`: the new tree of height `j` around the leaf `i`. -/
def Up (m : Mon M) (st : cp.PersistentSegmentTree M) (b : Nat → M) (i : Nat) (lc rc : Array Int) (val : Array M)
    (id : Int) (j : Nat) : Prop :=
  lc.size = val.size ∧ rc.size = val.size ∧ val.size = st.val.size + j + 1 ∧ Rep m lc rc val b j id (i / 2 ^ j) ∧
    ∀ f d node o, Rep m st.lc st.rc st.val f d node o → Rep m lc rc val f d node o

theorem up_init {m : Mon M} {st : cp.PersistentSegmentTree M} (hl : st.lc.size = st.val.size)
    (hr : st.rc.size = st.val.size) {b : Nat → M} {i : Nat} {x : M} (hx : b i = x) :
    Up m st b i (st.lc.push 0) (st.rc.push 0) (st.val.push x) (st.val.size : Int) 0 := by
  refine ⟨by simp [hl], by simp [hr], by simp, ⟨by omega, by simp, ?_⟩, fun f d node o h => rep_push 0 0 x hl hr h⟩
  rw [Int.toNat_natCast, push_eq _ _ rfl, pow_zero, Nat.div_one, hx]

theorem up_step {m : Mon M} {st : cp.PersistentSegmentTree M} {a b : Nat → M} {i j : Nat} {lc rc : Array Int}
    {val : Array M} {id old : Int} (hU : Up m st b i lc rc val id j) (hab : ∀ j, j ≠ i → a j = b j)
    (ho : Rep m st.lc st.rc st.val a (j + 1) old (i / 2 ^ (j + 1))) {l r : Int} {y : M}
    (hlr : (i / 2 ^ j % 2 = 0 ∧ l = id ∧ r = rc[old.toNat]!) ∨ (i / 2 ^ j % 2 = 1 ∧ l = lc[old.toNat]! ∧ r = id))
    (hy : y = m.op val[l.toNat]! val[r.toNat]!) :
    Up m st b i (lc.push l) (rc.push r) (val.push y) (val.size : Int) (j + 1) := by
  obtain ⟨h1, h2, hz, h3, h4⟩ := hU
  exact ⟨by simp [h1], by simp [h2], by rw [Array.size_push, hz]; omega, rep_up h1 h2 hab (h4 _ _ _ _ ho) h3 hlr hy,
    fun f d node o h => rep_push _ _ _ h1 h2 (h4 f d node o h)⟩

theorem up_done {m : Mon M} {st : cp.PersistentSegmentTree M} {N : Nat} {vs : List (List M)} (hv : Valid m st N vs)
    {ver i : Nat} (hver : ver < vs.length) (hi : i < N) {x : M} (hx : m.V x) {lc rc : Array Int} {val : Array M}
    {id : Int} (hU : Up m st (pad m (vs[ver]!.set i x)) i lc rc val id st.h.toNat) :
    Valid m ⟨st.n, st.h, lc, rc, val, st.roots.push id⟩ N (vs ++ [vs[ver]!.set i x]) := by
  obtain ⟨h1, h2, _, h3, h4⟩ := hU
  have g1 : ∀ k < vs.length, (vs ++ [vs[ver]!.set i x])[k]! = vs[k]! := by
    intro k hk
    rw [getElem!_pos _ k (by simp; omega), getElem!_pos _ k hk, List.getElem_append_left]
  have g2 : (vs ++ [vs[ver]!.set i x])[vs.length]! = vs[ver]!.set i x := by
    rw [getElem!_pos _ _ (by simp)]; simp
  have hs := hv.roots
  have hk : ∀ k, k < (vs ++ [vs[ver]!.set i x]).length → k < vs.length ∨ k = vs.length := by
    intro k hk; simp at hk; omega
  refine ⟨hv.n, hv.h0, hv.hN, hv.hh, h1, h2, by simp [hs], fun k hk' => ?_, fun k hk' => ?_, fun k hk' => ?_⟩
  · rcases hk k hk' with h | rfl
    · rw [g1 k h]; exact hv.len k h
    · rw [g2, List.length_set]; exact hv.len ver hver
  · rcases hk k hk' with h | rfl
    · rw [g1 k h]; exact hv.vals k h
    · rw [g2]; intro y hy
      rcases List.mem_or_eq_of_mem_set hy with h | rfl
      · exact hv.vals ver hver y h
      · exact hx
  · rcases hk k hk' with h | rfl
    · rw [g1 k h]
      show Rep m lc rc val _ st.h.toNat (st.roots.push id)[k]! 0
      rw [push_lt _ _ (by omega)]
      exact h4 _ _ _ _ (hv.rep k h)
    · rw [g2]
      show Rep m lc rc val _ st.h.toNat (st.roots.push id)[vs.length]! 0
      rw [push_eq _ _ (by omega)]
      rwa [Nat.div_eq_of_lt (by have := hv.hN; omega)] at h3

theorem pad_set {m : Mon M} {v : List M} {i : Nat} (hi : i < v.length) (x : M) :
    pad m (v.set i x) i = x ∧ ∀ j, j ≠ i → pad m v j = pad m (v.set i x) j := by
  refine ⟨?_, fun j hj => ?_⟩
  · unfold pad
    rw [List.length_set, if_pos hi, getElem!_pos _ i (by simpa using hi)]; simp
  · unfold pad
    rw [List.length_set]
    split
    · next h => rw [getElem!_pos v j h, getElem!_pos _ j (by simpa using h), List.getElem_set_ne (by omega)]
    · rfl

theorem set_spec [Cpp.AdlCall2 "op" M M M] [Cpp.StaticCall "e" M M] (m : Mon M) (cE cOp : Nat) (hO : Ops m cE cOp)
    (st : cp.PersistentSegmentTree M) (N : Nat) (vs : List (List M)) (hv : Valid m st N vs)
    (ver i : Nat) (hver : ver < vs.length) (hi : i < N) (x : M) (hx : m.V x) (hN : N ≤ 2 ^ 29) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.PersistentSegmentTree.set_ st ver i x
    ⦃⇓ r c => ⌜r.1 = vs.length ∧ Valid m r.2 N (vs ++ [vs[ver]!.set i x]) ∧
      r.2.h = st.h ∧ r.2.val.size = st.val.size + st.h.toNat + 1 ∧ c = t0 + 6 + (6 + cOp) * st.h.toNat⌝⦄ := by
  have hOp : ∀ a b, ∀ {Q : PostCond M PS}, ⦃fun t => Q.1 (m.op a b) (t + cOp)⦄
        (Cpp.AdlCall2.call (name := "op") (A := M) (B := M) (R := M) a b) ⦃Q⦄ := hO.op
  have hck := hv.ck hver
  have hci := hv.ci hi
  have hps := pad_set (m := m) (v := vs[ver]!) (i := i) (by rw [hv.len ver hver]; exact hi) x
  have hh30 : st.h.toNat ≤ 30 := by
    rcases hv.hh with h | h
    · omega
    · by_contra hc
      have : 2 ^ 30 ≤ 2 ^ (st.h.toNat - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
  have hh0 := hv.h0
  mvcgen [cp.PersistentSegmentTree.set_, hOp]
  case inv1 =>
    exact ⇓⟨xs, q⟩ c => ⌜q.1.size = xs.prefix.length ∧ (∀ s < xs.prefix.length,
        Rep m st.lc st.rc st.val (pad m vs[ver]!) (st.h.toNat - s) q.1[s]! (i / 2 ^ (st.h.toNat - s))) ∧
      Rep m st.lc st.rc st.val (pad m vs[ver]!) (st.h.toNat - xs.prefix.length) q.2
        (i / 2 ^ (st.h.toNat - xs.prefix.length)) ∧ c = t0 + 1 + 2 * xs.prefix.length⌝
  case vc1.step.isTrue =>
    rename_i pref cur suff hr b path cu s hI path2 hb _
    simp only [SPred.down_pure, List.length_append, List.length_singleton] at hI ⊢
    obtain ⟨d, rfl, hd⟩ := down_at hr
    have hd : d + pref.length + 1 = st.h.toNat := hd
    rw [decide_eq_true_eq, bit_iff] at hb
    obtain ⟨i1, i2, i3, i4⟩ := hI
    refine ⟨by simp only [path2, Array.size_push]; exact congrArg (· + 1) i1, fun s hs => ?_, ?_, by omega⟩
    · by_cases e : s = pref.length
      · simp only [path2]
        rw [push_eq _ _ (by rw [i1]; exact e), e]; exact i3
      · simp only [path2]
        rw [push_lt _ _ (by rw [i1]; omega)]; exact i2 s (by omega)
    · rw [show st.h.toNat - pref.length = d + 1 by omega] at i3
      rw [show st.h.toNat - (pref.length + 1) = d by omega]
      exact ((rep_child i3).1 hb).1
  case vc2.step.isFalse =>
    rename_i pref cur suff hr b path cu s hI path2 hb _
    simp only [SPred.down_pure, List.length_append, List.length_singleton] at hI ⊢
    obtain ⟨d, rfl, hd⟩ := down_at hr
    have hd : d + pref.length + 1 = st.h.toNat := hd
    rw [decide_eq_true_eq, bit_iff] at hb
    obtain ⟨i1, i2, i3, i4⟩ := hI
    refine ⟨by simp only [path2, Array.size_push]; exact congrArg (· + 1) i1, fun s hs => ?_, ?_, by omega⟩
    · by_cases e : s = pref.length
      · simp only [path2]
        rw [push_eq _ _ (by rw [i1]; exact e), e]; exact i3
      · simp only [path2]
        rw [push_lt _ _ (by rw [i1]; omega)]; exact i2 s (by omega)
    · rw [show st.h.toNat - pref.length = d + 1 by omega] at i3
      rw [show st.h.toNat - (pref.length + 1) = d by omega]
      exact ((rep_child i3).2 (by omega)).1
  case vc3.isTrue.isTrue.pre =>
    refine ⟨rfl, fun s hs => absurd hs (by simp), ?_, by simp only [List.length_nil]; omega⟩
    simp only [List.length_nil, Nat.sub_zero]
    rw [Nat.div_eq_of_lt (by have := hv.hN; omega)]
    exact hv.rep ver hver
  case vc4.inv =>
    exact ⟨fun q c => ⌜∃ j : Nat, j ≤ st.h.toNat ∧ q.2.2.2.2 = j ∧
        Up m st (pad m (vs[ver]!.set i x)) i q.1 q.2.1 q.2.2.1 q.2.2.2.1 j ∧
        c = t0 + 4 + 2 * st.h.toNat + j * (4 + cOp)⌝,
      fun q c => ⌜Up m st (pad m (vs[ver]!.set i x)) i q.1 q.2.1 q.2.2.1 q.2.2.2.1 st.h.toNat ∧
        c = t0 + 5 + 2 * st.h.toNat + st.h.toNat * (4 + cOp)⌝, fun q => (st.h - q.2.2.2.2).toNat⟩
  case vc5.step.isTrue =>
    rename_i q lc1 ss1 rc1 ss2 val1 ss3 id1 d1 s hI hd
    obtain ⟨j, hj, hd1, hU, hc⟩ := hI
    have hd1 : d1 = j := hd1
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hd
    have hd : ¬ d1 < st.h := hd
    have : j = st.h.toNat := by omega
    subst this
    exact ⟨hU, by omega⟩
  case vc6.step.isFalse.isTrue =>
    rename_i path0 cur0 r path id0 s0 hP lc0 rc0 val0 q lc1 ss1 rc1 ss2 val1 ss3 id1 d1 s hI hd old jp hb r1 id2 y lc2 rc2 val2 d2
    obtain ⟨j, hj, hd1, hU, hc⟩ := hI
    have hd1 : d1 = j := hd1
    simp only [Bool.not_eq_true', Bool.not_eq_false, decide_eq_true_eq] at hd
    have hd : d1 < st.h := hd
    rw [decide_eq_true_eq, hd1, bit_iff] at hb
    have ho : Rep m st.lc st.rc st.val (pad m vs[ver]!) (j + 1) old (i / 2 ^ (j + 1)) := by
      have := hP.2.1 (st.h.toNat - 1 - j) (by
        show _ < (rangeDown 0 (st.h - 1)).length
        rw [down_length]; omega)
      rw [show st.h.toNat - (st.h.toNat - 1 - j) = j + 1 by omega] at this
      have e : old = r.1[st.h.toNat - 1 - j]! := by
        show r.1[(st.h - 1 - d1).toNat]! = _
        rw [show (st.h - 1 - d1).toNat = st.h.toNat - 1 - j by omega]
      rw [e]; exact this
    refine ⟨⟨j + 1, by omega, by simp only [d2, hd1]; push_cast; rfl,
      up_step hU hps.2 ho (Or.inl ⟨hb, rfl, rfl⟩) rfl, ?_⟩, ?_⟩
    · rw [Nat.add_mul]; omega
    · show (st.h - d2).toNat < (st.h - d1).toNat
      simp only [d2]; omega
  case vc7.step.isFalse.isFalse =>
    rename_i path0 cur0 r path id0 s0 hP lc0 rc0 val0 q lc1 ss1 rc1 ss2 val1 ss3 id1 d1 s hI hd old jp hb r1 id2 y lc2 rc2 val2 d2
    obtain ⟨j, hj, hd1, hU, hc⟩ := hI
    have hd1 : d1 = j := hd1
    simp only [Bool.not_eq_true', Bool.not_eq_false, decide_eq_true_eq] at hd
    have hd : d1 < st.h := hd
    rw [decide_eq_true_eq, hd1, bit_iff] at hb
    have ho : Rep m st.lc st.rc st.val (pad m vs[ver]!) (j + 1) old (i / 2 ^ (j + 1)) := by
      have := hP.2.1 (st.h.toNat - 1 - j) (by
        show _ < (rangeDown 0 (st.h - 1)).length
        rw [down_length]; omega)
      rw [show st.h.toNat - (st.h.toNat - 1 - j) = j + 1 by omega] at this
      have e : old = r.1[st.h.toNat - 1 - j]! := by
        show r.1[(st.h - 1 - d1).toNat]! = _
        rw [show (st.h - 1 - d1).toNat = st.h.toNat - 1 - j by omega]
      rw [e]; exact this
    refine ⟨⟨j + 1, by omega, by simp only [d2, hd1]; push_cast; rfl,
      up_step hU hps.2 ho (Or.inr ⟨by omega, rfl, rfl⟩) rfl, ?_⟩, ?_⟩
    · rw [Nat.add_mul]; omega
    · show (st.h - d2).toNat < (st.h - d1).toNat
      simp only [d2]; omega
  case vc8.isTrue.isTrue.post.success.pre =>
    rename_i path0 cur0 r path id0 s0 hP lc0 rc0 val0
    have hc : s0 = t0 + 1 + 2 * (rangeDown 0 (st.h - 1)).length := hP.2.2.2
    rw [down_length] at hc
    refine ⟨⟨0, by omega, rfl, up_init hv.lc hv.rc hps.1, by omega⟩, ?_⟩
    show (st.h - 0).toNat < 2 ^ 64
    omega
  case vc9.isTrue.isTrue.post.success.post.success =>
    rename_i hd roots2
    refine ⟨by simp +zetaDelta [size, hv.roots], up_done hv hver hi hx hd.1, rfl, hd.1.2.2.1, ?_⟩
    have := hd.2
    have e : (6 + cOp) * st.h.toNat = 2 * st.h.toNat + st.h.toNat * (4 + cOp) := by ring
    omega
  all_goals simp

theorem rf_pad {m : Mon M} {v : List M} {l r : Nat} (hl : l ≤ r) (hr : r ≤ v.length) :
    pr m (pad m v) l r = rf m (fun i => v[i]!) l (r - l) := by
  unfold pr
  refine rf_congr m _ _ _ _ (fun j _ h => ?_)
  unfold pad
  rw [if_pos (by omega)]

/-- The left part of `product`: `x` is the product between the block of `l` and `mid`. -/
def PL (m : Mon M) (st : cp.PersistentSegmentTree M) (A : Nat → M) (l mid e : Nat) (a : Int) (x : M) : Prop :=
  Rep m st.lc st.rc st.val A e a (l / 2 ^ e) ∧ (l / 2 ^ e + 1) * 2 ^ e ≤ mid ∧ x = pr m A ((l / 2 ^ e + 1) * 2 ^ e) mid

/-- The right part of `product`: `y` is the product between `mid` and the block of `t`. -/
def PR (m : Mon M) (st : cp.PersistentSegmentTree M) (A : Nat → M) (t mid e : Nat) (b : Int) (y : M) : Prop :=
  Rep m st.lc st.rc st.val A e b (t / 2 ^ e) ∧ mid ≤ t / 2 ^ e * 2 ^ e ∧ y = pr m A mid (t / 2 ^ e * 2 ^ e)

theorem div_bit (i e : Nat) : i / 2 ^ (e + 1) = i / 2 ^ e / 2 := by rw [pow_succ, Nat.div_div_eq_div_mul]

theorem odd_sub (q : Nat) (h : q % 2 = 1) : q - 1 = q / 2 * 2 ∧ q - 1 + 1 = q := by omega

theorem pl_step0 {m : Mon M} {st : cp.PersistentSegmentTree M} {A : Nat → M} (hA : ∀ i, m.V (A i)) {l mid e : Nat}
    {a : Int} {x : M} (h : PL m st A l mid (e + 1) a x) (hb : l / 2 ^ e % 2 = 0) :
    PL m st A l mid e st.lc[a.toNat]! (m.op st.val[st.rc[a.toNat]!.toNat]! x) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hc := (rep_child h1).1 hb
  have ex : (l / 2 ^ (e + 1) + 1) * 2 ^ (e + 1) = (l / 2 ^ e + 1 + 1) * 2 ^ e := by
    rw [div_bit, show l / 2 ^ e + 1 + 1 = (l / 2 ^ e / 2 + 1) * 2 by omega, pow_succ]; ring
  rw [ex] at h2 h3
  have hle : (l / 2 ^ e + 1) * 2 ^ e ≤ (l / 2 ^ e + 1 + 1) * 2 ^ e := Nat.mul_le_mul_right _ (by omega)
  refine ⟨hc.1, hle.trans h2, ?_⟩
  rw [rep_val hA hc.2, h3, pr_join hA hle h2]

theorem pl_step1 {m : Mon M} {st : cp.PersistentSegmentTree M} {A : Nat → M} {l mid e : Nat}
    {a : Int} {x : M} (h : PL m st A l mid (e + 1) a x) (hb : l / 2 ^ e % 2 = 1) :
    PL m st A l mid e st.rc[a.toNat]! x := by
  obtain ⟨h1, h2, h3⟩ := h
  have hc := (rep_child h1).2 hb
  have ex : (l / 2 ^ (e + 1) + 1) * 2 ^ (e + 1) = (l / 2 ^ e + 1) * 2 ^ e := by
    rw [div_bit, show l / 2 ^ e + 1 = (l / 2 ^ e / 2 + 1) * 2 by omega, pow_succ]; ring
  rw [ex] at h2 h3
  exact ⟨hc.1, h2, h3⟩

theorem pr_step0 {m : Mon M} {st : cp.PersistentSegmentTree M} {A : Nat → M} {t mid e : Nat}
    {b : Int} {y : M} (h : PR m st A t mid (e + 1) b y) (hb : t / 2 ^ e % 2 = 0) :
    PR m st A t mid e st.lc[b.toNat]! y := by
  obtain ⟨h1, h2, h3⟩ := h
  have hc := (rep_child h1).1 hb
  have ex : t / 2 ^ (e + 1) * 2 ^ (e + 1) = t / 2 ^ e * 2 ^ e := by
    rw [div_bit, pow_succ]
    conv_rhs => rw [show t / 2 ^ e = t / 2 ^ e / 2 * 2 by omega]
    ring
  rw [ex] at h2 h3
  exact ⟨hc.1, h2, h3⟩

theorem pr_step1 {m : Mon M} {st : cp.PersistentSegmentTree M} {A : Nat → M} (hA : ∀ i, m.V (A i)) {t mid e : Nat}
    {b : Int} {y : M} (h : PR m st A t mid (e + 1) b y) (hb : t / 2 ^ e % 2 = 1) :
    PR m st A t mid e st.rc[b.toNat]! (m.op y st.val[st.lc[b.toNat]!.toNat]!) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hc := (rep_child h1).2 hb
  have ex : t / 2 ^ (e + 1) * 2 ^ (e + 1) = (t / 2 ^ e - 1) * 2 ^ e := by
    rw [div_bit, pow_succ, (odd_sub _ hb).1]
    ring
  rw [ex] at h2 h3
  have hle : (t / 2 ^ e - 1) * 2 ^ e ≤ t / 2 ^ e * 2 ^ e := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  refine ⟨hc.1, h2.trans hle, ?_⟩
  have hv := rep_val hA hc.2
  rw [(odd_sub _ hb).2] at hv
  rw [hv, h3, pr_join hA h2 hle]

/-- The split: `l` is in the left half and `t` in the right half. -/
theorem split_init {m : Mon M} {st : cp.PersistentSegmentTree M} {A : Nat → M} {l t e : Nat} {cur : Int}
    (hR : Rep m st.lc st.rc st.val A (e + 1) cur (l / 2 ^ (e + 1))) (heq : l / 2 ^ (e + 1) = t / 2 ^ (e + 1)) (hlt : l ≤ t)
    (hne : l / 2 ^ e ≠ t / 2 ^ e) :
    PL m st A l (t / 2 ^ e * 2 ^ e) e st.lc[cur.toNat]! m.e ∧ PR m st A t (t / 2 ^ e * 2 ^ e) e st.rc[cur.toNat]! m.e := by
  have hle : l / 2 ^ e ≤ t / 2 ^ e := Nat.div_le_div_right hlt
  have h1 := div_bit l e
  have h2 := div_bit t e
  have e1 : l / 2 ^ e + 1 = t / 2 ^ e := by omega
  have hl := (rep_child hR).1 (by omega)
  rw [heq] at hR
  have ht := (rep_child hR).2 (by omega)
  refine ⟨⟨hl.1, by rw [e1], by rw [e1, pr_self]⟩, ⟨ht.1, le_refl _, by rw [pr_self]⟩⟩

theorem split_done {m : Mon M} {st : cp.PersistentSegmentTree M} {A : Nat → M} (hA : ∀ i, m.V (A i)) {l t mid : Nat}
    {a b : Int} {x y : M} (hL : PL m st A l mid 0 a x) (hR : PR m st A t mid 0 b y) :
    m.op (m.op st.val[a.toNat]! x) (m.op y st.val[b.toNat]!) = pr m A l (t + 1) := by
  obtain ⟨h1, h2, h3⟩ := hL
  obtain ⟨g1, g2, g3⟩ := hR
  have v1 := rep_val hA h1
  have v2 := rep_val hA g1
  simp only [pow_zero, Nat.div_one, Nat.mul_one] at *
  rw [v1, v2, h3, g3, pr_join hA (by omega) h2, pr_join hA g2 (by omega), pr_join hA (by omega) (by omega)]

theorem product_spec [Cpp.AdlCall2 "op" M M M] [Cpp.StaticCall "e" M M] (m : Mon M) (cE cOp : Nat) (hO : Ops m cE cOp)
    (st : cp.PersistentSegmentTree M) (N : Nat) (vs : List (List M)) (hv : Valid m st N vs)
    (ver l r : Nat) (hver : ver < vs.length) (hl : l ≤ r) (hr : r ≤ N) (hN : N ≤ 2 ^ 29) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.PersistentSegmentTree.product st ver l r
    ⦃⇓ q c => ⌜q.1 = rf m (fun i => vs[ver]![i]!) l (r - l) ∧ q.2 = st ∧
      c ≤ t0 + 3 + 2 * cE + 3 * cOp + (2 + 2 * cOp) * st.h.toNat⌝⦄ := by
  have hE : ∀ {Q : PostCond M PS}, ⦃fun t => Q.1 m.e (t + cE)⦄
      (Cpp.StaticCall.call (name := "e") (T := M) (R := M)) ⦃Q⦄ := hO.e
  have hOp : ∀ a b, ∀ {Q : PostCond M PS}, ⦃fun t => Q.1 (m.op a b) (t + cOp)⦄
        (Cpp.AdlCall2.call (name := "op") (A := M) (B := M) (R := M) a b) ⦃Q⦄ := hO.op
  have hck := hv.ck hver
  have hcl : (decide ((0 : Int) ≤ l) && decide ((l : Int) ≤ r) && decide ((r : Int) ≤ st.n)) = true := by
    simp [hv.n, hl, hr]
  have hA : ∀ i, m.V (pad m vs[ver]! i) := pad_V (hv.vals ver hver)
  have hh0 := hv.h0
  have hh30 : st.h.toNat ≤ 30 := by
    rcases hv.hh with h | h
    · omega
    · by_contra hc
      have : 2 ^ 30 ≤ 2 ^ (st.h.toNat - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
  have hres : pr m (pad m vs[ver]!) l r = rf m (fun i => vs[ver]![i]!) l (r - l) :=
    rf_pad hl (by rw [hv.len ver hver]; exact hr)
  mvcgen [cp.PersistentSegmentTree.product, hE, hOp]
  case inv1 =>
    rename_i q cur d hd0 a b s hd x y
    exact ⇓⟨xs, p⟩ c => ⌜PL m st (pad m vs[ver]!) l ((r - 1) / 2 ^ (d - 1).toNat * 2 ^ (d - 1).toNat)
        ((d - 1).toNat - xs.prefix.length) p.1 p.2.2.1 ∧
      PR m st (pad m vs[ver]!) (r - 1) ((r - 1) / 2 ^ (d - 1).toNat * 2 ^ (d - 1).toNat)
        ((d - 1).toNat - xs.prefix.length) p.2.1 p.2.2.2 ∧
      c ≤ s + 2 * cE + xs.prefix.length * (1 + 2 * cOp)⌝
  case vc1.isTrue.isTrue.isTrue =>
    rename_i h
    rw [decide_eq_true_eq] at h
    have h : l = r := by omega
    subst h
    exact ⟨by rw [Nat.sub_self]; rfl, rfl, by omega⟩
  case vc2.inv =>
    exact ⟨fun p c => ⌜∃ k : Nat, k ≤ st.h.toNat ∧ p.2 = k ∧
        Rep m st.lc st.rc st.val (pad m vs[ver]!) k p.1 (l / 2 ^ k) ∧ l / 2 ^ k = (r - 1) / 2 ^ k ∧
        c + k = t0 + 1 + st.h.toNat⌝,
      fun p c => ⌜∃ k : Nat, k ≤ st.h.toNat ∧ p.2 = k ∧
        Rep m st.lc st.rc st.val (pad m vs[ver]!) k p.1 (l / 2 ^ k) ∧ l / 2 ^ k = (r - 1) / 2 ^ k ∧
        (0 < k → l / 2 ^ (k - 1) ≠ (r - 1) / 2 ^ (k - 1)) ∧ c + k = t0 + 2 + st.h.toNat⌝, fun p => p.2.toNat⟩
  case vc3.step.isTrue =>
    rename_i hlr t cur0 p cur d s hI hd
    obtain ⟨k, hk, hdk, hR, heq, hc⟩ := hI
    have hdk : d = k := hdk
    rw [decide_eq_true_eq] at hlr
    have ht : t = ((r - 1 : Nat) : Int) := by simp only [t]; omega
    refine ⟨k, hk, hdk, hR, heq, fun h0 he => ?_, by omega⟩
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not] at hd
    rw [hdk, ht, show (k : Int) - 1 = ((k - 1 : Nat) : Int) by omega, shr_nat, shr_nat] at hd
    rw [he] at hd
    omega
  case vc4.step.isFalse.isTrue =>
    rename_i hlr t cur0 p cur d s hI hd d2 hb cur2
    obtain ⟨k, hk, hdk, hR, heq, hc⟩ := hI
    have hdk : d = k := hdk
    rw [decide_eq_true_eq] at hlr
    have ht : t = ((r - 1 : Nat) : Int) := by simp only [t]; omega
    simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at hd
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hd2 : d2 = (k : Int) := by simp only [d2, hdk]; push_cast; ring
    rw [hdk, ht, show ((k + 1 : Nat) : Int) - 1 = (k : Int) by push_cast; ring, shr_nat, shr_nat] at hd
    rw [decide_eq_true_eq, hd2, bit_iff] at hb
    refine ⟨⟨k, by omega, hd2, ((rep_child hR).1 hb).1, by omega, by omega⟩, ?_⟩
    show d2.toNat < d.toNat
    omega
  case vc5.step.isFalse.isFalse =>
    rename_i hlr t cur0 p cur d s hI hd d2 hb cur2
    obtain ⟨k, hk, hdk, hR, heq, hc⟩ := hI
    have hdk : d = k := hdk
    rw [decide_eq_true_eq] at hlr
    have ht : t = ((r - 1 : Nat) : Int) := by simp only [t]; omega
    simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at hd
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hd2 : d2 = (k : Int) := by simp only [d2, hdk]; push_cast; ring
    rw [hdk, ht, show ((k + 1 : Nat) : Int) - 1 = (k : Int) by push_cast; ring, shr_nat, shr_nat] at hd
    rw [decide_eq_true_eq, hd2, bit_iff] at hb
    refine ⟨⟨k, by omega, hd2, ((rep_child hR).2 (by omega)).1, by omega, by omega⟩, ?_⟩
    show d2.toNat < d.toNat
    omega
  case vc6.isTrue.isTrue.isFalse.pre =>
    have hNh := hv.hN
    refine ⟨⟨st.h.toNat, le_refl _, by simp +zetaDelta [hh0], ?_, ?_, by omega⟩, ?_⟩
    · rw [Nat.div_eq_of_lt (by rename_i h _ _; rw [decide_eq_true_eq] at h; omega)]
      exact hv.rep ver hver
    · rename_i h _ _
      rw [decide_eq_true_eq] at h
      rw [Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)]
    · show st.h.toNat < 2 ^ 64
      omega
  case vc7.isTrue.isTrue.isFalse.post.success.isTrue =>
    rename_i hlr t cur0 p cur d hd s hI
    obtain ⟨k, hk, hdk, hR, heq, _, hc⟩ := hI
    have hdk : d = k := hdk
    rw [decide_eq_true_eq] at hlr hd
    have k0 : k = 0 := by omega
    subst k0
    rw [pow_zero, Nat.div_one, Nat.div_one] at heq
    refine ⟨?_, rfl, ?_⟩
    · rw [← hres]
      refine (rep_val hA hR).trans ?_
      rw [pow_zero, Nat.div_one, Nat.mul_one, Nat.mul_one, show l + 1 = r by omega]
    · have e : (2 + 2 * cOp) * st.h.toNat = 2 * st.h.toNat + 2 * cOp * st.h.toNat := by ring
      omega
  case vc8.step.isTrue.isTrue =>
    rename_i hlr t cur0 q cur d hd0 a b s hd x y pref cu suff hr2 p a1 ss1 b1 ss2 x1 y1 s1 hI jp hb1 x2 a2 hb2 b2
    simp only [SPred.down_pure, List.length_append, List.length_singleton] at hI ⊢
    obtain ⟨dd, rfl, hdd⟩ := down_at (h := d - 1) (by rw [show d - 1 - 1 = d - 2 by omega]; exact hr2)
    obtain ⟨i1, i2, i3⟩ := hI
    rw [decide_eq_true_eq] at hlr hb1 hb2
    have ht : t = ((r - 1 : Nat) : Int) := by simp only [t]; omega
    rw [ht, bit_iff] at hb2
    rw [bit_iff] at hb1
    rw [show (d - 1).toNat - pref.length = dd + 1 by omega] at i1 i2
    rw [show (d - 1).toNat - (pref.length + 1) = dd by omega]
    have i3 : s1 ≤ s + 2 * cE + pref.length * (1 + 2 * cOp) := i3
    refine ⟨pl_step0 hA i1 hb1, pr_step0 i2 hb2, ?_⟩
    rw [Nat.add_mul]; omega
  case vc9.step.isTrue.isFalse =>
    rename_i hlr t cur0 q cur d hd0 a b s hd x y pref cu suff hr2 p a1 ss1 b1 ss2 x1 y1 s1 hI jp hb1 x2 a2 hb2 y2 b2
    simp only [SPred.down_pure, List.length_append, List.length_singleton] at hI ⊢
    obtain ⟨dd, rfl, hdd⟩ := down_at (h := d - 1) (by rw [show d - 1 - 1 = d - 2 by omega]; exact hr2)
    obtain ⟨i1, i2, i3⟩ := hI
    rw [decide_eq_true_eq] at hlr hb1 hb2
    have ht : t = ((r - 1 : Nat) : Int) := by simp only [t]; omega
    rw [ht, bit_iff] at hb2
    rw [bit_iff] at hb1
    rw [show (d - 1).toNat - pref.length = dd + 1 by omega] at i1 i2
    rw [show (d - 1).toNat - (pref.length + 1) = dd by omega]
    have i3 : s1 ≤ s + 2 * cE + pref.length * (1 + 2 * cOp) := i3
    refine ⟨pl_step0 hA i1 hb1, pr_step1 hA i2 (by omega), ?_⟩
    rw [Nat.add_mul]; omega
  case vc10.step.isFalse.isTrue =>
    rename_i hlr t cur0 q cur d hd0 a b s hd x y pref cu suff hr2 p a1 ss1 b1 ss2 x1 y1 s1 hI jp hb1 a2 hb2 b2
    simp only [SPred.down_pure, List.length_append, List.length_singleton] at hI ⊢
    obtain ⟨dd, rfl, hdd⟩ := down_at (h := d - 1) (by rw [show d - 1 - 1 = d - 2 by omega]; exact hr2)
    obtain ⟨i1, i2, i3⟩ := hI
    rw [decide_eq_true_eq] at hlr hb1 hb2
    have ht : t = ((r - 1 : Nat) : Int) := by simp only [t]; omega
    rw [ht, bit_iff] at hb2
    rw [bit_iff] at hb1
    rw [show (d - 1).toNat - pref.length = dd + 1 by omega] at i1 i2
    rw [show (d - 1).toNat - (pref.length + 1) = dd by omega]
    have i3 : s1 ≤ s + 2 * cE + pref.length * (1 + 2 * cOp) := i3
    refine ⟨pl_step1 i1 (by omega), pr_step0 i2 hb2, ?_⟩
    rw [Nat.add_mul]; omega
  case vc11.step.isFalse.isFalse =>
    rename_i hlr t cur0 q cur d hd0 a b s hd x y pref cu suff hr2 p a1 ss1 b1 ss2 x1 y1 s1 hI jp hb1 a2 hb2 y2 b2
    simp only [SPred.down_pure, List.length_append, List.length_singleton] at hI ⊢
    obtain ⟨dd, rfl, hdd⟩ := down_at (h := d - 1) (by rw [show d - 1 - 1 = d - 2 by omega]; exact hr2)
    obtain ⟨i1, i2, i3⟩ := hI
    rw [decide_eq_true_eq] at hlr hb1 hb2
    have ht : t = ((r - 1 : Nat) : Int) := by simp only [t]; omega
    rw [ht, bit_iff] at hb2
    rw [bit_iff] at hb1
    rw [show (d - 1).toNat - pref.length = dd + 1 by omega] at i1 i2
    rw [show (d - 1).toNat - (pref.length + 1) = dd by omega]
    have i3 : s1 ≤ s + 2 * cE + pref.length * (1 + 2 * cOp) := i3
    refine ⟨pl_step1 i1 (by omega), pr_step1 hA i2 (by omega), ?_⟩
    rw [Nat.add_mul]; omega
  case vc12.isTrue.isTrue.isFalse.post.success.isFalse.pre =>
    rename_i hlr t cur0 q cur d hd0 a b s hd x y
    obtain ⟨k, hk, hdk, hR, heq, hne, hc⟩ := hd
    have hdk : d = k := hdk
    rw [decide_eq_true_eq] at hlr hd0
    obtain ⟨e, rfl⟩ : ∃ e, k = e + 1 := ⟨k - 1, by omega⟩
    have he : (d - 1).toNat = e := by omega
    have hsp := split_init hR heq (by omega) (hne (by omega))
    simp only [he, List.length_nil, Nat.sub_zero]
    exact ⟨hsp.1, hsp.2, by omega⟩
  case vc13.isTrue.isTrue.isFalse.post.success.isFalse.post.success =>
    rename_i hlr t cur0 q cur d hd0 a b s hd x y p a1 ss1 b1 ss2 x1 y1 s1 hI x2 y2
    obtain ⟨k, hk, hdk, hR, heq, hne, hc⟩ := hd
    have hdk : d = k := hdk
    rw [decide_eq_true_eq] at hlr hd0
    obtain ⟨i1, i2, i3⟩ := hI
    have hlen : (rangeDown 0 (d - 2)).length = (d - 1).toNat := by
      rw [show d - 2 = d - 1 - 1 by omega, down_length]
    simp only [hlen, Nat.sub_self] at i1 i2 i3
    refine ⟨?_, rfl, ?_⟩
    · rw [← hres]
      refine (split_done hA i1 i2).trans ?_
      rw [show r - 1 + 1 = r by omega]
    · have e1 : (d - 1).toNat + 1 = k := by omega
      have e2 : (d - 1).toNat * (1 + 2 * cOp) ≤ k * (1 + 2 * cOp) := Nat.mul_le_mul_right _ (by omega)
      have e3 : k * (1 + 2 * cOp) ≤ st.h.toNat * (1 + 2 * cOp) := Nat.mul_le_mul_right _ hk
      have e4 : (2 + 2 * cOp) * st.h.toNat = st.h.toNat + st.h.toNat * (1 + 2 * cOp) := by ring
      have i3 : s1 ≤ s + 2 * cE + (d - 1).toNat * (1 + 2 * cOp) := i3
      omega
  all_goals simp

theorem pow_two_bound {n h : Nat} (hh : h = 0 ∨ 2 ^ (h - 1) < n) : 2 ^ h ≤ 2 * n + 1 ∧ h + 1 ≤ 2 ^ h := by
  refine ⟨?_, Nat.lt_two_pow_self⟩
  rcases hh with rfl | h1
  · simp
  · rcases Nat.eq_zero_or_pos h with rfl | h0
    · simp
    · obtain ⟨k, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
      rw [Nat.add_sub_cancel] at h1
      rw [pow_succ]; omega

theorem shl_one (h : Int) : shl 1 h = ((2 ^ h.toNat : Nat) : Int) := by simp [shl]

/-- The state of the build loop: the inner nodes above `j` are complete. -/
def BI (m : Mon M) (v : Array M) (W j : Nat) (lc rc : Array Int) (val : Array M) : Prop :=
  lc.size = 2 * W ∧ rc.size = 2 * W ∧ val.size = 2 * W ∧ (∀ i < W, val[W + i]! = pad m v.toList i) ∧
    ∀ k, j < k → k < W → lc[k]! = ((2 * k : Nat) : Int) ∧ rc[k]! = ((2 * k + 1 : Nat) : Int) ∧
      val[k]! = m.op val[2 * k]! val[2 * k + 1]!

theorem bi_init {m : Mon M} {v : Array M} {W : Nat} {val : Array M}
    (hL : Proofs.Cpp.SegmentTree.LeafInv v m.e W v.size val) :
    BI m v W (W - 1) (Cpp.replicate (2 * (W : Int)) 0) (Cpp.replicate (2 * (W : Int)) 0) val := by
  refine ⟨by simp [replicate]; omega, by simp [replicate]; omega, hL.1, fun i hi => ?_, fun k h1 h2 => by omega⟩
  rw [hL.2 _ (by omega)]
  unfold pad
  rw [Array.length_toList, show W + i - W = i by omega]
  by_cases h : i < v.size
  · rw [if_pos (by omega), if_pos h, getElem!_pos v i h, getElem!_pos v.toList i (by simpa using h)]; simp
  · rw [if_neg (by omega), if_neg h]

theorem bi_step {m : Mon M} {v : Array M} {W j : Nat} {lc rc : Array Int} {val : Array M}
    (h : BI m v W j lc rc val) (hj : 1 ≤ j) (hjW : j < W) :
    BI m v W (j - 1) (Cpp.set lc (j : Int) (2 * (j : Int))) (Cpp.set rc (j : Int) (2 * (j : Int) + 1))
      (Cpp.set val (j : Int) (m.op (Cpp.get val (2 * (j : Int))) (Cpp.get val (2 * (j : Int) + 1)))) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have e1 : (2 * (j : Int)).toNat = 2 * j := by omega
  have e2 : (2 * (j : Int) + 1).toNat = 2 * j + 1 := by omega
  refine ⟨by simp [h1], by simp [h2], by simp [h3], fun i hi => ?_, fun k k1 k2 => ?_⟩
  · rw [getElemBang_set _ _ _ _ (by rw [Int.toNat_natCast]; omega), Int.toNat_natCast, if_neg (by omega)]
    exact h4 i hi
  · rw [getElemBang_set _ _ _ _ (by rw [Int.toNat_natCast]; omega), getElemBang_set _ _ _ _ (by rw [Int.toNat_natCast]; omega),
      getElemBang_set _ _ _ _ (by rw [Int.toNat_natCast]; omega), getElemBang_set _ _ _ _ (by rw [Int.toNat_natCast]; omega),
      getElemBang_set _ _ _ _ (by rw [Int.toNat_natCast]; omega), Int.toNat_natCast, if_neg (show ¬ 2 * k = j by omega),
      if_neg (show ¬ 2 * k + 1 = j by omega)]
    by_cases hk : k = j
    · subst hk
      rw [if_pos rfl, if_pos rfl, if_pos rfl, get_eq, get_eq, e1, e2]
      exact ⟨by push_cast; rfl, by push_cast; rfl, rfl⟩
    · rw [if_neg hk, if_neg hk, if_neg hk]
      exact h5 k (by omega) k2

theorem bi_done {m : Mon M} {v : Array M} {h : Int} (h0 : 0 ≤ h) (hn : v.size ≤ 2 ^ h.toNat)
    (hh : h.toNat = 0 ∨ 2 ^ (h.toNat - 1) < v.size) (hV : ∀ x ∈ v.toList, m.V x) {lc rc : Array Int} {val : Array M}
    (hB : BI m v (2 ^ h.toNat) 0 lc rc val) : Valid m ⟨size v, h, lc, rc, val, replicate 1 1⟩ v.size [v.toList] := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hB
  have hk : ∀ k, k < [v.toList].length → k = 0 := fun k hk => by simpa using hk
  refine ⟨rfl, h0, hn, hh, by rw [h1, h3], by rw [h2, h3], by simp [replicate], fun k hk' => ?_, fun k hk' => ?_,
    fun k hk' => ?_⟩
  · rw [hk k hk']; simp
  · rw [hk k hk']; exact hV
  · rw [hk k hk']
    have := rep_heap h3 h4 (fun k k1 k2 => h5 k (by omega) k2) h.toNat (le_refl _) 0 (by simp)
    rw [Nat.sub_self] at this
    exact this

theorem init_vec_spec [Cpp.AdlCall2 "op" M M M] [Cpp.StaticCall "e" M M] (m : Mon M) (cE cOp : Nat) (hO : Ops m cE cOp)
    (v : Array M) (hV : ∀ x ∈ v.toList, m.V x) (hN : v.size ≤ 2 ^ 29) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.PersistentSegmentTree.init_vec v
    ⦃⇓ st c => ⌜Valid m st v.size [v.toList] ∧ c ≤ t0 + 10 + cE + cOp + (17 + 2 * cOp) * v.size⌝⦄ := by
  have hE : ∀ {Q : PostCond M PS}, ⦃fun t => Q.1 m.e (t + cE)⦄
      (Cpp.StaticCall.call (name := "e") (T := M) (R := M)) ⦃Q⦄ := hO.e
  have hOp : ∀ a b, ∀ {Q : PostCond M PS}, ⦃fun t => Q.1 (m.op a b) (t + cOp)⦄
        (Cpp.AdlCall2.call (name := "op") (A := M) (B := M) (R := M) a b) ⦃Q⦄ := hO.op
  mvcgen [cp.PersistentSegmentTree.init_vec, hE, hOp]
  case vc1.inv =>
    exact ⟨fun h c => ⌜0 ≤ h ∧ (h.toNat = 0 ∨ 2 ^ (h.toNat - 1) < v.size) ∧ c = t0 + 1 + h.toNat⌝,
      fun h c => ⌜0 ≤ h ∧ (h.toNat = 0 ∨ 2 ^ (h.toNat - 1) < v.size) ∧ v.size ≤ 2 ^ h.toNat ∧ c = t0 + 2 + h.toNat⌝,
      fun h => (30 - h).toNat⟩
  case inv1 =>
    rename_i r w t1 s1 hd lc t2 rc t4 val
    exact ⇓⟨xs, node⟩ c => ⌜Proofs.Cpp.SegmentTree.LeafInv v m.e (2 ^ r.toNat) xs.prefix.length node ∧
      c = s1 + cE + 6 * 2 ^ r.toNat + xs.prefix.length⌝
  case inv2 =>
    rename_i r w t1 s1 hd lc t2 rc t4 val rv s2 hL
    exact ⇓⟨xs, p⟩ c => ⌜BI m v (2 ^ r.toNat) (2 ^ r.toNat - 1 - xs.prefix.length) p.1 p.2.1 p.2.2 ∧
      c = s1 + cE + 6 * 2 ^ r.toNat + v.size + xs.prefix.length * (1 + cOp)⌝
  case vc2.step.isTrue =>
    rename_i s0 h0 n b s hI hd
    obtain ⟨i1, i2, i3⟩ := hI
    have hd : ¬ shl 1 b < n := by simpa using hd
    have hd : ¬ shl 1 b < (v.size : Int) := hd
    rw [shl_one] at hd
    exact ⟨i1, i2, by omega, by omega⟩
  case vc3.step.isFalse =>
    rename_i s0 h0 n b s hI hd hb
    obtain ⟨i1, i2, i3⟩ := hI
    have hd : shl 1 b < n := by simpa using hd
    have hd : shl 1 b < (v.size : Int) := hd
    rw [shl_one] at hd
    have hb30 : b.toNat < 30 := by
      by_contra hc
      have : 2 ^ 30 ≤ 2 ^ b.toNat := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    refine ⟨⟨by simp only [hb]; omega, Or.inr ?_, by simp only [hb]; omega⟩, ?_⟩
    · rw [show hb.toNat - 1 = b.toNat by simp only [hb]; omega]; omega
    · show (30 - hb).toNat < (30 - b).toNat
      simp only [hb]; omega
  case vc4.pre =>
    refine ⟨⟨le_refl _, Or.inl rfl, by simp only [Int.toNat_zero]; omega⟩, ?_⟩
    show (30 - 0 : Int).toNat < 2 ^ 64
    decide
  case vc5.step =>
    rename_i s0 h0 n r w t1 s1 hd lc t2 rc t4 val pref cu suff hr vb s hI val2
    obtain ⟨d1, d2, d3, d4⟩ := hd
    obtain ⟨i1, i2⟩ := hI
    have e := range_cursor hr
    have hl := range_prefix_length hr
    have hl : pref.length < v.size := by simpa [n, size] using hl
    have e : cu = (pref.length : Int) := by simpa using e
    simp only [SPred.down_pure, List.length_append, List.length_singleton] at i1 i2 ⊢
    have hw : w = ((2 ^ r.toNat : Nat) : Int) := shl_one r
    refine ⟨?_, by omega⟩
    have := Proofs.Cpp.SegmentTree.leafinv_step v m.e (2 ^ r.toNat) pref.length vb i1 hl d3
    rw [← hw, ← e] at this
    exact this
  case vc6.post.success.pre =>
    rename_i s0 h0 n r w t1 s1 hd lc t2 rc t4 val
    have hw : w = ((2 ^ r.toNat : Nat) : Int) := shl_one r
    refine ⟨?_, ?_⟩
    · have := Proofs.Cpp.SegmentTree.leafinv_init v m.e (2 ^ r.toNat)
      rw [← hw, mul_comm] at this
      exact this
    · simp only [t1, t2, t4, hw, List.length_nil]; omega
  case vc7.step =>
    rename_i s0 h0 n r w t1 s1 hd lc t2 rc t4 val rv s2 hL pref cu suff hr b lcb ss rcb valb s hI lc2 rc2 val2
    obtain ⟨i1, i2⟩ := hI
    have hw : w = ((2 ^ r.toNat : Nat) : Int) := shl_one r
    obtain ⟨e, hl⟩ := Proofs.Cpp.SegmentTree.rangeDown_cursor hr
    simp only [List.length_append, List.length_singleton] at i1 i2 ⊢
    have e : cu = ((2 ^ r.toNat - 1 - pref.length : Nat) : Int) := by omega
    refine ⟨?_, by rw [Nat.add_mul]; omega⟩
    have := bi_step i1 (by omega) (by omega)
    rw [← e, show 2 ^ r.toNat - 1 - pref.length - 1 = 2 ^ r.toNat - 1 - (pref.length + 1) by omega] at this
    exact this
  case vc8.post.success.post.success.pre =>
    rename_i s0 h0 n r w t1 s1 hd lc t2 rc t4 val rv s2 hL
    obtain ⟨i1, i2⟩ := hL
    have hw : w = ((2 ^ r.toNat : Nat) : Int) := shl_one r
    have hl : (range 0 n).length = v.size := by simp [n, size, range]
    simp only [hl] at i1 i2
    refine ⟨?_, by simp only [List.length_nil]; omega⟩
    have := bi_init i1
    rw [← hw] at this
    exact this
  case vc9.post.success.post.success.post.success =>
    rename_i s0 h0 n r w t1 s1 hd lc t2 rc t4 val rv s2 hL rr lcr ss rcr valr s hI roots
    obtain ⟨d1, d2, d3, d4⟩ := hd
    obtain ⟨i1, i2⟩ := hI
    have hw : w = ((2 ^ r.toNat : Nat) : Int) := shl_one r
    have hl : (rangeDown 1 (w - 1)).length = 2 ^ r.toNat - 1 := by simp [rangeDown]; omega
    simp only [hl, Nat.sub_self] at i1 i2
    have hp := pow_two_bound d2
    refine ⟨bi_done d1 d3 d2 hV i1, ?_⟩
    have e1 : (2 ^ r.toNat - 1) * (1 + cOp) ≤ (2 * v.size) * (1 + cOp) := Nat.mul_le_mul_right _ (by omega)
    have e2 : (2 * v.size) * (1 + cOp) = 2 * v.size + 2 * cOp * v.size := by ring
    have e3 : (17 + 2 * cOp) * v.size = 17 * v.size + 2 * cOp * v.size := by ring
    have e4 : Int.toNat 1 = 1 := rfl
    omega
  all_goals simp

theorem init_int_spec [Cpp.AdlCall2 "op" M M M] [Cpp.StaticCall "e" M M] (m : Mon M) (cE cOp : Nat) (hO : Ops m cE cOp)
    (n_ : Int) (hs : n_ ≤ 2 ^ 29) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.PersistentSegmentTree.init_int n_
    ⦃⇓ st c => ⌜Valid m st n_.toNat [List.replicate n_.toNat m.e] ∧
      c ≤ t0 + 11 + 2 * cE + cOp + (18 + 2 * cOp) * n_.toNat⌝⦄ := by
  have hE : ∀ {Q : PostCond M PS}, ⦃fun t => Q.1 m.e (t + cE)⦄
      (Cpp.StaticCall.call (name := "e") (T := M) (R := M)) ⦃Q⦄ := hO.e
  have hB := init_vec_spec m cE cOp hO
  mvcgen [cp.PersistentSegmentTree.init_int, hE, hB]
  all_goals simp +zetaDelta at *
  case vc1.hV =>
    intro x hx
    simp [replicate] at hx
    rw [hx.2]; exact m.he
  case vc2.hN => simp [replicate]; omega
  case vc3.post.success =>
    obtain ⟨hv, hc⟩ := ‹Valid _ _ _ _ ∧ _›
    refine ⟨by simpa [replicate] using hv, ?_⟩
    simp [replicate] at hc
    have : (18 + 2 * cOp) * n_.toNat = n_.toNat + (17 + 2 * cOp) * n_.toNat := by ring
    omega

theorem versions_spec (m : Mon M) (st : cp.PersistentSegmentTree M) (N : Nat) (vs : List (List M))
    (hv : Valid m st N vs) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.PersistentSegmentTree.versions st
    ⦃⇓ r c => ⌜r.1 = vs.length ∧ r.2 = st ∧ c = t0 + 1⌝⦄ := by
  mvcgen [cp.PersistentSegmentTree.versions]
  rename_i h _ _ _ _ _ _
  exact ⟨congrArg Int.ofNat hv.roots, rfl, by omega⟩

/-- The height is logarithmic: with `set_spec`, a new version takes `O(log n)` time and adds `h + 1` nodes. -/
theorem height (m : Mon M) (st : cp.PersistentSegmentTree M) (N : Nat) (vs : List (List M)) (hv : Valid m st N vs) :
    st.h.toNat = 0 ∨ 2 ^ st.h.toNat < 2 * N := by
  rcases hv.hh with h | h
  · exact Or.inl h
  · rcases Nat.eq_zero_or_pos st.h.toNat with h0 | h0
    · exact Or.inl h0
    · right
      rw [show st.h.toNat = st.h.toNat - 1 + 1 by omega, pow_succ]; omega

end Proofs.Cpp.PersistentSegmentTree
