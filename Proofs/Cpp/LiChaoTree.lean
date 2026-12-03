import Mathlib.Algebra.Order.Field.Power
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Proofs.Cpp.Gen.LiChaoTree
import Proofs.Cpp.Lib.Basic
import Proofs.Math.LiChaoMath

/-! # `LiChaoTree` (library/segment_tree/li_chao_tree.hpp)

The state invariant `TInv L st`: `st` stores lines of `L` (the lines added so far) at the nodes of a segment tree
over the coordinates `xs`, and for every coordinate `xs[i]` and every line of `L` some stored line on the root-to-leaf
path of `i` is at least as low there. `add_line` descends one path keeping the line that is lower at the middle and
pushing the other to the side where it can still win (`step_facts`, from `choose_facts`); `get_min` takes the minimum
along the path of `i`. Each operation takes `O(log n)` steps (`node_depth`). -/

open Std.Do Proofs.Cpp Proofs.Cpp.Gen Proofs.LiChaoMath

namespace Proofs.Cpp.LiChaoTree

variable {T : Type} [CommRing T] [LinearOrder T] [IsStrictOrderedRing T] [Inhabited T]

/-- The line stored at node `k`. -/
def lineAt (st : cp.LiChaoTree T) (k : Nat) : T × T := (st.a_[k]!, st.b_[k]!)

/-- The tree after adding the lines `L`: every stored line is one of `L`, and every line of `L` is dominated at
`xs[i]` by a line stored on the path of `i`. -/
structure TInv (L : List (T × T)) (st : cp.LiChaoTree T) : Prop where
  nEq : st.n_ = st.xs_.size
  szA : st.a_.size = 4 * st.xs_.size + 4
  szB : st.b_.size = 4 * st.xs_.size + 4
  szH : st.has_.size = 4 * st.xs_.size + 4
  mono : ∀ i j, i < j → j < st.xs_.size → st.xs_[i]! < st.xs_[j]!
  mem : ∀ k, st.has_[k]! = true → lineAt st k ∈ L
  dom : ∀ i < st.xs_.size, ∀ ℓ ∈ L, ∃ q ∈ path st.xs_.size i, st.has_[q.1]! = true ∧
    val (lineAt st q.1) st.xs_[i]! ≤ val ℓ st.xs_[i]!

theorem res_step (hs : Bool) (vk res : T) :
    let v := if hs = true then vk else res
    let res' := if decide (v < res) = true then v else res
    res' ≤ res ∧ (hs = true → res' ≤ vk) ∧ (res' = res ∨ (hs = true ∧ res' = vk)) := by
  intro v res'
  simp only [res', v]
  cases hs
  · simp
  · by_cases h : vk < res
    · simp [h, le_of_lt h]
    · simp [h]; exact not_lt.mp h

theorem get_min_spec [Cpp.NumericTraits "T" T] (L : List (T × T)) (st : cp.LiChaoTree T) (hI : TInv L st) (i : Nat)
    (hi : i < st.xs_.size) (hn30 : st.xs_.size < 2 ^ 30) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.LiChaoTree.get_min st i
    ⦃⇓ r c => ⌜(∀ ℓ ∈ L, r ≤ val ℓ st.xs_[i]!) ∧
      (r = Cpp.NumericTraits.maximum (tag := "T") (α := T) ∨ ∃ ℓ ∈ L, r = val ℓ st.xs_[i]!) ∧
      c ≤ t0 + 3 + Nat.log2 st.xs_.size⌝⦄ := by
  have hn : 1 ≤ st.xs_.size := by omega
  mvcgen [cp.LiChaoTree.get_min]
  case vc1.inv =>
    rename_i s0 h0 n0 xs0 a0 b0 h0' res0
    exact ⟨fun z c => ⌜z.1 = none ∧ 0 ≤ z.2.2.1 ∧ 0 ≤ z.2.2.2.1 ∧ ∃ d, Node st.xs_.size d z.2.2.1.toNat z.2.2.2.1.toNat
          z.2.2.2.2.toNat ∧ z.2.2.2.1.toNat ≤ i ∧ i < z.2.2.2.2.toNat ∧
        (∃ pre, path st.xs_.size i = pre ++ desc i (st.xs_.size - d) z.2.2.1.toNat z.2.2.2.1.toNat z.2.2.2.2.toNat ∧
          (∀ q ∈ pre, st.has_[q.1]! = true → z.2.1 ≤ val (lineAt st q.1) st.xs_[i]!) ∧
          (z.2.1 = Cpp.NumericTraits.maximum (tag := "T") (α := T) ∨
            ∃ q ∈ pre, st.has_[q.1]! = true ∧ z.2.1 = val (lineAt st q.1) st.xs_[i]!)) ∧
        c = s0 + 1 + d⌝,
      fun z c => ⌜∃ v, z.1 = some v ∧ (∀ q ∈ path st.xs_.size i, st.has_[q.1]! = true → v ≤ val (lineAt st q.1) st.xs_[i]!) ∧
        (v = Cpp.NumericTraits.maximum (tag := "T") (α := T) ∨
          ∃ q ∈ path st.xs_.size i, st.has_[q.1]! = true ∧ v = val (lineAt st q.1) st.xs_[i]!) ∧
        c ≤ s0 + 2 + (Nat.log2 st.xs_.size + 1)⌝,
      fun z => (z.2.2.2.2 - z.2.2.2.1).toNat⟩
  case vc3.step.isFalse.isTrue =>
    rename_i s0 h0 n0 xs0 a0 b0 hs0 res0 b ss2 rs ss1 kk ss ll rr s1 hc htr v res1 hleaf
    simp only [rs, ss2, kk, ss1, ll, ss, rr] at hc hleaf v res1 ⊢
    obtain ⟨hnone, hk0, hl0, d, hnode, hli, hir, ⟨pre, hpre, hle, heq⟩, hcost⟩ := hc
    have hlen := node_len hn hnode
    have hr0 : 0 ≤ b.2.2.2.2 := by omega
    have hres1 : res1 = (if decide ((if st.has_[b.2.2.1.toNat]! = true then val (lineAt st b.2.2.1.toNat) st.xs_[i]!
        else b.2.1) < b.2.1) = true then (if st.has_[b.2.2.1.toNat]! = true then val (lineAt st b.2.2.1.toNat) st.xs_[i]!
        else b.2.1) else b.2.1) := by
      simp only [res1, v, get, lineAt, val, xs0, a0, b0, hs0, rs, ss2, kk, ss1, Int.toNat_natCast]
      rfl
    obtain ⟨u1, u2, u3⟩ := res_step (st.has_[b.2.2.1.toNat]!) (val (lineAt st b.2.2.1.toNat) st.xs_[i]!) b.2.1
    rw [← hres1] at u1 u2 u3
    simp only [decide_eq_true_eq] at hleaf
    have hd1 : st.xs_.size - d = (st.xs_.size - d - 1) + 1 := by omega
    have hdesc : desc i (st.xs_.size - d) b.2.2.1.toNat b.2.2.2.1.toNat b.2.2.2.2.toNat =
        [(b.2.2.1.toNat, b.2.2.2.1.toNat, b.2.2.2.2.toNat)] := by
      rw [hd1]; simp only [desc]; rw [if_pos (by omega)]
    rw [hdesc] at hpre
    have hdep := node_depth hnode
    refine ⟨res1, rfl, fun q hq hhas => ?_, ?_, by omega⟩
    · rw [hpre, List.mem_append, List.mem_singleton] at hq
      rcases hq with hq | rfl
      · exact le_trans u1 (hle q hq hhas)
      · exact u2 hhas
    · rcases u3 with e | ⟨hh, e⟩
      · rw [e]
        rcases heq with e2 | ⟨q, hq, hh, e2⟩
        · exact Or.inl e2
        · exact Or.inr ⟨q, by rw [hpre]; simp [hq], hh, e2⟩
      · exact Or.inr ⟨(b.2.2.1.toNat, b.2.2.2.1.toNat, b.2.2.2.2.toNat), by rw [hpre]; simp, hh, e⟩
  case vc4.step.isFalse.isFalse.isTrue =>
    rename_i s0 h0 n0 xs0 a0 b0 hs0 res0 b ss2 rs ss1 kk ss ll rr s1 hc htr v res1 hleaf m hcond knew
    simp only [rs, ss2, kk, ss1, ll, ss, rr] at hc hleaf v res1 ⊢
    obtain ⟨hnone, hk0, hl0, d, hnode, hli, hir, ⟨pre, hpre, hle, heq⟩, hcost⟩ := hc
    have hlen := node_len hn hnode
    have hr0 : 0 ≤ b.2.2.2.2 := by omega
    have hres1 : res1 = (if decide ((if st.has_[b.2.2.1.toNat]! = true then val (lineAt st b.2.2.1.toNat) st.xs_[i]!
        else b.2.1) < b.2.1) = true then (if st.has_[b.2.2.1.toNat]! = true then val (lineAt st b.2.2.1.toNat) st.xs_[i]!
        else b.2.1) else b.2.1) := by
      simp only [res1, v, get, lineAt, val, xs0, a0, b0, hs0, rs, ss2, kk, ss1, Int.toNat_natCast]
      rfl
    obtain ⟨u1, u2, u3⟩ := res_step (st.has_[b.2.2.1.toNat]!) (val (lineAt st b.2.2.1.toNat) st.xs_[i]!) b.2.1
    rw [← hres1] at u1 u2 u3
    simp only [decide_eq_true_eq] at hleaf
    have hm : m = (b.2.2.2.1 + b.2.2.2.2) / 2 := by
      simp only [m, ll, ss, rr, ss1, ss2, Cpp.div]; rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]
    have hmN : m.toNat = (b.2.2.2.1.toNat + b.2.2.2.2.toNat) / 2 := by omega
    have hc' : i < (b.2.2.2.1.toNat + b.2.2.2.2.toNat) / 2 := by
      have h' := hcond; simp only [decide_eq_true_eq] at h'; rw [hm] at h'; omega
    have hlen2 : 2 ≤ b.2.2.2.2.toNat - b.2.2.2.1.toNat := by omega
    have hnode' := Node.left hnode hlen2
    have hd1 : st.xs_.size - d = (st.xs_.size - d - 1) + 1 := by omega
    have hdesc : desc i (st.xs_.size - d) b.2.2.1.toNat b.2.2.2.1.toNat b.2.2.2.2.toNat =
        (b.2.2.1.toNat, b.2.2.2.1.toNat, b.2.2.2.2.toNat) :: desc i (st.xs_.size - (d + 1)) (2 * b.2.2.1).toNat
          (b.2.2.2.1).toNat (m).toNat := by
      rw [hd1]; simp only [desc]; rw [if_neg (by omega), if_pos (by omega)]
      congr 2 <;> omega
    rw [hdesc] at hpre
    simp only [knew, kk, ss1, ss2, ll, ss, rr]
    refine ⟨⟨trivial, by omega, by omega, d + 1, ?_, by omega, by omega,
      ⟨pre ++ [(b.2.2.1.toNat, b.2.2.2.1.toNat, b.2.2.2.2.toNat)], by rw [hpre]; simp, fun q hq hhas => ?_, ?_⟩, by omega⟩, by omega⟩
    · convert hnode' using 2 <;> omega
    · rw [List.mem_append, List.mem_singleton] at hq
      rcases hq with hq | rfl
      · exact le_trans u1 (hle q hq hhas)
      · exact u2 hhas
    · rcases u3 with e | ⟨hh, e⟩
      · rw [e]
        rcases heq with e2 | ⟨q, hq, hh, e2⟩
        · exact Or.inl e2
        · exact Or.inr ⟨q, by simp [hq], hh, e2⟩
      · exact Or.inr ⟨(b.2.2.1.toNat, b.2.2.2.1.toNat, b.2.2.2.2.toNat), by simp, hh, e⟩
  case vc5.step.isFalse.isFalse.isFalse =>
    rename_i s0 h0 n0 xs0 a0 b0 hs0 res0 b ss2 rs ss1 kk ss ll rr s1 hc htr v res1 hleaf m hcond knew
    simp only [rs, ss2, kk, ss1, ll, ss, rr] at hc hleaf v res1 ⊢
    obtain ⟨hnone, hk0, hl0, d, hnode, hli, hir, ⟨pre, hpre, hle, heq⟩, hcost⟩ := hc
    have hlen := node_len hn hnode
    have hr0 : 0 ≤ b.2.2.2.2 := by omega
    have hres1 : res1 = (if decide ((if st.has_[b.2.2.1.toNat]! = true then val (lineAt st b.2.2.1.toNat) st.xs_[i]!
        else b.2.1) < b.2.1) = true then (if st.has_[b.2.2.1.toNat]! = true then val (lineAt st b.2.2.1.toNat) st.xs_[i]!
        else b.2.1) else b.2.1) := by
      simp only [res1, v, get, lineAt, val, xs0, a0, b0, hs0, rs, ss2, kk, ss1, Int.toNat_natCast]
      rfl
    obtain ⟨u1, u2, u3⟩ := res_step (st.has_[b.2.2.1.toNat]!) (val (lineAt st b.2.2.1.toNat) st.xs_[i]!) b.2.1
    rw [← hres1] at u1 u2 u3
    simp only [decide_eq_true_eq] at hleaf
    have hm : m = (b.2.2.2.1 + b.2.2.2.2) / 2 := by
      simp only [m, ll, ss, rr, ss1, ss2, Cpp.div]; rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]
    have hmN : m.toNat = (b.2.2.2.1.toNat + b.2.2.2.2.toNat) / 2 := by omega
    have hc' : ¬ i < (b.2.2.2.1.toNat + b.2.2.2.2.toNat) / 2 := by
      have h' := hcond; simp only [decide_eq_true_eq] at h'; rw [hm] at h'; omega
    have hlen2 : 2 ≤ b.2.2.2.2.toNat - b.2.2.2.1.toNat := by omega
    have hnode' := Node.right hnode hlen2
    have hd1 : st.xs_.size - d = (st.xs_.size - d - 1) + 1 := by omega
    have hdesc : desc i (st.xs_.size - d) b.2.2.1.toNat b.2.2.2.1.toNat b.2.2.2.2.toNat =
        (b.2.2.1.toNat, b.2.2.2.1.toNat, b.2.2.2.2.toNat) :: desc i (st.xs_.size - (d + 1)) (2 * b.2.2.1 + 1).toNat
          (m).toNat (b.2.2.2.2).toNat := by
      rw [hd1]; simp only [desc]; rw [if_neg (by omega), if_neg (by omega)]
      congr 2 <;> omega
    rw [hdesc] at hpre
    simp only [knew, kk, ss1, ss2, ll, ss, rr]
    refine ⟨⟨trivial, by omega, by omega, d + 1, ?_, by omega, by omega,
      ⟨pre ++ [(b.2.2.1.toNat, b.2.2.2.1.toNat, b.2.2.2.2.toNat)], by rw [hpre]; simp, fun q hq hhas => ?_, ?_⟩, by omega⟩, by omega⟩
    · convert hnode' using 2 <;> omega
    · rw [List.mem_append, List.mem_singleton] at hq
      rcases hq with hq | rfl
      · exact le_trans u1 (hle q hq hhas)
      · exact u2 hhas
    · rcases u3 with e | ⟨hh, e⟩
      · rw [e]
        rcases heq with e2 | ⟨q, hq, hh, e2⟩
        · exact Or.inl e2
        · exact Or.inr ⟨q, by simp [hq], hh, e2⟩
      · exact Or.inr ⟨(b.2.2.1.toNat, b.2.2.2.1.toNat, b.2.2.2.2.toNat), by simp, hh, e⟩
  case vc6.pre =>
    rename_i s0 h0 n0 xs0 a0 b0 hs0 res0
    simp only [n0, hI.nEq, Int.toNat_natCast, fuel]
    refine ⟨⟨trivial, by omega, by omega, 0, by simpa using Node.root, by omega, by omega,
      ⟨[], by simp [path], by simp, Or.inl rfl⟩, by simp⟩, by omega⟩
  case vc7.post.success.h_1 =>
    rename_i s0 h0 n0 xs0 a0 b0 hs0 res0 rz rr' v hx s1 hdone
    obtain ⟨v', hv', hle, heq, hc⟩ := hdone
    have hx' : rz.1 = some v := hx
    rw [hx'] at hv'
    obtain rfl : v = v' := Option.some.inj hv'
    refine ⟨fun ℓ hℓ => ?_, ?_, by omega⟩
    · obtain ⟨q, hq, hh, hval⟩ := hI.dom i hi ℓ hℓ
      exact le_trans (hle q hq hh) hval
    · rcases heq with e | ⟨q, hq, hh, e⟩
      · exact Or.inl e
      · exact Or.inr ⟨_, hI.mem q.1 hh, e⟩
  case vc8.post.success.h_2 =>
    rename_i s0 h0 n0 xs0 a0 b0 hs0 res0 rz rr' hx
    intro s1 hdone
    obtain ⟨v', hv', -⟩ := hdone
    have hx' : rz.1 = none := hx
    rw [hx'] at hv'; simp at hv'
  all_goals simp

/-- During the insertion at node `(k, l, r)` with the pending line `p`: every line of `L'` is dominated on its path by
a stored line, or (inside `[l, r)`) by `p`. -/
structure AddInv (L' : List (T × T)) (xs : Array T) (A B : Array T) (H : Array Bool) (p : T × T) (d k l r : Nat) :
    Prop where
  szA : A.size = 4 * xs.size + 4
  szB : B.size = 4 * xs.size + 4
  szH : H.size = 4 * xs.size + 4
  node : Node xs.size d k l r
  mem : ∀ k' : Nat, H[k']! = true → (A[k']!, B[k']!) ∈ L'
  pmem : p ∈ L'
  dom : ∀ i < xs.size, ∀ ℓ ∈ L', (∃ q ∈ path xs.size i, H[q.1]! = true ∧ val (A[q.1]!, B[q.1]!) xs[i]! ≤ val ℓ xs[i]!) ∨
    (l ≤ i ∧ i < r ∧ val p xs[i]! ≤ val ℓ xs[i]!)

theorem addInv_start (L : List (T × T)) (st : cp.LiChaoTree T) (hI : TInv L st) (hn : 1 ≤ st.xs_.size) (a b : T) :
    AddInv (L ++ [(a, b)]) st.xs_ st.a_ st.b_ st.has_ (a, b) 0 1 0 st.xs_.size := by
  refine ⟨hI.szA, hI.szB, hI.szH, Node.root, fun k hk => List.mem_append_left _ (hI.mem k hk), by simp,
    fun i hi ℓ hℓ => ?_⟩
  rcases List.mem_append.mp hℓ with hℓ | hℓ
  · exact Or.inl (hI.dom i hi ℓ hℓ)
  · simp only [List.mem_singleton] at hℓ; subst hℓ; exact Or.inr ⟨by omega, hi, le_refl _⟩

theorem getB_set {A : Array Bool} {k j : Nat} (hk : k < A.size) (x : Bool) :
    (set A k x)[j]! = if j = k then x else A[j]! := by
  rw [getElemBang_set _ _ _ _ (by simpa using hk)]; simp

theorem getT_set {A : Array T} {k j : Nat} (hk : k < A.size) (x : T) :
    (set A k x)[j]! = if j = k then x else A[j]! := by
  rw [getElemBang_set _ _ _ _ (by simpa using hk)]; simp

/-- Storing the pending line at an empty node ends the insertion. -/
theorem addInv_store {L' : List (T × T)} {xs A B : Array T} {H : Array Bool} {p : T × T} {d k l r : Nat}
    (hI : AddInv L' xs A B H p d k l r) (hn : 1 ≤ xs.size) (hk : H[k]! = false) :
    (set A k p.1).size = 4 * xs.size + 4 ∧ (set B k p.2).size = 4 * xs.size + 4 ∧
    (set H k true).size = 4 * xs.size + 4 ∧
    (∀ k' : Nat, (set H k true)[k']! = true → ((set A k p.1)[k']!, (set B k p.2)[k']!) ∈ L') ∧
    (∀ i < xs.size, ∀ ℓ ∈ L', ∃ q ∈ path xs.size i, (set H k true)[q.1]! = true ∧
      val ((set A k p.1)[q.1]!, (set B k p.2)[q.1]!) xs[i]! ≤ val ℓ xs[i]!) := by
  have hkn := node_lt hI.node
  have hA : k < A.size := by rw [hI.szA]; exact hkn
  have hB : k < B.size := by rw [hI.szB]; exact hkn
  have hH : k < H.size := by rw [hI.szH]; exact hkn
  refine ⟨by simp [set, hI.szA], by simp [set, hI.szB], by simp [set, hI.szH], fun k' hk' => ?_, fun i hi ℓ hℓ => ?_⟩
  · rw [getB_set hH] at hk'
    rw [getT_set hA, getT_set hB]
    by_cases e : k' = k
    · simp only [e, if_true]; exact hI.pmem
    · simp only [e, if_false] at hk' ⊢; exact hI.mem k' hk'
  · rcases hI.dom i hi ℓ hℓ with ⟨q, hq, hh, hv⟩ | ⟨hl, hr, hv⟩
    · have hqk : q.1 ≠ k := by intro e; rw [e] at hh; rw [hh] at hk; simp at hk
      refine ⟨q, hq, by rw [getB_set hH, if_neg hqk]; exact hh, ?_⟩
      rw [getT_set hA, getT_set hB, if_neg hqk, if_neg hqk]; exact hv
    · refine ⟨(k, l, r), node_mem_path hn hI.node hl hr, by rw [getB_set hH, if_pos rfl], ?_⟩
      rw [getT_set hA, getT_set hB, if_pos rfl, if_pos rfl]; exact hv

/-- After the swap at node `k`: the better line at the middle `h` is stored, `p` (the other) is pending. -/
structure Mid (L' : List (T × T)) (xs : Array T) (A B : Array T) (H : Array Bool) (p : T × T) (l r : Nat) : Prop where
  mem : ∀ k' : Nat, H[k']! = true → (A[k']!, B[k']!) ∈ L'
  pmem : p ∈ L'
  dom : ∀ i < xs.size, ∀ ℓ ∈ L', (∃ q ∈ path xs.size i, H[q.1]! = true ∧ val (A[q.1]!, B[q.1]!) xs[i]! ≤ val ℓ xs[i]!) ∨
    (l ≤ i ∧ i < r ∧ val p xs[i]! ≤ val ℓ xs[i]!)

theorem addInv_mid {L' : List (T × T)} {xs A B : Array T} {H : Array Bool} {g : T × T} {d k l r : Nat}
    (hI : AddInv L' xs A B H g d k l r) (hn : 1 ≤ xs.size) (hk : H[k]! = true) (xm : T) :
    let f := (A[k]!, B[k]!)
    let sw := decide (val g xm < val f xm)
    let h := if sw then g else f
    let p := if sw then f else g
    Mid L' xs (set A k h.1) (set B k h.2) H p l r ∧ (set A k h.1)[k]! = h.1 ∧ (set B k h.2)[k]! = h.2 ∧
      (set A k h.1).size = 4 * xs.size + 4 ∧ (set B k h.2).size = 4 * xs.size + 4 := by
  intro f sw h p
  have hkn := node_lt hI.node
  have hA : k < A.size := by rw [hI.szA]; exact hkn
  have hB : k < B.size := by rw [hI.szB]; exact hkn
  have hfm : f ∈ L' := hI.mem k hk
  have hhm : h ∈ L' := by simp only [h]; split; exact hI.pmem; exact hfm
  have hpm : p ∈ L' := by simp only [p]; split; exact hfm; exact hI.pmem
  have hset : ∀ j : Nat, ((set A k h.1)[j]!, (set B k h.2)[j]!) = if j = k then h else (A[j]!, B[j]!) := by
    intro j; rw [getT_set hA, getT_set hB]; split <;> rfl
  have hmin : ∀ t : T, min (val h t) (val p t) ≤ val f t ∧ min (val h t) (val p t) ≤ val g t := by
    intro t; simp only [h, p]; split <;> exact ⟨by simp, by simp⟩
  refine ⟨⟨fun k' hk' => ?_, hpm, fun i hi ℓ hℓ => ?_⟩, by rw [getT_set hA, if_pos rfl], by rw [getT_set hB, if_pos rfl],
    by simp [set, hI.szA], by simp [set, hI.szB]⟩
  · rw [hset]; split; exact hhm; exact hI.mem k' hk'
  · rcases hI.dom i hi ℓ hℓ with ⟨q, hq, hh, hv⟩ | ⟨hl, hr, hv⟩
    · by_cases hqk : q.1 = k
      · -- the old line `f` at `k`: now `h` (stored) or `p` (pending) is at least as low
        obtain ⟨hql, hqr⟩ := path_node_at hn hi hI.node hq hqk
        have hfv : val f xs[i]! ≤ val ℓ xs[i]! := by simp only [f]; rw [← hqk]; exact hv
        have := (hmin xs[i]!).1
        rcases le_total (val h xs[i]!) (val p xs[i]!) with hle | hle
        · left
          refine ⟨q, hq, hh, ?_⟩
          rw [hset, if_pos hqk]; rw [min_eq_left hle] at this; exact le_trans this hfv
        · right; rw [min_eq_right hle] at this; exact ⟨hql, hqr, le_trans this hfv⟩
      · left; exact ⟨q, hq, hh, by rw [hset, if_neg hqk]; exact hv⟩
    · have := (hmin xs[i]!).2
      rcases le_total (val h xs[i]!) (val p xs[i]!) with hle | hle
      · left
        refine ⟨(k, l, r), node_mem_path hn hI.node hl hr, hk, ?_⟩
        rw [hset, if_pos rfl]; rw [min_eq_left hle] at this; exact le_trans this hv
      · right; rw [min_eq_right hle] at this; exact ⟨hl, hr, le_trans this hv⟩

/-- Narrowing the pending interval: outside `[l', r')`, the stored line `h` at the node `(k, l, r)` is below `p`. -/
theorem mid_narrow {L' : List (T × T)} {xs A B : Array T} {H : Array Bool} {p : T × T} {d k l r l' r' : Nat}
    (hM : Mid L' xs A B H p l r) (hn : 1 ≤ xs.size) (hnode : Node xs.size d k l r) (hk : H[k]! = true)
    (hsub : l ≤ l' ∧ r' ≤ r)
    (hout : ∀ i, l ≤ i → i < r → ¬ (l' ≤ i ∧ i < r') → val (A[k]!, B[k]!) xs[i]! ≤ val p xs[i]!) :
    Mid L' xs A B H p l' r' := by
  refine ⟨hM.mem, hM.pmem, fun i hi ℓ hℓ => ?_⟩
  rcases hM.dom i hi ℓ hℓ with h | ⟨hl, hr, hv⟩
  · exact Or.inl h
  · by_cases hin : l' ≤ i ∧ i < r'
    · exact Or.inr ⟨hin.1, hin.2, hv⟩
    · exact Or.inl ⟨(k, l, r), node_mem_path hn hnode hl hr, hk, le_trans (hout i hl hr hin) hv⟩

theorem mid_done {L' : List (T × T)} {xs A B : Array T} {H : Array Bool} {p : T × T} {l : Nat}
    (hM : Mid L' xs A B H p l l) :
    ∀ i < xs.size, ∀ ℓ ∈ L', ∃ q ∈ path xs.size i, H[q.1]! = true ∧ val (A[q.1]!, B[q.1]!) xs[i]! ≤ val ℓ xs[i]! := by
  intro i hi ℓ hℓ
  rcases hM.dom i hi ℓ hℓ with h | ⟨hl, hr, -⟩
  · exact h
  · omega

theorem fst_ite (c : Bool) (x y : T × T) : (if c = true then x.1 else y.1) = (if c then x else y).1 := by
  cases c <;> rfl

theorem snd_ite (c : Bool) (x y : T × T) : (if c = true then x.2 else y.2) = (if c then x else y).2 := by
  cases c <;> rfl

/-- The insertion step at a stored node `(k, l, r)` of length at least two, in the form of the generated code. -/
theorem step_facts {L' : List (T × T)} {xs A B : Array T} {H : Array Bool} {pa pb : T} {d k l r : Nat}
    (hA : AddInv L' xs A B H (pa, pb) d k l r) (hn : 1 ≤ xs.size) (hk : H[k]! = true) (hlen : 2 ≤ r - l)
    (hmono : ∀ i j, i < j → j < xs.size → xs[i]! < xs[j]!) :
    let m := (l + r) / 2
    let lwl := decide (val (pa, pb) xs[l]! < val (A[k]!, B[k]!) xs[l]!)
    let lwm := decide (val (pa, pb) xs[m]! < val (A[k]!, B[k]!) xs[m]!)
    let lwr := decide (val (pa, pb) xs[r - 1]! < val (A[k]!, B[k]!) xs[r - 1]!)
    let A2 := set A k (if lwm = true then pa else A[k]!)
    let B2 := set B k (if lwm = true then pb else B[k]!)
    let pa2 := if lwm = true then A[k]! else pa
    let pb2 := if lwm = true then B[k]! else pb
    let gl := if lwm = true then !lwl else lwl
    let gr := if lwm = true then !lwr else lwr
    (gl = true → AddInv L' xs A2 B2 H (pa2, pb2) (d + 1) (2 * k) l m) ∧
    (gl = false → gr = true → AddInv L' xs A2 B2 H (pa2, pb2) (d + 1) (2 * k + 1) m r) ∧
    (gl = false → gr = false → ∀ i < xs.size, ∀ ℓ ∈ L', ∃ q ∈ path xs.size i, H[q.1]! = true ∧
      val (A2[q.1]!, B2[q.1]!) xs[i]! ≤ val ℓ xs[i]!) := by
  intro m lwl lwm lwr A2 B2 pa2 pb2 gl gr
  have hlr := node_len hn hA.node
  obtain ⟨hM, hAk, hBk, hsA, hsB⟩ := addInv_mid hA hn hk xs[m]!
  have hcf := choose_facts (fun i => xs[i]!) hmono (A[k]!, B[k]!) (pa, pb) (l := l) (m := m) (r := r)
    (by omega) (by omega) (by omega)
  have eA : A2 = set A k (if (decide (val (pa, pb) xs[m]! < val (A[k]!, B[k]!) xs[m]!)) then (pa, pb)
      else (A[k]!, B[k]!)).1 := by simp only [A2, lwm]; congr 1; split <;> rfl
  have eB : B2 = set B k (if (decide (val (pa, pb) xs[m]! < val (A[k]!, B[k]!) xs[m]!)) then (pa, pb)
      else (A[k]!, B[k]!)).2 := by simp only [B2, lwm]; congr 1; split <;> rfl
  have ep : (pa2, pb2) = if (decide (val (pa, pb) xs[m]! < val (A[k]!, B[k]!) xs[m]!)) then (A[k]!, B[k]!) else (pa, pb) := by
    simp only [pa2, pb2, lwm]; split <;> rfl
  obtain ⟨c1, c2, c3⟩ := hcf
  have hgl : gl = (if decide (val (pa, pb) xs[m]! < val (A[k]!, B[k]!) xs[m]!) then
      !decide (val (pa, pb) xs[l]! < val (A[k]!, B[k]!) xs[l]!) else decide (val (pa, pb) xs[l]! < val (A[k]!, B[k]!) xs[l]!)) := rfl
  have hgr : gr = (if decide (val (pa, pb) xs[m]! < val (A[k]!, B[k]!) xs[m]!) then
      !decide (val (pa, pb) xs[r - 1]! < val (A[k]!, B[k]!) xs[r - 1]!)
      else decide (val (pa, pb) xs[r - 1]! < val (A[k]!, B[k]!) xs[r - 1]!)) := rfl
  have hstored : (A2[k]!, B2[k]!) = (if (decide (val (pa, pb) xs[m]! < val (A[k]!, B[k]!) xs[m]!)) then (pa, pb)
      else (A[k]!, B[k]!)) := by rw [eA, eB, hAk, hBk]
  have hkH := hk
  rw [eA, eB, ep]
  refine ⟨fun hL => ?_, fun hL hR => ?_, fun hL hR => ?_⟩
  · have hM' := mid_narrow hM hn hA.node hkH (l' := l) (r' := m) ⟨le_refl _, by omega⟩ (fun i hi1 hi2 hnot => by
      rw [← eA, ← eB, hstored]; exact c2 (by rw [← hgl]; exact hL) i (by omega) hi2)
    exact ⟨hsA, hsB, hA.szH, Node.left hA.node hlen, hM'.mem, hM'.pmem, hM'.dom⟩
  · have hM' := mid_narrow hM hn hA.node hkH (l' := m) (r' := r) ⟨by omega, le_refl _⟩ (fun i hi1 hi2 hnot => by
      rw [← eA, ← eB, hstored]; exact c1 (by rw [← hgl]; exact hL) i hi1 (by omega))
    exact ⟨hsA, hsB, hA.szH, Node.right hA.node hlen, hM'.mem, hM'.pmem, hM'.dom⟩
  · have hM' := mid_narrow hM hn hA.node hkH (l' := l) (r' := l) ⟨le_refl _, by omega⟩ (fun i hi1 hi2 hnot => by
      rw [← eA, ← eB, hstored]
      rcases Nat.lt_or_ge i m with h | h
      · exact c1 (by rw [← hgl]; exact hL) i hi1 (by omega)
      · exact c3 (by rw [← hgr]; exact hR) i h hi2)
    exact mid_done hM'

theorem leaf_facts {L' : List (T × T)} {xs A B : Array T} {H : Array Bool} {pa pb : T} {d k l r : Nat}
    (hA : AddInv L' xs A B H (pa, pb) d k l r) (hn : 1 ≤ xs.size) (hk : H[k]! = true) (hlen : r - l = 1) :
    let m := (l + r) / 2
    let lwm := decide (val (pa, pb) xs[m]! < val (A[k]!, B[k]!) xs[m]!)
    let A2 := set A k (if lwm = true then pa else A[k]!)
    let B2 := set B k (if lwm = true then pb else B[k]!)
    ∀ i < xs.size, ∀ ℓ ∈ L', ∃ q ∈ path xs.size i, H[q.1]! = true ∧ val (A2[q.1]!, B2[q.1]!) xs[i]! ≤ val ℓ xs[i]! := by
  intro m lwm A2 B2
  obtain ⟨hM, hAk, hBk, hsA, hsB⟩ := addInv_mid hA hn hk xs[m]!
  have eA : A2 = set A k (if (decide (val (pa, pb) xs[m]! < val (A[k]!, B[k]!) xs[m]!)) then (pa, pb)
      else (A[k]!, B[k]!)).1 := by simp only [A2, lwm]; congr 1; split <;> rfl
  have eB : B2 = set B k (if (decide (val (pa, pb) xs[m]! < val (A[k]!, B[k]!) xs[m]!)) then (pa, pb)
      else (A[k]!, B[k]!)).2 := by simp only [B2, lwm]; congr 1; split <;> rfl
  have hstored : (A2[k]!, B2[k]!) = (if (decide (val (pa, pb) xs[m]! < val (A[k]!, B[k]!) xs[m]!)) then (pa, pb)
      else (A[k]!, B[k]!)) := by rw [eA, eB, hAk, hBk]
  rw [eA, eB]
  have hM' := mid_narrow hM hn hA.node hk (l' := l) (r' := l) ⟨le_refl _, by omega⟩ (fun i hi1 hi2 hnot => by
    rw [← eA, ← eB, hstored]
    have hi : i = m := by omega
    subst hi
    by_cases hs : val (pa, pb) xs[m]! < val (A[k]!, B[k]!) xs[m]!
    · simp [hs, le_of_lt hs]
    · simp [hs]; exact not_lt.mp hs)
  exact mid_done hM'

/-- `step_facts` and `leaf_facts` in the form of the generated code (integer indices, `get`, `set`, `div`). -/
theorem step_int {L' : List (T × T)} {xs A B : Array T} {H : Array Bool} {pa pb : T} {d : Nat} {k l r : Int}
    (hk0 : 0 ≤ k) (hl0 : 0 ≤ l) (hr0 : 0 ≤ r)
    (hA : AddInv L' xs A B H (pa, pb) d k.toNat l.toNat r.toNat) (hn : 1 ≤ xs.size) (hk : get H k = true)
    (hmono : ∀ i j, i < j → j < xs.size → xs[i]! < xs[j]!) :
    let m := Cpp.div (l + r) 2
    let lwl := decide (pa * get xs l + pb < get A k * get xs l + get B k)
    let lwm := decide (pa * get xs m + pb < get A k * get xs m + get B k)
    let lwr := decide (pa * get xs (r - 1) + pb < get A k * get xs (r - 1) + get B k)
    let A2 := set A k (if lwm = true then pa else get A k)
    let B2 := set B k (if lwm = true then pb else get B k)
    let pa2 := if lwm = true then get A k else pa
    let pb2 := if lwm = true then get B k else pb
    let gl := if lwm = true then !lwl else lwl
    let gr := if lwm = true then !lwr else lwr
    0 ≤ m ∧ m.toNat = (l.toNat + r.toNat) / 2 ∧
    (r - l = 1 → ∀ i < xs.size, ∀ ℓ ∈ L', ∃ q ∈ path xs.size i, H[q.1]! = true ∧
      val (A2[q.1]!, B2[q.1]!) xs[i]! ≤ val ℓ xs[i]!) ∧
    (r - l ≠ 1 → gl = true → AddInv L' xs A2 B2 H (pa2, pb2) (d + 1) (2 * k).toNat l.toNat m.toNat) ∧
    (r - l ≠ 1 → gl = false → gr = true → AddInv L' xs A2 B2 H (pa2, pb2) (d + 1) (2 * k + 1).toNat m.toNat r.toNat) ∧
    (r - l ≠ 1 → gl = false → gr = false → ∀ i < xs.size, ∀ ℓ ∈ L', ∃ q ∈ path xs.size i, H[q.1]! = true ∧
      val (A2[q.1]!, B2[q.1]!) xs[i]! ≤ val ℓ xs[i]!) := by
  intro m lwl lwm lwr A2 B2 pa2 pb2 gl gr
  have hlr := node_len hn hA.node
  have hm : m = (l + r) / 2 := by simp only [m, Cpp.div]; rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]
  have hmN : m.toNat = (l.toNat + r.toNat) / 2 := by omega
  have ek : ((k.toNat : Nat) : Int) = k := by omega
  have hkN : H[k.toNat]! = true := hk
  have hr1 : (r - 1).toNat = r.toNat - 1 := by omega
  refine ⟨by omega, hmN, fun hleaf => ?_, fun hleaf hgl => ?_, fun hleaf hgl hgr => ?_, fun hleaf hgl hgr => ?_⟩
  · have key := leaf_facts hA hn hkN (by omega)
    simp only [ek] at key
    have e1 : m.toNat = (l.toNat + r.toNat) / 2 := hmN
    simp only [A2, B2, lwm, get, val] at key ⊢
    simp only [e1]; exact key
  · have key := (step_facts hA hn hkN (by omega) hmono).1
    simp only [ek] at key
    simp only [A2, B2, pa2, pb2, gl, lwl, lwm, get, val] at key hgl ⊢
    simp only [hmN, show (2 * k).toNat = 2 * k.toNat by omega] at hgl ⊢; exact key hgl
  · have key := (step_facts hA hn hkN (by omega) hmono).2.1
    simp only [ek] at key
    simp only [A2, B2, pa2, pb2, gl, gr, lwl, lwm, lwr, get, val, hr1] at key hgl hgr ⊢
    simp only [hmN, show (2 * k + 1).toNat = 2 * k.toNat + 1 by omega] at hgl hgr ⊢; exact key hgl hgr
  · have key := (step_facts hA hn hkN (by omega) hmono).2.2
    simp only [ek] at key
    simp only [A2, B2, gl, gr, lwl, lwm, lwr, get, val, hr1] at key hgl hgr ⊢
    simp only [hmN] at hgl hgr ⊢; exact key hgl hgr

theorem mem_swap {L' : List (T × T)} {xs A B : Array T} {H : Array Bool} {pa pb : T} {d : Nat} {k l r : Int}
    (hk0 : 0 ≤ k) (hA : AddInv L' xs A B H (pa, pb) d k.toNat l.toNat r.toNat) (hk : get H k = true) (c : Bool) :
    (set A k (if c = true then pa else get A k)).size = 4 * xs.size + 4 ∧
    (set B k (if c = true then pb else get B k)).size = 4 * xs.size + 4 ∧
    (∀ k' : Nat, H[k']! = true →
      ((set A k (if c = true then pa else get A k))[k']!, (set B k (if c = true then pb else get B k))[k']!) ∈ L') ∧
    (if c = true then get A k else pa, if c = true then get B k else pb) ∈ L' := by
  have hkn := node_lt hA.node
  have hAs : k.toNat < A.size := by rw [hA.szA]; exact hkn
  have hBs : k.toNat < B.size := by rw [hA.szB]; exact hkn
  have hf : (get A k, get B k) ∈ L' := hA.mem k.toNat hk
  refine ⟨by simp [set, hA.szA], by simp [set, hA.szB], fun k' hk' => ?_, by cases c <;> simpa using (by first | exact hf | exact hA.pmem)⟩
  rw [getElemBang_set _ _ _ _ hAs, getElemBang_set _ _ _ _ hBs]
  by_cases e : k' = k.toNat
  · simp only [e, if_true]; cases c
    · exact hf
    · exact hA.pmem
  · simp only [e, if_false]; exact hA.mem k' hk'

theorem add_line_spec (L : List (T × T)) (st : cp.LiChaoTree T) (hI : TInv L st) (hn30 : st.xs_.size < 2 ^ 30)
    (a b : T) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.LiChaoTree.add_line st a b
    ⦃⇓ r c => ⌜TInv (L ++ [(a, b)]) r ∧ r.xs_ = st.xs_ ∧ c ≤ t0 + 3 + Nat.log2 st.xs_.size⌝⦄ := by
  mvcgen [cp.LiChaoTree.add_line]
  case vc2.inv =>
    rename_i s0 h0 n0 xs0 a0 b0 hs0 hn0
    exact ⟨fun z c => ⌜z.1 = none ∧ 0 ≤ z.2.2.2.2.2.2.1 ∧ 0 ≤ z.2.2.2.2.2.2.2.1 ∧ 0 ≤ z.2.2.2.2.2.2.2.2 ∧
        ∃ d, AddInv (L ++ [(a, b)]) st.xs_ z.2.1 z.2.2.1 z.2.2.2.1 (z.2.2.2.2.1, z.2.2.2.2.2.1) d
          z.2.2.2.2.2.2.1.toNat z.2.2.2.2.2.2.2.1.toNat z.2.2.2.2.2.2.2.2.toNat ∧ c = s0 + 1 + d⌝,
      fun z c => ⌜∃ st', z.1 = some st' ∧ TInv (L ++ [(a, b)]) st' ∧ st'.xs_ = st.xs_ ∧
        c ≤ s0 + 2 + (Nat.log2 st.xs_.size + 1)⌝,
      fun z => (z.2.2.2.2.2.2.2.2 - z.2.2.2.2.2.2.2.1).toNat⟩
  case vc4.step.isFalse.isTrue =>
    rename_i s0 h0 n0 xs0 a0 b0 hs0 hn0 b s6 A s5 B s4 H s3 pa s2 pb s1 kk ss ll rr sc hc htr hhas A2 B2 H2
    simp only [s6, A, s5, B, s4, H, s3, pa, s2, pb, s1, kk, ss, ll, rr] at hc hhas ⊢
    obtain ⟨hnone, hk0, hl0, hr0, d, hA, hcost⟩ := hc
    have hn : 1 ≤ st.xs_.size := by have := hI.nEq; simp [n0, size] at hn0; omega
    have hk : b.2.2.2.1[b.2.2.2.2.2.2.1.toNat]! = false := by simpa [get] using hhas
    have hst := addInv_store hA hn hk
    have ek : ((b.2.2.2.2.2.2.1.toNat : Nat) : Int) = b.2.2.2.2.2.2.1 := by omega
    rw [ek] at hst
    obtain ⟨g1, g2, g3, g4, g5⟩ := hst
    have hdep := node_depth hA.node
    refine ⟨_, rfl, ⟨by simp [n0, xs0, hI.nEq], g1, g2, g3, hI.mono, fun k' hk' => g4 k' hk', fun i hi ℓ hℓ => g5 i hi ℓ hℓ⟩,
      rfl, by omega⟩
  case vc5.step.isFalse.isFalse.isTrue =>
    rename_i s0 h0 n0 xs0 a0 b0 hs0 hn0 b s6 A s5 B s4 H s3 pa s2 pb s1 kk ss ll rr sc hc htr hhas m xl xm xr fa fb lwl lwm lwr A2 B2 gl gr pa2 pb2 hleaf
    simp only [s6, A, s5, B, s4, H, s3, pa, s2, pb, s1, kk, ss, ll, rr, m, xl, xm, xr, fa, fb, lwl, lwm, lwr, A2, B2, gl, gr, pa2, pb2, xs0] at hc hhas hleaf ⊢
    obtain ⟨hnone, hk0, hl0, hr0, d, hA, hcost⟩ := hc
    have hn : 1 ≤ st.xs_.size := by have := hI.nEq; simp [n0, size] at hn0; omega
    have hk : get b.2.2.2.1 b.2.2.2.2.2.2.1 = true := by simpa using hhas
    obtain ⟨hm0, hmN, kleaf, kleft, kright, kdrop⟩ := step_int hk0 hl0 hr0 hA hn hk hI.mono
    obtain ⟨sA, sB, smem, spm⟩ := mem_swap hk0 hA hk
      (decide (b.2.2.2.2.1 * get st.xs_ (Cpp.div (b.2.2.2.2.2.2.2.1 + b.2.2.2.2.2.2.2.2) 2) + b.2.2.2.2.2.1 <
        get b.2.1 b.2.2.2.2.2.2.1 * get st.xs_ (Cpp.div (b.2.2.2.2.2.2.2.1 + b.2.2.2.2.2.2.2.2) 2) +
          get b.2.2.1 b.2.2.2.2.2.2.1))
    have hdep := node_depth hA.node
    have hlen := node_len hn hA.node
    simp only [decide_eq_true_eq] at hleaf
    refine ⟨_, rfl, ⟨by simp [n0, hI.nEq], sA, sB, hA.szH, hI.mono, smem, kleaf hleaf⟩, rfl, by omega⟩
  case vc6.step.isFalse.isFalse.isFalse.isTrue =>
    rename_i s0 h0 n0 xs0 a0 b0 hs0 hn0 b s6 A s5 B s4 H s3 pa s2 pb s1 kk ss ll rr sc hc htr hhas m xl xm xr fa fb lwl lwm lwr A2 B2 gl gr pa2 pb2 hleaf hgl knew
    simp only [s6, A, s5, B, s4, H, s3, pa, s2, pb, s1, kk, ss, ll, rr, m, xl, xm, xr, fa, fb, lwl, lwm, lwr, A2, B2, gl, gr, pa2, pb2, xs0] at hc hhas hleaf ⊢
    obtain ⟨hnone, hk0, hl0, hr0, d, hA, hcost⟩ := hc
    have hn : 1 ≤ st.xs_.size := by have := hI.nEq; simp [n0, size] at hn0; omega
    have hk : get b.2.2.2.1 b.2.2.2.2.2.2.1 = true := by simpa using hhas
    obtain ⟨hm0, hmN, kleaf, kleft, kright, kdrop⟩ := step_int hk0 hl0 hr0 hA hn hk hI.mono
    obtain ⟨sA, sB, smem, spm⟩ := mem_swap hk0 hA hk
      (decide (b.2.2.2.2.1 * get st.xs_ (Cpp.div (b.2.2.2.2.2.2.2.1 + b.2.2.2.2.2.2.2.2) 2) + b.2.2.2.2.2.1 <
        get b.2.1 b.2.2.2.2.2.2.1 * get st.xs_ (Cpp.div (b.2.2.2.2.2.2.2.1 + b.2.2.2.2.2.2.2.2) 2) +
          get b.2.2.1 b.2.2.2.2.2.2.1))
    have hdep := node_depth hA.node
    have hlen := node_len hn hA.node
    simp only [decide_eq_true_eq] at hleaf
    simp only [knew, s6, A, s5, B, s4, H, s3, pa, s2, pb, s1, kk, ss, ll, rr]
    refine ⟨⟨trivial, by omega, hl0, hm0, d + 1, kleft hleaf hgl, by omega⟩, by omega⟩
  case vc7.step.isFalse.isFalse.isFalse.isFalse.isTrue =>
    rename_i s0 h0 n0 xs0 a0 b0 hs0 hn0 b s6 A s5 B s4 H s3 pa s2 pb s1 kk ss ll rr sc hc htr hhas m xl xm xr fa fb lwl lwm lwr A2 B2 gl gr pa2 pb2 hleaf hgl hgr knew
    simp only [s6, A, s5, B, s4, H, s3, pa, s2, pb, s1, kk, ss, ll, rr, m, xl, xm, xr, fa, fb, lwl, lwm, lwr, A2, B2, gl, gr, pa2, pb2, xs0] at hc hhas hleaf ⊢
    obtain ⟨hnone, hk0, hl0, hr0, d, hA, hcost⟩ := hc
    have hn : 1 ≤ st.xs_.size := by have := hI.nEq; simp [n0, size] at hn0; omega
    have hk : get b.2.2.2.1 b.2.2.2.2.2.2.1 = true := by simpa using hhas
    obtain ⟨hm0, hmN, kleaf, kleft, kright, kdrop⟩ := step_int hk0 hl0 hr0 hA hn hk hI.mono
    obtain ⟨sA, sB, smem, spm⟩ := mem_swap hk0 hA hk
      (decide (b.2.2.2.2.1 * get st.xs_ (Cpp.div (b.2.2.2.2.2.2.2.1 + b.2.2.2.2.2.2.2.2) 2) + b.2.2.2.2.2.1 <
        get b.2.1 b.2.2.2.2.2.2.1 * get st.xs_ (Cpp.div (b.2.2.2.2.2.2.2.1 + b.2.2.2.2.2.2.2.2) 2) +
          get b.2.2.1 b.2.2.2.2.2.2.1))
    have hdep := node_depth hA.node
    have hlen := node_len hn hA.node
    simp only [decide_eq_true_eq] at hleaf
    simp only [knew, s6, A, s5, B, s4, H, s3, pa, s2, pb, s1, kk, ss, ll, rr]
    have hgl' := Bool.eq_false_iff.mpr hgl
    refine ⟨⟨trivial, by omega, hm0, hr0, d + 1, kright hleaf hgl' hgr, by omega⟩, by omega⟩
  case vc8.step.isFalse.isFalse.isFalse.isFalse.isFalse =>
    rename_i s0 h0 n0 xs0 a0 b0 hs0 hn0 b s6 A s5 B s4 H s3 pa s2 pb s1 kk ss ll rr sc hc htr hhas m xl xm xr fa fb lwl lwm lwr A2 B2 gl gr pa2 pb2 hleaf hgl hgr
    simp only [s6, A, s5, B, s4, H, s3, pa, s2, pb, s1, kk, ss, ll, rr, m, xl, xm, xr, fa, fb, lwl, lwm, lwr, A2, B2, gl, gr, pa2, pb2, xs0] at hc hhas hleaf ⊢
    obtain ⟨hnone, hk0, hl0, hr0, d, hA, hcost⟩ := hc
    have hn : 1 ≤ st.xs_.size := by have := hI.nEq; simp [n0, size] at hn0; omega
    have hk : get b.2.2.2.1 b.2.2.2.2.2.2.1 = true := by simpa using hhas
    obtain ⟨hm0, hmN, kleaf, kleft, kright, kdrop⟩ := step_int hk0 hl0 hr0 hA hn hk hI.mono
    obtain ⟨sA, sB, smem, spm⟩ := mem_swap hk0 hA hk
      (decide (b.2.2.2.2.1 * get st.xs_ (Cpp.div (b.2.2.2.2.2.2.2.1 + b.2.2.2.2.2.2.2.2) 2) + b.2.2.2.2.2.1 <
        get b.2.1 b.2.2.2.2.2.2.1 * get st.xs_ (Cpp.div (b.2.2.2.2.2.2.2.1 + b.2.2.2.2.2.2.2.2) 2) +
          get b.2.2.1 b.2.2.2.2.2.2.1))
    have hdep := node_depth hA.node
    have hlen := node_len hn hA.node
    simp only [decide_eq_true_eq] at hleaf
    have hgl' := Bool.eq_false_iff.mpr hgl
    have hgr' := Bool.eq_false_iff.mpr hgr
    refine ⟨_, rfl, ⟨by simp [n0, hI.nEq], sA, sB, hA.szH, hI.mono, smem, kdrop hleaf hgl' hgr'⟩, rfl, by omega⟩
  case vc1.isTrue =>
    rename_i s0 h0 n0 xs0 a0 b0 hs0 hn0
    have hn : st.xs_.size = 0 := by have := hI.nEq; simp [n0] at hn0; omega
    refine ⟨⟨hI.nEq, hI.szA, hI.szB, hI.szH, hI.mono, fun k hk => List.mem_append_left _ (hI.mem k hk),
      fun i hi => by simp [xs0] at hi; omega⟩, rfl, by omega⟩
  case vc9.isFalse.pre =>
    rename_i s0 h0 n0 xs0 a0 b0 hs0 hn0
    have hn : 1 ≤ st.xs_.size := by have := hI.nEq; simp [n0] at hn0; omega
    have hA := addInv_start L st hI hn a b
    simp only [n0, hI.nEq, Int.toNat_natCast, fuel, a0, b0, hs0]
    refine ⟨⟨trivial, by omega, by omega, by omega, 0, by simpa using hA, by simp⟩, by omega⟩
  case vc10.isFalse.post.success.h_1 =>
    rename_i s0 h0 n0 xs0 a0 b0 hs0 hn0 rz rr' S2 A1 S1 B1 S0 H1 v hx s3 hdone
    obtain ⟨v', hv', hT, hxs, hc⟩ := hdone
    have hx' : rz.1 = some v := hx
    rw [hx'] at hv'
    obtain rfl : v = v' := Option.some.inj hv'
    exact ⟨hT, hxs, by omega⟩
  case vc11.isFalse.post.success.h_2 =>
    rename_i s0 h0 n0 xs0 a0 b0 hs0 hn0 rz rr' S2 A1 S1 B1 S0 H1 hx s3 hdone
    obtain ⟨v', hv', -⟩ := hdone
    have hx' : rz.1 = none := hx
    rw [hx'] at hv'; simp at hv'

theorem init_spec (xs : Array T) (hmono : ∀ i j, i < j → j < xs.size → xs[i]! < xs[j]!) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.LiChaoTree.init xs
    ⦃⇓ r c => ⌜TInv [] r ∧ r.xs_ = xs ∧ c = t0 + 13 + 13 * xs.size⌝⦄ := by
  mvcgen [cp.LiChaoTree.init]
  rename_i s0 h0 n0 t2 A t3 B t4 H
  simp only [n0, t2, A, t3, B, t4, H, size, replicate]
  refine ⟨⟨by simp, by simp; omega, by simp; omega, by simp; omega, hmono, fun k hk => ?_, fun i hi ℓ hℓ => by simp at hℓ⟩,
    trivial, by omega⟩
  simp only [getElem!_def, Array.getElem?_replicate] at hk
  split at hk <;> simp_all

end Proofs.Cpp.LiChaoTree
