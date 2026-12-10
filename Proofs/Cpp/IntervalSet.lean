import Proofs.Cpp.Gen.IntervalSet
import Proofs.Cpp.Lib.Basic
import Mathlib.Tactic.Ring

/-! # `IntervalSet` (library/interval/interval_set.hpp)

`Mem m x`: the integer `x` is in one of the intervals of `m`. `Valid st` says that the intervals are not empty, in
increasing order and neither overlap nor touch, and that `total` is the number of the integers. The members are proved
for `T := Int`. -/

open Std.Do Proofs.Cpp Proofs.Cpp.Gen

namespace Proofs.Cpp.IntervalSet

abbrev Seg := OMap Int Int

def Mem (m : Seg) (x : Int) : Prop := ∃ p ∈ m, p.1 ≤ x ∧ x < p.2

/-- The total length of the intervals. -/
def len : Seg → Int
  | [] => 0
  | p :: m => p.2 - p.1 + len m

/-- Nonempty intervals in increasing order that neither overlap nor touch. -/
def Sep (m : Seg) : Prop := (∀ p ∈ m, p.1 < p.2) ∧ m.Pairwise (fun p q => p.2 < q.1)

structure Valid (st : cp.IntervalSet Int) : Prop where
  sep : Sep st.seg
  total : st.total = len st.seg

theorem len_append (A B : Seg) : len (A ++ B) = len A + len B := by
  induction A with
  | nil => simp [len]
  | cons p A ih => simp only [List.cons_append, len, ih]; ring

theorem mem_append {A B : Seg} {x : Int} : Mem (A ++ B) x ↔ Mem A x ∨ Mem B x := by
  constructor
  · rintro ⟨p, hp, h⟩
    rcases List.mem_append.mp hp with hp | hp
    · exact Or.inl ⟨p, hp, h⟩
    · exact Or.inr ⟨p, hp, h⟩
  · rintro (⟨p, hp, h⟩ | ⟨p, hp, h⟩)
    · exact ⟨p, List.mem_append_left _ hp, h⟩
    · exact ⟨p, List.mem_append_right _ hp, h⟩

theorem mem_cons {p : Int × Int} {B : Seg} {x : Int} : Mem (p :: B) x ↔ (p.1 ≤ x ∧ x < p.2) ∨ Mem B x := by
  simp [Mem]

/-- The integers of the set. -/
def elems (m : Seg) : List Int := m.flatMap (fun p => (List.range (p.2 - p.1).toNat).map (fun i : Nat => p.1 + i))

theorem mem_elems (m : Seg) (x : Int) : x ∈ elems m ↔ Mem m x := by
  simp only [elems, Mem, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨p, hp, i, hi, rfl⟩
    exact ⟨p, hp, by omega, by omega⟩
  · rintro ⟨p, hp, h1, h2⟩
    exact ⟨p, hp, (x - p.1).toNat, by omega, by omega⟩

theorem sep_cons {p : Int × Int} {m : Seg} : Sep (p :: m) ↔ p.1 < p.2 ∧ (∀ q ∈ m, p.2 < q.1) ∧ Sep m := by
  simp only [Sep, List.mem_cons, forall_eq_or_imp, List.pairwise_cons]
  tauto

theorem sep_append {A B : Seg} : Sep (A ++ B) ↔ Sep A ∧ Sep B ∧ ∀ p ∈ A, ∀ q ∈ B, p.2 < q.1 := by
  simp only [Sep, List.mem_append, List.pairwise_append]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨fun p hp => h1 p (Or.inl hp), h2⟩, ⟨fun p hp => h1 p (Or.inr hp), h3⟩, h4⟩
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩
    exact ⟨fun p hp => hp.elim (h1 p) (h3 p), h2, h4, h5⟩

/-- `len` counts the integers of the set. -/
theorem elems_card (m : Seg) (h : Sep m) : (elems m).Nodup ∧ ((elems m).length : Int) = len m := by
  induction m with
  | nil => exact ⟨List.nodup_nil, rfl⟩
  | cons p m ih =>
    obtain ⟨h1, h2, h3⟩ := sep_cons.mp h
    obtain ⟨i1, i2⟩ := ih h3
    have e : elems (p :: m) = (List.range (p.2 - p.1).toNat).map (fun i : Nat => p.1 + i) ++ elems m := rfl
    rw [e]
    refine ⟨List.nodup_append.mpr ⟨?_, i1, ?_⟩, ?_⟩
    · refine (List.pairwise_map.mpr (List.Pairwise.imp ?_ List.nodup_range))
      intro a b hab e
      exact hab (by omega)
    · intro x hx y hy hxy
      subst hxy
      simp only [List.mem_map, List.mem_range] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      obtain ⟨q, hq, hq1, hq2⟩ := (mem_elems m _).mp hy
      have := h2 q hq
      omega
    · simp only [List.length_append, List.length_map, List.length_range, len]
      push_cast
      omega

/-- The position found by `upper_bound`. -/
theorem upper_split {m : Seg} (h : Sep m) (k : Int) :
    ∃ A D, m = A ++ D ∧ m.findIdx (fun p => decide (k < p.1)) = A.length ∧ (∀ p ∈ A, p.1 ≤ k) ∧ ∀ p ∈ D, k < p.1 := by
  induction m with
  | nil => exact ⟨[], [], rfl, rfl, by simp, by simp⟩
  | cons p m ih =>
    obtain ⟨h1, h2, h3⟩ := sep_cons.mp h
    by_cases hp : k < p.1
    · refine ⟨[], p :: m, rfl, by simp [List.findIdx_cons, hp], by simp, fun q hq => ?_⟩
      rcases List.mem_cons.mp hq with rfl | hq
      · exact hp
      · have := h2 q hq; omega
    · obtain ⟨A, D, i1, i2, i3, i4⟩ := ih h3
      refine ⟨p :: A, D, by rw [i1]; rfl, by simp [List.findIdx_cons, hp, i2], fun q hq => ?_, i4⟩
      rcases List.mem_cons.mp hq with rfl | hq
      · omega
      · exact i3 q hq

theorem put_append {A D : Seg} {k v : Int} (hA : ∀ p ∈ A, p.1 < k) (hD : ∀ p ∈ D, k < p.1) :
    omapPut (fun a b : Int => decide (a < b)) k v (A ++ D) = A ++ (k, v) :: D := by
  induction A with
  | nil =>
    cases D with
    | nil => rfl
    | cons q D =>
      have := hD q List.mem_cons_self
      simp [omapPut, this]
  | cons p A ih =>
    have := hA p List.mem_cons_self
    simp only [List.cons_append, omapPut]
    rw [if_neg (by simp; omega), if_pos (by simpa using this), ih (fun q hq => hA q (List.mem_cons_of_mem _ hq))]

theorem get_mid (A D : Seg) (p : Int × Int) : (A ++ p :: D)[((A.length : Nat) : Int).toNat]! = p := by
  rw [Int.toNat_natCast, getElem!_pos _ _ (by simp)]; simp

/-- The first loop position of `insert` (`s = 0`) and `erase` (`s = 1`): everything before it ends before `l`
(before or at `l`). -/
def Start (m : Seg) (s l : Int) (it : Int) : Prop :=
  ∃ A D, m = A ++ D ∧ it = (A.length : Int) ∧ (∀ p ∈ A, p.2 < l + s) ∧ ∀ p ∈ D, l + s ≤ p.2

theorem start_zero {m : Seg} (h : Sep m) (l s : Int) (hs : s ≤ 1)
    (hi : ((m.findIdx (fun p => decide (l < p.1)) : Nat) : Int) = 0) : Start m s l 0 := by
  obtain ⟨A, D, e, e2, hA, hD⟩ := upper_split h l
  have : A = [] := List.length_eq_zero_iff.mp (by omega)
  subst this
  refine ⟨[], D, e, rfl, by simp, fun p hp => ?_⟩
  have := hD p hp
  have := h.1 p (by rw [e]; simpa using hp)
  omega

theorem start_pos {m : Seg} (h : Sep m) (l s : Int) (hs : 0 ≤ s ∧ s ≤ 1) {t : Int}
    (ht : t = ((m.findIdx (fun p => decide (l < p.1)) : Nat) : Int)) (hi : t ≠ 0) :
    (omapSecond m (t - 1) < l + s → Start m s l (t - 1 + 1)) ∧
      (¬ omapSecond m (t - 1) < l + s → Start m s l (t - 1)) := by
  obtain ⟨A, D, e, e2, hA, hD⟩ := upper_split h l
  have hne : A ≠ [] := by rintro rfl; simp at e2; omega
  obtain ⟨A', p, rfl⟩ : ∃ A' p, A = A' ++ [p] := ⟨A.dropLast, A.getLast hne, (List.dropLast_append_getLast hne).symm⟩
  have et : t = (A'.length : Int) + 1 := by rw [ht, e2]; simp
  have em : m = A' ++ p :: D := by rw [e]; simp
  have hsec : omapSecond m (t - 1) = p.2 := by
    unfold omapSecond
    rw [show t - 1 = (A'.length : Int) by omega, em, get_mid]
  have hsep := sep_append.mp (em ▸ h)
  have hp1 := hA p (by simp)
  have hA' : ∀ q ∈ A', q.2 < l + s := fun q hq => by
    have := hsep.2.2 q hq p List.mem_cons_self; omega
  have hD' : ∀ q ∈ D, l + s ≤ q.2 := fun q hq => by
    have := hD q hq
    have := hsep.2.1.1 q (List.mem_cons_of_mem _ hq); omega
  rw [hsec]
  refine ⟨fun hlt => ⟨A' ++ [p], D, e, by simp; omega, fun q hq => ?_, hD'⟩,
    fun hlt => ⟨A', p :: D, em, by omega, hA', fun q hq => ?_⟩⟩
  · rcases List.mem_append.mp hq with hq | hq
    · exact hA' q hq
    · simp only [List.mem_singleton] at hq; subst hq; exact hlt
  · rcases List.mem_cons.mp hq with rfl | hq
    · omega
    · exact hD' q hq

/-- The loops: the intervals `B` are removed, `[a, b)` covers them and `[l, r)`. -/
def Lp (m : Seg) (total s l r : Int) (it a b tot : Int) (cur : Seg) (n : Nat) : Prop :=
  ∃ A B D, m = A ++ (B ++ D) ∧ cur = A ++ D ∧ it = (A.length : Int) ∧ (∀ p ∈ A, p.2 < l + s) ∧
    (∀ p ∈ B ++ D, l + s ≤ p.2) ∧ (∀ p ∈ B, p.1 + s ≤ r) ∧ tot = total - len B ∧ n = B.length ∧
    a ≤ l ∧ r ≤ b ∧ (∀ p ∈ B, a ≤ p.1 ∧ p.2 ≤ b) ∧ (a = l ∨ ∃ p ∈ B, a = p.1) ∧ (b = r ∨ ∃ p ∈ B, b = p.2)

theorem lp_init {m : Seg} {total s l r it : Int} (h : Start m s l it) : Lp m total s l r it l r total m 0 := by
  obtain ⟨A, D, e, e2, hA, hD⟩ := h
  exact ⟨A, [], D, e, e, e2, hA, hD, by simp, by simp [len], rfl, le_refl _, le_refl _, by simp, Or.inl rfl, Or.inl rfl⟩

theorem lp_step {m : Seg} {total s l r it a b tot : Int} {cur : Seg} {n : Nat}
    (h : Lp m total s l r it a b tot cur n) (he : it ≠ omapEnd cur) (hr : omapFirst cur it + s ≤ r) :
    Lp m total s l r it (min a (omapFirst cur it)) (max b (omapSecond cur it))
      (tot - (omapSecond cur it - omapFirst cur it)) (cur.eraseIdx it.toNat) (n + 1) ∧
      (cur.eraseIdx it.toNat).length + 1 = cur.length := by
  obtain ⟨A, B, D, e1, e2, e3, hA, hBD, hB, ht, hn, ha, hb, hab, ea, eb⟩ := h
  cases D with
  | nil => exact absurd (by rw [e3, e2]; simp [omapEnd]) he
  | cons p D =>
    have hf : omapFirst cur it = p.1 := by unfold omapFirst; rw [e2, e3, get_mid]
    have hs : omapSecond cur it = p.2 := by unfold omapSecond; rw [e2, e3, get_mid]
    have her : cur.eraseIdx it.toNat = A ++ D := by
      rw [e2, e3, Int.toNat_natCast, List.eraseIdx_append_of_length_le (le_refl _)]; simp
    rw [hf] at hr ⊢
    rw [hs, her]
    refine ⟨⟨A, B ++ [p], D, by rw [e1]; simp, rfl, e3, hA, fun q hq => hBD q (by simpa using hq), fun q hq => ?_, ?_,
      by simp [hn], by omega, by omega, fun q hq => ?_, ?_, ?_⟩, by rw [e2]; simp; omega⟩
    · rcases List.mem_append.mp hq with hq | hq
      · exact hB q hq
      · simp only [List.mem_singleton] at hq; subst hq; exact hr
    · rw [ht, len_append]; simp only [len]; ring
    · rcases List.mem_append.mp hq with hq | hq
      · have := hab q hq; omega
      · simp only [List.mem_singleton] at hq; subst hq; omega
    · rcases le_total a p.1 with h | h
      · rw [min_eq_left h]
        rcases ea with ea | ⟨q, hq, ea⟩
        · exact Or.inl ea
        · exact Or.inr ⟨q, List.mem_append_left _ hq, ea⟩
      · rw [min_eq_right h]; exact Or.inr ⟨p, by simp, rfl⟩
    · rcases le_total b p.2 with h | h
      · rw [max_eq_right h]; exact Or.inr ⟨p, by simp, rfl⟩
      · rw [max_eq_left h]
        rcases eb with eb | ⟨q, hq, eb⟩
        · exact Or.inl eb
        · exact Or.inr ⟨q, List.mem_append_left _ hq, eb⟩

/-- The state after the loop: the remaining intervals are away from `[l, r)`. -/
theorem lp_done {m : Seg} {total s l r it a b tot : Int} {cur : Seg} {n : Nat} (hm : Sep m)
    (h : Lp m total s l r it a b tot cur n) (he : it = omapEnd cur ∨ ¬ omapFirst cur it + s ≤ r) :
    ∃ A B D, m = A ++ (B ++ D) ∧ cur = A ++ D ∧ (∀ p ∈ A, p.2 < l + s) ∧ (∀ p ∈ D, r < p.1 + s) ∧
      (∀ p ∈ B, l + s ≤ p.2 ∧ p.1 + s ≤ r ∧ a ≤ p.1 ∧ p.2 ≤ b) ∧ tot = total - len B ∧ n = B.length ∧ a ≤ l ∧ r ≤ b ∧
      (a = l ∨ ∃ p ∈ B, a = p.1) ∧ (b = r ∨ ∃ p ∈ B, b = p.2) := by
  obtain ⟨A, B, D, e1, e2, e3, hA, hBD, hB, ht, hn, ha, hb, hab, ea, eb⟩ := h
  refine ⟨A, B, D, e1, e2, hA, ?_, fun p hp => ⟨hBD p (List.mem_append_left _ hp), hB p hp, hab p hp⟩, ht, hn, ha, hb,
    ea, eb⟩
  cases D with
  | nil => simp
  | cons p D =>
    have hp : r < p.1 + s := by
      rcases he with he | he
      · exfalso; rw [e3, e2] at he; simp [omapEnd] at he; omega
      · have hf : omapFirst cur it = p.1 := by unfold omapFirst; rw [e2, e3, get_mid]
        omega
    have hs := (sep_append.mp (sep_append.mp (e1 ▸ hm)).2.1).2.1
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hp
    · have := (sep_cons.mp hs).2.1 q hq
      have := (sep_cons.mp hs).1
      omega

theorem taut1 {p q r s : Prop} : p ∨ (q ∨ s) ∨ r ↔ (p ∨ q ∨ r) ∨ s := by tauto

theorem taut2 {p q r s u v : Prop} (k1 : p → ¬ s) (k2 : r → ¬ s) (k3 : q ∧ ¬ s → u ∨ v) (k4 : u → q ∧ ¬ s)
    (k5 : v → q ∧ ¬ s) : (p ∨ u) ∨ (v ∨ r) ↔ (p ∨ q ∨ r) ∧ ¬ s := by tauto

theorem insert_done {st : cp.IntervalSet Int} (hv : Valid st) {l r : Int} (hlr : l < r) {it a b tot : Int} {cur : Seg}
    {n : Nat} (h : Lp st.seg st.total 0 l r it a b tot cur n)
    (he : it = omapEnd cur ∨ ¬ omapFirst cur it + 0 ≤ r) :
    Valid ⟨omapPut (fun a b : Int => decide (a < b)) a b cur, tot + (b - a)⟩ ∧
      (∀ x, Mem (omapPut (fun a b : Int => decide (a < b)) a b cur) x ↔ Mem st.seg x ∨ (l ≤ x ∧ x < r)) ∧
      (omapPut (fun a b : Int => decide (a < b)) a b cur).length + n = st.seg.length + 1 ∧ cur.length + n = st.seg.length := by
  obtain ⟨A, B, D, e1, e2, hA, hD, hB, ht, hn, ha, hb, ea, eb⟩ := lp_done hv.sep h he
  have hs := hv.sep
  rw [e1] at hs
  obtain ⟨s1, s2, s3⟩ := sep_append.mp hs
  obtain ⟨s4, s5, s6⟩ := sep_append.mp s2
  have hAa : ∀ p ∈ A, p.2 < a := fun p hp => by
    rcases ea with ea | ⟨q, hq, ea⟩
    · have := hA p hp; omega
    · have := s3 p hp q (List.mem_append_left _ hq); omega
  have hDb : ∀ p ∈ D, b < p.1 := fun p hp => by
    rcases eb with eb | ⟨q, hq, eb⟩
    · have := hD p hp; omega
    · have := s6 q hq p hp; omega
  have e : omapPut (fun a b : Int => decide (a < b)) a b cur = A ++ (a, b) :: D := by
    rw [e2]
    refine put_append (fun p hp => ?_) (fun p hp => ?_)
    · have := hAa p hp; have := s1.1 p hp; omega
    · have := hDb p hp; omega
  rw [e]
  refine ⟨⟨?_, ?_⟩, fun x => ?_, ?_, ?_⟩
  · refine sep_append.mpr ⟨s1, sep_cons.mpr ⟨by show a < b; omega, hDb, s5⟩, fun p hp q hq => ?_⟩
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hAa p hp
    · exact s3 p hp q (List.mem_append_right _ hq)
  · show tot + (b - a) = len (A ++ (a, b) :: D)
    rw [ht, hv.total, e1, len_append, len_append, len_append]; simp only [len]; ring
  · rw [e1, mem_append, mem_append, mem_cons, mem_append]
    have key : (a ≤ x ∧ x < b) ↔ (Mem B x ∨ (l ≤ x ∧ x < r)) := by
      constructor
      · rintro ⟨h1, h2⟩
        by_cases hx1 : l ≤ x
        · by_cases hx2 : x < r
          · exact Or.inr ⟨hx1, hx2⟩
          · rcases eb with eb | ⟨q, hq, eb⟩
            · omega
            · have := hB q hq; exact Or.inl ⟨q, hq, by omega, by omega⟩
        · rcases ea with ea | ⟨q, hq, ea⟩
          · omega
          · have := hB q hq; exact Or.inl ⟨q, hq, by omega, by omega⟩
      · rintro (⟨q, hq, h1, h2⟩ | h)
        · have := hB q hq; omega
        · omega
    show Mem A x ∨ (a ≤ x ∧ x < b) ∨ Mem D x ↔ _
    rw [key]; exact taut1
  · rw [e1, hn]; simp; omega
  · rw [e1, e2, hn]; simp; omega

/-- The result of `erase` after the loop. -/
def cutSeg (l r a b : Int) (cur : Seg) : Seg :=
  let c := if a < l then omapPut (fun a b : Int => decide (a < b)) a l cur else cur
  if r < b then omapPut (fun a b : Int => decide (a < b)) r b c else c

theorem erase_done {st : cp.IntervalSet Int} (hv : Valid st) {l r : Int} (hlr : l < r) {it a b tot : Int} {cur : Seg}
    {n : Nat} (h : Lp st.seg st.total 1 l r it a b tot cur n)
    (he : it = omapEnd cur ∨ ¬ omapFirst cur it + 1 ≤ r) :
    Valid ⟨cutSeg l r a b cur, tot + (if a < l then l - a else 0) + (if r < b then b - r else 0)⟩ ∧
      (∀ x, Mem (cutSeg l r a b cur) x ↔ Mem st.seg x ∧ ¬ (l ≤ x ∧ x < r)) ∧
      (cutSeg l r a b cur).length + n ≤ st.seg.length + 2 ∧ cur.length + n = st.seg.length ∧
      (if a < l then omapPut (fun a b : Int => decide (a < b)) a l cur else cur).length ≤ cur.length + 1 := by
  obtain ⟨A, B, D, e1, e2, hA, hD, hB, ht, hn, ha, hb, ea, eb⟩ := lp_done hv.sep h he
  have hs := hv.sep
  rw [e1] at hs
  obtain ⟨s1, s2, s3⟩ := sep_append.mp hs
  obtain ⟨s4, s5, s6⟩ := sep_append.mp s2
  -- the pieces of `B` that stay
  let L : Seg := if a < l then [(a, l)] else []
  let R : Seg := if r < b then [(r, b)] else []
  have hAa : a < l → ∀ p ∈ A, p.2 < a := fun h0 p hp => by
    rcases ea with ea | ⟨q, hq, ea⟩
    · omega
    · have := s3 p hp q (List.mem_append_left _ hq); omega
  have hDb : r < b → ∀ p ∈ D, b < p.1 := fun h0 p hp => by
    rcases eb with eb | ⟨q, hq, eb⟩
    · omega
    · have := s6 q hq p hp; omega
  have ec : (if a < l then omapPut (fun a b : Int => decide (a < b)) a l cur else cur) = (A ++ L) ++ D := by
    simp only [L]
    split
    · next h0 =>
      rw [e2, put_append (fun p hp => ?_) (fun p hp => ?_)]
      · simp
      · have := hAa h0 p hp; have := s1.1 p hp; omega
      · have := hD p hp; omega
    · rw [e2]; simp
  have hL : ∀ p ∈ L, p = (a, l) ∧ a < l := fun p hp => by
    simp only [L] at hp; split at hp
    · next h0 => exact ⟨by simpa using hp, h0⟩
    · simp at hp
  have hR : ∀ p ∈ R, p = (r, b) ∧ r < b := fun p hp => by
    simp only [R] at hp; split at hp
    · next h0 => exact ⟨by simpa using hp, h0⟩
    · simp at hp
  have hAL : ∀ p ∈ A ++ L, p.1 < p.2 ∧ p.2 < l + 1 := fun p hp => by
    rcases List.mem_append.mp hp with hp | hp
    · exact ⟨s1.1 p hp, hA p hp⟩
    · obtain ⟨rfl, h0⟩ := hL p hp; exact ⟨h0, by show l < l + 1; omega⟩
  have e : cutSeg l r a b cur = (A ++ L) ++ (R ++ D) := by
    unfold cutSeg
    simp only [ec, R]
    split
    · next h0 =>
      rw [put_append (fun p hp => ?_) (fun p hp => ?_)]
      · simp
      · have := hAL p hp; omega
      · have := hDb h0 p hp; omega
    · simp
  have lenL : len L = if a < l then l - a else 0 := by simp only [L]; split <;> simp [len]
  have lenR : len R = if r < b then b - r else 0 := by simp only [R]; split <;> simp [len]
  have cntL : L.length ≤ 1 := by simp only [L]; split <;> simp
  have cntR : R.length ≤ 1 := by simp only [R]; split <;> simp
  rw [e, ec, ← lenL, ← lenR]
  refine ⟨⟨?_, ?_⟩, fun x => ?_, ?_, ?_, ?_⟩
  · refine sep_append.mpr ⟨sep_append.mpr ⟨s1, ?_, fun p hp q hq => ?_⟩,
      sep_append.mpr ⟨?_, s5, fun p hp q hq => ?_⟩, fun p hp q hq => ?_⟩
    · refine ⟨fun p hp => ?_, ?_⟩
      · obtain ⟨rfl, h0⟩ := hL p hp; exact h0
      · simp only [L]; split <;> simp
    · obtain ⟨rfl, h0⟩ := hL q hq; exact hAa h0 p hp
    · refine ⟨fun p hp => ?_, ?_⟩
      · obtain ⟨rfl, h0⟩ := hR p hp; exact h0
      · simp only [R]; split <;> simp
    · obtain ⟨rfl, h0⟩ := hR p hp; exact hDb h0 q hq
    · have h1 := hAL p hp
      rcases List.mem_append.mp hq with hq | hq
      · obtain ⟨rfl, h0⟩ := hR q hq; show p.2 < r; omega
      · rcases List.mem_append.mp hp with hp | hp
        · exact s3 p hp q (List.mem_append_right _ hq)
        · obtain ⟨rfl, h0⟩ := hL p hp
          have := hD q hq; show l < q.1; omega
  · show tot + len L + len R = len ((A ++ L) ++ (R ++ D))
    rw [ht, hv.total, e1]; simp only [len_append]; ring
  · rw [e1, mem_append, mem_append, mem_append, mem_append, mem_append]
    have k1 : Mem A x → ¬ (l ≤ x ∧ x < r) := by
      rintro ⟨q, hq, h1, h2⟩; have := hA q hq; omega
    have k2 : Mem D x → ¬ (l ≤ x ∧ x < r) := by
      rintro ⟨q, hq, h1, h2⟩; have := hD q hq; omega
    have k3 : Mem B x ∧ ¬ (l ≤ x ∧ x < r) → Mem L x ∨ Mem R x := by
      rintro ⟨⟨q, hq, h1, h2⟩, h3⟩
      have := hB q hq
      by_cases hx : x < l
      · left
        refine ⟨(a, l), ?_, by show a ≤ x; omega, hx⟩
        simp only [L]; rw [if_pos (by omega)]; simp
      · right
        refine ⟨(r, b), ?_, by show r ≤ x; omega, by show x < b; omega⟩
        simp only [R]; rw [if_pos (by omega)]; simp
    have k4 : Mem L x → Mem B x ∧ ¬ (l ≤ x ∧ x < r) := by
      rintro ⟨q, hq, h1, h2⟩
      obtain ⟨rfl, h0⟩ := hL q hq
      have h1 : a ≤ x := h1
      have h2 : x < l := h2
      rcases ea with ea | ⟨q, hq, ea⟩
      · omega
      · have := hB q hq; exact ⟨⟨q, hq, by omega, by omega⟩, by omega⟩
    have k5 : Mem R x → Mem B x ∧ ¬ (l ≤ x ∧ x < r) := by
      rintro ⟨q, hq, h1, h2⟩
      obtain ⟨rfl, h0⟩ := hR q hq
      have h1 : r ≤ x := h1
      have h2 : x < b := h2
      rcases eb with eb | ⟨q, hq, eb⟩
      · omega
      · have := hB q hq; exact ⟨⟨q, hq, by omega, by omega⟩, by omega⟩
    exact taut2 k1 k2 k3 k4 k5
  · rw [e1, hn]; simp; omega
  · rw [e1, e2, hn]; simp; omega
  · rw [e2]; simp; omega

theorem mem_at {m : Seg} (h : Sep m) (x : Int) {t : Int}
    (ht : t = ((m.findIdx (fun p => decide (x < p.1)) : Nat) : Int)) :
    (t = 0 → ¬ Mem m x) ∧ (t ≠ 0 → ¬ x < omapSecond m (t - 1) → ¬ Mem m x) ∧
      (t ≠ 0 → x < omapSecond m (t - 1) → omapFirst m (t - 1) ≤ x ∧
        (∀ y, omapFirst m (t - 1) ≤ y → y < omapSecond m (t - 1) → Mem m y) ∧ ¬ Mem m (omapFirst m (t - 1) - 1) ∧
        ¬ Mem m (omapSecond m (t - 1))) := by
  obtain ⟨A, D, e, e2, hA, hD⟩ := upper_split h x
  by_cases h0 : t = 0
  · have : A = [] := List.length_eq_zero_iff.mp (by omega)
    subst this
    refine ⟨fun _ => ?_, fun h => absurd h0 h, fun h => absurd h0 h⟩
    rintro ⟨q, hq, h1, h2⟩
    rw [e] at hq
    have := hD q (by simpa using hq); omega
  · have hne : A ≠ [] := by rintro rfl; simp at e2; omega
    obtain ⟨A', p, rfl⟩ : ∃ A' p, A = A' ++ [p] := ⟨A.dropLast, A.getLast hne, (List.dropLast_append_getLast hne).symm⟩
    have et : t = (A'.length : Int) + 1 := by rw [ht, e2]; simp
    have em : m = A' ++ p :: D := by rw [e]; simp
    have hsec : omapSecond m (t - 1) = p.2 := by
      unfold omapSecond; rw [show t - 1 = (A'.length : Int) by omega, em, get_mid]
    have hfst : omapFirst m (t - 1) = p.1 := by
      unfold omapFirst; rw [show t - 1 = (A'.length : Int) by omega, em, get_mid]
    obtain ⟨s1, s2, s3⟩ := sep_append.mp (em ▸ h)
    obtain ⟨p1, p2, p3⟩ := sep_cons.mp s2
    have hpx := hA p (by simp)
    have hmem : ∀ y, Mem m y → (∃ q ∈ A', q.1 ≤ y ∧ y < q.2 ∧ q.2 < p.1) ∨ (p.1 ≤ y ∧ y < p.2) ∨ p.2 < y ∧ x < y := by
      rintro y ⟨q, hq, h1, h2⟩
      rw [em] at hq
      rcases List.mem_append.mp hq with hq | hq
      · exact Or.inl ⟨q, hq, h1, h2, s3 q hq p List.mem_cons_self⟩
      · rcases List.mem_cons.mp hq with rfl | hq
        · exact Or.inr (Or.inl ⟨h1, h2⟩)
        · have := p2 q hq; have := hD q hq; exact Or.inr (Or.inr ⟨by omega, by omega⟩)
    rw [hsec, hfst]
    refine ⟨fun h => absurd h h0, fun _ hx hm => ?_, fun _ hx => ⟨hpx, fun y h1 h2 => ?_, fun hm => ?_, fun hm => ?_⟩⟩
    · rcases hmem x hm with ⟨q, _, h1, h2, h3⟩ | h | h <;> omega
    · exact ⟨p, by rw [em]; simp, h1, h2⟩
    · rcases hmem _ hm with ⟨q, _, h1, h2, h3⟩ | h | h <;> omega
    · rcases hmem _ hm with ⟨q, _, h1, h2, h3⟩ | h | h <;> omega

theorem init_spec (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.IntervalSet.init (T := Int)
    ⦃⇓ st c => ⌜Valid st ∧ (∀ x, ¬ Mem st.seg x) ∧ st.seg = [] ∧ c = t0 + 1⌝⦄ := by
  mvcgen [cp.IntervalSet.init]
  rename_i s hs
  have h0 : ∀ x, ¬ Mem [] x := fun x h => by obtain ⟨p, hp, _⟩ := h; simp at hp
  have h1 : Sep [] := ⟨by simp, List.Pairwise.nil⟩
  exact ⟨⟨h1, rfl⟩, h0, rfl, by omega⟩

theorem size_spec (st : cp.IntervalSet Int) (hv : Valid st) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.IntervalSet.size_ st
    ⦃⇓ r c => ⌜(∃ e : List Int, e.Nodup ∧ (∀ x, x ∈ e ↔ Mem st.seg x) ∧ r.1 = e.length) ∧ r.2 = st ∧ c = t0 + 1⌝⦄ := by
  have := elems_card st.seg hv.sep
  mvcgen [cp.IntervalSet.size_]
  exact ⟨⟨elems st.seg, this.1, mem_elems st.seg, by rw [this.2]; exact hv.total⟩, rfl, by omega⟩

/-- The answer of `covering`. -/
def Cov (m : Seg) (x : Int) (p : Int × Int) : Prop :=
  (Mem m x → p.1 ≤ x ∧ x < p.2 ∧ (∀ y, p.1 ≤ y → y < p.2 → Mem m y) ∧ ¬ Mem m (p.1 - 1) ∧ ¬ Mem m p.2) ∧
    (¬ Mem m x → p = (x, x))

theorem covering_spec (st : cp.IntervalSet Int) (hv : Valid st) (x : Int) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.IntervalSet.covering st x
    ⦃⇓ r c => ⌜Cov st.seg x r.1 ∧ r.2 = st ∧ c ≤ t0 + 2 + omapLookupCost st.seg.length⌝⦄ := by
  have hm := mem_at hv.sep x rfl
  obtain ⟨m1, m2, m3⟩ := hm
  mvcgen [cp.IntervalSet.covering, omapUpper]
  case vc1.isTrue =>
    rename_i s hs seg total h
    rw [decide_eq_true_eq] at h
    exact ⟨⟨fun hm => absurd hm (m1 h), fun _ => rfl⟩, rfl, by show s + 1 + omapLookupCost st.seg.length ≤ _; omega⟩
  case vc2.isFalse.isTrue =>
    rename_i s hs seg total h it h2
    rw [decide_eq_true_eq] at h h2
    have h2 : omapSecond st.seg (((st.seg.findIdx (fun p => decide (x < p.1)) : Nat) : Int) - 1) ≤ x := h2
    exact ⟨⟨fun hm => absurd hm (m2 h (by omega)), fun _ => rfl⟩, rfl,
      by show s + 1 + omapLookupCost st.seg.length + 1 ≤ _; omega⟩
  case vc3.isFalse.isFalse =>
    rename_i s hs seg total h it h2
    rw [decide_eq_true_eq] at h h2
    have h2 : ¬ omapSecond st.seg (((st.seg.findIdx (fun p => decide (x < p.1)) : Nat) : Int) - 1) ≤ x := h2
    obtain ⟨c1, c2, c3, c4⟩ := m3 h (by omega)
    refine ⟨⟨fun _ => ⟨c1, by show x < omapSecond st.seg (((st.seg.findIdx (fun p => decide (x < p.1)) : Nat) : Int) - 1); omega, c2, c3, c4⟩, fun hm => ?_⟩, rfl,
      by show s + 1 + omapLookupCost st.seg.length + 1 ≤ _; omega⟩
    exact absurd (c2 x c1 (by omega)) hm

theorem mex_spec (st : cp.IntervalSet Int) (hv : Valid st) (x : Int) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.IntervalSet.mex st x
    ⦃⇓ r c => ⌜x ≤ r.1 ∧ ¬ Mem st.seg r.1 ∧ (∀ y, x ≤ y → y < r.1 → Mem st.seg y) ∧ r.2 = st ∧
      c ≤ t0 + 3 + omapLookupCost st.seg.length⌝⦄ := by
  have hC := fun st hv => covering_spec st hv x
  mvcgen [cp.IntervalSet.mex, hC]
  rename_i s hs seg total r seg2 total2 s2 h
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  have h1 : Mem st.seg x → _ := h1
  have h2 : ¬ Mem st.seg x → _ := h2
  have h3 : r.2 = st := h3
  have h4 : s2 ≤ s + 1 + 2 + omapLookupCost st.seg.length := h4
  have e : (⟨seg2, total2⟩ : cp.IntervalSet Int) = st := by rw [← h3]
  by_cases hx : Mem st.seg x
  · obtain ⟨c1, c2, c3, c4, c5⟩ := h1 hx
    exact ⟨by omega, c5, fun y y1 y2 => c3 y (by omega) y2, e, by omega⟩
  · have := h2 hx
    rw [this]
    exact ⟨le_refl _, hx, fun y y1 y2 => by have y2 : y < x := y2; omega, e, by omega⟩

theorem contains_spec (st : cp.IntervalSet Int) (hv : Valid st) (x : Int) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.IntervalSet.contains st x
    ⦃⇓ r c => ⌜(r.1 = true ↔ Mem st.seg x) ∧ r.2 = st ∧ c ≤ t0 + 2 + omapLookupCost st.seg.length⌝⦄ := by
  have hm := mem_at hv.sep x rfl
  obtain ⟨m1, m2, m3⟩ := hm
  mvcgen [cp.IntervalSet.contains, omapUpper]
  case vc1.isTrue =>
    rename_i s hs seg total h
    rw [decide_eq_true_eq] at h
    exact ⟨⟨fun h => by simp at h, fun hm => absurd hm (m1 h)⟩, rfl,
      by show s + 1 + omapLookupCost st.seg.length ≤ _; omega⟩
  case vc2.isFalse =>
    rename_i s hs seg total h it
    rw [decide_eq_true_eq] at h
    refine ⟨?_, rfl, by show s + 1 + omapLookupCost st.seg.length + 1 ≤ _; omega⟩
    rw [decide_eq_true_eq]
    show x < omapSecond st.seg (((st.seg.findIdx (fun p => decide (x < p.1)) : Nat) : Int) - 1) ↔ _
    refine ⟨fun h2 => ?_, fun hm => by_contra (fun h2 => m2 h h2 hm)⟩
    obtain ⟨c1, c2, _⟩ := m3 h h2
    exact c2 x c1 h2

theorem loop_stop {it : Int} {cur : Seg} {p : Prop} [Decidable p]
    (h : (!(decide (it ≠ omapEnd cur) && decide p)) = true) : it = omapEnd cur ∨ ¬ p := by
  by_cases h1 : it = omapEnd cur
  · exact Or.inl h1
  · refine Or.inr (fun hp => ?_)
    simp [h1, hp] at h

theorem loop_go {it : Int} {cur : Seg} {p : Prop} [Decidable p]
    (h : ¬ (!(decide (it ≠ omapEnd cur) && decide p)) = true) : it ≠ omapEnd cur ∧ p := by
  simpa using h

theorem cost_mono {a b : Nat} (h : a ≤ b) : omapLookupCost a ≤ omapLookupCost b := by
  unfold omapLookupCost
  have := Proofs.Cpp.log2_mono2 (a + 1) (b + 1) (by omega)
  omega

theorem insert_spec (st : cp.IntervalSet Int) (hv : Valid st) (l r : Int) (hb : st.seg.length < 2 ^ 63) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.IntervalSet.insert st l r
    ⦃⇓ q c => ⌜Valid q ∧ (∀ x, Mem q.seg x ↔ Mem st.seg x ∨ (l ≤ x ∧ x < r)) ∧
      c + 2 * q.seg.length ≤ t0 + 2 * st.seg.length + 6 + 2 * omapLookupCost st.seg.length⌝⦄ := by
  have hz : ((st.seg.findIdx (fun p => decide (l < p.1)) : Nat) : Int) = 0 → Start st.seg 0 l 0 :=
    start_zero hv.sep l 0 (by omega)
  have hp := fun h0 => start_pos hv.sep l 0 (by omega) rfl h0
  mvcgen [cp.IntervalSet.insert, omapUpper, omapErase, omapSet]
  case vc1.inv =>
    exact ⟨fun q c => ⌜∃ n, Lp st.seg st.total 0 l r (((st.seg.findIdx (fun p => decide (l < p.1)) : Nat) : Int) - 1 + 1) q.2.2.1 q.2.2.2 q.2.1 q.1 n ∧ c ≤ t0 + 3 + omapLookupCost st.seg.length + 2 * n⌝,
      fun q c => ⌜∃ n, Lp st.seg st.total 0 l r (((st.seg.findIdx (fun p => decide (l < p.1)) : Nat) : Int) - 1 + 1) q.2.2.1 q.2.2.2 q.2.1 q.1 n ∧
        ((((st.seg.findIdx (fun p => decide (l < p.1)) : Nat) : Int) - 1 + 1) = omapEnd q.1 ∨ ¬ omapFirst q.1 (((st.seg.findIdx (fun p => decide (l < p.1)) : Nat) : Int) - 1 + 1) + 0 ≤ r) ∧ c ≤ t0 + 4 + omapLookupCost st.seg.length + 2 * n⌝, fun q => q.1.length⟩
  case vc2.step.isTrue =>
    rename_i s0 hs0 seg0 total0 jp1 hlr jp2 hne it hsec it2 q cur ss1 tot ss2 a b s hI hd
    obtain ⟨n, h1, h2⟩ := hI
    refine ⟨n, h1, ?_, by omega⟩
    rcases loop_stop hd with h | h
    · exact Or.inl h
    · refine Or.inr (fun h3 => h ?_)
      have h3 : omapFirst cur (((st.seg.findIdx (fun p => decide (l < p.1)) : Nat) : Int) - 1 + 1) + 0 ≤ r := h3
      show omapFirst cur (((st.seg.findIdx (fun p => decide (l < p.1)) : Nat) : Int) - 1 + 1) ≤ r
      omega
  case vc3.step.isFalse =>
    rename_i s0 hs0 seg0 total0 jp1 hlr jp2 hne it hsec it2 q cur ss1 tot ss2 a b s hI hd a2 b2 tot2
    obtain ⟨n, h1, h2⟩ := hI
    obtain ⟨g1, g2⟩ := loop_go hd
    have g2 : omapFirst cur (((st.seg.findIdx (fun p => decide (l < p.1)) : Nat) : Int) - 1 + 1) ≤ r := g2
    obtain ⟨h3, h4⟩ := lp_step h1 g1 (show omapFirst cur (((st.seg.findIdx (fun p => decide (l < p.1)) : Nat) : Int) - 1 + 1) + 0 ≤ r by omega)
    refine ⟨⟨n + 1, h3, by omega⟩, ?_⟩
    have h4 : (cur.eraseIdx ((((st.seg.findIdx (fun p => decide (l < p.1)) : Nat) : Int) - 1 + 1)).toNat).length + 1 = cur.length := h4
    show (cur.eraseIdx ((((st.seg.findIdx (fun p => decide (l < p.1)) : Nat) : Int) - 1 + 1)).toNat).length < cur.length
    omega
  case vc4.isTrue.isTrue.isTrue.pre =>
    rename_i s0 hs0 seg0 total0 jp1 hlr jp2 hne it hsec it2
    have hne : ((st.seg.findIdx (fun p => decide (l < p.1)) : Nat) : Int) ≠ 0 := by simpa using hne
    rw [decide_eq_true_eq] at hsec
    have hsec : omapSecond st.seg (((st.seg.findIdx (fun p => decide (l < p.1)) : Nat) : Int) - 1) < l := hsec
    have hst : Start st.seg 0 l (((st.seg.findIdx (fun p => decide (l < p.1)) : Nat) : Int) - 1 + 1) := (hp hne).1 (by omega)
    refine ⟨⟨0, lp_init hst, ?_⟩, ?_⟩
    · show s0 + 1 + omapLookupCost st.seg.length + 1 + 1 ≤ _
      omega
    · show st.seg.length < 2 ^ 64
      omega
  case vc5.isTrue.isTrue.isTrue.post.success =>
    rename_i s0 hs0 seg0 total0 jp1 hlr jp2 hne it hsec it2 q cur ss1 tot ss2 a b s hI tot2
    obtain ⟨n, h1, he, h2⟩ := hI
    rw [decide_eq_true_eq] at hlr
    obtain ⟨g1, g2, g3, g4⟩ := insert_done hv hlr h1 he
    have g3 : (omapPut (fun a b : Int => decide (a < b)) a b cur).length + n = st.seg.length + 1 := g3
    have g4 : cur.length + n = st.seg.length := g4
    have := cost_mono (show cur.length ≤ st.seg.length by omega)
    exact ⟨g1, g2, by omega⟩
  case vc6.inv =>
    exact ⟨fun q c => ⌜∃ n, Lp st.seg st.total 0 l r (((st.seg.findIdx (fun p => decide (l < p.1)) : Nat) : Int) - 1) q.2.2.1 q.2.2.2 q.2.1 q.1 n ∧ c ≤ t0 + 3 + omapLookupCost st.seg.length + 2 * n⌝,
      fun q c => ⌜∃ n, Lp st.seg st.total 0 l r (((st.seg.findIdx (fun p => decide (l < p.1)) : Nat) : Int) - 1) q.2.2.1 q.2.2.2 q.2.1 q.1 n ∧
        ((((st.seg.findIdx (fun p => decide (l < p.1)) : Nat) : Int) - 1) = omapEnd q.1 ∨ ¬ omapFirst q.1 (((st.seg.findIdx (fun p => decide (l < p.1)) : Nat) : Int) - 1) + 0 ≤ r) ∧ c ≤ t0 + 4 + omapLookupCost st.seg.length + 2 * n⌝, fun q => q.1.length⟩
  case vc7.step.isTrue =>
    rename_i s0 hs0 seg0 total0 jp1 hlr jp2 hne it hsec q cur ss1 tot ss2 a b s hI hd
    obtain ⟨n, h1, h2⟩ := hI
    refine ⟨n, h1, ?_, by omega⟩
    rcases loop_stop hd with h | h
    · exact Or.inl h
    · refine Or.inr (fun h3 => h ?_)
      have h3 : omapFirst cur (((st.seg.findIdx (fun p => decide (l < p.1)) : Nat) : Int) - 1) + 0 ≤ r := h3
      show omapFirst cur (((st.seg.findIdx (fun p => decide (l < p.1)) : Nat) : Int) - 1) ≤ r
      omega
  case vc8.step.isFalse =>
    rename_i s0 hs0 seg0 total0 jp1 hlr jp2 hne it hsec q cur ss1 tot ss2 a b s hI hd a2 b2 tot2
    obtain ⟨n, h1, h2⟩ := hI
    obtain ⟨g1, g2⟩ := loop_go hd
    have g2 : omapFirst cur (((st.seg.findIdx (fun p => decide (l < p.1)) : Nat) : Int) - 1) ≤ r := g2
    obtain ⟨h3, h4⟩ := lp_step h1 g1 (show omapFirst cur (((st.seg.findIdx (fun p => decide (l < p.1)) : Nat) : Int) - 1) + 0 ≤ r by omega)
    refine ⟨⟨n + 1, h3, by omega⟩, ?_⟩
    have h4 : (cur.eraseIdx ((((st.seg.findIdx (fun p => decide (l < p.1)) : Nat) : Int) - 1)).toNat).length + 1 = cur.length := h4
    show (cur.eraseIdx ((((st.seg.findIdx (fun p => decide (l < p.1)) : Nat) : Int) - 1)).toNat).length < cur.length
    omega
  case vc9.isTrue.isTrue.isFalse.pre =>
    rename_i s0 hs0 seg0 total0 jp1 hlr jp2 hne it hsec
    have hne : ((st.seg.findIdx (fun p => decide (l < p.1)) : Nat) : Int) ≠ 0 := by simpa using hne
    rw [decide_eq_true_eq] at hsec
    have hsec : ¬ omapSecond st.seg (((st.seg.findIdx (fun p => decide (l < p.1)) : Nat) : Int) - 1) < l := hsec
    have hst : Start st.seg 0 l (((st.seg.findIdx (fun p => decide (l < p.1)) : Nat) : Int) - 1) := (hp hne).2 (by omega)
    refine ⟨⟨0, lp_init hst, ?_⟩, ?_⟩
    · show s0 + 1 + omapLookupCost st.seg.length + 1 ≤ _
      omega
    · show st.seg.length < 2 ^ 64
      omega
  case vc10.isTrue.isTrue.isFalse.post.success =>
    rename_i s0 hs0 seg0 total0 jp1 hlr jp2 hne it hsec q cur ss1 tot ss2 a b s hI tot2
    obtain ⟨n, h1, he, h2⟩ := hI
    rw [decide_eq_true_eq] at hlr
    obtain ⟨g1, g2, g3, g4⟩ := insert_done hv hlr h1 he
    have g3 : (omapPut (fun a b : Int => decide (a < b)) a b cur).length + n = st.seg.length + 1 := g3
    have g4 : cur.length + n = st.seg.length := g4
    have := cost_mono (show cur.length ≤ st.seg.length by omega)
    exact ⟨g1, g2, by omega⟩
  case vc11.inv =>
    exact ⟨fun q c => ⌜∃ n, Lp st.seg st.total 0 l r (((st.seg.findIdx (fun p => decide (l < p.1)) : Nat) : Int)) q.2.2.1 q.2.2.2 q.2.1 q.1 n ∧ c ≤ t0 + 3 + omapLookupCost st.seg.length + 2 * n⌝,
      fun q c => ⌜∃ n, Lp st.seg st.total 0 l r (((st.seg.findIdx (fun p => decide (l < p.1)) : Nat) : Int)) q.2.2.1 q.2.2.2 q.2.1 q.1 n ∧
        ((((st.seg.findIdx (fun p => decide (l < p.1)) : Nat) : Int)) = omapEnd q.1 ∨ ¬ omapFirst q.1 (((st.seg.findIdx (fun p => decide (l < p.1)) : Nat) : Int)) + 0 ≤ r) ∧ c ≤ t0 + 4 + omapLookupCost st.seg.length + 2 * n⌝, fun q => q.1.length⟩
  case vc12.step.isTrue =>
    rename_i s0 hs0 seg0 total0 jp1 hlr jp2 hne q cur ss1 tot ss2 a b s hI hd
    obtain ⟨n, h1, h2⟩ := hI
    refine ⟨n, h1, ?_, by omega⟩
    rcases loop_stop hd with h | h
    · exact Or.inl h
    · refine Or.inr (fun h3 => h ?_)
      have h3 : omapFirst cur (((st.seg.findIdx (fun p => decide (l < p.1)) : Nat) : Int)) + 0 ≤ r := h3
      show omapFirst cur (((st.seg.findIdx (fun p => decide (l < p.1)) : Nat) : Int)) ≤ r
      omega
  case vc13.step.isFalse =>
    rename_i s0 hs0 seg0 total0 jp1 hlr jp2 hne q cur ss1 tot ss2 a b s hI hd a2 b2 tot2
    obtain ⟨n, h1, h2⟩ := hI
    obtain ⟨g1, g2⟩ := loop_go hd
    have g2 : omapFirst cur (((st.seg.findIdx (fun p => decide (l < p.1)) : Nat) : Int)) ≤ r := g2
    obtain ⟨h3, h4⟩ := lp_step h1 g1 (show omapFirst cur (((st.seg.findIdx (fun p => decide (l < p.1)) : Nat) : Int)) + 0 ≤ r by omega)
    refine ⟨⟨n + 1, h3, by omega⟩, ?_⟩
    have h4 : (cur.eraseIdx ((((st.seg.findIdx (fun p => decide (l < p.1)) : Nat) : Int))).toNat).length + 1 = cur.length := h4
    show (cur.eraseIdx ((((st.seg.findIdx (fun p => decide (l < p.1)) : Nat) : Int))).toNat).length < cur.length
    omega
  case vc14.isTrue.isFalse.pre =>
    rename_i s0 hs0 seg0 total0 jp1 hlr jp2 hne
    have hst : Start st.seg 0 l (((st.seg.findIdx (fun p => decide (l < p.1)) : Nat) : Int)) := by
      have h0 : ((st.seg.findIdx (fun p => decide (l < p.1)) : Nat) : Int) = 0 := by simpa using hne
      rw [h0]; exact hz h0
    refine ⟨⟨0, lp_init hst, ?_⟩, ?_⟩
    · show s0 + 1 + omapLookupCost st.seg.length ≤ _
      omega
    · show st.seg.length < 2 ^ 64
      omega
  case vc15.isTrue.isFalse.post.success =>
    rename_i s0 hs0 seg0 total0 jp1 hlr jp2 hne q cur ss1 tot ss2 a b s hI tot2
    obtain ⟨n, h1, he, h2⟩ := hI
    rw [decide_eq_true_eq] at hlr
    obtain ⟨g1, g2, g3, g4⟩ := insert_done hv hlr h1 he
    have g3 : (omapPut (fun a b : Int => decide (a < b)) a b cur).length + n = st.seg.length + 1 := g3
    have g4 : cur.length + n = st.seg.length := g4
    have := cost_mono (show cur.length ≤ st.seg.length by omega)
    exact ⟨g1, g2, by omega⟩
  case vc16.isFalse =>
    rename_i s0 hs0 seg0 total0 jp1 hlr
    rw [decide_eq_true_eq] at hlr
    exact ⟨hv, fun x => ⟨Or.inl, fun h => h.elim id (fun h => by omega)⟩,
      by show s0 + 1 + 2 * st.seg.length ≤ _; omega⟩

theorem erase_spec (st : cp.IntervalSet Int) (hv : Valid st) (l r : Int) (hb : st.seg.length < 2 ^ 63) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.IntervalSet.erase st l r
    ⦃⇓ q c => ⌜Valid q ∧ (∀ x, Mem q.seg x ↔ Mem st.seg x ∧ ¬ (l ≤ x ∧ x < r)) ∧
      c + 2 * q.seg.length ≤ t0 + 2 * st.seg.length + 8 + 3 * omapLookupCost (st.seg.length + 1)⌝⦄ := by
  have hz : ((st.seg.findIdx (fun p => decide (l < p.1)) : Nat) : Int) = 0 → Start st.seg 1 l 0 :=
    start_zero hv.sep l 1 (by omega)
  have hp := fun h0 => start_pos hv.sep l 1 (by omega) rfl h0
  mvcgen [cp.IntervalSet.erase, omapUpper, omapErase, omapSet]
  case vc1.inv =>
    exact ⟨fun q c => ⌜∃ n, Lp st.seg st.total 1 l r (((st.seg.findIdx (fun p => decide (l < p.1)) : Nat) : Int) - 1 + 1) q.2.2.1 q.2.2.2 q.2.1 q.1 n ∧ c ≤ t0 + 3 + omapLookupCost st.seg.length + 2 * n⌝,
      fun q c => ⌜∃ n, Lp st.seg st.total 1 l r (((st.seg.findIdx (fun p => decide (l < p.1)) : Nat) : Int) - 1 + 1) q.2.2.1 q.2.2.2 q.2.1 q.1 n ∧
        ((((st.seg.findIdx (fun p => decide (l < p.1)) : Nat) : Int) - 1 + 1) = omapEnd q.1 ∨ ¬ omapFirst q.1 (((st.seg.findIdx (fun p => decide (l < p.1)) : Nat) : Int) - 1 + 1) + 1 ≤ r) ∧ c ≤ t0 + 4 + omapLookupCost st.seg.length + 2 * n⌝, fun q => q.1.length⟩
  case vc2.step.isTrue =>
    rename_i s0 hs0 seg0 total0 jp1 hlr jp2 hne it hsec it2 q cur ss1 tot ss2 a b s hI hd
    obtain ⟨n, h1, h2⟩ := hI
    refine ⟨n, h1, ?_, by omega⟩
    rcases loop_stop hd with h | h
    · exact Or.inl h
    · refine Or.inr (fun h3 => h ?_)
      have h3 : omapFirst cur (((st.seg.findIdx (fun p => decide (l < p.1)) : Nat) : Int) - 1 + 1) + 1 ≤ r := h3
      show omapFirst cur (((st.seg.findIdx (fun p => decide (l < p.1)) : Nat) : Int) - 1 + 1) < r
      omega
  case vc3.step.isFalse =>
    rename_i s0 hs0 seg0 total0 jp1 hlr jp2 hne it hsec it2 q cur ss1 tot ss2 a b s hI hd a2 b2 tot2
    obtain ⟨n, h1, h2⟩ := hI
    obtain ⟨g1, g2⟩ := loop_go hd
    have g2 : omapFirst cur (((st.seg.findIdx (fun p => decide (l < p.1)) : Nat) : Int) - 1 + 1) < r := g2
    obtain ⟨h3, h4⟩ := lp_step h1 g1 (show omapFirst cur (((st.seg.findIdx (fun p => decide (l < p.1)) : Nat) : Int) - 1 + 1) + 1 ≤ r by omega)
    refine ⟨⟨n + 1, h3, by omega⟩, ?_⟩
    have h4 : (cur.eraseIdx ((((st.seg.findIdx (fun p => decide (l < p.1)) : Nat) : Int) - 1 + 1)).toNat).length + 1 = cur.length := h4
    show (cur.eraseIdx ((((st.seg.findIdx (fun p => decide (l < p.1)) : Nat) : Int) - 1 + 1)).toNat).length < cur.length
    omega
  case vc4.isTrue.isTrue.isTrue.pre =>
    rename_i s0 hs0 seg0 total0 jp1 hlr jp2 hne it hsec it2
    have hne : ((st.seg.findIdx (fun p => decide (l < p.1)) : Nat) : Int) ≠ 0 := by simpa using hne
    rw [decide_eq_true_eq] at hsec
    have hsec : omapSecond st.seg (((st.seg.findIdx (fun p => decide (l < p.1)) : Nat) : Int) - 1) ≤ l := hsec
    have hst : Start st.seg 1 l (((st.seg.findIdx (fun p => decide (l < p.1)) : Nat) : Int) - 1 + 1) := (hp hne).1 (by omega)
    refine ⟨⟨0, lp_init hst, ?_⟩, ?_⟩
    · show s0 + 1 + omapLookupCost st.seg.length + 1 + 1 ≤ _
      omega
    · show st.seg.length < 2 ^ 64
      omega
  case vc5.isTrue.isTrue.isTrue.post.success.isTrue.isTrue =>
    rename_i s0 hs0 seg0 total0 jp1 hlr jp2 hne it hsec it2 q cur ss1 tot ss2 a b jp3 ha s hI tot2 hb tot3
    obtain ⟨n, h1, he, h2⟩ := hI
    rw [decide_eq_true_eq] at hlr ha hb
    obtain ⟨g1, g2, g3, g4, g5⟩ := erase_done hv hlr h1 he
    have h1 := cost_mono (show cur.length ≤ st.seg.length + 1 by have g4 : cur.length + n = st.seg.length := g4; omega)
    have g4 : cur.length + n = st.seg.length := g4
    have ha : a < l := ha
    have hb : r < b := hb
    have g1 : Valid ⟨cutSeg l r a b cur, tot + (if a < l then l - a else 0) + (if r < b then b - r else 0)⟩ := g1
    have g2 : ∀ x, Mem (cutSeg l r a b cur) x ↔ Mem st.seg x ∧ ¬ (l ≤ x ∧ x < r) := g2
    have g3 : (cutSeg l r a b cur).length + n ≤ st.seg.length + 2 := g3
    have g5 : (if a < l then omapPut (fun a b : Int => decide (a < b)) a l cur else cur).length ≤ cur.length + 1 := g5
    simp only [cutSeg, ha, hb, ite_true, ite_false] at g1 g2 g3 g5
    have h3 := cost_mono (show (omapPut (fun a b : Int => decide (a < b)) a l cur).length ≤ st.seg.length + 1 by omega)
    have h4 := cost_mono (show st.seg.length ≤ st.seg.length + 1 by omega)
    refine ⟨g1, g2, by omega⟩
  case vc6.isTrue.isTrue.isTrue.post.success.isTrue.isFalse =>
    rename_i s0 hs0 seg0 total0 jp1 hlr jp2 hne it hsec it2 q cur ss1 tot ss2 a b jp3 ha s hI tot2 hb
    obtain ⟨n, h1, he, h2⟩ := hI
    rw [decide_eq_true_eq] at hlr ha hb
    obtain ⟨g1, g2, g3, g4, g5⟩ := erase_done hv hlr h1 he
    have h1 := cost_mono (show cur.length ≤ st.seg.length + 1 by have g4 : cur.length + n = st.seg.length := g4; omega)
    have g4 : cur.length + n = st.seg.length := g4
    have ha : a < l := ha
    have hb : ¬ r < b := hb
    have g1 : Valid ⟨cutSeg l r a b cur, tot + (if a < l then l - a else 0) + (if r < b then b - r else 0)⟩ := g1
    have g2 : ∀ x, Mem (cutSeg l r a b cur) x ↔ Mem st.seg x ∧ ¬ (l ≤ x ∧ x < r) := g2
    have g3 : (cutSeg l r a b cur).length + n ≤ st.seg.length + 2 := g3
    have g5 : (if a < l then omapPut (fun a b : Int => decide (a < b)) a l cur else cur).length ≤ cur.length + 1 := g5
    simp only [cutSeg, ha, hb, ite_true, ite_false] at g1 g2 g3 g5
    have h3 := cost_mono (show (omapPut (fun a b : Int => decide (a < b)) a l cur).length ≤ st.seg.length + 1 by omega)
    have h4 := cost_mono (show st.seg.length ≤ st.seg.length + 1 by omega)
    refine ⟨⟨g1.sep, by have := g1.total; simpa using this⟩, g2, by omega⟩
  case vc7.isTrue.isTrue.isTrue.post.success.isFalse.isTrue =>
    rename_i s0 hs0 seg0 total0 jp1 hlr jp2 hne it hsec it2 q cur ss1 tot ss2 a b jp3 ha hb s hI tot3
    obtain ⟨n, h1, he, h2⟩ := hI
    rw [decide_eq_true_eq] at hlr ha hb
    obtain ⟨g1, g2, g3, g4, g5⟩ := erase_done hv hlr h1 he
    have h1 := cost_mono (show cur.length ≤ st.seg.length + 1 by have g4 : cur.length + n = st.seg.length := g4; omega)
    have g4 : cur.length + n = st.seg.length := g4
    have ha : ¬ a < l := ha
    have hb : r < b := hb
    have g1 : Valid ⟨cutSeg l r a b cur, tot + (if a < l then l - a else 0) + (if r < b then b - r else 0)⟩ := g1
    have g2 : ∀ x, Mem (cutSeg l r a b cur) x ↔ Mem st.seg x ∧ ¬ (l ≤ x ∧ x < r) := g2
    have g3 : (cutSeg l r a b cur).length + n ≤ st.seg.length + 2 := g3
    have g5 : (if a < l then omapPut (fun a b : Int => decide (a < b)) a l cur else cur).length ≤ cur.length + 1 := g5
    simp only [cutSeg, ha, hb, ite_true, ite_false] at g1 g2 g3 g5
    have h3 := cost_mono (show (cur).length ≤ st.seg.length + 1 by omega)
    have h4 := cost_mono (show st.seg.length ≤ st.seg.length + 1 by omega)
    refine ⟨⟨g1.sep, by have := g1.total; simpa using this⟩, g2, by omega⟩
  case vc8.isTrue.isTrue.isTrue.post.success.isFalse.isFalse =>
    rename_i s0 hs0 seg0 total0 jp1 hlr jp2 hne it hsec it2 q cur ss1 tot ss2 a b jp3 ha hb s hI
    obtain ⟨n, h1, he, h2⟩ := hI
    rw [decide_eq_true_eq] at hlr ha hb
    obtain ⟨g1, g2, g3, g4, g5⟩ := erase_done hv hlr h1 he
    have h1 := cost_mono (show cur.length ≤ st.seg.length + 1 by have g4 : cur.length + n = st.seg.length := g4; omega)
    have g4 : cur.length + n = st.seg.length := g4
    have ha : ¬ a < l := ha
    have hb : ¬ r < b := hb
    have g1 : Valid ⟨cutSeg l r a b cur, tot + (if a < l then l - a else 0) + (if r < b then b - r else 0)⟩ := g1
    have g2 : ∀ x, Mem (cutSeg l r a b cur) x ↔ Mem st.seg x ∧ ¬ (l ≤ x ∧ x < r) := g2
    have g3 : (cutSeg l r a b cur).length + n ≤ st.seg.length + 2 := g3
    have g5 : (if a < l then omapPut (fun a b : Int => decide (a < b)) a l cur else cur).length ≤ cur.length + 1 := g5
    simp only [cutSeg, ha, hb, ite_true, ite_false] at g1 g2 g3 g5
    have h3 := cost_mono (show (cur).length ≤ st.seg.length + 1 by omega)
    have h4 := cost_mono (show st.seg.length ≤ st.seg.length + 1 by omega)
    refine ⟨⟨g1.sep, by have := g1.total; simpa using this⟩, g2, by omega⟩
  case vc9.inv =>
    exact ⟨fun q c => ⌜∃ n, Lp st.seg st.total 1 l r (((st.seg.findIdx (fun p => decide (l < p.1)) : Nat) : Int) - 1) q.2.2.1 q.2.2.2 q.2.1 q.1 n ∧ c ≤ t0 + 3 + omapLookupCost st.seg.length + 2 * n⌝,
      fun q c => ⌜∃ n, Lp st.seg st.total 1 l r (((st.seg.findIdx (fun p => decide (l < p.1)) : Nat) : Int) - 1) q.2.2.1 q.2.2.2 q.2.1 q.1 n ∧
        ((((st.seg.findIdx (fun p => decide (l < p.1)) : Nat) : Int) - 1) = omapEnd q.1 ∨ ¬ omapFirst q.1 (((st.seg.findIdx (fun p => decide (l < p.1)) : Nat) : Int) - 1) + 1 ≤ r) ∧ c ≤ t0 + 4 + omapLookupCost st.seg.length + 2 * n⌝, fun q => q.1.length⟩
  case vc10.step.isTrue =>
    rename_i s0 hs0 seg0 total0 jp1 hlr jp2 hne it hsec q cur ss1 tot ss2 a b s hI hd
    obtain ⟨n, h1, h2⟩ := hI
    refine ⟨n, h1, ?_, by omega⟩
    rcases loop_stop hd with h | h
    · exact Or.inl h
    · refine Or.inr (fun h3 => h ?_)
      have h3 : omapFirst cur (((st.seg.findIdx (fun p => decide (l < p.1)) : Nat) : Int) - 1) + 1 ≤ r := h3
      show omapFirst cur (((st.seg.findIdx (fun p => decide (l < p.1)) : Nat) : Int) - 1) < r
      omega
  case vc11.step.isFalse =>
    rename_i s0 hs0 seg0 total0 jp1 hlr jp2 hne it hsec q cur ss1 tot ss2 a b s hI hd a2 b2 tot2
    obtain ⟨n, h1, h2⟩ := hI
    obtain ⟨g1, g2⟩ := loop_go hd
    have g2 : omapFirst cur (((st.seg.findIdx (fun p => decide (l < p.1)) : Nat) : Int) - 1) < r := g2
    obtain ⟨h3, h4⟩ := lp_step h1 g1 (show omapFirst cur (((st.seg.findIdx (fun p => decide (l < p.1)) : Nat) : Int) - 1) + 1 ≤ r by omega)
    refine ⟨⟨n + 1, h3, by omega⟩, ?_⟩
    have h4 : (cur.eraseIdx ((((st.seg.findIdx (fun p => decide (l < p.1)) : Nat) : Int) - 1)).toNat).length + 1 = cur.length := h4
    show (cur.eraseIdx ((((st.seg.findIdx (fun p => decide (l < p.1)) : Nat) : Int) - 1)).toNat).length < cur.length
    omega
  case vc12.isTrue.isTrue.isFalse.pre =>
    rename_i s0 hs0 seg0 total0 jp1 hlr jp2 hne it hsec
    have hne : ((st.seg.findIdx (fun p => decide (l < p.1)) : Nat) : Int) ≠ 0 := by simpa using hne
    rw [decide_eq_true_eq] at hsec
    have hsec : ¬ omapSecond st.seg (((st.seg.findIdx (fun p => decide (l < p.1)) : Nat) : Int) - 1) ≤ l := hsec
    have hst : Start st.seg 1 l (((st.seg.findIdx (fun p => decide (l < p.1)) : Nat) : Int) - 1) := (hp hne).2 (by omega)
    refine ⟨⟨0, lp_init hst, ?_⟩, ?_⟩
    · show s0 + 1 + omapLookupCost st.seg.length + 1 ≤ _
      omega
    · show st.seg.length < 2 ^ 64
      omega
  case vc13.isTrue.isTrue.isFalse.post.success.isTrue.isTrue =>
    rename_i s0 hs0 seg0 total0 jp1 hlr jp2 hne it hsec q cur ss1 tot ss2 a b jp3 ha s hI tot2 hb tot3
    obtain ⟨n, h1, he, h2⟩ := hI
    rw [decide_eq_true_eq] at hlr ha hb
    obtain ⟨g1, g2, g3, g4, g5⟩ := erase_done hv hlr h1 he
    have h1 := cost_mono (show cur.length ≤ st.seg.length + 1 by have g4 : cur.length + n = st.seg.length := g4; omega)
    have g4 : cur.length + n = st.seg.length := g4
    have ha : a < l := ha
    have hb : r < b := hb
    have g1 : Valid ⟨cutSeg l r a b cur, tot + (if a < l then l - a else 0) + (if r < b then b - r else 0)⟩ := g1
    have g2 : ∀ x, Mem (cutSeg l r a b cur) x ↔ Mem st.seg x ∧ ¬ (l ≤ x ∧ x < r) := g2
    have g3 : (cutSeg l r a b cur).length + n ≤ st.seg.length + 2 := g3
    have g5 : (if a < l then omapPut (fun a b : Int => decide (a < b)) a l cur else cur).length ≤ cur.length + 1 := g5
    simp only [cutSeg, ha, hb, ite_true, ite_false] at g1 g2 g3 g5
    have h3 := cost_mono (show (omapPut (fun a b : Int => decide (a < b)) a l cur).length ≤ st.seg.length + 1 by omega)
    have h4 := cost_mono (show st.seg.length ≤ st.seg.length + 1 by omega)
    refine ⟨g1, g2, by omega⟩
  case vc14.isTrue.isTrue.isFalse.post.success.isTrue.isFalse =>
    rename_i s0 hs0 seg0 total0 jp1 hlr jp2 hne it hsec q cur ss1 tot ss2 a b jp3 ha s hI tot2 hb
    obtain ⟨n, h1, he, h2⟩ := hI
    rw [decide_eq_true_eq] at hlr ha hb
    obtain ⟨g1, g2, g3, g4, g5⟩ := erase_done hv hlr h1 he
    have h1 := cost_mono (show cur.length ≤ st.seg.length + 1 by have g4 : cur.length + n = st.seg.length := g4; omega)
    have g4 : cur.length + n = st.seg.length := g4
    have ha : a < l := ha
    have hb : ¬ r < b := hb
    have g1 : Valid ⟨cutSeg l r a b cur, tot + (if a < l then l - a else 0) + (if r < b then b - r else 0)⟩ := g1
    have g2 : ∀ x, Mem (cutSeg l r a b cur) x ↔ Mem st.seg x ∧ ¬ (l ≤ x ∧ x < r) := g2
    have g3 : (cutSeg l r a b cur).length + n ≤ st.seg.length + 2 := g3
    have g5 : (if a < l then omapPut (fun a b : Int => decide (a < b)) a l cur else cur).length ≤ cur.length + 1 := g5
    simp only [cutSeg, ha, hb, ite_true, ite_false] at g1 g2 g3 g5
    have h3 := cost_mono (show (omapPut (fun a b : Int => decide (a < b)) a l cur).length ≤ st.seg.length + 1 by omega)
    have h4 := cost_mono (show st.seg.length ≤ st.seg.length + 1 by omega)
    refine ⟨⟨g1.sep, by have := g1.total; simpa using this⟩, g2, by omega⟩
  case vc15.isTrue.isTrue.isFalse.post.success.isFalse.isTrue =>
    rename_i s0 hs0 seg0 total0 jp1 hlr jp2 hne it hsec q cur ss1 tot ss2 a b jp3 ha hb s hI tot3
    obtain ⟨n, h1, he, h2⟩ := hI
    rw [decide_eq_true_eq] at hlr ha hb
    obtain ⟨g1, g2, g3, g4, g5⟩ := erase_done hv hlr h1 he
    have h1 := cost_mono (show cur.length ≤ st.seg.length + 1 by have g4 : cur.length + n = st.seg.length := g4; omega)
    have g4 : cur.length + n = st.seg.length := g4
    have ha : ¬ a < l := ha
    have hb : r < b := hb
    have g1 : Valid ⟨cutSeg l r a b cur, tot + (if a < l then l - a else 0) + (if r < b then b - r else 0)⟩ := g1
    have g2 : ∀ x, Mem (cutSeg l r a b cur) x ↔ Mem st.seg x ∧ ¬ (l ≤ x ∧ x < r) := g2
    have g3 : (cutSeg l r a b cur).length + n ≤ st.seg.length + 2 := g3
    have g5 : (if a < l then omapPut (fun a b : Int => decide (a < b)) a l cur else cur).length ≤ cur.length + 1 := g5
    simp only [cutSeg, ha, hb, ite_true, ite_false] at g1 g2 g3 g5
    have h3 := cost_mono (show (cur).length ≤ st.seg.length + 1 by omega)
    have h4 := cost_mono (show st.seg.length ≤ st.seg.length + 1 by omega)
    refine ⟨⟨g1.sep, by have := g1.total; simpa using this⟩, g2, by omega⟩
  case vc16.isTrue.isTrue.isFalse.post.success.isFalse.isFalse =>
    rename_i s0 hs0 seg0 total0 jp1 hlr jp2 hne it hsec q cur ss1 tot ss2 a b jp3 ha hb s hI
    obtain ⟨n, h1, he, h2⟩ := hI
    rw [decide_eq_true_eq] at hlr ha hb
    obtain ⟨g1, g2, g3, g4, g5⟩ := erase_done hv hlr h1 he
    have h1 := cost_mono (show cur.length ≤ st.seg.length + 1 by have g4 : cur.length + n = st.seg.length := g4; omega)
    have g4 : cur.length + n = st.seg.length := g4
    have ha : ¬ a < l := ha
    have hb : ¬ r < b := hb
    have g1 : Valid ⟨cutSeg l r a b cur, tot + (if a < l then l - a else 0) + (if r < b then b - r else 0)⟩ := g1
    have g2 : ∀ x, Mem (cutSeg l r a b cur) x ↔ Mem st.seg x ∧ ¬ (l ≤ x ∧ x < r) := g2
    have g3 : (cutSeg l r a b cur).length + n ≤ st.seg.length + 2 := g3
    have g5 : (if a < l then omapPut (fun a b : Int => decide (a < b)) a l cur else cur).length ≤ cur.length + 1 := g5
    simp only [cutSeg, ha, hb, ite_true, ite_false] at g1 g2 g3 g5
    have h3 := cost_mono (show (cur).length ≤ st.seg.length + 1 by omega)
    have h4 := cost_mono (show st.seg.length ≤ st.seg.length + 1 by omega)
    refine ⟨⟨g1.sep, by have := g1.total; simpa using this⟩, g2, by omega⟩
  case vc17.inv =>
    exact ⟨fun q c => ⌜∃ n, Lp st.seg st.total 1 l r (((st.seg.findIdx (fun p => decide (l < p.1)) : Nat) : Int)) q.2.2.1 q.2.2.2 q.2.1 q.1 n ∧ c ≤ t0 + 3 + omapLookupCost st.seg.length + 2 * n⌝,
      fun q c => ⌜∃ n, Lp st.seg st.total 1 l r (((st.seg.findIdx (fun p => decide (l < p.1)) : Nat) : Int)) q.2.2.1 q.2.2.2 q.2.1 q.1 n ∧
        ((((st.seg.findIdx (fun p => decide (l < p.1)) : Nat) : Int)) = omapEnd q.1 ∨ ¬ omapFirst q.1 (((st.seg.findIdx (fun p => decide (l < p.1)) : Nat) : Int)) + 1 ≤ r) ∧ c ≤ t0 + 4 + omapLookupCost st.seg.length + 2 * n⌝, fun q => q.1.length⟩
  case vc18.step.isTrue =>
    rename_i s0 hs0 seg0 total0 jp1 hlr jp2 hne q cur ss1 tot ss2 a b s hI hd
    obtain ⟨n, h1, h2⟩ := hI
    refine ⟨n, h1, ?_, by omega⟩
    rcases loop_stop hd with h | h
    · exact Or.inl h
    · refine Or.inr (fun h3 => h ?_)
      have h3 : omapFirst cur (((st.seg.findIdx (fun p => decide (l < p.1)) : Nat) : Int)) + 1 ≤ r := h3
      show omapFirst cur (((st.seg.findIdx (fun p => decide (l < p.1)) : Nat) : Int)) < r
      omega
  case vc19.step.isFalse =>
    rename_i s0 hs0 seg0 total0 jp1 hlr jp2 hne q cur ss1 tot ss2 a b s hI hd a2 b2 tot2
    obtain ⟨n, h1, h2⟩ := hI
    obtain ⟨g1, g2⟩ := loop_go hd
    have g2 : omapFirst cur (((st.seg.findIdx (fun p => decide (l < p.1)) : Nat) : Int)) < r := g2
    obtain ⟨h3, h4⟩ := lp_step h1 g1 (show omapFirst cur (((st.seg.findIdx (fun p => decide (l < p.1)) : Nat) : Int)) + 1 ≤ r by omega)
    refine ⟨⟨n + 1, h3, by omega⟩, ?_⟩
    have h4 : (cur.eraseIdx ((((st.seg.findIdx (fun p => decide (l < p.1)) : Nat) : Int))).toNat).length + 1 = cur.length := h4
    show (cur.eraseIdx ((((st.seg.findIdx (fun p => decide (l < p.1)) : Nat) : Int))).toNat).length < cur.length
    omega
  case vc20.isTrue.isFalse.pre =>
    rename_i s0 hs0 seg0 total0 jp1 hlr jp2 hne
    have hst : Start st.seg 1 l (((st.seg.findIdx (fun p => decide (l < p.1)) : Nat) : Int)) := by
      have h0 : ((st.seg.findIdx (fun p => decide (l < p.1)) : Nat) : Int) = 0 := by simpa using hne
      rw [h0]; exact hz h0
    refine ⟨⟨0, lp_init hst, ?_⟩, ?_⟩
    · show s0 + 1 + omapLookupCost st.seg.length ≤ _
      omega
    · show st.seg.length < 2 ^ 64
      omega
  case vc21.isTrue.isFalse.post.success.isTrue.isTrue =>
    rename_i s0 hs0 seg0 total0 jp1 hlr jp2 hne q cur ss1 tot ss2 a b jp3 ha s hI tot2 hb tot3
    obtain ⟨n, h1, he, h2⟩ := hI
    rw [decide_eq_true_eq] at hlr ha hb
    obtain ⟨g1, g2, g3, g4, g5⟩ := erase_done hv hlr h1 he
    have h1 := cost_mono (show cur.length ≤ st.seg.length + 1 by have g4 : cur.length + n = st.seg.length := g4; omega)
    have g4 : cur.length + n = st.seg.length := g4
    have ha : a < l := ha
    have hb : r < b := hb
    have g1 : Valid ⟨cutSeg l r a b cur, tot + (if a < l then l - a else 0) + (if r < b then b - r else 0)⟩ := g1
    have g2 : ∀ x, Mem (cutSeg l r a b cur) x ↔ Mem st.seg x ∧ ¬ (l ≤ x ∧ x < r) := g2
    have g3 : (cutSeg l r a b cur).length + n ≤ st.seg.length + 2 := g3
    have g5 : (if a < l then omapPut (fun a b : Int => decide (a < b)) a l cur else cur).length ≤ cur.length + 1 := g5
    simp only [cutSeg, ha, hb, ite_true, ite_false] at g1 g2 g3 g5
    have h3 := cost_mono (show (omapPut (fun a b : Int => decide (a < b)) a l cur).length ≤ st.seg.length + 1 by omega)
    have h4 := cost_mono (show st.seg.length ≤ st.seg.length + 1 by omega)
    refine ⟨g1, g2, by omega⟩
  case vc22.isTrue.isFalse.post.success.isTrue.isFalse =>
    rename_i s0 hs0 seg0 total0 jp1 hlr jp2 hne q cur ss1 tot ss2 a b jp3 ha s hI tot2 hb
    obtain ⟨n, h1, he, h2⟩ := hI
    rw [decide_eq_true_eq] at hlr ha hb
    obtain ⟨g1, g2, g3, g4, g5⟩ := erase_done hv hlr h1 he
    have h1 := cost_mono (show cur.length ≤ st.seg.length + 1 by have g4 : cur.length + n = st.seg.length := g4; omega)
    have g4 : cur.length + n = st.seg.length := g4
    have ha : a < l := ha
    have hb : ¬ r < b := hb
    have g1 : Valid ⟨cutSeg l r a b cur, tot + (if a < l then l - a else 0) + (if r < b then b - r else 0)⟩ := g1
    have g2 : ∀ x, Mem (cutSeg l r a b cur) x ↔ Mem st.seg x ∧ ¬ (l ≤ x ∧ x < r) := g2
    have g3 : (cutSeg l r a b cur).length + n ≤ st.seg.length + 2 := g3
    have g5 : (if a < l then omapPut (fun a b : Int => decide (a < b)) a l cur else cur).length ≤ cur.length + 1 := g5
    simp only [cutSeg, ha, hb, ite_true, ite_false] at g1 g2 g3 g5
    have h3 := cost_mono (show (omapPut (fun a b : Int => decide (a < b)) a l cur).length ≤ st.seg.length + 1 by omega)
    have h4 := cost_mono (show st.seg.length ≤ st.seg.length + 1 by omega)
    refine ⟨⟨g1.sep, by have := g1.total; simpa using this⟩, g2, by omega⟩
  case vc23.isTrue.isFalse.post.success.isFalse.isTrue =>
    rename_i s0 hs0 seg0 total0 jp1 hlr jp2 hne q cur ss1 tot ss2 a b jp3 ha hb s hI tot3
    obtain ⟨n, h1, he, h2⟩ := hI
    rw [decide_eq_true_eq] at hlr ha hb
    obtain ⟨g1, g2, g3, g4, g5⟩ := erase_done hv hlr h1 he
    have h1 := cost_mono (show cur.length ≤ st.seg.length + 1 by have g4 : cur.length + n = st.seg.length := g4; omega)
    have g4 : cur.length + n = st.seg.length := g4
    have ha : ¬ a < l := ha
    have hb : r < b := hb
    have g1 : Valid ⟨cutSeg l r a b cur, tot + (if a < l then l - a else 0) + (if r < b then b - r else 0)⟩ := g1
    have g2 : ∀ x, Mem (cutSeg l r a b cur) x ↔ Mem st.seg x ∧ ¬ (l ≤ x ∧ x < r) := g2
    have g3 : (cutSeg l r a b cur).length + n ≤ st.seg.length + 2 := g3
    have g5 : (if a < l then omapPut (fun a b : Int => decide (a < b)) a l cur else cur).length ≤ cur.length + 1 := g5
    simp only [cutSeg, ha, hb, ite_true, ite_false] at g1 g2 g3 g5
    have h3 := cost_mono (show (cur).length ≤ st.seg.length + 1 by omega)
    have h4 := cost_mono (show st.seg.length ≤ st.seg.length + 1 by omega)
    refine ⟨⟨g1.sep, by have := g1.total; simpa using this⟩, g2, by omega⟩
  case vc24.isTrue.isFalse.post.success.isFalse.isFalse =>
    rename_i s0 hs0 seg0 total0 jp1 hlr jp2 hne q cur ss1 tot ss2 a b jp3 ha hb s hI
    obtain ⟨n, h1, he, h2⟩ := hI
    rw [decide_eq_true_eq] at hlr ha hb
    obtain ⟨g1, g2, g3, g4, g5⟩ := erase_done hv hlr h1 he
    have h1 := cost_mono (show cur.length ≤ st.seg.length + 1 by have g4 : cur.length + n = st.seg.length := g4; omega)
    have g4 : cur.length + n = st.seg.length := g4
    have ha : ¬ a < l := ha
    have hb : ¬ r < b := hb
    have g1 : Valid ⟨cutSeg l r a b cur, tot + (if a < l then l - a else 0) + (if r < b then b - r else 0)⟩ := g1
    have g2 : ∀ x, Mem (cutSeg l r a b cur) x ↔ Mem st.seg x ∧ ¬ (l ≤ x ∧ x < r) := g2
    have g3 : (cutSeg l r a b cur).length + n ≤ st.seg.length + 2 := g3
    have g5 : (if a < l then omapPut (fun a b : Int => decide (a < b)) a l cur else cur).length ≤ cur.length + 1 := g5
    simp only [cutSeg, ha, hb, ite_true, ite_false] at g1 g2 g3 g5
    have h3 := cost_mono (show (cur).length ≤ st.seg.length + 1 by omega)
    have h4 := cost_mono (show st.seg.length ≤ st.seg.length + 1 by omega)
    refine ⟨⟨g1.sep, by have := g1.total; simpa using this⟩, g2, by omega⟩
  case vc25.isFalse =>
    rename_i s0 hs0 seg0 total0 jp1 hlr
    rw [decide_eq_true_eq] at hlr
    exact ⟨hv, fun x => ⟨fun h => ⟨h, by omega⟩, fun h => h.1⟩, by show s0 + 1 + 2 * st.seg.length ≤ _; omega⟩

end Proofs.Cpp.IntervalSet
