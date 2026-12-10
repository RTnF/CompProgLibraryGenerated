import Proofs.Cpp.Gen.Lcs
import Proofs.Math.LcsMath
import Proofs.Cpp.Lib.Basic
import Mathlib.Tactic.Linarith

/-! # `lcs`, `edit_distance` (library/array/lcs.hpp)

`lcs a b` is a longest common subsequence of `a` and `b`; `edit_distance a b` is the least number of insertions,
deletions and replacements that turn `a` into `b` (`Proofs/Math/LcsMath.lean`). -/

open Std.Do Proofs.Cpp Proofs.Cpp.Gen Proofs.LcsMath

namespace Proofs.Cpp.Lcs

variable {T : Type} [Inhabited T] [DecidableEq T]

theorem down_at {n : Nat} {cur : Int} {pref suff : List Int} (h : rangeDown 0 ((n : Int) - 1) = pref ++ cur :: suff) :
    ∃ i : Nat, cur = i ∧ i + pref.length + 1 = n := by
  have hl : pref.length < (rangeDown 0 ((n : Int) - 1)).length := by rw [h]; simp
  have e := congrArg (fun l => l[pref.length]?) h
  simp only [List.getElem?_append_right (Nat.le_refl pref.length), Nat.sub_self, List.getElem?_cons_zero] at e
  simp only [rangeDown, List.length_map, List.length_range] at e hl
  rw [List.getElem?_map, List.getElem?_range hl] at e
  simp at e
  exact ⟨n - 1 - pref.length, by omega, by omega⟩

theorem down_length (n : Nat) : (rangeDown 0 ((n : Int) - 1)).length = n := by simp [rangeDown]

theorem range_at {b cur : Int} {pref suff : List Int} (h : range 0 b = pref ++ cur :: suff) :
    cur = pref.length ∧ pref.length < b.toNat := by
  have hl := congrArg List.length h
  simp only [range_length, List.length_append, List.length_cons] at hl
  exact ⟨by simpa using range_cursor h, by omega⟩

theorem drop_at (a : Array T) {i : Nat} (h : i < a.size) : a.toList.drop i = a[i]! :: a.toList.drop (i + 1) := by
  rw [List.drop_eq_getElem_cons (by simpa using h), getElem!_pos a i h]; simp

theorem drop_end (a : Array T) : a.toList.drop a.size = [] := by simp

section Lcs

/-- The length for the suffixes from `i` and `j`. -/
def C (a b : Array T) (i j : Nat) : Nat := lcsLen (a.toList.drop i) (b.toList.drop j)

theorem c_end {a b : Array T} {i j : Nat} (h : i = a.size ∨ j = b.size) : C a b i j = 0 := by
  unfold C
  rcases h with rfl | rfl
  · rw [drop_end]; simp [lcsLen]
  · rw [drop_end, lcsLen_nil_right]

theorem c_step {a b : Array T} {i j : Nat} (hi : i < a.size) (hj : j < b.size) : C a b i j =
    if a[i]! = b[j]! then C a b (i + 1) (j + 1) + 1 else max (C a b (i + 1) j) (C a b i (j + 1)) := by
  unfold C
  rw [drop_at a hi, drop_at b hj, lcsLen]

theorem idx_inj {w i j i' j' : Nat} (hj : j < w) (hj' : j' < w) (h : i * w + j = i' * w + j') : i = i' ∧ j = j' := by
  have h1 : (i * w + j) / w = i := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hj, Nat.zero_add]
  have h2 : (i' * w + j') / w = i' := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hj', Nat.zero_add]
  have : i = i' := by rw [← h1, h, h2]
  subst this
  exact ⟨rfl, by omega⟩

theorem idx_lt {n w i j : Nat} (hi : i ≤ n) (hj : j < w) : i * w + j < (n + 1) * w := by
  have := Nat.mul_le_mul_right w hi
  rw [Nat.add_mul]; omega

/-- The cells selected by `D` are filled. -/
def Tab (a b : Array T) (dp : Array Int) (D : Nat → Nat → Prop) : Prop :=
  dp.size = (a.size + 1) * (b.size + 1) ∧
    ∀ i ≤ a.size, ∀ j ≤ b.size, D i j → dp[i * (b.size + 1) + j]! = (C a b i j : Int)

/-- The cells after `t` rows and `s` cells of the next row (from the end). -/
def Dn (n m t s i j : Nat) : Prop := n ≤ i + t ∨ j = m ∨ (i + t + 1 = n ∧ m ≤ j + s)

theorem tab_init (a b : Array T) : Tab a b (replicate (((a.size : Int) + 1) * ((b.size : Int) + 1)) 0)
    (Dn a.size b.size 0 0) := by
  have e : ((a.size : Int) + 1) * ((b.size : Int) + 1) = (((a.size + 1) * (b.size + 1) : Nat) : Int) := by push_cast; ring
  rw [e]
  refine ⟨by simp only [replicate, Array.size_replicate, Int.toNat_natCast], fun i hi j hj hd => ?_⟩
  rw [c_end (by unfold Dn at hd; omega),
    getElem!_pos _ _ (by simp only [replicate, Array.size_replicate, Int.toNat_natCast]; exact idx_lt hi (by omega))]
  simp [replicate]

theorem tab_get {a b : Array T} {dp : Array Int} {D : Nat → Nat → Prop} (h : Tab a b dp D) {i j : Nat} {x : Int}
    (hi : i ≤ a.size) (hj : j ≤ b.size) (hd : D i j) (hx : x = (i : Int) * ((b.size : Int) + 1) + j) :
    get dp x = (C a b i j : Int) := by
  have e : x = ((i * (b.size + 1) + j : Nat) : Int) := by rw [hx]; push_cast; ring
  rw [e, get_natCast, h.2 i hi j hj hd]

theorem tab_set {a b : Array T} {dp : Array Int} {D D' : Nat → Nat → Prop} (h : Tab a b dp D) {i j : Nat} {x v : Int}
    (hi : i ≤ a.size) (hj : j ≤ b.size) (hx : x = (i : Int) * ((b.size : Int) + 1) + j) (hv : v = (C a b i j : Int))
    (hd : ∀ i' j', D' i' j' → D i' j' ∨ (i' = i ∧ j' = j)) : Tab a b (set dp x v) D' := by
  have e : x = ((i * (b.size + 1) + j : Nat) : Int) := by rw [hx]; push_cast; ring
  refine ⟨by simp [h.1], fun i' hi' j' hj' hd' => ?_⟩
  rw [e, getElemBang_set _ _ _ _ (by rw [h.1, Int.toNat_natCast]; exact idx_lt hi (by omega)), Int.toNat_natCast]
  split
  · next q =>
    obtain ⟨rfl, rfl⟩ := idx_inj (by omega) (by omega) q
    exact hv
  · next q =>
    rcases hd _ _ hd' with hd' | ⟨rfl, rfl⟩
    · exact h.2 _ hi' _ hj' hd'
    · exact absurd rfl q

theorem tab_step {a b : Array T} {dp : Array Int} {t s i j : Nat} (h : Tab a b dp (Dn a.size b.size t s))
    (hi : i + t + 1 = a.size) (hj : j + s + 1 = b.size) {v : Int}
    (hv : v = (C a b i j : Int)) : Tab a b (set dp ((i : Int) * ((b.size : Int) + 1) + j) v) (Dn a.size b.size t (s + 1)) :=
  tab_set h (by omega) (by omega) rfl hv (fun i' j' hd => by unfold Dn at *; omega)

theorem tab_row {a b : Array T} {dp : Array Int} {t : Nat} (h : Tab a b dp (Dn a.size b.size t b.size)) :
    Tab a b dp (Dn a.size b.size (t + 1) 0) :=
  ⟨h.1, fun i hi j hj hd => h.2 i hi j hj (by unfold Dn at *; omega)⟩

/-- The state of the reconstruction. -/
def Rec (a b : Array T) (res : Array T) (i j : Nat) : Prop :=
  i ≤ a.size ∧ j ≤ b.size ∧ res.toList.Sublist (a.toList.take i) ∧ res.toList.Sublist (b.toList.take j) ∧
    res.size + C a b i j = lcsLen a.toList b.toList

theorem take_at (a : Array T) {i : Nat} (h : i < a.size) : a.toList.take (i + 1) = a.toList.take i ++ [a[i]!] := by
  rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using h), getElem!_pos a i h]; simp

theorem rec_push {a b res : Array T} {i j : Nat} (h : Rec a b res i j) (hi : i < a.size) (hj : j < b.size)
    (e : a[i]! = b[j]!) : Rec a b (res.push a[i]!) (i + 1) (j + 1) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨hi, hj, ?_, ?_, ?_⟩
  · rw [take_at a hi, Array.toList_push]; exact h3.append (List.Sublist.refl _)
  · rw [take_at b hj, Array.toList_push, e]; exact h4.append (List.Sublist.refl _)
  · rw [c_step hi hj, if_pos e] at h5
    rw [Array.size_push]; omega

theorem rec_left {a b res : Array T} {i j : Nat} (h : Rec a b res i j) (hi : i < a.size) (hj : j < b.size)
    (e : a[i]! ≠ b[j]!) (hc : C a b i (j + 1) ≤ C a b (i + 1) j) : Rec a b res (i + 1) j := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨hi, h2, h3.trans ?_, h4, ?_⟩
  · rw [take_at a hi]; exact List.sublist_append_left _ _
  · rw [c_step hi hj, if_neg e, max_eq_left hc] at h5; exact h5

theorem rec_right {a b res : Array T} {i j : Nat} (h : Rec a b res i j) (hi : i < a.size) (hj : j < b.size)
    (e : a[i]! ≠ b[j]!) (hc : C a b (i + 1) j ≤ C a b i (j + 1)) : Rec a b res i (j + 1) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, hj, h3, h4.trans ?_, ?_⟩
  · rw [take_at b hj]; exact List.sublist_append_left _ _
  · rw [c_step hi hj, if_neg e, max_eq_right hc] at h5; exact h5

/-- `r` is a longest common subsequence of `a` and `b`. -/
def IsLcs (a b r : List T) : Prop :=
  r.Sublist a ∧ r.Sublist b ∧ ∀ s : List T, s.Sublist a → s.Sublist b → s.length ≤ r.length

theorem rec_done {a b res : Array T} {i j : Nat} (h : Rec a b res i j) (hd : i = a.size ∨ j = b.size) :
    IsLcs a.toList b.toList res.toList := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  rw [c_end hd] at h5
  refine ⟨h3.trans (List.take_sublist _ _), h4.trans (List.take_sublist _ _), fun s hs hs' => ?_⟩
  have := sublist_le _ _ s hs hs'
  have e := Array.length_toList (xs := res)
  show s.length ≤ res.toList.length
  omega

theorem lcs_spec (a b : Array T) (hs : a.size + b.size < 2 ^ 63) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.lcs a b
    ⦃⇓ r c => ⌜IsLcs a.toList b.toList r.toList ∧ c ≤ t0 + 2 * (a.size + 1) * (b.size + 1) + 2 * (a.size + b.size) + 2⌝⦄ := by
  have hw : ((a.size : Int) + 1) * ((b.size : Int) + 1) = (((a.size + 1) * (b.size + 1) : Nat) : Int) := by
    push_cast; ring
  mvcgen [cp.lcs]
  case inv1 =>
    exact ⇓⟨xs, q⟩ c => ⌜Tab a b q (Dn a.size b.size xs.prefix.length 0) ∧
      c = t0 + 1 + (a.size + 1) * (b.size + 1) + xs.prefix.length * (b.size + 1)⌝
  case inv2 =>
    rename_i pref cur suff hr q s hI
    exact ⇓⟨xs, q⟩ c => ⌜Tab a b q (Dn a.size b.size pref.length xs.prefix.length) ∧
      c = s + 1 + xs.prefix.length⌝
  case vc1.step.isTrue =>
    rename_i pref cur suff hr q0 s0 hI0 pref2 cur2 suff2 hr2 q s hI he q2
    simp only [SPred.down_pure, List.length_append, List.length_singleton] at hI ⊢
    obtain ⟨i, rfl, hi⟩ := down_at hr
    obtain ⟨j, rfl, hj⟩ := down_at hr2
    rw [decide_eq_true_eq] at he
    have he' : a[i]! = b[j]! ↔ get a (i : Int) = get b (j : Int) := Iff.rfl
    rw [← he'] at he
    refine ⟨tab_step hI.1 hi hj ?_, by omega⟩
    rw [c_step (by omega) (by omega), if_pos he,
      tab_get hI.1 (i := i + 1) (j := j + 1) (by omega) (by omega) (by unfold Dn; omega) (by simp +zetaDelta only [size]; push_cast; ring)]
    push_cast; rfl
  case vc2.step.isFalse =>
    rename_i pref cur suff hr q0 s0 hI0 pref2 cur2 suff2 hr2 q s hI he q2
    simp only [SPred.down_pure, List.length_append, List.length_singleton] at hI ⊢
    obtain ⟨i, rfl, hi⟩ := down_at hr
    obtain ⟨j, rfl, hj⟩ := down_at hr2
    rw [decide_eq_true_eq] at he
    have he' : a[i]! = b[j]! ↔ get a (i : Int) = get b (j : Int) := Iff.rfl
    rw [← he'] at he
    refine ⟨tab_step hI.1 hi hj ?_, by omega⟩
    rw [c_step (by omega) (by omega), if_neg he,
      tab_get hI.1 (i := i + 1) (j := j) (by omega) (by omega) (by unfold Dn; omega) (by simp +zetaDelta only [size]; push_cast; ring),
      tab_get hI.1 (i := i) (j := j + 1) (by omega) (by omega) (by unfold Dn; omega) (by simp +zetaDelta only [size]; push_cast; ring)]
    push_cast; rfl
  case vc3.step.pre =>
    rename_i hI
    exact ⟨hI.1, rfl⟩
  case vc4.step.post.success =>
    rename_i pref cur suff hr q s hI r s2 hI2
    have hI2 : Tab a b r (Dn a.size b.size pref.length (rangeDown 0 ((b.size : Int) - 1)).length) ∧
        s2 = s + 1 + (rangeDown 0 ((b.size : Int) - 1)).length := hI2
    rw [down_length] at hI2
    have hc : s = t0 + 1 + (a.size + 1) * (b.size + 1) + pref.length * (b.size + 1) := hI.2
    simp only [SPred.down_pure, List.length_append, List.length_singleton] at hI ⊢
    refine ⟨tab_row hI2.1, ?_⟩
    have e : (pref.length + 1) * (b.size + 1) = pref.length * (b.size + 1) + (b.size + 1) := by ring
    omega
  case vc6.pre =>
    rename_i s h n2 m2 w t1 dp
    refine ⟨tab_init a b, ?_⟩
    have : t1 = (((a.size + 1) * (b.size + 1) : Nat) : Int) := hw
    simp only [List.length_nil]
    omega
  case vc7.inv =>
    exact ⟨fun q c => ⌜∃ i j : Nat, q.2.1 = i ∧ q.2.2 = j ∧ Rec a b q.1 i j ∧
        c + 2 * (a.size - i + (b.size - j)) ≤
          t0 + 1 + (a.size + 1) * (b.size + 1) + a.size * (b.size + 1) + 2 * (a.size + b.size)⌝,
      fun q c => ⌜IsLcs a.toList b.toList q.1.toList ∧
        c ≤ t0 + 2 + (a.size + 1) * (b.size + 1) + a.size * (b.size + 1) + 2 * (a.size + b.size)⌝,
      fun q => (a.size - q.2.1).toNat + (b.size - q.2.2).toNat⟩
  case vc8.step.isTrue =>
    rename_i q res ss i1 j1 s hc hl
    obtain ⟨i, j, hi, hj, hR, hcost⟩ := hc
    have hi1 : i1 = i := hi
    have hj1 : j1 = j := hj
    simp +zetaDelta only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, size] at hl
    have h1 := hR.1
    have h2 := hR.2.1
    refine ⟨rec_done hR (by omega), by omega⟩
  case vc9.step.isFalse.isTrue =>
    rename_i q res ss i1 j1 s hc hl he res2 i2 j2
    obtain ⟨i, j, hi, hj, hR, hcost⟩ := hc
    have hi1 : i1 = i := hi
    have hj1 : j1 = j := hj
    simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at hl
    have hl1 : i1 < a.size := hl.1
    have hl2 : j1 < b.size := hl.2
    rw [decide_eq_true_eq, hi1, hj1] at he
    refine ⟨⟨i + 1, j + 1, by simp only [i2]; omega, by simp only [j2]; omega, ?_, by omega⟩, ?_⟩
    · have := rec_push hR (by omega) (by omega) he
      simp only [res2, hi1]; exact this
    · show (a.size - i2).toNat + (b.size - j2).toNat < (a.size - i1).toNat + (b.size - j1).toNat
      simp only [i2, j2]; omega
  case vc10.step.isFalse.isFalse.isTrue =>
    rename_i w t1 dp r res0 s1 hT q res ss i1 j1 s hc hl he hge i2
    obtain ⟨i, j, hi, hj, hR, hcost⟩ := hc
    have hi1 : i1 = i := hi
    have hj1 : j1 = j := hj
    simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at hl
    have hl1 : i1 < a.size := hl.1
    have hl2 : j1 < b.size := hl.2
    rw [decide_eq_true_eq, hi1, hj1] at he
    have hT : Tab a b r (Dn a.size b.size (rangeDown 0 ((a.size : Int) - 1)).length 0) := hT.1
    rw [down_length] at hT
    rw [decide_eq_true_eq, hi1, hj1, tab_get hT (i := i + 1) (j := j) (by omega) (by omega) (by unfold Dn; omega)
      (by push_cast; rfl), tab_get hT (i := i) (j := j + 1) (by omega) (by omega) (by unfold Dn; omega)
      (by simp +zetaDelta only [size]; push_cast; ring)] at hge
    refine ⟨⟨i + 1, j, by simp only [i2]; omega, hj1, rec_left hR (by omega) (by omega) he (by omega), by omega⟩, ?_⟩
    show (a.size - i2).toNat + (b.size - j1).toNat < (a.size - i1).toNat + (b.size - j1).toNat
    simp only [i2]; omega
  case vc11.step.isFalse.isFalse.isFalse =>
    rename_i w t1 dp r res0 s1 hT q res ss i1 j1 s hc hl he hge i2
    obtain ⟨i, j, hi, hj, hR, hcost⟩ := hc
    have hi1 : i1 = i := hi
    have hj1 : j1 = j := hj
    simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at hl
    have hl1 : i1 < a.size := hl.1
    have hl2 : j1 < b.size := hl.2
    rw [decide_eq_true_eq, hi1, hj1] at he
    have hT : Tab a b r (Dn a.size b.size (rangeDown 0 ((a.size : Int) - 1)).length 0) := hT.1
    rw [down_length] at hT
    rw [decide_eq_true_eq, hi1, hj1, tab_get hT (i := i + 1) (j := j) (by omega) (by omega) (by unfold Dn; omega)
      (by push_cast; rfl), tab_get hT (i := i) (j := j + 1) (by omega) (by omega) (by unfold Dn; omega)
      (by simp +zetaDelta only [size]; push_cast; ring)] at hge
    refine ⟨⟨i, j + 1, hi1, by simp only [i2]; omega, rec_right hR (by omega) (by omega) he (by omega), by omega⟩, ?_⟩
    show (a.size - i1).toNat + (b.size - i2).toNat < (a.size - i1).toNat + (b.size - j1).toNat
    simp only [i2]; omega
  case vc12.post.success.pre =>
    rename_i r res s hT
    have hc : s = t0 + 1 + (a.size + 1) * (b.size + 1) + (rangeDown 0 ((a.size : Int) - 1)).length * (b.size + 1) := hT.2
    rw [down_length] at hc
    refine ⟨⟨0, 0, rfl, rfl, ⟨by omega, by omega, by simp [res], by simp [res], by simp [res, C]⟩, by omega⟩, ?_⟩
    show ((a.size : Int) - 0).toNat + ((b.size : Int) - 0).toNat < 2 ^ 64
    omega
  case vc13.post.success.post.success =>
    rename_i r res s hd
    refine ⟨hd.1, ?_⟩
    have h2 := hd.2
    have e : 2 * (a.size + 1) * (b.size + 1) = (a.size + 1) * (b.size + 1) + a.size * (b.size + 1) + (b.size + 1) := by ring
    omega
  all_goals simp

end Lcs

section Edit

/-- The distance of the suffixes from `i` and `j`. -/
def E (a b : Array T) (i j : Nat) : Nat := ed (a.toList.drop i) (b.toList.drop j)

theorem e_bot {a b : Array T} {j : Nat} : E a b a.size j = b.size - j := by
  unfold E; rw [drop_end]; simp [ed]

theorem e_right {a b : Array T} {i : Nat} : E a b i b.size = a.size - i := by
  unfold E; rw [drop_end, ed_nil_right]; simp

theorem e_step {a b : Array T} {i j : Nat} (hi : i < a.size) (hj : j < b.size) : E a b i j =
    if a[i]! = b[j]! then E a b (i + 1) (j + 1)
    else min (E a b (i + 1) (j + 1)) (min (E a b (i + 1) j) (E a b i (j + 1))) + 1 := by
  unfold E
  rw [drop_at a hi, drop_at b hj, ed]

/-- While filling row `i`: the cells from `m - s` hold row `i`, the others row `i + 1`. -/
def Row (a b : Array T) (dp : Array Int) (i s : Nat) : Prop :=
  dp.size = b.size + 1 ∧ ∀ j ≤ b.size, dp[j]! = if b.size ≤ j + s then (E a b i j : Int) else E a b (i + 1) j

/-- A full row. -/
def Full (a b : Array T) (dp : Array Int) (i : Nat) : Prop :=
  dp.size = b.size + 1 ∧ ∀ j ≤ b.size, dp[j]! = (E a b i j : Int)

theorem full_of_row {a b : Array T} {dp : Array Int} {i : Nat} (h : Row a b dp i b.size) : Full a b dp i :=
  ⟨h.1, fun j hj => by rw [h.2 j hj, if_pos (by omega)]⟩

theorem row_init {a b : Array T} {dp : Array Int} {i : Nat} (h : Full a b dp (i + 1)) {v : Int}
    (hv : v = (E a b i b.size : Int)) : Row a b (set dp (b.size : Int) v) i 0 := by
  refine ⟨by simp [h.1], fun j hj => ?_⟩
  rw [getElemBang_set _ _ _ _ (by rw [h.1]; simp), Int.toNat_natCast]
  by_cases e : j = b.size
  · rw [if_pos e, if_pos (by omega), hv, e]
  · rw [if_neg e, if_neg (by omega), h.2 j hj]

theorem row_step {a b : Array T} {dp : Array Int} {i j s : Nat} (h : Row a b dp i s) (hj : j + s + 1 = b.size)
    {v : Int} (hv : v = (E a b i j : Int)) : Row a b (set dp (j : Int) v) i (s + 1) := by
  refine ⟨by simp [h.1], fun x hx => ?_⟩
  rw [getElemBang_set _ _ _ _ (by rw [h.1, Int.toNat_natCast]; omega), Int.toNat_natCast]
  by_cases e : x = j
  · rw [if_pos e, if_pos (by omega), hv, e]
  · rw [if_neg e, h.2 x hx]
    by_cases q : b.size ≤ x + s
    · rw [if_pos q, if_pos (by omega)]
    · rw [if_neg q, if_neg (by omega)]

/-- The first loop of `edit_distance`. -/
def Ini (b : Array T) (dp : Array Int) (t : Nat) : Prop :=
  dp.size = b.size + 1 ∧ ∀ j < t, j ≤ b.size → dp[j]! = ((b.size - j : Nat) : Int)

theorem edit_distance_spec (a b : Array T) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.edit_distance a b
    ⦃⇓ r c => ⌜(∃ k : Nat, r = k ∧ Edits k a.toList b.toList ∧ ∀ k', Edits k' a.toList b.toList → k ≤ k') ∧
      c ≤ t0 + (a.size + 2) * (b.size + 1) + 1⌝⦄ := by
  mvcgen [cp.edit_distance]
  case inv1 => exact ⇓⟨xs, q⟩ c => ⌜Ini b q xs.prefix.length ∧ c = t0 + 1 + (b.size + 1) + xs.prefix.length⌝
  case inv2 =>
    exact ⇓⟨xs, q⟩ c => ⌜(xs.prefix.length ≤ a.size → Full a b q (a.size - xs.prefix.length)) ∧
      c = t0 + 1 + (b.size + 1) + (b.size + 1) + xs.prefix.length * (b.size + 1)⌝
  case inv3 =>
    rename_i pref cur suff hr q s hI diag dp
    exact ⇓⟨xs, q⟩ c => ⌜Row a b q.1 cur.toNat xs.prefix.length ∧
      (xs.prefix.length ≤ b.size → q.2 = (E a b (cur.toNat + 1) (b.size - xs.prefix.length) : Int)) ∧
      c = s + 1 + xs.prefix.length⌝
  case vc1.step =>
    rename_i pref cur suff hr q s hI q2
    simp only [SPred.down_pure, List.length_append, List.length_singleton] at hI ⊢
    obtain ⟨hc, hlen⟩ := range_at hr
    subst hc
    obtain ⟨⟨h1, h2⟩, h3⟩ := hI
    have hlen : pref.length < ((b.size : Int) + 1).toNat := hlen
    refine ⟨⟨by simp [q2, h1], fun j hj hjm => ?_⟩, by omega⟩
    simp only [q2, size]
    rw [getElemBang_set _ _ _ _ (by rw [h1, Int.toNat_natCast]; omega), Int.toNat_natCast]
    by_cases e : j = pref.length
    · rw [if_pos e]
      show (b.size : Int) - pref.length = _
      omega
    · rw [if_neg e]; exact h2 j (by omega) hjm
  case vc2.pre =>
    rename_i s h n2 m2 t1 dp
    refine ⟨⟨by simp +zetaDelta [replicate, size], fun j hj => by simp at hj⟩, ?_⟩
    have : t1 = (b.size : Int) + 1 := rfl
    simp only [List.length_nil]
    omega
  case vc3.step.isTrue =>
    rename_i pref cur suff hr q0 s0 hI0 d0 dp0 pref2 cur2 suff2 hr2 q dp diag s hI old jp he q2
    simp only [SPred.down_pure, List.length_append, List.length_singleton] at hI ⊢
    obtain ⟨i, rfl, hi⟩ := down_at hr
    obtain ⟨j, rfl, hj⟩ := down_at hr2
    rw [decide_eq_true_eq] at he
    have he' : a[i]! = b[j]! ↔ get a (i : Int) = get b (j : Int) := Iff.rfl
    rw [← he'] at he
    obtain ⟨h1, h2, h3⟩ := hI
    rw [Int.toNat_natCast] at h1 h2 ⊢
    have h2 : diag = _ := h2 (by omega)
    refine ⟨row_step h1 hj ?_, fun _ => ?_, by omega⟩
    · rw [e_step (by omega) (by omega), if_pos he, h2, show b.size - pref2.length = j + 1 by omega]
    · show dp[j]! = _
      rw [h1.2 j (by omega), if_neg (by omega), show b.size - (pref2.length + 1) = j by omega]
  case vc4.step.isFalse =>
    rename_i pref cur suff hr q0 s0 hI0 d0 dp0 pref2 cur2 suff2 hr2 q dp diag s hI old jp he q2
    simp only [SPred.down_pure, List.length_append, List.length_singleton] at hI ⊢
    obtain ⟨i, rfl, hi⟩ := down_at hr
    obtain ⟨j, rfl, hj⟩ := down_at hr2
    rw [decide_eq_true_eq] at he
    have he' : a[i]! = b[j]! ↔ get a (i : Int) = get b (j : Int) := Iff.rfl
    rw [← he'] at he
    obtain ⟨h1, h2, h3⟩ := hI
    rw [Int.toNat_natCast] at h1 h2 ⊢
    have h2 : diag = _ := h2 (by omega)
    have ho : old = (E a b (i + 1) j : Int) := by
      show dp[j]! = _
      rw [h1.2 j (by omega), if_neg (by omega)]
    have hn : get dp ((j : Int) + 1) = (E a b i (j + 1) : Int) := by
      rw [show ((j : Int) + 1) = ((j + 1 : Nat) : Int) by push_cast; rfl, get_natCast]
      rw [h1.2 (j + 1) (by omega), if_pos (by omega)]
    refine ⟨row_step h1 hj ?_, fun _ => ?_, by omega⟩
    · rw [e_step (by omega) (by omega), if_neg he, h2, ho, hn, show b.size - pref2.length = j + 1 by omega]
      push_cast; rfl
    · rw [ho, show b.size - (pref2.length + 1) = j by omega]
  case vc5.step.pre =>
    rename_i pref cur suff hr q s hI diag dp
    obtain ⟨i, rfl, hi⟩ := down_at hr
    have hF : Full a b q (a.size - pref.length) := hI.1 (show pref.length ≤ a.size by omega)
    rw [show a.size - pref.length = i + 1 by omega] at hF
    refine ⟨row_init hF ?_, fun _ => ?_, rfl⟩
    · rw [e_right]
      show (a.size : Int) - i = ((a.size - i : Nat) : Int)
      omega
    · show q[b.size]! = _
      rw [hF.2 _ (le_refl _), Int.toNat_natCast]; rfl
  case vc6.step.post.success =>
    rename_i pref cur suff hr q s hI diag dp r dp2 s2 hI2
    obtain ⟨i, rfl, hi⟩ := down_at hr
    have hR : Row a b r.1 ((i : Int).toNat) (rangeDown 0 ((b.size : Int) - 1)).length := hI2.1
    have hc : s2 = s + 1 + (rangeDown 0 ((b.size : Int) - 1)).length := hI2.2.2
    rw [down_length] at hR hc
    rw [Int.toNat_natCast] at hR
    have hc0 : s = t0 + 1 + (b.size + 1) + (b.size + 1) + pref.length * (b.size + 1) := hI.2
    simp only [SPred.down_pure, List.length_append, List.length_singleton] at hc0 ⊢
    refine ⟨fun _ => ?_, ?_⟩
    · rw [show a.size - (pref.length + 1) = i by omega]; exact full_of_row hR
    · have e : (pref.length + 1) * (b.size + 1) = pref.length * (b.size + 1) + (b.size + 1) := by ring
      omega
  case vc8.post.success.pre =>
    rename_i r s hI
    have hI : Ini b r (range 0 ((b.size : Int) + 1)).length ∧
        s = t0 + 1 + (b.size + 1) + (range 0 ((b.size : Int) + 1)).length := hI
    rw [range_length, show ((b.size : Int) + 1 - 0).toNat = b.size + 1 by omega] at hI
    simp only [SPred.down_pure, List.length_nil]
    refine ⟨fun _ => ⟨hI.1.1, fun j hj => ?_⟩, by omega⟩
    rw [hI.1.2 j (by omega) hj, Nat.sub_zero, e_bot]
  case vc9.post.success.post.success =>
    rename_i r s hI
    have hI : ((rangeDown 0 ((a.size : Int) - 1)).length ≤ a.size →
        Full a b r (a.size - (rangeDown 0 ((a.size : Int) - 1)).length)) ∧
        s = t0 + 1 + (b.size + 1) + (b.size + 1) + (rangeDown 0 ((a.size : Int) - 1)).length * (b.size + 1) := hI
    rw [down_length] at hI
    have hF := hI.1 (le_refl _)
    rw [Nat.sub_self] at hF
    refine ⟨⟨ed a.toList b.toList, ?_, edits_ed _ _, fun k' h => ed_le h⟩, ?_⟩
    · show r[0]! = _
      rw [hF.2 0 (by omega)]; rfl
    · have e : (a.size + 2) * (b.size + 1) = a.size * (b.size + 1) + 2 * (b.size + 1) := by ring
      omega
  all_goals simp

end Edit

end Proofs.Cpp.Lcs
