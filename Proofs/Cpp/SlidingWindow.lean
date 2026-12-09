import Proofs.Cpp.Gen.SlidingWindow
import Proofs.Math.InversionMath
import Proofs.Cpp.Lib.Basic

open Std.Do Proofs.Cpp Proofs.Cpp.Gen Proofs.InversionMath

namespace Proofs.Cpp.SlidingWindow

variable {T : Type} [Inhabited T] [LT T] [DecidableLT T]

/-- The monotone queue `q[h, t)` after processing `a[0, i)`: indices and values strictly increasing, all inside the
window `[i - k, i)`, and every element of the window is dominated (`¬ a[j] < a[q[x]]`) by a queue entry at or after
it. -/
structure QInv (a : Array T) (k : Int) (q : Array Int) (h t : Int) (i : Nat) : Prop where
  h0 : 0 ≤ h
  ht : h ≤ t
  ti : t ≤ i
  szq : q.size = a.size
  inc : ∀ x y : Nat, h ≤ x → x < y → (y : Int) < t → q[x]! < q[y]! ∧ a[q[x]!.toNat]! < a[q[y]!.toNat]!
  win : ∀ x : Nat, h ≤ x → (x : Int) < t → (i : Int) - k ≤ q[x]! ∧ q[x]! < i ∧ 0 ≤ q[x]!
  cov : ∀ j : Nat, (i : Int) - k ≤ j → j < i →
    ∃ x : Nat, h ≤ x ∧ (x : Int) < t ∧ (j : Int) ≤ q[x]! ∧ ¬ a[j]! < a[q[x]!.toNat]!

/-- The queue while popping for the new element `a[i]`: the popped entries were not less than `a[i]`, so every
element of the window is dominated by a remaining entry or by `a[i]`. -/
structure PInv (a : Array T) (k : Int) (q : Array Int) (h t : Int) (i : Nat) : Prop where
  h0 : 0 ≤ h
  ht : h ≤ t
  ti : t ≤ i
  szq : q.size = a.size
  inc : ∀ x y : Nat, h ≤ x → x < y → (y : Int) < t → q[x]! < q[y]! ∧ a[q[x]!.toNat]! < a[q[y]!.toNat]!
  win : ∀ x : Nat, h ≤ x → (x : Int) < t → (i : Int) - k ≤ q[x]! ∧ q[x]! < i ∧ 0 ≤ q[x]!
  cov : ∀ j : Nat, (i : Int) - k ≤ j → j < i →
    (∃ x : Nat, h ≤ x ∧ (x : Int) < t ∧ (j : Int) ≤ q[x]! ∧ ¬ a[j]! < a[q[x]!.toNat]!) ∨ ¬ a[j]! < a[i]!

/-- `m` is a minimum of the window `a[m, m + k)`. -/
def MinAt (a : Array T) (k : Int) (r : T) (m : Nat) : Prop :=
  (∃ j : Nat, m ≤ j ∧ (j : Int) < m + k ∧ r = a[j]!) ∧ ∀ j : Nat, m ≤ j → (j : Int) < m + k → ¬ a[j]! < r

/-- The results for the windows ending before `i`. -/
def RInv (a : Array T) (k : Int) (res : Array T) (i : Nat) : Prop :=
  res.size = ((i : Int) - k + 1).toNat ∧ ∀ m : Nat, m < res.size → MinAt a k res[m]! m

theorem pinv_of_qinv {a : Array T} {k : Int} {q : Array Int} {h t : Int} {i : Nat} (I : QInv a k q h t i) :
    PInv a k q h t i :=
  ⟨I.h0, I.ht, I.ti, I.szq, I.inc, I.win, fun j h1 h2 => Or.inl (I.cov j h1 h2)⟩

/-- Popping the last entry, which is not less than `a[i]`. -/
theorem pinv_pop (sw : StrictWeak T) {a : Array T} {k : Int} {q : Array Int} {h t : Int} {i : Nat}
    (I : PInv a k q h t i) (hht : h < t) (hge : ¬ a[q[(t - 1).toNat]!.toNat]! < a[i]!) :
    PInv a k q h (t - 1) i := by
  refine ⟨I.h0, by omega, by have := I.ti; omega, I.szq, fun x y h1 h2 h3 => I.inc x y h1 h2 (by omega),
    fun x h1 h2 => I.win x h1 (by omega), fun j h1 h2 => ?_⟩
  rcases I.cov j h1 h2 with ⟨x, x1, x2, x3, x4⟩ | h
  · by_cases hx : (x : Int) < t - 1
    · exact Or.inl ⟨x, x1, hx, x3, x4⟩
    · have : x = (t - 1).toNat := by omega
      subst this
      exact Or.inr (sw.le_trans hge x4)
  · exact Or.inr h


/-- Appending `i` after popping: the queue for `a[0, i + 1)` before dropping the front. -/
theorem push_qinv (sw : StrictWeak T) {a : Array T} {k : Int} {q : Array Int} {h t : Int} {i : Nat}
    (I : PInv a k q h t i) (hi : i < a.size) (hk : 1 ≤ k)
    (hdone : t = h ∨ a[q[(t - 1).toNat]!.toNat]! < a[i]!) :
    QInv a (k + 1) (set q t i) h (t + 1) (i + 1) := by
  have hsz := I.szq
  have hh0 := I.h0
  have hht := I.ht
  have hti := I.ti
  have hts : t.toNat < q.size := by omega
  have hget : ∀ x : Nat, (set q t (i : Int))[x]! = if x = t.toNat then (i : Int) else q[x]! := by
    intro x; rw [getElemBang_set _ _ _ _ hts]
  refine ⟨I.h0, by have := I.ht; omega, by have := I.ti; omega, by simp [hsz], fun x y h1 h2 h3 => ?_,
    fun x h1 h2 => ?_, fun j h1 h2 => ?_⟩
  · rw [hget x, hget y]
    have hx : x ≠ t.toNat := by omega
    rw [if_neg hx]
    by_cases hy : y = t.toNat
    · rw [if_pos hy]
      simp only [Int.toNat_natCast]
      have hw := I.win x h1 (by omega)
      refine ⟨by omega, ?_⟩
      rcases hdone with e | hlt
      · omega
      · by_cases hxt : (x : Int) = t - 1
        · have : x = (t - 1).toNat := by omega
          rw [this]; exact hlt
        · have := I.inc x (t - 1).toNat h1 (by omega) (by omega)
          exact sw.trans _ _ _ this.2 hlt
    · rw [if_neg hy]; exact I.inc x y h1 h2 (by omega)
  · rw [hget x]
    by_cases hx : x = t.toNat
    · rw [if_pos hx]; push_cast; omega
    · rw [if_neg hx]
      have := I.win x h1 (by omega)
      push_cast; omega
  · push_cast at h1 h2
    by_cases hj : j = i
    · subst hj
      refine ⟨t.toNat, by omega, by omega, ?_⟩
      rw [hget, if_pos rfl]; simp only [Int.toNat_natCast]
      exact ⟨le_refl _, sw.irrefl _⟩
    · rcases I.cov j (by omega) (by omega) with ⟨x, x1, x2, x3, x4⟩ | hge
      · refine ⟨x, x1, by omega, ?_⟩
        rw [hget, if_neg (by omega)]; exact ⟨x3, x4⟩
      · refine ⟨t.toNat, by omega, by omega, ?_⟩
        rw [hget, if_pos rfl]; simp only [Int.toNat_natCast]
        exact ⟨by omega, hge⟩


/-- Dropping the front entry when it left the window. -/
theorem drop_qinv {a : Array T} {k : Int} {q : Array Int} {h t : Int} {i : Nat}
    (I : QInv a (k + 1) q h t (i + 1)) (hk : 1 ≤ k) :
    QInv a k q (if q[h.toNat]! ≤ (i : Int) - k then h + 1 else h) t (i + 1) ∧
      (if q[h.toNat]! ≤ (i : Int) - k then h + 1 else h) < t := by
  have hh0 := I.h0
  have hht := I.ht
  -- the entry holding `i` is at or after the front
  obtain ⟨xi, xi1, xi2, xi3, -⟩ := I.cov i (by push_cast; omega) (by push_cast; omega)
  have hwi := I.win xi xi1 xi2
  have hqi : q[xi]! = i := by push_cast at hwi; omega
  by_cases hp : q[h.toNat]! ≤ (i : Int) - k
  · rw [if_pos hp]
    have hxh : xi ≠ h.toNat := by intro e; rw [e] at hqi; omega
    refine ⟨⟨by omega, by omega, I.ti, I.szq, fun x y h1 h2 h3 => I.inc x y (by omega) h2 h3,
      fun x h1 h2 => ?_, fun j h1 h2 => ?_⟩, by omega⟩
    · have := I.win x (by omega) h2
      have := I.win h.toNat (by omega) (by omega)
      have := I.inc h.toNat x (by omega) (by omega) h2
      push_cast at *; omega
    · obtain ⟨x, x1, x2, x3, x4⟩ := I.cov j (by push_cast at *; omega) h2
      have hxh' : x ≠ h.toNat := by intro e; rw [e] at x3; push_cast at h1; omega
      exact ⟨x, by omega, x2, x3, x4⟩
  · rw [if_neg hp]
    refine ⟨⟨hh0, hht, I.ti, I.szq, I.inc, fun x h1 h2 => ?_, fun j h1 h2 => I.cov j (by push_cast at *; omega) h2⟩,
      by omega⟩
    have := I.win x h1 h2
    by_cases hx : x = h.toNat
    · subst hx; push_cast at *; omega
    · have := I.inc h.toNat x (by omega) (by omega) h2
      push_cast at *; omega

/-- The front of the queue is a minimum of the window ending at `i`. -/
theorem front_min (sw : StrictWeak T) {a : Array T} {k : Int} {q : Array Int} {h t : Int} {i : Nat}
    (I : QInv a k q h t (i + 1)) (hlt : h < t) (hik : k - 1 ≤ i) :
    MinAt a k a[q[h.toNat]!.toNat]! ((i : Int) + 1 - k).toNat := by
  have hh0 := I.h0
  have hw := I.win h.toNat (by omega) (by omega)
  push_cast at hw
  refine ⟨⟨q[h.toNat]!.toNat, by omega, by omega, rfl⟩, fun j h1 h2 => ?_⟩
  obtain ⟨x, x1, x2, x3, x4⟩ := I.cov j (by push_cast; omega) (by push_cast; omega)
  have hle : ¬ a[q[x]!.toNat]! < a[q[h.toNat]!.toNat]! := by
    by_cases hx : x = h.toNat
    · rw [hx]; exact sw.irrefl _
    · exact sw.asymm (I.inc h.toNat x (by omega) (by omega) x2).2
  exact sw.le_trans hle x4


/-- One iteration of `slide_min` after popping: push `i`, drop the front, record the window's minimum. -/
theorem step_all (sw : StrictWeak T) {a : Array T} {k : Int} (hk : 1 ≤ k)
    {q0 : Array Int} {res0 : Array T} {h t tR : Int} {i : Nat} {s2 : Nat} {B : Nat}
    (hQ : QInv a k q0 h t i) (hR : RInv a k res0 i) (hi : i < a.size)
    (hP : PInv a k q0 h tR i) (hdone : tR = h ∨ a[q0[(tR - 1).toNat]!.toNat]! < a[i]!)
    (hc : s2 + (tR - h).toNat ≤ B + 2) (h' : Int) (hh' : h' = if (set q0 tR i)[h.toNat]! ≤ (i : Int) - k then h + 1 else h)
    (res' : Array T) (hres : res' = if k - 1 ≤ i then res0.push a[(set q0 tR i)[h'.toNat]!.toNat]! else res0)
    (c' : Nat) (hc' : c' = s2 + (if k - 1 ≤ i then 1 else 0)) :
    QInv a k (set q0 tR i) h' (tR + 1) (i + 1) ∧ RInv a k res' (i + 1) ∧ c' + (tR + 1 - h').toNat ≤ B + 4 := by
  have hpush := push_qinv sw hP hi hk hdone
  obtain ⟨hD, hlt⟩ := drop_qinv (k := k) (by simpa using hpush) hk
  rw [← hh'] at hD hlt
  refine ⟨hD, ?_, ?_⟩
  · obtain ⟨r1, r2⟩ := hR
    by_cases hki : k - 1 ≤ i
    · rw [if_pos hki] at hres
      subst hres
      refine ⟨by simp [r1]; omega, fun m hm => ?_⟩
      simp only [Array.size_push] at hm
      by_cases hm' : m < res0.size
      · rw [getElem!_pos (res0.push _) m (by simp; omega), Array.getElem_push_lt hm', ← getElem!_pos res0 m hm']
        exact r2 m hm'
      · have e : m = res0.size := by omega
        subst e
        rw [getElem!_pos (res0.push _) res0.size (by simp), Array.getElem_push_eq, r1]
        rw [show (i : Int) - k + 1 = (i : Int) + 1 - k by ring]
        exact front_min sw hD hlt hki
    · rw [if_neg hki] at hres
      subst hres
      exact ⟨by rw [r1]; omega, r2⟩
  · have := hP.ht
    split at hc' <;> split at hh' <;> omega

theorem slide_min_spec (sw : StrictWeak T) (a : Array T) (k : Int) (hk : 1 ≤ k) (hkn : k ≤ a.size)
    (hn : a.size < 2 ^ 30) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.slide_min a k
    ⦃⇓ r c => ⌜r.size = a.size + 1 - k.toNat ∧ (∀ m : Nat, m < r.size → MinAt a k r[m]! m) ∧
      c ≤ t0 + 1 + 5 * a.size⌝⦄ := by
  mvcgen [cp.slide_min]
  case inv1 =>
    exact ⇓⟨xs, st⟩ c => ⌜QInv a k st.1 st.2.2.1 st.2.2.2 xs.prefix.length ∧ RInv a k st.2.1 xs.prefix.length ∧
      c + (st.2.2.2 - st.2.2.1).toNat ≤ t0 + 1 + a.size + 4 * xs.prefix.length⌝
  case vc1.inv =>
    rename_i s0 h0 nI q1 res1 pref cur suff hr b q ss1 res ss h t s hI
    exact ⟨fun tb c => ⌜PInv a k q h tb pref.length ∧
        c + (tb - h).toNat ≤ t0 + 1 + a.size + 4 * pref.length + 1⌝,
      fun tb c => ⌜PInv a k q h tb pref.length ∧ (tb = h ∨ a[q[(tb - 1).toNat]!.toNat]! < a[pref.length]!) ∧
        c + (tb - h).toNat ≤ t0 + 1 + a.size + 4 * pref.length + 2⌝,
      fun tb => tb.toNat⟩
  case vc2.step.isTrue =>
    rename_i s0 h0 nI q1 res1 pref cur suff hr b q ss1 res ss h t s hI tb s2 hcont hcond
    have hc : cur = pref.length := by simpa using range_cursor hr
    simp only [q, ss1, res, ss, h, t] at hcont hcond ⊢
    obtain ⟨hP, hcost⟩ := hcont
    refine ⟨hP, ?_, by omega⟩
    simp only [Bool.not_not, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not,
      not_not, gt_iff_lt] at hcond
    by_cases hlt : b.2.2.1 < tb
    · right
      simp only [hlt, decide_true, Bool.true_and, Bool.not_eq_false', decide_eq_true_eq] at hcond
      simpa [get, hc] using hcond
    · left; have := hP.ht; omega
  case vc3.step.isFalse =>
    rename_i s0 h0 nI q1 res1 pref cur suff hr b q ss1 res ss h t s hI tb s2 hcont hcond tN
    have hc : cur = pref.length := by simpa using range_cursor hr
    simp only [q, ss1, res, ss, h, t, tN] at hcont hcond ⊢
    obtain ⟨hP, hcost⟩ := hcont
    simp only [Bool.not_not, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not,
      gt_iff_lt, Bool.not_eq_false] at hcond
    obtain ⟨hlt, hge⟩ := hcond
    have hge' : ¬ a[b.1[(tb - 1).toNat]!.toNat]! < a[pref.length]! := by simpa [get, hc] using hge
    refine ⟨⟨pinv_pop sw hP hlt hge', by omega⟩, by have := hP.h0; omega⟩
  case vc4.step.pre =>
    rename_i s0 h0 nI q1 res1 pref cur suff hr b q ss1 res ss h t s hI
    simp only [q, ss1, res, ss, h, t] at hI ⊢
    obtain ⟨hQ, hR, hcost⟩ := hI
    have := hQ.ti
    have hl := congrArg List.length hr
    simp only [range_length, nI, size, List.length_append, List.length_cons] at hl
    refine ⟨⟨pinv_of_qinv hQ, by omega⟩, ?_⟩
    simp only [fuel]; omega
  case vc5.step.post.success.isTrue.isTrue =>
    rename_i s0 h0 nI q1 res1 pref cur suff hr b q ss1 res ss h t s hI tR qN tN jp hc1 hN hc2 s2 hdone resN
    have hc : cur = pref.length := by simpa using range_cursor hr
    have hl := congrArg List.length hr
    simp only [range_length, nI, size, List.length_append, List.length_cons] at hl
    simp only [q, ss1, res, ss, h, t, qN, tN, hN, resN] at hI hdone hc1 hc2 ⊢
    obtain ⟨hQ, hR, hcost⟩ := hI
    obtain ⟨hP, hdn, hcd⟩ := hdone
    simp only [hc, get, decide_eq_true_eq, decide_eq_false_iff_not, Int.toNat_natCast, ge_iff_le, not_le,
      Bool.not_eq_true] at hc1 hc2
    have := step_all sw hk hQ hR (by omega) hP hdn hcd hN (by simp [hc, hc1, q, ss1, res, ss, h, t, qN, tN, hN, resN]) resN
      (by simp [hc, hc2, get, q, ss1, res, ss, h, t, qN, tN, hN, resN]) _ rfl
    simp only [List.length_append, List.length_singleton, hc, q, ss1, res, ss, h, t, qN, tN, hN, resN] at this ⊢
    refine ⟨this.1, this.2.1, ?_⟩
    have := this.2.2
    rw [if_pos (by omega)] at this
    omega
  case vc6.step.post.success.isTrue.isFalse =>
    rename_i s0 h0 nI q1 res1 pref cur suff hr b q ss1 res ss h t s hI tR qN tN jp hc1 hN hc2 s2 hdone
    have hc : cur = pref.length := by simpa using range_cursor hr
    have hl := congrArg List.length hr
    simp only [range_length, nI, size, List.length_append, List.length_cons] at hl
    simp only [q, ss1, res, ss, h, t, qN, tN, hN] at hI hdone hc1 hc2 ⊢
    obtain ⟨hQ, hR, hcost⟩ := hI
    obtain ⟨hP, hdn, hcd⟩ := hdone
    simp only [hc, get, decide_eq_true_eq, decide_eq_false_iff_not, Int.toNat_natCast, ge_iff_le, not_le,
      Bool.not_eq_true] at hc1 hc2
    have := step_all sw hk hQ hR (by omega) hP hdn hcd hN (by simp [hc, hc1, q, ss1, res, ss, h, t, qN, tN, hN]) b.2.1
      (by simp [hc2, q, ss1, res, ss, h, t, qN, tN, hN]; omega) _ rfl
    simp only [List.length_append, List.length_singleton, hc, q, ss1, res, ss, h, t, qN, tN, hN] at this ⊢
    refine ⟨this.1, this.2.1, ?_⟩
    have := this.2.2
    rw [if_neg (by omega)] at this
    omega
  case vc7.step.post.success.isFalse.isTrue =>
    rename_i s0 h0 nI q1 res1 pref cur suff hr b q ss1 res ss h t s hI tR qN tN jp hc1 hc2 s2 hdone resN
    have hc : cur = pref.length := by simpa using range_cursor hr
    have hl := congrArg List.length hr
    simp only [range_length, nI, size, List.length_append, List.length_cons] at hl
    simp only [q, ss1, res, ss, h, t, qN, tN, resN] at hI hdone hc1 hc2 ⊢
    obtain ⟨hQ, hR, hcost⟩ := hI
    obtain ⟨hP, hdn, hcd⟩ := hdone
    simp only [hc, get, decide_eq_true_eq, decide_eq_false_iff_not, Int.toNat_natCast, ge_iff_le, not_le,
      Bool.not_eq_true] at hc1 hc2
    have := step_all sw hk hQ hR (by omega) hP hdn hcd b.2.2.1 (by simp [hc, hc1, q, ss1, res, ss, h, t, qN, tN, resN]) resN
      (by simp [hc, hc2, get, q, ss1, res, ss, h, t, qN, tN, resN]) _ rfl
    simp only [List.length_append, List.length_singleton, hc, q, ss1, res, ss, h, t, qN, tN, resN] at this ⊢
    refine ⟨this.1, this.2.1, ?_⟩
    have := this.2.2
    rw [if_pos (by omega)] at this
    omega
  case vc8.step.post.success.isFalse.isFalse =>
    rename_i s0 h0 nI q1 res1 pref cur suff hr b q ss1 res ss h t s hI tR qN tN jp hc1 hc2 s2 hdone
    have hc : cur = pref.length := by simpa using range_cursor hr
    have hl := congrArg List.length hr
    simp only [range_length, nI, size, List.length_append, List.length_cons] at hl
    simp only [q, ss1, res, ss, h, t, qN, tN] at hI hdone hc1 hc2 ⊢
    obtain ⟨hQ, hR, hcost⟩ := hI
    obtain ⟨hP, hdn, hcd⟩ := hdone
    simp only [hc, get, decide_eq_true_eq, decide_eq_false_iff_not, Int.toNat_natCast, ge_iff_le, not_le,
      Bool.not_eq_true] at hc1 hc2
    have := step_all sw hk hQ hR (by omega) hP hdn hcd b.2.2.1 (by simp [hc, hc1, q, ss1, res, ss, h, t, qN, tN]) b.2.1
      (by simp [hc2, q, ss1, res, ss, h, t, qN, tN]; omega) _ rfl
    simp only [List.length_append, List.length_singleton, hc, q, ss1, res, ss, h, t, qN, tN] at this ⊢
    refine ⟨this.1, this.2.1, ?_⟩
    have := this.2.2
    rw [if_neg (by omega)] at this
    omega
  case vc9.pre =>
    rename_i s0 h0 nI q1 res1
    simp only [q1, res1, nI, size, replicate]
    refine ⟨⟨le_refl _, le_refl _, le_refl _, by simp, fun x y _ _ h3 => by omega, fun x _ h2 => by omega,
      fun j h1 h2 => by simp at h2⟩, ⟨by simp; omega, fun m hm => by simp at hm⟩, by simp; omega⟩
  case vc10.post.success =>
    rename_i s0 h0 nI q1 res1 rF ssF resF s hF
    simp only [resF, ssF] at hF ⊢
    obtain ⟨hQ, ⟨r1, r2⟩, hcost⟩ := hF
    simp only [range_length, nI, size, sub_zero, Int.toNat_natCast] at r1 hcost
    refine ⟨by rw [r1]; omega, r2, by omega⟩
  all_goals first | exact ExceptConds.entails_false | simp

end Proofs.Cpp.SlidingWindow

namespace Proofs.Cpp.SlidingWindow

/-- The reversed order `x <ᵣ y ↔ y < x`. -/
def revLT (T : Type) [LT T] : LT T := ⟨fun x y => @LT.lt T _ y x⟩

def revDec (T : Type) [LT T] [DecidableLT T] : @DecidableLT T (revLT T) := fun x y => (inferInstance : Decidable (y < x))

theorem slide_max_eq {T : Type} [Inhabited T] [LT T] [DecidableLT T] (a : Array T) (k : Int) :
    cp.slide_max a k = @cp.slide_min T _ (revLT T) (revDec T) a k := rfl

theorem strictWeak_rev {T : Type} [LT T] (sw : StrictWeak T) : @StrictWeak T (revLT T) :=
  @StrictWeak.mk T (revLT T) (fun a => sw.irrefl a) (fun a b c ab bc => sw.trans c b a bc ab)
    (fun a b c h1 h2 h3 h4 => (sw.incomp a b c h2 h1 h4 h3).symm)

/-- `r` is a maximum of the window `a[m, m + k)`. -/
def MaxAt {T : Type} [Inhabited T] [LT T] (a : Array T) (k : Int) (r : T) (m : Nat) : Prop :=
  (∃ j : Nat, m ≤ j ∧ (j : Int) < m + k ∧ r = a[j]!) ∧ ∀ j : Nat, m ≤ j → (j : Int) < m + k → ¬ r < a[j]!

theorem slide_max_spec {T : Type} [Inhabited T] [LT T] [DecidableLT T] (sw : StrictWeak T) (a : Array T) (k : Int)
    (hk : 1 ≤ k) (hkn : k ≤ a.size) (hn : a.size < 2 ^ 30) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.slide_max a k
    ⦃⇓ r c => ⌜r.size = a.size + 1 - k.toNat ∧ (∀ m : Nat, m < r.size → MaxAt a k r[m]! m) ∧
      c ≤ t0 + 1 + 5 * a.size⌝⦄ := by
  rw [slide_max_eq]
  exact @slide_min_spec T _ (revLT T) (revDec T) (strictWeak_rev sw) a k hk hkn hn t0

end Proofs.Cpp.SlidingWindow
