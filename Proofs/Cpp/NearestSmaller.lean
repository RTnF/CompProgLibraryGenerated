import Proofs.Cpp.Gen.NearestSmaller
import Proofs.Math.InversionMath
import Proofs.Cpp.Lib.Basic

open Std.Do Proofs.Cpp Proofs.Cpp.Gen Proofs.InversionMath

namespace Proofs.Cpp.NearestSmaller

section Stack

variable {T : Type} [LT T]

/-- `o` is the nearest `k < m` with `g k < g m` (`none` when there is none). -/
def Near (g : Nat → T) (m : Nat) : Option Nat → Prop
  | none => ∀ j < m, ¬ g j < g m
  | some k => k < m ∧ g k < g m ∧ ∀ j, k < j → j < m → ¬ g j < g m

/-- Every stack entry has the entry below it as its nearest smaller position. -/
def Chain (g : Nat → T) : List Nat → Prop
  | [] => True
  | k :: S => Near g k S.head? ∧ Chain g S

/-- While popping for `m`: the positions between the top of the stack and `m` are not less than `g m`. -/
def Cand (g : Nat → T) (m : Nat) (S : List Nat) : Prop :=
  (∀ k ∈ S.head?, k < m) ∧ ∀ j < m, (∀ k ∈ S.head?, k < j) → ¬ g j < g m

/-- The array `st` holds the stack `S` (top first) through the position map `p`. -/
def Holds (p : Nat → Int) (st : Array Int) : List Nat → Prop
  | [] => True
  | k :: S => st[S.length]! = p k ∧ Holds p st S

theorem cand_pop (sw : StrictWeak T) {g : Nat → T} {m k : Nat} {S : List Nat} (h : Cand g m (k :: S))
    (hc : Chain g (k :: S)) (hk : ¬ g k < g m) : Cand g m S := by
  have hkm : k < m := h.1 k (by simp)
  have hn := hc.1
  cases hS : S.head? with
  | none =>
    rw [hS] at hn
    refine ⟨by simp [hS], fun j hj _ => ?_⟩
    rcases Nat.lt_trichotomy j k with e | e | e
    · exact sw.le_trans hk (hn j e)
    · subst e; exact hk
    · exact h.2 j hj (by simpa using e)
  | some x =>
    rw [hS] at hn
    obtain ⟨hx, -, hx2⟩ := hn
    refine ⟨by simp [hS]; omega, fun j hj hj2 => ?_⟩
    have hxj : x < j := hj2 x (by simp [hS])
    rcases Nat.lt_trichotomy j k with e | e | e
    · exact sw.le_trans hk (hx2 j hxj e)
    · subst e; exact hk
    · exact h.2 j hj (by simpa using e)

theorem near_of_cand {g : Nat → T} {m : Nat} {S : List Nat} (h : Cand g m S)
    (hd : ∀ k ∈ S.head?, g k < g m) : Near g m S.head? := by
  cases hS : S.head? with
  | none => exact fun j hj => h.2 j hj (by simp [hS])
  | some k =>
    exact ⟨h.1 k (by simp [hS]), hd k (by simp [hS]), fun j h1 h2 => h.2 j h2 (by simpa [hS] using h1)⟩

theorem cand_start {g : Nat → T} {m : Nat} {S : List Nat} (h : S.head? = if m = 0 then none else some (m - 1)) :
    Cand g m S := by
  unfold Cand
  rw [h]
  by_cases e : m = 0
  · simp [e]
  · simp only [e, if_false, Option.mem_def, Option.some.injEq]
    exact ⟨fun k hk => by omega, fun j hj hj2 => by have := hj2 _ rfl; omega⟩

theorem holds_set {p : Nat → Int} {st : Array Int} {i : Int} {v : Int} {S : List Nat} (h : Holds p st S)
    (hi : S.length ≤ i.toNat) (hs : i.toNat < st.size) : Holds p (set st i v) S := by
  induction S with
  | nil => trivial
  | cons k S ih =>
    simp only [List.length_cons] at hi
    refine ⟨?_, ih h.2 (by omega)⟩
    rw [getElemBang_set _ _ _ _ hs, if_neg (by omega)]
    exact h.1

/-- The written answer. -/
def ans (p : Nat → Int) (d : Int) : Option Nat → Int
  | none => d
  | some k => p k

end Stack

section Loop

variable {T : Type} [Inhabited T] [LT T] [DecidableLT T]

/-- The values in processing order. -/
def vals (a : Array T) (p : Nat → Int) (m : Nat) : T := a[(p m).toNat]!

/-- The answers of the first `m` positions are written. -/
def Res (a : Array T) (p : Nat → Int) (d : Int) (res : Array Int) (m : Nat) : Prop :=
  res.size = a.size ∧ ∀ j < m, ∃ o, Near (vals a p) j o ∧ res[(p j).toNat]! = ans p d o

/-- The stack before position `m`. -/
def Out (a : Array T) (p : Nat → Int) (st : Array Int) (t : Int) (m : Nat) : Prop :=
  st.size = a.size ∧ ∃ S : List Nat, t = S.length ∧ S.length ≤ m ∧ Holds p st S ∧ Chain (vals a p) S ∧
    S.head? = if m = 0 then none else some (m - 1)

/-- The stack while popping for position `m`. -/
def Inn (a : Array T) (p : Nat → Int) (st : Array Int) (t : Int) (m : Nat) : Prop :=
  st.size = a.size ∧ ∃ S : List Nat, t = S.length ∧ S.length ≤ m ∧ Holds p st S ∧ Chain (vals a p) S ∧
    Cand (vals a p) m S

theorem inn_of_out {a : Array T} {p : Nat → Int} {st : Array Int} {t : Int} {m : Nat} (h : Out a p st t m) :
    Inn a p st t m := by
  obtain ⟨hs, S, h1, h2, h3, h4, h5⟩ := h
  exact ⟨hs, S, h1, h2, h3, h4, cand_start h5⟩

theorem inn_nonneg {a : Array T} {p : Nat → Int} {st : Array Int} {t : Int} {m : Nat} (h : Inn a p st t m) :
    0 ≤ t ∧ t ≤ m := by
  obtain ⟨hs, S, h1, h2, -⟩ := h
  omega

/-- The test of the inner loop. -/
def more (a : Array T) (st : Array Int) (t i : Int) : Bool :=
  decide (t > 0) && !decide (get a (get st (t - 1)) < get a i)

theorem inn_pop (sw : StrictWeak T) {a : Array T} {p : Nat → Int} {st : Array Int} {t : Int} {m : Nat}
    (h : Inn a p st t m) (hm : more a st t (p m) = true) : Inn a p st (t - 1) m ∧ 0 < t := by
  obtain ⟨hs, S, h1, h2, h3, h4, h5⟩ := h
  simp only [more, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at hm
  cases S with
  | nil => simp at h1; omega
  | cons k S =>
    have e : (t - 1).toNat = S.length := by simp at h1; omega
    have hk : ¬ vals a p k < vals a p m := by
      have := hm.2
      rwa [get_eq a (get st (t - 1)), get_eq st, e, h3.1] at this
    simp only [List.length_cons] at h1 h2
    exact ⟨⟨hs, S, by omega, by omega, h3.2, h4.2, cand_pop sw h5 h4 hk⟩, hm.1⟩

theorem inn_done {a : Array T} {p : Nat → Int} {st res : Array Int} {t d : Int} {m : Nat}
    (hp : ∀ j < a.size, (p j).toNat < a.size) (hinj : ∀ i < a.size, ∀ j < a.size, (p i).toNat = (p j).toNat → i = j)
    (hma : m < a.size) (h : Inn a p st t m) (hm : more a st t (p m) = false) (hr : Res a p d res m) :
    Res a p d (set res (p m) (if decide (t > 0) then get st (t - 1) else d)) (m + 1) ∧
      Out a p (set st t (p m)) (t + 1) (m + 1) := by
  obtain ⟨hs, S, h1, h2, h3, h4, h5⟩ := h
  have hhead : ∀ k ∈ S.head?, vals a p k < vals a p m ∧ get st (t - 1) = p k ∧ 0 < t := by
    intro k hk
    cases S with
    | nil => simp at hk
    | cons x S =>
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hk
      subst hk
      have ht : 0 < t := by simp at h1; omega
      have e : (t - 1).toNat = S.length := by simp at h1; omega
      have hg : get st (t - 1) = p x := by rw [get_eq, e]; exact h3.1
      refine ⟨?_, hg, ht⟩
      simp only [more, gt_iff_lt, ht, decide_true, Bool.true_and, Bool.not_eq_false', decide_eq_true_eq] at hm
      rw [hg] at hm
      exact hm
  have hnear := near_of_cand h5 (fun k hk => (hhead k hk).1)
  have hts : t.toNat < st.size := by omega
  refine ⟨⟨by simp [hr.1], fun j hj => ?_⟩, by simp [hs], m :: S, by simp; omega, by simp; omega, ?_,
    ⟨hnear, h4⟩, by simp⟩
  · rw [getElemBang_set _ _ _ _ (by rw [hr.1]; exact hp m hma)]
    by_cases e : j = m
    · subst e
      rw [if_pos rfl]
      refine ⟨_, hnear, ?_⟩
      cases hS : S.head? with
      | none =>
        have : S = [] := List.head?_eq_none_iff.1 hS
        subst this
        simp at h1; subst h1; rfl
      | some k =>
        obtain ⟨-, hg, ht⟩ := hhead k hS
        simp only [gt_iff_lt, ht, decide_true, if_true, hg]; rfl
    · rw [if_neg (fun e' => e (hinj j (by omega) m hma e'))]
      exact hr.2 j (by omega)
  · refine ⟨?_, holds_set h3 (by omega) hts⟩
    rw [getElemBang_set _ _ _ _ hts, if_pos (by omega)]

end Loop

section Spec

variable {T : Type} [Inhabited T] [LT T] [DecidableLT T]

/-- `r` is the largest `j < i` with `a[j] < a[i]`, or `-1`. -/
def IsLeft (a : Array T) (i : Nat) (r : Int) : Prop :=
  -1 ≤ r ∧ r < i ∧ (0 ≤ r → a[r.toNat]! < a[i]!) ∧ ∀ j : Nat, r < j → j < i → ¬ a[j]! < a[i]!

/-- `r` is the smallest `j > i` with `a[j] < a[i]`, or `a.size`. -/
def IsRight (a : Array T) (i : Nat) (r : Int) : Prop :=
  i < r ∧ r ≤ a.size ∧ (r < a.size → a[r.toNat]! < a[i]!) ∧ ∀ j : Nat, i < j → (j : Int) < r → ¬ a[j]! < a[i]!

theorem rangeDown_cursor {a b cur : Int} {pref suff : List Int} (h : rangeDown a b = pref ++ cur :: suff) :
    cur = b - pref.length ∧ pref.length < (b - a + 1).toNat := by
  have hl : pref.length < (rangeDown a b).length := by rw [h]; simp
  have e := congrArg (fun l => l[pref.length]?) h
  simp only [List.getElem?_append_right (Nat.le_refl pref.length), Nat.sub_self, List.getElem?_cons_zero] at e
  simp only [rangeDown, List.length_map, List.length_range] at e hl
  rw [List.getElem?_map, List.getElem?_range hl] at e
  simp at e
  exact ⟨by omega, hl⟩

theorem range_cursor' {b cur : Int} {pref suff : List Int} (h : range 0 b = pref ++ cur :: suff) :
    cur = pref.length ∧ pref.length < b.toNat := by
  have hl := congrArg List.length h
  simp only [range_length, List.length_append, List.length_cons] at hl
  exact ⟨by simpa using range_cursor h, by omega⟩

theorem left_of_res {a : Array T} {res : Array Int} (h : Res a (fun j => (j : Int)) (-1) res a.size) :
    ∀ i < a.size, IsLeft a i res[i]! := by
  intro i hi
  obtain ⟨o, hn, hr⟩ := h.2 i hi
  simp only [Int.toNat_natCast] at hr
  rw [hr]
  cases o with
  | none =>
    refine ⟨le_refl _, by simp only [ans]; omega, by simp [ans], fun j _ hj => ?_⟩
    simpa [vals] using hn j hj
  | some k =>
    obtain ⟨h1, h2, h3⟩ := hn
    refine ⟨by simp only [ans]; omega, by simp only [ans]; omega, fun _ => by simpa [ans, vals] using h2,
      fun j hk hj => ?_⟩
    simpa [vals] using h3 j (by simpa [ans] using hk) hj

theorem right_of_res {a : Array T} {res : Array Int}
    (h : Res a (fun j => (a.size : Int) - 1 - j) a.size res a.size) : ∀ i < a.size, IsRight a i res[i]! := by
  intro i hi
  obtain ⟨o, hn, hr⟩ := h.2 (a.size - 1 - i) (by omega)
  have e : ((a.size : Int) - 1 - ((a.size - 1 - i : Nat) : Int)).toNat = i := by omega
  have hv : ∀ j < a.size, vals a (fun j => (a.size : Int) - 1 - j) (a.size - 1 - j) = a[j]! := by
    intro j hj
    have e : ((a.size : Int) - 1 - ((a.size - 1 - j : Nat) : Int)).toNat = j := by omega
    simp only [vals, e]
  simp only [e] at hr
  rw [hr]
  cases o with
  | none =>
    refine ⟨by simp only [ans]; omega, by simp [ans], by simp [ans], fun j hj hj2 => ?_⟩
    simp only [ans] at hj2
    have := hn (a.size - 1 - j) (by omega)
    rwa [hv j (by omega), hv i hi] at this
  | some k =>
    obtain ⟨h1, h2, h3⟩ := hn
    refine ⟨by simp only [ans]; omega, by simp only [ans]; omega, fun _ => ?_, fun j hj hj2 => ?_⟩
    · rw [hv i hi] at h2; exact h2
    · simp only [ans] at hj2
      have := h3 (a.size - 1 - j) (by omega) (by omega)
      rwa [hv j (by omega), hv i hi] at this

theorem nearest_smaller_left_spec (sw : StrictWeak T) (a : Array T) (hn : a.size < 2 ^ 30) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.nearest_smaller_left a
    ⦃⇓ r c => ⌜r.size = a.size ∧ (∀ i < a.size, IsLeft a i r[i]!) ∧ c ≤ t0 + 1 + 6 * a.size⌝⦄ := by
  have hp : ∀ j < a.size, ((fun j => (j : Int)) j).toNat < a.size := by intro j hj; simp only; omega
  have hinj : ∀ i < a.size, ∀ j < a.size, ((fun j => (j : Int)) i).toNat = ((fun j => (j : Int)) j).toNat → i = j := by
    intro i hi j hj e; simp only at e; omega
  mvcgen [cp.nearest_smaller_left]
  case inv1 =>
    exact ⇓⟨xs, w⟩ c => ⌜Res a (fun j => (j : Int)) (-1) w.1 xs.prefix.length ∧ Out a (fun j => (j : Int)) w.2.1 w.2.2 xs.prefix.length ∧
      c + w.2.2.toNat ≤ t0 + 1 + 2 * a.size + 3 * xs.prefix.length⌝
  case vc1.inv =>
    rename_i s0 h0 nI res1 st1 pref cur suff hr b res ss st t s hI
    exact ⟨fun tb c => ⌜Inn a (fun j => (j : Int)) st tb pref.length ∧
        c + tb.toNat ≤ t0 + 2 + 2 * a.size + 3 * pref.length⌝,
      fun tb c => ⌜Inn a (fun j => (j : Int)) st tb pref.length ∧ more a st tb cur = false ∧
        c + tb.toNat ≤ t0 + 3 + 2 * a.size + 3 * pref.length⌝,
      fun tb => tb.toNat⟩
  case vc2.step.isTrue =>
    rename_i s0 h0 nI res1 st1 pref cur suff hr b res ss st t s hI tb s2 hc hcond
    obtain ⟨h1, h2⟩ := hc
    exact ⟨h1, by unfold more; simpa only [Bool.not_eq_true'] using hcond, by omega⟩
  case vc3.step.isFalse =>
    rename_i s0 h0 nI res1 st1 pref cur suff hr b res ss st t s hI tb s2 hc hcond tN
    obtain ⟨h1, h2⟩ := hc
    obtain ⟨hcur, hlt⟩ := range_cursor' hr
    have hm : more a st tb ((fun j => (j : Int)) pref.length) = true := by
      have e : (fun j => (j : Int)) pref.length = cur := by simp only [hcur, nI, size]
      rw [e]; simpa [more] using hcond
    obtain ⟨h3, h4⟩ := inn_pop sw h1 hm
    simp only [tN]
    exact ⟨⟨h3, by omega⟩, by omega⟩
  case vc4.step.pre =>
    rename_i s0 h0 nI res1 st1 pref cur suff hr b res ss st t s hI
    obtain ⟨hR, hO, hcost⟩ := hI
    obtain ⟨hcur, hlt⟩ := range_cursor' hr
    have hI2 := inn_of_out hO
    have hb := inn_nonneg hI2
    simp only [nI, size] at hlt
    simp only [t, ss] at *
    refine ⟨⟨hI2, by omega⟩, ?_⟩
    simp only [fuel]; omega
  case vc5.step.post.success =>
    rename_i s0 h0 nI res1 st1 pref cur suff hr b res ss st t s hI tb resN stN tN s2 hd
    obtain ⟨hR, hO, hcost⟩ := hI
    obtain ⟨hIn, hmore, hc2⟩ := hd
    obtain ⟨hcur, hlt⟩ := range_cursor' hr
    simp only [nI, size] at hcur hlt
    have hb := inn_nonneg hIn
    have e : ((pref.length : Nat) : Int) = cur := by simp only [hcur]
    have := inn_done (d := (-1)) hp hinj (show pref.length < a.size by omega) hIn (by show more a st tb (((pref.length : Nat) : Int)) = false; rw [e]; exact hmore) hR
    try dsimp only at this
    rw [e] at this
    simp only [resN, stN, tN, List.length_append, List.length_singleton]
    exact ⟨this.1, this.2, by omega⟩
  case vc6.pre =>
    rename_i s0 h0 nI res1 st1
    simp only [res1, st1, nI, size, replicate]
    refine ⟨⟨by simp, fun j hj => by simp at hj⟩, ⟨by simp, [], rfl, by simp, trivial, trivial, rfl⟩, by simp; omega⟩
  case vc7.post.success =>
    rename_i s0 h0 nI res1 st1 w resF s hF
    obtain ⟨hR, hO, hcost⟩ := hF
    simp only [range_length, nI, size] at hR hcost
    rw [show ((a.size : Int) - 0).toNat = a.size by omega] at hR hcost
    have hs := hR.1
    refine ⟨hs, left_of_res hR, ?_⟩
    simp only [resF, hs]; omega
  all_goals first | exact ExceptConds.entails_false | simp

theorem nearest_smaller_right_spec (sw : StrictWeak T) (a : Array T) (hn : a.size < 2 ^ 30) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.nearest_smaller_right a
    ⦃⇓ r c => ⌜r.size = a.size ∧ (∀ i < a.size, IsRight a i r[i]!) ∧ c ≤ t0 + 1 + 6 * a.size⌝⦄ := by
  have hp : ∀ j < a.size, ((fun j => (a.size : Int) - 1 - j) j).toNat < a.size := by intro j hj; simp only; omega
  have hinj : ∀ i < a.size, ∀ j < a.size, ((fun j => (a.size : Int) - 1 - j) i).toNat = ((fun j => (a.size : Int) - 1 - j) j).toNat → i = j := by
    intro i hi j hj e; simp only at e; omega
  mvcgen [cp.nearest_smaller_right]
  case inv1 =>
    exact ⇓⟨xs, w⟩ c => ⌜Res a (fun j => (a.size : Int) - 1 - j) (a.size : Int) w.1 xs.prefix.length ∧ Out a (fun j => (a.size : Int) - 1 - j) w.2.1 w.2.2 xs.prefix.length ∧
      c + w.2.2.toNat ≤ t0 + 1 + 2 * a.size + 3 * xs.prefix.length⌝
  case vc1.inv =>
    rename_i s0 h0 nI res1 st1 pref cur suff hr b res ss st t s hI
    exact ⟨fun tb c => ⌜Inn a (fun j => (a.size : Int) - 1 - j) st tb pref.length ∧
        c + tb.toNat ≤ t0 + 2 + 2 * a.size + 3 * pref.length⌝,
      fun tb c => ⌜Inn a (fun j => (a.size : Int) - 1 - j) st tb pref.length ∧ more a st tb cur = false ∧
        c + tb.toNat ≤ t0 + 3 + 2 * a.size + 3 * pref.length⌝,
      fun tb => tb.toNat⟩
  case vc2.step.isTrue =>
    rename_i s0 h0 nI res1 st1 pref cur suff hr b res ss st t s hI tb s2 hc hcond
    obtain ⟨h1, h2⟩ := hc
    exact ⟨h1, by unfold more; simpa only [Bool.not_eq_true'] using hcond, by omega⟩
  case vc3.step.isFalse =>
    rename_i s0 h0 nI res1 st1 pref cur suff hr b res ss st t s hI tb s2 hc hcond tN
    obtain ⟨h1, h2⟩ := hc
    obtain ⟨hcur, hlt⟩ := rangeDown_cursor hr
    have hm : more a st tb ((fun j => (a.size : Int) - 1 - j) pref.length) = true := by
      have e : (fun j => (a.size : Int) - 1 - j) pref.length = cur := by simp only [hcur, nI, size]
      rw [e]; simpa [more] using hcond
    obtain ⟨h3, h4⟩ := inn_pop sw h1 hm
    simp only [tN]
    exact ⟨⟨h3, by omega⟩, by omega⟩
  case vc4.step.pre =>
    rename_i s0 h0 nI res1 st1 pref cur suff hr b res ss st t s hI
    obtain ⟨hR, hO, hcost⟩ := hI
    obtain ⟨hcur, hlt⟩ := rangeDown_cursor hr
    have hI2 := inn_of_out hO
    have hb := inn_nonneg hI2
    simp only [nI, size] at hlt
    simp only [t, ss] at *
    refine ⟨⟨hI2, by omega⟩, ?_⟩
    simp only [fuel]; omega
  case vc5.step.post.success =>
    rename_i s0 h0 nI res1 st1 pref cur suff hr b res ss st t s hI tb resN stN tN s2 hd
    obtain ⟨hR, hO, hcost⟩ := hI
    obtain ⟨hIn, hmore, hc2⟩ := hd
    obtain ⟨hcur, hlt⟩ := rangeDown_cursor hr
    simp only [nI, size] at hcur hlt
    have hb := inn_nonneg hIn
    have e : (a.size : Int) - 1 - (pref.length : Int) = cur := by simp only [hcur]
    have := inn_done (d := (a.size : Int)) hp hinj (show pref.length < a.size by omega) hIn (by show more a st tb ((a.size : Int) - 1 - (pref.length : Int)) = false; rw [e]; exact hmore) hR
    try dsimp only at this
    rw [e] at this
    simp only [resN, stN, tN, List.length_append, List.length_singleton]
    exact ⟨this.1, this.2, by omega⟩
  case vc6.pre =>
    rename_i s0 h0 nI res1 st1
    simp only [res1, st1, nI, size, replicate]
    refine ⟨⟨by simp, fun j hj => by simp at hj⟩, ⟨by simp, [], rfl, by simp, trivial, trivial, rfl⟩, by simp; omega⟩
  case vc7.post.success =>
    rename_i s0 h0 nI res1 st1 w resF s hF
    obtain ⟨hR, hO, hcost⟩ := hF
    simp only [rangeDown, List.length_map, List.length_range, nI, size] at hR hcost
    rw [show ((a.size : Int) - 1 - 0 + 1).toNat = a.size by omega] at hR hcost
    have hs := hR.1
    refine ⟨hs, right_of_res hR, ?_⟩
    simp only [resF, hs]; omega
  all_goals first | exact ExceptConds.entails_false | simp

/-- A rectangle of height `v` over the bars `lo .. hi - 1`. -/
def Fits (h : Array Int) (lo hi : Nat) (v : Int) : Prop :=
  lo ≤ hi ∧ hi ≤ h.size ∧ 0 ≤ v ∧ ∀ j, lo ≤ j → j < hi → v ≤ h[j]!

/-- `r` is the largest area of a rectangle in the histogram `h`. -/
def IsLargest (h : Array Int) (r : Int) : Prop :=
  (∃ lo hi v, Fits h lo hi v ∧ r = v * ((hi : Int) - lo)) ∧ ∀ lo hi v, Fits h lo hi v → v * ((hi : Int) - lo) ≤ r

theorem exists_min (h : Array Int) (lo hi : Nat) (hlt : lo < hi) :
    ∃ i, lo ≤ i ∧ i < hi ∧ ∀ j, lo ≤ j → j < hi → h[i]! ≤ h[j]! := by
  induction hi with
  | zero => omega
  | succ k ih =>
    by_cases e : lo = k
    · exact ⟨lo, by omega, by omega, fun j h1 h2 => by rw [show j = lo by omega]⟩
    · obtain ⟨i, h1, h2, h3⟩ := ih (by omega)
      by_cases hk : h[i]! ≤ h[k]!
      · refine ⟨i, h1, by omega, fun j a b => ?_⟩
        by_cases hj : j = k
        · subst hj; exact hk
        · exact h3 j a (by omega)
      · refine ⟨k, by omega, by omega, fun j a b => ?_⟩
        by_cases hj : j = k
        · subst hj; exact le_refl _
        · have := h3 j a (by omega); omega

theorem strictWeak_int : StrictWeak Int :=
  ⟨fun a => by omega, fun a b c _ _ => by omega, fun a b c _ _ _ _ => by omega⟩

/-- The area of the widest rectangle of height `h[i]` around bar `i`. -/
def area (h l r : Array Int) (i : Nat) : Int := h[i]! * (r[i]! - l[i]! - 1)

theorem area_fits {h l r : Array Int} {i : Nat} (hi : i < h.size) (h0 : 0 ≤ h[i]!) (hl : IsLeft h i l[i]!)
    (hr : IsRight h i r[i]!) : ∃ lo hi v, Fits h lo hi v ∧ area h l r i = v * ((hi : Int) - lo) := by
  obtain ⟨l1, l2, -, l4⟩ := hl
  obtain ⟨r1, r2, -, r4⟩ := hr
  refine ⟨(l[i]! + 1).toNat, r[i]!.toNat, h[i]!, ⟨by omega, by omega, h0, fun j a b => ?_⟩, ?_⟩
  · rcases Nat.lt_trichotomy j i with e | e | e
    · have := l4 j (by omega) e; omega
    · subst e; exact le_refl _
    · have := r4 j e (by omega); omega
  · unfold area
    rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]
    congr 1; omega

theorem fits_le {h l r : Array Int} (hl : ∀ i < h.size, IsLeft h i l[i]!) (hr : ∀ i < h.size, IsRight h i r[i]!)
    {b : Int} (hb0 : 0 ≤ b) (hb : ∀ i < h.size, area h l r i ≤ b) {lo hi : Nat} {v : Int} (hf : Fits h lo hi v) :
    v * ((hi : Int) - lo) ≤ b := by
  obtain ⟨f1, f2, f3, f4⟩ := hf
  by_cases e : lo = hi
  · subst e; simpa using hb0
  · obtain ⟨i, i1, i2, i3⟩ := exists_min h lo hi (by omega)
    have his : i < h.size := by omega
    obtain ⟨l1, l2, l3, -⟩ := hl i his
    obtain ⟨r1, r2, r3, -⟩ := hr i his
    have hlo : l[i]! < lo := by
      by_contra hc
      have a := l3 (by omega)
      have b := i3 l[i]!.toNat (by omega) (by omega)
      omega
    have hhi : (hi : Int) ≤ r[i]! := by
      by_contra hc
      have a := r3 (by omega)
      have b := i3 r[i]!.toNat (by omega) (by omega)
      omega
    have hv := f4 i i1 i2
    have hw : (hi : Int) - lo ≤ r[i]! - l[i]! - 1 := by omega
    have := hb i his
    unfold area at this
    calc v * ((hi : Int) - lo) ≤ h[i]! * ((hi : Int) - lo) := Int.mul_le_mul_of_nonneg_right hv (by omega)
      _ ≤ h[i]! * (r[i]! - l[i]! - 1) := Int.mul_le_mul_of_nonneg_left hw (by omega)
      _ ≤ b := this

theorem largest_rectangle_spec (h : Array Int) (hn : h.size < 2 ^ 30) (h0 : ∀ i < h.size, 0 ≤ h[i]!) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.largest_rectangle h
    ⦃⇓ r c => ⌜IsLargest h r ∧ c ≤ t0 + 3 + 13 * h.size⌝⦄ := by
  have hL := nearest_smaller_left_spec strictWeak_int h hn
  have hR := nearest_smaller_right_spec strictWeak_int h hn
  mvcgen [cp.largest_rectangle, hL, hR]
  case inv1 =>
    rename_i s0 e0 nI l c1 hl r c2 hr
    exact ⇓⟨xs, b⟩ c => ⌜0 ≤ b ∧ (∀ i < xs.prefix.length, area h l r i ≤ b) ∧
      (b = 0 ∨ ∃ i < xs.prefix.length, i < h.size ∧ b = area h l r i) ∧ c = c2 + xs.prefix.length⌝
  case vc1.step.isTrue =>
    rename_i s0 e0 nI l c1 hl r c2 hr pref cur suff hrg b s hI ar hc
    obtain ⟨hcur, hlt⟩ := range_cursor' hrg
    simp only [nI, size, Int.toNat_natCast] at hlt
    obtain ⟨h1, h2, h3, h4⟩ := hI
    dsimp only at h1 h2 h3 h4
    have har : ar = area h l r pref.length := by simp only [ar, hcur, get_eq, Int.toNat_natCast]; rfl
    simp only [gt_iff_lt, decide_eq_true_eq, har] at hc
    simp only [List.length_append, List.length_singleton]
    refine ⟨?_, ?_, ?_, by omega⟩
    · rw [har]; omega
    · intro i hi
      rw [har]
      by_cases e : i = pref.length
      · subst e; exact le_refl _
      · have := h2 i (by omega); omega
    · exact Or.inr ⟨pref.length, by omega, hlt, har⟩
  case vc2.step.isFalse =>
    rename_i s0 e0 nI l c1 hl r c2 hr pref cur suff hrg b s hI ar hc
    obtain ⟨hcur, hlt⟩ := range_cursor' hrg
    simp only [nI, size, Int.toNat_natCast] at hlt
    obtain ⟨h1, h2, h3, h4⟩ := hI
    dsimp only at h1 h2 h3 h4
    have har : ar = area h l r pref.length := by simp only [ar, hcur, get_eq, Int.toNat_natCast]; rfl
    simp only [gt_iff_lt, decide_eq_true_eq, har] at hc
    simp only [List.length_append, List.length_singleton]
    refine ⟨?_, ?_, ?_, by omega⟩
    · exact h1
    · intro i hi
      by_cases e : i = pref.length
      · subst e; omega
      · exact h2 i (by omega)
    · rcases h3 with e | ⟨i, a, a', b⟩
      · exact Or.inl e
      · exact Or.inr ⟨i, by omega, a', b⟩
  case vc3.post.success.post.success.pre =>
    exact ⟨le_refl _, fun i hi => by simp at hi, Or.inl rfl, by simp⟩
  case vc4.post.success.post.success.post.success =>
    rename_i s0 e0 nI l c1 hl r c2 hr b s hF
    obtain ⟨f1, f2, f3, f4⟩ := hF
    obtain ⟨-, l1, l2⟩ := hl
    obtain ⟨-, r1, r2⟩ := hr
    simp only [range_length, nI, size, sub_zero, Int.toNat_natCast] at f2 f4
    refine ⟨⟨?_, fun lo hi v hf => fits_le l1 r1 f1 f2 hf⟩, by omega⟩
    rcases f3 with e | ⟨i, -, i2, e⟩
    · exact ⟨0, 0, 0, ⟨le_refl _, Nat.zero_le _, le_refl _, fun j a b => by omega⟩, by rw [e]; simp⟩
    · obtain ⟨lo, hi, v, a, b⟩ := area_fits i2 (h0 i i2) (l1 i i2) (r1 i i2)
      exact ⟨lo, hi, v, a, by rw [e, b]⟩
  all_goals first | exact ExceptConds.entails_false | simp

end Spec

end Proofs.Cpp.NearestSmaller
