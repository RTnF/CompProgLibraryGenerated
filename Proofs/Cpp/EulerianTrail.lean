import Proofs.Cpp.Gen.EulerianTrail
import Proofs.Math.EulerMath
import Proofs.Cpp.Lib.Basic

/-! # `eulerian_trail_directed` / `eulerian_trail_undirected` (library/graph/eulerian_trail.hpp)

The result is a trail (`IsTrail`) or two empty vectors, and then no trail exists (`Ans`). `LI` connects the arrays of
the main loop of `eulerian_walk` with `Proofs.EulerMath.Inv`. -/

open Std.Do Proofs.Cpp Proofs.Cpp.Gen Proofs.EulerMath
open scoped BigOperators

namespace Proofs.Cpp.EulerianTrail

/-- The vertex at position `i` of an endpoint array. -/
def at_ (a : Array Int) (i : Nat) : Nat := (a[i]!).toNat

def ints (l : List Nat) : Array Int := (l.map (fun x : Nat => (x : Int))).toArray

/-- The result `r` is a trail, or it is empty and there is no trail. -/
def Ans (Arc : Nat → Nat → Nat → Prop) (n m : Nat) (r : Array Int × Array Int) : Prop :=
  (∃ vs es, IsTrail Arc n m vs es ∧ r = (ints vs, ints es)) ∨
    (r.1.size = 0 ∧ r.2.size = 0 ∧ ¬ ∃ vs es, IsTrail Arc n m vs es)

/-- `x` is the last arc before `m` that leaves `v`, negative when there is none. -/
def LastOk (fr : Nat → Nat) (m v : Nat) (x : Int) : Prop :=
  x < m ∧ (∀ j < m, fr j = v → (j : Int) ≤ x) ∧ (0 ≤ x → ∃ j < m, x = (j : Int) ∧ fr j = v)

def Bld (fr : Nat → Nat) (n A m : Nat) (it nxt : Array Int) : Prop :=
  it.size = n ∧ nxt.size = A ∧ (∀ v < n, LastOk fr m v it[v]!) ∧ ∀ j < m, LastOk fr j (fr j) nxt[j]!

theorem bld_step {from_ it nxt : Array Int} {n A m : Nat} (h : Bld (at_ from_) n A m it nxt) (hm : m < A)
    (hf : 0 ≤ from_[m]! ∧ from_[m]! < n) :
    Bld (at_ from_) n A (m + 1) (set it (get from_ m) m) (set nxt m (get it (get from_ m))) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have ef : (get from_ m).toNat = at_ from_ m := by simp [get, at_]
  have hfn : at_ from_ m < n := by unfold at_; omega
  refine ⟨by simp [h1], by simp [h2], fun v hv => ?_, fun j hj => ?_⟩
  · rw [getElemBang_set _ _ _ _ (by rw [ef, h1]; exact hfn), ef]
    obtain ⟨a1, a2, a3⟩ := h3 v hv
    by_cases e : v = at_ from_ m
    · rw [if_pos e]
      exact ⟨by omega, fun j hj _ => by omega, fun _ => ⟨m, by omega, rfl, e.symm⟩⟩
    · rw [if_neg e]
      refine ⟨by omega, fun j hj hj2 => a2 j ?_ hj2, fun h0 => ?_⟩
      · have : j ≠ m := fun c => e (by rw [← hj2, c])
        omega
      · obtain ⟨j, b1, b2⟩ := a3 h0
        exact ⟨j, by omega, b2⟩
  · rw [getElemBang_set _ _ _ _ (by simp; omega)]
    by_cases e : j = m
    · subst e
      rw [if_pos (by simp), get_eq, ef]
      exact h3 _ hfn
    · rw [if_neg (by simp; omega)]
      exact h4 j (by omega)

section Walk

variable {k A : Nat} {fr tr : Nat → Nat} {Bal : (Nat → Prop) → Nat → Nat → Prop} {n s : Nat}

def LI (k A : Nat) (fr tr : Nat → Nat) (Bal : (Nat → Prop) → Nat → Nat → Prop) (n s : Nat)
    (it used sv se vs es : Array Int) : Prop :=
  it.size = n ∧ used.size = A ∧ ∃ F O, Inv k A fr tr Bal n s (fun e => used[e]! ≠ 0) (fun v => it[v]!) F O ∧
    sv = (F.map (fun p => (p.1 : Int))).toArray ∧ se = (F.map Prod.snd).toArray ∧
    vs = (O.reverse.map (fun p => (p.1 : Int))).toArray ∧ es = (O.reverse.map Prod.snd).toArray

/-- The arcs that are still listed. -/
def rem (A : Nat) (fr : Nat → Nat) (it : Array Int) : Nat :=
  (List.range A).countP (fun i : Nat => decide ((i : Int) ≤ it[fr i]!))

theorem rem_le (it : Array Int) : rem A fr it ≤ A := by
  unfold rem; exact le_trans List.countP_le_length (by simp)

theorem countP_lt {α : Type} (p q : α → Bool) (l : List α) (h : ∀ x ∈ l, p x → q x) (x : α) (hx : x ∈ l)
    (hq : q x) (hp : ¬p x) : l.countP p < l.countP q := by
  induction l with
  | nil => simp at hx
  | cons y l ih =>
    simp only [List.countP_cons]
    have hm := List.countP_mono_left (l := l) (p := p) (q := q) (fun z hz => h z (List.mem_cons_of_mem _ hz))
    rcases List.mem_cons.mp hx with e | e
    · subst e
      have : p x = false := by simpa using hp
      rw [this, hq]; simp only [Bool.false_eq_true, ite_false, ite_true]; omega
    · have ih' := ih (fun z hz => h z (List.mem_cons_of_mem _ hz)) e
      by_cases hpy : p y = true
      · simp [hpy, h y (by simp) hpy]; omega
      · simp only [Bool.not_eq_true] at hpy
        rw [hpy]; simp only [Bool.false_eq_true, ite_false]; omega

theorem rem_set {it : Array Int} {i : Nat} {v x : Int} (hi : i < A) (hv : v.toNat = fr i) (hs : fr i < it.size)
    (hit : it[fr i]! = i) (hx : x < i) : rem A fr (set it v x) < rem A fr it := by
  unfold rem
  refine countP_lt _ _ _ (fun j _ h => ?_) i (List.mem_range.2 hi) (by simp [hit]) ?_
  · simp only [decide_eq_true_eq] at h ⊢
    rw [getElemBang_set _ _ _ _ (by rw [hv]; exact hs), hv] at h
    by_cases e : fr j = fr i
    · rw [if_pos e] at h; rw [e, hit]; omega
    · rw [if_neg e] at h; exact h
  · simp only [decide_eq_true_eq]
    rw [getElemBang_set _ _ _ _ (by rw [hv]; exact hs), hv, if_pos rfl]
    omega

theorem back_map {α : Type} [Inhabited α] {β : Type} (f : β → α) (F : List β) (x : β) :
    back ((F ++ [x]).map f).toArray = f x := by
  simp [back]

theorem li_nil {it used sv se vs es : Array Int} (h : LI k A fr tr Bal n s it used sv se vs es)
    (he : sv.size = 0) : ∃ O, Inv k A fr tr Bal n s (fun e => used[e]! ≠ 0) (fun v => it[v]!) [] O ∧
    vs = (O.reverse.map (fun p => (p.1 : Int))).toArray ∧ es = (O.reverse.map Prod.snd).toArray := by
  obtain ⟨-, -, F, O, hI, h1, -, h3, h4⟩ := h
  have : F = [] := by rw [h1] at he; simpa using he
  subst this
  exact ⟨O, hI, h3, h4⟩

theorem li_step (hB : BalSys k A fr tr Bal) (hk : 0 < k) (hkA : k ∣ A) (htr : ∀ i < A, tr i < n)
    {nxt it used sv se vs es to_ : Array Int} (hnx : ∀ j < A, LastOk fr j (fr j) nxt[j]!)
    (hto : ∀ i < A, to_[i]! = (tr i : Int))
    (h : LI k A fr tr Bal n s it used sv se vs es) (hne : sv.size ≠ 0) {kI : Int} (hkI : kI = k) {v i q : Int}
    (hv : v = back sv) (hi : i = get it v) (hq : q = div i kI) :
    (0 ≤ i → get used q ≠ 0 → LI k A fr tr Bal n s (set it v (get nxt i)) used sv se vs es) ∧
    (0 ≤ i → get used q = 0 → LI k A fr tr Bal n s (set it v (get nxt i)) (set used q 1) (sv.push (get to_ i))
      (se.push q) vs es) ∧
    (0 ≤ i → rem A fr (set it v (get nxt i)) < rem A fr it) ∧
    (¬ 0 ≤ i → LI k A fr tr Bal n s it used sv.pop se.pop (vs.push v) (es.push (back se))) := by
  obtain ⟨hs1, hs2, F, O, hI, h1, h2, h3, h4⟩ := h
  rcases List.eq_nil_or_concat F with rfl | ⟨F, x, rfl⟩
  · rw [h1] at hne; simp at hne
  simp only [List.concat_eq_append] at *
  have hvx : v = x.1 := by rw [hv, h1, back_map]
  have hbx : back se = x.2 := by rw [h2, back_map]
  have hxn : x.1 < n := hI.ver x (by simp)
  have hix : i = it[x.1]! := by rw [hi, get_eq, hvx]; simp
  have hset : ∀ y : Int, (fun w => (set it v y)[w]!) = fun w => if w = x.1 then y else it[w]! := by
    intro y; funext w
    rw [getElemBang_set _ _ _ _ (by rw [hvx, hs1]; simpa using hxn), hvx]; simp
  have hnok : NxtOk A fr (fun i => nxt[i]!) := by
    intro j hj
    obtain ⟨a1, a2, a3⟩ := hnx j hj
    exact ⟨a1, a2, fun h => by obtain ⟨j', b1, b2⟩ := a3 h; exact ⟨j', by omega, b2⟩⟩
  have harc : 0 ≤ i → ∃ a < A, i = (a : Int) ∧ fr a = x.1 := by
    intro h0
    obtain ⟨a, a1, a2, a3⟩ := hI.ita x.1 hxn (by rw [← hix]; exact h0)
    exact ⟨a, a1, by rw [hix]; exact a2, a3⟩
  refine ⟨fun h0 hu => ?_, fun h0 hu => ?_, fun h0 => ?_, fun h0 => ?_⟩
  · obtain ⟨a, a1, rfl, a3⟩ := harc h0
    have hqa : q = ((a / k : Nat) : Int) := by rw [hq, hkI]; rfl
    have hqn : q.toNat = a / k := by rw [hqa]; exact Int.toNat_natCast _
    refine ⟨by simp [hs1], hs2, F ++ [x], O, ?_, h1, h2, h3, h4⟩
    rw [hset]
    have := inv_skip hI a1 (by rw [a3]; exact hix.symm) hnok (by rw [get_eq, hqn] at hu; simpa using hu)
    rw [a3] at this
    simpa [get] using this
  · obtain ⟨a, a1, rfl, a3⟩ := harc h0
    have hqa : q = ((a / k : Nat) : Int) := by rw [hq, hkI]; rfl
    have hqn : q.toNat = a / k := by rw [hqa]; exact Int.toNat_natCast _
    have hm : a / k < used.size := by rw [hs2]; exact lt_of_le_of_lt (Nat.div_le_self _ _) a1
    refine ⟨by simp [hs1], by simp [hs2], F ++ [x] ++ [(tr a, ((a / k : Nat) : Int))], O, ?_, ?_, ?_, h3, h4⟩
    · rw [hset]
      have := inv_push hB hk hkA htr hI (x := x) (by simp) a1 a3.symm (by rw [a3]; exact hix.symm) hnok
        (by rw [get_eq, hqn] at hu; simpa using hu)
      rw [a3] at this
      have e : (fun e => (set used q 1)[e]! ≠ 0) = fun e => used[e]! ≠ 0 ∨ e = a / k := by
        funext e
        rw [getElemBang_set _ _ _ _ (by rw [hqn]; exact hm), hqn]
        by_cases c : e = a / k <;> simp [c]
      rw [e]
      simpa [get] using this
    · rw [h1, get_eq, Int.toNat_natCast, hto a a1]; simp
    · rw [h2, hqa]; simp
  · obtain ⟨a, a1, rfl, a3⟩ := harc h0
    refine rem_set a1 (by rw [hvx, a3]; simp) (by rw [a3, hs1]; exact hxn) (by rw [a3]; exact hix.symm) ?_
    rw [get_eq]; simpa using (hnx a a1).1
  · refine ⟨hs1, hs2, F, x :: O, inv_pop hB hI (by rw [← hix]; omega), by rw [h1]; simp, by rw [h2]; simp, ?_, ?_⟩
    · rw [h3, hvx]; simp
    · rw [h4, hbx]; simp

/-- The result computed after the main loop. -/
def fin (vs es : Array Int) (m : Int) : Array Int × Array Int :=
  if size es.pop < m then (([] : List Int).toArray.reverse, ([] : List Int).toArray.reverse)
  else (vs.reverse, es.pop.reverse)

theorem li_fin (hk : 0 < k) (hkA : k ∣ A) {it used sv se vs es : Array Int}
    (h : LI k A fr tr Bal n s it used sv se vs es) (he : sv.size = 0)
    (hr : ∀ vs es, IsTrail (ArcOf k A fr tr) n (A / k) vs es → ∀ i < A, Rch A fr tr s (fr i)) :
    Ans (ArcOf k A fr tr) n (A / k) (fin vs es ((A / k : Nat) : Int)) ∧ vs.size ≤ A + 1 ∧ es.pop.size ≤ A := by
  obtain ⟨O, hI, hvs, hes⟩ := li_nil h he
  obtain ⟨O', rfl, hle, htr, hall⟩ := inv_final hI
  have hep : es.pop = (O'.reverse.map Prod.snd).toArray := by rw [hes]; simp
  have hle2 : A / k ≤ A := Nat.div_le_self _ _
  refine ⟨?_, by rw [hvs]; simp; omega, by rw [hep]; simp; omega⟩
  unfold fin
  by_cases hlt : size es.pop < ((A / k : Nat) : Int)
  · rw [if_pos hlt]
    refine Or.inr ⟨by simp, by simp, ?_⟩
    rintro ⟨vs', es', ht⟩
    have := hall (final_all hk hkA hI (hr _ _ ht))
    rw [hep] at hlt
    simp [size] at hlt
    omega
  · rw [if_neg hlt]
    rw [hep] at hlt
    simp only [size, List.size_toArray, List.length_map, List.length_reverse] at hlt
    obtain ⟨h1, h2⟩ := htr (by omega)
    refine Or.inl ⟨_, _, h1, ?_⟩
    rw [hvs, hep]
    simp only [ints, List.map_map, Prod.mk.injEq]
    constructor
    · simp
    · simp only [List.reverse_toArray, List.map_reverse, List.reverse_reverse]
      congr 1
      refine List.map_congr_left (fun p hp => ?_)
      have := h2 p hp
      simp only [Function.comp]
      omega

end Walk

theorem eulerian_walk_spec (n : Nat) (from_ to_ : Array Int) (k : Nat) (hk : 0 < k) (kI : Int) (hkI : kI = k)
    (hkA : k ∣ from_.size) (hsz : to_.size = from_.size) (hA : from_.size < 2 ^ 32)
    (hf : ∀ i < from_.size, 0 ≤ from_[i]! ∧ from_[i]! < n) (ht : ∀ i < from_.size, 0 ≤ to_[i]! ∧ to_[i]! < n)
    (s : Int) (hs0 : 0 ≤ s) (hs : s < n) (Bal : (Nat → Prop) → Nat → Nat → Prop)
    (hB : BalSys k from_.size (at_ from_) (at_ to_) Bal) (hb : ∃ t, Bal (fun _ => False) s.toNat t)
    (hr : ∀ vs es, IsTrail (ArcOf k from_.size (at_ from_) (at_ to_)) n (from_.size / k) vs es →
      ∀ i < from_.size, Rch from_.size (at_ from_) (at_ to_) s.toNat (at_ from_ i)) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.eulerian_walk n from_ to_ kI s
    ⦃⇓ r c => ⌜Ans (ArcOf k from_.size (at_ from_) (at_ to_)) n (from_.size / k) r ∧
      c ≤ t0 + n + 11 * from_.size + 8⌝⦄ := by
  have a_len : (size from_ - 0).toNat = from_.size := by simp [size]
  have htr' : ∀ i < from_.size, at_ to_ i < n := fun i hi => by have := ht i hi; unfold at_; omega
  have hto : ∀ i < from_.size, to_[i]! = (at_ to_ i : Int) := fun i hi => by have := ht i hi; unfold at_; omega
  mvcgen [cp.eulerian_walk]
  case inv1 =>
    exact ⇓⟨xs, q⟩ c => ⌜Bld (at_ from_) n from_.size xs.prefix.length q.1 q.2 ∧
      c = t0 + 1 + n + from_.size + xs.prefix.length⌝
  case vc3.inv =>
    exact ⟨fun q c => ⌜LI k from_.size (at_ from_) (at_ to_) Bal n s.toNat q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1
          q.2.2.2.2.2 ∧ c + 6 * rem from_.size (at_ from_) q.1 + 3 * q.2.2.1.size ≤ t0 + n + 9 * from_.size + 6⌝,
      fun q c => ⌜LI k from_.size (at_ from_) (at_ to_) Bal n s.toNat q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1
          q.2.2.2.2.2 ∧ q.2.2.1.size = 0 ∧ c ≤ t0 + n + 9 * from_.size + 7⌝,
      fun q => 2 * rem from_.size (at_ from_) q.1 + q.2.2.1.size⟩
  case vc1.step =>
    rename_i s0 h0 a t1 it0 nxt0 pref cur suff hr b it1 nxt1 s1 hI nxt2 it2
    obtain ⟨hI, hc⟩ := hI
    dsimp only at hI hc
    have hcur : cur = pref.length := by simpa using range_cursor hr
    have hl := congrArg List.length hr
    simp only [range_length, List.length_append, List.length_cons, a, size] at hl
    have hlt : pref.length < from_.size := by omega
    simp only [nxt2, it2, hcur, List.length_append, List.length_singleton]
    exact ⟨bld_step hI hlt (hf _ hlt), by omega⟩
  case vc2.pre =>
    rename_i s0 h0 a t1 it0 nxt0
    simp only [it0, nxt0, a, t1, size, replicate, Int.toNat_natCast, List.length_nil]
    refine ⟨⟨by simp, by simp, fun v hv => ?_, fun j hj => by omega⟩, by omega⟩
    rw [getElem!_pos _ v (by simpa using hv), Array.getElem_replicate]
    exact ⟨by omega, fun j hj => by omega, fun h => by omega⟩
  case vc4.step.isTrue =>
    rename_i r it1 nxt1 s1 hbld used0 sv0a se0a vs0 es0 sv0 se0 b itx p3 usedx p2 svx p1 sex p0 vsx esx s2 hc hne
    obtain ⟨hL, hcost⟩ := hc
    exact ⟨hL, by simpa using hne, by omega⟩
  case vc5.step.isFalse.isTrue.isTrue =>
    rename_i r it1 nxt1 s1 hbld used0 sv0a se0a vs0 es0 sv0 se0 b itx p3 usedx p2 svx p1 sex p0 vsx esx s2 hc hne v i hge it2 hu used2 sv2 se2
    have hbld' : Bld (at_ from_) n from_.size (range 0 (size from_)).length r.1 r.2 ∧
        s1 = t0 + 1 + n + from_.size + (range 0 (size from_)).length := hbld
    rw [range_length, a_len] at hbld'
    obtain ⟨⟨hb1, hb2, hb3, hb4⟩, hcost0⟩ := hbld'
    obtain ⟨hL, hcost⟩ := hc
    have hne : svx.size ≠ 0 := by simpa using hne
    have hst := li_step hB hk hkA htr' hb4 hto hL hne hkI (v := v) (i := i) rfl rfl rfl
    have hge : 0 ≤ i := by simpa using hge
    have h1 := hst.2.1 hge (by simpa using hu)
    have h2 : rem from_.size (at_ from_) it2 < rem from_.size (at_ from_) itx := hst.2.2.1 hge
    simp only [sv2, Array.size_push]
    refine ⟨⟨h1, ?_⟩, ?_⟩
    · change _ + 6 * rem from_.size (at_ from_) it2 + 3 * (svx.size + 1) ≤ _
      change _ + 6 * rem from_.size (at_ from_) itx + 3 * svx.size ≤ _ at hcost
      omega
    · change 2 * rem from_.size (at_ from_) it2 + (svx.size + 1) < 2 * rem from_.size (at_ from_) itx + svx.size
      omega
  case vc6.step.isFalse.isTrue.isFalse =>
    rename_i r it1 nxt1 s1 hbld used0 sv0a se0a vs0 es0 sv0 se0 b itx p3 usedx p2 svx p1 sex p0 vsx esx s2 hc hne v i hge it2 hu
    have hbld' : Bld (at_ from_) n from_.size (range 0 (size from_)).length r.1 r.2 ∧
        s1 = t0 + 1 + n + from_.size + (range 0 (size from_)).length := hbld
    rw [range_length, a_len] at hbld'
    obtain ⟨⟨hb1, hb2, hb3, hb4⟩, hcost0⟩ := hbld'
    obtain ⟨hL, hcost⟩ := hc
    have hne : svx.size ≠ 0 := by simpa using hne
    have hst := li_step hB hk hkA htr' hb4 hto hL hne hkI (v := v) (i := i) rfl rfl rfl
    have hge : 0 ≤ i := by simpa using hge
    have h1 := hst.1 hge (by simpa using hu)
    have h2 : rem from_.size (at_ from_) it2 < rem from_.size (at_ from_) itx := hst.2.2.1 hge
    refine ⟨⟨h1, ?_⟩, ?_⟩
    · change _ + 6 * rem from_.size (at_ from_) it2 + 3 * svx.size ≤ _
      change _ + 6 * rem from_.size (at_ from_) itx + 3 * svx.size ≤ _ at hcost
      omega
    · change 2 * rem from_.size (at_ from_) it2 + svx.size < 2 * rem from_.size (at_ from_) itx + svx.size
      omega
  case vc7.step.isFalse.isFalse =>
    rename_i r it1 nxt1 s1 hbld used0 sv0a se0a vs0 es0 sv0 se0 b itx p3 usedx p2 svx p1 sex p0 vsx esx s2 hc hne v i hge vs2 es2 sv2 se2
    have hbld' : Bld (at_ from_) n from_.size (range 0 (size from_)).length r.1 r.2 ∧
        s1 = t0 + 1 + n + from_.size + (range 0 (size from_)).length := hbld
    rw [range_length, a_len] at hbld'
    obtain ⟨⟨hb1, hb2, hb3, hb4⟩, hcost0⟩ := hbld'
    obtain ⟨hL, hcost⟩ := hc
    have hne : svx.size ≠ 0 := by simpa using hne
    have hst := li_step hB hk hkA htr' hb4 hto hL hne hkI (v := v) (i := i) rfl rfl rfl
    have hge : ¬ 0 ≤ i := by simpa using hge
    have h1 := hst.2.2.2 hge
    have h2 : sv2.size + 1 = svx.size := by simp only [sv2, Array.size_pop]; omega
    refine ⟨⟨h1, ?_⟩, ?_⟩
    · change _ + 6 * rem from_.size (at_ from_) itx + 3 * sv2.size ≤ _
      change _ + 6 * rem from_.size (at_ from_) itx + 3 * svx.size ≤ _ at hcost
      omega
    · change 2 * rem from_.size (at_ from_) itx + sv2.size < 2 * rem from_.size (at_ from_) itx + svx.size
      omega
  case vc8.post.success.pre =>
    rename_i s0 h0 a t1 it0 nxt0 r it1 nxt1 s1 hbld used0 sv0a se0a vs0 es0 sv0 se0
    have hbld' : Bld (at_ from_) n from_.size (range 0 (size from_)).length r.1 r.2 ∧
        s1 = t0 + 1 + n + from_.size + (range 0 (size from_)).length := hbld
    rw [range_length, a_len] at hbld'
    obtain ⟨⟨hb1, hb2, hb3, hb4⟩, hcost⟩ := hbld'
    obtain ⟨t, hb⟩ := hb
    have hsn : s.toNat < n := by omega
    have hI := inv_init (k := k) (A := from_.size) (fr := at_ from_) (tr := at_ to_) (it := fun v => it1[v]!) hsn
      (fun i hi => (hb3 _ (by have := hf i hi; unfold at_; omega)).2.1 i hi rfl)
      (fun v hv h => (hb3 v hv).2.2 h) hb
    have hU : (fun e : Nat => used0[e]! ≠ 0) = fun _ => False := by
      funext e
      simp only [used0, a, size, replicate, Int.toNat_natCast]
      by_cases c : e < from_.size <;> simp [getElem!_pos, getElem!_neg, c]
    have hrem := rem_le (A := from_.size) (fr := at_ from_) it1
    have hL : LI k from_.size (at_ from_) (at_ to_) Bal n s.toNat it1 used0 sv0 se0 vs0 es0 := by
      refine ⟨hb1, by simp [used0, a, size, replicate], [(s.toNat, -1)], [], by rw [hU]; exact hI, ?_, ?_, ?_, ?_⟩
      · simp [sv0, sv0a]; omega
      · simp [se0, se0a]
      · simp [vs0]
      · simp [es0]
    have hs1 : sv0.size = 1 := by simp [sv0, sv0a]
    refine ⟨⟨hL, ?_⟩, ?_⟩
    · change _ + 6 * rem from_.size (at_ from_) it1 + 3 * sv0.size ≤ _
      simp only [a, size, Int.toNat_natCast]
      omega
    · change 2 * rem from_.size (at_ from_) it1 + sv0.size < fuel
      simp only [fuel]
      omega
  case vc9.post.success.post.success.isTrue =>
    rename_i q p3 p2 p1 p0 vsx esx esp jp hlt vsn esn s2 hd vsr esr
    obtain ⟨hL, hz, hcost⟩ := hd
    have hfin := li_fin hk hkA hL hz hr
    have e : div (size from_) kI = ((from_.size / k : Nat) : Int) := by rw [hkI]; rfl
    have hlt : size q.2.2.2.2.2.pop < div (size from_) kI := by simpa using hlt
    rw [e] at hlt
    refine ⟨?_, ?_⟩
    · have := hfin.1
      unfold fin at this
      rw [if_pos hlt] at this
      exact this
    · simp [vsn, esn]
      omega
  case vc10.post.success.post.success.isFalse =>
    rename_i q p3 p2 p1 p0 vsx esx esp jp hlt s2 hd vsr esr
    obtain ⟨hL, hz, hcost⟩ := hd
    have hfin := li_fin hk hkA hL hz hr
    have e : div (size from_) kI = ((from_.size / k : Nat) : Int) := by rw [hkI]; rfl
    have hlt : ¬ size q.2.2.2.2.2.pop < div (size from_) kI := by simpa using hlt
    rw [e] at hlt
    refine ⟨?_, ?_⟩
    · have := hfin.1
      unfold fin at this
      rw [if_neg hlt] at this
      exact this
    · have h1 : vsx.size ≤ from_.size + 1 := hfin.2.1
      have h2 : esp.size ≤ from_.size := hfin.2.2
      omega
  all_goals simp

theorem isTrail_congr {Arc Arc' : Nat → Nat → Nat → Prop} (h : ∀ e u w, Arc e u w ↔ Arc' e u w) : Arc = Arc' := by
  funext e u w; exact propext (h e u w)

theorem no_trail_zero (Arc : Nat → Nat → Nat → Prop) (m : Nat) : ¬ ∃ vs es, IsTrail Arc 0 m vs es := by
  rintro ⟨vs, es, h1, h2, -⟩
  cases vs with
  | nil => simp at h1
  | cons v vs => have := h2 v (by simp); omega

/-- The directed edge `e` goes from `u` to `w`. -/
def DArc (edges : Array (Int × Int)) (e u w : Nat) : Prop := e < edges.size ∧ edges[e]! = ((u : Int), (w : Int))

/-- The edge `e` joins `u` and `w`. -/
def UArc (edges : Array (Int × Int)) (e u w : Nat) : Prop :=
  e < edges.size ∧ (edges[e]! = ((u : Int), (w : Int)) ∨ edges[e]! = ((w : Int), (u : Int)))

/-- All endpoints are vertices. -/
def Ends (edges : Array (Int × Int)) (n : Nat) : Prop :=
  ∀ i < edges.size, (0 ≤ edges[i]!.1 ∧ edges[i]!.1 < n) ∧ 0 ≤ edges[i]!.2 ∧ edges[i]!.2 < n

/-- `l` holds `f 0 .. f (m - 1)`. -/
def Pre (l : Array Int) (f : Nat → Int) (m : Nat) : Prop := ∀ i < m, l[i]! = f i

theorem pre_set {l : Array Int} {f : Nat → Int} {m : Nat} (h : Pre l f m) (hm : m < l.size) {v : Int} (hv : v = f m) :
    Pre (set l m v) f (m + 1) := by
  intro i hi
  rw [getElemBang_set _ _ _ _ (by simpa using hm), Int.toNat_natCast]
  by_cases e : i = m
  · rw [if_pos e, hv, e]
  · rw [if_neg e]; exact h i (by omega)

theorem triple_pre {α : Type} {x : M α} {t0 : Nat} {P : Prop} {Q : α → Nat → Prop}
    (h : P → ⦃fun c => ⌜c = t0⌝⦄ x ⦃⇓ r c => ⌜Q r c⌝⦄) : ⦃fun c => ⌜c = t0 ∧ P⌝⦄ x ⦃⇓ r c => ⌜Q r c⌝⦄ := by
  apply Triple.iff.mpr
  intro st hst
  simp at hst
  obtain ⟨h1, h2⟩ := hst
  exact Triple.iff.mp (h h2) st (by simp [h1])


theorem add_at {d : Array Int} {u a : Int} (hu : u.toNat < d.size) (x : Nat) :
    (set d u (get d u + a))[x]! = d[x]! + a * dl x u.toNat := by
  rw [getElemBang_set _ _ _ _ hu]
  by_cases e : x = u.toNat
  · rw [if_pos e, get_eq, e, dl_same]; ring
  · rw [if_neg e, dl_ne e]; ring

theorem range_at {b cur : Int} {pref suff : List Int} (h : range 0 b = pref ++ cur :: suff) :
    cur = pref.length ∧ pref.length < b.toNat := by
  have hl := congrArg List.length h
  simp only [range_length, List.length_append, List.length_cons] at hl
  exact ⟨by simpa using range_cursor h, by omega⟩

theorem pre_first {from_ : Array Int} {edges : Array (Int × Int)} {n : Nat} (hE : Ends edges n)
    (h : 0 < edges.size → from_[0]! = edges[0]!.1) (hn : 0 < n) :
    0 ≤ (if decide (size edges > 0) then get from_ 0 else 0) ∧
      (if decide (size edges > 0) then get from_ 0 else 0) < n ∧
      (0 < edges.size → (if decide (size edges > 0) then get from_ 0 else 0) = edges[0]!.1) ∧
      (edges.size = 0 → (if decide (size edges > 0) then get from_ 0 else 0) = 0) := by
  by_cases e : 0 < edges.size
  · have e1 : decide (size edges > 0) = true := by simp [size, e]
    have e2 : get from_ 0 = edges[0]!.1 := by rw [get_eq]; exact h e
    have := hE 0 e
    rw [if_pos e1, e2]
    exact ⟨this.1.1, this.1.2, fun _ => rfl, fun h => by omega⟩
  · have e1 : ¬ decide (size edges > 0) = true := by rw [decide_eq_true_eq]; simp only [size]; omega
    rw [if_neg e1]
    exact ⟨le_refl _, by omega, fun h => absurd h e, fun _ => rfl⟩

/-- The scan for the start vertex: `c` sums `g` over the vertices below `j`, and `s` is a vertex with a positive `g`
or still the first candidate `s0`. -/
def Scan (g : Nat → Int) (n : Nat) (s0 : Int) (j : Nat) (s c : Int) : Prop :=
  c = ∑ x ∈ Finset.range j, g x ∧ ((s = s0 ∧ ∀ x < j, g x ≤ 0) ∨ (0 < g s.toNat ∧ 0 ≤ s ∧ s < n))

theorem scan_hit {g : Nat → Int} {n j : Nat} {s0 s c : Int} (h : Scan g n s0 j s c) (hj : j < n) (hg : 0 < g j)
    {y : Int} (hy : y = g j) : Scan g n s0 (j + 1) j (c + y) :=
  ⟨by rw [Finset.sum_range_succ, h.1, hy], Or.inr ⟨by simpa using hg, by omega, by omega⟩⟩

theorem scan_miss {g : Nat → Int} {n j : Nat} {s0 s c : Int} (h : Scan g n s0 j s c) (hg : g j = 0) :
    Scan g n s0 (j + 1) s c :=
  ⟨by rw [Finset.sum_range_succ, hg, h.1, add_zero], h.2.imp (fun h => ⟨h.1, fun x hx => by
    by_cases e : x = j
    · subst e; omega
    · exact h.2 x (by omega)⟩) id⟩

section Directed

/-- Out-degree minus in-degree. -/
def dd (edges : Array (Int × Int)) (m x : Nat) : Int :=
  ∑ e ∈ Finset.range m, gd (fun i => edges[i]!.1.toNat) (fun i => edges[i]!.2.toNat) e x

/-- The start vertex after the vertices below `j`. -/
def DStart (edges : Array (Int × Int)) (j : Nat) (s : Int) : Prop :=
  0 < dd edges edges.size s.toNat ∨
    ((∀ x < j, dd edges edges.size x ≤ 0) ∧ (0 < edges.size → s = edges[0]!.1) ∧ (edges.size = 0 → s = 0))

theorem dir_walk (edges : Array (Int × Int)) (n : Nat) (hm : edges.size < 2 ^ 30) (hE : Ends edges n)
    (from_ to_ : Array Int) (s : Int) (t0 : Nat) :
    ⦃fun c => ⌜c = t0 ∧ (from_.size = edges.size ∧ to_.size = edges.size ∧ Pre from_ (fun i => edges[i]!.1) edges.size ∧
      Pre to_ (fun i => edges[i]!.2) edges.size ∧ 0 ≤ s ∧ s < n ∧ DStart edges n s ∧
      ∑ x ∈ Finset.range n, max (dd edges edges.size x) 0 ≤ 1)⌝⦄ cp.eulerian_walk n from_ to_ 1 s
    ⦃⇓ r c => ⌜Ans (DArc edges) n edges.size r ∧ c ≤ t0 + n + 11 * edges.size + 8⌝⦄ := by
  apply triple_pre
  rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  have hfr : ∀ i < edges.size, at_ from_ i = edges[i]!.1.toNat := fun i hi => by unfold at_; rw [h3 i hi]
  have htr : ∀ i < edges.size, at_ to_ i = edges[i]!.2.toNat := fun i hi => by unfold at_; rw [h4 i hi]
  have hin : ∀ i < edges.size, at_ from_ i < n ∧ at_ to_ i < n := fun i hi => by
    have := hE i hi; rw [hfr i hi, htr i hi]; omega
  have hd : ∀ x, ∑ e ∈ Finset.range edges.size, gd (at_ from_) (at_ to_) e x = dd edges edges.size x := by
    intro x
    refine Finset.sum_congr rfl (fun e he => ?_)
    have he := Finset.mem_range.1 he
    unfold gd; rw [hfr e he, htr e he]
  have harc : ArcOf 1 edges.size (at_ from_) (at_ to_) = DArc edges := by
    apply isTrail_congr
    intro e u w
    constructor
    · intro h
      obtain ⟨a, b, c⟩ := arc_dir h
      have := hE e a
      rw [hfr e a] at b; rw [htr e a] at c
      exact ⟨a, Prod.ext (by simp only; omega) (by simp only; omega)⟩
    · rintro ⟨a, b⟩
      exact ⟨e, a, Nat.div_one e, by rw [hfr e a, b]; simp, by rw [htr e a, b]; simp⟩
  have hb := dir_bal (m := edges.size) (n := n) (fr := at_ from_) (tr := at_ to_) hin (s := s.toNat) (by omega)
    (by simp only [hd]; exact h8) (by simp only [hd]; exact h7.imp id (fun h => h.1))
  have h := eulerian_walk_spec n from_ to_ 1 (by omega) 1 rfl (by simp) (by omega) (by omega)
    (fun i hi => by rw [h3 i (by omega)]; exact (hE i (by omega)).1)
    (fun i hi => by rw [h4 i (by omega)]; exact (hE i (by omega)).2) s h5 h6
    (BalG (gd (at_ from_) (at_ to_)) edges.size) (by rw [h1]; exact balSys_dir) hb
    (by
      rw [h1, Nat.div_one]
      intro vs es ht
      refine dir_rch ht ?_
      simp only [hd]
      refine h7.imp id (fun h => ⟨h.1, fun hm => ⟨0, hm, ?_⟩⟩)
      rw [hfr 0 hm, ← h.2.1 hm]) t0
  rw [h1, Nat.div_one, harc] at h
  exact h

theorem dir_none' (edges : Array (Int × Int)) (n : Nat) (hE : Ends edges n)
    (hc : ¬ ∑ x ∈ Finset.range n, max (dd edges edges.size x) 0 ≤ 1) : ¬ ∃ vs es, IsTrail (DArc edges) n edges.size vs es := by
  rintro ⟨vs, es, ht⟩
  have harc : ArcOf 1 edges.size (fun i => edges[i]!.1.toNat) (fun i => edges[i]!.2.toNat) = DArc edges := by
    apply isTrail_congr
    intro e u w
    constructor
    · intro h
      obtain ⟨a, b, c⟩ := arc_dir h
      have := hE e a
      exact ⟨a, Prod.ext (by simp only; omega) (by simp only; omega)⟩
    · rintro ⟨a, b⟩
      exact ⟨e, a, Nat.div_one e, by simp [b], by simp [b]⟩
  rw [← harc] at ht
  exact hc (dir_none ht)

/-- The arrays of the first loop after `i` edges. -/
def DDeg (edges : Array (Int × Int)) (n i : Nat) (from_ to_ d : Array Int) : Prop :=
  from_.size = edges.size ∧ to_.size = edges.size ∧ d.size = n ∧ Pre from_ (fun i => edges[i]!.1) i ∧
    Pre to_ (fun i => edges[i]!.2) i ∧ ∀ x < n, d[x]! = dd edges i x

theorem ddeg_step {edges : Array (Int × Int)} {n i : Nat} {from_ to_ d : Array Int} (hE : Ends edges n)
    (h : DDeg edges n i from_ to_ d) (hi : i < edges.size) {f t : Array Int} (hf : f = set from_ i (get edges i).1)
    (ht : t = set to_ i (get edges i).2) {d1 : Array Int} (hd1 : d1 = set d (get f i) (get d (get f i) + 1)) :
    DDeg edges n (i + 1) f t (set d1 (get t i) (get d1 (get t i) - 1)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have he : get edges (i : Int) = edges[i]! := by simp [get]
  have hfp := pre_set h4 (by rw [h1]; exact hi) (v := (get edges i).1) (by rw [he])
  have htp := pre_set h5 (by rw [h2]; exact hi) (v := (get edges i).2) (by rw [he])
  rw [← hf] at hfp
  rw [← ht] at htp
  have hfi : get f i = edges[i]!.1 := by rw [get_eq]; simpa using hfp i (by omega)
  have hti : get t i = edges[i]!.2 := by rw [get_eq]; simpa using htp i (by omega)
  have hin := hE i hi
  have hds : d1.size = n := by rw [hd1]; simp [h3]
  refine ⟨by rw [hf]; simp [h1], by rw [ht]; simp [h2], by simp [hds], hfp, htp, fun x hx => ?_⟩
  rw [sub_eq_add_neg, add_at (by rw [hti, hds]; omega), hd1, add_at (by rw [hfi, h3]; omega), h6 x hx, hfi, hti]
  unfold dd
  rw [Finset.sum_range_succ]
  unfold gd
  ring

theorem eulerian_trail_directed_spec (n : Nat) (edges : Array (Int × Int)) (hn : n < 2 ^ 30)
    (hm : edges.size < 2 ^ 30) (hE : Ends edges n) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.eulerian_trail_directed n edges
    ⦃⇓ r c => ⌜Ans (DArc edges) n edges.size r ∧ c ≤ t0 + 3 * n + 14 * edges.size + 9⌝⦄ := by
  have hw := dir_walk edges n hm hE
  have size_len : (range 0 (size edges)).length = edges.size := by simp [range_length, size]
  have nat_len : (range 0 (n : Int)).length = n := by simp [range_length]
  mvcgen [cp.eulerian_trail_directed, hw]
  case inv1 =>
    exact ⇓⟨xs, q⟩ c => ⌜DDeg edges n xs.prefix.length q.1 q.2.1 q.2.2 ∧
      c = t0 + 1 + 2 * edges.size + n + xs.prefix.length⌝
  case inv2 =>
    rename_i s0 h0 nI m f0 g0 d0 r f p t d st c0 s1 hI
    exact ⇓⟨xs, q⟩ c => ⌜Scan (fun x => max (dd edges edges.size x) 0) n st xs.prefix.length q.1 (q.2 - c0) ∧
      c = t0 + 1 + 2 * edges.size + n + edges.size + xs.prefix.length⌝
  case vc1.step =>
    rename_i s0 h0 nI m f0 g0 d0 pref cur suff hr b f1 p t1' d1 s1 hI f2 t2' d2 d3
    obtain ⟨hI, hc⟩ := hI
    dsimp only at hI hc
    obtain ⟨hcur, hlt⟩ := range_at hr
    have hlt : pref.length < edges.size := by simpa [m, size] using hlt
    subst hcur
    simp only [List.length_append, List.length_singleton]
    exact ⟨ddeg_step hE hI hlt rfl rfl rfl, by omega⟩
  case vc2.pre =>
    rename_i s0 h0 nI m f0 g0 d0
    simp only [f0, g0, d0, m, nI, size, replicate, List.length_nil]
    refine ⟨⟨by simp, by simp, by simp, fun j hj => by omega, fun j hj => by omega, fun x hx => ?_⟩, by omega⟩
    rw [getElem!_pos _ x (by simpa using hx), Array.getElem_replicate]
    simp [dd]
  case vc3.step.isTrue =>
    rename_i s0 h0 nI m f0 g0 d0 r f p t d st c0 s1 hI pref cur suff hr b s c s2 hS hpos c2
    obtain ⟨hI, -⟩ := hI
    simp only [m, size_len] at hI
    obtain ⟨hS, hc⟩ := hS
    dsimp only at hS hc
    obtain ⟨hcur, hlt⟩ := range_at hr
    have hlt : pref.length < n := by simpa [nI] using hlt
    subst hcur
    have hdx : get d (pref.length : Int) = dd edges edges.size pref.length := by
      rw [get_eq, Int.toNat_natCast]; exact hI.2.2.2.2.2 _ hlt
    rw [hdx] at hpos
    have hg : (0 : Int) < max (dd edges edges.size pref.length) 0 := by simp at hpos; omega
    simp only [List.length_append, List.length_singleton]
    refine ⟨?_, by omega⟩
    rw [show c2 - c0 = c - c0 + get d (pref.length : Int) by simp only [c2]; ring]
    exact scan_hit hS hlt hg (by rw [hdx]; omega)
  case vc4.step.isFalse =>
    rename_i s0 h0 nI m f0 g0 d0 r f p t d st c0 s1 hI pref cur suff hr b s c s2 hS hpos
    obtain ⟨hI, -⟩ := hI
    simp only [m, size_len] at hI
    obtain ⟨hS, hc⟩ := hS
    dsimp only at hS hc
    obtain ⟨hcur, hlt⟩ := range_at hr
    have hlt : pref.length < n := by simpa [nI] using hlt
    subst hcur
    have hdx : get d (pref.length : Int) = dd edges edges.size pref.length := by
      rw [get_eq, Int.toNat_natCast]; exact hI.2.2.2.2.2 _ hlt
    rw [hdx] at hpos
    simp only [List.length_append, List.length_singleton]
    refine ⟨scan_miss hS ?_, by omega⟩
    simp at hpos; omega
  case vc5.post.success.pre =>
    rename_i s0 h0 nI m f0 g0 d0 r f p t d st c0 s1 hI
    obtain ⟨hI, hc⟩ := hI
    simp only [m, size_len] at hc
    refine ⟨⟨by simp, Or.inl ⟨rfl, fun x hx => by simp at hx⟩⟩, by simp; omega⟩
  case vc6.post.success.post.success.isTrue =>
    rename_i s0 h0 nI m f0 g0 d0 r f p t d st c0 s1 hI q s c hlim s2 hS
    obtain ⟨hS, hc⟩ := hS
    simp only [nI, nat_len] at hS hc
    refine ⟨Or.inr ⟨rfl, rfl, ?_⟩, by omega⟩
    by_cases hn0 : n = 0
    · subst hn0; exact no_trail_zero _ _
    · refine dir_none' edges n hE (fun hle => ?_)
      have hc0 : c0 = 0 := by simp only [c0, nI]; rw [if_pos (by simp; omega)]
      have h1 : q.2 - c0 = ∑ x ∈ Finset.range n, max (dd edges edges.size x) 0 := hS.1
      have hlim : q.2 > 1 := by simpa using hlim
      rw [hc0] at h1
      omega
  case vc7.post.success.post.success.isFalse.pre =>
    rename_i s0 h0 nI m f0 g0 d0 r f p t d st c0 s1 hI q s c hlim s2 hS
    obtain ⟨hI, -⟩ := hI
    simp only [m, size_len] at hI
    obtain ⟨hS, hc⟩ := hS
    simp only [nI, nat_len] at hS hc
    have hlim : q.2 ≤ 1 := by simpa using hlim
    have hn0 : 0 < n := by
      by_contra hn0
      have hc0 : c0 = 2 := by simp only [c0, nI]; rw [if_neg (by simp; omega)]
      have h1 := hS.1
      have : n = 0 := by omega
      subst this
      simp at h1
      omega
    have hc0 : c0 = 0 := by simp only [c0, nI]; rw [if_pos (by simp; omega)]
    have h1 := hS.1
    rw [hc0, sub_zero] at h1
    have hst := pre_first (from_ := f) hE (fun hm => hI.2.2.2.1 0 hm) hn0
    change 0 ≤ st ∧ st < n ∧ (0 < edges.size → st = _) ∧ (edges.size = 0 → st = 0) at hst
    refine ⟨trivial, hI.1, hI.2.1, hI.2.2.2.1, hI.2.2.2.2.1, ?_⟩
    rw [← h1]
    rcases hS.2 with ⟨a, b⟩ | ⟨a, b, b'⟩
    · have a : s = st := a
      rw [a]
      exact ⟨hst.1, hst.2.1, Or.inr ⟨fun x hx => by have := b x hx; simp only at this; omega, hst.2.2⟩, hlim⟩
    · exact ⟨b, b', Or.inl (by simp only at a; exact (lt_max_iff.1 a).resolve_right (lt_irrefl _)), hlim⟩
  case vc8.post.success.post.success.isFalse.post.success =>
    rename_i s0 h0 nI m f0 g0 d0 r f p t d st c0 s1 hI q s c hlim s2 hS w s3
    obtain ⟨hS, hc⟩ := hS
    simp only [nI, nat_len] at hc
    intro a b
    exact ⟨a, by omega⟩
  all_goals simp

end Directed

section Undirected

/-- The degree. -/
def du (edges : Array (Int × Int)) (m x : Nat) : Int :=
  ∑ e ∈ Finset.range m, (dl x edges[e]!.1.toNat + dl x edges[e]!.2.toNat : Int)

def UStart (edges : Array (Int × Int)) (j : Nat) (s : Int) : Prop :=
  du edges edges.size s.toNat % 2 = 1 ∨
    ((∀ x < j, du edges edges.size x % 2 = 0) ∧ (0 < edges.size → s = edges[0]!.1) ∧ (edges.size = 0 → s = 0))

/-- The first `m` edges are stored in both directions. -/
def Both (edges : Array (Int × Int)) (from_ to_ : Array Int) (m : Nat) : Prop :=
  ∀ e < m, from_[2 * e]! = edges[e]!.1 ∧ to_[2 * e]! = edges[e]!.2 ∧ from_[2 * e + 1]! = edges[e]!.2 ∧
    to_[2 * e + 1]! = edges[e]!.1

theorem arc_both {edges : Array (Int × Int)} {n : Nat} (hE : Ends edges n) {fr tr : Nat → Nat}
    (h : ∀ e < edges.size, fr (2 * e) = edges[e]!.1.toNat ∧ tr (2 * e) = edges[e]!.2.toNat ∧
      fr (2 * e + 1) = edges[e]!.2.toNat ∧ tr (2 * e + 1) = edges[e]!.1.toNat) :
    ArcOf 2 (2 * edges.size) fr tr = UArc edges := by
  apply isTrail_congr
  intro e u w
  constructor
  · rintro ⟨i, hi, rfl, rfl, rfl⟩
    have he : i / 2 < edges.size := by omega
    have h := h _ he
    have := hE _ he
    refine ⟨he, ?_⟩
    rcases Nat.mod_two_eq_zero_or_one i with c | c
    · rw [show 2 * (i / 2) = i by omega] at h
      exact Or.inl (Prod.ext (by simp only; omega) (by simp only; omega))
    · rw [show 2 * (i / 2) + 1 = i by omega] at h
      exact Or.inr (Prod.ext (by simp only; omega) (by simp only; omega))
  · rintro ⟨he, a | a⟩
    · have := h e he
      rw [a] at this
      exact ⟨2 * e, by omega, by omega, by rw [this.1]; simp, by rw [this.2.1]; simp⟩
    · have := h e he
      rw [a] at this
      exact ⟨2 * e + 1, by omega, by omega, by rw [this.2.2.1]; simp, by rw [this.2.2.2]; simp⟩

theorem undir_walk (edges : Array (Int × Int)) (n : Nat) (hm : edges.size < 2 ^ 30) (hE : Ends edges n)
    (from_ to_ : Array Int) (s : Int) (t0 : Nat) :
    ⦃fun c => ⌜c = t0 ∧ (from_.size = 2 * edges.size ∧ to_.size = 2 * edges.size ∧ Both edges from_ to_ edges.size ∧
      0 ≤ s ∧ s < n ∧ UStart edges n s ∧ ∑ x ∈ Finset.range n, du edges edges.size x % 2 ≤ 2)⌝⦄
      cp.eulerian_walk n from_ to_ 2 s
    ⦃⇓ r c => ⌜Ans (UArc edges) n edges.size r ∧ c ≤ t0 + n + 11 * (2 * edges.size) + 8⌝⦄ := by
  apply triple_pre
  rintro ⟨h1, h2, h3, h5, h6, h7, h8⟩
  have hat : ∀ e < edges.size, at_ from_ (2 * e) = edges[e]!.1.toNat ∧ at_ to_ (2 * e) = edges[e]!.2.toNat ∧
      at_ from_ (2 * e + 1) = edges[e]!.2.toNat ∧ at_ to_ (2 * e + 1) = edges[e]!.1.toNat := by
    intro e he
    obtain ⟨a, b, c, d⟩ := h3 e he
    unfold at_; rw [a, b, c, d]; exact ⟨rfl, rfl, rfl, rfl⟩
  have harc := arc_both hE hat
  have ho : Opp edges.size (at_ from_) (at_ to_) := by
    intro e he
    obtain ⟨a, b, c, d⟩ := hat e he
    rw [a, b, c, d]; exact ⟨rfl, rfl⟩
  have hin' : ∀ i < 2 * edges.size, (0 ≤ from_[i]! ∧ from_[i]! < n) ∧ 0 ≤ to_[i]! ∧ to_[i]! < n := by
    intro i hi
    have h := h3 (i / 2) (by omega)
    have h' := hE (i / 2) (by omega)
    rcases Nat.mod_two_eq_zero_or_one i with c | c
    · rw [show 2 * (i / 2) = i by omega] at h
      rw [h.1, h.2.1]; exact h'
    · rw [show 2 * (i / 2) + 1 = i by omega] at h
      rw [h.2.2.1, h.2.2.2]; exact ⟨h'.2, h'.1⟩
  have hin : ∀ i < 2 * edges.size, at_ from_ i < n ∧ at_ to_ i < n := fun i hi => by
    have := hin' i hi; unfold at_; omega
  have hd : ∀ x, ∑ e ∈ Finset.range edges.size, (gu (at_ from_) (at_ to_) e x : Int) = du edges edges.size x := by
    intro x
    refine Finset.sum_congr rfl (fun e he => ?_)
    have he := hat e (Finset.mem_range.1 he)
    unfold gu; rw [he.1, he.2.1]
  have hb := undir_bal (m := edges.size) (n := n) (fr := at_ from_) (tr := at_ to_) hin (s := s.toNat) (by omega)
    (by simp only [hd]; exact h8) (by simp only [hd]; exact h7.imp id (fun h => h.1))
  have e2 : 2 * edges.size / 2 = edges.size := by omega
  have h := eulerian_walk_spec n from_ to_ 2 (by omega) 2 rfl (by rw [h1]; exact Nat.dvd_mul_right _ _) (by omega)
    (by omega) (fun i hi => (hin' i (by omega)).1) (fun i hi => (hin' i (by omega)).2) s h5 h6
    (BalG (gu (G := ZMod 2) (at_ from_) (at_ to_)) edges.size) (by rw [h1]; exact balSys_undir ho) hb
    (by
      rw [h1, e2]
      intro vs es ht
      refine undir_rch ho ht (fun hm => ?_)
      rcases h7 with h7 | h7
      · by_contra hno
        have : du edges edges.size s.toNat = 0 := by
          rw [← hd]
          refine Finset.sum_eq_zero (fun e he => ?_)
          have he := Finset.mem_range.1 he
          unfold gu
          rw [dl_ne (fun c => hno ⟨2 * e, by omega, c.symm⟩), dl_ne (fun c => hno ⟨2 * e + 1, by omega, by
            rw [(ho e he).1]; exact c.symm⟩)]
          rfl
        omega
      · refine ⟨0, by omega, ?_⟩
        rw [(hat 0 hm).1, ← h7.2.1 hm]) t0
  rw [h1, e2, harc] at h
  exact h

theorem undir_none' (edges : Array (Int × Int)) (n : Nat) (hE : Ends edges n)
    (hc : ¬ ∑ x ∈ Finset.range n, du edges edges.size x % 2 ≤ 2) : ¬ ∃ vs es, IsTrail (UArc edges) n edges.size vs es := by
  rintro ⟨vs, es, ht⟩
  let fr : Nat → Nat := fun i => if i % 2 = 0 then edges[i / 2]!.1.toNat else edges[i / 2]!.2.toNat
  let tr : Nat → Nat := fun i => if i % 2 = 0 then edges[i / 2]!.2.toNat else edges[i / 2]!.1.toNat
  have hat : ∀ e < edges.size, fr (2 * e) = edges[e]!.1.toNat ∧ tr (2 * e) = edges[e]!.2.toNat ∧
      fr (2 * e + 1) = edges[e]!.2.toNat ∧ tr (2 * e + 1) = edges[e]!.1.toNat := by
    intro e _
    have a : 2 * e % 2 = 0 := by omega
    have b : (2 * e + 1) % 2 = 1 := by omega
    have c : 2 * e / 2 = e := by omega
    have d : (2 * e + 1) / 2 = e := by omega
    simp [fr, tr, a, b, c, d]
  rw [← arc_both hE hat] at ht
  have ho : Opp edges.size fr tr := by
    intro e he
    obtain ⟨a, b, c, d⟩ := hat e he
    rw [a, b, c, d]; exact ⟨rfl, rfl⟩
  refine hc (le_trans (le_of_eq ?_) (undir_none ho ht))
  refine Finset.sum_congr rfl (fun x _ => ?_)
  congr 1
  refine Finset.sum_congr rfl (fun e he => ?_)
  have he := hat e (Finset.mem_range.1 he)
  unfold gu; rw [he.1, he.2.1]

/-- The arrays of the first loop after `i` edges. -/
def UDeg (edges : Array (Int × Int)) (n i : Nat) (from_ to_ d : Array Int) : Prop :=
  from_.size = 2 * edges.size ∧ to_.size = 2 * edges.size ∧ d.size = n ∧ Both edges from_ to_ i ∧
    ∀ x < n, d[x]! = du edges i x

theorem two_sets {l : Array Int} {i : Nat} {a b : Int} (hi : 2 * i + 1 < l.size) :
    (set (set l (2 * (i : Int)) a) (2 * (i : Int) + 1) b)[2 * i]! = a ∧
    (set (set l (2 * (i : Int)) a) (2 * (i : Int) + 1) b)[2 * i + 1]! = b ∧
    ∀ j < 2 * i, (set (set l (2 * (i : Int)) a) (2 * (i : Int) + 1) b)[j]! = l[j]! := by
  have h : ∀ j, (set (set l (2 * (i : Int)) a) (2 * (i : Int) + 1) b)[j]! =
      if j = 2 * i + 1 then b else if j = 2 * i then a else l[j]! := by
    intro j
    rw [getElemBang_set _ _ _ _ (by simp; omega), getElemBang_set _ _ _ _ (by omega)]
    rw [show (2 * (i : Int) + 1).toNat = 2 * i + 1 by omega, show (2 * (i : Int)).toNat = 2 * i by omega]
  refine ⟨?_, ?_, fun j hj => ?_⟩
  · rw [h, if_neg (by omega), if_pos rfl]
  · rw [h, if_pos rfl]
  · rw [h, if_neg (by omega), if_neg (by omega)]

theorem udeg_step {edges : Array (Int × Int)} {n i : Nat} {from_ to_ d : Array Int} (hE : Ends edges n)
    (h : UDeg edges n i from_ to_ d) (hi : i < edges.size) {d1 : Array Int}
    (hd1 : d1 = set d (get edges i).1 (get d (get edges i).1 + 1)) :
    UDeg edges n (i + 1) (set (set from_ (2 * (i : Int)) (get edges i).1) (2 * (i : Int) + 1) (get edges i).2)
      (set (set to_ (2 * (i : Int)) (get edges i).2) (2 * (i : Int) + 1) (get edges i).1)
      (set d1 (get edges i).2 (get d1 (get edges i).2 + 1)) := by
  obtain ⟨h1, h2, h3, h4, h6⟩ := h
  have he : get edges (i : Int) = edges[i]! := by simp [get]
  rw [he] at hd1 ⊢
  have hin := hE i hi
  have hds : d1.size = n := by rw [hd1]; simp [h3]
  obtain ⟨f1, f2, f3⟩ := two_sets (l := from_) (i := i) (a := edges[i]!.1) (b := edges[i]!.2) (by omega)
  obtain ⟨t1, t2, t3⟩ := two_sets (l := to_) (i := i) (a := edges[i]!.2) (b := edges[i]!.1) (by omega)
  refine ⟨by simp [h1], by simp [h2], by simp [hds], fun e he' => ?_, fun x hx => ?_⟩
  · by_cases c : e = i
    · subst c; exact ⟨f1, t1, f2, t2⟩
    · obtain ⟨a, b, c, d⟩ := h4 e (by omega)
      rw [f3 _ (by omega), f3 _ (by omega), t3 _ (by omega), t3 _ (by omega)]
      exact ⟨a, b, c, d⟩
  · rw [add_at (by rw [hds]; omega), hd1, add_at (by rw [h3]; omega), h6 x hx]
    unfold du
    rw [Finset.sum_range_succ]
    ring

theorem du_nonneg (edges : Array (Int × Int)) (m x : Nat) : 0 ≤ du edges m x := by
  refine Finset.sum_nonneg (fun e _ => ?_)
  rcases dl_cases x edges[e]!.1.toNat with a | a <;> rcases dl_cases x edges[e]!.2.toNat with b | b <;> rw [a, b] <;> decide

theorem eulerian_trail_undirected_spec (n : Nat) (edges : Array (Int × Int)) (hn : n < 2 ^ 30)
    (hm : edges.size < 2 ^ 30) (hE : Ends edges n) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.eulerian_trail_undirected n edges
    ⦃⇓ r c => ⌜Ans (UArc edges) n edges.size r ∧ c ≤ t0 + 3 * n + 27 * edges.size + 9⌝⦄ := by
  have hw := undir_walk edges n hm hE
  have size_len : (range 0 (size edges)).length = edges.size := by simp [range_length, size]
  have nat_len : (range 0 (n : Int)).length = n := by simp [range_length]
  mvcgen [cp.eulerian_trail_undirected, hw]
  case inv1 =>
    exact ⇓⟨xs, q⟩ c => ⌜UDeg edges n xs.prefix.length q.1 q.2.1 q.2.2 ∧
      c = t0 + 1 + 4 * edges.size + n + xs.prefix.length⌝
  case inv2 =>
    rename_i s0 h0 nI m t1 f0 t2 g0 d0 r f p t d st c0 s1 hI
    exact ⇓⟨xs, q⟩ c => ⌜Scan (fun x => du edges edges.size x % 2) n st xs.prefix.length q.1 (q.2 - c0) ∧
      c = t0 + 1 + 4 * edges.size + n + edges.size + xs.prefix.length⌝
  case vc1.step =>
    rename_i s0 h0 nI m t1 f0 t2 g0 d0 pref cur suff hr b f1 p t1' d1 s1 hI f2 t2' f3 t3' d2 d3
    obtain ⟨hI, hc⟩ := hI
    dsimp only at hI hc
    obtain ⟨hcur, hlt⟩ := range_at hr
    have hlt : pref.length < edges.size := by simpa [m, size] using hlt
    subst hcur
    simp only [List.length_append, List.length_singleton]
    exact ⟨udeg_step hE hI hlt rfl, by omega⟩
  case vc2.pre =>
    rename_i s0 h0 nI m t1 f0 t2 g0 d0
    simp only [f0, g0, d0, t1, t2, m, nI, size, replicate, List.length_nil]
    refine ⟨⟨by simp; omega, by simp; omega, by simp, fun j hj => by omega, fun x hx => ?_⟩, by omega⟩
    rw [getElem!_pos _ x (by simpa using hx), Array.getElem_replicate]
    simp [du]
  case vc3.step.isTrue =>
    rename_i s0 h0 nI m t1 f0 t2 g0 d0 r f p t d st c0 s1 hI pref cur suff hr b s c s2 hS hpos c2
    obtain ⟨hI, -⟩ := hI
    simp only [m, size_len] at hI
    obtain ⟨hS, hc⟩ := hS
    dsimp only at hS hc
    obtain ⟨hcur, hlt⟩ := range_at hr
    have hlt : pref.length < n := by simpa [nI] using hlt
    subst hcur
    have hdx : get d (pref.length : Int) = du edges edges.size pref.length := by
      rw [get_eq, Int.toNat_natCast]; exact hI.2.2.2.2 _ hlt
    rw [hdx] at hpos
    have hp : du edges edges.size pref.length % 2 = 1 := by
      have := du_nonneg edges edges.size pref.length
      have hpos : (du edges edges.size pref.length).tmod 2 = 1 := of_decide_eq_true hpos
      rwa [Int.tmod_eq_emod_of_nonneg this] at hpos
    have hg : (0 : Int) < (fun x => du edges edges.size x % 2) pref.length := by simp only; omega
    simp only [List.length_append, List.length_singleton]
    refine ⟨?_, by omega⟩
    rw [show c2 - c0 = c - c0 + 1 by simp only [c2]; ring]
    exact scan_hit hS hlt hg hp.symm
  case vc4.step.isFalse =>
    rename_i s0 h0 nI m t1 f0 t2 g0 d0 r f p t d st c0 s1 hI pref cur suff hr b s c s2 hS hpos
    obtain ⟨hI, -⟩ := hI
    simp only [m, size_len] at hI
    obtain ⟨hS, hc⟩ := hS
    dsimp only at hS hc
    obtain ⟨hcur, hlt⟩ := range_at hr
    have hlt : pref.length < n := by simpa [nI] using hlt
    subst hcur
    have hdx : get d (pref.length : Int) = du edges edges.size pref.length := by
      rw [get_eq, Int.toNat_natCast]; exact hI.2.2.2.2 _ hlt
    rw [hdx] at hpos
    simp only [List.length_append, List.length_singleton]
    refine ⟨scan_miss hS ?_, by omega⟩
    have := du_nonneg edges edges.size pref.length
    have hpos : ¬ (du edges edges.size pref.length).tmod 2 = 1 := fun h => hpos (decide_eq_true h)
    rw [Int.tmod_eq_emod_of_nonneg this] at hpos
    omega
  case vc5.post.success.pre =>
    rename_i s0 h0 nI m t1 f0 t2 g0 d0 r f p t d st c0 s1 hI
    obtain ⟨hI, hc⟩ := hI
    simp only [m, size_len] at hc
    refine ⟨⟨by simp, Or.inl ⟨rfl, fun x hx => by simp at hx⟩⟩, by simp; omega⟩
  case vc6.post.success.post.success.isTrue =>
    rename_i s0 h0 nI m t1 f0 t2 g0 d0 r f p t d st c0 s1 hI q s c hlim s2 hS
    obtain ⟨hS, hc⟩ := hS
    simp only [nI, nat_len] at hS hc
    refine ⟨Or.inr ⟨rfl, rfl, ?_⟩, by omega⟩
    by_cases hn0 : n = 0
    · subst hn0; exact no_trail_zero _ _
    · refine undir_none' edges n hE (fun hle => ?_)
      have hc0 : c0 = 0 := by simp only [c0, nI]; rw [if_pos (by simp; omega)]
      have h1 : q.2 - c0 = ∑ x ∈ Finset.range n, du edges edges.size x % 2 := hS.1
      have hlim : q.2 > 2 := by simpa using hlim
      rw [hc0] at h1
      omega
  case vc7.post.success.post.success.isFalse.pre =>
    rename_i s0 h0 nI m t1 f0 t2 g0 d0 r f p t d st c0 s1 hI q s c hlim s2 hS
    obtain ⟨hI, -⟩ := hI
    simp only [m, size_len] at hI
    obtain ⟨hS, hc⟩ := hS
    simp only [nI, nat_len] at hS hc
    have hlim : q.2 ≤ 2 := by simpa using hlim
    have hn0 : 0 < n := by
      by_contra hn0
      have hc0 : c0 = 3 := by simp only [c0, nI]; rw [if_neg (by simp; omega)]
      have h1 := hS.1
      have : n = 0 := by omega
      subst this
      simp at h1
      omega
    have hc0 : c0 = 0 := by simp only [c0, nI]; rw [if_pos (by simp; omega)]
    have h1 := hS.1
    rw [hc0, sub_zero] at h1
    have hst := pre_first (from_ := f) hE (fun hm => (hI.2.2.2.1 0 hm).1) hn0
    change 0 ≤ st ∧ st < n ∧ (0 < edges.size → st = _) ∧ (edges.size = 0 → st = 0) at hst
    refine ⟨trivial, hI.1, hI.2.1, hI.2.2.2.1, ?_⟩
    rw [← h1]
    rcases hS.2 with ⟨a, b⟩ | ⟨a, b, b'⟩
    · have a : s = st := a
      rw [a]
      exact ⟨hst.1, hst.2.1, Or.inr ⟨fun x hx => by have := b x hx; simp only at this; omega, hst.2.2⟩, hlim⟩
    · exact ⟨b, b', Or.inl (by
        have a : 0 < du edges edges.size q.1.toNat % 2 := a
        change du edges edges.size q.1.toNat % 2 = 1
        omega), hlim⟩
  case vc8.post.success.post.success.isFalse.post.success =>
    rename_i s0 h0 nI m t1 f0 t2 g0 d0 r f p t d st c0 s1 hI q s c hlim s2 hS w s3
    obtain ⟨hS, hc⟩ := hS
    simp only [nI, nat_len] at hc
    intro a b
    exact ⟨a, by omega⟩
  all_goals simp

end Undirected

end Proofs.Cpp.EulerianTrail
