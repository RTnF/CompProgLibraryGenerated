import Proofs.Cpp.Gen.GlobalMinCut
import Proofs.Math.MinCutMath
import Proofs.Cpp.MinimumArborescence

/-! # `global_min_cut` (library/graph/global_min_cut.hpp)

For integer weights. `Ord`: the result of `adjacency_order` is a maximum adjacency order, and `GM` is the state of the
algorithm after some phases. `global_min_cut_spec`: the result is `Opt`, in `O(n^3 + m)` steps. -/

open Std.Do Proofs.Cpp Proofs.Cpp.Gen Proofs.Math.MinCut
open Proofs.Cpp.MinimumArborescence (vx wg Bd PA rget rset rrep vx_get vx_lt pvx size_nat)
open Proofs.Cpp.EulerianTrail (range_at)

namespace Proofs.Cpp.GlobalMinCut

section


variable {n m : Nat} {a : Array (Array Int)} {g order d used o : Array Int}

/-- A matrix of `n` rows and columns. -/
def Mat (n : Nat) (a : Array (Array Int)) : Prop := a.size = n ∧ ∀ x < n, a[x]!.size = n

/-- The elements of a matrix. -/
def mt (a : Array (Array Int)) (x y : Nat) : Int := a[x]![y]!

/-- The order `o` has been made of `o.size` vertices. -/
structure OI (n : Nat) (a : Array (Array Int)) (g : Array Int) (k : Nat) (d used o : Array Int) : Prop where
  sd : d.size = n
  su : used.size = n
  so : o.size ≤ k
  mem : ∀ p < o.size, vx o p ∈ reps n (vx g)
  inj : ∀ p < o.size, ∀ q < o.size, vx o p = vx o q → p = q
  us : ∀ x < n, (used[x]! = 0 ↔ ∀ p < o.size, vx o p ≠ x)
  ds : ∀ x < n, d[x]! = ∑ p ∈ Finset.range o.size, mt a (vx o p) x
  ma : ∀ j < o.size, ∀ x ∈ reps n (vx g), (∀ p < j, vx o p ≠ x) →
    ∑ p ∈ Finset.range j, mt a (vx o p) x ≤ ∑ p ∈ Finset.range j, mt a (vx o p) (vx o j)
  al : o.size = k ∨ ∀ x ∈ reps n (vx g), ∃ p < o.size, vx o p = x
  nn : ∀ p < o.size, 0 ≤ o[p]!

/-- `x` can be the next vertex. -/
def Cd (g used : Array Int) (x : Nat) : Prop := g[x]! = x ∧ used[x]! = 0

/-- The choice of the next vertex among the first `i`. -/
def Sel (g d used : Array Int) (i : Nat) (v : Int) : Prop :=
  (v = -1 ∧ ∀ x < i, ¬ Cd g used x) ∨
    (0 ≤ v ∧ v.toNat < i ∧ Cd g used v.toNat ∧ ∀ x < i, Cd g used x → d[x]! ≤ d[v.toNat]!)

theorem sel_set {i : Nat} {v : Int} (h : Sel g d used i v) (hc : Cd g used i) (hd : v < 0 ∨ d[v.toNat]! < d[i]!) :
    Sel g d used (i + 1) (i : Int) := by
  refine Or.inr ⟨by omega, by omega, by rwa [Int.toNat_natCast], fun x hx hx' => ?_⟩
  rw [Int.toNat_natCast]
  rcases Nat.lt_succ_iff_lt_or_eq.mp hx with hx | rfl
  · rcases h with ⟨_, h⟩ | ⟨h1, _, _, h⟩
    · exact absurd hx' (h x hx)
    · have := h x hx hx'
      rcases hd with hd | hd <;> omega
  · exact le_refl _

theorem sel_skip {i : Nat} {v : Int} (h : Sel g d used i v) (hc : Cd g used i → 0 ≤ v ∧ d[i]! ≤ d[v.toNat]!) :
    Sel g d used (i + 1) v := by
  rcases h with ⟨h1, h⟩ | ⟨h1, h2, h3, h⟩
  · refine Or.inl ⟨h1, fun x hx hx' => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hx with hx | rfl
    · exact h x hx hx'
    · have := hc hx'; omega
  · refine Or.inr ⟨h1, by omega, h3, fun x hx hx' => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hx with hx | rfl
    · exact h x hx hx'
    · exact (hc hx').2

theorem vx_push (o : Array Int) (v p : Nat) (hp : p ≤ o.size) :
    vx (o.push (v : Int)) p = if p = o.size then v else vx o p := by
  unfold vx
  split
  · rename_i c; subst c; simp
  · rename_i c
    rw [getElem!_pos (o.push (v : Int)) p (by simp; omega), getElem!_pos o p (by omega), Array.getElem_push_lt]

theorem oi_push (hg : PA n g) {k : Nat} (h : OI n a g k d used o) {v : Int} (hS : Sel g d used n v) (hv : 0 ≤ v)
    {d' : Array Int} (hd : d'.size = n ∧ ∀ x < n, d'[x]! = d[x]! + mt a v.toNat x) :
    OI n a g (k + 1) d' (set used v 1) (o.push v) := by
  obtain ⟨V, rfl⟩ : ∃ V : Nat, v = V := ⟨v.toNat, by omega⟩
  rw [Int.toNat_natCast] at hd
  rcases hS with ⟨hS, -⟩ | ⟨-, hV, ⟨hV1, hV2⟩, hS⟩
  · omega
  rw [Int.toNat_natCast] at hV hV1 hV2 hS
  have hVr : V ∈ reps n (vx g) := mem_reps.mpr ⟨hV, (pvx hg V V).mp hV1⟩
  have hnew := (h.us V hV).mp hV2
  have hsz : (o.push (V : Int)).size = o.size + 1 := Array.size_push ..
  have hlt : ∀ p < o.size, vx (o.push (V : Int)) p = vx o p := fun p hp => by
    rw [vx_push _ _ _ (by omega), if_neg (by omega)]
  have heq : vx (o.push (V : Int)) o.size = V := by rw [vx_push _ _ _ (le_refl _), if_pos rfl]
  have hsum : ∀ j ≤ o.size, ∀ x, ∑ p ∈ Finset.range j, mt a (vx (o.push (V : Int)) p) x =
      ∑ p ∈ Finset.range j, mt a (vx o p) x := fun j hj x =>
    Finset.sum_congr rfl (fun p hp => by rw [hlt p (by rw [Finset.mem_range] at hp; omega)])
  refine ⟨hd.1, by simp [h.su], by rw [hsz]; have := h.so; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rw [hsz] at hp
    by_cases c : p = o.size
    · rw [c, heq]; exact hVr
    · rw [hlt p (by omega)]; exact h.mem p (by omega)
  · intro p hp q hq e
    rw [hsz] at hp hq
    by_cases c : p = o.size <;> by_cases c2 : q = o.size
    · omega
    · rw [c, heq, hlt q (by omega)] at e; exact absurd e.symm (hnew q (by omega))
    · rw [c2, heq, hlt p (by omega)] at e; exact absurd e (hnew p (by omega))
    · rw [hlt p (by omega), hlt q (by omega)] at e; exact h.inj p (by omega) q (by omega) e
  · intro x hx
    rw [rset (by rw [h.su]; exact hV), hsz]
    by_cases c : x = V
    · rw [if_pos c]
      constructor
      · intro e; omega
      · intro e; exact absurd (heq.trans c.symm) (e o.size (by omega))
    · rw [if_neg c, h.us x hx]
      constructor
      · intro e p hp
        by_cases c2 : p = o.size
        · rw [c2, heq]; exact fun e => c e.symm
        · rw [hlt p (by omega)]; exact e p (by omega)
      · intro e p hp
        have := e p (by omega)
        rwa [hlt p hp] at this
  · intro x hx
    rw [hd.2 x hx, hsz, Finset.sum_range_succ, hsum _ (le_refl _), heq, h.ds x hx]
  · intro j hj x hx hne
    rw [hsz] at hj
    rw [hsum j (by omega), hsum j (by omega)]
    have hne' : ∀ p < j, vx o p ≠ x := fun p hp => by
      have := hne p hp
      rwa [hlt p (by omega)] at this
    by_cases c : j = o.size
    · subst c
      have hxn := (mem_reps.mp hx).1
      rw [heq, ← h.ds x hxn, ← h.ds V hV]
      exact hS x hxn ⟨(pvx hg x x).mpr (mem_reps.mp hx).2, (h.us x hxn).mpr hne'⟩
    · rw [hlt j (by omega)]; exact h.ma j (by omega) x hx hne'
  · rw [hsz]
    rcases h.al with c | c
    · left; omega
    · obtain ⟨p, hp, e⟩ := c V hVr
      exact absurd e (hnew p hp)
  · intro p hp
    rw [hsz] at hp
    by_cases c : p = o.size
    · rw [c]; simp
    · rw [getElem!_pos (o.push (V : Int)) p (by omega), Array.getElem_push_lt (by omega), ← getElem!_pos o p (by omega)]
      exact h.nn p (by omega)

theorem oi_none (hg : PA n g) {k : Nat} (h : OI n a g k d used o) {v : Int} (hS : Sel g d used n v) (hv : v < 0) :
    OI n a g (k + 1) d used o := by
  refine ⟨h.sd, h.su, by have := h.so; omega, h.mem, h.inj, h.us, h.ds, h.ma, Or.inr (fun x hx => ?_), h.nn⟩
  obtain ⟨h1, h2⟩ := mem_reps.mp hx
  rcases hS with ⟨-, hS⟩ | ⟨hS, _⟩
  · by_contra hc
    push_neg at hc
    exact hS x h1 ⟨(pvx hg x x).mpr h2, (h.us x h1).mpr hc⟩
  · omega

/-- The result of `adjacency_order`. -/
structure Ord (n : Nat) (a : Array (Array Int)) (g o : Array Int) : Prop where
  so : o.size ≤ n
  mem : ∀ p < o.size, vx o p ∈ reps n (vx g)
  inj : ∀ p < o.size, ∀ q < o.size, vx o p = vx o q → p = q
  nn : ∀ p < o.size, 0 ≤ o[p]!
  img : reps n (vx g) = (Finset.range o.size).image (vx o)
  ma : ∀ j u, j ≤ u → u < o.size →
    ∑ p ∈ Finset.range j, mt a (vx o p) (vx o u) ≤ ∑ p ∈ Finset.range j, mt a (vx o p) (vx o j)

theorem oi_ord (h : OI n a g n d used o) : Ord n a g o := by
  have hsub : (Finset.range o.size).image (vx o) ⊆ reps n (vx g) := fun x hx => by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    exact h.mem p (Finset.mem_range.mp hp)
  refine ⟨h.so, h.mem, h.inj, h.nn, ?_, fun j u hju hu => ?_⟩
  · symm
    rcases h.al with c | c
    · apply Finset.eq_of_subset_of_card_le hsub
      rw [Finset.card_image_of_injOn (fun p hp q hq e => h.inj p (Finset.mem_range.mp hp) q (Finset.mem_range.mp hq) e),
        Finset.card_range, c]
      exact (Finset.card_filter_le _ _).trans (by simp)
    · apply Finset.Subset.antisymm hsub
      intro x hx
      obtain ⟨p, hp, e⟩ := c x hx
      exact Finset.mem_image.mpr ⟨p, Finset.mem_range.mpr hp, e⟩
  · refine h.ma j (by omega) _ (h.mem u hu) (fun p hp e => ?_)
    have := h.inj p (by omega) u hu e; omega

theorem len0 (n : Nat) : (range 0 (n : Int)).length = n := by simp [range]

theorem order_spec (hg : PA n g) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.adjacency_order a g
    ⦃⇓ o c => ⌜Ord n a g o ∧ c ≤ t0 + 1 + 5 * n + 2 * (n * n)⌝⦄ := by
  have hn : size g = (n : Int) := size_nat hg.1
  mvcgen [cp.adjacency_order]
  case inv1 => exact ⇓⟨xs, d, used, o⟩ c => ⌜OI n a g xs.prefix.length d used o ∧
      c ≤ t0 + 1 + 2 * n + xs.prefix.length * (2 * n + 2)⌝
  case inv2 =>
    rename_i s0 h0 nn d0 used0 o0 pref cur suff hr b d x1 used o s hI v0
    exact ⇓⟨xs, v⟩ c => ⌜Sel g d used xs.prefix.length v ∧ c = s + 1 + xs.prefix.length⌝
  case inv3 =>
    rename_i s0 h0 nn d0 used0 o0 pref cur suff hr b d x1 used o s hI v0 v hv used' s2 hS o'
    exact ⇓⟨xs, d'⟩ c => ⌜(d'.size = n ∧ ∀ x < n, d'[x]! = d[x]! + if x < xs.prefix.length then mt a v.toNat x else 0) ∧
      c = s2 + 1 + xs.prefix.length⌝
  case vc1.step.isTrue =>
    rename_i s0 h0 nn d0 used0 o0 pref cur suff hr b d x1 used o s hI v0 pref2 cur2 suff2 hr2 v s2 hS hc
    obtain ⟨hS, hT⟩ := hS
    dsimp only at hS hT
    obtain ⟨rfl, hlt⟩ := range_at hr2
    simp only [get_eq, Int.toNat_natCast, Bool.and_eq_true, Bool.or_eq_true] at hc
    refine ⟨?_, by simp only [List.length_append, List.length_singleton]; omega⟩
    simp only [List.length_append, List.length_singleton]
    exact sel_set hS ⟨of_decide_eq_true hc.1.1, of_decide_eq_true hc.1.2⟩ (hc.2.imp of_decide_eq_true of_decide_eq_true)
  case vc2.step.isFalse =>
    rename_i s0 h0 nn d0 used0 o0 pref cur suff hr b d x1 used o s hI v0 pref2 cur2 suff2 hr2 v s2 hS hc
    obtain ⟨hS, hT⟩ := hS
    dsimp only at hS hT
    obtain ⟨rfl, hlt⟩ := range_at hr2
    simp only [get_eq, Int.toNat_natCast, Bool.and_eq_true, Bool.or_eq_true] at hc
    refine ⟨?_, by simp only [List.length_append, List.length_singleton]; omega⟩
    simp only [List.length_append, List.length_singleton]
    refine sel_skip hS (fun g => ?_)
    have g' := And.intro (decide_eq_true g.1) (decide_eq_true g.2)
    have h1 : ¬ v < 0 := fun e => hc ⟨g', Or.inl (decide_eq_true e)⟩
    have h2 : ¬ d[v.toNat]! < d[pref2.length]! := fun e => hc ⟨g', Or.inr (decide_eq_true e)⟩
    omega
  case vc3.step.pre => exact ⟨Or.inl ⟨rfl, fun x hx => absurd hx (by simp)⟩, rfl⟩
  case vc4.step =>
    rename_i s0 h0 nn d0 used0 o0 pref cur suff hr b d x1 used o s hI v0 v hv used' s2 hS o' pref2 cur2 suff2 hr2 b2 s3 hD d'
    obtain ⟨⟨hD1, hD2⟩, hT⟩ := hD
    dsimp only at hD1 hD2 hT
    obtain ⟨rfl, hlt⟩ := range_at hr2
    have hlt : pref2.length < n := by have : nn = (n : Int) := hn; omega
    refine ⟨⟨by simp [d', hD1], fun x hx => ?_⟩, by simp only [List.length_append, List.length_singleton]; omega⟩
    simp only [List.length_append, List.length_singleton]
    show (set b2 _ _)[x]! = _
    rw [rset (by omega), rget]
    by_cases c : x = pref2.length
    · subst c
      rw [if_pos rfl, hD2 _ hx, if_neg (by omega), if_pos (by omega), add_zero]; rfl
    · rw [if_neg c, hD2 x hx]
      by_cases c2 : x < pref2.length
      · rw [if_pos c2, if_pos (by omega)]
      · rw [if_neg c2, if_neg (by omega)]
  case vc5.step.post.success.isTrue.pre =>
    rename_i s0 h0 nn d0 used0 o0 pref cur suff hr b d x1 used o s hI v0 v hv used' s2 hS o'
    have hI : OI n a g pref.length d used o := hI.1
    exact ⟨⟨hI.sd, fun x hx => by simp⟩, by simp⟩
  case vc6.step.post.success.isTrue.post.success =>
    rename_i s0 h0 nn d0 used0 o0 pref cur suff hr b d x1 used o s hI v0 v hv used' s2 hS o' d' s3 hD
    have hT1 : s ≤ t0 + 1 + 2 * n + pref.length * (2 * n + 2) := hI.2
    have hI : OI n a g pref.length d used o := hI.1
    obtain ⟨hS, hT⟩ := hS
    obtain ⟨⟨hD1, hD2⟩, hT2⟩ := hD
    have hl : (range 0 nn).length = n := by rw [show nn = (n : Int) from hn]; exact len0 n
    dsimp only at hS hT hD1 hD2 hT2
    rw [hl] at hS hT hD2 hT2
    have hv := of_decide_eq_true hv
    refine ⟨?_, ?_⟩
    · simp only [List.length_append, List.length_singleton]
      exact oi_push hg hI hS hv ⟨hD1, fun x hx => by rw [hD2 x hx, if_pos hx]⟩
    · simp only [List.length_append, List.length_singleton]
      rw [Nat.add_mul, Nat.one_mul]; omega
  case vc8.step.post.success.isFalse =>
    rename_i s0 h0 nn d0 used0 o0 pref cur suff hr b d x1 used o s hI v0 v hv s2 hS
    have hT1 : s ≤ t0 + 1 + 2 * n + pref.length * (2 * n + 2) := hI.2
    have hI : OI n a g pref.length d used o := hI.1
    obtain ⟨hS, hT⟩ := hS
    have hl : (range 0 nn).length = n := by rw [show nn = (n : Int) from hn]; exact len0 n
    dsimp only at hS hT
    rw [hl] at hS hT
    have hv : v < 0 := by by_contra c; exact hv (decide_eq_true (by omega))
    refine ⟨?_, ?_⟩
    · simp only [List.length_append, List.length_singleton]
      exact oi_none hg hI hS hv
    · simp only [List.length_append, List.length_singleton]
      rw [Nat.add_mul, Nat.one_mul]; omega
  case vc10.pre =>
    rename_i s0 h0 nn d0 used0 o0
    have hn : nn = (n : Int) := hn
    refine ⟨⟨by simp [d0, hn, replicate], by simp [used0, hn, replicate], by simp [o0], fun p hp => absurd hp (by simp [o0]),
      fun p hp => absurd hp (by simp [o0]), fun x hx => ?_, fun x hx => ?_, fun p hp => absurd hp (by simp [o0]),
      Or.inl (by simp [o0]), fun p hp => absurd hp (by simp [o0])⟩, by simp [hn]; omega⟩
    · simp only [used0, hn]; rw [rrep hx]; simp [o0]
    · simp only [d0, hn]; rw [rrep hx]; simp [o0]
  case vc11.post.success =>
    rename_i s0 h0 nn d0 used0 o0 rr x1 o s hI
    have hl : (range 0 nn).length = n := by rw [show nn = (n : Int) from hn]; exact len0 n
    obtain ⟨hI, hT⟩ := hI
    dsimp only at hI hT
    rw [hl] at hI hT
    have hO := oi_ord hI
    refine ⟨hO, ?_⟩
    have := hO.so
    have hT : s ≤ t0 + 1 + 2 * n + n * (2 * n + 2) := hT
    have e : n * (2 * n + 2) = 2 * (n * n) + 2 * n := by ring
    have : o.size ≤ n := hO.so
    omega
  all_goals simp

theorem last_spec {k : Nat} (hk : order.size = k + 1) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.last_weight a order
    ⦃⇓ r c => ⌜r = ∑ p ∈ Finset.range k, mt a (vx order p) (vx order k) ∧ c = t0 + order.size⌝⦄ := by
  have hs : size order = (k : Int) + 1 := by rw [size_nat hk]; push_cast; rfl
  mvcgen [cp.last_weight]
  case inv1 => exact ⇓⟨xs, r⟩ c => ⌜r = ∑ p ∈ Finset.range xs.prefix.length, mt a (vx order p) (vx order k) ∧
      c = t0 + 1 + xs.prefix.length⌝
  case vc1.step =>
    rename_i s0 h0 kk t pref cur suff hr b s hI res
    obtain ⟨hI, hT⟩ := hI
    dsimp only at hI hT
    obtain ⟨rfl, hlt⟩ := range_at hr
    refine ⟨?_, by simp only [List.length_append, List.length_singleton]; omega⟩
    simp only [List.length_append, List.length_singleton]
    rw [Finset.sum_range_succ, ← hI]
    show b + get (get a (get order _)) (get order (size order - 1)) = _
    rw [hs, show (k : Int) + 1 - 1 = (k : Int) by omega, rget, rget]; rfl
  case vc2.pre => exact ⟨by simp, by simp; omega⟩
  case vc3.post.success =>
    rename_i s0 h0 kk t r s hI
    have hl : (range 0 (kk - 1)).length = k := by
      rw [show kk - 1 = (k : Int) by have : kk = (k : Int) + 1 := hs; omega]; exact len0 k
    obtain ⟨hI, hT⟩ := hI
    dsimp only at hI hT
    rw [hl] at hI hT
    exact ⟨hI, by omega⟩
  case vc4.post.except => simp

theorem mt_set (ha : Mat n a) {x y : Nat} (hx : x < n) (hy : y < n) (c : Int) :
    Mat n (set a (x : Int) (set (get a (x : Int)) (y : Int) c)) ∧
      ∀ p q, mt (set a (x : Int) (set (get a (x : Int)) (y : Int) c)) p q = if p = x ∧ q = y then c else mt a p q := by
  have hg : get a (x : Int) = a[x]! := by rw [get_eq, Int.toNat_natCast]
  have hr : ∀ p, (set a (x : Int) (set (get a (x : Int)) (y : Int) c))[p]! = if p = x then set a[x]! (y : Int) c else a[p]! := by
    intro p
    rw [getElemBang_set _ _ _ _ (by rw [Int.toNat_natCast, ha.1]; exact hx), Int.toNat_natCast, hg]
  refine ⟨⟨by simp [ha.1], fun p hp => ?_⟩, fun p q => ?_⟩
  · rw [hr]; split
    · simp [ha.2 x hx]
    · exact ha.2 p hp
  · unfold mt
    rw [hr]
    by_cases e : p = x
    · subst e
      rw [if_pos rfl, rset (by rw [ha.2 _ hx]; exact hy)]
      simp
    · rw [if_neg e, if_neg (fun h => e h.1)]

theorem mt_get {x y : Nat} : get (get a (x : Int)) (y : Int) = mt a x y := by
  rw [get_eq, get_eq, Int.toNat_natCast, Int.toNat_natCast]; rfl

/-- The matrix during `merge_vertices`. -/
def mg (a : Array (Array Int)) (s t i x y : Nat) : Int :=
  if x ≠ y ∧ x = s ∧ y < i then mt a s y + mt a t y else if x ≠ y ∧ y = s ∧ x < i then mt a s x + mt a t x else mt a x y

theorem merge_spec (ha : Mat n a) {s t : Nat} (hs : s < n) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.merge_vertices a (s : Int) (t : Int)
    ⦃⇓ r c => ⌜(Mat n r ∧ ∀ x y, mt r x y = mg a s t n x y) ∧ c = t0 + 1 + 2 * n⌝⦄ := by
  have hn : size a = (n : Int) := congrArg Nat.cast ha.1
  mvcgen [cp.merge_vertices]
  case inv1 => exact ⇓⟨xs, r⟩ c => ⌜(Mat n r ∧ ∀ x y, mt r x y = mg a s t xs.prefix.length x y) ∧
      c = t0 + 1 + n + xs.prefix.length⌝
  case vc1.step.isTrue =>
    rename_i s0 h0 nn pref cur suff hr b s1 hI hc c r1 r2
    obtain ⟨⟨hM, hV⟩, hT⟩ := hI
    dsimp only at hM hV hT
    obtain ⟨rfl, hlt⟩ := range_at hr
    have hlt : pref.length < n := by have : nn = (n : Int) := hn; omega
    have hxs : pref.length ≠ s := by have := of_decide_eq_true hc; omega
    have hc' : c = mt a s pref.length + mt a t pref.length := by simp only [c, mt_get]
    obtain ⟨g1, g2⟩ := mt_set hM hs hlt c
    obtain ⟨g3, g4⟩ := mt_set g1 hlt hs c
    refine ⟨⟨g3, fun x y => ?_⟩, by simp only [List.length_append, List.length_singleton]; omega⟩
    simp only [List.length_append, List.length_singleton]
    refine (g4 x y).trans ?_
    rw [g2, hV, hc']
    unfold mg
    by_cases e1 : x = pref.length ∧ y = s
    · obtain ⟨rfl, rfl⟩ := e1
      rw [if_pos ⟨rfl, rfl⟩, if_neg (fun h => hxs h.2.1), if_pos ⟨hxs, rfl, by omega⟩]
    · rw [if_neg e1]
      by_cases e2 : x = s ∧ y = pref.length
      · obtain ⟨rfl, rfl⟩ := e2
        rw [if_pos ⟨rfl, rfl⟩, if_pos ⟨hxs.symm, rfl, by omega⟩]
      · rw [if_neg e2]
        have q1 : (x ≠ y ∧ x = s ∧ y < pref.length) ↔ (x ≠ y ∧ x = s ∧ y < pref.length + 1) := by omega
        have q2 : (x ≠ y ∧ y = s ∧ x < pref.length) ↔ (x ≠ y ∧ y = s ∧ x < pref.length + 1) := by omega
        simp only [q1, q2]
  case vc2.step.isFalse =>
    rename_i s0 h0 nn pref cur suff hr b s1 hI hc
    obtain ⟨⟨hM, hV⟩, hT⟩ := hI
    dsimp only at hM hV hT
    obtain ⟨rfl, hlt⟩ := range_at hr
    have hxs : pref.length = s := by by_contra e; exact hc (decide_eq_true (by omega))
    refine ⟨⟨hM, fun x y => ?_⟩, by simp only [List.length_append, List.length_singleton]; omega⟩
    simp only [List.length_append, List.length_singleton]
    rw [hV]
    unfold mg
    have e1 : (x ≠ y ∧ x = s ∧ y < pref.length) ↔ (x ≠ y ∧ x = s ∧ y < pref.length + 1) := by omega
    have e2 : (x ≠ y ∧ y = s ∧ x < pref.length) ↔ (x ≠ y ∧ y = s ∧ x < pref.length + 1) := by omega
    simp only [e1, e2]
  case vc3.pre =>
    refine ⟨⟨ha, fun x y => ?_⟩, by have := ha.1; simp; omega⟩
    simp [mg]
  case vc4.post.success =>
    rename_i s0 h0 nn r s1 hI
    have hl : (range 0 nn).length = n := by rw [show nn = (n : Int) from hn]; exact len0 n
    obtain ⟨hI, hT⟩ := hI
    dsimp only at hI hT
    rw [hl] at hI hT
    exact ⟨hI, by omega⟩
  case vc5.post.except => simp

theorem groups_spec (hg : g.size = n) (s t : Int) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.merge_groups g s t
    ⦃⇓ r c => ⌜(r.size = n ∧ ∀ x < n, r[x]! = if g[x]! = t then s else g[x]!) ∧ c = t0 + 1 + 3 * n⌝⦄ := by
  have hn : size g = (n : Int) := size_nat hg
  mvcgen [cp.merge_groups]
  case inv1 => exact ⇓⟨xs, r⟩ c => ⌜(r.size = n ∧ ∀ x < xs.prefix.length, r[x]! = if g[x]! = t then s else g[x]!) ∧
      c = t0 + 1 + n + xs.prefix.length⌝
  case vc1.step =>
    rename_i s0 h0 nn r0 pref cur suff hr b s1 hI r1
    obtain ⟨⟨hM, hV⟩, hT⟩ := hI
    dsimp only at hM hV hT
    obtain ⟨rfl, hlt⟩ := range_at hr
    have hlt : pref.length < n := by have : nn = (n : Int) := hn; omega
    refine ⟨⟨by simp [r1, hM], fun x hx => ?_⟩, by simp only [List.length_append, List.length_singleton]; omega⟩
    simp only [List.length_append, List.length_singleton] at hx
    show (set b _ _)[x]! = _
    rw [rset (by omega)]
    split
    · rename_i c; subst c; simp only [rget, decide_eq_true_eq]
    · exact hV x (by omega)
  case vc2.pre =>
    rename_i s0 h0 nn r0
    have hn : nn = (n : Int) := hn
    exact ⟨⟨by simp [r0, hn, replicate], fun x hx => absurd hx (by simp)⟩, by simp [hn]; omega⟩
  case vc3.post.success =>
    rename_i s0 h0 nn r0 r s1 hI
    have hl : (range 0 nn).length = n := by rw [show nn = (n : Int) from hn]; exact len0 n
    obtain ⟨hI, hT⟩ := hI
    dsimp only at hI hT
    rw [hl] at hI hT
    exact ⟨hI, by rw [hI.1]; omega⟩
  case vc4.post.except => simp

theorem side_spec (hg : g.size = n) (t : Int) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.group_side g t
    ⦃⇓ r c => ⌜(r.size = n ∧ ∀ x < n, r[x]! = if g[x]! = t then 1 else 0) ∧ c = t0 + 1 + 3 * n⌝⦄ := by
  have hn : size g = (n : Int) := size_nat hg
  mvcgen [cp.group_side]
  case inv1 => exact ⇓⟨xs, r⟩ c => ⌜(r.size = n ∧ ∀ x < xs.prefix.length, r[x]! = if g[x]! = t then 1 else 0) ∧
      c = t0 + 1 + n + xs.prefix.length⌝
  case vc1.step =>
    rename_i s0 h0 nn r0 pref cur suff hr b s1 hI r1
    obtain ⟨⟨hM, hV⟩, hT⟩ := hI
    dsimp only at hM hV hT
    obtain ⟨rfl, hlt⟩ := range_at hr
    have hlt : pref.length < n := by have : nn = (n : Int) := hn; omega
    refine ⟨⟨by simp [r1, hM], fun x hx => ?_⟩, by simp only [List.length_append, List.length_singleton]; omega⟩
    simp only [List.length_append, List.length_singleton] at hx
    show (set b _ _)[x]! = _
    rw [rset (by omega)]
    split
    · rename_i c; subst c; simp only [rget, decide_eq_true_eq]
    · exact hV x (by omega)
  case vc2.pre =>
    rename_i s0 h0 nn r0
    have hn : nn = (n : Int) := hn
    exact ⟨⟨by simp [r0, hn, replicate], fun x hx => absurd hx (by simp)⟩, by simp [hn]; omega⟩
  case vc3.post.success =>
    rename_i s0 h0 nn r0 r s1 hI
    have hl : (range 0 nn).length = n := by rw [show nn = (n : Int) from hn]; exact len0 n
    obtain ⟨hI, hT⟩ := hI
    dsimp only at hI hT
    rw [hl] at hI hT
    exact ⟨hI, by rw [hI.1]; omega⟩
  case vc4.post.except => simp

end

section


variable {n m : Nat} {a : Array (Array Int)} {g o fr to_ cost side : Array Int}

/-- The undirected graph of `n` vertices and the edges `fr e -- to e` of weight `cost e`. -/
structure Graph (n m : Nat) (fr to_ cost : Array Int) : Prop where
  hn : 2 ≤ n
  sf : fr.size = m
  st : to_.size = m
  sc : cost.size = m
  bf : Bd n fr
  bt : Bd n to_
  nn : ∀ e < m, 0 ≤ cost[e]!

/-- The weight of the first `i` edges between the two sides of `σ`. -/
def cw (i : Nat) (fr to_ cost : Array Int) (σ : Nat → Bool) : Int :=
  ∑ e ∈ Finset.range i, if σ (vx fr e) ≠ σ (vx to_ e) then wg cost e else 0

/-- The matrix of the first `i` edges. -/
structure WM (n i : Nat) (fr to_ cost : Array Int) (a : Array (Array Int)) : Prop where
  mat : Mat n a
  sym : ∀ x y, mt a x y = mt a y x
  nn : ∀ x y, 0 ≤ mt a x y
  cut : ∀ σ, mcut (mt a) (Finset.range n) σ = cw i fr to_ cost σ

theorem wm_init : WM n 0 fr to_ cost (Cpp.replicate (n : Int) (Cpp.replicate (n : Int) (0 : Int))) := by
  have h : ∀ x y, mt (Cpp.replicate (n : Int) (Cpp.replicate (n : Int) (0 : Int))) x y = 0 := fun x y => by
    unfold mt
    by_cases hx : x < n
    · by_cases hy : y < n <;> simp [replicate, hx, hy]
    · have : (Cpp.replicate (n : Int) (Cpp.replicate (n : Int) (0 : Int)))[x]! = default := by simp [replicate, hx]
      rw [this]; exact getElem!_neg (default : Array Int) y (Nat.not_lt_zero y)
  refine ⟨⟨by simp [replicate], fun x hx => by simp [replicate, hx]⟩, fun x y => by rw [h, h], fun x y => by rw [h], fun σ => ?_⟩
  unfold mcut cw
  simp [h]

theorem matrix_spec (hG : Graph n m fr to_ cost) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.weight_matrix (n : Int) fr to_ cost
    ⦃⇓ a c => ⌜WM n m fr to_ cost a ∧ c = t0 + 1 + 2 * n + n * n + m⌝⦄ := by
  have hm : size cost = (m : Int) := size_nat hG.sc
  mvcgen [cp.weight_matrix]
  case inv1 => exact ⇓⟨xs, a⟩ c => ⌜WM n xs.prefix.length fr to_ cost a ∧
      c = t0 + 1 + 2 * n + n * n + xs.prefix.length⌝
  case vc1.step.isTrue =>
    rename_i s0 h0 mm t1 t2 t3 a0 pref cur suff hr b s hI u v huv a1 a2
    obtain ⟨hW, hT⟩ := hI
    dsimp only at hW hT
    obtain ⟨rfl, hlt⟩ := range_at hr
    have hlt : pref.length < m := by have : mm = (m : Int) := hm; omega
    obtain ⟨u1, u2⟩ := vx_get hG.bf (x := pref.length) (by rw [hG.sf]; exact hlt)
    obtain ⟨v1, v2⟩ := vx_get hG.bt (x := pref.length) (by rw [hG.st]; exact hlt)
    have hu : u = (vx fr pref.length : Int) := by rw [← u1]; exact rget
    have hv : v = (vx to_ pref.length : Int) := by rw [← v1]; exact rget
    generalize hU : vx fr pref.length = U at hu u2
    generalize hV : vx to_ pref.length = V at hv v2
    have hne : U ≠ V := by have := of_decide_eq_true huv; omega
    have hc : get cost (pref.length : Int) = wg cost pref.length := rget
    have hcn : 0 ≤ wg cost pref.length := hG.nn _ hlt
    obtain ⟨g1, g2⟩ := mt_set hW.mat u2 v2 (mt b U V + wg cost pref.length)
    obtain ⟨g3, g4⟩ := mt_set g1 v2 u2 (mt b V U + wg cost pref.length)
    have ea1 : a1 = set b (U : Int) (set (get b (U : Int)) (V : Int) (mt b U V + wg cost pref.length)) := by
      simp only [a1, hu, hv, hc, mt_get]
    have ea2 : a2 = set a1 (V : Int) (set (get a1 (V : Int)) (U : Int) (mt b V U + wg cost pref.length)) := by
      simp only [a2, hu, hv, hc, mt_get]
      rw [ea1, g2, if_neg (fun e => hne e.1.symm)]
    rw [← ea1] at g1 g2 g3 g4
    rw [← ea2] at g3 g4
    have hval : ∀ x y, mt a2 x y = mt b x y + ((if x = U ∧ y = V then wg cost pref.length else 0) +
        if x = V ∧ y = U then wg cost pref.length else 0) := fun x y => by
      rw [g4, g2]
      by_cases c1 : x = V ∧ y = U
      · obtain ⟨rfl, rfl⟩ := c1
        rw [if_pos ⟨rfl, rfl⟩, if_neg (fun e => hne e.1.symm), if_pos ⟨rfl, rfl⟩]; ring
      · rw [if_neg c1, if_neg c1]
        by_cases c2 : x = U ∧ y = V
        · obtain ⟨rfl, rfl⟩ := c2
          rw [if_pos ⟨rfl, rfl⟩, if_pos ⟨rfl, rfl⟩]; ring
        · rw [if_neg c2, if_neg c2]; ring
    refine ⟨⟨g3, fun x y => ?_, fun x y => ?_, fun σ => ?_⟩, by simp only [List.length_append, List.length_singleton]; omega⟩
    · rw [hval, hval, hW.sym x y]
      have e1 : (x = U ∧ y = V) ↔ (y = V ∧ x = U) := and_comm
      have e2 : (x = V ∧ y = U) ↔ (y = U ∧ x = V) := and_comm
      simp only [e1, e2]; ring
    · rw [hval]
      have := hW.nn x y
      split <;> split <;> omega
    · simp only [List.length_append, List.length_singleton]
      rw [mcut_add (a := mt b) (Finset.mem_range.mpr u2) (Finset.mem_range.mpr v2) hne (fun x _ y _ => hval x y) σ, hW.cut]
      unfold cw
      rw [Finset.sum_range_succ, hU, hV]
  case vc2.step.isFalse =>
    rename_i s0 h0 mm t1 t2 t3 a0 pref cur suff hr b s hI u v huv
    obtain ⟨hW, hT⟩ := hI
    dsimp only at hW hT
    obtain ⟨rfl, hlt⟩ := range_at hr
    have he : vx fr pref.length = vx to_ pref.length := by
      have h1 : u = v := by by_contra e; exact huv (decide_eq_true e)
      have h2 : fr[pref.length]! = to_[pref.length]! := by rw [← rget, ← rget]; exact h1
      unfold vx; rw [h2]
    refine ⟨⟨hW.mat, hW.sym, hW.nn, fun σ => ?_⟩, by simp only [List.length_append, List.length_singleton]; omega⟩
    simp only [List.length_append, List.length_singleton]
    rw [hW.cut]
    unfold cw
    rw [Finset.sum_range_succ, he]; simp
  case vc3.pre =>
    rename_i s0 h0 mm t1 t2 t3 a0
    refine ⟨wm_init, ?_⟩
    have : t3.size = n := by simp [t3, t1, replicate]
    simp only [this, t1, t2, Int.toNat_natCast, List.length_nil]
    rw [Nat.mul_add]; omega
  case vc4.post.success =>
    rename_i s0 h0 mm t1 t2 t3 a0 r s1 hI
    have hl : (range 0 mm).length = m := by rw [show mm = (m : Int) from hm]; exact len0 m
    obtain ⟨hI, hT⟩ := hI
    dsimp only at hI hT
    rw [hl] at hI hT
    exact ⟨hI, hT⟩
  case vc5.post.except => simp

/-- The result: `side` divides the vertices into two nonempty parts, and `best`, the weight between them, is the least. -/
def Opt (n m : Nat) (fr to_ cost : Array Int) (best : Int) (side : Array Int) : Prop :=
  side.size = n ∧ (∀ x < n, side[x]! = 0 ∨ side[x]! = 1) ∧ (∃ x < n, side[x]! = 1) ∧ (∃ x < n, side[x]! = 0) ∧
    best = cw m fr to_ cost (fun x => decide (side[x]! = 1)) ∧
    ∀ σ : Nat → Bool, (∃ x < n, ∃ y < n, σ x ≠ σ y) → best ≤ cw m fr to_ cost σ

/-- The cuts of the weight `best` that have been found. -/
def Fd (n m : Nat) (fr to_ cost : Array Int) (best : Int) (side : Array Int) : Prop :=
  side.size = n ∧ (∀ x < n, side[x]! = 0 ∨ side[x]! = 1) ∧ (∃ x < n, side[x]! = 1) ∧ (∃ x < n, side[x]! = 0) ∧
    best = cw m fr to_ cost (fun x => decide (side[x]! = 1))

/-- The state after `i` phases. -/
structure GM (n m : Nat) (fr to_ cost : Array Int) (i : Nat) (a : Array (Array Int)) (g : Array Int) (best : Int)
    (side : Array Int) : Prop where
  mat : Mat n a
  pa : PA n g
  st : St n (cw m fr to_ cost) (vx g) (mt a)
  card : (reps n (vx g)).card + i = n
  fd : i = 0 ∨ Fd n m fr to_ cost best side
  cov : ∀ σ, Sep n (vx g) σ → best ≤ cw m fr to_ cost σ

theorem cw_congr (hG : Graph n m fr to_ cost) (σ τ : Nat → Bool) (h : ∀ x < n, σ x = τ x) :
    cw m fr to_ cost σ = cw m fr to_ cost τ := by
  unfold cw
  refine Finset.sum_congr rfl (fun e he => ?_)
  rw [Finset.mem_range] at he
  rw [h _ (vx_get hG.bf (by rw [hG.sf]; exact he)).2, h _ (vx_get hG.bt (by rw [hG.st]; exact he)).2]

theorem gm_init (hW : WM n m fr to_ cost a) (hg : g.size = n) (h : ∀ x < n, g[x]! = x) (best : Int) (side : Array Int) :
    GM n m fr to_ cost 0 a g best side := by
  have h1 : PA n g := ⟨hg, fun x hx => by rw [h x (by omega)]; omega⟩
  have h2 : ∀ x < n, vx g x = x := fun x hx => (pvx h1 x x).mp (h x hx)
  have h3 : reps n (vx g) = Finset.range n := by
    ext x; rw [mem_reps, Finset.mem_range]; exact ⟨fun e => e.1, fun e => ⟨e, h2 x e⟩⟩
  refine ⟨hW.mat, h1, ⟨fun x hx => by rw [h2 x hx]; exact hx, fun x hx => by rw [h2 x hx, h2 x hx],
    fun x _ y _ => hW.sym x y, fun x _ y _ => hW.nn x y, fun σ => ?_⟩, by rw [h3, Finset.card_range]; rfl, Or.inl rfl,
    fun σ hσ => ?_⟩
  · rw [h3, hW.cut]
    rw [← hW.cut, ← hW.cut]
    exact mcut_congr (fun _ _ _ _ _ => rfl) (fun x hx => by rw [h2 x (Finset.mem_range.mp hx)])
  · obtain ⟨x, hx, y, hy, e1, e2⟩ := hσ
    rw [h2 x hx, h2 y hy] at e1
    exact absurd (by rw [e1]) e2

/-- The number of the vertices in the order. -/
theorem ord_size (hO : Ord n a g o) : o.size = (reps n (vx g)).card := by
  rw [hO.img, Finset.card_image_of_injOn (fun p hp q hq e =>
    hO.inj p (Finset.mem_range.mp hp) q (Finset.mem_range.mp hq) e), Finset.card_range]

/-- One phase. `c` is its cut; the new best is `best'`, `side'`. -/
theorem gm_step (hG : Graph n m fr to_ cost) {i k : Nat} {best best' c : Int} {side' g' : Array Int} {a' : Array (Array Int)}
    (hM : GM n m fr to_ cost i a g best side) (hO : Ord n a g o) (hk : o.size = k + 2)
    (hc : c = ∑ p ∈ Finset.range (k + 1), mt a (vx o p) (vx o (k + 1)))
    (ha : Mat n a' ∧ ∀ x y, mt a' x y = mg a (vx o k) (vx o (k + 1)) n x y)
    (hg : g'.size = n ∧ ∀ x < n, g'[x]! = if g[x]! = (vx o (k + 1) : Int) then (vx o k : Int) else g[x]!)
    (hb : (best' = c ∧ side'.size = n ∧ ∀ x < n, side'[x]! = if g[x]! = (vx o (k + 1) : Int) then 1 else 0) ∨
      (i ≠ 0 ∧ best ≤ c ∧ best' = best ∧ side' = side))
    (hlt : i ≠ 0 → best' ≤ best) : GM n m fr to_ cost (i + 1) a' g' best' side' := by
  have hs := hO.mem k (by omega)
  have ht := hO.mem (k + 1) (by omega)
  have hst : vx o k ≠ vx o (k + 1) := fun e => by have := hO.inj k (by omega) (k + 1) (by omega) e; omega
  have hs' := mem_reps.mp hs
  have ht' := mem_reps.mp ht
  have hPA : PA n g' := by
    refine ⟨hg.1, fun x hx => ?_⟩
    rw [hg.1] at hx
    rw [hg.2 x hx]
    split
    · have := hs'.1; omega
    · exact hM.pa.2 x (by rw [hM.pa.1]; exact hx)
  have hgv : ∀ x < n, vx g' x = if vx g x = vx o (k + 1) then vx o k else vx g x := fun x hx => by
    have e := hg.2 x hx
    show (g'[x]!).toNat = _
    by_cases c : vx g x = vx o (k + 1)
    · rw [if_pos ((pvx hM.pa x _).mpr c)] at e
      rw [e, if_pos c]; rfl
    · rw [if_neg (fun q => c ((pvx hM.pa x _).mp q))] at e
      rw [e, if_neg c]; rfl
  obtain ⟨p1, p2⟩ := phase_cover (g' := vx g') (cw_congr hG) hM.st (by rw [hO.img, hk])
    (fun p hp q hq => hO.inj p (by omega) q (by omega)) (fun j u h1 h2 => hO.ma j u h1 (by omega)) hgv
  rw [← hc] at p1 p2
  obtain ⟨q1, q2⟩ := st_merge (a' := mt a') (cw_congr hG) hM.st hs ht hst hgv (fun x hx y hy => by
    rw [ha.2]; unfold mg
    simp only [hx, hy, and_true])
  have hbc : best' ≤ c := by
    rcases hb with ⟨h, _⟩ | ⟨-, h1, h2, -⟩ <;> omega
  refine ⟨ha.1, hPA, q1, ?_, Or.inr ?_, fun σ hσ => ?_⟩
  · rw [q2, Finset.card_erase_of_mem ht]
    have := hM.card
    have := ord_size hO
    omega
  · rcases hb with ⟨h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩
    · have hval : ∀ x < n, side'[x]! = if vx g x = vx o (k + 1) then 1 else 0 := fun x hx => by
        rw [h3 x hx]; simp only [pvx hM.pa]
      refine ⟨h2, fun x hx => ?_, ⟨_, ht'.1, ?_⟩, ⟨_, hs'.1, ?_⟩, ?_⟩
      · rw [hval x hx]; split <;> simp
      · rw [hval _ ht'.1, if_pos ht'.2]
      · rw [hval _ hs'.1, if_neg (by rw [hs'.2]; exact hst)]
      · rw [h1, ← p1]
        refine cw_congr hG _ _ (fun x hx => ?_)
        rw [hval x hx]
        by_cases e : vx g x = vx o (k + 1) <;> simp [e]
    · rw [h2, h3]
      rcases hM.fd with h | h
      · exact absurd h h0
      · exact h
  · rcases p2 σ hσ with h | h
    · by_cases h0 : i = 0
      · exfalso
        -- no vertices are merged yet
        have hr : reps n (vx g) = Finset.range n :=
          Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [Finset.card_range]; have := hM.card; omega)
        have hid : ∀ x < n, vx g x = x := fun x hx =>
          (mem_reps.mp (by rw [hr]; exact Finset.mem_range.mpr hx)).2
        obtain ⟨x, hx, y, hy, e1, e2⟩ := h
        rw [hid x hx, hid y hy] at e1
        exact e2 (by rw [e1])
      · exact (hlt h0).trans (hM.cov σ h)
    · exact hbc.trans h

theorem gm_end (hG : Graph n m fr to_ cost) {best : Int} (hM : GM n m fr to_ cost (n - 1) a g best side) :
    Opt n m fr to_ cost best side := by
  have hn := hG.hn
  obtain ⟨f1, f2, f3, f4, f5⟩ := hM.fd.resolve_left (by omega)
  refine ⟨f1, f2, f3, f4, f5, fun σ hσ => ?_⟩
  obtain ⟨x, hx, y, hy, e⟩ := hσ
  refine hM.cov σ ⟨x, hx, y, hy, ?_, e⟩
  have h1 : (reps n (vx g)).card ≤ 1 := by have := hM.card; omega
  exact Finset.card_le_one.mp h1 _ (mem_reps.mpr ⟨hM.st.lt x hx, hM.st.idem x hx⟩) _
    (mem_reps.mpr ⟨hM.st.lt y hy, hM.st.idem y hy⟩)

/-- The last two vertices of the order. -/
theorem ord_last {i : Nat} {best : Int} (hM : GM n m fr to_ cost i a g best side) (hO : Ord n a g o) (hi : i + 1 < n) :
    ∃ k, o.size = k + 2 ∧ get o (size o - 2) = (vx o k : Int) ∧ get o (size o - 1) = (vx o (k + 1) : Int) ∧ vx o k < n := by
  have h1 := ord_size hO
  have h2 := hM.card
  obtain ⟨k, hk⟩ : ∃ k, o.size = k + 2 := ⟨o.size - 2, by omega⟩
  have hs : size o = (k : Int) + 2 := by unfold size; rw [hk]; push_cast; rfl
  have g1 := hO.nn k (by omega)
  have g2 := hO.nn (k + 1) (by omega)
  refine ⟨k, hk, ?_, ?_, (mem_reps.mp (hO.mem k (by omega))).1⟩
  · rw [hs, show (k : Int) + 2 - 2 = (k : Int) by omega, rget]; unfold vx; omega
  · rw [hs, show (k : Int) + 2 - 1 = ((k + 1 : Nat) : Int) by omega, rget]; unfold vx; omega

theorem global_min_cut_spec (hG : Graph n m fr to_ cost) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.global_min_cut (n : Int) fr to_ cost
    ⦃⇓ r c => ⌜Opt n m fr to_ cost r.1 r.2 ∧ c ≤ t0 + 2 + 5 * n + n * n + m + (n - 1) * (2 * (n * n) + 14 * n + 5)⌝⦄ := by
  have h0 := fun (t0 : Nat) => matrix_spec hG t0
  have h1 := fun (a : Array (Array Int)) (g : Array Int) (h : PA n g) (t0 : Nat) => order_spec (a := a) h t0
  have h2 := fun (a : Array (Array Int)) (o : Array Int) (h : o.size = o.size - 1 + 1) (t0 : Nat) => last_spec (a := a) h t0
  have h3 := fun (a : Array (Array Int)) (s t : Int) (hs : Mat n a ∧ s = s.toNat ∧ t = t.toNat ∧ s.toNat < n) (t0 : Nat) => by
    have := merge_spec hs.1 (s := s.toNat) (t := t.toNat) hs.2.2.2 t0
    rwa [← hs.2.1, ← hs.2.2.1] at this
  have h4 := fun (g : Array Int) (h : g.size = n) (s t : Int) (t0 : Nat) => groups_spec h s t t0
  have h5 := fun (g : Array Int) (h : g.size = n) (t : Int) (t0 : Nat) => side_spec h t t0
  mvcgen [cp.global_min_cut, h0, h1, h2, h3, h4, h5]
  case inv1 =>
    rename_i s0 h0' nn a0 sa hA g0
    exact ⇓⟨xs, g⟩ c => ⌜(g.size = n ∧ ∀ x < xs.prefix.length, g[x]! = x) ∧ c = sa + n + xs.prefix.length⌝
  case inv2 =>
    exact ⇓⟨xs, a, g, best, side⟩ c => ⌜GM n m fr to_ cost xs.prefix.length a g best side ∧
      c ≤ t0 + 2 + 5 * n + n * n + m + xs.prefix.length * (2 * (n * n) + 14 * n + 5)⌝
  case vc1.step =>
    rename_i s0 h0' nn a0 sa hA g0 pref cur suff hr b s hI g1
    obtain ⟨⟨hM, hV⟩, hT⟩ := hI
    dsimp only at hM hV hT
    obtain ⟨rfl, hlt⟩ := range_at hr
    have hlt : pref.length < n := hlt
    refine ⟨⟨by simp [g1, hM], fun x hx => ?_⟩, by simp only [List.length_append, List.length_singleton]; omega⟩
    simp only [List.length_append, List.length_singleton] at hx
    show (set b _ _)[x]! = _
    rw [rset (by omega)]
    split
    · rename_i c; rw [c]
    · exact hV x (by omega)
  case vc2.post.success.pre =>
    rename_i s0 h0' nn a0 sa hA g0
    exact ⟨⟨by simp [g0, nn, replicate], fun x hx => absurd hx (by simp)⟩, by simp [nn]⟩
  case vc3.h =>
    rename_i s0 h0' nn a0 sa hA g0 g1 sb hB side0 pref cur suff hr b a x1 g x2 best side s hI
    have hM : GM n m fr to_ cost pref.length a g best side := hI.1
    exact hM.pa
  case vc4.h =>
    rename_i s0 h0' nn a0 sa hA g0 g1 sb hB side0 pref cur suff hr b a x1 g x2 best side s hI o k sv tv so hO
    have hM : GM n m fr to_ cost pref.length a g best side := hI.1
    obtain ⟨-, hlt⟩ := range_at hr
    have hlt : pref.length < ((n : Int) - 1).toNat := hlt
    obtain ⟨k', hk', -⟩ := ord_last hM hO.1 (by omega)
    omega
  case vc5.h =>
    rename_i s0 h0' nn a0 sa hA g0 g1 sb hB side0 pref cur suff hr b a x1 g x2 best side s hI o k sv tv so hO cv jp hif sc hc
    have hM : GM n m fr to_ cost pref.length a g best side := hI.1
    exact hM.pa.1
  case vc6.hs =>
    rename_i s0 h0' nn a0 sa hA g0 g1 sb hB side0 pref cur suff hr b a x1 g x2 best side s hI o k sv tv so hO cv jp hif sc hc sr s5 hsr
    have hM : GM n m fr to_ cost pref.length a g best side := hI.1
    obtain ⟨-, hlt⟩ := range_at hr
    have hlt : pref.length < ((n : Int) - 1).toNat := hlt
    obtain ⟨k', hk', e1, e2, e3⟩ := ord_last hM hO.1 (by omega)
    have e1 : sv = (vx o k' : Int) := e1
    have e2 : tv = (vx o (k' + 1) : Int) := e2
    exact ⟨hM.mat, by omega, by omega, by omega⟩
  case vc7.h =>
    rename_i s0 h0' nn a0 sa hA g0 g1 sb hB side0 pref cur suff hr b a x1 g x2 best side s hI o k sv tv so hO cv jp hif sc hc sr s5 hsr am s6 ham
    have hM : GM n m fr to_ cost pref.length a g best side := hI.1
    exact hM.pa.1
  case vc8.step.post.success.post.success.isTrue.post.success.post.success.post.success =>
    rename_i s0 h0' nn a0 sa hA g0 g1 sb hB side0 pref cur suff hr b a x1 g x2 best side s hI o k sv tv so hO cv jp hif sc hc sr s5 hsr am s6 ham gm s7 hgm
    have hM : GM n m fr to_ cost pref.length a g best side := hI.1
    have hT : s ≤ t0 + 2 + 5 * n + n * n + m + pref.length * (2 * (n * n) + 14 * n + 5) := hI.2
    have hn2 := hG.hn
    obtain ⟨rfl, hlt⟩ := range_at hr
    have hlt : pref.length < ((n : Int) - 1).toNat := hlt
    obtain ⟨k', hk', e1, e2, e3⟩ := ord_last hM hO.1 (by omega)
    have e1 : sv = (vx o k' : Int) := e1
    have e2 : tv = (vx o (k' + 1) : Int) := e2
    have hcv : cv = ∑ p ∈ Finset.range (k' + 1), mt a (vx o p) (vx o (k' + 1)) := by
      have := hc.1
      rw [hk'] at this
      exact this
    have ham1 := ham.1
    rw [show sv.toNat = vx o k' by omega, show tv.toNat = vx o (k' + 1) by omega] at ham1
    have hgm1 := hgm.1
    rw [e1, e2] at hgm1
    have hsr1 := hsr.1
    rw [e2] at hsr1
    have hN := gm_step hG hM hO.1 hk' hcv ham1 hgm1 (Or.inl ⟨rfl, hsr1⟩) (fun h0 => by
      rcases Bool.or_eq_true _ _ |>.mp hif with h | h
      · have := of_decide_eq_true h; omega
      · have : cv < best := of_decide_eq_true h
        omega)
    refine ⟨?_, ?_⟩
    · simp only [List.length_append, List.length_singleton]; exact hN
    · simp only [List.length_append, List.length_singleton]
      rw [Nat.add_mul, Nat.one_mul]
      have h1 := hO.2
      have h2 := hc.2
      have h3 := ham.2
      have h4 := hgm.2
      have h6 := hO.1.so
      have h5 := hsr.2
      omega
  case vc9.hs =>
    rename_i s0 h0' nn a0 sa hA g0 g1 sb hB side0 pref cur suff hr b a x1 g x2 best side s hI o k sv tv so hO cv jp hif sc hc
    have hM : GM n m fr to_ cost pref.length a g best side := hI.1
    obtain ⟨-, hlt⟩ := range_at hr
    have hlt : pref.length < ((n : Int) - 1).toNat := hlt
    obtain ⟨k', hk', e1, e2, e3⟩ := ord_last hM hO.1 (by omega)
    have e1 : sv = (vx o k' : Int) := e1
    have e2 : tv = (vx o (k' + 1) : Int) := e2
    exact ⟨hM.mat, by omega, by omega, by omega⟩
  case vc10.h =>
    rename_i s0 h0' nn a0 sa hA g0 g1 sb hB side0 pref cur suff hr b a x1 g x2 best side s hI o k sv tv so hO cv jp hif sc hc am s6 ham
    have hM : GM n m fr to_ cost pref.length a g best side := hI.1
    exact hM.pa.1
  case vc11.step.post.success.post.success.isFalse.post.success.post.success =>
    rename_i s0 h0' nn a0 sa hA g0 g1 sb hB side0 pref cur suff hr b a x1 g x2 best side s hI o k sv tv so hO cv jp hif sc hc am s6 ham gm s7 hgm
    have hM : GM n m fr to_ cost pref.length a g best side := hI.1
    have hT : s ≤ t0 + 2 + 5 * n + n * n + m + pref.length * (2 * (n * n) + 14 * n + 5) := hI.2
    have hn2 := hG.hn
    obtain ⟨rfl, hlt⟩ := range_at hr
    have hlt : pref.length < ((n : Int) - 1).toNat := hlt
    obtain ⟨k', hk', e1, e2, e3⟩ := ord_last hM hO.1 (by omega)
    have e1 : sv = (vx o k' : Int) := e1
    have e2 : tv = (vx o (k' + 1) : Int) := e2
    have hcv : cv = ∑ p ∈ Finset.range (k' + 1), mt a (vx o p) (vx o (k' + 1)) := by
      have := hc.1
      rw [hk'] at this
      exact this
    have ham1 := ham.1
    rw [show sv.toNat = vx o k' by omega, show tv.toNat = vx o (k' + 1) by omega] at ham1
    have hgm1 := hgm.1
    rw [e1, e2] at hgm1
    have hif1 : ¬ (pref.length : Int) = 0 := fun h => hif (Bool.or_eq_true _ _ |>.mpr (Or.inl (decide_eq_true h)))
    have hif2 : ¬ cv < best := fun h => hif (Bool.or_eq_true _ _ |>.mpr (Or.inr (decide_eq_true h)))
    have hN := gm_step hG hM hO.1 hk' hcv ham1 hgm1 (Or.inr ⟨by omega, by omega, rfl, rfl⟩) (fun _ => le_refl _)
    refine ⟨?_, ?_⟩
    · simp only [List.length_append, List.length_singleton]; exact hN
    · simp only [List.length_append, List.length_singleton]
      rw [Nat.add_mul, Nat.one_mul]
      have h1 := hO.2
      have h2 := hc.2
      have h3 := ham.2
      have h4 := hgm.2
      have h6 := hO.1.so
      omega
  case vc12.post.success.post.success.pre =>
    rename_i s0 h0' nn a0 sa hA g0 g1 sb hB side0
    obtain ⟨⟨i1, i2⟩, hT⟩ := hB
    have hl : (range 0 nn).length = n := len0 n
    dsimp only at i1 i2 hT
    rw [hl] at i2 hT
    refine ⟨gm_init hA.1 i1 i2 _ _, ?_⟩
    have h1 := hA.2
    have : nn.toNat = n := Int.toNat_natCast n
    simp only [List.length_nil, Nat.zero_mul, this]
    omega
  case vc13.post.success.post.success.post.success =>
    rename_i s0 h0' nn a0 sa hA g0 g1 sb hB side0 rr x1 x2 best side res s hI
    have hl : (range 0 (nn - 1)).length = n - 1 := by simp [range, nn]
    obtain ⟨hI, hT⟩ := hI
    dsimp only at hI hT
    rw [hl] at hI hT
    exact ⟨gm_end hG hI, hT⟩
  all_goals simp

end

end Proofs.Cpp.GlobalMinCut
