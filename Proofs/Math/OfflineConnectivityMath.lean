import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Ring
import Mathlib.Logic.Relation

/-! # Offline dynamic connectivity (the mathematics of `cp::OfflineDynamicConnectivity`)

A call is `(kind, u, v)`, with `kind = 0` (add), `1` (erase) or `2` (same). `mult ops x y` is the number of the edges
`{x, y}` after the calls `ops`, and `Connected ops` the connectivity of that graph.

The nodes of the segment tree with `2 ^ H` leaves are `1, ..., 2 ^ (H + 1) - 1`. The nodes above the leaf `t` are
`(2 ^ H + t) / 2 ^ j`, `j ≤ H`. -/

open Relation

namespace Proofs.Math.OfflineConnectivity

/-- The effect of a call on the number of the edges `{x, y}`. -/
def delta (o : Int × Nat × Nat) (x y : Nat) : Int :=
  if (o.2 = (x, y) ∨ o.2 = (y, x)) then (if o.1 = 0 then 1 else if o.1 = 1 then -1 else 0) else 0

/-- The number of the edges `{x, y}` after the calls `ops`. -/
def mult (ops : List (Int × Nat × Nat)) (x y : Nat) : Int := (ops.map (fun o => delta o x y)).sum

/-- `x` and `y` are connected after the calls `ops`. -/
def Connected (ops : List (Int × Nat × Nat)) (x y : Nat) : Prop := EqvGen (fun a b => 0 < mult ops a b) x y

open Classical in
/-- The answers of the queries. -/
noncomputable def answers (ops : List (Int × Nat × Nat)) : List Bool :=
  ((List.range ops.length).filter (fun t => ops[t]!.1 = 2)).map
    (fun t => decide (Connected (ops.take t) ops[t]!.2.1 ops[t]!.2.2))

theorem eqv_le {R S : Nat → Nat → Prop} (h : ∀ x y, R x y → EqvGen S x y) {x y : Nat} (hR : EqvGen R x y) :
    EqvGen S x y := by
  induction hR with
  | rel x y hxy => exact h x y hxy
  | refl x => exact EqvGen.refl x
  | symm x y _ ih => exact EqvGen.symm _ _ ih
  | trans x y z _ _ ih1 ih2 => exact EqvGen.trans _ _ _ ih1 ih2

theorem eqv_congr {R S : Nat → Nat → Prop} (h : ∀ x y, R x y → EqvGen S x y) (h' : ∀ x y, S x y → EqvGen R x y)
    (x y : Nat) : EqvGen R x y ↔ EqvGen S x y := ⟨eqv_le h, eqv_le h'⟩

/-! ## The number of the edges and the first calls with the same vertices -/

/-- The number of the edges with the first call `e`, from the calls `0, ..., t - 1` (`id j`: the first call). -/
def cntN (w : Nat → Int) (id : Nat → Nat) (t e : Nat) : Int := ∑ j ∈ Finset.range t, if id j = e then w j else 0

theorem cntN_succ (w : Nat → Int) (id : Nat → Nat) (t e : Nat) :
    cntN w id (t + 1) e = cntN w id t e + if id t = e then w t else 0 := Finset.sum_range_succ _ _

/-- The weight of a call. -/
def wt (k : Int) : Int := if k = 0 then 1 else if k = 1 then -1 else 0

/-- `a ≤ b`: the vertices of the calls, `id`: the first calls with the same vertices. -/
structure Ids (ops : List (Int × Nat × Nat)) (a b id : Nat → Nat) : Prop where
  ha : ∀ i < ops.length, a i = min ops[i]!.2.1 ops[i]!.2.2
  hb : ∀ i < ops.length, b i = max ops[i]!.2.1 ops[i]!.2.2
  le : ∀ i < ops.length, id i ≤ i
  key : ∀ i < ops.length, a (id i) = a i ∧ b (id i) = b i
  eq : ∀ i < ops.length, ∀ j < ops.length, a i = a j → b i = b j → id i = id j

theorem mult_take (ops : List (Int × Nat × Nat)) (t : Nat) (ht : t ≤ ops.length) (x y : Nat) :
    mult (ops.take t) x y = ∑ j ∈ Finset.range t, delta ops[j]! x y := by
  induction t with
  | zero => simp [mult]
  | succ t ih =>
    have := ih (by omega)
    rw [Finset.sum_range_succ, ← this, List.take_succ, List.getElem?_eq_getElem (by omega)]
    rw [getElem!_pos ops t (by omega)]
    simp only [mult, List.map_append, List.sum_append, Option.toList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]

theorem mult_id {ops : List (Int × Nat × Nat)} {a b id : Nat → Nat} (h : Ids ops a b id) {t e : Nat}
    (ht : t ≤ ops.length) (he : e < ops.length) (hid : id e = e) :
    mult (ops.take t) (a e) (b e) = cntN (fun j => wt ops[j]!.1) id t e := by
  rw [mult_take ops t ht]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hj : j < ops.length := by have := Finset.mem_range.mp hj; omega
  have hA := h.ha j hj
  have hB := h.hb j hj
  have hA' := h.ha e he
  have hB' := h.hb e he
  have h1 : (ops[j]!.2 = (a e, b e) ∨ ops[j]!.2 = (b e, a e)) ↔ id j = e := by
    constructor
    · intro hc
      rw [← hid]
      apply h.eq j hj e he
      · rcases hc with hc | hc <;> rw [hA, hc] <;> simp only [hA', hB'] <;> omega
      · rcases hc with hc | hc <;> rw [hB, hc] <;> simp only [hA', hB'] <;> omega
    · intro hc
      have hk := h.key j hj
      rw [hc, hA, hB] at hk
      rw [hk.1, hk.2]
      rcases Nat.le_total ops[j]!.2.1 ops[j]!.2.2 with c | c
      · left; rw [Nat.min_eq_left c, Nat.max_eq_right c]
      · right; rw [Nat.min_eq_right c, Nat.max_eq_left c]
  unfold delta wt
  rw [if_congr h1 rfl rfl]

theorem delta_symm (o : Int × Nat × Nat) (x y : Nat) : delta o x y = delta o y x := by
  unfold delta; rw [if_congr Or.comm rfl rfl]

theorem mult_symm (ops : List (Int × Nat × Nat)) (x y : Nat) : mult ops x y = mult ops y x := by
  unfold mult; congr 1; exact List.map_congr_left (fun o _ => delta_symm o x y)

/-- The connectivity in terms of the first calls. -/
theorem connected_iff {ops : List (Int × Nat × Nat)} {a b id : Nat → Nat} (h : Ids ops a b id) {t : Nat}
    (ht : t ≤ ops.length) (x y : Nat) : Connected (ops.take t) x y ↔
      EqvGen (fun x y => ∃ e < ops.length, 0 < cntN (fun j => wt ops[j]!.1) id t e ∧ x = a e ∧ y = b e) x y := by
  refine eqv_congr (fun x y hxy => ?_) (fun x y hxy => ?_) x y
  · have : ∃ j ∈ Finset.range t, 0 < delta ops[j]! x y := by
      by_contra hc
      push Not at hc
      rw [mult_take ops t ht] at hxy
      exact absurd (Finset.sum_nonpos hc) (by omega)
    obtain ⟨j, hj, hp⟩ := this
    have hj : j < ops.length := by have := Finset.mem_range.mp hj; omega
    have hm : ops[j]!.2 = (x, y) ∨ ops[j]!.2 = (y, x) := by
      by_contra hc; unfold delta at hp; rw [if_neg hc] at hp; omega
    have hle := h.le j hj
    have hk := h.key j hj
    have hid : id (id j) = id j := (h.eq (id j) (by omega) j hj hk.1 hk.2)
    have hm2 := mult_id h ht (show id j < ops.length by omega) hid
    rw [hk.1, hk.2, h.ha j hj, h.hb j hj] at hm2
    have main : EqvGen (fun x y => ∃ e < ops.length, 0 < cntN (fun j => wt ops[j]!.1) id t e ∧ x = a e ∧ y = b e)
        (min x y) (max x y) := by
      refine EqvGen.rel _ _ ⟨id j, by omega, ?_, ?_, ?_⟩
      · rw [← hm2]
        rcases hm with hm | hm <;> rw [hm] <;> simp only <;>
          rcases Nat.le_total x y with c | c <;>
          simp only [Nat.min_eq_left c, Nat.max_eq_right c, Nat.min_eq_right c, Nat.max_eq_left c] <;>
          first | exact hxy | (rw [mult_symm]; exact hxy)
      · rw [hk.1, h.ha j hj]; rcases hm with hm | hm <;> rw [hm]
        exact Nat.min_comm _ _
      · rw [hk.2, h.hb j hj]; rcases hm with hm | hm <;> rw [hm]
        exact Nat.max_comm _ _
    rcases Nat.le_total x y with c | c
    · rw [Nat.min_eq_left c, Nat.max_eq_right c] at main; exact main
    · rw [Nat.min_eq_right c, Nat.max_eq_left c] at main; exact EqvGen.symm _ _ main
  · obtain ⟨e, he, hp, rfl, rfl⟩ := hxy
    have hid : id e = e := by
      have : ∃ j ∈ Finset.range t, 0 < (if id j = e then wt ops[j]!.1 else 0) := by
        by_contra hc
        push Not at hc
        exact absurd (Finset.sum_nonpos hc) (by unfold cntN at hp; exact not_le.mpr hp)
      obtain ⟨j, hj, hp⟩ := this
      have hj : j < ops.length := by have := Finset.mem_range.mp hj; omega
      have hje : id j = e := by by_contra hc; rw [if_neg hc] at hp; omega
      have hk := h.key j hj
      rw [hje] at hk
      rw [h.eq e he j hj hk.1 hk.2, hje]
    exact EqvGen.rel _ _ (by rw [mult_id h ht he hid]; exact hp)

/-! ## The lifetimes -/

/-- After the calls `0, ..., t - 1`: `C e τ` if the closed lifetimes of `e` contain `τ`, `cnt` the numbers of the edges
and `since` the beginnings of the open lifetimes. -/
def LI (w : Nat → Int) (id : Nat → Nat) (q t : Nat) (C : Nat → Nat → Prop) (cnt since : Nat → Int) : Prop :=
  (∀ e < q, cnt e = cntN w id t e) ∧ (∀ e < q, 0 ≤ since e ∧ since e ≤ t) ∧
  (∀ e < q, ∀ τ < t, (C e τ ∨ (0 < cnt e ∧ since e ≤ τ)) ↔ 0 < cntN w id (τ + 1) e) ∧
  ∀ e < q, ∀ τ < q, t ≤ τ → ¬ C e τ

theorem li_step {w : Nat → Int} {id : Nat → Nat} {q t : Nat} {C C' : Nat → Nat → Prop} {cnt since cnt' since' : Nat → Int}
    (h : LI w id q t C cnt since) (ht : t < q)
    (hcnt : ∀ e < q, cnt' e = if e = id t then cnt e + w t else cnt e)
    (hsince : ∀ e < q, since' e = if e = id t ∧ w t = 1 ∧ cnt e = 0 then (t : Int) else since e)
    (hw : w t = 0 ∨ w t = 1 ∨ w t = -1)
    (hC : ∀ e < q, ∀ τ < q, (C' e τ ↔ C e τ ∨ (e = id t ∧ w t = -1 ∧ cnt e = 1 ∧ since e ≤ τ ∧ τ < t))) :
    LI w id q (t + 1) C' cnt' since' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have g1 : ∀ e < q, cnt' e = cntN w id (t + 1) e := fun e he => by
    rw [hcnt e he, cntN_succ, ← h1 e he]
    by_cases c : e = id t
    · rw [if_pos c, if_pos c.symm]
    · rw [if_neg c, if_neg (fun hc => c hc.symm), add_zero]
  refine ⟨g1, fun e he => ?_, fun e he τ hτ => ?_, fun e he τ hτ htτ => ?_⟩
  · have := h2 e he
    rw [hsince e he]; split <;> constructor <;> push_cast <;> omega
  · rw [hC e he τ (by omega)]
    have h2 := h2 e he
    by_cases ce : τ = t
    · subst ce
      rw [← g1 e he]
      have := h4 e he τ ht (le_refl _)
      rw [hsince e he, hcnt e he]
      by_cases c : e = id τ
      · simp only [c] at *
        rcases hw with hw | hw | hw <;> simp only [hw] at * <;> simp only [this, false_or] <;> split_ifs <;> omega
      · simp only [c, if_false, false_and, or_false] at *
        simp only [this, false_or]; omega
    · have h3 := h3 e he τ (by omega)
      rw [← h3, hsince e he, hcnt e he]
      by_cases c : e = id t
      · simp only [c] at *
        rcases hw with hw | hw | hw <;> simp only [hw] at * <;> split_ifs <;>
          by_cases hh : C (id t) τ <;> simp only [hh, true_or, false_or] <;> first | omega | (simp only [true_and, false_and, false_or] at *; omega)
      · simp only [c, if_false, false_and, or_false]
  · rw [hC e he τ hτ]
    have := h4 e he τ hτ (by omega)
    rintro (hc | hc)
    · exact this hc
    · omega

/-! ## The nodes above a leaf -/

theorem level_lt {H s s' i j v : Nat} (hs : 2 ^ H ≤ s) (hs' : s' < 2 ^ (H + 1)) (h : s / 2 ^ i = v)
    (h' : s' / 2 ^ j = v) (hj : j ≤ H) (hij : i < j) : False := by
  have h1 : v * 2 ^ j ≤ s' := by rw [← h']; exact Nat.div_mul_le_self _ _
  have h2 : 2 ^ (H - i) ≤ v := by
    rw [← h, Nat.le_div_iff_mul_le (Nat.two_pow_pos i), ← pow_add]
    rw [show H - i + i = H by omega]; exact hs
  have h3 : 2 ^ (H - i) * 2 ^ j ≤ v * 2 ^ j := Nat.mul_le_mul_right _ h2
  rw [← pow_add] at h3
  have h4 : 2 ^ (H + 1) ≤ 2 ^ (H - i + j) := Nat.pow_le_pow_right (by omega) (by omega)
  omega

theorem level_eq {H s s' i j v : Nat} (hs : 2 ^ H ≤ s ∧ s < 2 ^ (H + 1)) (hs' : 2 ^ H ≤ s' ∧ s' < 2 ^ (H + 1))
    (h : s / 2 ^ i = v) (h' : s' / 2 ^ j = v) (hi : i ≤ H) (hj : j ≤ H) : i = j := by
  rcases Nat.lt_trichotomy i j with c | c | c
  · exact (level_lt hs.1 hs'.2 h h' hj c).elim
  · exact c
  · exact (level_lt hs'.1 hs.2 h' h hi c).elim

/-- `v`, a node of the height `i`, is above the leaf of `s`. -/
theorem at_level {H s i v : Nat} (hs : 2 ^ H ≤ s ∧ s < 2 ^ (H + 1)) (hi : i ≤ H) (h1 : 2 ^ H ≤ v * 2 ^ i)
    (h2 : (v + 1) * 2 ^ i ≤ 2 ^ (H + 1)) : (∃ j ≤ H, s / 2 ^ j = v) ↔ s / 2 ^ i = v := by
  constructor
  · rintro ⟨j, hj, hv⟩
    have hp := Nat.two_pow_pos i
    have := level_eq (s' := v * 2 ^ i) hs ⟨h1, by rw [Nat.add_mul] at h2; omega⟩ hv (Nat.mul_div_cancel _ hp) hj hi
    rw [← this]; exact hv
  · exact fun h => ⟨i, hi, h⟩

theorem pred_div {t k i H : Nat} (h : ¬ 2 ^ (k + 1) ∣ t) (hi : k < i) (hiH : i ≤ H) :
    (2 ^ H + t) / 2 ^ i = (2 ^ H + (t - 1)) / 2 ^ i := by
  have h0 : t ≠ 0 := by rintro rfl; exact h (dvd_zero _)
  obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
  rw [Nat.add_sub_cancel, ← Nat.add_assoc, Nat.succ_div, if_neg, add_zero]
  intro hc
  apply h
  have h1 : 2 ^ i ∣ u + 1 := by
    rw [Nat.add_assoc] at hc
    exact (Nat.dvd_add_right (pow_dvd_pow 2 hiH)).mp hc
  exact dvd_trans (pow_dvd_pow 2 hi) h1

/-- The node `v` is entered at one of the leaves `0, ..., t - 1`. -/
def Visited (H t v : Nat) : Prop := ∃ τ < t, ∃ j ≤ H, 2 ^ j ∣ τ ∧ (2 ^ H + τ) / 2 ^ j = v

open Classical in
/-- The total of `f` over the nodes entered at the leaves `0, ..., t - 1`. -/
noncomputable def visits (f : Nat → Nat) (H t : Nat) : Nat :=
  ∑ v ∈ Finset.range (2 ^ (H + 1)), if Visited H t v then f v else 0

theorem visits_le (f : Nat → Nat) (H t : Nat) : visits f H t ≤ ∑ v ∈ Finset.range (2 ^ (H + 1)), f v :=
  Finset.sum_le_sum (fun v _ => by split <;> omega)

theorem visits_step (f : Nat → Nat) {H t k : Nat} (ht : t < 2 ^ H) (hk : k ≤ H) (hd : 2 ^ k ∣ t) :
    visits f H t + ∑ j ∈ Finset.range (k + 1), f ((2 ^ H + t) / 2 ^ j) ≤ visits f H (t + 1) := by
  classical
  have hp : 2 ^ (H + 1) = 2 * 2 ^ H := by rw [pow_succ]; ring
  have hr : ∀ τ ≤ t, 2 ^ H ≤ 2 ^ H + τ ∧ 2 ^ H + τ < 2 ^ (H + 1) := fun τ h => by omega
  have hdvd : ∀ τ j, j ≤ H → 2 ^ j ∣ τ → 2 ^ j ∣ 2 ^ H + τ := fun τ j h1 h2 => Nat.dvd_add (pow_dvd_pow 2 h1) h2
  have hinj : Set.InjOn (fun j => (2 ^ H + t) / 2 ^ j) (Finset.range (k + 1) : Finset Nat) := fun i hi j hj he => by
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    exact level_eq (hr t (le_refl _)) (hr t (le_refl _)) he rfl (by omega) (by omega)
  rw [← Finset.sum_image (f := f) hinj]
  unfold visits
  have hsub : (Finset.range (k + 1)).image (fun j => (2 ^ H + t) / 2 ^ j) ⊆ Finset.range (2 ^ (H + 1)) := fun v hv => by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_range.mpr (lt_of_le_of_lt (Nat.div_le_self _ _) (hr t (le_refl _)).2)
  have e : ∑ v ∈ (Finset.range (k + 1)).image (fun j => (2 ^ H + t) / 2 ^ j), f v =
      ∑ v ∈ Finset.range (2 ^ (H + 1)), if v ∈ (Finset.range (k + 1)).image (fun j => (2 ^ H + t) / 2 ^ j) then f v else 0 := by
    rw [← Finset.sum_filter]
    congr 1
    ext v
    simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨hsub h, h⟩, fun h => h.2⟩
  rw [e, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun v _ => ?_)
  by_cases hm : v ∈ (Finset.range (k + 1)).image (fun j => (2 ^ H + t) / 2 ^ j)
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hm
    have hj := Finset.mem_range.mp hj
    have hjt : 2 ^ j ∣ t := dvd_trans (pow_dvd_pow 2 (by omega)) hd
    have hn : ¬ Visited H t ((2 ^ H + t) / 2 ^ j) := by
      rintro ⟨τ, hτ, i, hi, hdi, he⟩
      have := level_eq (hr τ (by omega)) (hr t (le_refl _)) he rfl hi (by omega)
      subst this
      have h1 := Nat.div_mul_cancel (hdvd τ i hi hdi)
      have h2 := Nat.div_mul_cancel (hdvd t i hi hjt)
      rw [he, h2] at h1
      omega
    rw [if_pos hm, if_neg hn, if_pos ⟨t, by omega, j, by omega, hjt, rfl⟩]
    omega
  · rw [if_neg hm, add_zero]
    by_cases hv : Visited H t v
    · obtain ⟨τ, hτ, r⟩ := hv
      rw [if_pos ⟨τ, hτ, r⟩, if_pos ⟨τ, by omega, r⟩]
    · rw [if_neg hv]; exact Nat.zero_le _

end Proofs.Math.OfflineConnectivity
