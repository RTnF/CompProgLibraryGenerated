import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.List.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-! # Eulerian trails (library/graph/eulerian_trail.hpp)

Arc `i` goes from `fr i` to `tr i` and uses the edge `i / k`. `Inv` is the invariant of Hierholzer's algorithm: the
stack `F` (bottom first) and the output `O` (latest first) are chains of arcs, `F ++ O` holds every used edge once, and
the unused edges are balanced between the top of the stack and the start `t` of the output chain. `BalSys` lists what
the algorithm needs of that balance: when the walk is stuck at the top, the top is `t`, so popping it extends the
output chain. -/

namespace Proofs.EulerMath

open Finset

/-- `vs`, `es` is a walk over `vs` using each of the edges `0 .. m - 1` exactly once; `Arc e u w`: the edge `e` can be
walked from `u` to `w`. -/
def IsTrail (Arc : Nat → Nat → Nat → Prop) (n m : Nat) (vs es : List Nat) : Prop :=
  vs.length = es.length + 1 ∧ (∀ v ∈ vs, v < n) ∧ es.Perm (List.range m) ∧
    ∀ j < es.length, Arc es[j]! vs[j]! vs[j + 1]!

section Hierholzer

variable (k A : Nat) (fr tr : Nat → Nat)

/-- Some arc walks the edge `e` from `u` to `w`. -/
def ArcOf (e u w : Nat) : Prop := ∃ i < A, i / k = e ∧ fr i = u ∧ tr i = w

/-- `q` can follow `p` in a walk of (vertex, edge by which it was entered). -/
def Nx (p q : Nat × Int) : Prop := ∃ i < A, ((i / k : Nat) : Int) = q.2 ∧ fr i = p.1 ∧ tr i = q.1

/-- What the algorithm needs of the balance `Bal U a t`: "the edges outside `U` are balanced, but for a walk from `a`
to `t`". -/
structure BalSys (Bal : (Nat → Prop) → Nat → Nat → Prop) : Prop where
  adv : ∀ U i t, i < A → ¬ U (i / k) → Bal U (fr i) t → Bal (fun e => U e ∨ e = i / k) (tr i) t
  stuck : ∀ U a t, Bal U a t → (∀ i < A, fr i = a → U (i / k)) → a = t
  refl : ∀ U a b, Bal U a a → Bal U b b
  twin : ∀ i j, i < A → j < A → i / k = j / k → tr j = tr i ∨ tr j = fr i

structure Inv (Bal : (Nat → Prop) → Nat → Nat → Prop) (n s : Nat) (U : Nat → Prop) (it : Nat → Int)
    (F O : List (Nat × Int)) : Prop where
  chF : List.IsChain (Nx k A fr tr) F
  chO : List.IsChain (Nx k A fr tr) O
  hd : (F ++ O).head? = some (s, -1)
  nd : ((F ++ O).map Prod.snd).Nodup
  mem : ∀ p ∈ F ++ O, p.2 = -1 ∨ ∃ e : Nat, p.2 = e ∧ e < A / k ∧ U e
  us : ∀ e, U e → (e : Int) ∈ (F ++ O).map Prod.snd
  ver : ∀ p ∈ F ++ O, p.1 < n
  bal : ∀ x ∈ F.getLast?, ∃ t, Bal U x.1 t ∧ ∀ q ∈ O.head?, Nx k A fr tr (t, 0) q
  ex : ∀ i < A, it (fr i) < i → U (i / k)
  seen : ∀ i < A, U (i / k) → tr i ∈ (F ++ O).map Prod.fst
  don : ∀ p ∈ O, it p.1 < 0
  ita : ∀ v < n, 0 ≤ it v → ∃ i < A, it v = (i : Int) ∧ fr i = v

/-- `nxt i` is the arc before `i` at the same vertex. -/
def NxtOk (nxt : Nat → Int) : Prop :=
  ∀ i < A, nxt i < i ∧ (∀ j < i, fr j = fr i → (j : Int) ≤ nxt i) ∧
    (0 ≤ nxt i → ∃ j < A, nxt i = (j : Int) ∧ fr j = fr i)

variable {k A fr tr} {Bal : (Nat → Prop) → Nat → Nat → Prop} {n s : Nat} {U : Nat → Prop} {it nxt : Nat → Int}
  {F O : List (Nat × Int)}

theorem nx_congr {t : Nat} {p q : Nat × Int} (h : Nx k A fr tr (t, 0) q) (hp : p.1 = t) : Nx k A fr tr p q := by
  obtain ⟨i, h1, h2, h3, h4⟩ := h
  exact ⟨i, h1, h2, h3.trans hp.symm, h4⟩

theorem inv_init (hs : s < n) (hA : ∀ i < A, (i : Int) ≤ it (fr i))
    (ita : ∀ v < n, 0 ≤ it v → ∃ i < A, it v = (i : Int) ∧ fr i = v) {t : Nat} (hb : Bal (fun _ => False) s t) :
    Inv k A fr tr Bal n s (fun _ => False) it [(s, -1)] [] where
  chF := by simp
  chO := by simp
  hd := by simp
  nd := by simp
  mem := by simp
  us := by simp
  ver := by simp [hs]
  bal := by simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq]
            rintro x rfl; exact ⟨t, hb, by simp⟩
  ex := fun i hi h => by have := hA i hi; omega
  seen := by simp
  don := by simp
  ita := ita

/-- Advancing past the arc `i` at the vertex `fr i`. -/
theorem ex_adv {i : Nat} (hi : i < A) (hit : it (fr i) = i) (hnx : NxtOk A fr nxt) {V : Nat → Prop}
    (hUV : ∀ e, U e → V e) (hV : V (i / k)) (hex : ∀ j < A, it (fr j) < j → U (j / k)) :
    ∀ j < A, (if fr j = fr i then nxt i else it (fr j)) < j → V (j / k) := by
  intro j hj h
  by_cases e : fr j = fr i
  · rw [if_pos e] at h
    rcases Nat.lt_trichotomy j i with c | c | c
    · have := (hnx i hi).2.1 j c e; omega
    · subst c; exact hV
    · exact hUV _ (hex j hj (by rw [e, hit]; omega))
  · rw [if_neg e] at h; exact hUV _ (hex j hj h)

theorem ita_adv {i : Nat} (hi : i < A) (hnx : NxtOk A fr nxt)
    (ita : ∀ v < n, 0 ≤ it v → ∃ i < A, it v = (i : Int) ∧ fr i = v) :
    ∀ v < n, 0 ≤ (if v = fr i then nxt i else it v) →
      ∃ j < A, (if v = fr i then nxt i else it v) = (j : Int) ∧ fr j = v := by
  intro v hv h
  by_cases e : v = fr i
  · simp only [e, if_true] at h ⊢
    exact (hnx i hi).2.2 h
  · simp only [e, if_false] at h ⊢; exact ita v hv h

theorem don_adv {i : Nat} (hit : it (fr i) = i) {p : Nat × Int} (h : it p.1 < 0) :
    (if p.1 = fr i then nxt i else it p.1) < 0 := by
  by_cases e : p.1 = fr i
  · rw [e, hit] at h; omega
  · rw [if_neg e]; exact h

theorem inv_skip (h : Inv k A fr tr Bal n s U it F O) {i : Nat} (hi : i < A) (hit : it (fr i) = i)
    (hnx : NxtOk A fr nxt) (hU : U (i / k)) :
    Inv k A fr tr Bal n s U (fun v => if v = fr i then nxt i else it v) F O :=
  { h with
    ex := ex_adv hi hit hnx (fun _ h => h) hU h.ex
    don := fun p hp => don_adv hit (h.don p hp)
    ita := ita_adv hi hnx h.ita }

theorem inv_push (hB : BalSys k A fr tr Bal) (hk : 0 < k) (hkA : k ∣ A) (hto : ∀ i < A, tr i < n)
    (h : Inv k A fr tr Bal n s U it F O) {x : Nat × Int} (hx : F.getLast? = some x) {i : Nat} (hi : i < A)
    (hxi : x.1 = fr i) (hit : it (fr i) = i) (hnx : NxtOk A fr nxt) (hU : ¬ U (i / k)) :
    Inv k A fr tr Bal n s (fun e => U e ∨ e = i / k) (fun v => if v = fr i then nxt i else it v)
      (F ++ [(tr i, ((i / k : Nat) : Int))]) O := by
  have hm : i / k < A / k := by
    obtain ⟨c, rfl⟩ := hkA
    rw [Nat.mul_div_cancel_left _ hk]
    exact Nat.div_lt_of_lt_mul hi
  have hmem : ∀ p, p ∈ F ++ [(tr i, ((i / k : Nat) : Int))] ++ O ↔ p ∈ F ++ O ∨ p = (tr i, ((i / k : Nat) : Int)) := by
    intro p; simp only [List.mem_append, List.mem_singleton]; tauto
  have hmap : ∀ {β : Type} (f : Nat × Int → β) (y : β), y ∈ (F ++ [(tr i, ((i / k : Nat) : Int))] ++ O).map f ↔
      y ∈ (F ++ O).map f ∨ y = f (tr i, ((i / k : Nat) : Int)) := by
    intro β f y
    simp only [List.map_append, List.mem_append, List.map_cons, List.map_nil, List.mem_singleton]; tauto
  have hFne : F ≠ [] := by rintro rfl; simp at hx
  refine ⟨?_, h.chO, ?_, ?_, ?_, ?_, ?_, ?_, ex_adv (V := fun e => U e ∨ e = i / k) hi hit hnx (fun _ h => Or.inl h) (Or.inr rfl) h.ex, ?_,
    fun p hp => don_adv hit (h.don p hp), ita_adv hi hnx h.ita⟩
  · rw [List.isChain_append]
    refine ⟨h.chF, by simp, fun p hp q hq => ?_⟩
    rw [hx] at hp
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hp hq
    subst hp; subst hq
    exact ⟨i, hi, rfl, hxi.symm, rfl⟩
  · have := h.hd
    cases F with
    | nil => exact absurd rfl hFne
    | cons y F => simpa using this
  · have hp : (F ++ [(tr i, ((i / k : Nat) : Int))] ++ O).Perm ((tr i, ((i / k : Nat) : Int)) :: (F ++ O)) := by
      rw [List.append_assoc]; exact List.perm_middle
    rw [(hp.map Prod.snd).nodup_iff, List.map_cons, List.nodup_cons]
    refine ⟨fun hc => ?_, h.nd⟩
    obtain ⟨p, hp, e⟩ := List.mem_map.1 hc
    rcases h.mem p hp with e' | ⟨e', h1, -, h3⟩
    · rw [e'] at e
      have := Int.natCast_nonneg (i / k)
      simp only at e
      rw [← e] at this
      omega
    · have : e' = i / k := Int.ofNat.inj (h1.symm.trans e)
      rw [this] at h3; exact hU h3
  · intro p hp
    rcases (hmem p).1 hp with hp | rfl
    · rcases h.mem p hp with e | ⟨e, h1, h2, h3⟩
      · exact Or.inl e
      · exact Or.inr ⟨e, h1, h2, Or.inl h3⟩
    · exact Or.inr ⟨i / k, rfl, hm, Or.inr rfl⟩
  · rintro e (he | rfl)
    · exact (hmap _ _).2 (Or.inl (h.us e he))
    · exact (hmap _ _).2 (Or.inr rfl)
  · intro p hp
    rcases (hmem p).1 hp with hp | rfl
    · exact h.ver p hp
    · exact hto i hi
  · intro y hy
    simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or, Option.mem_def, Option.some.injEq] at hy
    subst hy
    obtain ⟨t, h1, h2⟩ := h.bal x hx
    rw [hxi] at h1
    exact ⟨t, hB.adv U i t hi hU h1, h2⟩
  · rintro j hj (hj2 | hj2)
    · exact (hmap _ _).2 (Or.inl (h.seen j hj hj2))
    · rcases hB.twin i j hi hj hj2.symm with e | e
      · exact (hmap _ _).2 (Or.inr e)
      · refine (hmap _ _).2 (Or.inl ?_)
        rw [e, ← hxi]
        exact List.mem_map_of_mem (List.mem_append_left _ (List.mem_of_getLast? hx))

theorem inv_pop (hB : BalSys k A fr tr Bal) {x : Nat × Int}
    (h : Inv k A fr tr Bal n s U it (F ++ [x]) O) (hx : it x.1 < 0) :
    Inv k A fr tr Bal n s U it F (x :: O) := by
  have he : F ++ x :: O = F ++ [x] ++ O := by simp
  obtain ⟨t, hb1, hb2⟩ := h.bal x (by simp)
  have hxt : x.1 = t := hB.stuck U _ _ hb1 (fun i hi e => h.ex i hi (by rw [e]; omega))
  have hcF := List.isChain_append.1 h.chF
  refine ⟨hcF.1, ?_, by rw [he]; exact h.hd, by rw [he]; exact h.nd, by rw [he]; exact h.mem, by rw [he]; exact h.us,
    by rw [he]; exact h.ver, ?_, h.ex, by rw [he]; exact h.seen, ?_, h.ita⟩
  · rw [show x :: O = [x] ++ O from rfl, List.isChain_append]
    refine ⟨by simp, h.chO, fun p hp q hq => ?_⟩
    simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hp
    subst hp
    exact nx_congr (hb2 q hq) hxt
  · intro y hy
    refine ⟨y.1, hB.refl U t y.1 (by rw [← hxt] at hb1 ⊢; exact hb1), fun q hq => ?_⟩
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hq
    subst hq
    obtain ⟨i, h1, h2, h3, h4⟩ := hcF.2.2 y hy x (by simp)
    exact ⟨i, h1, h2, h3, h4⟩
  · intro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · exact hx
    · exact h.don p hp

/-- The final state: the output without the first entry lists different edges, all of them iff it has `A / k`
entries, and then the output is a trail. -/
theorem inv_final (h : Inv k A fr tr Bal n s U it [] O) :
    ∃ O', O = (s, -1) :: O' ∧ O'.length ≤ A / k ∧
      (O'.length = A / k → IsTrail (ArcOf k A fr tr) n (A / k) (O.map Prod.fst) (O'.map (fun p => p.2.toNat)) ∧
        ∀ p ∈ O', 0 ≤ p.2) ∧
      ((∀ i < A / k, U i) → O'.length = A / k) := by
  have hh := h.hd
  simp only [List.nil_append] at hh
  cases O with
  | nil => simp at hh
  | cons x O' =>
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    have hnd := h.nd
    simp only [List.nil_append, List.map_cons, List.nodup_cons] at hnd
    have hm : ∀ p ∈ O', ∃ e : Nat, p.2 = e ∧ e < A / k := by
      intro p hp
      rcases h.mem p (by simp [hp]) with e | ⟨e, h1, h2, -⟩
      · exact absurd (List.mem_map.2 ⟨p, hp, e⟩) hnd.1
      · exact ⟨e, h1, h2⟩
    have hN : (O'.map (fun p => p.2.toNat)).Nodup := by
      have e : O'.map (fun p => p.2.toNat) = (O'.map Prod.snd).map Int.toNat := by simp
      rw [e]
      refine List.Nodup.map_on ?_ hnd.2
      intro a ha b hb hab
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hb
      obtain ⟨e1, h1, -⟩ := hm p hp
      obtain ⟨e2, h2, -⟩ := hm q hq
      omega
    have hsub : O'.map (fun p => p.2.toNat) ⊆ List.range (A / k) := by
      intro y hy
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy
      obtain ⟨e, h1, h2⟩ := hm p hp
      rw [List.mem_range]; omega
    have hsp := hN.subperm hsub
    have hle : O'.length ≤ A / k := by simpa using hsp.length_le
    refine ⟨O', rfl, hle, fun hl => ⟨⟨by simp, ?_, hsp.perm_of_length_le (by simp [hl]), ?_⟩, ?_⟩, fun hall => ?_⟩
    · intro v hv
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hv
      exact h.ver p (by simpa using hp)
    · intro j hj
      simp only [List.length_map] at hj
      have hc := List.isChain_iff_getElem.1 h.chO j (by simp; omega)
      obtain ⟨i, h1, h2, h3, h4⟩ := hc
      refine ⟨i, h1, ?_, ?_, ?_⟩
      · rw [getElem!_pos _ j (by simpa using hj)]
        simp only [List.getElem_cons_succ] at h2
        simp only [List.getElem_map, ← h2, Int.toNat_natCast]
      · rw [getElem!_pos _ j (by simp; omega), List.getElem_map]; exact h3
      · rw [getElem!_pos _ (j + 1) (by simp; omega), List.getElem_map]; exact h4
    · intro p hp
      obtain ⟨e, h1, -⟩ := hm p hp
      omega
    · have hsub2 : List.range (A / k) ⊆ O'.map (fun p => p.2.toNat) := by
        intro y hy
        rw [List.mem_range] at hy
        have := h.us y (hall y hy)
        simp only [List.nil_append, List.map_cons, List.mem_cons] at this
        rcases this with e | e
        · omega
        · obtain ⟨p, hp, e⟩ := List.mem_map.1 e
          exact List.mem_map.2 ⟨p, hp, by rw [e]; simp⟩
      have := (List.nodup_range.subperm hsub2).length_le
      simp at this
      omega

/-- Reachability by arcs. -/
inductive Rch (A : Nat) (fr tr : Nat → Nat) (s : Nat) : Nat → Prop
  | refl : Rch A fr tr s s
  | step {u : Nat} (i : Nat) : Rch A fr tr s u → i < A → fr i = u → Rch A fr tr s (tr i)

/-- Everything reachable from `s` was output. -/
theorem final_rch (h : Inv k A fr tr Bal n s U it [] O) {v : Nat} (hv : Rch A fr tr s v) : v ∈ O.map Prod.fst := by
  induction hv with
  | refl =>
    obtain ⟨O', rfl, -⟩ := inv_final h
    simp
  | @step u i _ hi e ih =>
    obtain ⟨p, hp, e2⟩ := List.mem_map.1 ih
    have := h.don p hp
    have := h.seen i hi (h.ex i hi (by rw [e, ← e2]; omega))
    simpa using this

/-- If every arc is reachable from `s`, the output is a trail. -/
theorem final_all (hk : 0 < k) (hkA : k ∣ A) (h : Inv k A fr tr Bal n s U it [] O)
    (hr : ∀ i < A, Rch A fr tr s (fr i)) : ∀ e < A / k, U e := by
  intro e he
  have hi : e * k < A := by
    obtain ⟨c, rfl⟩ := hkA
    rw [Nat.mul_div_cancel_left _ hk] at he
    rw [Nat.mul_comm]; exact Nat.mul_lt_mul_of_pos_left he hk
  obtain ⟨p, hp, e2⟩ := List.mem_map.1 (final_rch h (hr _ hi))
  have := h.don p hp
  have := h.ex _ hi (by rw [← e2]; omega)
  rwa [Nat.mul_div_cancel _ hk] at this

end Hierholzer

section Trail

/-- The indicator of `x = a`. -/
def dl {G : Type} [CommRing G] (x a : Nat) : G := if x = a then 1 else 0

/-- Along a trail the contributions of the edges telescope. -/
theorem trail_sum {G : Type} [CommRing G] {Arc : Nat → Nat → Nat → Prop} {g : Nat → Nat → G}
    (hg : ∀ e u w, Arc e u w → ∀ x, g e x = dl x u - dl x w) {n m : Nat} {vs es : List Nat}
    (h : IsTrail Arc n m vs es) (x : Nat) : ∑ e ∈ range m, g e x = dl x vs[0]! - dl x vs[es.length]! := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hr : ∀ (f : Nat → G) (l : Nat), ∑ e ∈ range l, f e = ((List.range l).map f).sum := fun f l => rfl
  have e1 : ∑ e ∈ range m, g e x = (es.map (fun e => g e x)).sum := by
    rw [(h3.map _).sum_eq, hr]
  have e2 : (es.map (fun e => g e x)).sum = ∑ j ∈ range es.length, g es[j]! x := by
    rw [hr]
    congr 1
    apply List.ext_getElem
    · simp
    · intro i a b
      simp only [List.length_map] at a
      simp [getElem!_pos, a]
  rw [e1, e2, Finset.sum_congr rfl (fun j hj => hg _ _ _ (h4 j (Finset.mem_range.1 hj)) x)]
  exact Finset.sum_range_sub' (fun j => dl x vs[j]!) es.length

theorem trail_mem {Arc : Nat → Nat → Nat → Prop} {n m : Nat} {vs es : List Nat} (h : IsTrail Arc n m vs es)
    {e : Nat} (he : e < m) : ∃ j < es.length, es[j]! = e := by
  have : e ∈ es := h.2.2.1.mem_iff.2 (List.mem_range.2 he)
  obtain ⟨j, hj, e⟩ := List.getElem_of_mem this
  exact ⟨j, hj, by rw [getElem!_pos _ j hj, e]⟩

/-- The balance of the edges outside `U`. -/
def BalG {G : Type} [CommRing G] (g : Nat → Nat → G) (m : Nat) (U : Nat → Prop) (a b : Nat) : Prop :=
  open Classical in ∀ x, ∑ e ∈ range m, (if U e then 0 else g e x) = dl x a - dl x b

theorem balG_adv {G : Type} [CommRing G] {g : Nat → Nat → G} {m : Nat} {U : Nat → Prop} {u w t e : Nat} (he : e < m)
    (hU : ¬ U e) (hg : ∀ x, g e x = dl x u - dl x w) (h : BalG g m U u t) :
    BalG g m (fun e' => U e' ∨ e' = e) w t := by
  classical
  intro x
  have h := h x
  have hm : e ∈ range m := Finset.mem_range.2 he
  rw [← Finset.add_sum_erase _ _ hm, if_neg hU, hg x] at h
  rw [← Finset.add_sum_erase _ _ hm, if_pos (Or.inr rfl)]
  rw [Finset.sum_congr (g := fun e' => if U e' then 0 else g e' x) rfl (fun e' h' => by
    have := Finset.ne_of_mem_erase h'
    simp [this])]
  linear_combination h

theorem balG_refl {G : Type} [CommRing G] {g : Nat → Nat → G} {m : Nat} {U : Nat → Prop} {a b : Nat}
    (h : BalG g m U a a) : BalG g m U b b := by
  intro x; rw [h x]; ring

theorem dl_same {G : Type} [CommRing G] (x : Nat) : (dl x x : G) = 1 := by simp [dl]

theorem dl_ne {G : Type} [CommRing G] {x a : Nat} (h : x ≠ a) : (dl x a : G) = 0 := by simp [dl, h]

theorem dl_cast (x a : Nat) : ((dl x a : Int) : ZMod 2) = dl x a := by unfold dl; split <;> simp

theorem dl_cases (x a : Nat) : (dl x a : Int) = 0 ∨ (dl x a : Int) = 1 := by unfold dl; split <;> simp

theorem sum_dl_le (n a : Nat) : ∑ x ∈ range n, (dl x a : Int) ≤ 1 := by
  unfold dl
  rw [Finset.sum_ite_eq']
  split <;> simp

theorem sum_dl (n a : Nat) (h : a < n) : ∑ x ∈ range n, (dl x a : Int) = 1 := by
  unfold dl
  rw [Finset.sum_ite_eq', if_pos (Finset.mem_range.2 h)]

/-- A nonnegative function with sum at most 1 and a positive value at `a` is the indicator of `a`. -/
theorem eq_dl {n a : Nat} {g : Nat → Int} (h0 : ∀ x < n, 0 ≤ g x) (hs : ∑ x ∈ range n, g x ≤ 1) (ha : a < n)
    (hga : 0 < g a) : ∀ x < n, g x = dl x a := by
  have hm := Finset.mem_range.2 ha
  rw [← Finset.add_sum_erase _ _ hm] at hs
  have hn : ∀ x ∈ (range n).erase a, 0 ≤ g x := fun x hx => h0 x (Finset.mem_range.1 (Finset.mem_of_mem_erase hx))
  have h2 := Finset.sum_nonneg hn
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg hn).1 (by omega)
  intro x hx
  by_cases e : x = a
  · subst e; rw [dl_same]; omega
  · rw [dl_ne e]; exact h3 x (Finset.mem_erase.2 ⟨e, Finset.mem_range.2 hx⟩)

theorem exists_dl {n : Nat} {g : Nat → Int} (h0 : ∀ x < n, 0 ≤ g x) (hs : ∑ x ∈ range n, g x = 1) :
    ∃ a < n, ∀ x < n, g x = dl x a := by
  by_contra hc
  have : ∑ x ∈ range n, g x = 0 := Finset.sum_eq_zero (fun x hx => by
    have hx := Finset.mem_range.1 hx
    by_contra hx0
    have := h0 x hx
    exact hc ⟨x, hx, eq_dl h0 (by omega) hx (by omega)⟩)
  omega

section Reach

variable {k A : Nat} {fr tr : Nat → Nat} {n s : Nat} {vs es : List Nat}

theorem rch_next (h : IsTrail (ArcOf k A fr tr) n (A / k) vs es) {j : Nat} (hj : j < es.length)
    (hr : Rch A fr tr s vs[j]!) : Rch A fr tr s vs[j + 1]! := by
  obtain ⟨i, hi, -, h2, h3⟩ := h.2.2.2 j hj
  rw [← h3]; exact Rch.step i hr hi h2

theorem rch_fwd (h : IsTrail (ArcOf k A fr tr) n (A / k) vs es) {j : Nat} (hr : Rch A fr tr s vs[j]!) :
    ∀ d, j + d ≤ es.length → Rch A fr tr s vs[j + d]! := by
  intro d
  induction d with
  | zero => intro _; exact hr
  | succ d ih => intro hd; exact rch_next (j := j + d) h (by omega) (ih (by omega))

theorem rch_all (h : IsTrail (ArcOf k A fr tr) n (A / k) vs es) (hr : Rch A fr tr s vs[0]!) {j : Nat}
    (hj : j ≤ es.length) : Rch A fr tr s vs[j]! := by
  have := rch_fwd h hr j (by omega)
  simpa using this

theorem vs_lt (h : IsTrail (ArcOf k A fr tr) n (A / k) vs es) {j : Nat} (hj : j ≤ es.length) : vs[j]! < n := by
  have hl : j < vs.length := by have := h.1; omega
  rw [getElem!_pos _ j hl]
  exact h.2.1 _ (List.getElem_mem hl)

end Reach

end Trail

section Directed

variable {m n : Nat} {fr tr : Nat → Nat}

/-- Out-degree minus in-degree, per edge. -/
def gd (fr tr : Nat → Nat) (e x : Nat) : Int := dl x (fr e) - dl x (tr e)

theorem arc_dir {e u w : Nat} (h : ArcOf 1 m fr tr e u w) : e < m ∧ fr e = u ∧ tr e = w := by
  obtain ⟨i, hi, h1, h2, h3⟩ := h
  rw [Nat.div_one] at h1
  subst h1; exact ⟨hi, h2, h3⟩

theorem balSys_dir : BalSys 1 m fr tr (BalG (gd fr tr) m) where
  adv := by
    intro U i t hi hU h
    rw [Nat.div_one] at hU ⊢
    exact balG_adv hi hU (fun x => rfl) h
  stuck := by
    classical
    intro U a t h hall
    by_contra hne
    have h1 := h a
    rw [dl_same, dl_ne hne] at h1
    have : ∑ e ∈ range m, (if U e then 0 else gd fr tr e a) ≤ 0 := by
      refine Finset.sum_nonpos (fun e he => ?_)
      split
      · exact le_refl _
      · next hU =>
        have hf : a ≠ fr e := fun c => hU (by simpa using hall e (Finset.mem_range.1 he) c.symm)
        unfold gd
        rw [dl_ne hf]
        rcases dl_cases a (tr e) with c | c <;> omega
    have e : ∑ e ∈ range m, (if U e then 0 else gd fr tr e a) = 1 - 0 := by
      rw [← h1]
    omega
  refl := fun _ _ _ h => balG_refl h
  twin := by
    intro i j _ _ h
    rw [Nat.div_one, Nat.div_one] at h
    rw [h]; exact Or.inl rfl

theorem sum_gd_zero (h : ∀ i < m, fr i < n ∧ tr i < n) : ∑ x ∈ range n, ∑ e ∈ range m, gd fr tr e x = 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero (fun e he => ?_)
  have := h e (Finset.mem_range.1 he)
  unfold gd
  rw [Finset.sum_sub_distrib, sum_dl _ _ this.1, sum_dl _ _ this.2]; rfl

theorem sum_gd_out (h : ∀ i < m, fr i < n ∧ tr i < n) {x : Nat} (hx : n ≤ x) : ∑ e ∈ range m, gd fr tr e x = 0 := by
  refine Finset.sum_eq_zero (fun e he => ?_)
  have := h e (Finset.mem_range.1 he)
  unfold gd
  rw [dl_ne (by omega), dl_ne (by omega)]; rfl

/-- The initial balance, when the positive differences add up to at most 1. -/
theorem dir_bal (h : ∀ i < m, fr i < n ∧ tr i < n) {s : Nat} (hsn : s < n)
    (hc : ∑ x ∈ range n, max (∑ e ∈ range m, gd fr tr e x) 0 ≤ 1)
    (hs : 0 < ∑ e ∈ range m, gd fr tr e s ∨ ∀ x < n, ∑ e ∈ range m, gd fr tr e x ≤ 0) :
    ∃ t, BalG (gd fr tr) m (fun _ => False) s t := by
  have h0 := sum_gd_zero h
  have hout := fun x => sum_gd_out (x := x) h
  generalize hD : (fun x => ∑ e ∈ range m, gd fr tr e x) = D at *
  have hDx : ∀ x, ∑ e ∈ range m, gd fr tr e x = D x := fun x => congrFun hD x
  simp only [hDx] at h0 hout hc hs
  suffices hh : ∃ t < n, ∀ x < n, D x = dl x s - dl x t by
    obtain ⟨t, ht, hh⟩ := hh
    refine ⟨t, fun x => ?_⟩
    simp only [if_false]
    rw [hDx]
    by_cases hx : x < n
    · exact hh x hx
    · rw [hout x (by omega), dl_ne (by omega), dl_ne (by omega)]; rfl
  rcases hs with hs | hs
  · have hp := eq_dl (g := fun x => max (D x) 0) (fun x _ => le_max_right _ _) hc hsn (lt_max_of_lt_left hs)
    have e : ∑ x ∈ range n, max (-D x) 0 = 1 := by
      have e1 : ∀ x ∈ range n, max (-D x) 0 = (dl x s : Int) - D x := by
        intro x hx
        rw [← hp x (Finset.mem_range.1 hx)]
        omega
      rw [Finset.sum_congr rfl e1, Finset.sum_sub_distrib, sum_dl _ _ hsn, h0]; rfl
    obtain ⟨t, ht, hn⟩ := exists_dl (fun x _ => le_max_right _ _) e
    refine ⟨t, ht, fun x hx => ?_⟩
    rw [← hp x hx, ← hn x hx]
    omega
  · refine ⟨s, hsn, fun x hx => ?_⟩
    have e : ∑ x ∈ range n, -D x = 0 := by rw [Finset.sum_neg_distrib, h0]; rfl
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun x hx => by
      have := hs x (Finset.mem_range.1 hx); omega)).1 e x (Finset.mem_range.2 hx)
    omega

variable {vs es : List Nat}

theorem dir_trail_sum (h : IsTrail (ArcOf 1 m fr tr) n m vs es) (x : Nat) :
    ∑ e ∈ range m, gd fr tr e x = dl x vs[0]! - dl x vs[es.length]! :=
  trail_sum (fun e u w ha x => by obtain ⟨-, rfl, rfl⟩ := arc_dir ha; rfl) h x

/-- The positive differences of a graph with a trail add up to at most 1. -/
theorem dir_none (h : IsTrail (ArcOf 1 m fr tr) n m vs es) :
    ∑ x ∈ range n, max (∑ e ∈ range m, gd fr tr e x) 0 ≤ 1 := by
  refine le_trans (Finset.sum_le_sum (fun x _ => ?_)) (sum_dl_le n vs[0]!)
  rw [dir_trail_sum h]
  rcases dl_cases x vs[0]! with a | a <;> rcases dl_cases x vs[es.length]! with b | b <;> rw [a, b] <;> decide

theorem dir_rch (h : IsTrail (ArcOf 1 m fr tr) n m vs es) {s : Nat}
    (hs : 0 < ∑ e ∈ range m, gd fr tr e s ∨
      (∀ x < n, ∑ e ∈ range m, gd fr tr e x ≤ 0) ∧ (0 < m → ∃ i < m, fr i = s)) :
    ∀ i < m, Rch m fr tr s (fr i) := by
  have h' : IsTrail (ArcOf 1 m fr tr) n (m / 1) vs es := by rw [Nat.div_one]; exact h
  have hpos : ∀ i < m, ∃ j < es.length, vs[j]! = fr i := by
    intro i hi
    obtain ⟨j, hj, e⟩ := trail_mem h hi
    have := arc_dir (h.2.2.2 j hj)
    rw [e] at this
    exact ⟨j, hj, this.2.1.symm⟩
  suffices h0 : 0 < m → Rch m fr tr s vs[0]! by
    intro i hi
    obtain ⟨j, hj, e⟩ := hpos i hi
    rw [← e]; exact rch_all h' (h0 (by omega)) (by omega)
  intro hm
  rcases hs with hs | ⟨hs, hst⟩
  · rw [dir_trail_sum h] at hs
    have : s = vs[0]! := by
      by_contra hne
      rw [dl_ne hne] at hs
      rcases dl_cases s vs[es.length]! with b | b <;> omega
    rw [← this]; exact Rch.refl
  · have hab : vs[0]! = vs[es.length]! := by
      by_contra hne
      have := hs _ (vs_lt h' (Nat.zero_le _))
      rw [dir_trail_sum h, dl_same, dl_ne hne] at this
      omega
    obtain ⟨i, hi, rfl⟩ := hst hm
    obtain ⟨j, hj, e⟩ := hpos i hi
    rw [hab]
    have := rch_fwd (s := fr i) h' (j := j) (by rw [e]; exact Rch.refl) (es.length - j) (by omega)
    rwa [show j + (es.length - j) = es.length by omega] at this

end Directed

section Undirected

variable {m n : Nat} {fr tr : Nat → Nat}

/-- The degree, per edge. -/
def gu {G : Type} [CommRing G] (fr tr : Nat → Nat) (e x : Nat) : G := dl x (fr (2 * e)) + dl x (tr (2 * e))

/-- Arcs `2e` and `2e + 1` are opposite. -/
def Opp (m : Nat) (fr tr : Nat → Nat) : Prop := ∀ e < m, fr (2 * e + 1) = tr (2 * e) ∧ tr (2 * e + 1) = fr (2 * e)

theorem add_eq_sub2 (a b : ZMod 2) : a + b = a - b := by revert a b; decide

theorem gu_arc (ho : Opp m fr tr) {i : Nat} (hi : i < 2 * m) (x : Nat) :
    (gu fr tr (i / 2) x : ZMod 2) = dl x (fr i) - dl x (tr i) := by
  rw [← add_eq_sub2]
  unfold gu
  rcases Nat.mod_two_eq_zero_or_one i with e | e
  · rw [show 2 * (i / 2) = i by omega]
  · have := ho (i / 2) (by omega)
    rw [show 2 * (i / 2) + 1 = i by omega] at this
    rw [this.1, this.2, add_comm]

theorem balSys_undir (ho : Opp m fr tr) : BalSys 2 (2 * m) fr tr (BalG (gu (G := ZMod 2) fr tr) m) where
  adv := by
    intro U i t hi hU h
    exact balG_adv (by omega) hU (gu_arc ho hi) h
  stuck := by
    classical
    intro U a t h hall
    by_contra hne
    have h1 := h a
    rw [dl_same, dl_ne hne] at h1
    have e : ∑ e ∈ range m, (if U e then 0 else (gu fr tr e a : ZMod 2)) = 0 := by
      refine Finset.sum_eq_zero (fun e he => ?_)
      have he := Finset.mem_range.1 he
      split
      · rfl
      · next hU =>
        have h2 : a ≠ fr (2 * e) := fun c => hU (by simpa using hall (2 * e) (by omega) c.symm)
        have h3 : a ≠ tr (2 * e) := fun c => hU (by
          have := hall (2 * e + 1) (by omega) (by rw [(ho e he).1]; exact c.symm)
          rwa [show (2 * e + 1) / 2 = e by omega] at this)
        unfold gu
        rw [dl_ne h2, dl_ne h3, add_zero]
    have e2 : ∑ e ∈ range m, (if U e then 0 else (gu fr tr e a : ZMod 2)) = 1 - 0 := by
      rw [← h1]
    rw [e] at e2
    exact absurd e2 (by decide)
  refl := fun _ _ _ h => balG_refl h
  twin := by
    intro i j hi hj h
    have h1 := ho (i / 2) (by omega)
    rcases Nat.mod_two_eq_zero_or_one i with e | e <;> rcases Nat.mod_two_eq_zero_or_one j with e' | e'
    · exact Or.inl (by rw [show j = i by omega])
    · rw [show 2 * (i / 2) + 1 = j by omega, show 2 * (i / 2) = i by omega] at h1
      exact Or.inr h1.2
    · rw [show 2 * (i / 2) + 1 = i by omega, show 2 * (i / 2) = j by omega] at h1
      exact Or.inr h1.1.symm
    · exact Or.inl (by rw [show j = i by omega])

theorem sum_gu_even (h : ∀ i < 2 * m, fr i < n ∧ tr i < n) :
    ∑ x ∈ range n, ∑ e ∈ range m, (gu fr tr e x : Int) = 2 * m := by
  rw [Finset.sum_comm]
  have : ∀ e ∈ range m, ∑ x ∈ range n, (gu fr tr e x : Int) = 2 := by
    intro e he
    have := h (2 * e) (by have := Finset.mem_range.1 he; omega)
    unfold gu
    rw [Finset.sum_add_distrib, sum_dl _ _ this.1, sum_dl _ _ this.2]; rfl
  rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]

theorem sum_gu_out (h : ∀ i < 2 * m, fr i < n ∧ tr i < n) {x : Nat} (hx : n ≤ x) :
    ∑ e ∈ range m, (gu fr tr e x : Int) = 0 := by
  refine Finset.sum_eq_zero (fun e he => ?_)
  have := h (2 * e) (by have := Finset.mem_range.1 he; omega)
  unfold gu
  rw [dl_ne (by omega), dl_ne (by omega)]; rfl

theorem gu_cast (x : Nat) :
    ∑ e ∈ range m, (gu fr tr e x : ZMod 2) = ((∑ e ∈ range m, (gu fr tr e x : Int) : Int) : ZMod 2) := by
  unfold gu
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, Int.cast_add, ih, Int.cast_add, dl_cast, dl_cast]

theorem undir_bal (h : ∀ i < 2 * m, fr i < n ∧ tr i < n) {s : Nat} (hsn : s < n)
    (hc : ∑ x ∈ range n, (∑ e ∈ range m, (gu fr tr e x : Int)) % 2 ≤ 2)
    (hs : (∑ e ∈ range m, (gu fr tr e s : Int)) % 2 = 1 ∨
      ∀ x < n, (∑ e ∈ range m, (gu fr tr e x : Int)) % 2 = 0) :
    ∃ t, BalG (gu (G := ZMod 2) fr tr) m (fun _ => False) s t := by
  have h0 := sum_gu_even h
  have hout := fun x => sum_gu_out (x := x) h
  have hcast := fun x => gu_cast (m := m) (fr := fr) (tr := tr) x
  generalize hD : (fun x => ∑ e ∈ range m, (gu fr tr e x : Int)) = D at *
  have hDx : ∀ x, ∑ e ∈ range m, (gu fr tr e x : Int) = D x := fun x => congrFun hD x
  simp only [hDx] at h0 hout hc hs hcast
  suffices hh : ∃ t < n, ∀ x < n, D x % 2 = (dl x s + dl x t : Int) % 2 by
    obtain ⟨t, ht, hh⟩ := hh
    refine ⟨t, fun x => ?_⟩
    simp only [if_false]
    rw [hcast, ← add_eq_sub2, ← dl_cast, ← dl_cast, ← Int.cast_add]
    refine (ZMod.intCast_eq_intCast_iff' _ _ 2).2 ?_
    by_cases hx : x < n
    · exact hh x hx
    · rw [hout x (by omega), dl_ne (by omega), dl_ne (by omega)]; rfl
  have hev : (∑ x ∈ range n, D x % 2) % 2 = 0 := by
    rw [← Finset.sum_int_mod, h0]; omega
  rcases hs with hs | hs
  · have e : ∑ x ∈ range n, (D x % 2 - dl x s) = 1 := by
      have hle : D s % 2 ≤ ∑ x ∈ range n, D x % 2 :=
        Finset.single_le_sum (f := fun x => D x % 2) (fun x _ => by omega) (Finset.mem_range.2 hsn)
      rw [Finset.sum_sub_distrib, sum_dl _ _ hsn]
      omega
    obtain ⟨t, ht, hn⟩ := exists_dl (fun x _ => by
      by_cases e : x = s
      · subst e; rw [dl_same]; omega
      · rw [dl_ne e]; omega) e
    refine ⟨t, ht, fun x hx => ?_⟩
    have := hn x hx
    omega
  · refine ⟨s, hsn, fun x hx => ?_⟩
    rw [hs x hx]; omega

variable {vs es : List Nat}

theorem arc_undir {e u w : Nat} (h : ArcOf 2 (2 * m) fr tr e u w) :
    ∃ i < 2 * m, i / 2 = e ∧ fr i = u ∧ tr i = w := h

theorem undir_none (ho : Opp m fr tr) (h : IsTrail (ArcOf 2 (2 * m) fr tr) n m vs es) :
    ∑ x ∈ range n, (∑ e ∈ range m, (gu fr tr e x : Int)) % 2 ≤ 2 := by
  have hb : ∀ x ∈ range n, (∑ e ∈ range m, (gu fr tr e x : Int)) % 2 ≤ dl x vs[0]! + dl x vs[es.length]! := by
    intro x _
    have hg := trail_sum (g := gu (G := ZMod 2) fr tr) (fun e u w ha x => by
      obtain ⟨i, hi, rfl, rfl, rfl⟩ := arc_undir ha
      exact gu_arc ho hi x) h x
    rw [gu_cast, ← dl_cast, ← dl_cast, ← Int.cast_sub] at hg
    have := (ZMod.intCast_eq_intCast_iff' _ _ 2).1 hg
    push_cast at this ⊢
    rw [this]
    rcases dl_cases x vs[0]! with a | a <;> rcases dl_cases x vs[es.length]! with b | b <;> rw [a, b] <;> decide
  refine le_trans (Finset.sum_le_sum hb) ?_
  rw [Finset.sum_add_distrib]
  have := sum_dl_le n vs[0]!
  have := sum_dl_le n vs[es.length]!
  omega

theorem undir_rch (ho : Opp m fr tr) (h : IsTrail (ArcOf 2 (2 * m) fr tr) n m vs es) {s : Nat}
    (hs : 0 < m → ∃ i < 2 * m, fr i = s) : ∀ i < 2 * m, Rch (2 * m) fr tr s (fr i) := by
  have h' : IsTrail (ArcOf 2 (2 * m) fr tr) n (2 * m / 2) vs es := by
    rw [Nat.mul_div_cancel_left _ (by omega)]; exact h
  have hopp : ∀ i < 2 * m, ∃ j < 2 * m, fr j = tr i ∧ tr j = fr i := by
    intro i hi
    have h1 := ho (i / 2) (by omega)
    rcases Nat.mod_two_eq_zero_or_one i with e | e
    · rw [show 2 * (i / 2) = i by omega] at h1
      exact ⟨i + 1, by omega, h1⟩
    · rw [show 2 * (i / 2) + 1 = i by omega] at h1
      exact ⟨2 * (i / 2), by omega, h1.2.symm, h1.1.symm⟩
  have hback : ∀ j ≤ es.length, Rch (2 * m) fr tr s vs[j]! → Rch (2 * m) fr tr s vs[0]! := by
    intro j
    induction j with
    | zero => exact fun _ h => h
    | succ j ih =>
      intro hj hr
      obtain ⟨i, hi, -, h2, h3⟩ := h.2.2.2 j (by omega)
      obtain ⟨i', hi', a, b⟩ := hopp i hi
      refine ih (by omega) ?_
      rw [← h2, ← b]
      exact Rch.step i' hr hi' (a.trans h3)
  have hpos : ∀ i < 2 * m, ∃ j ≤ es.length, vs[j]! = fr i := by
    intro i hi
    obtain ⟨j, hj, e⟩ := trail_mem h (e := i / 2) (by omega)
    obtain ⟨i', hi', h1, h2, h3⟩ := h.2.2.2 j hj
    rw [e] at h1
    by_cases c : i' = i
    · subst c; exact ⟨j, by omega, h2.symm⟩
    · refine ⟨j + 1, by omega, ?_⟩
      rw [← h3]
      have h4 := ho (i / 2) (by omega)
      rcases Nat.mod_two_eq_zero_or_one i with e | e
      · rw [show 2 * (i / 2) + 1 = i' by omega, show 2 * (i / 2) = i by omega] at h4
        exact h4.2
      · rw [show 2 * (i / 2) + 1 = i by omega, show 2 * (i / 2) = i' by omega] at h4
        exact h4.1.symm
  intro i hi
  obtain ⟨i0, hi0, rfl⟩ := hs (by omega)
  obtain ⟨j0, hj0, e0⟩ := hpos i0 hi0
  have h0 := hback j0 hj0 (by rw [e0]; exact Rch.refl)
  obtain ⟨j, hj, e⟩ := hpos i hi
  rw [← e]
  exact rch_all h' h0 hj

end Undirected

end Proofs.EulerMath
