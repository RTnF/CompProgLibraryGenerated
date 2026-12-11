import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Isomorphic subtrees of a rooted forest (the mathematics of `cp::tree_isomorphism`)

The vertices are `0, ..., n - 1`, and `par u = v` says that `v` is the parent of `u`. `Iso u v`: a bijection from the
subtree of `u` to the subtree of `v` maps the root to the root and the parents to the parents. `num_iff`: if the numbers
of two vertices are equal exactly when the multisets of the numbers of their children are equal, then they are equal
exactly when the subtrees are isomorphic. -/

namespace Proofs.Math.TreeIso

open Finset

/-- The children of `v`. -/
def kids (n : Nat) (par : Nat → Int) (v : Nat) : Finset Nat := (range n).filter fun u => par u = (v : Int)

/-- `w` is in the subtree of `u`. -/
inductive Desc (n : Nat) (par : Nat → Int) (u : Nat) : Nat → Prop
  | refl : Desc n par u u
  | step (w x : Nat) : Desc n par u w → x < n → par x = (w : Int) → Desc n par u x

/-- The subtrees of `u` and `v` are isomorphic. -/
def Iso (n : Nat) (par : Nat → Int) (u v : Nat) : Prop :=
  ∃ f : Nat → Nat, f u = v ∧ (∀ w, Desc n par u w → Desc n par v (f w)) ∧
    (∀ x, Desc n par v x → ∃ w, Desc n par u w ∧ f w = x) ∧
    (∀ w w', Desc n par u w → Desc n par u w' → f w = f w' → w = w') ∧
    ∀ w, Desc n par u w → w ≠ u → ∃ p : Nat, par w = (p : Int) ∧ par (f w) = (f p : Int)

/-- A height: the parents are higher. -/
def Height (n : Nat) (par : Nat → Int) (h : Nat → Nat) : Prop := ∀ u v : Nat, u < n → par u = (v : Int) → h u < h v

variable {n : Nat} {par : Nat → Int} {h : Nat → Nat} {u v : Nat}

theorem mem_kids {c : Nat} : c ∈ kids n par v ↔ c < n ∧ par c = (v : Int) := by simp [kids]

theorem Desc.height (hh : Height n par h) {w : Nat} (d : Desc n par u w) : w = u ∨ h w < h u := by
  induction d with
  | refl => exact Or.inl rfl
  | step w x _ hx hp ih =>
    have := hh x w hx hp
    rcases ih with rfl | ih
    · exact Or.inr this
    · exact Or.inr (by omega)

theorem Desc.le (hh : Height n par h) {w : Nat} (d : Desc n par u w) : h w ≤ h u := by
  rcases d.height hh with rfl | c
  · exact Nat.le_refl _
  · exact Nat.le_of_lt c

theorem Desc.lt {w : Nat} (hu : u < n) (d : Desc n par u w) : w < n := by
  cases d with
  | refl => exact hu
  | step _ _ _ hx _ => exact hx

theorem Desc.trans {w x : Nat} (d : Desc n par u w) (e : Desc n par w x) : Desc n par u x := by
  induction e with
  | refl => exact d
  | step y x _ hx hp ih => exact .step y x ih hx hp

theorem Desc.up {x : Nat} (d : Desc n par u x) (hx : x ≠ u) : ∃ w : Nat, Desc n par u w ∧ x < n ∧ par x = (w : Int) := by
  cases d with
  | refl => exact absurd rfl hx
  | step w _ d hx hp => exact ⟨w, d, hx, hp⟩

theorem desc_kid {c : Nat} (hc : c ∈ kids n par u) : Desc n par u c :=
  .step u c .refl (mem_kids.mp hc).1 (mem_kids.mp hc).2

theorem not_desc (hh : Height n par h) {c : Nat} (hc : c ∈ kids n par u) : ¬ Desc n par c u := fun d => by
  have := d.le hh
  have := hh c u (mem_kids.mp hc).1 (mem_kids.mp hc).2
  omega

/-- A vertex below the root is in the subtree of a child. -/
theorem Desc.top {x : Nat} (d : Desc n par u x) : x = u ∨ ∃ c ∈ kids n par u, Desc n par c x := by
  induction d with
  | refl => exact Or.inl rfl
  | step w x _ hx hp ih =>
    rcases ih with rfl | ⟨c, hc, d⟩
    · exact Or.inr ⟨x, mem_kids.mpr ⟨hx, hp⟩, .refl⟩
    · exact Or.inr ⟨c, hc, .step w x d hx hp⟩

theorem cast_eq {a b : Nat} {x : Int} (h1 : x = (a : Int)) (h2 : x = (b : Int)) : a = b := by omega

/-- The subtrees of the children are disjoint. -/
theorem kid_unique (hh : Height n par h) {c c' w : Nat} (hc : c ∈ kids n par u) (hc' : c' ∈ kids n par u)
    (d : Desc n par c w) (d' : Desc n par c' w) : c = c' := by
  induction d with
  | refl =>
    by_contra hne
    obtain ⟨w, e, -, hp⟩ := d'.up hne
    rw [cast_eq hp (mem_kids.mp hc).2] at e
    exact not_desc hh hc' e
  | step w x d hx hp ih =>
    by_cases hne : x = c'
    · subst hne
      rw [cast_eq hp (mem_kids.mp hc').2] at d
      exact absurd d (not_desc hh hc)
    · obtain ⟨w', e, -, hp'⟩ := d'.up hne
      rw [cast_eq hp' hp] at e
      exact ih e

/-- `g` is a bijection of the children, and the subtrees are isomorphic. -/
def KidIso (n : Nat) (par : Nat → Int) (u v : Nat) (g : Nat → Nat) : Prop :=
  (∀ c ∈ kids n par u, g c ∈ kids n par v) ∧ (∀ x ∈ kids n par v, ∃ c ∈ kids n par u, g c = x) ∧
    (∀ c ∈ kids n par u, ∀ c' ∈ kids n par u, g c = g c' → c = c') ∧ ∀ c ∈ kids n par u, Iso n par c (g c)

theorem iso_kids (hh : Height n par h) (hv : v < n) (hi : Iso n par u v) : ∃ g, KidIso n par u v g := by
  obtain ⟨f, f1, f2, f3, f4, f5⟩ := hi
  have hk : ∀ c ∈ kids n par u, f c ∈ kids n par v := fun c hc => by
    have hd := desc_kid hc
    have hne : c ≠ u := fun e => by
      have := hh c u (mem_kids.mp hc).1 (mem_kids.mp hc).2
      rw [e] at this; omega
    obtain ⟨p, hp, hp2⟩ := f5 c hd hne
    rw [cast_eq hp (mem_kids.mp hc).2, f1] at hp2
    exact mem_kids.mpr ⟨(f2 c hd).lt hv, hp2⟩
  have back : ∀ x, Desc n par v x → x ≠ v → ∃ w p : Nat, Desc n par u w ∧ f w = x ∧ Desc n par u p ∧ w < n ∧
      par w = (p : Int) ∧ par x = (f p : Int) := fun x hx hne => by
    obtain ⟨w, hw, rfl⟩ := f3 x hx
    have hwu : w ≠ u := fun e => hne (e ▸ f1)
    obtain ⟨p, hp, hp2⟩ := f5 w hw hwu
    obtain ⟨q, hq, hwn, hq2⟩ := hw.up hwu
    rw [cast_eq hq2 hp] at hq
    exact ⟨w, p, hw, rfl, hq, hwn, hp, hp2⟩
  refine ⟨f, hk, fun x hx => ?_, fun c hc c' hc' e => f4 c c' (desc_kid hc) (desc_kid hc') e, fun c hc => ?_⟩
  · have hne : x ≠ v := fun e => by
      have := hh x v (mem_kids.mp hx).1 (mem_kids.mp hx).2
      rw [e] at this; omega
    obtain ⟨w, p, hw, rfl, hp, hwn, h1, h2⟩ := back x (desc_kid hx) hne
    have h3 : f p = f u := by rw [f1]; exact cast_eq h2 (mem_kids.mp hx).2
    rw [f4 p u hp .refl h3] at h1
    exact ⟨w, mem_kids.mpr ⟨hwn, h1⟩, rfl⟩
  · have hcu := desc_kid hc
    refine ⟨f, rfl, fun w hw => ?_, fun x hx => ?_, fun w w' hw hw' e => f4 w w' (hcu.trans hw) (hcu.trans hw') e,
      fun w hw hne => f5 w (hcu.trans hw) fun e => not_desc hh hc (e ▸ hw)⟩
    · induction hw with
      | refl => exact .refl
      | step w x hw hx hp ih =>
        have hxu : x ≠ u := fun e => not_desc hh hc (e ▸ .step w x hw hx hp)
        obtain ⟨p, hp1, hp2⟩ := f5 x (hcu.trans (.step w x hw hx hp)) hxu
        rw [cast_eq hp1 hp] at hp2
        exact .step _ _ ih ((f2 x (hcu.trans (.step w x hw hx hp))).lt hv) hp2
    · induction hx with
      | refl => exact ⟨c, .refl, rfl⟩
      | step y x hy hx hp ih =>
        obtain ⟨w', hw', rfl⟩ := ih
        have hvx : Desc n par v x := (desc_kid (hk c hc)).trans (.step _ x hy hx hp)
        have hne : x ≠ v := fun e => not_desc hh (hk c hc) (e ▸ .step _ x hy hx hp)
        obtain ⟨w, p, hw, rfl, hpd, hwn, h1, h2⟩ := back x hvx hne
        have h3 := f4 p w' hpd (hcu.trans hw') (cast_eq h2 hp)
        rw [h3] at h1
        exact ⟨w, .step w' w hw' hwn h1, rfl⟩

open Classical in
theorem kids_iso (hh : Height n par h) {g : Nat → Nat} (hg : KidIso n par u v g) : Iso n par u v := by
  obtain ⟨g1, g2, g3, g4⟩ := hg
  have hF : ∀ c, ∃ f : Nat → Nat, c ∈ kids n par u → f c = g c ∧ (∀ w, Desc n par c w → Desc n par (g c) (f w)) ∧
      (∀ x, Desc n par (g c) x → ∃ w, Desc n par c w ∧ f w = x) ∧
      (∀ w w', Desc n par c w → Desc n par c w' → f w = f w' → w = w') ∧
      ∀ w, Desc n par c w → w ≠ c → ∃ p : Nat, par w = (p : Int) ∧ par (f w) = (f p : Int) := fun c => by
    by_cases hc : c ∈ kids n par u
    · obtain ⟨f, hf⟩ := g4 c hc
      exact ⟨f, fun _ => hf⟩
    · exact ⟨id, fun e => absurd e hc⟩
  choose F hF using hF
  -- the child above a vertex
  have hC : ∀ w, ∃ c, (∃ c ∈ kids n par u, Desc n par c w) → c ∈ kids n par u ∧ Desc n par c w := fun w => by
    by_cases e : ∃ c ∈ kids n par u, Desc n par c w
    · obtain ⟨c, hc⟩ := e; exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun c => absurd c e⟩
  choose C hC using hC
  have hCe : ∀ c ∈ kids n par u, ∀ w, Desc n par c w → C w = c := fun c hc w hw => by
    obtain ⟨a, b⟩ := hC w ⟨c, hc, hw⟩
    exact kid_unique hh a hc b hw
  have hne : ∀ c ∈ kids n par u, ∀ w, Desc n par c w → w ≠ u := fun c hc w hw e => not_desc hh hc (e ▸ hw)
  have hne' : ∀ c ∈ kids n par v, ∀ w, Desc n par c w → w ≠ v := fun c hc w hw e => not_desc hh hc (e ▸ hw)
  obtain ⟨f, hf⟩ : ∃ f : Nat → Nat, f = fun w => if w = u then v else F (C w) w := ⟨_, rfl⟩
  have fu : f u = v := by rw [hf]; simp
  have fk : ∀ c ∈ kids n par u, ∀ w, Desc n par c w → f w = F c w := fun c hc w hw => by
    rw [hf]
    show (if w = u then v else F (C w) w) = _
    rw [ite_eq_right (hne c hc w hw), hCe c hc w hw]
  refine ⟨f, fu, fun w hw => ?_, fun x hx => ?_, fun w w' hw hw' e => ?_, fun w hw hwu => ?_⟩
  · rcases hw.top with rfl | ⟨c, hc, d⟩
    · rw [fu]; exact .refl
    · rw [fk c hc w d]
      exact (desc_kid (g1 c hc)).trans ((hF c hc).2.1 w d)
  · rcases hx.top with rfl | ⟨x', hx', d⟩
    · exact ⟨u, .refl, fu⟩
    · obtain ⟨c, hc, rfl⟩ := g2 x' hx'
      obtain ⟨w, hw, e⟩ := (hF c hc).2.2.1 x d
      exact ⟨w, (desc_kid hc).trans hw, by rw [fk c hc w hw, e]⟩
  · rcases hw.top with rfl | ⟨c, hc, d⟩ <;> rcases hw'.top with rfl | ⟨c', hc', d'⟩
    · rfl
    · rw [fu, fk c' hc' w' d'] at e
      exact absurd e.symm (hne' _ (g1 c' hc') _ ((hF c' hc').2.1 w' d'))
    · rw [fu, fk c hc w d] at e
      exact absurd e (hne' _ (g1 c hc) _ ((hF c hc).2.1 w d))
    · rw [fk c hc w d, fk c' hc' w' d'] at e
      have h1 := (hF c hc).2.1 w d
      have h2 := (hF c' hc').2.1 w' d'
      rw [← e] at h2
      have h3 := g3 c hc c' hc' (kid_unique hh (g1 c hc) (g1 c' hc') h1 h2)
      subst h3
      exact (hF c hc).2.2.2.1 w w' d d' e
  · rcases hw.top with e | ⟨c, hc, d⟩
    · exact absurd e hwu
    · by_cases hwc : w = c
      · subst hwc
        refine ⟨u, (mem_kids.mp hc).2, ?_⟩
        rw [fu, fk w hc w .refl, (hF w hc).1]
        exact (mem_kids.mp (g1 w hc)).2
      · obtain ⟨p, hp, hp2⟩ := (hF c hc).2.2.2.2 w d hwc
        obtain ⟨q, hq, -, hq2⟩ := d.up hwc
        rw [cast_eq hq2 hp] at hq
        exact ⟨p, hp, by rw [fk c hc w d, fk c hc p hq]; exact hp2⟩

/-- Finite sets with equal multisets of the images have a bijection. -/
theorem exists_bij {N : Nat → Int} (A : Finset Nat) : ∀ B : Finset Nat, A.val.map N = B.val.map N →
    ∃ g : Nat → Nat, (∀ a ∈ A, g a ∈ B) ∧ (∀ b ∈ B, ∃ a ∈ A, g a = b) ∧ (∀ a ∈ A, ∀ a' ∈ A, g a = g a' → a = a') ∧
      ∀ a ∈ A, N a = N (g a) := by
  induction A using Finset.induction_on with
  | empty =>
    intro B h
    have hB : B = ∅ := by
      have := congrArg Multiset.card h
      simp at this
      exact (Finset.card_eq_zero.mp this.symm)
    subst hB
    exact ⟨id, by simp, by simp, by simp, by simp⟩
  | insert a A ha ih =>
    intro B h
    rw [insert_val_of_notMem ha, Multiset.map_cons] at h
    have hm : N a ∈ B.val.map N := by rw [← h]; exact Multiset.mem_cons_self _ _
    obtain ⟨b, hb, hab⟩ := Multiset.mem_map.mp hm
    have hB : B = insert b (B.erase b) := (insert_erase hb).symm
    rw [hB, insert_val_of_notMem (notMem_erase b B), Multiset.map_cons, hab, Multiset.cons_inj_right] at h
    obtain ⟨g, g1, g2, g3, g4⟩ := ih (B.erase b) h
    have hne : ∀ x ∈ A, x ≠ a := fun x hx e => ha (e ▸ hx)
    refine ⟨fun x => if x = a then b else g x, fun x hx => ?_, fun y hy => ?_, fun x hx x' hx' e => ?_, fun x hx => ?_⟩
    · rcases mem_insert.mp hx with rfl | hx
      · simpa using hb
      · simp only [ite_eq_right (hne x hx)]; exact mem_of_mem_erase (g1 x hx)
    · by_cases c : y = b
      · exact ⟨a, mem_insert_self _ _, by simp [c]⟩
      · obtain ⟨x, hx, e⟩ := g2 y (mem_erase.mpr ⟨c, hy⟩)
        exact ⟨x, mem_insert_of_mem hx, by simp only [ite_eq_right (hne x hx)]; exact e⟩
    · rcases mem_insert.mp hx with h1 | h1 <;> rcases mem_insert.mp hx' with h2 | h2
      · rw [h1, h2]
      · simp only [h1, ite_true, ite_eq_right (hne x' h2)] at e
        exact absurd e.symm (mem_erase.mp (g1 x' h2)).1
      · simp only [h2, ite_true, ite_eq_right (hne x h1)] at e
        exact absurd e (mem_erase.mp (g1 x h1)).1
      · simp only [ite_eq_right (hne x h1), ite_eq_right (hne x' h2)] at e
        exact g3 x h1 x' h2 e
    · rcases mem_insert.mp hx with rfl | hx
      · simp [hab]
      · simp only [ite_eq_right (hne x hx)]; exact g4 x hx

/-- The numbers that are equal for equal multisets of the numbers of the children are the isomorphism classes. -/
theorem num_iff (hh : Height n par h) {N : Nat → Int}
    (hN : ∀ u < n, ∀ v < n, (N u = N v ↔ (kids n par u).val.map N = (kids n par v).val.map N)) :
    ∀ u < n, ∀ v < n, (N u = N v ↔ Iso n par u v) := by
  intro u hu
  induction hd : h u using Nat.strong_induction_on generalizing u with
  | _ d ih =>
    intro v hv
    have hk : ∀ c ∈ kids n par u, ∀ x ∈ kids n par v, (N c = N x ↔ Iso n par c x) := fun c hc x hx =>
      ih (h c) (hd ▸ hh c u (mem_kids.mp hc).1 (mem_kids.mp hc).2) c (mem_kids.mp hc).1 rfl x (mem_kids.mp hx).1
    rw [hN u hu v hv]
    constructor
    · intro e
      obtain ⟨g, g1, g2, g3, g4⟩ := exists_bij _ _ e
      exact kids_iso hh ⟨g1, g2, g3, fun c hc => (hk c hc _ (g1 c hc)).mp (g4 c hc)⟩
    · intro e
      obtain ⟨g, g1, g2, g3, g4⟩ := iso_kids hh hv e
      have hi : (kids n par u).image g = kids n par v := by
        ext x
        rw [mem_image]
        exact ⟨fun ⟨c, hc, e⟩ => e ▸ g1 c hc, fun hx => g2 x hx⟩
      rw [← hi, image_val_of_injOn (fun a ha b hb e => g3 a ha b hb e), Multiset.map_map]
      exact Multiset.map_congr rfl fun c hc => (hk c hc _ (g1 c hc)).mpr (g4 c hc)

/-- The vertices have at most `n` children together. -/
theorem sum_kids (S : Finset Nat) : ∑ v ∈ S, (kids n par v).card ≤ n := by
  rw [← card_biUnion fun a _ b _ hab => by
    refine disjoint_left.mpr ?_
    intro x hx hy
    exact hab (cast_eq (mem_kids.mp hx).2 (mem_kids.mp hy).2)]
  refine (card_le_card (t := range n) fun x hx => ?_).trans (by simp)
  obtain ⟨v, _, hx⟩ := mem_biUnion.mp hx
  exact mem_range.mpr (mem_kids.mp hx).1

end Proofs.Math.TreeIso
