import Mathlib.Tactic.Ring

/-! # Longest common subsequences and edit distance (library/array/lcs.hpp)

`lcsLen` is the length of a longest common subsequence (`sublist_le`). `ed` is the edit distance: `Edits k a b` says
that `k` insertions, deletions and replacements of one element turn `a` into `b`; `edits_ed` and `ed_le` say that
`ed a b` is the least such `k`. -/

namespace Proofs.LcsMath

variable {T : Type} [DecidableEq T]

def lcsLen : List T → List T → Nat
  | [], _ => 0
  | _ :: _, [] => 0
  | x :: xs, y :: ys => if x = y then lcsLen xs ys + 1 else max (lcsLen xs (y :: ys)) (lcsLen (x :: xs) ys)
termination_by a b => a.length + b.length

theorem lcsLen_nil_right (a : List T) : lcsLen a [] = 0 := by cases a <;> simp [lcsLen]

theorem sublist_le (a b : List T) : ∀ s : List T, s.Sublist a → s.Sublist b → s.length ≤ lcsLen a b := by
  induction a, b using lcsLen.induct with
  | case1 b => intro s h _; rw [List.sublist_nil.1 h]; simp
  | case2 x xs => intro s _ h; rw [List.sublist_nil.1 h]; simp
  | case3 xs x ys ih =>
    intro s h h'
    rw [lcsLen, if_pos rfl]
    cases s with
    | nil => simp
    | cons c s =>
      have tl : ∀ {z : T} {zs : List T}, (c :: s).Sublist (z :: zs) → s.Sublist zs := by
        intro z zs h
        cases h with
        | cons _ h => exact (List.sublist_cons_self c s).trans h
        | cons_cons _ h => exact h
      have := ih s (tl h) (tl h')
      simp only [List.length_cons]; omega
  | case4 x xs y ys hne ih1 ih2 =>
    intro s h h'
    rw [lcsLen, if_neg hne]
    cases h with
    | cons _ h => exact le_trans (ih1 s h h') (le_max_left _ _)
    | cons_cons _ h =>
      rename_i s
      cases h' with
      | cons _ h' => exact le_trans (ih2 _ (List.Sublist.cons_cons _ h) h') (le_max_right _ _)
      | cons_cons _ h' => exact absurd rfl hne

/-- One insertion, deletion or replacement. -/
inductive Edit : List T → List T → Prop
  | ins (c : T) (l : List T) : Edit l (c :: l)
  | del (c : T) (l : List T) : Edit (c :: l) l
  | rep (c d : T) (l : List T) : Edit (c :: l) (d :: l)
  | cons (x : T) {l l' : List T} : Edit l l' → Edit (x :: l) (x :: l')

/-- `k` edits turn `a` into `b`. -/
inductive Edits : Nat → List T → List T → Prop
  | zero (a : List T) : Edits 0 a a
  | succ {k : Nat} {a b c : List T} : Edits k a b → Edit b c → Edits (k + 1) a c

def ed : List T → List T → Nat
  | [], b => b.length
  | _ :: xs, [] => xs.length + 1
  | x :: xs, y :: ys => if x = y then ed xs ys else min (ed xs ys) (min (ed xs (y :: ys)) (ed (x :: xs) ys)) + 1
termination_by a b => a.length + b.length

theorem ed_nil_right (a : List T) : ed a [] = a.length := by cases a <;> simp [ed]

/-- An alignment of `a` and `b` of cost `k`. -/
inductive Al : List T → List T → Nat → Prop
  | nil : Al [] [] 0
  | del (x : T) {a b : List T} {k : Nat} : Al a b k → Al (x :: a) b (k + 1)
  | ins (y : T) {a b : List T} {k : Nat} : Al a b k → Al a (y :: b) (k + 1)
  | sub (x y : T) {a b : List T} {k : Nat} : Al a b k → Al (x :: a) (y :: b) (k + 1)
  | keep (x : T) {a b : List T} {k : Nat} : Al a b k → Al (x :: a) (x :: b) k

theorem al_refl (a : List T) : Al a a 0 := by
  induction a with
  | nil => exact .nil
  | cons x a ih => exact .keep x ih

theorem al_symm {a b : List T} {k : Nat} (h : Al a b k) : Al b a k := by
  induction h with
  | nil => exact .nil
  | del x _ ih => exact .ins x ih
  | ins x _ ih => exact .del x ih
  | sub x y _ ih => exact .sub y x ih
  | keep x _ ih => exact .keep x ih

theorem al_length {a b : List T} {k : Nat} (h : Al a b k) : a.length ≤ b.length + k ∧ b.length ≤ a.length + k := by
  induction h <;> simp only [List.length_cons, List.length_nil] at * <;> omega

theorem al_del {a b0 : List T} {k : Nat} (h : Al a b0 k) : ∀ y b, b0 = y :: b → ∃ k' ≤ k + 1, Al a b k' := by
  induction h with
  | nil => intro y b e; exact absurd e (by simp)
  | del x h ih =>
    intro y b e
    obtain ⟨k', hk, h'⟩ := ih y b e
    exact ⟨k' + 1, by omega, .del x h'⟩
  | ins z h ih =>
    intro y b e
    obtain ⟨_, rfl⟩ := List.cons.inj e
    exact ⟨_, by omega, h⟩
  | sub x z h ih =>
    intro y b e
    obtain ⟨_, rfl⟩ := List.cons.inj e
    exact ⟨_, Nat.le_succ _, .del x h⟩
  | keep x h ih =>
    intro y b e
    obtain ⟨_, rfl⟩ := List.cons.inj e
    exact ⟨_, le_refl _, .del x h⟩

theorem al_rep {a b0 : List T} {k : Nat} (h : Al a b0 k) (d : T) :
    ∀ y b, b0 = y :: b → ∃ k' ≤ k + 1, Al a (d :: b) k' := by
  induction h with
  | nil => intro y b e; exact absurd e (by simp)
  | del x h ih =>
    intro y b e
    obtain ⟨k', hk, h'⟩ := ih y b e
    exact ⟨k' + 1, by omega, .del x h'⟩
  | ins z h ih =>
    intro y b e
    obtain ⟨_, rfl⟩ := List.cons.inj e
    exact ⟨_, by omega, .ins d h⟩
  | sub x z h ih =>
    intro y b e
    obtain ⟨_, rfl⟩ := List.cons.inj e
    exact ⟨_, by omega, .sub x d h⟩
  | keep x h ih =>
    intro y b e
    obtain ⟨_, rfl⟩ := List.cons.inj e
    exact ⟨_, le_refl _, .sub x d h⟩

theorem al_cons {a b0 : List T} {k : Nat} (h : Al a b0 k) (l l' : List T)
    (H : ∀ a k, Al a l k → ∃ k' ≤ k + 1, Al a l' k') : ∀ y, b0 = y :: l → ∃ k' ≤ k + 1, Al a (y :: l') k' := by
  induction h with
  | nil => intro y e; exact absurd e (by simp)
  | del x h ih =>
    intro y e
    obtain ⟨k', hk, h'⟩ := ih y e
    exact ⟨k' + 1, by omega, .del x h'⟩
  | ins z h ih =>
    intro y e
    obtain ⟨_, rfl⟩ := List.cons.inj e
    obtain ⟨k', hk, h'⟩ := H _ _ h
    exact ⟨k' + 1, by omega, .ins y h'⟩
  | sub x z h ih =>
    intro y e
    obtain ⟨_, rfl⟩ := List.cons.inj e
    obtain ⟨k', hk, h'⟩ := H _ _ h
    exact ⟨k' + 1, by omega, .sub x y h'⟩
  | keep x h ih =>
    intro y e
    obtain ⟨rfl, rfl⟩ := List.cons.inj e
    obtain ⟨k', hk, h'⟩ := H _ _ h
    exact ⟨k', by omega, .keep _ h'⟩

theorem al_edit {b c : List T} (e : Edit b c) : ∀ a k, Al a b k → ∃ k' ≤ k + 1, Al a c k' := by
  induction e with
  | ins c l => intro a k h; exact ⟨_, le_refl _, .ins c h⟩
  | del c l => intro a k h; exact al_del h _ _ rfl
  | rep c d l => intro a k h; exact al_rep h d _ _ rfl
  | cons x _ ih => intro a k h; exact al_cons h _ _ ih x rfl

theorem edits_al {k : Nat} {a b : List T} (h : Edits k a b) : ∃ k' ≤ k, Al a b k' := by
  induction h with
  | zero a => exact ⟨0, le_refl _, al_refl a⟩
  | succ _ e ih =>
    obtain ⟨k', hk, h'⟩ := ih
    obtain ⟨k'', hk', h''⟩ := al_edit e _ _ h'
    exact ⟨k'', by omega, h''⟩

theorem ed_le_al (a b : List T) : ∀ k, Al a b k → ed a b ≤ k := by
  induction a, b using ed.induct with
  | case1 b => intro k h; have := (al_length h).2; rw [ed]; simpa using this
  | case2 x xs => intro k h; have := (al_length h).1; rw [ed]; simpa using this
  | case3 xs x ys ih =>
    intro k h
    rw [ed, if_pos rfl]
    cases h with
    | del _ h =>
      obtain ⟨k', hk, h'⟩ := al_del h _ _ rfl
      exact le_trans (ih _ h') hk
    | ins _ h =>
      obtain ⟨k', hk, h'⟩ := al_del (al_symm h) _ _ rfl
      exact le_trans (ih _ (al_symm h')) hk
    | sub _ _ h => have := ih _ h; omega
    | keep _ h => exact ih _ h
  | case4 x xs y ys hne ih1 ih2 ih3 =>
    intro k h
    rw [ed, if_neg hne]
    cases h with
    | del _ h => have := ih2 _ h; omega
    | ins _ h => have := ih3 _ h; omega
    | sub _ _ h => have := ih1 _ h; omega
    | keep _ h => exact absurd rfl hne

theorem al_ed (a b : List T) : Al a b (ed a b) := by
  induction a, b using ed.induct with
  | case1 b =>
    rw [ed]
    induction b with
    | nil => exact .nil
    | cons y b ih => exact .ins y ih
  | case2 x xs =>
    rw [ed]
    have : Al xs ([] : List T) xs.length := by
      induction xs with
      | nil => exact .nil
      | cons y b ih => exact .del y ih
    exact .del x this
  | case3 xs x ys ih => rw [ed, if_pos rfl]; exact .keep x ih
  | case4 x xs y ys hne ih1 ih2 ih3 =>
    rw [ed, if_neg hne]
    rcases min_choice (ed xs ys) (min (ed xs (y :: ys)) (ed (x :: xs) ys)) with h | h
    · rw [h]; exact .sub x y ih1
    · rw [h]
      rcases min_choice (ed xs (y :: ys)) (ed (x :: xs) ys) with h | h
      · rw [h]; exact .del x ih2
      · rw [h]; exact .ins y ih3

theorem edits_cons (x : T) {k : Nat} {a b : List T} (h : Edits k a b) : Edits k (x :: a) (x :: b) := by
  induction h with
  | zero a => exact .zero _
  | succ _ e ih => exact .succ ih (.cons x e)

theorem edits_first {k : Nat} {a a' b : List T} (e : Edit a' a) (h : Edits k a b) : Edits (k + 1) a' b := by
  induction h with
  | zero a => exact .succ (.zero _) e
  | succ _ e' ih => exact .succ (ih e) e'

theorem al_edits {k : Nat} {a b : List T} (h : Al a b k) : Edits k a b := by
  induction h with
  | nil => exact .zero _
  | del x _ ih => exact edits_first (.del x _) ih
  | ins y _ ih => exact .succ ih (.ins y _)
  | sub x y _ ih => exact edits_first (.rep x y _) (edits_cons y ih)
  | keep x _ ih => exact edits_cons x ih

/-- `ed a b` edits suffice. -/
theorem edits_ed (a b : List T) : Edits (ed a b) a b := al_edits (al_ed a b)

/-- No fewer edits suffice. -/
theorem ed_le {k : Nat} {a b : List T} (h : Edits k a b) : ed a b ≤ k := by
  obtain ⟨k', hk, h'⟩ := edits_al h
  exact le_trans (ed_le_al a b _ h') hk

end Proofs.LcsMath
