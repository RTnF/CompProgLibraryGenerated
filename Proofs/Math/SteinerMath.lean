import Proofs.Math.BitwiseMath
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Minimum Steiner trees (the mathematics of `cp::steiner_tree`)

The submasks `Y` of a mask `X` (`Y &&& X = Y`) are visited in the decreasing order by `Y ↦ (Y - 1) &&& X`
(`le_pred`); their number is `cnt X`, and the sum of the numbers over the masks less than `2 ^ k` is `3 ^ k`
(`sum_cnt`).

`lower`: let `f X v` be zero for the empty set, not positive for a single terminal at `v`, subadditive for the split of
the set at `v`, and increase by at most the weight along an edge. Then `f X v` is at most the weight of every set of
edges connecting `v` and the terminals of `X`. -/

namespace Proofs.Math.Steiner

/-! ## Submasks -/

theorem sub_iff (Y X : Nat) : Y &&& X = Y ↔ (Y / 2 &&& X / 2 = Y / 2) ∧ (Y % 2 = 1 → X % 2 = 1) := by
  have h1 : (Y &&& X) / 2 = Y / 2 &&& X / 2 := Nat.and_div_two
  have h2 := Nat.and_mod_two_eq_one (a := Y) (b := X)
  constructor
  · intro h
    rw [h] at h1 h2
    exact ⟨h1.symm, fun h => (h2.mp h).2⟩
  · rintro ⟨a, b⟩
    rw [a] at h1
    have : (Y &&& X) % 2 = 1 ↔ Y % 2 = 1 := h2.trans ⟨fun h => h.1, fun h => ⟨h, b h⟩⟩
    omega

theorem sub_le {Y X : Nat} (h : Y &&& X = Y) : Y ≤ X := by rw [← h]; exact Nat.and_le_right

/-- The next submask. -/
theorem pred_odd {Y X : Nat} (h : Y &&& X = Y) (hY : Y % 2 = 1) : (Y - 1) &&& X = Y - 1 := by
  rw [sub_iff]
  have := (sub_iff Y X).mp h
  rw [show (Y - 1) / 2 = Y / 2 by omega]
  exact ⟨this.1, fun h => by omega⟩

theorem pred_even {Y X : Nat} (hY : Y % 2 = 0) (h0 : 0 < Y) :
    ((Y - 1) &&& X) / 2 = (Y / 2 - 1) &&& (X / 2) ∧ ((Y - 1) &&& X) % 2 = X % 2 := by
  have h1 : ((Y - 1) &&& X) / 2 = (Y - 1) / 2 &&& X / 2 := Nat.and_div_two
  have h2 := Nat.and_mod_two_eq_one (a := Y - 1) (b := X)
  refine ⟨by rw [h1]; congr 1; omega, ?_⟩
  have h3 : ((Y - 1) &&& X) % 2 = 1 ↔ X % 2 = 1 := h2.trans ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
  omega

theorem sub_pred (Y X : Nat) : (Y &&& X) &&& X = Y &&& X := by rw [Nat.and_assoc, Nat.and_self]

/-- `(Y - 1) &&& X` is the greatest submask less than `Y`. -/
theorem le_pred : ∀ X Y Z : Nat, Y &&& X = Y → Z &&& X = Z → Z < Y → Z ≤ (Y - 1) &&& X := by
  intro X
  induction X using Nat.strong_induction_on with
  | _ X ih =>
    intro Y Z hY hZ hlt
    have hYX := sub_le hY
    by_cases c : Y % 2 = 1
    · rw [pred_odd hY c]; omega
    · obtain ⟨p1, p2⟩ := pred_even (X := X) (by omega : Y % 2 = 0) (by omega)
      have g1 := ((sub_iff Y X).mp hY).1
      have g2 := (sub_iff Z X).mp hZ
      have := ih (X / 2) (by omega) (Y / 2) (Z / 2) g1 g2.1 (by omega)
      rw [← p1] at this
      have g3 := g2.2
      omega

/-- The number of submasks. -/
def cnt (X : Nat) : Nat := if h : X = 0 then 1 else (if X % 2 = 1 then 2 else 1) * cnt (X / 2)
termination_by X
decreasing_by omega

/-- The number of the submasks less than `Y`. -/
def rnk (X Y : Nat) : Nat := if h : X = 0 then 0 else if X % 2 = 1 then 2 * rnk (X / 2) (Y / 2) + Y % 2 else rnk (X / 2) (Y / 2)
termination_by X
decreasing_by all_goals omega

theorem cnt_zero : cnt 0 = 1 := by rw [cnt]; rfl

theorem cnt_even (X : Nat) : cnt (2 * X) = cnt X := by
  by_cases c : X = 0
  · subst c; rfl
  · rw [cnt, dif_neg (by omega), if_neg (by omega), Nat.one_mul, show 2 * X / 2 = X by omega]

theorem cnt_odd (X : Nat) : cnt (2 * X + 1) = 2 * cnt X := by
  rw [cnt, dif_neg (by omega), if_pos (by omega), show (2 * X + 1) / 2 = X by omega]

theorem rnk_lt : ∀ X Y : Nat, rnk X Y < cnt X := by
  intro X
  induction X using Nat.strong_induction_on with
  | _ X ih =>
    intro Y
    rw [rnk, cnt]
    by_cases c : X = 0
    · simp [c]
    · rw [dif_neg c, dif_neg c]
      have := ih (X / 2) (by omega) (Y / 2)
      split <;> omega

theorem rnk_pred : ∀ X Y : Nat, Y &&& X = Y → 0 < Y → rnk X ((Y - 1) &&& X) + 1 = rnk X Y := by
  intro X
  induction X using Nat.strong_induction_on with
  | _ X ih =>
    intro Y hY h0
    have hYX := sub_le hY
    have g := (sub_iff Y X).mp hY
    have u : ∀ Z, rnk X Z = if X % 2 = 1 then 2 * rnk (X / 2) (Z / 2) + Z % 2 else rnk (X / 2) (Z / 2) := fun Z => by
      rw [rnk, dif_neg (by omega)]
    rw [u, u Y]
    by_cases c : Y % 2 = 1
    · rw [pred_odd hY c, if_pos (g.2 c), if_pos (g.2 c), show (Y - 1) / 2 = Y / 2 by omega]
      omega
    · obtain ⟨p1, p2⟩ := pred_even (X := X) (by omega : Y % 2 = 0) h0
      have := ih (X / 2) (by omega) (Y / 2) g.1 (by omega)
      rw [p1, p2]
      split <;> omega

theorem sum_two (f : Nat → Nat) (N : Nat) :
    ∑ x ∈ Finset.range (2 * N), f x = ∑ x ∈ Finset.range N, (f (2 * x) + f (2 * x + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ, Nat.add_assoc]

theorem sum_cnt (k : Nat) : ∑ x ∈ Finset.range (2 ^ k), cnt x = 3 ^ k := by
  induction k with
  | zero => simp [cnt_zero]
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_comm, sum_two]
    simp only [cnt_even, cnt_odd]
    rw [show (fun x => cnt x + 2 * cnt x) = fun x => 3 * cnt x from funext (fun x => by ring), ← Finset.mul_sum, ih]
    ring

/-- The bits of the rest. -/
theorem testBit_sub : ∀ (i X Y : Nat), Y &&& X = Y → (X - Y).testBit i = (X.testBit i && !Y.testBit i) := by
  intro i
  induction i with
  | zero =>
    intro X Y h
    have g := (sub_iff Y X).mp h
    have l := sub_le h
    have l2 := sub_le g.1
    have g2 := g.2
    simp only [Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one X with a | a <;> rcases Nat.mod_two_eq_zero_or_one Y with b | b
    · have : (X - Y) % 2 = 0 := by omega
      simp [a, b, this]
    · omega
    · have : (X - Y) % 2 = 1 := by omega
      simp [a, b, this]
    · have : (X - Y) % 2 = 0 := by omega
      simp [a, b, this]
  | succ i ih =>
    intro X Y h
    have g := (sub_iff Y X).mp h
    have l := sub_le h
    have l2 := sub_le g.1
    have g2 := g.2
    rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ, ← ih _ _ g.1]
    congr 1
    omega

theorem sub_rest {X Y : Nat} (h : Y &&& X = Y) : (X - Y) &&& X = X - Y := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, testBit_sub i X Y h]
  cases X.testBit i <;> simp

/-- The submask of the elements satisfying `P`. -/
theorem exists_sub : ∀ (X : Nat) (P : Nat → Prop), ∃ Y, Y &&& X = Y ∧ ∀ i, Y.testBit i = true ↔ (X.testBit i = true ∧ P i) := by
  intro X
  induction X using Nat.strong_induction_on with
  | _ X ih =>
    intro P
    by_cases c : X = 0
    · exact ⟨0, by simp, fun i => by simp [c]⟩
    · obtain ⟨Y, h1, h2⟩ := ih (X / 2) (by omega) (fun i => P (i + 1))
      by_cases hP : X % 2 = 1 ∧ P 0
      · refine ⟨2 * Y + 1, (sub_iff _ _).mpr ⟨?_, fun _ => hP.1⟩, fun i => ?_⟩
        · rw [show (2 * Y + 1) / 2 = Y by omega]; exact h1
        · cases i with
          | zero => simp [Nat.testBit_zero, hP.1, hP.2]
          | succ i => rw [Nat.testBit_succ, Nat.testBit_succ, show (2 * Y + 1) / 2 = Y by omega]; exact h2 i
      · refine ⟨2 * Y, (sub_iff _ _).mpr ⟨?_, fun h => by omega⟩, fun i => ?_⟩
        · rw [show 2 * Y / 2 = Y by omega]; exact h1
        · cases i with
          | zero => simp only [Nat.testBit_zero, decide_eq_true_eq]; constructor <;> intro h <;> [omega; exact absurd h hP]
          | succ i => rw [Nat.testBit_succ, Nat.testBit_succ, show 2 * Y / 2 = Y by omega]; exact h2 i

theorem sub_pow {X i : Nat} (h : X.testBit i = true) : 2 ^ i &&& X = 2 ^ i := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, Nat.testBit_two_pow]
  by_cases c : i = j
  · subst c; simp [h]
  · simp [c]

/-! ## Connection -/

/-- An edge of the set `F` (the edge `e` connects `a e` and `b e`). -/
def Adj (a b : Nat → Nat) (F : Finset Nat) (x y : Nat) : Prop :=
  ∃ e ∈ F, (x = a e ∧ y = b e) ∨ (x = b e ∧ y = a e)

/-- `x` and `y` are connected by the edges of `F`. -/
def Conn (a b : Nat → Nat) (F : Finset Nat) (x y : Nat) : Prop := Relation.ReflTransGen (Adj a b F) x y

variable {a b : Nat → Nat} {F F' : Finset Nat} {x y z : Nat}

theorem Conn.refl (x : Nat) : Conn a b F x x := Relation.ReflTransGen.refl

theorem Conn.trans (h : Conn a b F x y) (h' : Conn a b F y z) : Conn a b F x z := Relation.ReflTransGen.trans h h'

theorem Adj.symm (h : Adj a b F x y) : Adj a b F y x := by
  obtain ⟨e, he, h | h⟩ := h
  · exact ⟨e, he, Or.inr ⟨h.2, h.1⟩⟩
  · exact ⟨e, he, Or.inl ⟨h.2, h.1⟩⟩

theorem Adj.con (h : Adj a b F x y) : Conn a b F x y := Relation.ReflTransGen.single h

theorem Conn.symm (h : Conn a b F x y) : Conn a b F y x := by
  induction h with
  | refl => exact Conn.refl _
  | tail _ h ih => exact h.symm.con.trans ih

theorem Conn.mono (hF : F ⊆ F') (h : Conn a b F x y) : Conn a b F' x y := by
  induction h with
  | refl => exact Conn.refl _
  | tail _ h ih =>
    obtain ⟨e, he, h⟩ := h
    exact ih.trans (Adj.con ⟨e, hF he, h⟩)

/-- The edges connected with `v` are enough to reach the vertices connected with `v`. -/
theorem Conn.comp {G : Finset Nat} {v : Nat} (hG : ∀ e ∈ F, Conn a b F v (a e) → e ∈ G) (h : Conn a b F v x) : Conn a b G v x := by
  induction h with
  | refl => exact Conn.refl _
  | tail h' h ih =>
    obtain ⟨e, he, h⟩ := h
    refine ih.trans (Adj.con ⟨e, hG e he ?_, h⟩)
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h'
    · exact Conn.trans h' (Adj.con ⟨e, he, Or.inr ⟨rfl, rfl⟩⟩)

theorem con_isolated {v : Nat} (hv : ∀ e ∈ F, a e ≠ v ∧ b e ≠ v) (h : Conn a b F v x) : x = v := by
  induction h with
  | refl => rfl
  | tail _ h ih =>
    obtain ⟨e, he, h⟩ := h
    have := hv e he
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact absurd (h1.symm.trans ih) this.1
    · exact absurd (h1.symm.trans ih) this.2

/-- Without the edge `e` between `v` and `w`, one of them is still connected. -/
theorem con_erase {e v w : Nat} (he : (v = a e ∧ w = b e) ∨ (v = b e ∧ w = a e)) (h : Conn a b F v x) :
    Conn a b (F.erase e) v x ∨ Conn a b (F.erase e) w x := by
  induction h with
  | refl => exact Or.inl (Conn.refl _)
  | @tail y z _ h ih =>
    obtain ⟨g, hg, h⟩ := h
    by_cases c : g = e
    · subst c
      have : z = v ∨ z = w := by omega
      rcases this with rfl | rfl
      · exact Or.inl (Conn.refl _)
      · exact Or.inr (Conn.refl _)
    · have h1 : Conn a b (F.erase e) y z := Adj.con ⟨g, Finset.mem_erase.mpr ⟨c, hg⟩, h⟩
      exact ih.imp (fun h => h.trans h1) (fun h => h.trans h1)

/-! ## The lower bound -/

/-- The weight of a set of edges. -/
def wt (c : Nat → Int) (F : Finset Nat) : Int := ∑ e ∈ F, c e

theorem wt_nonneg {c : Nat → Int} {m : Nat} (hc : ∀ e < m, 0 ≤ c e) (hF : F ⊆ Finset.range m) : 0 ≤ wt c F :=
  Finset.sum_nonneg (fun e he => hc e (Finset.mem_range.mp (hF he)))

theorem wt_mono {c : Nat → Int} {m : Nat} (hc : ∀ e < m, 0 ≤ c e) (hF' : F' ⊆ Finset.range m) (h : F ⊆ F') :
    wt c F ≤ wt c F' :=
  Finset.sum_le_sum_of_subset_of_nonneg h (fun e he _ => hc e (Finset.mem_range.mp (hF' he)))

theorem wt_union {c : Nat → Int} {m : Nat} (hc : ∀ e < m, 0 ≤ c e) (hF : F ⊆ Finset.range m) :
    wt c (F ∪ F') ≤ wt c F + wt c F' := by
  unfold wt
  rw [← Finset.sum_union_inter]
  have : 0 ≤ ∑ e ∈ F ∩ F', c e :=
    Finset.sum_nonneg (fun e he => hc e (Finset.mem_range.mp (hF (Finset.mem_inter.mp he).1)))
  omega

theorem wt_insert {c : Nat → Int} {m e : Nat} (hc : ∀ e < m, 0 ≤ c e) (he : e < m) :
    wt c (insert e F) ≤ wt c F + c e := by
  unfold wt
  by_cases h : e ∈ F
  · rw [Finset.insert_eq_of_mem h]; have := hc e he; omega
  · rw [Finset.sum_insert h]; omega

/-- What a table of the dynamic programming satisfies. -/
structure Sub (a b : Nat → Nat) (c : Nat → Int) (n m k : Nat) (t : Nat → Nat) (f : Nat → Nat → Int) : Prop where
  zero : ∀ v < n, f 0 v ≤ 0
  single : ∀ i < k, f (2 ^ i) (t i) ≤ 0
  edge : ∀ e < m, ∀ X < 2 ^ k, f X (a e) ≤ f X (b e) + c e ∧ f X (b e) ≤ f X (a e) + c e
  merge : ∀ X < 2 ^ k, ∀ Y, Y &&& X = Y → Y ≠ 0 → Y ≠ X → ∀ v < n, f X v ≤ f Y v + f (X - Y) v

variable {c : Nat → Int} {n m k : Nat} {t : Nat → Nat} {f : Nat → Nat → Int}

theorem Sub.here (h : Sub a b c n m k t f) {v : Nat} (hv : v < n) :
    ∀ X < 2 ^ k, (∀ i, X.testBit i = true → t i = v) → f X v ≤ 0 := by
  intro X
  induction X using Nat.strong_induction_on with
  | _ X ih =>
    intro hX hb
    by_cases c0 : X = 0
    · subst c0; exact h.zero v hv
    · obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero c0
      have hik : i < k := by
        by_contra hge
        rw [Proofs.BitwiseMath.testBit_high hX (by omega)] at hi
        exact absurd hi (by simp)
      have hs := sub_pow hi
      have hl := sub_le hs
      have hp : 0 < 2 ^ i := Nat.two_pow_pos i
      have h1 := h.single i hik
      rw [hb i hi] at h1
      by_cases ce : 2 ^ i = X
      · rw [← ce]; exact h1
      · have h2 := ih (X - 2 ^ i) (by omega) (by omega) (fun j hj => hb j (by
          rw [testBit_sub j X _ hs] at hj
          revert hj; cases X.testBit j <;> simp))
        have := h.merge X hX _ hs (by omega) ce v hv
        omega

theorem lower (h : Sub a b c n m k t f) (hc : ∀ e < m, 0 ≤ c e) (hab : ∀ e < m, a e < n ∧ b e < n) :
    ∀ N, ∀ F : Finset Nat, F.card ≤ N → F ⊆ Finset.range m → ∀ X < 2 ^ k, ∀ v < n,
      (∀ i, X.testBit i = true → Conn a b F v (t i)) → f X v ≤ wt c F := by
  classical
  intro N
  induction N with
  | zero =>
    intro F hF hm X hX v hv hb
    obtain rfl : F = ∅ := Finset.card_eq_zero.mp (by omega)
    exact h.here hv X hX (fun i hi => con_isolated (by simp) (hb i hi))
  | succ N ih =>
    intro F hF hm X hX v hv hb
    by_cases hi : ∃ e ∈ F, ∃ w, (v = a e ∧ w = b e) ∨ (v = b e ∧ w = a e)
    · obtain ⟨e, he, w, hw⟩ := hi
      have hem : e < m := Finset.mem_range.mp (hm he)
      have hwn : w < n := by have := hab e hem; omega
      have hcard : (F.erase e).card ≤ N := by rw [Finset.card_erase_of_mem he]; omega
      have hm' : F.erase e ⊆ Finset.range m := (Finset.erase_subset e F).trans hm
      have hF' : wt c F = wt c (F.erase e) + c e := (Finset.sum_erase_add F c he).symm
      have hce := hc e hem
      obtain ⟨Y, hY, hYb⟩ := exists_sub X (fun i => Conn a b (F.erase e) v (t i))
      have hYX := sub_le hY
      by_cases hall : Y = X
      · have := ih _ hcard hm' X hX v hv (fun i hi => ((hYb i).mp (hall ▸ hi)).2)
        omega
      · -- the rest is reached through the edge `e`
        have hrest : ∀ i, (X - Y).testBit i = true → Conn a b (F.erase e) w (t i) ∧ ¬ Conn a b (F.erase e) v (t i) := by
          intro i hi
          rw [testBit_sub i X Y hY, Bool.and_eq_true] at hi
          have hn : ¬ Conn a b (F.erase e) v (t i) := fun hc => by
            have := (hYb i).mpr ⟨hi.1, hc⟩
            rw [this] at hi; exact absurd hi.2 (by simp)
          exact ⟨(con_erase hw (hb i hi.1)).resolve_left hn, hn⟩
        have hvw : ¬ Conn a b (F.erase e) v w := by
          obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero (show X - Y ≠ 0 by omega)
          exact fun hc => (hrest i hi).2 (hc.trans (hrest i hi).1)
        have g1 : (F.erase e).filter (fun g => Conn a b (F.erase e) v (a g)) ⊆ F.erase e := Finset.filter_subset _ _
        have g2 : (F.erase e).filter (fun g => ¬ Conn a b (F.erase e) v (a g)) ⊆ F.erase e := Finset.filter_subset _ _
        have hw1 : wt c ((F.erase e).filter (fun g => Conn a b (F.erase e) v (a g))) +
            wt c ((F.erase e).filter (fun g => ¬ Conn a b (F.erase e) v (a g))) = wt c (F.erase e) :=
          Finset.sum_filter_add_sum_filter_not _ _ _
        have e2 := ih _ ((Finset.card_le_card g2).trans hcard) (g2.trans hm') (X - Y) (by omega) w hwn (fun i hi =>
          Conn.comp (fun g hg hc => Finset.mem_filter.mpr ⟨hg, fun hc' => hvw (hc'.trans hc.symm)⟩) (hrest i hi).1)
        have e3 : f (X - Y) v ≤ f (X - Y) w + c e := by
          have := h.edge e hem (X - Y) (by omega)
          rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
        by_cases h0 : Y = 0
        · subst h0
          have : 0 ≤ wt c ((F.erase e).filter (fun g => Conn a b (F.erase e) v (a g))) := wt_nonneg hc (g1.trans hm')
          rw [Nat.sub_zero] at e2 e3
          omega
        · have e1 := ih _ ((Finset.card_le_card g1).trans hcard) (g1.trans hm') Y (by omega) v hv (fun i hi =>
            Conn.comp (fun g hg hc => Finset.mem_filter.mpr ⟨hg, hc⟩) ((hYb i).mp hi).2)
          have := h.merge X hX Y hY h0 hall v hv
          omega
    · have : ∀ e ∈ F, a e ≠ v ∧ b e ≠ v := fun e he =>
        ⟨fun h => hi ⟨e, he, b e, Or.inl ⟨h.symm, rfl⟩⟩, fun h => hi ⟨e, he, a e, Or.inr ⟨h.symm, rfl⟩⟩⟩
      exact (h.here hv X hX (fun i hi => con_isolated this (hb i hi))).trans (wt_nonneg hc hm)

/-! ## The result -/

/-- The edges `F` connect all the terminals `t 0, ..., t (k - 1)`. -/
def Connects (a b : Nat → Nat) (k : Nat) (t : Nat → Nat) (F : Finset Nat) : Prop :=
  ∀ i < k, ∀ j < k, Conn a b F (t i) (t j)

/-- The least weight of the edges connecting the terminals. -/
def Opt (a b : Nat → Nat) (c : Nat → Int) (m k : Nat) (t : Nat → Nat) : Option Int → Prop
  | some w => (∃ F ⊆ Finset.range m, Connects a b k t F ∧ wt c F = w) ∧
      ∀ F ⊆ Finset.range m, Connects a b k t F → w ≤ wt c F
  | none => ∀ F ⊆ Finset.range m, ¬ Connects a b k t F

end Proofs.Math.Steiner
