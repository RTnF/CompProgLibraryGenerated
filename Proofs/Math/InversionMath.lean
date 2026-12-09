/-! Inversion counting: strict weak orders, the inversion number of a list, the cross count of two lists, and
how they behave under concatenation and permutation. -/

namespace Proofs.InversionMath

/-- A strict weak order (the C++ `Compare` requirement): irreflexive, transitive, and incomparability is
transitive. -/
structure StrictWeak (T : Type) [LT T] : Prop where
  irrefl : ∀ a : T, ¬ a < a
  trans : ∀ a b c : T, a < b → b < c → a < c
  incomp : ∀ a b c : T, ¬ a < b → ¬ b < a → ¬ b < c → ¬ c < b → ¬ a < c ∧ ¬ c < a

section
variable {T : Type} [LT T] [DecidableLT T]

theorem StrictWeak.asymm {T : Type} [LT T] (h : StrictWeak T) {a b : T} (ab : a < b) : ¬ b < a :=
  fun ba => h.irrefl a (h.trans a b a ab ba)

/-- `¬ b < a` is transitive. -/
theorem StrictWeak.le_trans {T : Type} [LT T] (h : StrictWeak T) {a b c : T} (ab : ¬ b < a) (bc : ¬ c < b) :
    ¬ c < a := by
  intro ca
  by_cases hbc : b < c
  · exact ab (h.trans b c a hbc ca)
  · by_cases hab : a < b
    · exact bc (h.trans c a b ca hab)
    · exact (h.incomp a b c hab ab hbc bc).2 ca

theorem StrictWeak.lt_of_lt_le {T : Type} [LT T] (h : StrictWeak T) {a b c : T} (ab : a < b) (bc : ¬ c < b) :
    a < c := by
  apply Classical.byContradiction
  intro ac
  by_cases hbc : b < c
  · exact ac (h.trans a b c ab hbc)
  · by_cases hca : c < a
    · exact bc (h.trans c a b hca ab)
    · exact (h.incomp a c b ac hca bc hbc).1 ab

/-- Sorted: no later element is smaller than an earlier one. -/
def Sorted (l : List T) : Prop := l.Pairwise (fun x y => ¬ y < x)

/-- The number of pairs `i < j` with `l[j] < l[i]`. -/
def inv : List T → Nat
  | [] => 0
  | x :: xs => xs.countP (fun y => decide (y < x)) + inv xs

/-- The number of pairs `(x, y)` with `x ∈ L`, `y ∈ R`, `y < x`. -/
def cross (L R : List T) : Nat := (R.map (fun y => L.countP (fun x => decide (y < x)))).sum

theorem cross_nil_left (R : List T) : cross [] R = 0 := by
  unfold cross
  induction R with
  | nil => rfl
  | cons y R ih => simp only [List.map_cons, List.sum_cons, List.countP_nil]; simpa using ih

theorem cross_cons_left (x : T) (L R : List T) :
    cross (x :: L) R = R.countP (fun y => decide (y < x)) + cross L R := by
  unfold cross
  induction R with
  | nil => simp
  | cons y R ih =>
    simp only [List.map_cons, List.sum_cons, List.countP_cons] at ih ⊢
    rw [ih]
    by_cases hy : y < x <;> simp [hy] <;> omega

theorem cross_append_left (L1 L2 R : List T) : cross (L1 ++ L2) R = cross L1 R + cross L2 R := by
  induction L1 with
  | nil => simp [cross_nil_left]
  | cons x L ih => rw [List.cons_append, cross_cons_left, cross_cons_left, ih]; omega

theorem cross_append_right (L R1 R2 : List T) : cross L (R1 ++ R2) = cross L R1 + cross L R2 := by
  simp [cross]

theorem cross_perm_left {L L' : List T} (p : L.Perm L') (R : List T) : cross L R = cross L' R := by
  unfold cross
  congr 1
  apply List.map_congr_left
  intro y _
  exact p.countP_eq _

theorem cross_perm_right (L : List T) {R R' : List T} (p : R.Perm R') : cross L R = cross L R' := by
  unfold cross
  exact (p.map _).sum_nat

theorem inv_append (L R : List T) : inv (L ++ R) = inv L + inv R + cross L R := by
  induction L with
  | nil => simp [inv, cross_nil_left]
  | cons x L ih =>
    simp only [List.cons_append, inv, List.countP_append, ih, cross_cons_left]
    omega

theorem inv_sorted {l : List T} (h : Sorted l) : inv l = 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    unfold Sorted at h
    rw [List.pairwise_cons] at h
    simp only [inv, ih h.2, Nat.add_zero]
    rw [List.countP_eq_zero]
    intro y hy
    simpa using h.1 y hy

/-- Replacing a sorted pair of runs by any sorted permutation of it removes exactly their cross count. -/
theorem inv_replace (P L R M S : List T) (hL : Sorted L) (hR : Sorted R) (hM : Sorted M) (p : M.Perm (L ++ R)) :
    inv (P ++ L ++ R ++ S) = inv (P ++ M ++ S) + cross L R := by
  have e1 : P ++ L ++ R ++ S = P ++ ((L ++ R) ++ S) := by simp
  have e2 : P ++ M ++ S = P ++ (M ++ S) := by simp
  have c1 : cross P M = cross P L + cross P R := by rw [cross_perm_right P p, cross_append_right]
  have c2 : cross M S = cross L S + cross R S := by rw [cross_perm_left p, cross_append_left]
  rw [e1, e2]
  simp only [inv_append, cross_append_right, cross_append_left, inv_sorted hL, inv_sorted hR, inv_sorted hM, c1, c2]
  omega

end

end Proofs.InversionMath
