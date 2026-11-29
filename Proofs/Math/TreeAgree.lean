import Proofs.Math.TreeReroot

/-! # Presentations that agree on the vertices

Two presentations with the same root and the same parents on `0 .. n-1` have the same depths (`d_unique`), and with
the same costs the same lowest common ancestors, cost depths and distances on the vertices (`agree_D`). -/

namespace Proofs.TreeMetric

set_option linter.unusedSectionVars false

/-- The depth is determined by the root and the parents. -/
theorem d_unique {n r : Nat} {p d d' : Nat → Nat} (T : RT n r p d) (T' : RT n r p d') :
    ∀ x, x < n → d x = d' x := by
  suffices ∀ k x, x < n → d x = k → d' x = k by exact fun x hx => (this _ x hx rfl).symm
  intro k
  induction k with
  | zero => intro x hx hk; rw [eq_root_of_d T hx hk, T'.root_d]
  | succ k ih =>
    intro x hx hk
    have hr : x ≠ r := by rintro rfl; rw [T.root_d] at hk; omega
    rw [T'.par_d x hx hr, ih (p x) (T.par_lt x hx hr) (by have := T.par_d x hx hr; omega)]

section
variable {n r : Nat} {p d p' d' : Nat → Nat} (T : RT n r p d) (T' : RT n r p' d')
  (hp : ∀ x, x < n → x ≠ r → p x = p' x) (hd : ∀ x, x < n → d x = d' x)
include T T' hp hd

theorem up_agree {x : Nat} (hx : x < n) : up r p x = up r p' x := by
  unfold up; split
  · rfl
  · exact hp x hx ‹_›

theorem iter_agree (k : Nat) {x : Nat} (hx : x < n) : (up r p)^[k] x = (up r p')^[k] x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, up_agree T T' hp hd hx, ih]
    rw [← up_agree T T' hp hd hx]; exact up_lt T hx

theorem L_agree {x y : Nat} (hx : x < n) (hy : y < n) : L r p d x y = L r p' d' x y := by
  have hag : ∀ j, Agree r p d x y j ↔ Agree r p' d' x y j := by
    intro j; unfold Agree; rw [hd x hx, hd y hy, iter_agree T T' hp hd _ hx, iter_agree T T' hp hd _ hy]
  have hl : ldep r p d x y = ldep r p' d' x y := by
    unfold ldep; rw [hd x hx, hd y hy]
    congr 1; funext j; exact propext (hag j)
  unfold L; rw [hl, hd x hx, iter_agree T T' hp hd _ hx]

theorem C_agree (c c' : Nat → Int) (hc : ∀ x, x < n → x ≠ r → c x = c' x) {x : Nat} (hx : x < n) :
    C r p d c x = C r p' d' c' x := by
  suffices ∀ k x, x < n → d x = k → C r p d c x = C r p' d' c' x from this _ x hx rfl
  intro k
  induction k with
  | zero => intro x hx hk; rw [eq_root_of_d T hx hk, C_root T, C_root T']
  | succ k ih =>
    intro x hx hk
    have hr : x ≠ r := by rintro rfl; rw [T.root_d] at hk; omega
    rw [C_up T c hx hr, C_up T' c' hx hr, ← up_agree T T' hp hd hx, hc x hx hr,
      ih _ (up_lt T hx) (by rw [d_up T hx]; omega)]

theorem D_agree (c c' : Nat → Int) (hc : ∀ x, x < n → x ≠ r → c x = c' x) {x y : Nat} (hx : x < n) (hy : y < n) :
    D r p d c x y = D r p' d' c' x y := by
  unfold D
  rw [C_agree T T' hp hd c c' hc hx, C_agree T T' hp hd c c' hc hy, L_agree T T' hp hd hx hy,
    C_agree T T' hp hd c c' hc (L_lt T' hx)]

end

end Proofs.TreeMetric
