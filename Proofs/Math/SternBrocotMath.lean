import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Log
import Mathlib.Order.Lattice

/-! # The search in the Stern-Brocot tree (the mathematics of `cp::stern_brocot_search`)

`p x y`: the condition on the fraction `x / y`. `St n p a b c d`: the neighbours `a / b` (with `p`) and `c / d` (without
`p`, or `1 / 0`). `Boundary n p a b c d`: the result. -/

namespace Proofs.Math.SternBrocot

/-- `x / y` is a reduced fraction (the Bezout identity) with `0 ≤ x ≤ n` and `1 ≤ y ≤ n`. -/
structure Valid (n x y : Int) : Prop where
  x0 : 0 ≤ x
  xn : x ≤ n
  y0 : 1 ≤ y
  yn : y ≤ n
  red : ∃ u v : Int, u * x + v * y = 1

/-- `p` holds up to some value and fails above it: if it holds for `x / y`, then for every `u / v ≤ x / y`. -/
def Mono (n : Int) (p : Int → Int → Bool) : Prop :=
  ∀ u v x y : Int, 0 ≤ u → u ≤ n → 1 ≤ v → v ≤ n → 0 ≤ x → x ≤ n → 1 ≤ y → y ≤ n → u * y ≤ x * v → p x y = true → p u v = true

/-- The result: `a / b` is the greatest fraction with `p`, and `c / d` is the least fraction without `p` (or `1 / 0`). -/
structure Boundary (n : Int) (p : Int → Int → Bool) (a b c d : Int) : Prop where
  lo : Valid n a b
  hi : (c = 1 ∧ d = 0) ∨ Valid n c d
  pt : ∀ u v : Int, 0 ≤ u → u ≤ n → 1 ≤ v → v ≤ n → (p u v = true ↔ u * b ≤ a * v)
  pf : ∀ u v : Int, 0 ≤ u → u ≤ n → 1 ≤ v → v ≤ n → (p u v = false ↔ c * v ≤ u * d)

structure St (n : Int) (p : Int → Int → Bool) (a b c d : Int) : Prop where
  a0 : 0 ≤ a
  b0 : 1 ≤ b
  c0 : 1 ≤ c
  d0 : 0 ≤ d
  an : a ≤ n
  bn : b ≤ n
  cn : c ≤ n
  dn : d ≤ n
  det : c * b = a * d + 1
  pa : p a b = true
  pc : d = 0 ∨ p c d = false

variable {n : Int} {p : Int → Int → Bool} {a b c d : Int}

theorem St.init (hn : 1 ≤ n) (h0 : p 0 1 = true) : St n p 0 1 1 0 :=
  ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by norm_num, h0, Or.inl rfl⟩

theorem St.right (h : St n p a b c d) {k : Int} (hk : 1 ≤ k) (h1 : a + k * c ≤ n) (h2 : b + k * d ≤ n) :
    Valid n (a + k * c) (b + k * d) := by
  have := h.a0; have := h.b0; have := h.c0; have := h.d0
  have e1 : 0 ≤ k * c := by positivity
  have e2 : 0 ≤ k * d := by positivity
  exact ⟨by omega, h1, by omega, h2, -d, c, by linear_combination h.det⟩

theorem St.left (h : St n p a b c d) {k : Int} (hk : 1 ≤ k) (h1 : c + k * a ≤ n) (h2 : d + k * b ≤ n) :
    Valid n (c + k * a) (d + k * b) := by
  have := h.a0; have := h.b0; have := h.c0; have := h.d0
  have e1 : 0 ≤ k * a := by positivity
  have e2 : 1 ≤ k * b := by nlinarith
  exact ⟨by omega, h1, by omega, h2, b, -a, by linear_combination h.det⟩

theorem St.goRight (h : St n p a b c d) {k : Int} (hk : 1 ≤ k) (h1 : a + k * c ≤ n) (h2 : b + k * d ≤ n)
    (hp : p (a + k * c) (b + k * d) = true) : St n p (a + k * c) (b + k * d) c d := by
  have v := h.right hk h1 h2
  exact ⟨v.x0, v.y0, h.c0, h.d0, h1, h2, h.cn, h.dn, by linear_combination h.det, hp, h.pc⟩

theorem St.goLeft (h : St n p a b c d) {k : Int} (hk : 1 ≤ k) (h1 : c + k * a ≤ n) (h2 : d + k * b ≤ n)
    (hp : p (c + k * a) (d + k * b) = false) : St n p a b (c + k * a) (d + k * b) := by
  have v := h.left hk h1 h2
  have := h.a0; have := h.c0
  have e1 : 0 ≤ k * a := by positivity
  exact ⟨h.a0, h.b0, by omega, by have := v.y0; omega, h.an, h.bn, h1, h2, by linear_combination h.det, h.pa, Or.inr hp⟩

/-- No fraction lies strictly between the neighbours if the mediant does not fit. -/
theorem St.gap (h : St n p a b c d) (hf : ¬ (a + c ≤ n ∧ b + d ≤ n)) {u v : Int} (hu : u ≤ n) (hv : v ≤ n) :
    u * b ≤ a * v ∨ c * v ≤ u * d := by
  by_contra hc
  simp only [not_or, not_le] at hc
  obtain ⟨h1, h2⟩ := hc
  have := h.a0; have := h.b0; have := h.c0; have := h.d0
  have e1 : u = c * (u * b - a * v) + a * (c * v - u * d) := by linear_combination (-u) * h.det
  have e2 : v = d * (u * b - a * v) + b * (c * v - u * d) := by linear_combination (-v) * h.det
  have f1 : c ≤ c * (u * b - a * v) := by nlinarith
  have f2 : a ≤ a * (c * v - u * d) := by nlinarith
  have f3 : d ≤ d * (u * b - a * v) := by nlinarith
  have f4 : b ≤ b * (c * v - u * d) := by nlinarith
  exact hf ⟨by omega, by omega⟩

theorem St.boundary (h : St n p a b c d) (hm : Mono n p) (hf : ¬ (a + c ≤ n ∧ b + d ≤ n)) : Boundary n p a b c d := by
  have := h.a0; have := h.b0; have := h.c0; have := h.d0
  have an := h.an; have bn := h.bn; have cn := h.cn; have dn := h.dn
  have T : ∀ u v : Int, 0 ≤ u → u ≤ n → 1 ≤ v → v ≤ n → u * b ≤ a * v → p u v = true :=
    fun u v h1 h2 h3 h4 h5 => hm u v a b h1 h2 h3 h4 (by omega) an (by omega) bn h5 h.pa
  have F : ∀ u v : Int, 0 ≤ u → u ≤ n → 1 ≤ v → v ≤ n → c * v ≤ u * d → p u v = false := by
    intro u v h1 h2 h3 h4 h5
    rcases h.pc with e | e
    · subst e; nlinarith
    · by_contra hc
      have hd : 1 ≤ d := by
        by_contra hd
        have : d = 0 := by omega
        subst this; nlinarith
      have := hm c d u v (by omega) cn hd dn h1 h2 h3 h4 h5 (by simpa using hc)
      rw [e] at this; cases this
  refine ⟨⟨h.a0, an, h.b0, bn, -d, c, by linear_combination h.det⟩, ?_, fun u v h1 h2 h3 h4 => ⟨fun hp => ?_, T u v h1 h2 h3 h4⟩,
    fun u v h1 h2 h3 h4 => ⟨fun hp => ?_, F u v h1 h2 h3 h4⟩⟩
  · by_cases hd : d = 0
    · subst hd
      have := h.det
      exact Or.inl ⟨by nlinarith, rfl⟩
    · exact Or.inr ⟨by omega, cn, by omega, dn, b, -a, by linear_combination h.det⟩
  · refine (h.gap hf h2 h4).resolve_right fun h5 => ?_
    rw [F u v h1 h2 h3 h4 h5] at hp; cases hp
  · refine (h.gap hf h2 h4).resolve_left fun h5 => ?_
    rw [T u v h1 h2 h3 h4 h5] at hp; cases hp

/-! ## The number of steps -/

/-- The turns alternate: the end that moves next is not the greater one. -/
def Alt (n : Int) (p : Int → Int → Bool) (a b c d : Int) : Prop :=
  a + c ≤ n → b + d ≤ n → (p (a + c) (b + d) = true → a + b ≤ c + d) ∧ (p (a + c) (b + d) = false → c + d ≤ a + b)

/-- A move of `k ≥ 2 ^ e` doubles the product of the sizes `max e 1` times. -/
theorem grow {A B k : Int} {E e : Nat} (h : (2 : Int) ^ E ≤ A * B) (hA : 1 ≤ A) (hAB : A ≤ B) (hk : 1 ≤ k) (he : (2 : Int) ^ e ≤ k) :
    (2 : Int) ^ (E + max e 1) ≤ (A + k * B) * B := by
  have h1 : (2 : Int) ^ max e 1 ≤ k + 1 := by
    rcases Nat.eq_zero_or_pos e with rfl | h
    · simp; omega
    · rw [Nat.max_eq_left h]; omega
  have h2 : (k + 1) * A ≤ A + k * B := by nlinarith
  calc (2 : Int) ^ (E + max e 1) = 2 ^ E * 2 ^ max e 1 := pow_add _ _ _
    _ ≤ (A * B) * (k + 1) := mul_le_mul h h1 (by positivity) (by nlinarith)
    _ = ((k + 1) * A) * B := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h2 (by omega)

theorem St.few (h : St n p a b c d) {E : Nat} (hE : (2 : Int) ^ E ≤ (a + b) * (c + d)) : E ≤ 2 * Nat.log2 n.toNat + 3 := by
  have := h.a0; have := h.b0; have := h.c0; have := h.d0
  have := h.an; have := h.bn; have := h.cn; have := h.dn
  have hl : n.toNat < 2 ^ (Nat.log2 n.toNat + 1) := Nat.lt_log2_self
  have hl' : n < 2 ^ (Nat.log2 n.toNat + 1) := by
    have : ((n.toNat : Nat) : Int) < ((2 ^ (Nat.log2 n.toNat + 1) : Nat) : Int) := by exact_mod_cast hl
    push_cast at this; omega
  generalize Nat.log2 n.toNat = L at *
  have h1 : (a + b) * (c + d) ≤ (2 * n) * (2 * n) := mul_le_mul (by omega) (by omega) (by omega) (by omega)
  have h2 : (2 * n) * (2 * n) < (2 : Int) ^ (2 * L + 4) := by
    have : (2 : Int) ^ (2 * L + 4) = (2 * 2 ^ (L + 1)) * (2 * 2 ^ (L + 1)) := by ring
    rw [this]; nlinarith
  have h3 : (2 : Int) ^ E < 2 ^ (2 * L + 4) := by omega
  have := (pow_lt_pow_iff_right₀ (by norm_num : (1 : Int) < 2)).mp h3
  omega

/-- The bound `most` of the moves. -/
theorem most_iff {x y n k : Int} (hy : 0 ≤ y) (hx : x ≤ n) : (y > 0 → k ≤ (n - x) / y) ↔ x + k * y ≤ n := by
  rcases lt_or_eq_of_le hy with h | h
  · rw [Int.le_ediv_iff_mul_le h]
    constructor
    · intro g; have := g h; omega
    · intro g _; omega
  · subst h; simp; omega

/-- The end `x = xp / xq` on the side `s` of the mediant, and the other end `y`: `x` moves to `x + k y`. -/
structure Ends (n : Int) (p : Int → Int → Bool) (xp xq yp yq : Int) (s : Bool) : Prop where
  xp0 : 0 ≤ xp
  xq0 : 0 ≤ xq
  xpn : xp ≤ n
  xqn : xq ≤ n
  yp0 : 0 ≤ yp
  yq0 : 0 ≤ yq
  y1 : 1 ≤ yp + yq
  val : ∀ k, 1 ≤ k → xp + k * yp ≤ n → xq + k * yq ≤ n → Valid n (xp + k * yp) (xq + k * yq)
  f1 : xp + 1 * yp ≤ n
  f2 : xq + 1 * yq ≤ n
  p1 : p (xp + 1 * yp) (xq + 1 * yq) = s

theorem St.ends (h : St n p a b c d) (h1 : a + c ≤ n) (h2 : b + d ≤ n) {side : Bool} (hs : side = p (a + c) (b + d)) :
    Ends n p (if side = true then a else c) (if side = true then b else d) (if side = true then c else a)
      (if side = true then d else b) side := by
  have := h.a0; have := h.b0; have := h.c0; have := h.d0
  cases side with
  | true =>
    simp only [if_true]
    exact ⟨h.a0, by omega, h.an, h.bn, by omega, h.d0, by omega, fun k hk g1 g2 => h.right hk g1 g2, by omega, by omega,
      by rw [one_mul, one_mul]; exact hs.symm⟩
  | false =>
    simp only [Bool.false_eq_true, if_false]
    exact ⟨by omega, h.d0, h.cn, h.dn, h.a0, by omega, by omega, fun k hk g1 g2 => h.left hk g1 g2, by omega, by omega,
      by rw [one_mul, one_mul, add_comm c, add_comm d]; exact hs.symm⟩

/-- The move by `k` is allowed and stays on the side. -/
def Ok (n : Int) (p : Int → Int → Bool) (xp xq yp yq : Int) (s : Bool) (k : Int) : Prop :=
  xp + k * yp ≤ n ∧ xq + k * yq ≤ n ∧ p (xp + k * yp) (xq + k * yq) = s

theorem Ends.le {xp xq yp yq : Int} {s : Bool} (h : Ends n p xp xq yp yq s) {k : Int} (hk : 1 ≤ k) (g1 : xp + k * yp ≤ n)
    (g2 : xq + k * yq ≤ n) : k ≤ n := by
  have := h.xp0; have := h.xq0; have := h.yp0; have := h.yq0; have := h.y1
  rcases (by omega : 1 ≤ yp ∨ 1 ≤ yq) with g | g
  · have : k * 1 ≤ k * yp := mul_le_mul_of_nonneg_left g (by omega)
    omega
  · have : k * 1 ≤ k * yq := mul_le_mul_of_nonneg_left g (by omega)
    omega

theorem Ends.most {xp xq yp yq : Int} {s : Bool} (h : Ends n p xp xq yp yq s) {k : Int} (hk : 1 ≤ k) :
    k ≤ min (if decide (yp > 0) = true then (n - xp).tdiv yp else n) (if decide (yq > 0) = true then (n - xq).tdiv yq else n) ↔
      xp + k * yp ≤ n ∧ xq + k * yq ≤ n := by
  have hp := h.xpn; have hq := h.xqn
  rw [Int.tdiv_eq_ediv_of_nonneg (by omega), Int.tdiv_eq_ediv_of_nonneg (by omega), le_min_iff,
    ← most_iff h.yp0 hp, ← most_iff h.yq0 hq]
  constructor
  · rintro ⟨a1, a2⟩
    exact ⟨fun g => by simpa [g] using a1, fun g => by simpa [g] using a2⟩
  · rintro ⟨a1, a2⟩
    have hle := h.le hk ((most_iff h.yp0 hp).mp a1) ((most_iff h.yq0 hq).mp a2)
    constructor
    · split
      · rename_i g; exact a1 (of_decide_eq_true g)
      · exact hle
    · split
      · rename_i g; exact a2 (of_decide_eq_true g)
      · exact hle

end Proofs.Math.SternBrocot
