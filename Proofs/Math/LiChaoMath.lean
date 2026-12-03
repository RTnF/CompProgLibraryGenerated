import Mathlib.Algebra.Order.Field.Power
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Lines over an ordered ring (library/segment_tree/li_chao_tree.hpp)

`val ℓ x = ℓ.1 * x + ℓ.2`. The difference of two lines is affine, so its sign changes at most once along increasing
`x` (`between`, `beyond`). -/

namespace Proofs.LiChaoMath

variable {T : Type} [CommRing T] [LinearOrder T] [IsStrictOrderedRing T]

def val (ℓ : T × T) (x : T) : T := ℓ.1 * x + ℓ.2

/-- An affine function nonnegative at both ends is nonnegative in between. -/
theorem between (c e x1 x2 x3 : T) (h12 : x1 ≤ x2) (h23 : x2 ≤ x3) (h1 : 0 ≤ c * x1 + e) (h3 : 0 ≤ c * x3 + e) :
    0 ≤ c * x2 + e := by
  rcases lt_or_eq_of_le (le_trans h12 h23) with hlt | heq
  · have key : (c * x2 + e) * (x3 - x1) = (c * x1 + e) * (x3 - x2) + (c * x3 + e) * (x2 - x1) := by ring
    have hr : 0 ≤ (c * x2 + e) * (x3 - x1) := by
      rw [key]; exact add_nonneg (mul_nonneg h1 (by linarith)) (mul_nonneg h3 (by linarith))
    exact nonneg_of_mul_nonneg_left hr (by linarith)
  · have e1 : x2 = x1 := le_antisymm (heq ▸ h23) h12
    rw [e1]; exact h1

/-- An affine function that is `≤ 0` at `x1` and `≥ 0` at `x2 > x1` stays `≥` its value at `x2` beyond. -/
theorem beyond (c e x1 x2 x3 : T) (h12 : x1 < x2) (h23 : x2 ≤ x3) (h1 : c * x1 + e ≤ 0) (h2 : 0 ≤ c * x2 + e) :
    0 ≤ c * x3 + e := by
  have hc : 0 ≤ c := by
    by_contra hc
    push_neg at hc
    have : c * x2 < c * x1 := mul_lt_mul_of_neg_left h12 hc
    linarith
  have : c * x2 ≤ c * x3 := mul_le_mul_of_nonneg_left h23 hc
  linarith

/-- The mirror image: `≥ 0` at `x2`, `≤ 0` at `x3 > x2` gives `≥ 0` before `x2`. -/
theorem before (c e x1 x2 x3 : T) (h12 : x1 ≤ x2) (h23 : x2 < x3) (h2 : 0 ≤ c * x2 + e) (h3 : c * x3 + e ≤ 0) :
    0 ≤ c * x1 + e := by
  have hc : c ≤ 0 := by
    by_contra hc
    push_neg at hc
    have : c * x2 < c * x3 := mul_lt_mul_of_pos_left h23 hc
    linarith
  have : c * x2 ≤ c * x1 := mul_le_mul_of_nonpos_left h12 hc
  linarith

theorem val_sub (p h : T × T) (x : T) : val p x - val h x = (p.1 - h.1) * x + (p.2 - h.2) := by
  unfold val; ring

/-- The nodes `(k, l, r)` visited by the descent for position `i` (fuel bounds the depth). -/
def desc (i : Nat) : Nat → Nat → Nat → Nat → List (Nat × Nat × Nat)
  | 0, _, _, _ => []
  | f + 1, k, l, r =>
    if r - l ≤ 1 then [(k, l, r)]
    else (k, l, r) :: (if i < (l + r) / 2 then desc i f (2 * k) l ((l + r) / 2) else desc i f (2 * k + 1) ((l + r) / 2) r)

/-- The path of position `i` in a tree on `0 .. n-1`. -/
def path (n i : Nat) : List (Nat × Nat × Nat) := desc i n 1 0 n

/-- Every node on the descent of `i` from `[l, r) ∋ i` contains `i`. -/
theorem desc_contains (i : Nat) : ∀ f k l r, l ≤ i → i < r → ∀ q ∈ desc i f k l r, q.2.1 ≤ i ∧ i < q.2.2 := by
  intro f
  induction f with
  | zero => intro k l r _ _ q hq; simp [desc] at hq
  | succ f ih =>
    intro k l r hl hr q hq
    simp only [desc] at hq
    split at hq
    · simp at hq; subst hq; exact ⟨hl, hr⟩
    · rcases List.mem_cons.mp hq with h | h
      · subst h; exact ⟨hl, hr⟩
      · split at h
        · exact ih _ _ _ hl (by omega) q h
        · exact ih _ _ _ (by omega) hr q h

/-- The nodes of the tree on `0 .. n-1` at depth `d`: index `k`, interval `[l, r)`. -/
inductive Node (n : Nat) : Nat → Nat → Nat → Nat → Prop
  | root : Node n 0 1 0 n
  | left {d k l r : Nat} : Node n d k l r → 2 ≤ r - l → Node n (d + 1) (2 * k) l ((l + r) / 2)
  | right {d k l r : Nat} : Node n d k l r → 2 ≤ r - l → Node n (d + 1) (2 * k + 1) ((l + r) / 2) r

theorem node_len {n d k l r : Nat} (hn : 1 ≤ n) (h : Node n d k l r) : 1 ≤ r - l ∧ r - l + d ≤ n ∧ r ≤ n := by
  induction h with
  | root => omega
  | left _ h2 ih => omega
  | right _ h2 ih => omega

/-- A node lies on the path of every position it contains; the rest of the descent from it is part of the path. -/
theorem node_desc {n d k l r i : Nat} (hn : 1 ≤ n) (h : Node n d k l r) (hl : l ≤ i) (hr : i < r) :
    ∀ q ∈ desc i (n - d) k l r, q ∈ path n i := by
  induction h with
  | root => intro q hq; simpa [path] using hq
  | @left d k l r hp h2 ih =>
    intro q hq
    have hlen := node_len hn hp
    apply ih hl (by omega)
    obtain ⟨f, hf⟩ : ∃ f, n - d = f + 1 := ⟨n - d - 1, by omega⟩
    rw [hf]; simp only [desc]
    rw [if_neg (by omega)]
    apply List.mem_cons_of_mem
    rw [if_pos (by omega), show f = n - (d + 1) by omega]
    exact hq
  | @right d k l r hp h2 ih =>
    intro q hq
    have hlen := node_len hn hp
    apply ih (by omega) hr
    obtain ⟨f, hf⟩ : ∃ f, n - d = f + 1 := ⟨n - d - 1, by omega⟩
    rw [hf]; simp only [desc]
    rw [if_neg (by omega)]
    apply List.mem_cons_of_mem
    rw [if_neg (by omega), show f = n - (d + 1) by omega]
    exact hq

theorem node_mem_path {n d k l r i : Nat} (hn : 1 ≤ n) (h : Node n d k l r) (hl : l ≤ i) (hr : i < r) :
    (k, l, r) ∈ path n i := by
  apply node_desc hn h hl hr
  have hlen := node_len hn h
  obtain ⟨f, hf⟩ : ∃ f, n - d = f + 1 := ⟨n - d - 1, by omega⟩
  rw [hf]; simp only [desc]; split <;> simp

/-- The nodes on a descent are nodes. -/
theorem desc_node {n i : Nat} (hn : 1 ≤ n) : ∀ f d k l r, Node n d k l r → ∀ q ∈ desc i f k l r,
    ∃ d', Node n d' q.1 q.2.1 q.2.2 := by
  intro f
  induction f with
  | zero => intro d k l r _ q hq; simp [desc] at hq
  | succ f ih =>
    intro d k l r h q hq
    simp only [desc] at hq
    split at hq
    · simp at hq; subst hq; exact ⟨d, h⟩
    · rename_i hlen
      rcases List.mem_cons.mp hq with e | hq
      · subst e; exact ⟨d, h⟩
      · split at hq
        · exact ih _ _ _ _ (Node.left h (by omega)) q hq
        · exact ih _ _ _ _ (Node.right h (by omega)) q hq

theorem path_node {n i : Nat} (hn : 1 ≤ n) {q : Nat × Nat × Nat} (hq : q ∈ path n i) :
    ∃ d, Node n d q.1 q.2.1 q.2.2 := desc_node hn n 0 1 0 n Node.root q hq

/-- Node indices stay below `4 n + 4`. -/
theorem node_index {n d k l r : Nat} (h : Node n d k l r) :
    k < 2 ^ (d + 1) ∧ (r - l - 1) * 2 ^ d < n + 1 ∧ (d = 0 ∨ 2 ^ (d - 1) ≤ n) := by
  induction h with
  | root => simp; omega
  | @left d k l r hp h2 ih =>
    obtain ⟨h1, h3, h4⟩ := ih
    have hlen1 : 1 ≤ r - l - 1 := by omega
    have hpow : 2 ^ d ≤ n := by
      have := Nat.mul_le_mul_right (2 ^ d) hlen1
      omega
    refine ⟨by rw [pow_succ]; omega, ?_, Or.inr (by simpa using hpow)⟩
    rw [pow_succ]
    have : ((l + r) / 2 - l - 1) * 2 ≤ r - l - 1 := by omega
    have := Nat.mul_le_mul_right (2 ^ d) this
    rw [show ((l + r) / 2 - l - 1) * (2 ^ d * 2) = ((l + r) / 2 - l - 1) * 2 * 2 ^ d by ring]
    omega
  | @right d k l r hp h2 ih =>
    obtain ⟨h1, h3, h4⟩ := ih
    have hlen1 : 1 ≤ r - l - 1 := by omega
    have hpow : 2 ^ d ≤ n := by
      have := Nat.mul_le_mul_right (2 ^ d) hlen1
      omega
    refine ⟨by rw [pow_succ]; omega, ?_, Or.inr (by simpa using hpow)⟩
    rw [pow_succ]
    have : (r - (l + r) / 2 - 1) * 2 ≤ r - l - 1 := by omega
    have := Nat.mul_le_mul_right (2 ^ d) this
    rw [show (r - (l + r) / 2 - 1) * (2 ^ d * 2) = (r - (l + r) / 2 - 1) * 2 * 2 ^ d by ring]
    omega

theorem node_lt {n d k l r : Nat} (h : Node n d k l r) : k < 4 * n + 4 := by
  obtain ⟨h1, -, h3⟩ := node_index h
  rcases h3 with rfl | h3
  · simp at h1; omega
  · have : 2 ^ (d + 1) ≤ 4 * 2 ^ (d - 1) := by
      rcases d with _ | d
      · simp
      · simp [pow_succ]; omega
    omega

/-- One step of the insertion at a node `[l, r)` with middle `m` and stored line `f`, inserting `g`: the line kept
(`h`, the better one at `x m`) and the line pushed down (`p`). Where the descent does not go, `h ≤ p`. -/
theorem choose_facts (x : Nat → T) {N : Nat} (hx : ∀ i j, i < j → j < N → x i < x j) (f g : T × T) {l m r : Nat}
    (hlm : l < m) (hmr : m < r) (hrN : r ≤ N) :
    let sw := decide (val g (x m) < val f (x m))
    let h := if sw then g else f
    let p := if sw then f else g
    let goL := if sw then !decide (val g (x l) < val f (x l)) else decide (val g (x l) < val f (x l))
    let goR := if sw then !decide (val g (x (r - 1)) < val f (x (r - 1))) else decide (val g (x (r - 1)) < val f (x (r - 1)))
    (goL = false → ∀ i, l ≤ i → i ≤ m → val h (x i) ≤ val p (x i)) ∧
    (goL = true → ∀ i, m ≤ i → i < r → val h (x i) ≤ val p (x i)) ∧
    (goR = false → ∀ i, m ≤ i → i < r → val h (x i) ≤ val p (x i)) := by
  intro sw h p goL goR
  have hmono : ∀ i j, i ≤ j → j < N → x i ≤ x j := fun i j hij hj => by
    rcases Nat.lt_or_eq_of_le hij with h | h
    · exact le_of_lt (hx i j h hj)
    · rw [h]
  -- the difference `p - h` is affine
  have hd : ∀ t, val p t - val h t = (p.1 - h.1) * t + (p.2 - h.2) := fun t => val_sub p h t
  have hdm : 0 ≤ val p (x m) - val h (x m) := by
    simp only [p, h, sw]
    by_cases hs : val g (x m) < val f (x m) <;> simp [hs] <;> linarith
  refine ⟨fun hL i hi1 hi2 => ?_, fun hL i hi1 hi2 => ?_, fun hR i hi1 hi2 => ?_⟩
  · have hdl : 0 ≤ val p (x l) - val h (x l) := by
      simp only [goL, sw] at hL
      simp only [p, h, sw]
      by_cases hs : val g (x m) < val f (x m) <;> by_cases hs2 : val g (x l) < val f (x l) <;> simp [hs, hs2] at hL ⊢ <;>
        linarith
    rw [hd] at hdl hdm
    have := between (p.1 - h.1) (p.2 - h.2) (x l) (x i) (x m) (hmono _ _ hi1 (by omega)) (hmono _ _ hi2 (by omega)) hdl hdm
    rw [← hd] at this; linarith
  · have hdl : val p (x l) - val h (x l) ≤ 0 := by
      simp only [goL, sw] at hL
      simp only [p, h, sw]
      by_cases hs : val g (x m) < val f (x m) <;> by_cases hs2 : val g (x l) < val f (x l) <;> simp [hs, hs2] at hL ⊢ <;>
        linarith
    rw [hd] at hdl hdm
    have := beyond (p.1 - h.1) (p.2 - h.2) (x l) (x m) (x i) (hx _ _ hlm (by omega)) (hmono _ _ hi1 (by omega)) hdl hdm
    rw [← hd] at this; linarith
  · have hdr : 0 ≤ val p (x (r - 1)) - val h (x (r - 1)) := by
      simp only [goR, sw] at hR
      simp only [p, h, sw]
      by_cases hs : val g (x m) < val f (x m) <;> by_cases hs2 : val g (x (r - 1)) < val f (x (r - 1)) <;>
        simp [hs, hs2] at hR ⊢ <;> linarith
    rw [hd] at hdr hdm
    have := between (p.1 - h.1) (p.2 - h.2) (x m) (x i) (x (r - 1)) (hmono _ _ hi1 (by omega)) (hmono _ _ (by omega) (by omega)) hdm hdr
    rw [← hd] at this; linarith

/-- The path of `i` splits at every node containing `i`: the processed prefix and the descent from the node. -/
theorem path_split {n d k l r i : Nat} (hn : 1 ≤ n) (h : Node n d k l r) (hl : l ≤ i) (hr : i < r) :
    ∃ pre, path n i = pre ++ desc i (n - d) k l r := by
  induction h with
  | root => exact ⟨[], by simp [path]⟩
  | @left d k l r hp h2 ih =>
    obtain ⟨pre, hpre⟩ := ih hl (by omega)
    have hlen := node_len hn hp
    obtain ⟨f, hf⟩ : ∃ f, n - d = f + 1 := ⟨n - d - 1, by omega⟩
    refine ⟨pre ++ [(k, l, r)], ?_⟩
    rw [hpre, hf]; simp only [desc]
    rw [if_neg (by omega), if_pos (by omega), show f = n - (d + 1) by omega]
    simp
  | @right d k l r hp h2 ih =>
    obtain ⟨pre, hpre⟩ := ih (by omega) hr
    have hlen := node_len hn hp
    obtain ⟨f, hf⟩ : ∃ f, n - d = f + 1 := ⟨n - d - 1, by omega⟩
    refine ⟨pre ++ [(k, l, r)], ?_⟩
    rw [hpre, hf]; simp only [desc]
    rw [if_neg (by omega), if_neg (by omega), show f = n - (d + 1) by omega]
    simp

/-- The depth of a node is at most `log2 n + 1`. -/
theorem node_depth {n d k l r : Nat} (h : Node n d k l r) : d ≤ Nat.log2 n + 1 := by
  obtain ⟨-, -, h3⟩ := node_index h
  rcases h3 with rfl | h3
  · omega
  · have hn : n ≠ 0 := by have := Nat.one_le_two_pow (n := d - 1); omega
    have := (Nat.le_log2 hn).mpr h3
    omega

theorem node_pos {n d k l r : Nat} (h : Node n d k l r) : 1 ≤ k := by
  induction h with
  | root => omega
  | left _ _ ih => omega
  | right _ _ ih => omega

/-- The index of a node determines its interval. -/
theorem node_unique' {n d k l r : Nat} (h : Node n d k l r) :
    ∀ {d' k' l' r'}, Node n d' k' l' r' → k = k' → l = l' ∧ r = r' := by
  induction h with
  | root =>
    intro d' k' l' r' h' e
    cases h' with
    | root => exact ⟨rfl, rfl⟩
    | left hp _ => have := node_pos hp; omega
    | right hp _ => have := node_pos hp; omega
  | @left d k l r hp h2 ih =>
    intro d' k' l' r' h' e
    cases h' with
    | root => have := node_pos hp; omega
    | @left _ k2 l2 r2 hp2 _ =>
      obtain ⟨e1, e2⟩ := ih hp2 (by omega)
      subst e1 e2; exact ⟨rfl, rfl⟩
    | right _ _ => omega
  | @right d k l r hp h2 ih =>
    intro d' k' l' r' h' e
    cases h' with
    | root => have := node_pos hp; omega
    | left _ _ => omega
    | @right _ k2 l2 r2 hp2 _ =>
      obtain ⟨e1, e2⟩ := ih hp2 (by omega)
      subst e1 e2; exact ⟨rfl, rfl⟩

theorem node_unique {n d k l r d' l' r' : Nat} (h : Node n d k l r) (h' : Node n d' k l' r') : l = l' ∧ r = r' :=
  node_unique' h h' rfl

/-- A node on the path of `i` with the index of a node `(k, l, r)` is that node, so `l ≤ i < r`. -/
theorem path_node_at {n d k l r i : Nat} (hn : 1 ≤ n) (hi : i < n) (h : Node n d k l r) {q : Nat × Nat × Nat}
    (hq : q ∈ path n i) (hqk : q.1 = k) : l ≤ i ∧ i < r := by
  obtain ⟨d', hd'⟩ := path_node hn hq
  rw [hqk] at hd'
  obtain ⟨e1, e2⟩ := node_unique h hd'
  have := desc_contains i n 1 0 n (Nat.zero_le _) hi q hq
  rw [e1, e2]; exact this

end Proofs.LiChaoMath
