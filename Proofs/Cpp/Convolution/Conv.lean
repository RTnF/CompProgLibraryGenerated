import Proofs.Cpp.Convolution.ButterflyInv

/-! # The convolutions of library/fps/convolution.hpp

`convolution_naive`, `convolution_fft`, `convolution(vector<mint>&&, vector<mint>&&)`: the linear convolution of the
residues (`conv`). The transform length `z = bit_ceil(n + m - 1)` must divide `m - 1` (the C++ asserts it). -/

open Std.Do Proofs.Cpp Proofs.Cpp.Gen Proofs.Ntt Proofs.PrimitiveRoot

namespace Proofs.Cpp.Convolution

variable {m : UInt32} [TemplateConstraint ((2 : UInt32) ≤ m)]

/-- `ω = om m g h` has order `2^h`: its powers below `2^h` are distinct. -/
theorem om_inj (M : Nat) [Fact M.Prime] (g : Int) (hg0 : 0 ≤ g) (hpr : IsPRoot M g.toNat) (h : Nat)
    (hh : 2 ^ h ∣ M - 1) : ∀ i j, i < 2 ^ h → j < 2 ^ h → om M g h ^ i = om M g h ^ j → i = j := by
  have hgz : (g : ZMod M) = ((g.toNat : Nat) : ZMod M) := by rw [← Int.cast_natCast, Int.toNat_of_nonneg hg0]
  have h2 := (Fact.out : M.Prime).two_le
  have hord : orderOf (om M g h) = 2 ^ h := by
    unfold om; rw [hgz]
    unfold IsPRoot at hpr
    obtain ⟨c, hc⟩ := hh
    have hc0 : c ≠ 0 := by intro h0; rw [h0] at hc; omega
    rw [hc, Nat.mul_div_cancel_left _ (by positivity), orderOf_pow_of_dvd hc0 (by rw [hpr, hc]; exact dvd_mul_left _ _),
      hpr, hc, Nat.mul_div_cancel _ (by omega)]
  intro i j hi hj hij
  exact pow_injOn_Iio_orderOf (by rw [hord]; exact hi) (by rw [hord]; exact hj) hij

/-- The sum of the products `a i * b (k - i)` over the pairs `(i, k - i)` selected by `q`. -/
def psum {F : Type} [_root_.Field F] (a b : ℕ → F) (n m : ℕ) (q : ℕ → ℕ → Bool) (k : ℕ) : F :=
  ∑ i ∈ Finset.range n, if i ≤ k ∧ k - i < m ∧ q i (k - i) = true then a i * b (k - i) else 0

theorem psum_all {F : Type} [_root_.Field F] (a b : ℕ → F) (n m : ℕ) (q : ℕ → ℕ → Bool)
    (hq : ∀ i j, i < n → j < m → q i j = true) (k : ℕ) : psum a b n m q k = conv a b n m k := by
  unfold psum conv
  apply Finset.sum_congr rfl
  intro i hi
  have := Finset.mem_range.1 hi
  by_cases hc : i ≤ k ∧ k - i < m
  · rw [if_pos ⟨hc.1, hc.2, hq _ _ this hc.2⟩, if_pos hc]
  · rw [if_neg (fun h => hc ⟨h.1, h.2.1⟩), if_neg hc]

theorem psum_none {F : Type} [_root_.Field F] (a b : ℕ → F) (n m : ℕ) (k : ℕ) :
    psum a b n m (fun _ _ => false) k = 0 := by
  unfold psum; simp

/-- Adding the pair `(i0, j0)` to the processed set changes only the entry `i0 + j0`, by `a i0 * b j0`. -/
theorem psum_step {F : Type} [_root_.Field F] (a b : ℕ → F) (n m : ℕ) (q q' : ℕ → ℕ → Bool)
    (i0 j0 : ℕ) (hi0 : i0 < n) (hj0 : j0 < m) (hq0 : q i0 j0 = false)
    (hq' : ∀ i j, q' i j = true ↔ q i j = true ∨ (i = i0 ∧ j = j0)) (k : ℕ) :
    psum a b n m q' k = psum a b n m q k + (if k = i0 + j0 then a i0 * b j0 else 0) := by
  unfold psum
  split
  · rename_i hk
    rw [← Finset.sum_erase_add _ _ (Finset.mem_range.2 hi0), ← Finset.sum_erase_add _ _ (Finset.mem_range.2 hi0)]
    rw [show k - i0 = j0 by omega]
    rw [if_pos ⟨by omega, hj0, (hq' _ _).2 (Or.inr ⟨rfl, rfl⟩)⟩, if_neg (fun h => by rw [hq0] at h; exact absurd h.2.2 (by simp))]
    rw [add_zero]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have hne := Finset.ne_of_mem_erase hi
    have e : (q' i (k - i) = true) ↔ q i (k - i) = true := by
      rw [hq']; constructor
      · rintro (h | ⟨h1, _⟩); exact h; exact absurd h1 hne
      · exact Or.inl
    by_cases hc : i ≤ k ∧ k - i < m ∧ q i (k - i) = true
    · rw [if_pos hc, if_pos ⟨hc.1, hc.2.1, e.2 hc.2.2⟩]
    · rw [if_neg hc, if_neg (fun h => hc ⟨h.1, h.2.1, e.1 h.2.2⟩)]
  · rename_i hk
    rw [add_zero]
    apply Finset.sum_congr rfl
    intro i hi
    have e : (q' i (k - i) = true) ↔ q i (k - i) = true ∨ (i = i0 ∧ k - i = j0) := hq' _ _
    by_cases hc : i ≤ k ∧ k - i < m ∧ q i (k - i) = true
    · rw [if_pos hc, if_pos ⟨hc.1, hc.2.1, e.2 (Or.inl hc.2.2)⟩]
    · rw [if_neg hc]
      rw [if_neg]
      rintro ⟨h1, h2, h3⟩
      rcases e.1 h3 with h | ⟨rfl, h'⟩
      · exact hc ⟨h1, h2, h⟩
      · exact hk (by omega)

/-- The state of `ans` in `convolution_naive`: the residues are the partial sums over the processed pairs. -/
def NaiveSt [Fact m.toNat.Prime] (a b : Array (cp.ModInt m)) (q : ℕ → ℕ → Bool) (ans : Array (cp.ModInt m)) : Prop :=
  ans.size = a.size + b.size - 1 ∧ (∀ i, i < ans.size → V ans[i]!) ∧
    ∀ k, k < ans.size → z ans[k]! = psum (fun i => z a[i]!) (fun j => z b[j]!) a.size b.size q k

theorem naive_init [Fact m.toNat.Prime] (a b : Array (cp.ModInt m)) :
    NaiveSt a b (fun _ _ => false) (Cpp.replicate ((Cpp.size a) + (Cpp.size b) - 1) (default : cp.ModInt m)) := by
  have hs : (Cpp.replicate ((Cpp.size a) + (Cpp.size b) - 1) (default : cp.ModInt m)).size = a.size + b.size - 1 := by
    simp [Cpp.replicate, Cpp.size]; omega
  have hget : ∀ i, i < a.size + b.size - 1 →
      (Cpp.replicate ((Cpp.size a) + (Cpp.size b) - 1) (default : cp.ModInt m))[i]! = default := by
    intro i hi
    simp only [Cpp.replicate, Cpp.size, getElem!_def, Array.getElem?_replicate]
    rw [if_pos (by omega)]
  refine ⟨hs, fun i hi => ?_, fun k hk => ?_⟩
  · rw [hs] at hi; rw [hget i hi]; exact default_spec.1
  · rw [psum_none]; rw [hs] at hk; rw [hget k hk]; exact default_spec.2

theorem naive_step [Fact m.toNat.Prime] (a b : Array (cp.ModInt m)) (hVa : ∀ i, i < a.size → V a[i]!) (q q' : ℕ → ℕ → Bool)
    (ans : Array (cp.ModInt m)) (hst : NaiveSt a b q ans) (i0 j0 : ℕ) (hi0 : i0 < a.size) (hj0 : j0 < b.size)
    (hq0 : q i0 j0 = false) (hq' : ∀ i j, q' i j = true ↔ q i j = true ∨ (i = i0 ∧ j = j0)) :
    NaiveSt a b q' (Cpp.set ans ((i0 : Int) + (j0 : Int))
      (Cpp.get ans ((i0 : Int) + (j0 : Int)) + Cpp.get a (i0 : Int) * Cpp.get b (j0 : Int))) := by
  obtain ⟨hs, hV, hz⟩ := hst
  have hidx : ((i0 : Int) + (j0 : Int)).toNat = i0 + j0 := by omega
  have hlt : i0 + j0 < ans.size := by omega
  simp only [Cpp.get_eq, hidx, Int.toNat_natCast]
  obtain ⟨hVs, hzs⟩ := add_spec ans[i0 + j0]! (a[i0]! * b[j0]!) (hV _ hlt) (mul_spec _ _).1
  refine ⟨by simp [hs], fun i hi => ?_, fun k hk => ?_⟩
  · simp only [Cpp.size_set] at hi
    rw [Cpp.getElemBang_set _ _ _ _ (by omega)]
    split
    · exact hVs
    · exact hV i hi
  · simp only [Cpp.size_set] at hk
    rw [Cpp.getElemBang_set _ _ _ _ (by omega), psum_step _ _ _ _ q q' i0 j0 hi0 hj0 hq0 hq' k, hidx]
    split
    · rename_i hk'; subst hk'; rw [hzs, hz _ hk, (mul_spec _ _).2]
    · rename_i hk'; rw [hz k hk, add_zero]

theorem naive_congr [Fact m.toNat.Prime] (a b : Array (cp.ModInt m)) (q q' : ℕ → ℕ → Bool)
    (hq : ∀ i j, i < a.size → j < b.size → (q i j = true ↔ q' i j = true)) (ans : Array (cp.ModInt m))
    (h : NaiveSt a b q ans) : NaiveSt a b q' ans := by
  obtain ⟨hs, hV, hz⟩ := h
  refine ⟨hs, hV, fun k hk => ?_⟩
  rw [hz k hk]
  unfold psum
  apply Finset.sum_congr rfl
  intro i hi
  have := Finset.mem_range.1 hi
  by_cases hc : i ≤ k ∧ k - i < b.size
  · by_cases h' : q i (k - i) = true
    · rw [if_pos ⟨hc.1, hc.2, h'⟩, if_pos ⟨hc.1, hc.2, (hq _ _ this hc.2).1 h'⟩]
    · rw [if_neg (fun h'' => h' h''.2.2), if_neg (fun h'' => h' ((hq _ _ this hc.2).2 h''.2.2))]
  · rw [if_neg (fun h'' => hc ⟨h''.1, h''.2.1⟩), if_neg (fun h'' => hc ⟨h''.1, h''.2.1⟩)]

theorem convolution_naive_spec [Fact m.toNat.Prime] (a b : Array (cp.ModInt m)) (ha : 1 ≤ a.size) (hb : 1 ≤ b.size)
    (hVa : ∀ i, i < a.size → V a[i]!) (hVb : ∀ i, i < b.size → V b[i]!) (t : Nat) :
    ⦃fun k => ⌜k = t⌝⦄ cp.convolution_naive a b
    ⦃⇓ r k => ⌜r.size = a.size + b.size - 1 ∧ (∀ i, i < r.size → V r[i]!) ∧
      (∀ k', k' < r.size → z r[k']! = conv (fun i => z a[i]!) (fun j => z b[j]!) a.size b.size k') ∧
      k ≤ t + a.size + b.size + (a.size + 1) * (b.size + 1)⌝⦄ := by
  mvcgen [cp.convolution_naive]
  case inv1 =>
    exact ⇓⟨xs, ans⟩ k => ⌜NaiveSt a b (fun _ j => decide (j < xs.prefix.length)) ans ∧
      k ≤ t + a.size + b.size + xs.prefix.length * (a.size + 1)⌝
  case inv2 =>
    rename_i _ _ _ _ _ _ _ _ pref1 _ _ _ _ k1 _
    exact ⇓⟨xs, ans⟩ k => ⌜NaiveSt a b (fun i j => decide (j < pref1.length ∨ (j = pref1.length ∧ i < xs.prefix.length))) ans ∧
      k ≤ k1 + 1 + xs.prefix.length⌝
  case inv3 =>
    exact ⇓⟨xs, ans⟩ k => ⌜NaiveSt a b (fun i _ => decide (i < xs.prefix.length)) ans ∧
      k ≤ t + a.size + b.size + xs.prefix.length * (b.size + 1)⌝
  case inv4 =>
    rename_i _ _ _ _ _ _ _ _ pref1 _ _ _ _ k1 _
    exact ⇓⟨xs, ans⟩ k => ⌜NaiveSt a b (fun i j => decide (i < pref1.length ∨ (i = pref1.length ∧ j < xs.prefix.length))) ans ∧
      k ≤ k1 + 1 + xs.prefix.length⌝
  case vc1.step =>
    rename_i k0 hk0 _ _ _ _ _ hlt pref1 cur1 _ hs1 _ k1 hout pref cur _ hs arr k hinv _
    obtain ⟨hst, hk⟩ := hinv
    dsimp only at hst hk ⊢
    have hc := range_cursor hs
    have hp := range_prefix_length hs
    have hc1 := range_cursor hs1
    have hp1 := range_prefix_length hs1
    simp +zetaDelta only [Cpp.size, sub_zero, zero_add, Int.toNat_natCast] at hc hp hc1 hp1 ⊢
    subst hc hc1
    try simp only [List.length_append, List.length_singleton] at hk ⊢
    refine ⟨naive_step a b hVa _ _ arr hst pref.length pref1.length hp hp1 (by simp) (fun i j => ?_), by omega⟩
    simp only [decide_eq_true_eq]; omega
  case vc8.step =>
    rename_i k0 hk0 _ _ _ _ _ hlt pref1 cur1 _ hs1 _ k1 hout pref cur _ hs arr k hinv _
    obtain ⟨hst, hk⟩ := hinv
    dsimp only at hst hk ⊢
    have hc := range_cursor hs
    have hp := range_prefix_length hs
    have hc1 := range_cursor hs1
    have hp1 := range_prefix_length hs1
    simp +zetaDelta only [Cpp.size, sub_zero, zero_add, Int.toNat_natCast] at hc hp hc1 hp1 ⊢
    subst hc hc1
    try simp only [List.length_append, List.length_singleton] at hk ⊢
    refine ⟨naive_step a b hVa _ _ arr hst pref1.length pref.length hp1 hp (by simp) (fun i j => ?_), by omega⟩
    simp only [decide_eq_true_eq]; omega
  case vc2.step.pre =>
    rename_i k0 hk0 _ _ _ _ _ hlt pref1 cur1 _ hs1 arr k1 hout
    obtain ⟨hst, hk⟩ := hout
    dsimp only at hst hk ⊢
    refine ⟨naive_congr a b _ _ (fun i j _ _ => by simp) _ hst, by simp⟩
  case vc9.step.pre =>
    rename_i k0 hk0 _ _ _ _ _ hlt pref1 cur1 _ hs1 arr k1 hout
    obtain ⟨hst, hk⟩ := hout
    dsimp only at hst hk ⊢
    refine ⟨naive_congr a b _ _ (fun i j _ _ => by simp) _ hst, by simp⟩
  case vc3.step.post.success =>
    rename_i k0 hk0 _ _ _ _ _ hlt pref1 cur1 _ hs1 arr k1 hout r k hinn
    obtain ⟨hst, hk⟩ := hinn
    obtain ⟨_, hk1⟩ := hout
    dsimp only at hst hk hk1 ⊢
    have hp1 := range_prefix_length hs1
    simp +zetaDelta only [Cpp.size, sub_zero, Int.toNat_natCast, range_length] at hp1 hk hst ⊢
    try simp only [List.length_append, List.length_singleton] at hk ⊢
    refine ⟨naive_congr a b _ _ (fun i j hi hj => ?_) _ hst, ?_⟩
    · simp only [decide_eq_true_eq]; omega
    · rw [Nat.add_mul]; omega
  case vc10.step.post.success =>
    rename_i k0 hk0 _ _ _ _ _ hlt pref1 cur1 _ hs1 arr k1 hout r k hinn
    obtain ⟨hst, hk⟩ := hinn
    obtain ⟨_, hk1⟩ := hout
    dsimp only at hst hk hk1 ⊢
    have hp1 := range_prefix_length hs1
    simp +zetaDelta only [Cpp.size, sub_zero, Int.toNat_natCast, range_length] at hp1 hk hst ⊢
    try simp only [List.length_append, List.length_singleton] at hk ⊢
    refine ⟨naive_congr a b _ _ (fun i j hi hj => ?_) _ hst, ?_⟩
    · simp only [decide_eq_true_eq]; omega
    · rw [Nat.add_mul]; omega
  case vc5.isTrue.pre =>
    rename_i k0 hk0 _ _ _ _ _ hlt
    refine ⟨?_, by simp +zetaDelta [Cpp.size] at hk0 ⊢; omega⟩
    exact naive_congr a b _ _ (fun i j _ _ => by simp) _ (naive_init a b)
  case vc12.isFalse.pre =>
    rename_i k0 hk0 _ _ _ _ _ hlt
    refine ⟨?_, by simp +zetaDelta [Cpp.size] at hk0 ⊢; omega⟩
    exact naive_congr a b _ _ (fun i j _ _ => by simp) _ (naive_init a b)
  case vc6.isTrue.post.success =>
    rename_i k0 hk0 _ _ _ _ _ hlt r k hout
    obtain ⟨⟨hs, hV, hz⟩, hk⟩ := hout
    dsimp only at hs hV hz hk
    simp +zetaDelta only [Cpp.size, sub_zero, Int.toNat_natCast, range_length] at hk hz
    refine ⟨hs, hV, fun k' hk' => by rw [hz k' hk', psum_all _ _ _ _ _ (fun i j _ hj => by simp [hj])], ?_⟩
    have : b.size * (a.size + 1) ≤ (a.size + 1) * (b.size + 1) := by nlinarith
    omega
  case vc13.isFalse.post.success =>
    rename_i k0 hk0 _ _ _ _ _ hlt r k hout
    obtain ⟨⟨hs, hV, hz⟩, hk⟩ := hout
    dsimp only at hs hV hz hk
    simp +zetaDelta only [Cpp.size, sub_zero, Int.toNat_natCast, range_length] at hk hz
    refine ⟨hs, hV, fun k' hk' => by rw [hz k' hk', psum_all _ _ _ _ _ (fun i j hi _ => by simp [hi])], ?_⟩
    have : a.size * (b.size + 1) ≤ (a.size + 1) * (b.size + 1) := by nlinarith
    omega
  all_goals trivial

end Proofs.Cpp.Convolution
