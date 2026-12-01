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

theorem zval (N h : Nat) (hN1 : 1 ≤ N) (hbc : Cpp.bitCeil N = 2 ^ h) (h30 : h ≤ 30) :
    Cpp.toSigned 32 (UInt32.ofNat (Cpp.bitCeil (UInt32.ofInt (N : Int)).toNat)).toNat = ((2 ^ h : Nat) : Int) := by
  have hle := (Cpp.bitCeil_spec N).1
  have hp : 2 ^ h ≤ 2 ^ 30 := Nat.pow_le_pow_right (by norm_num) h30
  have e1 : (UInt32.ofInt (N : Int)).toNat = N := by simp [UInt32.ofInt]; omega
  have e2 : (UInt32.ofNat (2 ^ h)).toNat = 2 ^ h := by simp; omega
  rw [e1, hbc, e2, toSigned_small _ (by omega)]

theorem resize_pad {α : Type} [Inhabited α] (v : Array α) (Z : Nat) (hZ : v.size ≤ Z) :
    (Cpp.resize v (Z : Int) default).size = Z ∧
      ∀ i, (Cpp.resize v (Z : Int) default)[i]! = if i < v.size then v[i]! else default := by
  unfold Cpp.resize
  simp only [Int.toNat_natCast]
  by_cases hc : Z ≤ v.size
  · have hZe : Z = v.size := by omega
    subst hZe
    rw [if_pos (le_refl _), Array.extract_size]
    refine ⟨rfl, fun i => ?_⟩
    split
    · rfl
    · rename_i hi; simp [getElem!_def, hi]
  · rw [if_neg hc]
    refine ⟨by simp; omega, fun i => ?_⟩
    simp only [getElem!_def, Array.getElem?_append, Array.getElem?_replicate]
    split <;> split <;> simp_all <;> omega

theorem resize_trunc {α : Type} [Inhabited α] (v : Array α) (N : Nat) (hN : N ≤ v.size) :
    (Cpp.resize v (N : Int) default).size = N ∧ ∀ i, i < N → (Cpp.resize v (N : Int) default)[i]! = v[i]! := by
  unfold Cpp.resize
  simp only [Int.toNat_natCast, if_pos hN]
  refine ⟨by simp; omega, fun i hi => ?_⟩
  simp only [getElem!_def, Array.getElem?_extract]
  simp_all

theorem peval_pad {F : Type} [_root_.Field F] (u w : ℕ → F) (n Z : ℕ) (hnZ : n ≤ Z) (hu : ∀ i, i < n → w i = u i)
    (hz : ∀ i, n ≤ i → i < Z → w i = 0) (y : F) : peval w Z y = peval u n y := by
  unfold peval
  rw [← Finset.sum_range_add_sum_Ico _ hnZ]
  rw [Finset.sum_eq_zero (s := Finset.Ico n Z) (fun i hi => by
    have := Finset.mem_Ico.1 hi; rw [hz i this.1 this.2, zero_mul]), add_zero]
  apply Finset.sum_congr rfl
  intro i hi; rw [hu i (Finset.mem_range.1 hi)]

theorem coeff_of_eval {F : Type} [_root_.Field F] (r c : ℕ → F) (N : ℕ) (w : F) (K : F)
    (hw : ∀ i j, i < N → j < N → w ^ i = w ^ j → i = j)
    (h : ∀ k, k < N → peval r N (w ^ k) = K * peval c N (w ^ k)) : ∀ i, i < N → r i = K * c i := by
  have := coeffs_zero (fun i => r i - K * c i) N w hw (fun k hk => by
    unfold peval at h ⊢
    have := h k hk
    simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
    rw [this]; ring)
  intro i hi
  exact sub_eq_zero.1 (this i hi)

theorem om_full (M : Nat) [Fact M.Prime] (g : Int) (hg : (g : ZMod M) ≠ 0) (h : Nat) (hh : 2 ^ h ∣ M - 1) :
    om M g h ^ 2 ^ h = 1 := by
  rw [om_pow M g h h h hh le_rfl le_rfl, Nat.sub_self]
  unfold om
  rw [pow_zero, Nat.div_one]
  exact ZMod.pow_card_sub_one_eq_one hg

theorem g_ne_zero (M : Nat) (g : Int) (h1 : 1 ≤ g) (h2 : g < M) : (g : ZMod M) ≠ 0 := by
  have : (g : ZMod M) = ((g.toNat : Nat) : ZMod M) := by rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
  rw [this]; exact zmod_ne_zero _ _ (by omega) (by omega)

/-- One step of the pointwise product loop of `convolution_fft`. -/
theorem mul_loop_step (arr ra rb : Array (cp.ModInt m)) (Z L : Nat) (hL : L < Z) (hsz : arr.size = Z)
    (hV : ∀ i, i < Z → V arr[i]!)
    (hz : ∀ i, i < Z → z arr[i]! = if i < L then z ra[i]! * z rb[i]! else z ra[i]!) :
    (Cpp.set arr (L : Int) (Cpp.get arr (L : Int) * Cpp.get rb (L : Int))).size = Z ∧
    (∀ i, i < Z → V (Cpp.set arr (L : Int) (Cpp.get arr (L : Int) * Cpp.get rb (L : Int)))[i]!) ∧
    ∀ i, i < Z → z (Cpp.set arr (L : Int) (Cpp.get arr (L : Int) * Cpp.get rb (L : Int)))[i]! =
      if i < L + 1 then z ra[i]! * z rb[i]! else z ra[i]! := by
  simp only [Cpp.get_eq, Int.toNat_natCast]
  refine ⟨by simp [hsz], fun i hi => ?_, fun i hi => ?_⟩
  · rw [Cpp.getElemBang_set _ _ _ _ (by simp; omega)]
    split
    · exact (mul_spec _ _).1
    · exact hV i hi
  · rw [Cpp.getElemBang_set _ _ _ _ (by simp; omega)]
    simp only [Int.toNat_natCast]
    split
    · rename_i he; subst he; rw [(mul_spec _ _).2, hz _ hL, if_neg (by omega), if_pos (by omega)]
    · rename_i he; rw [hz i hi]
      by_cases h1 : i < L
      · rw [if_pos h1, if_pos (by omega)]
      · rw [if_neg h1, if_neg (by omega)]

/-- One step of the final scaling loop of `convolution_fft`. -/
theorem scal_loop_step (arr t5 : Array (cp.ModInt m)) (c : cp.ModInt m) (Z L : Nat) (hL : L < Z) (hsz : arr.size = Z)
    (hV : ∀ i, i < Z → V arr[i]!)
    (hz : ∀ i, i < Z → z arr[i]! = if i < L then z t5[i]! * z c else z t5[i]!) :
    (Cpp.set arr (L : Int) (Cpp.get arr (L : Int) * c)).size = Z ∧
    (∀ i, i < Z → V (Cpp.set arr (L : Int) (Cpp.get arr (L : Int) * c))[i]!) ∧
    ∀ i, i < Z → z (Cpp.set arr (L : Int) (Cpp.get arr (L : Int) * c))[i]! =
      if i < L + 1 then z t5[i]! * z c else z t5[i]! := by
  simp only [Cpp.get_eq, Int.toNat_natCast]
  refine ⟨by simp [hsz], fun i hi => ?_, fun i hi => ?_⟩
  · rw [Cpp.getElemBang_set _ _ _ _ (by simp; omega)]
    split
    · exact (mul_spec _ _).1
    · exact hV i hi
  · rw [Cpp.getElemBang_set _ _ _ _ (by simp; omega)]
    simp only [Int.toNat_natCast]
    split
    · rename_i he; subst he; rw [(mul_spec _ _).2, hz _ hL, if_neg (by omega), if_pos (by omega)]
    · rename_i he; rw [hz i hi]
      by_cases h1 : i < L
      · rw [if_pos h1, if_pos (by omega)]
      · rw [if_neg h1, if_neg (by omega)]

theorem butterfly_triple [Fact m.toNat.Prime] (a : Array (cp.ModInt m)) (hm31 : m.toNat < 2 ^ 31)
    (hn : a.size = 2 ^ Nat.log2 a.size) (hh : Nat.log2 a.size ≤ countrZero 32 (m - 1).toNat)
    (hV : ∀ i, i < a.size → V a[i]!) (t : Nat) :
    ⦃fun k => ⌜k = t⌝⦄ cp.butterfly a
    ⦃⇓ r k => ⌜r.size = a.size ∧ (∀ i, i < a.size → V r[i]!) ∧
      ∃ g : Int, 1 ≤ g ∧ g < m.toNat ∧ IsPRoot m.toNat g.toNat ∧ (∀ h' : Nat, 2 ≤ h' → (h' : Int) < g → ¬ IsPRoot m.toNat h') ∧
        (∀ s, s < a.size → z r[s]! = peval (fun i => z a[i]!) a.size (om m.toNat g (Nat.log2 a.size) ^ rev (Nat.log2 a.size) s)) ∧
        k ≤ t + 3115 + 1500 * m.toNat + (4 * a.size + 4) * Nat.log2 a.size⌝⦄ :=
  butterfly_spec a (Nat.log2 a.size) hm31 hn hh hV t

theorem butterfly_inv_triple [Fact m.toNat.Prime] (a : Array (cp.ModInt m)) (hm31 : m.toNat < 2 ^ 31)
    (hn : a.size = 2 ^ Nat.log2 a.size) (hh : Nat.log2 a.size ≤ countrZero 32 (m - 1).toNat)
    (hV : ∀ i, i < a.size → V a[i]!) (Pol : ZMod m.toNat → ZMod m.toNat)
    (hin : ∀ g : Int, 1 ≤ g → g < m.toNat → IsPRoot m.toNat g.toNat →
      (∀ h' : Nat, 2 ≤ h' → (h' : Int) < g → ¬ IsPRoot m.toNat h') →
      ∀ s, s < a.size → z a[s]! = Pol (om m.toNat g (Nat.log2 a.size) ^ rev (Nat.log2 a.size) s)) (t : Nat) :
    ⦃fun k => ⌜k = t⌝⦄ cp.butterfly_inv a
    ⦃⇓ r k => ⌜r.size = a.size ∧ (∀ i, i < a.size → V r[i]!) ∧
      (∀ y : ZMod m.toNat, y ^ a.size = 1 → peval (fun i => z r[i]!) a.size y = (a.size : ZMod m.toNat) * Pol y) ∧
      k ≤ t + 3115 + 1500 * m.toNat + (4 * a.size + 4) * Nat.log2 a.size⌝⦄ :=
  butterfly_inv_spec a (Nat.log2 a.size) hm31 hn hh hV Pol hin t

theorem convolution_fft_spec [hfp : Fact m.toNat.Prime] (a b : Array (cp.ModInt m)) (hm31 : m.toNat < 2 ^ 31)
    (ha : 1 ≤ a.size) (hb : 1 ≤ b.size)
    (hVa : ∀ i, i < a.size → V a[i]!) (hVb : ∀ i, i < b.size → V b[i]!) (h : Nat)
    (hbc : Cpp.bitCeil (a.size + b.size - 1) = 2 ^ h) (hh : h ≤ countrZero 32 (m - 1).toNat) (t : Nat) :
    ⦃fun k => ⌜k = t⌝⦄ cp.convolution_fft a b
    ⦃⇓ r k => ⌜r.size = a.size + b.size - 1 ∧ (∀ i, i < r.size → V r[i]!) ∧
      (∀ k', k' < r.size → z r[k']! = conv (fun i => z a[i]!) (fun j => z b[j]!) a.size b.size k') ∧
      k ≤ t + 10000 + 4500 * m.toNat + 3 * ((4 * 2 ^ h + 4) * h) + 5 * 2 ^ h⌝⦄ := by
  have hp : m.toNat.Prime := hfp.out
  have h2m : 2 ≤ m.toNat := hp.two_le
  obtain ⟨hR30, hRd, hme⟩ := cz_facts hm31 h2m
  have hN1 : 1 ≤ a.size + b.size - 1 := by omega
  have hNZ : a.size + b.size - 1 ≤ 2 ^ h := by rw [← hbc]; exact (Cpp.bitCeil_spec _).1
  have hZ30 : 2 ^ h ≤ 2 ^ 30 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hzval : Cpp.toSigned 32 (UInt32.ofNat (Cpp.bitCeil (UInt32.ofInt ((a.size : Int) + (b.size : Int) - 1)).toNat)).toNat
      = ((2 ^ h : Nat) : Int) := by
    rw [show (a.size : Int) + (b.size : Int) - 1 = ((a.size + b.size - 1 : Nat) : Int) by omega]
    exact zval _ h hN1 hbc (by omega)
  have hlog : Nat.log2 (2 ^ h) = h := Nat.log2_two_pow
  have hZdvd : 2 ^ h ∣ m.toNat - 1 := dvd_trans (pow_dvd_pow 2 hh) hRd
  have hZm : 2 ^ h < m.toNat := by have := Nat.le_of_dvd (by omega) hZdvd; omega
  have hpa := resize_pad a (2 ^ h) (by omega)
  have hpb := resize_pad b (2 ^ h) (by omega)
  mvcgen [cp.convolution_fft, butterfly_triple, butterfly_inv_triple, inv_triple]
  case inv1 =>
    rename_i _ _ _ _ _ _ ra _ _ _ rb k1 _
    exact ⇓⟨xs, arr⟩ k => ⌜arr.size = 2 ^ h ∧ (∀ i, i < 2 ^ h → V arr[i]!) ∧
      (∀ i, i < 2 ^ h → z arr[i]! = if i < xs.prefix.length then z ra[i]! * z rb[i]! else z ra[i]!) ∧
      k ≤ k1 + xs.prefix.length⌝
  case inv2 =>
    rename_i _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ t5 _ _ _ _ iz k2 _
    exact ⇓⟨xs, arr⟩ k => ⌜arr.size = a.size + b.size - 1 ∧ (∀ i, i < a.size + b.size - 1 → V arr[i]!) ∧
      (∀ i, i < a.size + b.size - 1 → z arr[i]! = if i < xs.prefix.length then z t5[i]! * z iz else z t5[i]!) ∧
      k ≤ k2 + xs.prefix.length⌝
  case vc2.hn => simp +zetaDelta only [Cpp.size, hzval]; rw [hpa.1, hlog]
  case vc3.hh => simp +zetaDelta only [Cpp.size, hzval]; rw [hpa.1, hlog]; exact hh
  case vc4.hV =>
    simp +zetaDelta only [Cpp.size, hzval]; rw [hpa.1]; intro i hi; rw [hpa.2]
    split
    · exact hVa i (by assumption)
    · exact default_spec.1
  case vc6.hn => simp +zetaDelta only [Cpp.size, hzval]; rw [hpb.1, hlog]
  case vc7.hh => simp +zetaDelta only [Cpp.size, hzval]; rw [hpb.1, hlog]; exact hh
  case vc8.hV =>
    simp +zetaDelta only [Cpp.size, hzval]; rw [hpb.1]; intro i hi; rw [hpb.2]
    split
    · exact hVb i (by assumption)
    · exact default_spec.1
  case vc9.step =>
    rename_i _ _ _ _ _ _ ra _ hra _ rb _ hrb pref cur _ hs arr k hinv _
    obtain ⟨hsz, hV, hz, hk⟩ := hinv
    dsimp only at hsz hV hz hk ⊢
    have hc := range_cursor hs
    have hpl := range_prefix_length hs
    simp +zetaDelta only [Cpp.size, hzval, sub_zero, zero_add, Int.toNat_natCast] at hc hpl ⊢
    subst hc
    simp only [List.length_append, List.length_singleton]
    obtain ⟨r1, r2, r3⟩ := mul_loop_step arr ra rb _ _ hpl hsz hV hz
    exact ⟨r1, r2, r3, by omega⟩
  case vc10.post.success.post.success.pre =>
    rename_i _ _ _ _ _ _ ra _ hra _ rb _ hrb
    obtain ⟨hsa, hVa', _⟩ := hra
    simp +zetaDelta only [Cpp.size, hzval] at hsa hVa'
    rw [hpa.1] at hsa hVa'
    refine ⟨hsa, hVa', fun i hi => by simp, by simp⟩
  case vc12.hn =>
    rename_i _ _ _ _ _ _ ra _ hra _ rb _ hrb prod _ hprod
    rw [hprod.1, hlog]
  case vc13.hh =>
    rename_i _ _ _ _ _ _ ra _ hra _ rb _ hrb prod _ hprod
    rw [hprod.1, hlog]; exact hh
  case vc14.hV =>
    rename_i _ _ _ _ _ _ ra _ hra _ rb _ hrb prod _ hprod
    rw [hprod.1]; exact hprod.2.1
  case vc15.Pol =>
    exact fun y => peval (fun i => z a[i]!) a.size y * peval (fun j => z b[j]!) b.size y
  case vc16.hin =>
    rename_i _ _ _ _ _ _ ra _ hra _ rb _ hrb prod _ hprod
    obtain ⟨hsp, _, hzp, _⟩ := hprod
    obtain ⟨hsa, _, ga, hga1, hga2, hgap, hgam, hra', _⟩ := hra
    obtain ⟨hsb, _, gb, hgb1, hgb2, hgbp, hgbm, hrb', _⟩ := hrb
    simp +zetaDelta only [Cpp.size, hzval, range_length, sub_zero, Int.toNat_natCast] at hsa hra' hsb hrb' hzp
    rw [hpa.1] at hsa hra'
    rw [hpb.1] at hsb hrb'
    rw [hlog] at hra' hrb'
    intro g hg1 hg2 hgp hgm s hs
    rw [hsp] at hs
    rw [hsp, hlog, hzp s hs, if_pos hs, hra' s hs, hrb' s hs]
    have e1 := pr_unique m.toNat ga g hga1 hgap hgam hg1 hgp hgm h2m hga2 hg2
    have e2 := pr_unique m.toNat gb g hgb1 hgbp hgbm hg1 hgp hgm h2m hgb2 hg2
    subst e1 e2
    rw [peval_pad (fun i => z a[i]!) _ a.size (2 ^ h) (by omega) (fun i hi => by rw [hpa.2, if_pos hi])
        (fun i hi1 hi2 => by rw [hpa.2, if_neg (by omega)]; exact default_spec.2),
      peval_pad (fun i => z b[i]!) _ b.size (2 ^ h) (by omega) (fun i hi => by rw [hpb.2, if_pos hi])
        (fun i hi1 hi2 => by rw [hpb.2, if_neg (by omega)]; exact default_spec.2)]
  case vc17.hx =>
    simp +zetaDelta only [Cpp.size, hzval]
    apply x_ne_zero_of_z
    rw [(intCast_spec _).2]
    push_cast
    exact_mod_cast zmod_ne_zero m.toNat (2 ^ h) Nat.one_le_two_pow hZm
  case vc18.step =>
    rename_i _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ t5 _ _ _ _ iz _ _ pref cur _ hs arr k hinv _
    obtain ⟨hsz, hV, hz, hk⟩ := hinv
    dsimp only at hsz hV hz hk ⊢
    have hc := range_cursor hs
    have hpl := range_prefix_length hs
    simp +zetaDelta only [Cpp.size, sub_zero, zero_add, Int.toNat_natCast] at hc hpl ⊢
    have hpl' : pref.length < a.size + b.size - 1 := by omega
    subst hc
    simp only [List.length_append, List.length_singleton]
    obtain ⟨r1, r2, r3⟩ := scal_loop_step arr t5 iz _ _ hpl' hsz hV hz
    exact ⟨r1, r2, r3, by omega⟩
  case vc19.post.success.post.success.post.success.post.success.post.success.pre =>
    rename_i _ _ _ _ _ _ ra _ hra _ rb _ hrb prod _ hprod t5 _ _ ht5 _ iz _ hiz
    obtain ⟨hs5, hV5, _⟩ := ht5
    have hsp := hprod.1
    simp +zetaDelta only [Cpp.size]
    rw [show (a.size : Int) + (b.size : Int) - 1 = ((a.size + b.size - 1 : Nat) : Int) by omega]
    have ht := resize_trunc t5 (a.size + b.size - 1) (by omega)
    refine ⟨ht.1, fun i hi => by rw [ht.2 i hi]; exact hV5 i (by omega), fun i hi => by rw [ht.2 i hi]; simp, by simp⟩
  case vc20.post.success.post.success.post.success.post.success.post.success.post.success =>
    rename_i _ _ _ _ _ _ ra _ hra _ rb _ hrb prod _ hprod t5 _ _ ht5 _ iz _ hiz res _ hres
    obtain ⟨hs5, _, hev, hk5⟩ := ht5
    have hsp := hprod.1
    have hkp := hprod.2.2.2
    obtain ⟨hsa, _, ga, hga1, hga2, hgap, _, _, hka⟩ := hra
    obtain ⟨hsb, _, _, _, _, _, _, _, hkb⟩ := hrb
    obtain ⟨hsr, hVr, hzr, hkr⟩ := hres
    dsimp only at hsr hVr hzr
    simp +zetaDelta only [Cpp.size, range_length, sub_zero] at hzr
    have hiz' := hiz
    obtain ⟨_, hizx, _⟩ := hiz
    have hZz : ((2 ^ h : Nat) : ZMod m.toNat) ≠ 0 := zmod_ne_zero m.toNat (2 ^ h) Nat.one_le_two_pow hZm
    have hzc : z (((Cpp.toSigned 32 (UInt32.ofNat (Cpp.bitCeil (UInt32.ofInt ((a.size : Int) + (b.size : Int) - 1)).toNat)).toNat : Int)) : cp.ModInt m)
        = ((2 ^ h : Nat) : ZMod m.toNat) := by
      rw [hzval, (intCast_spec _).2]; push_cast; rfl
    have hizz : z iz = ((2 ^ h : Nat) : ZMod m.toNat)⁻¹ := by
      simp +zetaDelta only [Cpp.size] at hizx
      rw [z_inv_word (by rw [hzc]; exact hZz) hizx, hzc]
    rw [hsp] at hev
    have hw := om_inj m.toNat ga (by omega) hgap h hZdvd
    have hgz := g_ne_zero m.toNat ga hga1 hga2
    have hcoef := coeff_of_eval (fun i => z t5[i]!) (conv (fun i => z a[i]!) (fun j => z b[j]!) a.size b.size)
      (2 ^ h) (om m.toNat ga h) ((2 ^ h : Nat) : ZMod m.toNat) hw (fun k hk => by
        have hy : (om m.toNat ga h ^ k) ^ 2 ^ h = 1 := by
          rw [← pow_mul, mul_comm, pow_mul, om_full m.toNat ga hgz h hZdvd, one_pow]
        rw [hev _ hy]
        congr 1
        exact peval_mul_conv _ _ _ _ _ (by omega) (by omega) _)
    refine ⟨hsr, by rw [hsr]; exact hVr, fun k hk => ?_, ?_⟩
    · rw [hsr] at hk
      rw [hzr k hk, if_pos (by omega), hizz, hcoef k (by omega)]
      field_simp
    · obtain ⟨_, _, hkiz⟩ := hiz'
      simp +zetaDelta only [Cpp.size, hzval, range_length, sub_zero, Int.toNat_natCast] at hka hkb hkp hkiz hkr hsa hsb
      rw [hpa.1, hlog] at hka
      rw [hpb.1, hlog] at hkb
      rw [hsp, hlog] at hk5
      have hbw := bitWidth_le32 (m.toNat - 2) (by omega)
      have e : ((a.size : Int) + (b.size : Int) - 1).toNat = a.size + b.size - 1 := by omega
      rw [e] at hkiz hkr
      omega
  all_goals trivial

theorem convolution_fft_triple [Fact m.toNat.Prime] (a b : Array (cp.ModInt m)) (hm31 : m.toNat < 2 ^ 31)
    (ha : 1 ≤ a.size) (hb : 1 ≤ b.size)
    (hVa : ∀ i, i < a.size → V a[i]!) (hVb : ∀ i, i < b.size → V b[i]!)
    (hbc : Cpp.bitCeil (a.size + b.size - 1) = 2 ^ Nat.log2 (Cpp.bitCeil (a.size + b.size - 1)))
    (hh : Nat.log2 (Cpp.bitCeil (a.size + b.size - 1)) ≤ countrZero 32 (m - 1).toNat) (t : Nat) :
    ⦃fun k => ⌜k = t⌝⦄ cp.convolution_fft a b
    ⦃⇓ r k => ⌜r.size = a.size + b.size - 1 ∧ (∀ i, i < r.size → V r[i]!) ∧
      (∀ k', k' < r.size → z r[k']! = conv (fun i => z a[i]!) (fun j => z b[j]!) a.size b.size k') ∧
      k ≤ t + 10000 + 4500 * m.toNat + 3 * ((4 * 2 ^ Nat.log2 (Cpp.bitCeil (a.size + b.size - 1)) + 4) *
        Nat.log2 (Cpp.bitCeil (a.size + b.size - 1))) + 5 * 2 ^ Nat.log2 (Cpp.bitCeil (a.size + b.size - 1))⌝⦄ :=
  convolution_fft_spec a b hm31 ha hb hVa hVb _ hbc hh t

theorem zval' (N : Nat) (hN : N < 2 ^ 32) (hZ : Cpp.bitCeil N < 2 ^ 31) :
    Cpp.toSigned 32 (UInt32.ofNat (Cpp.bitCeil (UInt32.ofInt (N : Int)).toNat)).toNat = ((Cpp.bitCeil N : Nat) : Int) := by
  have e1 : (UInt32.ofInt (N : Int)).toNat = N := by simp [UInt32.ofInt]; omega
  have e2 : (UInt32.ofNat (Cpp.bitCeil N)).toNat = Cpp.bitCeil N := by simp; omega
  rw [e1, e2, toSigned_small _ hZ]

theorem log2_le_ctz (Z : Nat) (hm31 : m.toNat < 2 ^ 31) (h2 : 2 ≤ m.toNat) (hZ : Z = 2 ^ Nat.log2 Z)
    (hd : Z ∣ m.toNat - 1) : Nat.log2 Z ≤ countrZero 32 (m - 1).toNat := by
  obtain ⟨hR30, _, hme⟩ := cz_facts hm31 h2
  obtain ⟨_, _, hmax⟩ := countrZero_spec 32 (m - 1).toNat
  by_contra hc
  have hlt : countrZero 32 (m - 1).toNat < 32 := by omega
  have h1 : 2 ^ (countrZero 32 (m - 1).toNat + 1) ∣ m.toNat - 1 :=
    dvd_trans (pow_dvd_pow 2 (by omega)) (hZ ▸ hd)
  rw [← hme] at h1
  exact hmax hlt h1

theorem nonempty_of {α : Type} (a b : Array α)
    (h : ¬(!decide (Cpp.size a ≠ 0) || !decide (Cpp.size b ≠ 0)) = true) : 1 ≤ a.size ∧ 1 ≤ b.size := by
  simp [Cpp.size] at h
  obtain ⟨h1, h2⟩ := h
  exact ⟨Nat.pos_of_ne_zero (fun e => h1 (Array.eq_empty_of_size_eq_zero e)),
    Nat.pos_of_ne_zero (fun e => h2 (Array.eq_empty_of_size_eq_zero e))⟩

theorem pow_log2_of_bitCeil (N : Nat) : Cpp.bitCeil N = 2 ^ Nat.log2 (Cpp.bitCeil N) := by
  obtain ⟨_, ⟨k, hk⟩, _⟩ := Cpp.bitCeil_spec N
  rw [hk, Nat.log2_two_pow]

theorem convolution_rvalue_spec [hfp : Fact m.toNat.Prime] (a b : Array (cp.ModInt m)) (hm31 : m.toNat < 2 ^ 31)
    (hVa : ∀ i, i < a.size → V a[i]!) (hVb : ∀ i, i < b.size → V b[i]!)
    (hdiv : 1 ≤ a.size → 1 ≤ b.size → Cpp.bitCeil (a.size + b.size - 1) ∣ m.toNat - 1) (t : Nat) :
    ⦃fun k => ⌜k = t⌝⦄ cp.convolution_vec_rvalue_vec_rvalue a b
    ⦃⇓ r k => ⌜r.size = (if a.size = 0 ∨ b.size = 0 then 0 else a.size + b.size - 1) ∧ (∀ i, i < r.size → V r[i]!) ∧
      (∀ k', k' < r.size → z r[k']! = conv (fun i => z a[i]!) (fun j => z b[j]!) a.size b.size k') ∧
      k ≤ t + 20000 + 4500 * m.toNat + 3 * ((4 * Cpp.bitCeil (a.size + b.size - 1) + 4) *
        Nat.log2 (Cpp.bitCeil (a.size + b.size - 1))) + 5 * Cpp.bitCeil (a.size + b.size - 1) +
        62 * (a.size + b.size + 1)⌝⦄ := by
  mvcgen [cp.convolution_vec_rvalue_vec_rvalue, mod_triple, convolution_naive_spec, convolution_fft_triple]
  case vc1.isTrue =>
    rename_i k0 hk0 _ _ hemp
    simp +zetaDelta only [Cpp.size, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_not,
      Int.natCast_eq_zero] at hemp
    have hc : a.size = 0 ∨ b.size = 0 := hemp
    simp only [List.size_toArray, List.length_nil, if_pos hc]
    refine ⟨trivial, fun i hi => absurd hi (by simp), fun i hi => absurd hi (by simp), by omega⟩
  case vc2.ha => rename_i hne _ _ _ _ _ _; exact (nonempty_of a b hne).1
  case vc3.hb => rename_i hne _ _ _ _ _ _; exact (nonempty_of a b hne).2
  case vc8.ha => rename_i hne _ _ _ _ _ _; exact (nonempty_of a b hne).1
  case vc9.hb => rename_i hne _ _ _ _ _ _; exact (nonempty_of a b hne).2
  case vc12.hbc => exact pow_log2_of_bitCeil _
  case vc13.hh =>
    rename_i hne _ _ _ _ _ _
    obtain ⟨ha1, hb1⟩ := nonempty_of a b hne
    exact log2_le_ctz _ hm31 hfp.out.two_le (pow_log2_of_bitCeil _) (hdiv ha1 hb1)
  case vc6.isFalse.post.success.isTrue.isTrue.post.success =>
    rename_i k0 hk0 _ _ hne _ r1 k1 hr hchk hmin res k
    obtain ⟨ha1, hb1⟩ := nonempty_of a b hne
    intro hs hV hz hk
    simp only [if_neg (show ¬(a.size = 0 ∨ b.size = 0) by omega)]
    refine ⟨hs, hV, hz, ?_⟩
    simp +zetaDelta only [Cpp.size, decide_eq_true_eq] at hmin
    have hb : (a.size + 1) * (b.size + 1) ≤ 61 * (a.size + b.size + 1) := by
      rcases le_total a.size b.size with h' | h'
      · have : a.size ≤ 60 := by omega
        nlinarith
      · have : b.size ≤ 60 := by omega
        nlinarith
    omega
  case vc14.isFalse.post.success.isTrue.isFalse.post.success =>
    rename_i k0 hk0 _ _ hne _ r1 k1 hr hchk hmin res k
    obtain ⟨ha1, hb1⟩ := nonempty_of a b hne
    intro hs hV hz hk
    simp only [if_neg (show ¬(a.size = 0 ∨ b.size = 0) by omega)]
    refine ⟨hs, hV, hz, ?_⟩
    rw [← pow_log2_of_bitCeil] at hk
    omega
  case vc15.isFalse.post.success.isFalse =>
    rename_i k0 hk0 _ _ hne _ r1 k1 hr hchk
    exfalso
    obtain ⟨ha1, hb1⟩ := nonempty_of a b hne
    have hd := hdiv ha1 hb1
    have h2 := hfp.out.two_le
    have hNZ := (Cpp.bitCeil_spec (a.size + b.size - 1)).1
    have hZm := Nat.le_of_dvd (by omega) hd
    apply hchk
    simp +zetaDelta only [Cpp.size, decide_eq_true_eq]
    rw [show (a.size : Int) + (b.size : Int) - 1 = ((a.size + b.size - 1 : Nat) : Int) by omega,
      zval' _ (by omega) (by omega), hr.1]
    have hz : (UInt32.ofInt ((Cpp.bitCeil (a.size + b.size - 1) : Nat) : Int)).toNat = Cpp.bitCeil (a.size + b.size - 1) := by
      simp [UInt32.ofInt]; omega
    obtain ⟨_, _, hme⟩ := cz_facts hm31 h2
    apply UInt32.toNat_inj.1
    rw [UInt32.toNat_mod, hz, hme]
    simp only [UInt32.toNat_zero]
    exact Nat.mod_eq_zero_of_dvd hd

theorem convolution_rvalue_triple [Fact m.toNat.Prime] (a b : Array (cp.ModInt m)) (hm31 : m.toNat < 2 ^ 31)
    (hVa : ∀ i, i < a.size → V a[i]!) (hVb : ∀ i, i < b.size → V b[i]!)
    (hdiv : 1 ≤ a.size → 1 ≤ b.size → Cpp.bitCeil (a.size + b.size - 1) ∣ m.toNat - 1) (t : Nat) :
    ⦃fun k => ⌜k = t⌝⦄ cp.convolution_vec_rvalue_vec_rvalue a b
    ⦃⇓ r k => ⌜r.size = (if a.size = 0 ∨ b.size = 0 then 0 else a.size + b.size - 1) ∧ (∀ i, i < r.size → V r[i]!) ∧
      (∀ k', k' < r.size → z r[k']! = conv (fun i => z a[i]!) (fun j => z b[j]!) a.size b.size k') ∧
      k ≤ t + 20000 + 4500 * m.toNat + 3 * ((4 * Cpp.bitCeil (a.size + b.size - 1) + 4) *
        Nat.log2 (Cpp.bitCeil (a.size + b.size - 1))) + 5 * Cpp.bitCeil (a.size + b.size - 1) +
        62 * (a.size + b.size + 1)⌝⦄ :=
  convolution_rvalue_spec a b hm31 hVa hVb hdiv t

theorem conv_congr {F : Type} [_root_.Field F] (a a' b b' : ℕ → F) (n nb : ℕ) (ha : ∀ i, i < n → a i = a' i)
    (hb : ∀ j, j < nb → b j = b' j) (k : ℕ) : conv a b n nb k = conv a' b' n nb k := by
  unfold conv
  apply Finset.sum_congr rfl
  intro i hi
  split
  · rename_i hc; rw [ha i (Finset.mem_range.1 hi), hb _ hc.2]
  · rfl

/-- One step of a loop filling `arr[L] = f L`. -/
theorem fill_step {β : Type} [Inhabited β] (arr : Array β) (f : ℕ → β) (Z L : Nat) (hL : L < Z) (hsz : arr.size = Z)
    (hv : ∀ i, i < Z → arr[i]! = if i < L then f i else default) :
    (Cpp.set arr (L : Int) (f L)).size = Z ∧
    ∀ i, i < Z → (Cpp.set arr (L : Int) (f L))[i]! = if i < L + 1 then f i else default := by
  refine ⟨by simp [hsz], fun i hi => ?_⟩
  rw [Cpp.getElemBang_set _ _ _ _ (by simp; omega)]
  simp only [Int.toNat_natCast]
  split
  · rename_i he; subst he; rw [if_pos (by omega)]
  · rename_i he; rw [hv i hi]
    by_cases h1 : i < L
    · rw [if_pos h1, if_pos (by omega)]
    · rw [if_neg h1, if_neg (by omega)]

theorem replicate_fill {β : Type} [Inhabited β] (n : Nat) :
    (Cpp.replicate (n : Int) (default : β)).size = n ∧
    ∀ i, i < n → (Cpp.replicate (n : Int) (default : β))[i]! = if i < 0 then default else default := by
  refine ⟨by simp, fun i hi => ?_⟩
  simp only [Cpp.replicate, Int.toNat_natCast, getElem!_def, Array.getElem?_replicate]
  simp [hi]

section Generic
variable {T : Type} [Inhabited T] [NatCast T] [Cpp.Conv T (cp.ModInt m)]

theorem convolution_vec_vec_spec [Fact m.toNat.Prime] (a b : Array T) (hm31 : m.toNat < 2 ^ 31)
    (hcv : ∀ x : T, V (Cpp.Conv.conv x : cp.ModInt m))
    (hdiv : 1 ≤ a.size → 1 ≤ b.size → Cpp.bitCeil (a.size + b.size - 1) ∣ m.toNat - 1) (t : Nat) :
    ⦃fun k => ⌜k = t⌝⦄ cp.convolution_vec_vec (mod := m) a b
    ⦃⇓ r k => ⌜r.size = (if a.size = 0 ∨ b.size = 0 then 0 else a.size + b.size - 1) ∧
      (∀ k', k' < r.size → r[k']! = (((conv (fun i => z (Cpp.Conv.conv a[i]! : cp.ModInt m))
        (fun j => z (Cpp.Conv.conv b[j]! : cp.ModInt m)) a.size b.size k').val : Nat) : T)) ∧
      k ≤ t + 30000 + 4500 * m.toNat + 3 * ((4 * Cpp.bitCeil (a.size + b.size - 1) + 4) *
        Nat.log2 (Cpp.bitCeil (a.size + b.size - 1))) + 5 * Cpp.bitCeil (a.size + b.size - 1) +
        70 * (a.size + b.size + 1)⌝⦄ := by
  have h2 := (Fact.out : m.toNat.Prime).two_le
  mvcgen [cp.convolution_vec_vec, mod_triple, get_triple, convolution_rvalue_triple]
  case inv1 =>
    exact ⇓⟨xs, arr⟩ k => ⌜arr.size = a.size ∧ (∀ i, i < a.size → arr[i]! =
      if i < xs.prefix.length then (Cpp.Conv.conv a[i]! : cp.ModInt m) else default) ∧
      k ≤ t + 3 + a.size + b.size + xs.prefix.length⌝
  case inv2 =>
    exact ⇓⟨xs, arr⟩ k => ⌜arr.size = b.size ∧ (∀ i, i < b.size → arr[i]! =
      if i < xs.prefix.length then (Cpp.Conv.conv b[i]! : cp.ModInt m) else default) ∧
      k ≤ t + 3 + 2 * a.size + b.size + xs.prefix.length⌝
  case inv3 =>
    rename_i _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ c2 _ k2 _ _
    exact ⇓⟨xs, arr⟩ k => ⌜arr.size = a.size + b.size - 1 ∧ (∀ i, i < a.size + b.size - 1 → arr[i]! =
      if i < xs.prefix.length then ((c2[i]!.x.toNat : Nat) : T) else default) ∧
      k ≤ k2 + (a.size + b.size - 1) + 2 * xs.prefix.length⌝
  case vc1.isTrue =>
    rename_i k0 hk0 _ _ hemp
    simp +zetaDelta only [Cpp.size, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_not,
      Int.natCast_eq_zero] at hemp
    have hc : a.size = 0 ∨ b.size = 0 := hemp
    simp only [List.size_toArray, List.length_nil, if_pos hc]
    refine ⟨trivial, fun i hi => absurd hi (by simp), by omega⟩
  case vc2.step =>
    rename_i _ _ _ _ _ _ _ _ _ _ _ _ pref cur _ hs arr k hinv _
    obtain ⟨hsz, hv, hk⟩ := hinv
    dsimp only at hsz hv hk ⊢
    have hc := range_cursor hs
    have hpl := range_prefix_length hs
    simp +zetaDelta only [Cpp.size, sub_zero, zero_add, Int.toNat_natCast] at hc hpl ⊢
    subst hc
    simp only [List.length_append, List.length_singleton, Cpp.get_eq, Int.toNat_natCast]
    obtain ⟨r1, r2⟩ := fill_step arr (fun i => (Cpp.Conv.conv a[i]! : cp.ModInt m)) _ _ hpl hsz hv
    exact ⟨r1, r2, by omega⟩
  case vc4.step =>
    rename_i _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ pref cur _ hs arr k hinv _
    obtain ⟨hsz, hv, hk⟩ := hinv
    dsimp only at hsz hv hk ⊢
    have hc := range_cursor hs
    have hpl := range_prefix_length hs
    simp +zetaDelta only [Cpp.size, sub_zero, zero_add, Int.toNat_natCast] at hc hpl ⊢
    subst hc
    simp only [List.length_append, List.length_singleton, Cpp.get_eq, Int.toNat_natCast]
    obtain ⟨r1, r2⟩ := fill_step arr (fun i => (Cpp.Conv.conv b[i]! : cp.ModInt m)) _ _ hpl hsz hv
    exact ⟨r1, r2, by omega⟩
  case vc3.isFalse.post.success.isTrue.pre =>
    rename_i k0 hk0 _ _ hne _ rm km hrm hchk _ _
    simp +zetaDelta only [Cpp.size, Int.toNat_natCast]
    obtain ⟨r1, r2⟩ := replicate_fill (β := cp.ModInt m) a.size
    refine ⟨r1, fun i hi => by rw [r2 i hi]; simp, by simp; omega⟩
  case vc5.isFalse.post.success.isTrue.post.success.pre =>
    rename_i k0 hk0 _ _ hne _ rm km hrm hchk _ _ a2r k1 hinv1
    obtain ⟨_, _, hk1⟩ := hinv1
    dsimp only at hk1
    simp +zetaDelta only [Cpp.size, Int.toNat_natCast, range_length, sub_zero] at hk1 ⊢
    obtain ⟨r1, r2⟩ := replicate_fill (β := cp.ModInt m) b.size
    refine ⟨r1, fun i hi => by rw [r2 i hi]; simp, by simp; omega⟩
  case vc7.hVa =>
    rename_i _ _ _ _ _ _ _ _ _ _ _ _ a2r _ ha2 b2r _ hb2
    obtain ⟨hs, hv, _⟩ := ha2
    dsimp only at hs hv
    simp +zetaDelta only [Cpp.size, Int.toNat_natCast, range_length, sub_zero] at hv
    intro i hi; rw [hs] at hi; rw [hv i hi, if_pos hi]; exact hcv _
  case vc8.hVb =>
    rename_i _ _ _ _ _ _ _ _ _ _ _ _ a2r _ ha2 b2r _ hb2
    obtain ⟨hs, hv, _⟩ := hb2
    dsimp only at hs hv
    simp +zetaDelta only [Cpp.size, Int.toNat_natCast, range_length, sub_zero] at hv
    intro i hi; rw [hs] at hi; rw [hv i hi, if_pos hi]; exact hcv _
  case vc9.hdiv =>
    rename_i _ _ _ _ _ _ _ _ _ _ _ _ a2r _ ha2 b2r _ hb2
    rw [ha2.1, hb2.1]; exact hdiv
  case vc10.step.post.success =>
    rename_i _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ c2 _ _ _ _ pref cur _ hs arr k hinv r6 _ _ hr6
    obtain ⟨hsz, hv, hk⟩ := hinv
    dsimp only at hsz hv hk ⊢
    have hc := range_cursor hs
    have hpl := range_prefix_length hs
    simp +zetaDelta only [Cpp.size, sub_zero, zero_add, Int.toNat_natCast] at hc hpl ⊢
    have hpl' : pref.length < a.size + b.size - 1 := by omega
    subst hc
    obtain ⟨hr6, hk6⟩ := hr6
    subst hr6
    simp only [List.length_append, List.length_singleton, Cpp.get_eq, Int.toNat_natCast]
    obtain ⟨r1, r2⟩ := fill_step arr (fun i => ((c2[i]!.x.toNat : Nat) : T)) _ _ hpl' hsz hv
    exact ⟨r1, r2, by omega⟩
  case vc11.isFalse.post.success.isTrue.post.success.post.success.post.success.pre =>
    rename_i k0 hk0 _ _ hne _ rm km hrm hchk _ _ a2r _ ha2 b2r _ hb2 c2 _ k2 hc2 _
    obtain ⟨ha1, hb1⟩ := nonempty_of a b hne
    simp +zetaDelta only [Cpp.size]
    rw [show (a.size : Int) + (b.size : Int) - 1 = ((a.size + b.size - 1 : Nat) : Int) by omega]
    obtain ⟨r1, r2⟩ := replicate_fill (β := T) (a.size + b.size - 1)
    refine ⟨r1, fun i hi => by rw [r2 i hi]; simp, by simp⟩
  case vc12.isFalse.post.success.isTrue.post.success.post.success.post.success.post.success =>
    rename_i k0 hk0 _ _ hne _ rm km hrm hchk _ _ a2r k1 ha2 b2r k1' hb2 c2 _ k2 hc2 _ res k hres
    obtain ⟨ha1, hb1⟩ := nonempty_of a b hne
    obtain ⟨hsa, hva, hka⟩ := ha2
    obtain ⟨hsb, hvb, hkb⟩ := hb2
    obtain ⟨hsc, hVc, hzc, hkc⟩ := hc2
    obtain ⟨hsr, hvr, hkr⟩ := hres
    dsimp only at hva hka hvb hkb hvr hkr
    simp +zetaDelta only [Cpp.size, Int.toNat_natCast, range_length, sub_zero] at hva hka hvb hkb hvr hkr
    have e : ((a.size : Int) + (b.size : Int) - 1).toNat = a.size + b.size - 1 := by omega
    rw [e] at hvr hkr
    rw [hsa, hsb] at hsc hzc hkc
    simp only [if_neg (show ¬(a.size = 0 ∨ b.size = 0) by omega)] at hsc ⊢
    refine ⟨hsr, fun k' hk' => ?_, by omega⟩
    rw [hsr] at hk'
    rw [hvr k' hk', if_pos hk']
    congr 1
    have hval : (z c2[k']!).val = c2[k']!.x.toNat := by
      unfold z; exact ZMod.val_natCast_of_lt (hVc _ (by omega))
    rw [conv_congr (fun i => z (Cpp.Conv.conv a[i]! : cp.ModInt m)) (fun i => z a2r[i]!)
      (fun j => z (Cpp.Conv.conv b[j]! : cp.ModInt m)) (fun j => z b2r[j]!) a.size b.size
      (fun i hi => by rw [hva i hi, if_pos hi]) (fun j hj => by rw [hvb j hj, if_pos hj]),
      ← hzc k' (by omega), hval]
  case vc16.isFalse.post.success.isFalse =>
    rename_i k0 hk0 _ _ hne _ r1 k1 hr hchk
    exfalso
    obtain ⟨ha1, hb1⟩ := nonempty_of a b hne
    have hd := hdiv ha1 hb1
    have hNZ := (Cpp.bitCeil_spec (a.size + b.size - 1)).1
    have hZm := Nat.le_of_dvd (by omega) hd
    apply hchk
    simp +zetaDelta only [Cpp.size, decide_eq_true_eq]
    rw [show (a.size : Int) + (b.size : Int) - 1 = ((a.size + b.size - 1 : Nat) : Int) by omega,
      zval' _ (by omega) (by omega), hr.1]
    have hz : (UInt32.ofInt ((Cpp.bitCeil (a.size + b.size - 1) : Nat) : Int)).toNat = Cpp.bitCeil (a.size + b.size - 1) := by
      simp [UInt32.ofInt]; omega
    obtain ⟨_, _, hme⟩ := cz_facts hm31 h2
    apply UInt32.toNat_inj.1
    rw [UInt32.toNat_mod, hz, hme]
    simp only [UInt32.toNat_zero]
    exact Nat.mod_eq_zero_of_dvd hd
  all_goals trivial

end Generic

end Proofs.Cpp.Convolution
