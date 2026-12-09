import Proofs.Cpp.Gen.BitwiseConvolution
import Proofs.Math.BitwiseMath
import Proofs.Cpp.Lib.Basic
import Proofs.Cpp.CombinationModInt

open Std.Do Proofs.Cpp Proofs.Cpp.Gen Proofs.BitwiseMath

namespace Proofs.Cpp.BitwiseConvolution

variable {T : Type} [Inhabited T] [Add T] [Sub T] [Mul T]
variable {R : Type} [CommRing R]

/-- `z` maps `T` into the commutative ring `R`; `+`, `-` respect `z` on the valid values `V`, and products are
valid and respect `z`. -/
structure Rep (V : T → Prop) (z : T → R) : Prop where
  add : ∀ a b, V a → V b → V (a + b) ∧ z (a + b) = z a + z b
  sub : ∀ a b, V a → V b → V (a - b) ∧ z (a - b) = z a - z b
  mul : ∀ a b, V (a * b) ∧ z (a * b) = z a * z b

theorem land_pow (s i : Nat) : s &&& 2 ^ i = if s.testBit i then 2 ^ i else 0 := by
  apply Nat.eq_of_testBit_eq; intro j
  rw [Nat.testBit_land, Nat.testBit_two_pow]
  split_ifs with h
  · rw [Nat.testBit_two_pow]; by_cases e : i = j <;> simp_all
  · simp only [Nat.zero_testBit]; by_cases e : i = j <;> simp_all

theorem land_cpp (s i : Nat) : land (s : Int) ((2 ^ i : Nat) : Int) = ((s &&& 2 ^ i : Nat) : Int) := rfl
theorem lxor_cpp (s i : Nat) : lxor (s : Int) ((2 ^ i : Nat) : Int) = ((s ^^^ 2 ^ i : Nat) : Int) := rfl

/-- After the passes for bits below `i`: valid values equal to `G`. -/
def BInv (V : T → Prop) (z : T → R) (up : Bool) (c : R) (N i : Nat) (f : Nat → R) (b : Array T) : Prop :=
  b.size = N ∧ ∀ U < N, V b[U]! ∧ z b[U]! = G up c N i f U

/-- During the pass for bit `i`, after the positions below `m`. -/
def PInv (V : T → Prop) (z : T → R) (up : Bool) (c : R) (N i : Nat) (f : Nat → R) (m : Nat) (b : Array T) : Prop :=
  b.size = N ∧ ∀ U < N, V b[U]! ∧ z b[U]! = if U < m then passG up c i (G up c N i f) U else G up c N i f U

theorem pinv_zero {V : T → Prop} {z : T → R} {up : Bool} {c : R} {N i : Nat} {f : Nat → R} {b : Array T}
    (h : BInv V z up c N i f b) : PInv V z up c N i f 0 b :=
  ⟨h.1, fun U hU => by simpa using h.2 U hU⟩

theorem pinv_full {V : T → Prop} {z : T → R} {up : Bool} {c : R} {N i : Nat} {f : Nat → R} {b : Array T}
    (h : PInv V z up c N i f N b) : BInv V z up c N (i + 1) f b :=
  ⟨h.1, fun U hU => by have := h.2 U hU; rw [if_pos hU] at this; rw [G_step]; exact this⟩

theorem passG_inactive {up : Bool} {c : R} {i : Nat} {g : Nat → R} {S : Nat} (h : act up i S = false) :
    passG up c i g S = g S := by unfold passG; rw [h]; rfl

theorem act_flip (up : Bool) (i S : Nat) : act up i (S ^^^ 2 ^ i) = !act up i S := by
  simp only [act, testBit_xor_pow, decide_true]; cases S.testBit i <;> cases up <;> rfl

theorem pinv_act {V : T → Prop} {z : T → R} {up : Bool} {c : R} {k i : Nat} {f : Nat → R} {m : Nat}
    {b : Array T} (h : PInv V z up c (2 ^ k) i f m b) (hi : i < k) (hm : m < 2 ^ k) (ha : act up i m = true)
    (val : T) (hv : V val ∧ z val = z b[m]! + c * z b[m ^^^ 2 ^ i]!) :
    PInv V z up c (2 ^ k) i f (m + 1) (set b m val) := by
  obtain ⟨hsz, hb⟩ := h
  have hms : (m : Int).toNat < b.size := by simp [hsz, hm]
  refine ⟨by simp [hsz], fun U hU => ?_⟩
  rw [getElemBang_set _ _ _ _ hms]
  simp only [Int.toNat_natCast]
  by_cases e : U = m
  · subst e
    rw [if_pos rfl, if_pos (by omega)]
    refine ⟨hv.1, ?_⟩
    have h1 := (hb U hU).2
    rw [if_neg (by omega)] at h1
    have hx := xor_pow_lt hU hi
    have h2 := (hb _ hx).2
    have hin : act up i (U ^^^ 2 ^ i) = false := by rw [act_flip, ha]; rfl
    rw [passG_inactive hin] at h2
    rw [hv.2, h1, show (if U ^^^ 2 ^ i < U then G up c (2 ^ k) i f (U ^^^ 2 ^ i) else
      G up c (2 ^ k) i f (U ^^^ 2 ^ i)) = G up c (2 ^ k) i f (U ^^^ 2 ^ i) by split_ifs <;> rfl] at *
    rw [h2]
    unfold passG; rw [ha]; rfl
  · rw [if_neg e]
    have := hb U hU
    rw [if_congr (show U < m + 1 ↔ U < m by omega) rfl rfl]
    exact this

theorem pinv_skip {V : T → Prop} {z : T → R} {up : Bool} {c : R} {N i : Nat} {f : Nat → R} {m : Nat}
    {b : Array T} (h : PInv V z up c N i f m b) (ha : act up i m = false) :
    PInv V z up c N i f (m + 1) b := by
  refine ⟨h.1, fun U hU => ?_⟩
  have := h.2 U hU
  by_cases e : U = m
  · subst e; rw [if_neg (by omega)] at this; rw [if_pos (by omega), passG_inactive ha]; exact this
  · rw [if_congr (show U < m + 1 ↔ U < m by omega) rfl rfl]; exact this

theorem subset_zeta_spec (V : T → Prop) (z : T → R) (hR : Rep V z) (a : Array T) (k : Nat) (hk : k < 30)
    (hn : a.size = 2 ^ k) (hV : ∀ i < a.size, V a[i]!) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.subset_zeta a
    ⦃⇓ r c => ⌜r.size = a.size ∧ (∀ S < a.size, V r[S]! ∧ z r[S]! = subSum k 1 (fun U => z a[U]!) S) ∧
      c ≤ t0 + 2 + a.size + (k + 1) * (a.size + 1)⌝⦄ := by
  have hN : (2 : Nat) ^ k < 2 ^ 30 := Nat.pow_lt_pow_right (by norm_num) hk
  mvcgen [cp.subset_zeta]
  case vc1.inv =>
    exact ⟨fun bw c => ⌜∃ i, i ≤ k ∧ bw.2 = ((2 ^ i : Nat) : Int) ∧
        BInv V z false 1 (2 ^ k) i (fun U => z a[U]!) bw.1 ∧ c = t0 + 1 + 2 ^ k + i * (2 ^ k + 1)⌝,
      fun bw c => ⌜BInv V z false 1 (2 ^ k) k (fun U => z a[U]!) bw.1 ∧ c ≤ t0 + 2 + 2 ^ k + k * (2 ^ k + 1)⌝,
      fun bw => ((2 ^ k : Nat) - bw.2).toNat⟩
  case inv1 =>
    rename_i s0 h0 nI bw b w s hc hcond
    exact ⇓⟨xs, bb⟩ c => ⌜PInv V z false 1 (2 ^ k) w.toNat.log2 (fun U => z a[U]!) xs.prefix.length bb ∧
      c = s + 1 + xs.prefix.length⌝
  case vc8.pre =>
    rename_i s0 h0 nI
    refine ⟨⟨0, by omega, by simp, ⟨hn, fun U hU => ⟨hV U (by omega), (G_zero false 1 (fun U => z a[U]!) hU).symm⟩⟩, by omega⟩, ?_⟩
    simp only [fuel]; omega
  case vc2.step.isTrue =>
    rename_i s0 h0 nI bw b w s hc hcond
    obtain ⟨i, hik, hw, hB, hcost⟩ := hc
    simp only [nI, size, w, hn, Bool.not_eq_true', decide_eq_false_iff_not, not_lt] at hcond hw
    rw [hw] at hcond
    have : k ≤ i := by
      by_contra h; have := Nat.pow_lt_pow_right (show 1 < 2 by norm_num) (show i < k by omega); omega
    have e : i = k := by omega
    subst e
    exact ⟨hB, by omega⟩
  case vc5.step.isFalse.pre =>
    rename_i s0 h0 nI bw b w s hc hcond
    obtain ⟨i, hik, hw, hB, hcost⟩ := hc
    simp only [w, hw, Int.toNat_natCast, Nat.log2_two_pow]
    exact ⟨pinv_zero hB, by simp⟩
  case vc3.step.isTrue =>
    rename_i s0 h0 nI bw b w s hc hcond pref cur suff hr bb s2 hI hact bN
    obtain ⟨i, hik, hw, hB, hcost⟩ := hc
    have hc : cur = pref.length := by simpa using range_cursor hr
    have hl := congrArg List.length hr
    simp only [range_length, nI, size, hn, List.length_append, List.length_cons, sub_zero, Int.toNat_natCast] at hl
    simp only [w, hw, Int.toNat_natCast, Nat.log2_two_pow, nI, size, hn] at hI hact hcond ⊢
    obtain ⟨hP, hc2⟩ := hI
    have hik' : i < k := by
      by_contra h; have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show k ≤ i by omega)
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_lt, not_le] at hcond; omega
    rw [hc, land_cpp] at hact
    have ha : act false i pref.length = true := by
      rw [land_pow] at hact; simp only [act]
      cases hb : pref.length.testBit i <;> simp_all
    simp only [bN, w, hw, hc, get_eq, lxor_cpp, Int.toNat_natCast, List.length_append, List.length_singleton]
    have hm : pref.length < 2 ^ k := by omega
    refine ⟨pinv_act hP hik' hm ha _ ?_, by omega⟩
    have h1 := (hP.2 _ hm).1
    have h2 := (hP.2 _ (xor_pow_lt hm hik')).1
    have := hR.add _ _ h1 h2
    exact ⟨this.1, by rw [this.2, one_mul]⟩
  case vc4.step.isFalse =>
    rename_i s0 h0 nI bw b w s hc hcond pref cur suff hr bb s2 hI hact
    obtain ⟨i, hik, hw, hB, hcost⟩ := hc
    have hc : cur = pref.length := by simpa using range_cursor hr
    simp only [w, hw, Int.toNat_natCast, Nat.log2_two_pow, nI, size, hn] at hI hact ⊢
    obtain ⟨hP, hc2⟩ := hI
    rw [hc, land_cpp] at hact
    have ha : act false i pref.length = false := by
      rw [land_pow] at hact; simp only [act]
      cases hb : pref.length.testBit i <;> simp_all
    simp only [List.length_append, List.length_singleton]
    exact ⟨pinv_skip hP ha, by omega⟩
  case vc6.step.isFalse.post.success =>
    rename_i s0 h0 nI bw b w s hc hcond r wN s2 hI
    obtain ⟨i, hik, hw, hB, hcost⟩ := hc
    simp only [w, wN, hw, Int.toNat_natCast, Nat.log2_two_pow, nI, size, hn, range_length, sub_zero] at hI hcond ⊢
    obtain ⟨hP, hc2⟩ := hI
    have hik' : i < k := by
      by_contra h; have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show k ≤ i by omega)
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_lt, not_le] at hcond; omega
    have hpow : (2 : Nat) ^ (i + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hik'
    refine ⟨⟨i + 1, hik', by push_cast [pow_succ]; ring, pinv_full hP, by rw [hc2, hcost]; ring⟩, ?_⟩
    simp only [pow_succ] at hpow
    have := Nat.two_pow_pos i
    omega
  case vc9.post.success =>
    rename_i s0 h0 nI rF bF s hF
    obtain ⟨hB, hcost⟩ := hF
    refine ⟨by rw [hB.1, hn], fun S hS => ?_, by rw [hn]; nlinarith⟩
    rw [hn] at hS
    obtain ⟨h1, h2⟩ := hB.2 S hS
    exact ⟨h1, by rw [h2, G_sub _ _ hS]⟩
  all_goals first | exact ExceptConds.entails_false | simp

theorem subset_mobius_spec (V : T → Prop) (z : T → R) (hR : Rep V z) (a : Array T) (k : Nat) (hk : k < 30)
    (hn : a.size = 2 ^ k) (hV : ∀ i < a.size, V a[i]!) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.subset_mobius a
    ⦃⇓ r c => ⌜r.size = a.size ∧ (∀ S < a.size, V r[S]! ∧ z r[S]! = subSum k (-1) (fun U => z a[U]!) S) ∧
      c ≤ t0 + 2 + a.size + (k + 1) * (a.size + 1)⌝⦄ := by
  have hN : (2 : Nat) ^ k < 2 ^ 30 := Nat.pow_lt_pow_right (by norm_num) hk
  mvcgen [cp.subset_mobius]
  case vc1.inv =>
    exact ⟨fun bw c => ⌜∃ i, i ≤ k ∧ bw.2 = ((2 ^ i : Nat) : Int) ∧
        BInv V z false (-1) (2 ^ k) i (fun U => z a[U]!) bw.1 ∧ c = t0 + 1 + 2 ^ k + i * (2 ^ k + 1)⌝,
      fun bw c => ⌜BInv V z false (-1) (2 ^ k) k (fun U => z a[U]!) bw.1 ∧ c ≤ t0 + 2 + 2 ^ k + k * (2 ^ k + 1)⌝,
      fun bw => ((2 ^ k : Nat) - bw.2).toNat⟩
  case inv1 =>
    rename_i s0 h0 nI bw b w s hc hcond
    exact ⇓⟨xs, bb⟩ c => ⌜PInv V z false (-1) (2 ^ k) w.toNat.log2 (fun U => z a[U]!) xs.prefix.length bb ∧
      c = s + 1 + xs.prefix.length⌝
  case vc8.pre =>
    rename_i s0 h0 nI
    refine ⟨⟨0, by omega, by simp, ⟨hn, fun U hU => ⟨hV U (by omega), (G_zero false (-1) (fun U => z a[U]!) hU).symm⟩⟩, by omega⟩, ?_⟩
    simp only [fuel]; omega
  case vc2.step.isTrue =>
    rename_i s0 h0 nI bw b w s hc hcond
    obtain ⟨i, hik, hw, hB, hcost⟩ := hc
    simp only [nI, size, w, hn, Bool.not_eq_true', decide_eq_false_iff_not, not_lt] at hcond hw
    rw [hw] at hcond
    have : k ≤ i := by
      by_contra h; have := Nat.pow_lt_pow_right (show 1 < 2 by norm_num) (show i < k by omega); omega
    have e : i = k := by omega
    subst e
    exact ⟨hB, by omega⟩
  case vc5.step.isFalse.pre =>
    rename_i s0 h0 nI bw b w s hc hcond
    obtain ⟨i, hik, hw, hB, hcost⟩ := hc
    simp only [w, hw, Int.toNat_natCast, Nat.log2_two_pow]
    exact ⟨pinv_zero hB, by simp⟩
  case vc3.step.isTrue =>
    rename_i s0 h0 nI bw b w s hc hcond pref cur suff hr bb s2 hI hact bN
    obtain ⟨i, hik, hw, hB, hcost⟩ := hc
    have hc : cur = pref.length := by simpa using range_cursor hr
    have hl := congrArg List.length hr
    simp only [range_length, nI, size, hn, List.length_append, List.length_cons, sub_zero, Int.toNat_natCast] at hl
    simp only [w, hw, Int.toNat_natCast, Nat.log2_two_pow, nI, size, hn] at hI hact hcond ⊢
    obtain ⟨hP, hc2⟩ := hI
    have hik' : i < k := by
      by_contra h; have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show k ≤ i by omega)
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_lt, not_le] at hcond; omega
    rw [hc, land_cpp] at hact
    have ha : act false i pref.length = true := by
      rw [land_pow] at hact; simp only [act]
      cases hb : pref.length.testBit i <;> simp_all
    simp only [bN, w, hw, hc, get_eq, lxor_cpp, Int.toNat_natCast, List.length_append, List.length_singleton]
    have hm : pref.length < 2 ^ k := by omega
    refine ⟨pinv_act hP hik' hm ha _ ?_, by omega⟩
    have h1 := (hP.2 _ hm).1
    have h2 := (hP.2 _ (xor_pow_lt hm hik')).1
    have := hR.sub _ _ h1 h2
    exact ⟨this.1, by rw [this.2]; ring⟩
  case vc4.step.isFalse =>
    rename_i s0 h0 nI bw b w s hc hcond pref cur suff hr bb s2 hI hact
    obtain ⟨i, hik, hw, hB, hcost⟩ := hc
    have hc : cur = pref.length := by simpa using range_cursor hr
    simp only [w, hw, Int.toNat_natCast, Nat.log2_two_pow, nI, size, hn] at hI hact ⊢
    obtain ⟨hP, hc2⟩ := hI
    rw [hc, land_cpp] at hact
    have ha : act false i pref.length = false := by
      rw [land_pow] at hact; simp only [act]
      cases hb : pref.length.testBit i <;> simp_all
    simp only [List.length_append, List.length_singleton]
    exact ⟨pinv_skip hP ha, by omega⟩
  case vc6.step.isFalse.post.success =>
    rename_i s0 h0 nI bw b w s hc hcond r wN s2 hI
    obtain ⟨i, hik, hw, hB, hcost⟩ := hc
    simp only [w, wN, hw, Int.toNat_natCast, Nat.log2_two_pow, nI, size, hn, range_length, sub_zero] at hI hcond ⊢
    obtain ⟨hP, hc2⟩ := hI
    have hik' : i < k := by
      by_contra h; have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show k ≤ i by omega)
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_lt, not_le] at hcond; omega
    have hpow : (2 : Nat) ^ (i + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hik'
    refine ⟨⟨i + 1, hik', by push_cast [pow_succ]; ring, pinv_full hP, by rw [hc2, hcost]; ring⟩, ?_⟩
    simp only [pow_succ] at hpow
    have := Nat.two_pow_pos i
    omega
  case vc9.post.success =>
    rename_i s0 h0 nI rF bF s hF
    obtain ⟨hB, hcost⟩ := hF
    refine ⟨by rw [hB.1, hn], fun S hS => ?_, by rw [hn]; nlinarith⟩
    rw [hn] at hS
    obtain ⟨h1, h2⟩ := hB.2 S hS
    exact ⟨h1, by rw [h2, G_sub _ _ hS]⟩
  all_goals first | exact ExceptConds.entails_false | simp

theorem superset_zeta_spec (V : T → Prop) (z : T → R) (hR : Rep V z) (a : Array T) (k : Nat) (hk : k < 30)
    (hn : a.size = 2 ^ k) (hV : ∀ i < a.size, V a[i]!) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.superset_zeta a
    ⦃⇓ r c => ⌜r.size = a.size ∧ (∀ S < a.size, V r[S]! ∧ z r[S]! = supSum k 1 (fun U => z a[U]!) S) ∧
      c ≤ t0 + 2 + a.size + (k + 1) * (a.size + 1)⌝⦄ := by
  have hN : (2 : Nat) ^ k < 2 ^ 30 := Nat.pow_lt_pow_right (by norm_num) hk
  mvcgen [cp.superset_zeta]
  case vc1.inv =>
    exact ⟨fun bw c => ⌜∃ i, i ≤ k ∧ bw.2 = ((2 ^ i : Nat) : Int) ∧
        BInv V z true 1 (2 ^ k) i (fun U => z a[U]!) bw.1 ∧ c = t0 + 1 + 2 ^ k + i * (2 ^ k + 1)⌝,
      fun bw c => ⌜BInv V z true 1 (2 ^ k) k (fun U => z a[U]!) bw.1 ∧ c ≤ t0 + 2 + 2 ^ k + k * (2 ^ k + 1)⌝,
      fun bw => ((2 ^ k : Nat) - bw.2).toNat⟩
  case inv1 =>
    rename_i s0 h0 nI bw b w s hc hcond
    exact ⇓⟨xs, bb⟩ c => ⌜PInv V z true 1 (2 ^ k) w.toNat.log2 (fun U => z a[U]!) xs.prefix.length bb ∧
      c = s + 1 + xs.prefix.length⌝
  case vc8.pre =>
    rename_i s0 h0 nI
    refine ⟨⟨0, by omega, by simp, ⟨hn, fun U hU => ⟨hV U (by omega), (G_zero true 1 (fun U => z a[U]!) hU).symm⟩⟩, by omega⟩, ?_⟩
    simp only [fuel]; omega
  case vc2.step.isTrue =>
    rename_i s0 h0 nI bw b w s hc hcond
    obtain ⟨i, hik, hw, hB, hcost⟩ := hc
    simp only [nI, size, w, hn, Bool.not_eq_true', decide_eq_false_iff_not, not_lt] at hcond hw
    rw [hw] at hcond
    have : k ≤ i := by
      by_contra h; have := Nat.pow_lt_pow_right (show 1 < 2 by norm_num) (show i < k by omega); omega
    have e : i = k := by omega
    subst e
    exact ⟨hB, by omega⟩
  case vc5.step.isFalse.pre =>
    rename_i s0 h0 nI bw b w s hc hcond
    obtain ⟨i, hik, hw, hB, hcost⟩ := hc
    simp only [w, hw, Int.toNat_natCast, Nat.log2_two_pow]
    exact ⟨pinv_zero hB, by simp⟩
  case vc3.step.isTrue =>
    rename_i s0 h0 nI bw b w s hc hcond pref cur suff hr bb s2 hI hact bN
    obtain ⟨i, hik, hw, hB, hcost⟩ := hc
    have hc : cur = pref.length := by simpa using range_cursor hr
    have hl := congrArg List.length hr
    simp only [range_length, nI, size, hn, List.length_append, List.length_cons, sub_zero, Int.toNat_natCast] at hl
    simp only [w, hw, Int.toNat_natCast, Nat.log2_two_pow, nI, size, hn] at hI hact hcond ⊢
    obtain ⟨hP, hc2⟩ := hI
    have hik' : i < k := by
      by_contra h; have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show k ≤ i by omega)
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_lt, not_le] at hcond; omega
    rw [hc, land_cpp] at hact
    have ha : act true i pref.length = true := by
      rw [land_pow] at hact; simp only [act]
      cases hb : pref.length.testBit i <;> simp_all
    simp only [bN, w, hw, hc, get_eq, lxor_cpp, Int.toNat_natCast, List.length_append, List.length_singleton]
    have hm : pref.length < 2 ^ k := by omega
    refine ⟨pinv_act hP hik' hm ha _ ?_, by omega⟩
    have h1 := (hP.2 _ hm).1
    have h2 := (hP.2 _ (xor_pow_lt hm hik')).1
    have := hR.add _ _ h1 h2
    exact ⟨this.1, by rw [this.2, one_mul]⟩
  case vc4.step.isFalse =>
    rename_i s0 h0 nI bw b w s hc hcond pref cur suff hr bb s2 hI hact
    obtain ⟨i, hik, hw, hB, hcost⟩ := hc
    have hc : cur = pref.length := by simpa using range_cursor hr
    simp only [w, hw, Int.toNat_natCast, Nat.log2_two_pow, nI, size, hn] at hI hact ⊢
    obtain ⟨hP, hc2⟩ := hI
    rw [hc, land_cpp] at hact
    have ha : act true i pref.length = false := by
      rw [land_pow] at hact; simp only [act]
      cases hb : pref.length.testBit i <;> simp_all
    simp only [List.length_append, List.length_singleton]
    exact ⟨pinv_skip hP ha, by omega⟩
  case vc6.step.isFalse.post.success =>
    rename_i s0 h0 nI bw b w s hc hcond r wN s2 hI
    obtain ⟨i, hik, hw, hB, hcost⟩ := hc
    simp only [w, wN, hw, Int.toNat_natCast, Nat.log2_two_pow, nI, size, hn, range_length, sub_zero] at hI hcond ⊢
    obtain ⟨hP, hc2⟩ := hI
    have hik' : i < k := by
      by_contra h; have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show k ≤ i by omega)
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_lt, not_le] at hcond; omega
    have hpow : (2 : Nat) ^ (i + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hik'
    refine ⟨⟨i + 1, hik', by push_cast [pow_succ]; ring, pinv_full hP, by rw [hc2, hcost]; ring⟩, ?_⟩
    simp only [pow_succ] at hpow
    have := Nat.two_pow_pos i
    omega
  case vc9.post.success =>
    rename_i s0 h0 nI rF bF s hF
    obtain ⟨hB, hcost⟩ := hF
    refine ⟨by rw [hB.1, hn], fun S hS => ?_, by rw [hn]; nlinarith⟩
    rw [hn] at hS
    obtain ⟨h1, h2⟩ := hB.2 S hS
    exact ⟨h1, by rw [h2, G_sup _ _ hS]⟩
  all_goals first | exact ExceptConds.entails_false | simp

theorem superset_mobius_spec (V : T → Prop) (z : T → R) (hR : Rep V z) (a : Array T) (k : Nat) (hk : k < 30)
    (hn : a.size = 2 ^ k) (hV : ∀ i < a.size, V a[i]!) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.superset_mobius a
    ⦃⇓ r c => ⌜r.size = a.size ∧ (∀ S < a.size, V r[S]! ∧ z r[S]! = supSum k (-1) (fun U => z a[U]!) S) ∧
      c ≤ t0 + 2 + a.size + (k + 1) * (a.size + 1)⌝⦄ := by
  have hN : (2 : Nat) ^ k < 2 ^ 30 := Nat.pow_lt_pow_right (by norm_num) hk
  mvcgen [cp.superset_mobius]
  case vc1.inv =>
    exact ⟨fun bw c => ⌜∃ i, i ≤ k ∧ bw.2 = ((2 ^ i : Nat) : Int) ∧
        BInv V z true (-1) (2 ^ k) i (fun U => z a[U]!) bw.1 ∧ c = t0 + 1 + 2 ^ k + i * (2 ^ k + 1)⌝,
      fun bw c => ⌜BInv V z true (-1) (2 ^ k) k (fun U => z a[U]!) bw.1 ∧ c ≤ t0 + 2 + 2 ^ k + k * (2 ^ k + 1)⌝,
      fun bw => ((2 ^ k : Nat) - bw.2).toNat⟩
  case inv1 =>
    rename_i s0 h0 nI bw b w s hc hcond
    exact ⇓⟨xs, bb⟩ c => ⌜PInv V z true (-1) (2 ^ k) w.toNat.log2 (fun U => z a[U]!) xs.prefix.length bb ∧
      c = s + 1 + xs.prefix.length⌝
  case vc8.pre =>
    rename_i s0 h0 nI
    refine ⟨⟨0, by omega, by simp, ⟨hn, fun U hU => ⟨hV U (by omega), (G_zero true (-1) (fun U => z a[U]!) hU).symm⟩⟩, by omega⟩, ?_⟩
    simp only [fuel]; omega
  case vc2.step.isTrue =>
    rename_i s0 h0 nI bw b w s hc hcond
    obtain ⟨i, hik, hw, hB, hcost⟩ := hc
    simp only [nI, size, w, hn, Bool.not_eq_true', decide_eq_false_iff_not, not_lt] at hcond hw
    rw [hw] at hcond
    have : k ≤ i := by
      by_contra h; have := Nat.pow_lt_pow_right (show 1 < 2 by norm_num) (show i < k by omega); omega
    have e : i = k := by omega
    subst e
    exact ⟨hB, by omega⟩
  case vc5.step.isFalse.pre =>
    rename_i s0 h0 nI bw b w s hc hcond
    obtain ⟨i, hik, hw, hB, hcost⟩ := hc
    simp only [w, hw, Int.toNat_natCast, Nat.log2_two_pow]
    exact ⟨pinv_zero hB, by simp⟩
  case vc3.step.isTrue =>
    rename_i s0 h0 nI bw b w s hc hcond pref cur suff hr bb s2 hI hact bN
    obtain ⟨i, hik, hw, hB, hcost⟩ := hc
    have hc : cur = pref.length := by simpa using range_cursor hr
    have hl := congrArg List.length hr
    simp only [range_length, nI, size, hn, List.length_append, List.length_cons, sub_zero, Int.toNat_natCast] at hl
    simp only [w, hw, Int.toNat_natCast, Nat.log2_two_pow, nI, size, hn] at hI hact hcond ⊢
    obtain ⟨hP, hc2⟩ := hI
    have hik' : i < k := by
      by_contra h; have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show k ≤ i by omega)
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_lt, not_le] at hcond; omega
    rw [hc, land_cpp] at hact
    have ha : act true i pref.length = true := by
      rw [land_pow] at hact; simp only [act]
      cases hb : pref.length.testBit i <;> simp_all
    simp only [bN, w, hw, hc, get_eq, lxor_cpp, Int.toNat_natCast, List.length_append, List.length_singleton]
    have hm : pref.length < 2 ^ k := by omega
    refine ⟨pinv_act hP hik' hm ha _ ?_, by omega⟩
    have h1 := (hP.2 _ hm).1
    have h2 := (hP.2 _ (xor_pow_lt hm hik')).1
    have := hR.sub _ _ h1 h2
    exact ⟨this.1, by rw [this.2]; ring⟩
  case vc4.step.isFalse =>
    rename_i s0 h0 nI bw b w s hc hcond pref cur suff hr bb s2 hI hact
    obtain ⟨i, hik, hw, hB, hcost⟩ := hc
    have hc : cur = pref.length := by simpa using range_cursor hr
    simp only [w, hw, Int.toNat_natCast, Nat.log2_two_pow, nI, size, hn] at hI hact ⊢
    obtain ⟨hP, hc2⟩ := hI
    rw [hc, land_cpp] at hact
    have ha : act true i pref.length = false := by
      rw [land_pow] at hact; simp only [act]
      cases hb : pref.length.testBit i <;> simp_all
    simp only [List.length_append, List.length_singleton]
    exact ⟨pinv_skip hP ha, by omega⟩
  case vc6.step.isFalse.post.success =>
    rename_i s0 h0 nI bw b w s hc hcond r wN s2 hI
    obtain ⟨i, hik, hw, hB, hcost⟩ := hc
    simp only [w, wN, hw, Int.toNat_natCast, Nat.log2_two_pow, nI, size, hn, range_length, sub_zero] at hI hcond ⊢
    obtain ⟨hP, hc2⟩ := hI
    have hik' : i < k := by
      by_contra h; have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show k ≤ i by omega)
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_lt, not_le] at hcond; omega
    have hpow : (2 : Nat) ^ (i + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hik'
    refine ⟨⟨i + 1, hik', by push_cast [pow_succ]; ring, pinv_full hP, by rw [hc2, hcost]; ring⟩, ?_⟩
    simp only [pow_succ] at hpow
    have := Nat.two_pow_pos i
    omega
  case vc9.post.success =>
    rename_i s0 h0 nI rF bF s hF
    obtain ⟨hB, hcost⟩ := hF
    refine ⟨by rw [hB.1, hn], fun S hS => ?_, by rw [hn]; nlinarith⟩
    rw [hn] at hS
    obtain ⟨h1, h2⟩ := hB.2 S hS
    exact ⟨h1, by rw [h2, G_sup _ _ hS]⟩
  all_goals first | exact ExceptConds.entails_false | simp

/-- Bit `i` of `U` cleared. -/
def base (i U : Nat) : Nat := if U.testBit i then U ^^^ 2 ^ i else U

/-- After the Walsh–Hadamard passes for bits below `i`. -/
def WB (V : T → Prop) (z : T → R) (N i : Nat) (f : Nat → R) (b : Array T) : Prop :=
  b.size = N ∧ ∀ U < N, V b[U]! ∧ z b[U]! = H N i f U

/-- During the Walsh–Hadamard pass for bit `i`, after the pairs with base below `m`. -/
def WP (V : T → Prop) (z : T → R) (N i : Nat) (f : Nat → R) (m : Nat) (b : Array T) : Prop :=
  b.size = N ∧ ∀ U < N, V b[U]! ∧ z b[U]! = if base i U < m then passW i (H N i f) U else H N i f U

theorem base_le (i U : Nat) : base i U ≤ U := by
  unfold base; split_ifs with h
  · exact (Nat.lt_of_testBit i (by simp [testBit_xor_pow, h]) h
      (fun j hj => by simp [testBit_xor_pow, show i ≠ j by omega])).le
  · exact le_refl _

theorem wp_zero {V : T → Prop} {z : T → R} {N i : Nat} {f : Nat → R} {b : Array T}
    (h : WB V z N i f b) : WP V z N i f 0 b :=
  ⟨h.1, fun U hU => by simpa using h.2 U hU⟩

theorem wp_full {V : T → Prop} {z : T → R} {N i : Nat} {f : Nat → R} {b : Array T}
    (h : WP V z N i f N b) : WB V z N (i + 1) f b :=
  ⟨h.1, fun U hU => by
    have := h.2 U hU; rw [if_pos (lt_of_le_of_lt (base_le i U) hU)] at this; rw [H_step]; exact this⟩


theorem base_of_false {i U : Nat} (h : U.testBit i = false) : base i U = U := by unfold base; rw [h]; rfl

theorem base_xor_of_false {i U : Nat} (h : U.testBit i = false) : base i (U ^^^ 2 ^ i) = U := by
  unfold base
  rw [if_pos (by simp [testBit_xor_pow, h]), xor_pow_xor_pow]

theorem base_ne_of_true {i U m : Nat} (h : m.testBit i = true) : base i U ≠ m := by
  unfold base
  intro e
  split_ifs at e with h1
  · subst e; simp [testBit_xor_pow, h1] at h
  · subst e; simp_all

/-- The pass skips `m` when its bit `i` is set. -/
theorem wp_skip {V : T → Prop} {z : T → R} {N i : Nat} {f : Nat → R} {m : Nat} {b : Array T}
    (h : WP V z N i f m b) (ha : m.testBit i = true) : WP V z N i f (m + 1) b :=
  ⟨h.1, fun U hU => by
    rw [if_congr (show base i U < m + 1 ↔ base i U < m by have := base_ne_of_true (U := U) ha; omega) rfl rfl]
    exact h.2 U hU⟩

/-- The pass updates the pair `m`, `m ^^^ 2 ^ i` when bit `i` of `m` is clear. -/
theorem wp_pair {V : T → Prop} {z : T → R} {k i : Nat} {f : Nat → R} {m : Nat} {b : Array T}
    (hR : Rep V z) (h : WP V z (2 ^ k) i f m b) (hi : i < k) (hm : m < 2 ^ k) (ha : m.testBit i = false) :
    WP V z (2 ^ k) i f (m + 1)
      (set (set b m (b[m]! + b[m ^^^ 2 ^ i]!)) ((m ^^^ 2 ^ i : Nat) : Int) (b[m]! - b[m ^^^ 2 ^ i]!)) := by
  obtain ⟨hsz, hb⟩ := h
  have hx := xor_pow_lt hm hi
  have hne : m ^^^ 2 ^ i ≠ m := by
    intro e; have := congrArg (fun x => x.testBit i) e; simp [testBit_xor_pow, ha] at this
  have hm1 := hb m hm
  have hx1 := hb _ hx
  rw [base_of_false ha, if_neg (lt_irrefl _)] at hm1
  rw [base_xor_of_false ha, if_neg (lt_irrefl _)] at hx1
  have hadd := hR.add _ _ hm1.1 hx1.1
  have hsub := hR.sub _ _ hm1.1 hx1.1
  refine ⟨by simp [hsz], fun U hU => ?_⟩
  rw [getElemBang_set _ _ _ _ (by simp [hsz, hx]), getElemBang_set _ _ _ _ (by simp [hsz, hm])]
  simp only [Int.toNat_natCast]
  by_cases e1 : U = m ^^^ 2 ^ i
  · subst e1
    rw [if_pos rfl, base_xor_of_false ha, if_pos (by omega)]
    refine ⟨hsub.1, ?_⟩
    rw [hsub.2, hm1.2, hx1.2]
    unfold passW
    rw [if_pos (by simp [testBit_xor_pow, ha]), xor_pow_xor_pow]
  · rw [if_neg e1]
    by_cases e2 : U = m
    · subst e2
      rw [if_pos rfl, base_of_false ha, if_pos (by omega)]
      refine ⟨hadd.1, ?_⟩
      rw [hadd.2, hm1.2, hx1.2]
      unfold passW
      rw [ha]; rfl
    · rw [if_neg e2]
      have hbU : base i U ≠ m := by
        intro e
        unfold base at e
        split_ifs at e with h1
        · exact e1 (by rw [← e, xor_pow_xor_pow])
        · exact e2 e
      rw [if_congr (show base i U < m + 1 ↔ base i U < m by omega) rfl rfl]
      exact hb U hU

theorem walsh_hadamard_spec (V : T → Prop) (z : T → R) (hR : Rep V z) (a : Array T) (k : Nat) (hk : k < 30)
    (hn : a.size = 2 ^ k) (hV : ∀ i < a.size, V a[i]!) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.walsh_hadamard a
    ⦃⇓ r c => ⌜r.size = a.size ∧ (∀ S < a.size, V r[S]! ∧ z r[S]! = wht k (fun U => z a[U]!) S) ∧
      c ≤ t0 + 2 + a.size + (k + 1) * (a.size + 1)⌝⦄ := by
  have hN : (2 : Nat) ^ k < 2 ^ 30 := Nat.pow_lt_pow_right (by norm_num) hk
  mvcgen [cp.walsh_hadamard]
  case vc1.inv =>
    exact ⟨fun bw c => ⌜∃ i, i ≤ k ∧ bw.2 = ((2 ^ i : Nat) : Int) ∧
        WB V z (2 ^ k) i (fun U => z a[U]!) bw.1 ∧ c = t0 + 1 + 2 ^ k + i * (2 ^ k + 1)⌝,
      fun bw c => ⌜WB V z (2 ^ k) k (fun U => z a[U]!) bw.1 ∧ c ≤ t0 + 2 + 2 ^ k + k * (2 ^ k + 1)⌝,
      fun bw => ((2 ^ k : Nat) - bw.2).toNat⟩
  case inv1 =>
    rename_i s0 h0 nI bw b w s hc hcond
    exact ⇓⟨xs, bb⟩ c => ⌜WP V z (2 ^ k) w.toNat.log2 (fun U => z a[U]!) xs.prefix.length bb ∧
      c = s + 1 + xs.prefix.length⌝
  case vc8.pre =>
    rename_i s0 h0 nI
    refine ⟨⟨0, by omega, by simp, ⟨hn, fun U hU => ⟨hV U (by omega), (H_zero (fun U => z a[U]!) hU).symm⟩⟩, by omega⟩, ?_⟩
    simp only [fuel]; omega
  case vc2.step.isTrue =>
    rename_i s0 h0 nI bw b w s hc hcond
    obtain ⟨i, hik, hw, hB, hcost⟩ := hc
    simp only [nI, size, w, hn, Bool.not_eq_true', decide_eq_false_iff_not, not_lt] at hcond hw
    rw [hw] at hcond
    have : k ≤ i := by
      by_contra h; have := Nat.pow_lt_pow_right (show 1 < 2 by norm_num) (show i < k by omega); omega
    have e : i = k := by omega
    subst e
    exact ⟨hB, by omega⟩
  case vc5.step.isFalse.pre =>
    rename_i s0 h0 nI bw b w s hc hcond
    obtain ⟨i, hik, hw, hB, hcost⟩ := hc
    simp only [w, hw, Int.toNat_natCast, Nat.log2_two_pow]
    exact ⟨wp_zero hB, by simp⟩
  case vc3.step.isTrue =>
    rename_i s0 h0 nI bw b w s hc hcond pref cur suff hr bb s2 hI hact u v b1 b2
    obtain ⟨i, hik, hw, hB, hcost⟩ := hc
    have hc : cur = pref.length := by simpa using range_cursor hr
    have hl := congrArg List.length hr
    simp only [range_length, nI, size, hn, List.length_append, List.length_cons, sub_zero, Int.toNat_natCast] at hl
    simp only [w, hw, Int.toNat_natCast, Nat.log2_two_pow, nI, size, hn] at hI hact hcond ⊢
    obtain ⟨hP, hc2⟩ := hI
    have hik' : i < k := by
      by_contra h; have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show k ≤ i by omega)
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_lt, not_le] at hcond; omega
    rw [hc, land_cpp] at hact
    have ha : pref.length.testBit i = false := by
      rw [land_pow] at hact
      cases hb : pref.length.testBit i <;> simp_all
    simp only [b2, b1, u, v, w, hw, hc, get_eq, lxor_cpp, Int.toNat_natCast, List.length_append,
      List.length_singleton]
    have hm : pref.length < 2 ^ k := by omega
    exact ⟨wp_pair hR hP hik' hm ha, by omega⟩
  case vc4.step.isFalse =>
    rename_i s0 h0 nI bw b w s hc hcond pref cur suff hr bb s2 hI hact
    obtain ⟨i, hik, hw, hB, hcost⟩ := hc
    have hc : cur = pref.length := by simpa using range_cursor hr
    simp only [w, hw, Int.toNat_natCast, Nat.log2_two_pow, nI, size, hn] at hI hact ⊢
    obtain ⟨hP, hc2⟩ := hI
    rw [hc, land_cpp] at hact
    have ha : pref.length.testBit i = true := by
      rw [land_pow] at hact
      cases hb : pref.length.testBit i <;> simp_all
    simp only [List.length_append, List.length_singleton]
    exact ⟨wp_skip hP ha, by omega⟩
  case vc6.step.isFalse.post.success =>
    rename_i s0 h0 nI bw b w s hc hcond r wN s2 hI
    obtain ⟨i, hik, hw, hB, hcost⟩ := hc
    simp only [w, wN, hw, Int.toNat_natCast, Nat.log2_two_pow, nI, size, hn, range_length, sub_zero] at hI hcond ⊢
    obtain ⟨hP, hc2⟩ := hI
    have hik' : i < k := by
      by_contra h; have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show k ≤ i by omega)
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_lt, not_le] at hcond; omega
    have hpow : (2 : Nat) ^ (i + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hik'
    refine ⟨⟨i + 1, hik', by push_cast [pow_succ]; ring, wp_full hP, by rw [hc2, hcost]; ring⟩, ?_⟩
    simp only [pow_succ] at hpow
    have := Nat.two_pow_pos i
    omega
  case vc9.post.success =>
    rename_i s0 h0 nI rF bF s hF
    obtain ⟨hB, hcost⟩ := hF
    refine ⟨by rw [hB.1, hn], fun S hS => ?_, by rw [hn]; nlinarith⟩
    rw [hn] at hS
    obtain ⟨h1, h2⟩ := hB.2 S hS
    exact ⟨h1, by rw [h2, H_wht _ hS]⟩
  all_goals first | exact ExceptConds.entails_false | simp



theorem or_convolution_spec (V : T → Prop) (z : T → R) (hR : Rep V z) (a b : Array T) (k : Nat) (hk : k < 30)
    (ha : a.size = 2 ^ k) (hb : b.size = 2 ^ k) (hVa : ∀ i < a.size, V a[i]!) (hVb : ∀ i < b.size, V b[i]!)
    (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.or_convolution a b
    ⦃⇓ r c => ⌜r.size = a.size ∧ (∀ S < a.size, V r[S]! ∧
      z r[S]! = conv (2 ^ k) (· ||| ·) (fun U => z a[U]!) (fun U => z b[U]!) S) ∧
      c ≤ t0 + 7 + 4 * (k + 2) * (a.size + 1)⌝⦄ := by
  have hza := subset_zeta_spec V z hR a k hk ha hVa
  have hzb := subset_zeta_spec V z hR b k hk hb hVb
  have hm := fun x => subset_mobius_spec V z hR x k hk
  have hN : (2 : Nat) ^ k < 2 ^ 30 := Nat.pow_lt_pow_right (by norm_num) hk
  mvcgen [cp.or_convolution, hza, hzb, hm]
  case inv1 =>
    rename_i s0 h0 nI ra ca hA rb cb hB
    exact ⇓⟨xs, fa⟩ c => ⌜fa.size = 2 ^ k ∧ (∀ U < 2 ^ k, V fa[U]! ∧ z fa[U]! =
      if U < xs.prefix.length then subSum k 1 (fun U => z a[U]!) U * subSum k 1 (fun U => z b[U]!) U
      else subSum k 1 (fun U => z a[U]!) U) ∧ c = cb + xs.prefix.length⌝
  case vc2.post.success.post.success.pre =>
    rename_i s0 h0 nI ra ca hA rb cb hB
    obtain ⟨hs, hv, -⟩ := hA
    exact ⟨by rw [hs, ha], fun U hU => by
      rw [if_neg (by simp)]; exact hv U (by omega), by simp⟩
  case vc1.step =>
    rename_i s0 h0 nI ra ca hA rb cb hB pref cur suff hr fb s hI faN
    have hc : cur = pref.length := by simpa using range_cursor hr
    have hl := congrArg List.length hr
    simp only [range_length, nI, size, ha, List.length_append, List.length_cons, sub_zero, Int.toNat_natCast] at hl
    obtain ⟨hs, hv, hcost⟩ := hI
    simp only at hv hcost
    obtain ⟨hbs, hbv, -⟩ := hB
    simp only [faN, hc, get_eq, Int.toNat_natCast, List.length_append, List.length_singleton]
    refine ⟨by simp [hs], fun U hU => ?_, by omega⟩
    rw [getElemBang_set _ _ _ _ (by simp [hs]; omega)]
    simp only [Int.toNat_natCast]
    by_cases e : U = pref.length
    · subst e
      rw [if_pos rfl, if_pos (by omega)]
      have h1 := hv _ hU
      rw [if_neg (lt_irrefl _)] at h1
      have h2 := hbv pref.length (by rw [hb]; omega)
      exact ⟨(hR.mul _ _).1, by rw [(hR.mul _ _).2, h1.2, h2.2]⟩
    · rw [if_neg e, if_congr (show U < pref.length + 1 ↔ U < pref.length by omega) rfl rfl]
      exact hv U hU
  case vc4 =>
    rename_i s0 h0 nI ra ca hA rb cb hB r
    intro s hI; exact hI.1
  case vc5 =>
    rename_i s0 h0 nI ra ca hA rb cb hB r
    intro s hI i hi
    exact (hI.2.1 i (by rw [← hI.1]; exact hi)).1
  case vc3.post.success.post.success.post.success.post.success =>
    rename_i s0 h0 nI ra ca hA rb cb hB rF cF hF rM cM
    intro hs hv hcost
    obtain ⟨hFs, hFv, hFc⟩ := hF
    simp only [range_length, nI, size, ha, sub_zero, Int.toNat_natCast, lt_self_iff_false] at hFv hFc
    have hp : ∀ U < 2 ^ k, z rF[U]! = subSum k 1 (conv (2 ^ k) (· ||| ·) (fun U => z a[U]!) (fun U => z b[U]!)) U :=
      fun U hU => by
        have h := (hFv U hU).2
        simp only [hU, if_true] at h
        rw [subSum_conv]; exact h
    refine ⟨by rw [hs, hFs, ha], fun S hS => ?_, ?_⟩
    · rw [ha] at hS
      have := hv S (by rw [hFs]; exact hS)
      exact ⟨this.1, by rw [this.2]; exact subSum_inv hp hS⟩
    · obtain ⟨-, -, hca⟩ := hA
      obtain ⟨-, -, hcb⟩ := hB
      rw [hFs] at hcost; rw [ha] at hca ⊢; rw [hb] at hcb
      nlinarith
  all_goals first | exact ExceptConds.entails_false | simp

theorem and_convolution_spec (V : T → Prop) (z : T → R) (hR : Rep V z) (a b : Array T) (k : Nat) (hk : k < 30)
    (ha : a.size = 2 ^ k) (hb : b.size = 2 ^ k) (hVa : ∀ i < a.size, V a[i]!) (hVb : ∀ i < b.size, V b[i]!)
    (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.and_convolution a b
    ⦃⇓ r c => ⌜r.size = a.size ∧ (∀ S < a.size, V r[S]! ∧
      z r[S]! = conv (2 ^ k) (· &&& ·) (fun U => z a[U]!) (fun U => z b[U]!) S) ∧
      c ≤ t0 + 7 + 4 * (k + 2) * (a.size + 1)⌝⦄ := by
  have hza := superset_zeta_spec V z hR a k hk ha hVa
  have hzb := superset_zeta_spec V z hR b k hk hb hVb
  have hm := fun x => superset_mobius_spec V z hR x k hk
  have hN : (2 : Nat) ^ k < 2 ^ 30 := Nat.pow_lt_pow_right (by norm_num) hk
  mvcgen [cp.and_convolution, hza, hzb, hm]
  case inv1 =>
    rename_i s0 h0 nI ra ca hA rb cb hB
    exact ⇓⟨xs, fa⟩ c => ⌜fa.size = 2 ^ k ∧ (∀ U < 2 ^ k, V fa[U]! ∧ z fa[U]! =
      if U < xs.prefix.length then supSum k 1 (fun U => z a[U]!) U * supSum k 1 (fun U => z b[U]!) U
      else supSum k 1 (fun U => z a[U]!) U) ∧ c = cb + xs.prefix.length⌝
  case vc2.post.success.post.success.pre =>
    rename_i s0 h0 nI ra ca hA rb cb hB
    obtain ⟨hs, hv, -⟩ := hA
    exact ⟨by rw [hs, ha], fun U hU => by
      rw [if_neg (by simp)]; exact hv U (by omega), by simp⟩
  case vc1.step =>
    rename_i s0 h0 nI ra ca hA rb cb hB pref cur suff hr fb s hI faN
    have hc : cur = pref.length := by simpa using range_cursor hr
    have hl := congrArg List.length hr
    simp only [range_length, nI, size, ha, List.length_append, List.length_cons, sub_zero, Int.toNat_natCast] at hl
    obtain ⟨hs, hv, hcost⟩ := hI
    simp only at hv hcost
    obtain ⟨hbs, hbv, -⟩ := hB
    simp only [faN, hc, get_eq, Int.toNat_natCast, List.length_append, List.length_singleton]
    refine ⟨by simp [hs], fun U hU => ?_, by omega⟩
    rw [getElemBang_set _ _ _ _ (by simp [hs]; omega)]
    simp only [Int.toNat_natCast]
    by_cases e : U = pref.length
    · subst e
      rw [if_pos rfl, if_pos (by omega)]
      have h1 := hv _ hU
      rw [if_neg (lt_irrefl _)] at h1
      have h2 := hbv pref.length (by rw [hb]; omega)
      exact ⟨(hR.mul _ _).1, by rw [(hR.mul _ _).2, h1.2, h2.2]⟩
    · rw [if_neg e, if_congr (show U < pref.length + 1 ↔ U < pref.length by omega) rfl rfl]
      exact hv U hU
  case vc4 =>
    rename_i s0 h0 nI ra ca hA rb cb hB r
    intro s hI; exact hI.1
  case vc5 =>
    rename_i s0 h0 nI ra ca hA rb cb hB r
    intro s hI i hi
    exact (hI.2.1 i (by rw [← hI.1]; exact hi)).1
  case vc3.post.success.post.success.post.success.post.success =>
    rename_i s0 h0 nI ra ca hA rb cb hB rF cF hF rM cM
    intro hs hv hcost
    obtain ⟨hFs, hFv, hFc⟩ := hF
    simp only [range_length, nI, size, ha, sub_zero, Int.toNat_natCast, lt_self_iff_false] at hFv hFc
    have hp : ∀ U < 2 ^ k, z rF[U]! = supSum k 1 (conv (2 ^ k) (· &&& ·) (fun U => z a[U]!) (fun U => z b[U]!)) U :=
      fun U hU => by
        have h := (hFv U hU).2
        simp only [hU, if_true] at h
        rw [supSum_conv]; exact h
    refine ⟨by rw [hs, hFs, ha], fun S hS => ?_, ?_⟩
    · rw [ha] at hS
      have := hv S (by rw [hFs]; exact hS)
      exact ⟨this.1, by rw [this.2]; exact supSum_inv hp hS⟩
    · obtain ⟨-, -, hca⟩ := hA
      obtain ⟨-, -, hcb⟩ := hB
      rw [hFs] at hcost; rw [ha] at hca ⊢; rw [hb] at hcb
      nlinarith
  all_goals first | exact ExceptConds.entails_false | simp

section Xor

variable {F : Type} [_root_.Field F]

/-- `z` maps into a field, respects the casts from integers, and `1 / a` inverts nonzero values. -/
structure XRep [One T] [IntCast T] [Div T] (z : T → F) : Prop where
  cast : ∀ i : Int, z (i : T) = i
  inv : ∀ a : T, z a ≠ 0 → z (1 / a) = (z a)⁻¹

theorem xor_convolution_spec [One T] [IntCast T] [Div T] (V : T → Prop) (z : T → F) (hR : Rep V z)
    (hX : XRep z) (h2 : (2 : F) ≠ 0) (a b : Array T) (k : Nat) (hk : k < 30)
    (ha : a.size = 2 ^ k) (hb : b.size = 2 ^ k) (hVa : ∀ i < a.size, V a[i]!) (hVb : ∀ i < b.size, V b[i]!)
    (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.xor_convolution a b
    ⦃⇓ r c => ⌜r.size = a.size ∧ (∀ S < a.size, V r[S]! ∧
      z r[S]! = conv (2 ^ k) (· ^^^ ·) (fun U => z a[U]!) (fun U => z b[U]!) S) ∧
      c ≤ t0 + 7 + 5 * (k + 2) * (a.size + 1)⌝⦄ := by
  have hN : (2 : Nat) ^ k < 2 ^ 30 := Nat.pow_lt_pow_right (by norm_num) hk
  have hw := fun x => walsh_hadamard_spec V z hR x k hk
  mvcgen [cp.xor_convolution, hw]
  case inv1 =>
    rename_i s0 h0 nI ra ca hA rb cb hB
    exact ⇓⟨xs, fa⟩ c => ⌜fa.size = 2 ^ k ∧ (∀ U < 2 ^ k, V fa[U]! ∧ z fa[U]! =
      if U < xs.prefix.length then wht k (fun U => z a[U]!) U * wht k (fun U => z b[U]!) U
      else wht k (fun U => z a[U]!) U) ∧ c = cb + xs.prefix.length⌝
  case vc6.post.success.post.success.pre =>
    rename_i s0 h0 nI ra ca hA rb cb hB
    obtain ⟨hs, hv, -⟩ := hA
    exact ⟨by rw [hs, ha], fun U hU => by
      rw [if_neg (by simp)]; exact hv U (by omega), by simp⟩
  case vc5.step =>
    rename_i s0 h0 nI ra ca hA rb cb hB pref cur suff hr fb s hI faN
    have hc : cur = pref.length := by simpa using range_cursor hr
    have hl := congrArg List.length hr
    simp only [range_length, nI, size, ha, List.length_append, List.length_cons, sub_zero, Int.toNat_natCast] at hl
    obtain ⟨hs, hv, hcost⟩ := hI
    simp only at hv hcost
    obtain ⟨hbs, hbv, -⟩ := hB
    simp only [faN, hc, get_eq, Int.toNat_natCast, List.length_append, List.length_singleton]
    refine ⟨by simp [hs], fun U hU => ?_, by omega⟩
    rw [getElemBang_set _ _ _ _ (by simp [hs]; omega)]
    simp only [Int.toNat_natCast]
    by_cases e : U = pref.length
    · subst e
      rw [if_pos rfl, if_pos (by omega)]
      have h1 := hv _ hU
      rw [if_neg (lt_irrefl _)] at h1
      have h2 := hbv pref.length (by rw [hb]; omega)
      exact ⟨(hR.mul _ _).1, by rw [(hR.mul _ _).2, h1.2, h2.2]⟩
    · rw [if_neg e, if_congr (show U < pref.length + 1 ↔ U < pref.length by omega) rfl rfl]
      exact hv U hU
  case vc7.hn =>
    rename_i s0 h0 nI ra ca hA rb cb hB rF cF hF
    exact hF.1
  case vc8.hV =>
    rename_i s0 h0 nI ra ca hA rb cb hB rF cF hF
    intro i hi
    exact (hF.2.1 i (by rw [← hF.1]; exact hi)).1
  case inv2 =>
    rename_i s0 h0 nI ra ca hA rb cb hB rF cF hF rW iv cW hW
    exact ⇓⟨xs, cc⟩ c => ⌜cc.size = 2 ^ k ∧ (∀ U < 2 ^ k, V cc[U]! ∧ z cc[U]! =
      if U < xs.prefix.length then wht k (fun U => z rF[U]!) U * ((2 ^ k : Nat) : F)⁻¹
      else wht k (fun U => z rF[U]!) U) ∧ c = cW + xs.prefix.length⌝
  case vc10.post.success.post.success.post.success.post.success.pre =>
    rename_i s0 h0 nI ra ca hA rb cb hB rF cF hF rW iv cW hW
    obtain ⟨hs, hv, -⟩ := hW
    obtain ⟨hFs, -, -⟩ := hF
    exact ⟨by rw [hs, hFs], fun U hU => by
      rw [if_neg (by simp)]; exact hv U (by rw [hFs]; exact hU), by simp⟩
  case vc9.step =>
    rename_i s0 h0 nI ra ca hA rb cb hB rF cF hF rW iv cW hW pref cur suff hr bb s hI cN
    have hc : cur = pref.length := by simpa using range_cursor hr
    have hl := congrArg List.length hr
    simp only [range_length, nI, size, ha, List.length_append, List.length_cons, sub_zero, Int.toNat_natCast] at hl
    obtain ⟨hs, hv, hcost⟩ := hI
    simp only at hv hcost
    have hiv : z iv = ((2 ^ k : Nat) : F)⁻¹ := by
      simp only [iv, nI, size, ha]
      have hz : z (((2 ^ k : Nat) : Int) : T) = ((2 ^ k : Nat) : F) := by rw [hX.cast]; push_cast; rfl
      rw [hX.inv _ (by rw [hz]; push_cast; exact pow_ne_zero _ h2), hz]
    simp only [cN, hc, get_eq, Int.toNat_natCast, List.length_append, List.length_singleton]
    refine ⟨by simp [hs], fun U hU => ?_, by omega⟩
    rw [getElemBang_set _ _ _ _ (by simp [hs]; omega)]
    simp only [Int.toNat_natCast]
    by_cases e : U = pref.length
    · subst e
      rw [if_pos rfl, if_pos (by omega)]
      have h1 := hv _ hU
      rw [if_neg (lt_irrefl _)] at h1
      exact ⟨(hR.mul _ _).1, by rw [(hR.mul _ _).2, h1.2, hiv]⟩
    · rw [if_neg e, if_congr (show U < pref.length + 1 ↔ U < pref.length by omega) rfl rfl]
      exact hv U hU
  case vc11.post.success.post.success.post.success.post.success.post.success =>
    rename_i s0 h0 nI ra ca hA rb cb hB rF cF hF rW iv cW hW rC cC hC
    obtain ⟨hFs, hFv, hFc⟩ := hF
    obtain ⟨hWs, -, hWc⟩ := hW
    obtain ⟨hCs, hCv, hCc⟩ := hC
    simp only [range_length, nI, size, ha, sub_zero, Int.toNat_natCast, lt_self_iff_false] at hFv hFc hCv hCc
    have hp : ∀ U < 2 ^ k, z rF[U]! = wht k (conv (2 ^ k) (· ^^^ ·) (fun U => z a[U]!) (fun U => z b[U]!)) U :=
      fun U hU => by
        have h := (hFv U hU).2
        simp only [hU, if_true] at h
        rw [wht_conv]; exact h
    have h2k : ((2 ^ k : Nat) : F) ≠ 0 := by push_cast; exact pow_ne_zero _ h2
    refine ⟨by rw [hCs, ha], fun S hS => ?_, ?_⟩
    · rw [ha] at hS
      have := hCv S hS
      simp only [hS, if_true] at this
      refine ⟨this.1, ?_⟩
      rw [this.2, wht_twice hp hS]
      push_cast at h2k ⊢
      rw [mul_right_comm, mul_inv_cancel₀ h2k, one_mul]
    · obtain ⟨-, -, hca⟩ := hA
      obtain ⟨-, -, hcb⟩ := hB
      rw [hFs] at hWc; rw [ha] at hca ⊢; rw [hb] at hcb
      nlinarith
  all_goals first | exact ExceptConds.entails_false | simp

end Xor

end Proofs.Cpp.BitwiseConvolution

/-! Instances: `T = cp::ModInt<p>` with the residue map to `ZMod p`, and `T = long long` (integers) with `z = id`. -/

open Proofs.Cpp Proofs.Cpp.Gen Proofs.Cpp.Convolution

namespace Proofs.Cpp.BitwiseConvolution

theorem rep_int : Rep (T := Int) (R := Int) (fun _ => True) id :=
  ⟨fun _ _ _ _ => ⟨trivial, rfl⟩, fun _ _ _ _ => ⟨trivial, rfl⟩, fun _ _ => ⟨trivial, rfl⟩⟩

variable {m : UInt32} [TemplateConstraint ((2 : UInt32) ≤ m)]

theorem rep_modint : Rep (T := cp.ModInt m) (R := ZMod m.toNat) V z :=
  ⟨fun a b ha hb => add_spec a b ha hb, fun a b ha hb => sub_spec a b ha hb, fun a b => mul_spec a b⟩

theorem xrep_modint [Fact m.toNat.Prime] : XRep (T := cp.ModInt m) (F := ZMod m.toNat) z :=
  ⟨fun i => (intCast_spec i).2, Combination.rep_modint.inv⟩

omit [TemplateConstraint ((2 : UInt32) ≤ m)] in
/-- `2 ≠ 0` modulo an odd prime. -/
theorem two_ne_zero_modint [Fact m.toNat.Prime] (h : m.toNat ≠ 2) : (2 : ZMod m.toNat) ≠ 0 := by
  have := Combination.hchar_modint (m := m) 2 (by have := (Fact.out : m.toNat.Prime).two_le; omega) 2
    (by norm_num) (le_refl _)
  simpa using this

end Proofs.Cpp.BitwiseConvolution
