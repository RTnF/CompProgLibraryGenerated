import Proofs.Cpp.Convolution.Calls
import Proofs.Math.PrimitiveRoot

/-! # `fft_info<mint, g>` (library/fps/convolution.hpp)

For `mint = cp::ModInt<m>` (`m` prime below `2^31`) and a primitive root `g`, with `R = countr_zero(m - 1)` and
`ω i = g^((m - 1) / 2^i)` (an element of order `2^i`): `root[i] = ω i`, `iroot[i] = (ω i)⁻¹`,
`rate2[k] = ω (k + 2) · (∏_{j<k} ω (j + 2))⁻¹`, `rate3[k] = ω (k + 3) · (∏_{j<k} ω (j + 3))⁻¹` and the inverses. -/

open Std.Do Proofs.Cpp Proofs.Cpp.Gen Proofs.PrimitiveRoot

namespace Proofs.Cpp.Convolution

variable {m : UInt32} [TemplateConstraint ((2 : UInt32) ≤ m)]

theorem rangeDown_cursor {a b cur : Int} {pref suff : List Int} (h : rangeDown a b = pref ++ cur :: suff) :
    cur = b - pref.length ∧ pref.length < (b - a + 1).toNat := by
  have hl : pref.length < (rangeDown a b).length := by rw [h]; simp
  have e := congrArg (fun l => l[pref.length]?) h
  simp only [List.getElem?_append_right (Nat.le_refl pref.length), Nat.sub_self, List.getElem?_cons_zero] at e
  simp only [rangeDown, List.length_map, List.length_range] at e hl
  rw [List.getElem?_map, List.getElem?_range hl] at e
  simp at e
  exact ⟨by omega, hl⟩

/-- `ω i = g^((m - 1) / 2^i)`. -/
noncomputable def om (M : Nat) (g : Int) (i : Nat) : ZMod M := (g : ZMod M) ^ ((M - 1) / 2 ^ i)

theorem om_sq (M : Nat) (g : Int) (i R : Nat) (hR : 2 ^ R ∣ M - 1) (hi : i + 1 ≤ R) :
    om M g (i + 1) * om M g (i + 1) = om M g i := by
  unfold om
  rw [← pow_add]
  congr 1
  have h1 : 2 ^ (i + 1) ∣ M - 1 := Nat.dvd_trans (Nat.pow_dvd_pow 2 hi) hR
  obtain ⟨c, hc⟩ := h1
  rw [hc, Nat.mul_div_cancel_left _ (by positivity), pow_succ, Nat.mul_assoc,
    Nat.mul_div_cancel_left _ (by positivity)]
  ring

theorem om_ne_zero (M : Nat) [Fact M.Prime] (g : Int) (hg : (g : ZMod M) ≠ 0) (i : Nat) : om M g i ≠ 0 :=
  pow_ne_zero _ hg

theorem z_of_word {a : cp.ModInt m} {v : Nat} (h : a.x.toNat = v % m.toNat) : z a = (v : ZMod m.toNat) := by
  unfold z; rw [h, ZMod.natCast_mod]

theorem x_ne_zero_of_z (a : cp.ModInt m) (h : z a ≠ 0) : a.x ≠ 0 := by
  intro hx; apply h; unfold z; rw [hx]; simp

theorem shift_exp (R : Nat) (hR : R < 32) (hm : 1 ≤ m.toNat) :
    ((m - 1) >>> UInt32.ofInt (R : Int)).toNat = (m.toNat - 1) / 2 ^ R := by
  have h1 : (UInt32.ofInt (R : Int)).toNat = R := by
    simp only [UInt32.ofInt, UInt32.toNat_ofNat']
    rw [Int.emod_eq_of_lt (by omega) (by omega)]; simp; omega
  rw [UInt32.toNat_shiftRight, h1, Nat.mod_eq_of_lt hR, Nat.shiftRight_eq_div_pow,
    UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le]; simp; omega)]
  simp

theorem z_pow_word {a r : cp.ModInt m} {e : Nat} (h : r.x.toNat = a.x.toNat ^ e % m.toNat) : z r = z a ^ e := by
  rw [z_of_word h]; unfold z; push_cast; rfl

theorem z_inv_word [Fact m.toNat.Prime] {a r : cp.ModInt m} (ha : z a ≠ 0)
    (h : r.x.toNat = a.x.toNat ^ (m.toNat - 2) % m.toNat) : z r = (z a)⁻¹ := by
  rw [z_pow_word h]
  have h1 : z a ^ (m.toNat - 1) = 1 := ZMod.pow_card_sub_one_eq_one ha
  have h2 : 2 ≤ m.toNat := (Fact.out : m.toNat.Prime).two_le
  refine (ZMod.inv_eq_of_mul_eq_one _ _ _ ?_).symm
  rw [← pow_succ', show m.toNat - 2 + 1 = m.toNat - 1 by omega, h1]

theorem cz_facts (hm31 : m.toNat < 2 ^ 31) (h2 : 2 ≤ m.toNat) :
    countrZero 32 (m - 1).toNat ≤ 30 ∧ 2 ^ countrZero 32 (m - 1).toNat ∣ m.toNat - 1 ∧
    (m - 1).toNat = m.toNat - 1 := by
  have he : (m - 1).toNat = m.toNat - 1 := by
    rw [UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le]; simp; omega)]; simp
  obtain ⟨_, hd, _⟩ := countrZero_spec 32 (m - 1).toNat
  rw [he] at hd ⊢
  refine ⟨?_, hd, rfl⟩
  by_contra hc
  have : 2 ^ 31 ∣ m.toNat - 1 := Nat.pow_dvd_of_le_of_pow_dvd (by omega) hd
  have := Nat.le_of_dvd (by omega) this
  omega

@[simp] theorem size_creplicate {α : Type} (n : Int) (x : α) : (Cpp.replicate n x).size = n.toNat := by
  simp [Cpp.replicate]

theorem bitWidth_le32 (n : Nat) (h : n < 2 ^ 32) : bitWidth n ≤ 32 := by
  unfold bitWidth; split
  · omega
  · have := (Nat.log2_lt (n := n) (k := 32) (by omega)).2 h; omega

theorem get_set_self' {α : Type} [Inhabited α] (v : Array α) (i : Int) (x : α) (h0 : 0 ≤ i) (h : i.toNat < v.size) :
    get (Cpp.set v i x) i = x := by
  rw [get_eq, getElemBang_set _ _ _ _ h, if_pos rfl]

/-- The tables of `fft_info` (see the module comment); `R = countr_zero(m - 1)`. -/
structure InfoOk (g : Int) (info : cp.fft_info (cp.ModInt m) g) : Prop where
  sroot : info.root.size = countrZero 32 (m - 1).toNat + 1
  siroot : info.iroot.size = countrZero 32 (m - 1).toNat + 1
  srate2 : info.rate2.size = countrZero 32 (m - 1).toNat - 1
  sirate2 : info.irate2.size = countrZero 32 (m - 1).toNat - 1
  srate3 : info.rate3.size = countrZero 32 (m - 1).toNat - 2
  sirate3 : info.irate3.size = countrZero 32 (m - 1).toNat - 2
  root : ∀ i, i ≤ countrZero 32 (m - 1).toNat →
    V info.root[i]! ∧ z info.root[i]! = om m.toNat g i ∧ V info.iroot[i]! ∧ z info.iroot[i]! = (om m.toNat g i)⁻¹
  rate2 : ∀ k, k < countrZero 32 (m - 1).toNat - 1 →
    V info.rate2[k]! ∧ z info.rate2[k]! = om m.toNat g (k + 2) * (∏ j ∈ Finset.range k, om m.toNat g (j + 2))⁻¹ ∧
    V info.irate2[k]! ∧ z info.irate2[k]! = (om m.toNat g (k + 2))⁻¹ * ∏ j ∈ Finset.range k, om m.toNat g (j + 2)
  rate3 : ∀ k, k < countrZero 32 (m - 1).toNat - 2 →
    V info.rate3[k]! ∧ z info.rate3[k]! = om m.toNat g (k + 3) * (∏ j ∈ Finset.range k, om m.toNat g (j + 3))⁻¹ ∧
    V info.irate3[k]! ∧ z info.irate3[k]! = (om m.toNat g (k + 3))⁻¹ * ∏ j ∈ Finset.range k, om m.toNat g (j + 3)

theorem init_spec (g : Int) (hp : m.toNat.Prime) (hm31 : m.toNat < 2 ^ 31) (hg : (g : ZMod m.toNat) ≠ 0)
    (t : Nat) :
    ⦃fun k => ⌜k = t⌝⦄ cp.fft_info.init (mint := cp.ModInt m) (g := g)
    ⦃⇓ r k => ⌜InfoOk g r ∧ k ≤ t + 3000⌝⦄ := by
  mvcgen [cp.fft_info.init, rank2_triple, mod_triple, pow_triple, inv_triple]
  case inv1 =>
    exact ⇓⟨xs, st⟩ k => ⌜st.1.size = countrZero 32 (m - 1).toNat + 1 ∧
      st.2.size = countrZero 32 (m - 1).toNat + 1 ∧
      (∀ j, countrZero 32 (m - 1).toNat - xs.prefix.length ≤ j → j ≤ countrZero 32 (m - 1).toNat →
        V st.1[j]! ∧ z st.1[j]! = om m.toNat g j ∧ V st.2[j]! ∧ z st.2[j]! = (om m.toNat g j)⁻¹) ∧
      k ≤ t + 600 + xs.prefix.length⌝
  case inv2 =>
    exact ⇓⟨xs, st⟩ k => ⌜st.1.size = countrZero 32 (m - 1).toNat - 1 ∧
      st.2.1.size = countrZero 32 (m - 1).toNat - 1 ∧
      (∀ j, j < xs.prefix.length →
        V st.1[j]! ∧ z st.1[j]! = om m.toNat g (j + 2) * (∏ i ∈ Finset.range j, om m.toNat g (i + 2))⁻¹ ∧
        V st.2.1[j]! ∧ z st.2.1[j]! = (om m.toNat g (j + 2))⁻¹ * ∏ i ∈ Finset.range j, om m.toNat g (i + 2)) ∧
      V st.2.2.1 ∧ z st.2.2.1 = (∏ i ∈ Finset.range xs.prefix.length, om m.toNat g (i + 2))⁻¹ ∧
      V st.2.2.2 ∧ z st.2.2.2 = ∏ i ∈ Finset.range xs.prefix.length, om m.toNat g (i + 2) ∧
      k ≤ t + 700 + xs.prefix.length⌝
  case inv3 =>
    exact ⇓⟨xs, st⟩ k => ⌜st.1.size = countrZero 32 (m - 1).toNat - 2 ∧
      st.2.1.size = countrZero 32 (m - 1).toNat - 2 ∧
      (∀ j, j < xs.prefix.length →
        V st.1[j]! ∧ z st.1[j]! = om m.toNat g (j + 3) * (∏ i ∈ Finset.range j, om m.toNat g (i + 3))⁻¹ ∧
        V st.2.1[j]! ∧ z st.2.1[j]! = (om m.toNat g (j + 3))⁻¹ * ∏ i ∈ Finset.range j, om m.toNat g (i + 3)) ∧
      V st.2.2.1 ∧ z st.2.2.1 = (∏ i ∈ Finset.range xs.prefix.length, om m.toNat g (i + 3))⁻¹ ∧
      V st.2.2.2 ∧ z st.2.2.2 = ∏ i ∈ Finset.range xs.prefix.length, om m.toNat g (i + 3) ∧
      k ≤ t + 800 + xs.prefix.length⌝
  case vc1.hx =>
    have h2 := hp.two_le
    obtain ⟨hR30, hRd, hme⟩ := cz_facts hm31 h2
    haveI := Fact.mk hp
    casesm* _ ∧ _
    try (have hmm := (‹(_ : UInt32) = m›).symm; subst hmm)
    subst_vars
    rename_i r hV _ _ _ _ _ _ _ hval
    simp +zetaDelta only
    have hR := hR30
    rw [get_set_self' _ _ _ (by omega) (by simp)]
    apply x_ne_zero_of_z
    rw [z_pow_word hval, (intCast_spec g).2]
    exact pow_ne_zero _ hg
  case vc3.post.success.post.success.post.success.post.success.post.success.post.success.post.success.post.success.post.success.post.success.post.success.post.success.post.success.post.success.pre =>
    have h2 := hp.two_le
    obtain ⟨hR30, hRd, hme⟩ := cz_facts hm31 h2
    haveI := Fact.mk hp
    casesm* _ ∧ _
    try (have hmm := (‹(_ : UInt32) = m›).symm; subst hmm)
    subst_vars
    rename_i rp ri hVp hVi _ _ _ _ _ _ _ _ hvalp _ hvali
    simp +zetaDelta only at hvali ⊢
    have hR := hR30
    have hRs : (((countrZero 32 (m - 1).toNat : Nat) : Int) + 1).toNat = countrZero 32 (m - 1).toNat + 1 := by omega
    have hrp : get (Cpp.set (Cpp.replicate (((countrZero 32 (m - 1).toNat : Nat) : Int) + 1) (default : cp.ModInt m))
        ((countrZero 32 (m - 1).toNat : Nat) : Int) rp) ((countrZero 32 (m - 1).toNat : Nat) : Int) = rp :=
      get_set_self' _ _ _ (by omega) (by simp)
    rw [hrp] at hvali
    have he := shift_exp (m := m) (countrZero 32 (m - 1).toNat) (by omega) (by omega)
    have hzp : z rp = om m.toNat g (countrZero 32 (m - 1).toNat) := by
      rw [z_pow_word hvalp, (intCast_spec g).2, he]; rfl
    have hzi : z ri = (om m.toNat g (countrZero 32 (m - 1).toNat))⁻¹ := by
      rw [z_inv_word (by rw [hzp]; exact om_ne_zero _ g hg _) hvali, hzp]
    have hbw1 := bitWidth_le32 ((m - 1) >>> UInt32.ofInt ((countrZero 32 (m - 1).toNat : Nat) : Int)).toNat
      (UInt32.toNat_lt _)
    have hbw2 := bitWidth_le32 (m.toNat - 2) (by omega)
    refine ⟨by simp, by simp, ?_, by omega⟩
    intro j hj1 hj2
    have hj : j = countrZero 32 (m - 1).toNat := by simp at hj1; omega
    subst hj
    rw [getElemBang_set _ _ _ _ (by simp), if_pos (by omega),
      getElemBang_set _ _ _ _ (by simp), if_pos (by omega)]
    exact ⟨hVp, hzp, hVi, hzi⟩
  case vc2.step =>
    rename_i pref cur suff hsplit b _ _ k hinv _ _
    have h2 := hp.two_le
    obtain ⟨hR30, hRd, hme⟩ := cz_facts hm31 h2
    haveI := Fact.mk hp
    casesm* _ ∧ _
    try (have hmm := (‹(_ : UInt32) = m›).symm; subst hmm)
    subst_vars
    obtain ⟨hcur, hpl⟩ := rangeDown_cursor hsplit
    simp +zetaDelta only at hinv ⊢
    obtain ⟨hs1, hs2, hval, hk⟩ := hinv
    have hR := hR30
    simp only [List.length_append, List.length_singleton]
    have hci : cur.toNat + 1 ≤ countrZero 32 (m - 1).toNat := by omega
    have hc1 : (cur + 1).toNat = cur.toNat + 1 := by omega
    obtain ⟨hV1, hz1, hV2, hz2⟩ := hval (cur.toNat + 1) (by omega) (by omega)
    refine ⟨by simp [hs1], by simp [hs2], ?_, by omega⟩
    intro j hj1 hj2
    rw [getElemBang_set _ _ _ _ (by omega), getElemBang_set _ _ _ _ (by omega)]
    by_cases hj : j = cur.toNat
    · subst hj
      rw [if_pos rfl, if_pos rfl, get_eq, get_eq, hc1]
      obtain ⟨hm1, hm2⟩ := mul_spec b.1[cur.toNat + 1]! b.1[cur.toNat + 1]!
      obtain ⟨hm3, hm4⟩ := mul_spec b.2[cur.toNat + 1]! b.2[cur.toNat + 1]!
      refine ⟨hm1, by rw [hm2, hz1, om_sq _ g _ _ hRd hci], hm3, ?_⟩
      rw [hm4, hz2, ← mul_inv, om_sq _ g _ _ hRd hci]
    · rw [if_neg hj, if_neg hj]
      exact hval j (by omega) hj2
  case vc5.post.success.post.success.post.success.post.success.post.success.post.success.post.success.post.success.post.success.post.success.post.success.post.success.post.success.post.success.post.success.post.success.pre =>
    rename_i r1 _ _ _ hpost1 _ _ _
    have h2 := hp.two_le
    obtain ⟨hR30, hRd, hme⟩ := cz_facts hm31 h2
    haveI := Fact.mk hp
    casesm* _ ∧ _
    try (have hmm := (‹(_ : UInt32) = m›).symm; subst hmm)
    subst_vars
    have hR := hR30
    simp +zetaDelta only at hpost1 ⊢
    obtain ⟨hr1, hr2, hroot, hk1⟩ := hpost1
    have h1 := one_spec (m := m)
    simp only [rangeDown, List.length_map, List.length_range] at hroot hk1
    have hbw1 := bitWidth_le32 ((m - 1) >>> UInt32.ofInt ((countrZero 32 (m - 1).toNat : Nat) : Int)).toNat
      (UInt32.toNat_lt _)
    have hbw2 := bitWidth_le32 (m.toNat - 2) (by omega)
    refine ⟨by simp; omega, by simp; omega, fun j hj => by simp at hj, h1.1, by rw [h1.2]; simp, h1.1,
      by rw [h1.2]; simp, by omega⟩
  case vc4.step =>
    rename_i r1 _ _ _ hpost1 _ _ _ pref cur suff hsplit b _ _ _ _ _ _ k hinv _ _ _ _
    have h2 := hp.two_le
    obtain ⟨hR30, hRd, hme⟩ := cz_facts hm31 h2
    haveI := Fact.mk hp
    casesm* _ ∧ _
    try (have hmm := (‹(_ : UInt32) = m›).symm; subst hmm)
    subst_vars
    have hR := hR30
    have hcur := range_cursor hsplit
    have hpl := range_prefix_length hsplit
    simp +zetaDelta only at hinv hpost1 ⊢
    obtain ⟨hs1, hs2, hval, hV3, hz3, hV4, hz4, hk⟩ := hinv
    obtain ⟨hr1, hr2, hroot, hk1⟩ := hpost1
    simp only [List.length_append, List.length_singleton, rangeDown, List.length_map, List.length_range] at hpl hroot ⊢
    have hc : cur = (pref.length : Int) := by omega
    subst hc
    try simp only [Int.toNat_natCast]
    have hi : pref.length + 2 ≤ countrZero 32 (m - 1).toNat := by omega
    have hc2 : ((pref.length : Int) + 2).toNat = pref.length + 2 := by omega
    obtain ⟨hV1, hz1, hV2, hz2⟩ := hroot (pref.length + 2) (by omega) hi
    rw [get_eq, get_eq, hc2]
    obtain ⟨hm1, hm2⟩ := mul_spec b.2.2.1 r1.2[pref.length + 2]!
    obtain ⟨hm3, hm4⟩ := mul_spec b.2.2.2 r1.1[pref.length + 2]!
    obtain ⟨hm5, hm6⟩ := mul_spec r1.1[pref.length + 2]! b.2.2.1
    obtain ⟨hm7, hm8⟩ := mul_spec r1.2[pref.length + 2]! b.2.2.2
    refine ⟨by simp [hs1], by simp [hs2], ?_, hm1, ?_, hm3, ?_, by omega⟩
    · intro j hj
      rw [getElemBang_set _ _ _ _ (by simp; omega), getElemBang_set _ _ _ _ (by simp; omega)]
      by_cases hjc : j = pref.length
      · subst hjc
        simp only [Int.toNat_natCast, if_true]
        exact ⟨hm5, by rw [hm6, hz1, hz3], hm7, by rw [hm8, hz2, hz4]⟩
      · simp only [Int.toNat_natCast, if_neg hjc]
        exact hval j (by omega)
    · rw [hm2, hz3, hz2, Finset.prod_range_succ, mul_inv]
    · rw [hm4, hz4, hz1, Finset.prod_range_succ]
  case vc6.step =>
    rename_i r1 _ _ _ hpost1 _ _ _ r2 _ _ _ _ hpost2 _ _ _ pref cur suff hsplit b _ _ _ _ _ _ k hinv _ _ _ _
    have h2 := hp.two_le
    obtain ⟨hR30, hRd, hme⟩ := cz_facts hm31 h2
    haveI := Fact.mk hp
    casesm* _ ∧ _
    try (have hmm := (‹(_ : UInt32) = m›).symm; subst hmm)
    subst_vars
    have hR := hR30
    have hcur := range_cursor hsplit
    have hpl := range_prefix_length hsplit
    simp +zetaDelta only at hinv hpost1 ⊢
    obtain ⟨hs1, hs2, hval, hV3, hz3, hV4, hz4, hk⟩ := hinv
    obtain ⟨hr1, hr2, hroot, hk1⟩ := hpost1
    simp only [List.length_append, List.length_singleton, rangeDown, List.length_map, List.length_range] at hpl hroot ⊢
    have hc : cur = (pref.length : Int) := by omega
    subst hc
    try simp only [Int.toNat_natCast]
    have hi : pref.length + 3 ≤ countrZero 32 (m - 1).toNat := by omega
    have hc2 : ((pref.length : Int) + 3).toNat = pref.length + 3 := by omega
    obtain ⟨hV1, hz1, hV2, hz2⟩ := hroot (pref.length + 3) (by omega) hi
    rw [get_eq, get_eq, hc2]
    obtain ⟨hm1, hm2⟩ := mul_spec b.2.2.1 r1.2[pref.length + 3]!
    obtain ⟨hm3, hm4⟩ := mul_spec b.2.2.2 r1.1[pref.length + 3]!
    obtain ⟨hm5, hm6⟩ := mul_spec r1.1[pref.length + 3]! b.2.2.1
    obtain ⟨hm7, hm8⟩ := mul_spec r1.2[pref.length + 3]! b.2.2.2
    refine ⟨by simp [hs1], by simp [hs2], ?_, hm1, ?_, hm3, ?_, by omega⟩
    · intro j hj
      rw [getElemBang_set _ _ _ _ (by simp; omega), getElemBang_set _ _ _ _ (by simp; omega)]
      by_cases hjc : j = pref.length
      · subst hjc
        simp only [Int.toNat_natCast, if_true]
        exact ⟨hm5, by rw [hm6, hz1, hz3], hm7, by rw [hm8, hz2, hz4]⟩
      · simp only [Int.toNat_natCast, if_neg hjc]
        exact hval j (by omega)
    · rw [hm2, hz3, hz2, Finset.prod_range_succ, mul_inv]
    · rw [hm4, hz4, hz1, Finset.prod_range_succ]
  case vc7.post.success.post.success.post.success.post.success.post.success.post.success.post.success.post.success.post.success.post.success.post.success.post.success.post.success.post.success.post.success.post.success.post.success.post.success.pre =>
    rename_i r1 _ _ _ hpost1 _ _ _ r2 _ _ _ _ hpost2 _ _ _
    have h2 := hp.two_le
    obtain ⟨hR30, hRd, hme⟩ := cz_facts hm31 h2
    haveI := Fact.mk hp
    casesm* _ ∧ _
    try (have hmm := (‹(_ : UInt32) = m›).symm; subst hmm)
    subst_vars
    have hR := hR30
    simp +zetaDelta only at hpost2 ⊢
    obtain ⟨_, _, _, _, _, _, _, hk2⟩ := hpost2
    have h1 := one_spec (m := m)
    simp only [range_length] at hk2
    refine ⟨by simp; omega, by simp; omega, fun j hj => by simp at hj, h1.1, by rw [h1.2]; simp, h1.1,
      by rw [h1.2]; simp, by omega⟩
  case vc8.post.success.post.success.post.success.post.success.post.success.post.success.post.success.post.success.post.success.post.success.post.success.post.success.post.success.post.success.post.success.post.success.post.success.post.success.post.success =>
    rename_i r1 _ _ _ hpost1 _ _ _ r2 _ _ _ _ hpost2 _ _ _ r3 _ _ _ _ hpost3
    have h2 := hp.two_le
    obtain ⟨hR30, hRd, hme⟩ := cz_facts hm31 h2
    haveI := Fact.mk hp
    casesm* _ ∧ _
    try (have hmm := (‹(_ : UInt32) = m›).symm; subst hmm)
    subst_vars
    have hR := hR30
    simp +zetaDelta only at hpost1 hpost2 hpost3 ⊢
    obtain ⟨hr1, hr2, hroot, _⟩ := hpost1
    obtain ⟨h21, h22, hval2, _, _, _, _, _⟩ := hpost2
    obtain ⟨h31, h32, hval3, _, _, _, _, hk3⟩ := hpost3
    simp only [rangeDown, List.length_map, List.length_range, range_length] at hroot hval2 hval3 hk3
    refine ⟨{ sroot := hr1, siroot := hr2, srate2 := h21, sirate2 := h22, srate3 := h31, sirate3 := h32,
               root := fun i hi => hroot i (by omega) hi, rate2 := fun k hk => hval2 k (by omega),
               rate3 := fun k hk => hval3 k (by omega) }, by omega⟩
  case vc9.post.success.post.success.post.success.post.success.post.success.post.success.post.success.post.success.post.success.post.success.post.success.post.success.post.success.post.success.post.success.post.success.post.success.post.success.post.except => trivial
  case vc10.post.success.post.success.post.success.post.success.post.success.post.success.post.success.post.success.post.success.post.success.post.success.post.success.post.success.post.success.post.success.post.success.post.except => trivial
  case vc11.post.success.post.success.post.success.post.success.post.success.post.success.post.success.post.success.post.success.post.success.post.success.post.success.post.success.post.success.post.except => trivial

end Proofs.Cpp.Convolution
