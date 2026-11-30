import Proofs.Cpp.Convolution.InvStage

/-! # `butterfly_inv(a)` (library/fps/convolution.hpp)

If `a[s] = P(ω^rev_h(s))` for `ω = om m g h` (`g = primitive_root<m>`), the result `b` satisfies
`Σ_i b[i] y^i = 2^h P(y)` for every `y` with `y^(2^h) = 1`. -/

open Std.Do Proofs.Cpp Proofs.Cpp.Gen Proofs.Ntt Proofs.PrimitiveRoot

namespace Proofs.Cpp.Convolution

variable {m : UInt32} [TemplateConstraint ((2 : UInt32) ≤ m)]

/-- The least primitive root is unique. -/
theorem pr_unique (M : Nat) (g1 g2 : Int) (h1 : 1 ≤ g1) (hp1 : IsPRoot M g1.toNat)
    (hm1 : ∀ h : Nat, 2 ≤ h → (h : Int) < g1 → ¬ IsPRoot M h) (h2 : 1 ≤ g2) (hp2 : IsPRoot M g2.toNat)
    (hm2 : ∀ h : Nat, 2 ≤ h → (h : Int) < g2 → ¬ IsPRoot M h) (hM : 2 ≤ M) (hlt1 : g1 < M) (hlt2 : g2 < M) :
    g1 = g2 := by
  have one_case : ∀ g : Int, 1 ≤ g → IsPRoot M g.toNat → g < M → g = 1 → M = 2 := by
    intro g _ hp _ hg; subst hg
    unfold IsPRoot at hp; simp at hp; omega
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · by_cases hg1 : g1 = 1
    · have := one_case g1 h1 hp1 hlt1 hg1; omega
    · exact hm2 g1.toNat (by omega) (by omega) hp1
  · by_cases hg2 : g2 = 1
    · have := one_case g2 h2 hp2 hlt2 hg2; omega
    · exact hm1 g2.toNat (by omega) (by omega) hp2

set_option maxHeartbeats 1000000 in
theorem butterfly_inv_spec [hfp : Fact m.toNat.Prime] (a : Array (cp.ModInt m)) (h : Nat) (hm31 : m.toNat < 2 ^ 31)
    (hn : a.size = 2 ^ h) (hh : h ≤ countrZero 32 (m - 1).toNat) (hV : ∀ i, i < a.size → V a[i]!)
    (Pol : ZMod m.toNat → ZMod m.toNat)
    (hin : ∀ g : Int, 1 ≤ g → g < m.toNat → IsPRoot m.toNat g.toNat →
      (∀ h' : Nat, 2 ≤ h' → (h' : Int) < g → ¬ IsPRoot m.toNat h') →
      ∀ s, s < a.size → z a[s]! = Pol (om m.toNat g h ^ rev h s)) (t : Nat) :
    ⦃fun k => ⌜k = t⌝⦄ cp.butterfly_inv a
    ⦃⇓ r k => ⌜r.size = a.size ∧ (∀ i, i < a.size → V r[i]!) ∧
      (∀ y : ZMod m.toNat, y ^ a.size = 1 → peval (fun i => z r[i]!) a.size y = (a.size : ZMod m.toNat) * Pol y) ∧
      k ≤ t + 3115 + 1500 * m.toNat + (4 * a.size + 4) * h⌝⦄ := by
  have hp : m.toNat.Prime := hfp.out
  have h2m : 2 ≤ m.toNat := hp.two_le
  obtain ⟨hR30, hRd, hme⟩ := cz_facts hm31 h2m
  have hmsig : Cpp.toSigned 32 m.toNat = (m.toNat : Int) := toSigned_small _ hm31
  mvcgen [cp.butterfly_inv, mod_triple, get_triple, primitive_root_triple, init_spec]
  case vc1.hx0 => rename_i r _ hr; rw [hr.1, hmsig]; omega
  case vc2.hm => rename_i r _ hr; rw [hr.1, hmsig, Int.toNat_natCast]; exact hp
  case vc3.hm31 => rename_i r _ hr; rw [hr.1, hmsig, Int.toNat_natCast]; exact hm31
  case vc6.hg =>
    rename_i _ _ _ _ rm _ hrm g _ hg
    obtain ⟨hg1, hg2, _⟩ := hg
    rw [hrm.1, hmsig] at hg2
    have : ((g : Int) : ZMod m.toNat) = ((g.toNat : Nat) : ZMod m.toNat) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    rw [this]; exact zmod_ne_zero _ _ (by omega) (by omega)
  case vc7.inv =>
    rename_i _ _ _ _ rm _ hrm g _ hg info k0 hinfo
    exact ⟨fun b k => ⌜b.1.size = a.size ∧ (∀ i, i < a.size → V b.1[i]!) ∧ 0 ≤ b.2 ∧ b.2 ≤ h ∧
              (∀ s : Nat, s < 2 ^ b.2.toNat →
                Holds (fun j => z b.1[j]!) (s * 2 ^ (h - b.2.toNat)) (2 ^ (h - b.2.toNat))
                  (om m.toNat g b.2.toNat ^ rev b.2.toNat s) (fun y => (2 ^ (h - b.2.toNat) : ZMod m.toNat) * Pol y)) ∧
              k ≤ k0 + 10 + (4 * a.size + 4) * (h - b.2.toNat)⌝,
           fun b k => ⌜b.1.size = a.size ∧ (∀ i, i < a.size → V b.1[i]!) ∧ b.2 = 0 ∧
              (∀ y : ZMod m.toNat, y ^ a.size = 1 →
                peval (fun i => z b.1[i]!) a.size y = (a.size : ZMod m.toNat) * Pol y) ∧
              k ≤ k0 + 11 + (4 * a.size + 4) * h⌝,
           fun b => b.2.toNat⟩
  case vc8.step.isTrue =>
    rename_i _ hlet _ _ _ _ _ _ _ _ _ b _ _ k hcont hbrk
    simp +zetaDelta only [Bool.not_eq_true', decide_eq_false_iff_not, not_not] at hcont hbrk ⊢
    obtain ⟨hs, hVb, h0, hle, hH, hk⟩ := hcont
    have hl : b.2 = 0 := by simpa using hbrk
    have hlt : b.2.toNat = 0 := by omega
    rw [hlt, Nat.sub_zero] at hk
    refine ⟨hs, hVb, hl, fun y hy => ?_, by omega⟩
    have := hH 0 (by rw [hlt]; norm_num)
    rw [hlt, Nat.sub_zero, Nat.zero_mul, rev_zero, pow_zero] at this
    have h2 := this y (by rw [← hn]; exact hy)
    simp only [Nat.zero_add] at h2
    rw [hn]; rw [h2]; push_cast; rfl
  case vc25.post.success.post.success.post.success.pre =>
    rename_i _ hlet rm _ hrm g _ hg info k0 hinfo
    obtain ⟨hg1, hg2, hpr, hmin, _⟩ := hg
    rw [hrm.1, hmsig] at hg2 hpr hmin
    simp only [Int.toNat_natCast] at hpr hmin
    have hlv := hval_eq a h hn (by omega)
    simp +zetaDelta only [hlv]
    refine ⟨⟨trivial, hV, by omega, le_refl _, fun s hs => ?_, by simp⟩, by unfold Cpp.fuel; simp; omega⟩
    simp only [Int.toNat_natCast] at hs ⊢
    rw [Nat.sub_self, pow_zero, Nat.mul_one]
    intro y hy
    rw [pow_one] at hy
    subst hy
    simp only [peval, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one, Nat.add_zero, one_mul]
    exact hin g hg1 hg2 hpr hmin s (by rw [hn]; exact hs)
  case inv1 =>
    rename_i g _ _ _ _ _ bo _ _ k1 _ _ _ _
    exact ⇓⟨xs, st⟩ k => ⌜st.1.size = a.size ∧ (∀ i, i < a.size → V st.1[i]!) ∧ V st.2 ∧
      (xs.prefix.length = 0 → z st.2 = 1) ∧
      (∀ j, j < a.size → z st.1[j]! = if j < xs.prefix.length * (2 * 2 ^ (h - bo.2.toNat)) then
        inew2 (fun j => z bo.1[j]!) (2 ^ (h - bo.2.toNat)) (fun s => (om m.toNat g 1 ^ rev 0 s)⁻¹) j else z bo.1[j]!) ∧
      k ≤ k1 + 1 + xs.prefix.length * (5 * 2 ^ (h - bo.2.toNat) + 2)⌝
  case inv2 =>
    rename_i g _ _ _ _ _ bo _ _ _ _ _ _ _ pref _ _ _ _ _ _ k2 _ _
    exact ⇓⟨xs, arr⟩ k => ⌜arr.size = a.size ∧ (∀ i, i < a.size → V arr[i]!) ∧
      (∀ j, j < a.size → z arr[j]! = if j < pref.length * (2 * 2 ^ (h - bo.2.toNat)) ∨
          (pref.length * (2 * 2 ^ (h - bo.2.toNat)) ≤ j ∧ j < (pref.length + 1) * (2 * 2 ^ (h - bo.2.toNat)) ∧
            (j - pref.length * (2 * 2 ^ (h - bo.2.toNat))) % 2 ^ (h - bo.2.toNat) < xs.prefix.length) then
        inew2 (fun j => z bo.1[j]!) (2 ^ (h - bo.2.toNat)) (fun s => (om m.toNat g 1 ^ rev 0 s)⁻¹) j else z bo.1[j]!) ∧
      k ≤ k2 + 1 + 5 * xs.prefix.length⌝
  case vc14.step.isFalse.isTrue.pre =>
    rename_i g _ hg info _ hinfo bo _ _ k1 hcont hlt h21 _
    obtain ⟨hs, hVb, _, _, _, _⟩ := hcont
    refine ⟨hs, hVb, one_spec.1, fun _ => one_spec.2, fun j hj => by simp +zetaDelta, by simp⟩
  case vc10.step.pre =>
    rename_i g _ _ _ _ _ bo _ _ _ _ _ _ _ pref _ _ _ mid _ _ k2 hmid _
    obtain ⟨hs, hVb, _, _, hval, _⟩ := hmid
    refine ⟨hs, hVb, fun j hj => ?_, by simp⟩
    rw [hval j hj]
    by_cases hjc : j < pref.length * (2 * 2 ^ (h - bo.2.toNat))
    · rw [if_pos hjc, if_pos (Or.inl hjc)]
    · rw [if_neg hjc, if_neg (by simp; omega)]
  case vc13.step.post.except => trivial
  case vc16.step.isFalse.isTrue.post.except => trivial
  case vc9.step =>
    rename_i rm _ hrm g _ hg info _ hinfo bo _ _ k1 hcont hlt h21 _ pref1 cur1 suff1 hsplit1 mid _ _ k2 hmid _ pref cur suff hsplit arr k hinv _ _ _ q3 t3 e3 q2 t2 e2 q1 t1 e1 q0 _ t0 e0
    obtain ⟨hrm1, _⟩ := hrm
    subst rm
    obtain ⟨f3, g3⟩ := e3; subst q3
    obtain ⟨f2, g2⟩ := e2; subst q2
    obtain ⟨f1, g1⟩ := e1; subst q1
    obtain ⟨f0, g0⟩ := e0; subst q0
    simp +zetaDelta only [decide_eq_true_eq] at hlt h21 hmid hsplit hsplit1 hcont hinv ⊢
    have hv := hval_eq a h hn (by omega)
    simp only [hv] at hlt h21 hsplit hsplit1 ⊢
    obtain ⟨hs, hVb, h0, hle, hH, hk1⟩ := hcont
    obtain ⟨hsm, hVm, hVr, hrot, hvalm, hkm⟩ := hmid
    obtain ⟨hsa, hVa, hvala, hka⟩ := hinv
    have hl1 : bo.2 = 1 := by simpa using h21
    have hc1 := range_cursor hsplit1
    have hpl1 := range_prefix_length hsplit1
    have hb1 : bo.2.toNat = 1 := by omega
    have hs0 : (Cpp.shl 1 (bo.2 - 1) - 0).toNat = 1 := by rw [hl1]; rfl
    rw [hs0] at hpl1
    have hc0 : pref1.length = 0 := by omega
    have hcur1 : cur1 = 0 := by omega
    obtain ⟨P, hPdef⟩ : ∃ P, P = 2 ^ (h - 1) := ⟨_, rfl⟩
    have hh1 : 1 ≤ h := by omega
    have hP2 : 2 * P = a.size := by rw [hPdef, hn, ← pow_succ']; congr 1; omega
    have hpP : Cpp.shl 1 ((h : Int) - bo.2) = (P : Int) := by
      unfold Cpp.shl; rw [one_mul, show ((h : Int) - bo.2).toNat = h - 1 by omega, hPdef]; push_cast; rfl
    have hoff : Cpp.shl cur1 ((h : Int) - bo.2 + 1) = 0 := by rw [hcur1]; unfold Cpp.shl; simp
    rw [hpP] at hsplit
    have hci := range_cursor hsplit
    have hpli := range_prefix_length hsplit
    simp only [sub_zero, Int.toNat_natCast, zero_add] at hci hpli
    simp only [hoff, hpP, hci, add_zero, hc0, hb1, ← hPdef] at hvala hka ⊢
    have hiP : pref.length < P := hpli
    simp only [Nat.zero_mul, Nat.zero_add, Nat.one_mul, Nat.sub_zero, Nat.not_lt_zero, false_or, Nat.zero_le,
      true_and] at hvala
    simp only [get_natCast]
    have hg0 : get arr ((pref.length : Nat) : Int) = arr[pref.length]! := get_natCast _ _
    have hgP : get arr ((pref.length : Int) + (P : Int)) = arr[pref.length + P]! := by
      rw [show (pref.length : Int) + (P : Int) = ((pref.length + P : Nat) : Int) by push_cast; ring, get_natCast]
    rw [hgP]
    have hO0 : z arr[pref.length]! = z bo.1[pref.length]! := by
      rw [hvala _ (by omega), if_neg (by rw [Nat.mod_eq_of_lt hiP]; omega)]
    have hO1 : z arr[pref.length + P]! = z bo.1[pref.length + P]! := by
      rw [hvala _ (by omega), if_neg (by
        rw [show pref.length + P = pref.length + 1 * P by ring, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hiP]
        omega)]
    have hir : z mid.2 = 1 := hrot hc0
    obtain ⟨hVs, hzs⟩ := add_spec arr[pref.length]! arr[pref.length + P]! (hVa _ (by omega)) (hVa _ (by omega))
    obtain ⟨hVl, hzl⟩ := ilazy2 arr[pref.length]! arr[pref.length + P]! mid.2 (hVa _ (by omega)) (hVa _ (by omega))
      hVr hm31
    have gs : ∀ (v : Array (cp.ModInt m)) (n : Nat) (w : cp.ModInt m) (j : Nat), n < v.size →
        (Cpp.set v (n : Int) w)[j]! = if j = n then w else v[j]! := by
      intro v n w j hn'; rw [getElemBang_set _ _ _ _ (by simpa using hn')]; simp
    have e1 : (pref.length : Int) + (P : Int) = ((pref.length + P : Nat) : Int) := by push_cast; ring
    rw [e1]
    simp only [List.length_append, List.length_singleton, Nat.zero_mul, Nat.zero_add, Nat.one_mul, Nat.sub_zero,
      Nat.not_lt_zero, false_or, Nat.zero_le, true_and]
    have hmodP : (pref.length + P) % P = pref.length := by
      rw [show pref.length + P = pref.length + 1 * P by ring, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hiP]
    refine ⟨by simp [hsa], fun i hi => ?_, fun j hj => ?_, by omega⟩
    · rw [gs _ _ _ _ (by simp [hsa]; omega), gs _ _ _ _ (by simp [hsa]; omega)]
      split_ifs
      · exact hVl
      · exact hVs
      · exact hVa i hi
    · rw [gs _ _ _ _ (by simp [hsa]; omega), gs _ _ _ _ (by simp [hsa]; omega)]
      by_cases hj1 : j = pref.length + P
      · rw [if_pos hj1]; subst hj1
        rw [if_pos ⟨by omega, by rw [hmodP]; omega⟩]
        rw [hzl, hO0, hO1, hir, inew2]
        rw [show (pref.length + P) % (2 * P) = pref.length + P from Nat.mod_eq_of_lt (by omega),
          show (pref.length + P) / (2 * P) = 0 from Nat.div_eq_of_lt (by omega), if_neg (by omega)]
        simp [rev_zero]
      rw [if_neg hj1]
      by_cases hj0 : j = pref.length
      · rw [if_pos hj0]; subst hj0
        rw [if_pos ⟨by omega, by rw [Nat.mod_eq_of_lt hiP]; omega⟩]
        rw [hzs, hO0, hO1, inew2]
        rw [show pref.length % (2 * P) = pref.length from Nat.mod_eq_of_lt (by omega),
          show pref.length / (2 * P) = 0 from Nat.div_eq_of_lt (by omega), if_pos hiP]
        simp [Nat.add_comm]
      rw [if_neg hj0, hvala j hj]
      have hiff : (j < 2 * P ∧ j % P < pref.length) ↔ (j < 2 * P ∧ j % P < pref.length + 1) := by
        constructor
        · rintro ⟨h1', h3'⟩; exact ⟨h1', by omega⟩
        · rintro ⟨h1', h3'⟩
          refine ⟨h1', ?_⟩
          by_contra hc
          have hm : j % P = pref.length := by omega
          rcases (show j < P ∨ P ≤ j by omega) with hlt' | hge
          · rw [Nat.mod_eq_of_lt hlt'] at hm; exact hj0 hm
          · have : j % P = (j - P) % P := by
              conv_lhs => rw [show j = (j - P) + 1 * P by omega]
              rw [Nat.add_mul_mod_self_right]
            rw [this, Nat.mod_eq_of_lt (by omega)] at hm; exact hj1 (by omega)
      by_cases hc : (j < 2 * P ∧ j % P < pref.length)
      · rw [if_pos hc, if_pos (hiff.1 hc)]
      · rw [if_neg hc, if_neg (fun h' => hc (hiff.2 h'))]
  case vc11.step.post.success.isTrue =>
    rename_i rm _ hrm g _ hg info _ hinfo bo _ _ k1 hcont hlt h21 _ pref cur suff hsplit mid _ _ k2 hmid _ r hne k hpost _
    simp +zetaDelta only [decide_eq_true_eq] at hlt h21 hmid hsplit hcont hpost ⊢
    have hv := hval_eq a h hn (by omega)
    try simp only [hv] at hlt h21 hsplit ⊢
    obtain ⟨hs, hVb, h0, hle, hH, hk1⟩ := hcont
    obtain ⟨hsm, hVm, hVr, hrot, hvalm, hkm⟩ := hmid
    obtain ⟨hsa, hVa, hvala, hka⟩ := hpost
    have hl1 : bo.2 = 1 := by simpa using h21
    have hc1 := range_cursor hsplit
    have hpl1 := range_prefix_length hsplit
    have hs0 : (Cpp.shl 1 (bo.2 - 1) - 0).toNat = 1 := by rw [hl1]; rfl
    rw [hs0] at hpl1
    have hc0 : pref.length = 0 := by omega
    have hcur : cur = 0 := by omega
    exfalso
    simp +zetaDelta only [decide_eq_true_eq, hcur, hl1] at hne
    exact hne (by unfold Cpp.shl; simp)
  case vc12.step.post.success.isFalse =>
    rename_i rm _ hrm g _ hg info _ hinfo bo _ _ k1 hcont hlt h21 _ pref cur suff hsplit mid _ _ k2 hmid _ r hne k hpost
    simp +zetaDelta only [decide_eq_true_eq] at hlt h21 hmid hsplit hcont hpost ⊢
    have hv := hval_eq a h hn (by omega)
    try simp only [hv] at hlt h21 hsplit ⊢
    obtain ⟨hs, hVb, h0, hle, hH, hk1⟩ := hcont
    obtain ⟨hsm, hVm, hVr, hrot, hvalm, hkm⟩ := hmid
    obtain ⟨hsa, hVa, hvala, hka⟩ := hpost
    have hl1 : bo.2 = 1 := by simpa using h21
    have hc1 := range_cursor hsplit
    have hpl1 := range_prefix_length hsplit
    have hs0 : (Cpp.shl 1 (bo.2 - 1) - 0).toNat = 1 := by rw [hl1]; rfl
    rw [hs0] at hpl1
    have hc0 : pref.length = 0 := by omega
    have hcur : cur = 0 := by omega
    have hb1 : bo.2.toNat = 1 := by omega
    simp only [hb1, hc0] at hvala hka hkm ⊢
    have hpr : (Cpp.shl 1 ((h : Int) - bo.2) - 0).toNat = 2 ^ (h - 1) := by
      unfold Cpp.shl; rw [one_mul, sub_zero, show ((h : Int) - bo.2) = ((h - 1 : Nat) : Int) by omega,
        Int.toNat_pow_of_nonneg (by norm_num)]; rfl
    simp only [range_length, hpr] at hvala hka
    simp only [List.length_append, List.length_singleton, Nat.zero_add, Nat.one_mul]
    simp only [hv, hpr] at hvala hka
    rw [hc0]
    refine ⟨hsa, hVa, hVr, fun hc => by omega, fun j hj => ?_, by omega⟩
    rw [hvala j hj]
    simp only [Nat.zero_mul, Nat.not_lt_zero, false_or, Nat.zero_le, true_and, Nat.sub_zero, Nat.zero_add, Nat.one_mul]
    by_cases hjc : j < 2 * 2 ^ (h - 1)
    · rw [if_pos ⟨hjc, Nat.mod_lt _ (Nat.two_pow_pos _)⟩, if_pos hjc]
    · rw [if_neg (fun h' => hjc h'.1), if_neg hjc]
  case vc15.step.isFalse.isTrue.post.success =>
    rename_i rm _ hrm g _ hg info _ hinfo bo _ _ k1 hcont hlt h21 _ r _ _ k hpost
    simp +zetaDelta only [decide_eq_true_eq] at hlt h21 hpost hcont ⊢
    have hv := hval_eq a h hn (by omega)
    try simp only [hv] at hlt h21
    obtain ⟨hs, hVb, h0, hle, hH, hk1⟩ := hcont
    obtain ⟨hsa, hVa, hVr, _, hvala, hka⟩ := hpost
    have hl1 : bo.2 = 1 := by simpa using h21
    have hb1 : bo.2.toNat = 1 := by omega
    have hs0 : (Cpp.shl 1 (bo.2 - 1) - 0).toNat = 1 := by rw [hl1]; rfl
    simp only [range_length, hs0, hb1] at hvala hka hH ⊢
    obtain ⟨hg1, hg2, hpr, _⟩ := hg
    rw [hrm.1, hmsig] at hg2 hpr
    simp only [Int.toNat_natCast] at hpr
    have hgz : ((g : Int) : ZMod m.toNat) ≠ 0 := by
      have : ((g : Int) : ZMod m.toNat) = ((g.toNat : Nat) : ZMod m.toNat) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
      rw [this]; exact zmod_ne_zero _ _ (by omega) (by omega)
    have hodd : m.toNat % 2 = 1 := by
      rcases hfp.out.eq_two_or_odd with h' | h'
      · exfalso; have : countrZero 32 (m - 1).toNat = 0 := by rw [hme, h']; rfl
        omega
      · exact h'
    have hm1 := om_one m.toNat g hgz hpr (by omega) hodd
    have hh1 : 1 ≤ h := by omega
    have hst := istage2 m.toNat g hgz (countrZero 32 (m - 1).toNat) 0 (2 ^ (h - 1)) hRd (by omega) hm1
      (by positivity) (fun j => z bo.1[j]!) (fun j => z r.1[j]!) Pol (2 ^ (h - 1))
      (fun s hs' => hH s hs')
      (fun j hj => by
        have hjn : j < a.size := by rw [hn, show h = h - 1 + 1 by omega, pow_succ]; simp at hj; omega
        rw [hvala j hjn, if_pos (by simpa using hj)])
    refine ⟨⟨hsa, hVa, by omega, by omega, fun s hs' => ?_, ?_⟩, by omega⟩
    · have hl0 : (bo.2 - 1).toNat = 0 := by omega
      rw [hl0] at hs' ⊢
      simp at hs'
      subst hs'
      have := hst 0 (by norm_num)
      have e2 : 2 * 2 ^ (h - 1) = 2 ^ h := by rw [← pow_succ']; congr 1; omega
      have e2z : (2 : ZMod m.toNat) * 2 ^ (h - 1) = 2 ^ h := by rw [← pow_succ']; congr 1; omega
      simp only [Nat.zero_mul, e2] at this
      simp only [Nat.sub_zero, Nat.zero_mul]
      intro y hy
      have := this y hy
      rw [this, e2z]
    · have hl0 : (bo.2 - 1).toNat = 0 := by omega
      rw [hl0]
      have hn2 : a.size = 2 * 2 ^ (h - 1) := by rw [hn, ← pow_succ']; congr 1; omega
      have e : (4 * a.size + 4) * h = (4 * a.size + 4) * (h - 1) + (4 * a.size + 4) := by
        obtain ⟨q, hq⟩ : ∃ q, h = q + 1 := ⟨h - 1, by omega⟩
        rw [hq, Nat.add_sub_cancel]; ring
      simp only [Nat.sub_zero]
      rw [hb1] at hk1
      omega
  case inv3 =>
    rename_i g _ _ _ _ _ bo _ _ k1 _ _ _ _ _
    exact ⇓⟨xs, st⟩ k => ⌜st.1.size = a.size ∧ (∀ i, i < a.size → V st.1[i]!) ∧ V st.2 ∧
      (xs.prefix.length < 2 ^ (bo.2.toNat - 2) →
        z st.2 = (om m.toNat g bo.2.toNat ^ rev (bo.2.toNat - 2) xs.prefix.length)⁻¹) ∧
      (∀ j, j < a.size → z st.1[j]! = if j < xs.prefix.length * (4 * 2 ^ (h - bo.2.toNat)) then
        inew4 (fun j => z bo.1[j]!) (2 ^ (h - bo.2.toNat)) (fun s => (om m.toNat g bo.2.toNat ^ rev (bo.2.toNat - 2) s)⁻¹) (om m.toNat g 2)⁻¹ j else z bo.1[j]!) ∧
      k ≤ k1 + 1 + xs.prefix.length * (16 * 2 ^ (h - bo.2.toNat) + 3)⌝
  case inv4 =>
    rename_i g _ _ _ _ _ bo _ _ _ _ _ _ _ _ pref _ _ _ _ _ _ k2 _ _ _ _
    exact ⇓⟨xs, arr⟩ k => ⌜arr.size = a.size ∧ (∀ i, i < a.size → V arr[i]!) ∧
      (∀ j, j < a.size → z arr[j]! = if j < pref.length * (4 * 2 ^ (h - bo.2.toNat)) ∨
          (pref.length * (4 * 2 ^ (h - bo.2.toNat)) ≤ j ∧ j < (pref.length + 1) * (4 * 2 ^ (h - bo.2.toNat)) ∧
            (j - pref.length * (4 * 2 ^ (h - bo.2.toNat))) % 2 ^ (h - bo.2.toNat) < xs.prefix.length) then
        inew4 (fun j => z bo.1[j]!) (2 ^ (h - bo.2.toNat)) (fun s => (om m.toNat g bo.2.toNat ^ rev (bo.2.toNat - 2) s)⁻¹) (om m.toNat g 2)⁻¹ j else z bo.1[j]!) ∧
      k ≤ k2 + 1 + 16 * xs.prefix.length⌝
  case vc22.step.isFalse.isFalse.pre =>
    rename_i g _ hg info _ hinfo bo _ _ k1 hcont hlt h21 _ _
    obtain ⟨hs, hVb, _, _, _, _⟩ := hcont
    refine ⟨hs, hVb, one_spec.1, fun _ => by simp [rev_zero, one_spec.2], fun j hj => by simp +zetaDelta, by simp⟩
  case vc18.step.pre =>
    rename_i g _ _ _ _ _ bo _ _ _ _ _ _ _ _ pref _ _ _ mid _ _ k2 hmid _ _ _
    obtain ⟨hs, hVb, _, _, hval, _⟩ := hmid
    refine ⟨hs, hVb, fun j hj => ?_, by simp⟩
    rw [hval j hj]
    by_cases hjc : j < pref.length * (4 * 2 ^ (h - bo.2.toNat))
    · rw [if_pos hjc, if_pos (Or.inl hjc)]
    · rw [if_neg hjc, if_neg (by simp; omega)]
  case vc21.step.post.except => trivial
  case vc24.step.isFalse.isFalse.post.except => trivial
  case vc19.step.post.success.isTrue =>
    rename_i rm _ hrm g _ hg info _ hinfo bo _ _ k1 hcont hlt h21 _ _ pref cur suff hsplit mid _ _ k2 hmid _ _ _ r hne k hpost _
    simp +zetaDelta only [decide_eq_true_eq, Bool.not_eq_true, decide_eq_false_iff_not] at hlt h21 hpost hmid hsplit hcont ⊢
    have hv := hval_eq a h hn (by omega)
    try simp only [hv] at hlt h21 hsplit hpost ⊢
    obtain ⟨hs, hVb, h0, hle, hH, hk1⟩ := hcont
    obtain ⟨hsm, hVm, hVr, hrot, hvalm, hkm⟩ := hmid
    obtain ⟨hsa, hVa, hvala, hka⟩ := hpost
    have hL2 : 2 ≤ bo.2.toNat := by simp only [Bool.not_eq_false', decide_eq_true_eq] at hlt; omega
    obtain ⟨P, hPdef⟩ : ∃ P, P = 2 ^ (h - bo.2.toNat) := ⟨_, rfl⟩
    simp only [← hPdef] at hvala hvalm hkm ⊢
    have hP0 : 0 < P := by rw [hPdef]; positivity
    have hpP : Cpp.shl 1 ((h : Int) - bo.2) = (P : Int) := by
      unfold Cpp.shl; rw [one_mul, show ((h : Int) - bo.2).toNat = h - bo.2.toNat by omega, hPdef]; push_cast; rfl
    have hc1 := range_cursor hsplit
    have hpl1 := range_prefix_length hsplit
    have h2L : ((Cpp.shl 1 (bo.2 - 2) - 0).toNat) = 2 ^ (bo.2.toNat - 2) := by
      unfold Cpp.shl; rw [one_mul, sub_zero, show bo.2 - 2 = ((bo.2.toNat - 2 : Nat) : Int) by omega,
        Int.toNat_pow_of_nonneg (by norm_num)]; rfl
    rw [h2L] at hpl1
    simp only [hpP, range_length, sub_zero, Int.toNat_natCast] at hvala hka
    try simp only [Int.toNat_one, List.length_append, List.length_singleton]
    have hvals : ∀ j, j < a.size → z r[j]! = if j < (pref.length + 1) * (4 * P) then
        inew4 (fun j => z bo.1[j]!) P (fun s => (om m.toNat g bo.2.toNat ^ rev (bo.2.toNat - 2) s)⁻¹) (om m.toNat g 2)⁻¹ j else z bo.1[j]! := by
      intro j hj
      rw [hvala j hj]
      by_cases hjc : j < (pref.length + 1) * (4 * P)
      · rw [if_pos hjc, if_pos (by
          by_cases hj1 : j < pref.length * (4 * P)
          · exact Or.inl hj1
          · exact Or.inr ⟨by omega, hjc, Nat.mod_lt _ hP0⟩)]
      · rw [if_neg hjc, if_neg (by
          intro hc; rcases hc with hc | ⟨_, hc, _⟩
          · have : pref.length * (4 * P) ≤ (pref.length + 1) * (4 * P) := Nat.mul_le_mul_right _ (by omega)
            omega
          · omega)]
    have e : (pref.length + 1) * (16 * P + 3) = pref.length * (16 * P + 3) + (16 * P + 3) := by ring
    obtain ⟨hg1, hg2, hpr, _⟩ := hg
    have hcn : cur + 1 ≠ Cpp.shl 1 (bo.2 - 2) := by simpa using hne
    have hclt : pref.length + 1 < 2 ^ (bo.2.toNat - 2) := by
      unfold Cpp.shl at hcn
      rw [show bo.2 - 2 = ((bo.2.toNat - 2 : Nat) : Int) by omega] at hcn
      have : ((2 : Int) ^ (bo.2.toNat - 2 : Nat)) = ((2 ^ (bo.2.toNat - 2) : Nat) : Int) := by push_cast; rfl
      simp only [Int.toNat_natCast] at hcn
      omega
    obtain ⟨_, hk⟩ := rev_succ (bo.2.toNat - 2) pref.length hclt
    have hctz := ctz_not cur (by omega) (by
      have : 2 ^ (bo.2.toNat - 2) ≤ 2 ^ 30 := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega)
    rw [hctz, hc1] at *
    simp only [zero_add, Int.toNat_natCast] at *
    have hkR : tz1 pref.length < countrZero 32 (m - 1).toNat - 2 := by omega
    obtain ⟨_, _, hVq, hzq⟩ := hinfo.1.rate3 (tz1 pref.length) hkR
    have hgz : ((g : Int) : ZMod m.toNat) ≠ 0 := by
      have : ((g : Int) : ZMod m.toNat) = ((g.toNat : Nat) : ZMod m.toNat) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
      rw [this]; rw [hrm.1, hmsig] at hg2; exact zmod_ne_zero _ _ (by omega) (by omega)
    rw [get_natCast]
    obtain ⟨hVmq, hzmq⟩ := mul_spec mid.2 info.irate3[tz1 pref.length]!
    refine ⟨hsa, hVa, hVmq, fun hc => ?_, hvals, by omega⟩
    rw [hzmq, hrot (by omega), hzq]
    have := twiddle_succ m.toNat g hgz (countrZero 32 (m - 1).toNat) (bo.2.toNat - 2) pref.length 2 hRd
      (by omega) hc
    rw [show bo.2.toNat - 2 + 2 = bo.2.toNat by omega] at this
    rw [this, mul_inv, mul_inv, inv_inv]
    try ring
  case vc20.step.post.success.isFalse =>
    rename_i rm _ hrm g _ hg info _ hinfo bo _ _ k1 hcont hlt h21 _ _ pref cur suff hsplit mid _ _ k2 hmid _ _ _ r hne k hpost
    simp +zetaDelta only [decide_eq_true_eq, Bool.not_eq_true, decide_eq_false_iff_not] at hlt h21 hpost hmid hsplit hcont ⊢
    have hv := hval_eq a h hn (by omega)
    try simp only [hv] at hlt h21 hsplit hpost ⊢
    obtain ⟨hs, hVb, h0, hle, hH, hk1⟩ := hcont
    obtain ⟨hsm, hVm, hVr, hrot, hvalm, hkm⟩ := hmid
    obtain ⟨hsa, hVa, hvala, hka⟩ := hpost
    have hL2 : 2 ≤ bo.2.toNat := by simp only [Bool.not_eq_false', decide_eq_true_eq] at hlt; omega
    obtain ⟨P, hPdef⟩ : ∃ P, P = 2 ^ (h - bo.2.toNat) := ⟨_, rfl⟩
    simp only [← hPdef] at hvala hvalm hkm ⊢
    have hP0 : 0 < P := by rw [hPdef]; positivity
    have hpP : Cpp.shl 1 ((h : Int) - bo.2) = (P : Int) := by
      unfold Cpp.shl; rw [one_mul, show ((h : Int) - bo.2).toNat = h - bo.2.toNat by omega, hPdef]; push_cast; rfl
    have hc1 := range_cursor hsplit
    have hpl1 := range_prefix_length hsplit
    have h2L : ((Cpp.shl 1 (bo.2 - 2) - 0).toNat) = 2 ^ (bo.2.toNat - 2) := by
      unfold Cpp.shl; rw [one_mul, sub_zero, show bo.2 - 2 = ((bo.2.toNat - 2 : Nat) : Int) by omega,
        Int.toNat_pow_of_nonneg (by norm_num)]; rfl
    rw [h2L] at hpl1
    simp only [hpP, range_length, sub_zero, Int.toNat_natCast] at hvala hka
    try simp only [Int.toNat_one, List.length_append, List.length_singleton]
    have hvals : ∀ j, j < a.size → z r[j]! = if j < (pref.length + 1) * (4 * P) then
        inew4 (fun j => z bo.1[j]!) P (fun s => (om m.toNat g bo.2.toNat ^ rev (bo.2.toNat - 2) s)⁻¹) (om m.toNat g 2)⁻¹ j else z bo.1[j]! := by
      intro j hj
      rw [hvala j hj]
      by_cases hjc : j < (pref.length + 1) * (4 * P)
      · rw [if_pos hjc, if_pos (by
          by_cases hj1 : j < pref.length * (4 * P)
          · exact Or.inl hj1
          · exact Or.inr ⟨by omega, hjc, Nat.mod_lt _ hP0⟩)]
      · rw [if_neg hjc, if_neg (by
          intro hc; rcases hc with hc | ⟨_, hc, _⟩
          · have : pref.length * (4 * P) ≤ (pref.length + 1) * (4 * P) := Nat.mul_le_mul_right _ (by omega)
            omega
          · omega)]
    have e : (pref.length + 1) * (16 * P + 3) = pref.length * (16 * P + 3) + (16 * P + 3) := by ring
    have hcn : cur + 1 = Cpp.shl 1 (bo.2 - 2) := by simpa using hne
    have hceq : pref.length + 1 = 2 ^ (bo.2.toNat - 2) := by
      unfold Cpp.shl at hcn
      rw [show bo.2 - 2 = ((bo.2.toNat - 2 : Nat) : Int) by omega] at hcn
      simp only [Int.toNat_natCast] at hcn
      have : ((2 : Int) ^ (bo.2.toNat - 2 : Nat)) = ((2 ^ (bo.2.toNat - 2) : Nat) : Int) := by push_cast; rfl
      omega
    refine ⟨hsa, hVa, hVr, fun hc => by omega, hvals, by omega⟩
  case vc23.step.isFalse.isFalse.post.success =>
    rename_i rm _ hrm g _ hg info _ hinfo bo _ _ k1 hcont hlt h21 _ _ r _ _ k hpost
    simp +zetaDelta only [decide_eq_true_eq, Bool.not_eq_true, decide_eq_false_iff_not] at hlt h21 hpost hcont ⊢
    have hv := hval_eq a h hn (by omega)
    try simp only [hv] at hlt h21
    obtain ⟨hs, hVb, h0, hle, hH, hk1⟩ := hcont
    obtain ⟨hsa, hVa, hVr, _, hvala, hka⟩ := hpost
    have hL2 : 2 ≤ bo.2.toNat := by simp only [Bool.not_eq_false', decide_eq_true_eq] at hlt; omega
    obtain ⟨P, hPdef⟩ : ∃ P, P = 2 ^ (h - bo.2.toNat) := ⟨_, rfl⟩
    simp only [← hPdef] at hvala hka hH ⊢
    have hP0 : 0 < P := by rw [hPdef]; positivity
    have h2L : ((Cpp.shl 1 (bo.2 - 2) - 0).toNat) = 2 ^ (bo.2.toNat - 2) := by
      unfold Cpp.shl; rw [one_mul, sub_zero, show bo.2 - 2 = ((bo.2.toNat - 2 : Nat) : Int) by omega,
        Int.toNat_pow_of_nonneg (by norm_num)]; rfl
    simp only [range_length, h2L] at hvala hka
    obtain ⟨hg1, hg2, hpr, _⟩ := hg
    rw [hrm.1, hmsig] at hg2 hpr
    simp only [Int.toNat_natCast] at hpr
    have hgz : ((g : Int) : ZMod m.toNat) ≠ 0 := by
      have : ((g : Int) : ZMod m.toNat) = ((g.toNat : Nat) : ZMod m.toNat) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
      rw [this]; exact zmod_ne_zero _ _ (by omega) (by omega)
    have hodd : m.toNat % 2 = 1 := by
      rcases hfp.out.eq_two_or_odd with h' | h'
      · exfalso; have : countrZero 32 (m - 1).toNat = 0 := by rw [hme, h']; rfl
        omega
      · exact h'
    have hm1 := om_one m.toNat g hgz hpr (by omega) hodd
    have hnP : a.size = 2 ^ (bo.2.toNat - 2) * (4 * P) := by
      rw [hn, hPdef, show (4 : Nat) = 2 ^ 2 by norm_num, ← pow_add, ← pow_add]; congr 1; omega
    have hlvl : bo.2.toNat - 2 + 2 = bo.2.toNat := by omega
    have hst := istage4 m.toNat g hgz (countrZero 32 (m - 1).toNat) (bo.2.toNat - 2) P hRd (by omega) hm1 hP0
      (fun j => z bo.1[j]!) (fun j => z r.1[j]!) Pol (2 ^ (h - bo.2.toNat))
      (fun s hs' => by rw [hlvl] at hs' ⊢; exact hH s hs')
      (fun j hj => by
        rw [hvala j (by omega), if_pos hj, hlvl])
    have hlen : (bo.2 - 2).toNat = bo.2.toNat - 2 := by omega
    refine ⟨⟨hsa, hVa, by omega, by omega, fun s hs' => ?_, ?_⟩, by omega⟩
    · rw [hlen] at hs' ⊢
      rw [show h - (bo.2.toNat - 2) = h - bo.2.toNat + 2 by omega, pow_add, ← hPdef,
        show P * 2 ^ 2 = 4 * P by ring]
      have := hst s hs'
      intro y hy
      rw [this y hy]
      push_cast
      ring
    · rw [hlen]
      have e1 : 2 ^ (bo.2.toNat - 2) * (16 * P + 3) = 16 * (2 ^ (bo.2.toNat - 2) * P) + 3 * 2 ^ (bo.2.toNat - 2) := by ring
      have e2 : 2 ^ (bo.2.toNat - 2) * (4 * P) = 4 * (2 ^ (bo.2.toNat - 2) * P) := by ring
      have e3 : 2 ^ (bo.2.toNat - 2) ≤ 2 ^ (bo.2.toNat - 2) * P := Nat.le_mul_of_pos_right _ hP0
      have e4 : (4 * a.size + 4) * (h - (bo.2.toNat - 2)) = (4 * a.size + 4) * (h - bo.2.toNat) + 2 * (4 * a.size + 4) := by
        rw [show h - (bo.2.toNat - 2) = (h - bo.2.toNat) + 2 by omega]; ring
      omega
  case vc26.post.success.post.success.post.success.post.success =>
    rename_i k0 hk0 _ _ rm k3 hrm g k2 hg info k1 hinfo r _ k hdone
    obtain ⟨hs, hVr, _, hval, hk⟩ := hdone
    obtain ⟨hrm1, hk3⟩ := hrm
    obtain ⟨hg1, hg2, hpr, hmin, hk2⟩ := hg
    rw [hrm1, hmsig] at hg2 hpr hmin hk2
    simp only [Int.toNat_natCast] at hpr hmin hk2
    refine ⟨hs, hVr, hval, ?_⟩
    have := hinfo.2
    omega
  case vc17.step.post.success.post.success.post.success.post.success.post.success.post.success.post.success.post.success.post.success.post.success.post.success.post.success.post.success.post.success.post.success =>
    rename_i rm _ hrm g _ hg info _ hinfo bo _ _ k1 hcont hlt h21 _ _ pref1 cur1 suff1 hsplit1 mid _ _ k2 hmid _ _ _ pref cur suff hsplit arr k hinv q14 _ t14 e14 q13 _ t13 e13 q12 _ t12 e12 q11 _ t11 e11 q10 t10 e10 q9 t9 e9 q8 _ _ t8 e8 q7 t7 e7 q6 _ t6 e6 q5 t5 e5 q4 t4 e4 q3 _ t3 e3 q2 t2 e2 q1 t1 e1 q0 _ t0 e0
    obtain ⟨hrm1, _⟩ := hrm
    subst rm
    obtain ⟨f14, g14⟩ := e14; subst q14
    obtain ⟨f13, g13⟩ := e13; subst q13
    obtain ⟨f12, g12⟩ := e12; subst q12
    obtain ⟨f11, g11⟩ := e11; subst q11
    obtain ⟨f10, g10⟩ := e10; subst q10
    obtain ⟨f9, g9⟩ := e9; subst q9
    obtain ⟨f8, g8⟩ := e8; subst q8
    obtain ⟨f7, g7⟩ := e7; subst q7
    obtain ⟨f6, g6⟩ := e6; subst q6
    obtain ⟨f5, g5⟩ := e5; subst q5
    obtain ⟨f4, g4⟩ := e4; subst q4
    obtain ⟨f3, g3⟩ := e3; subst q3
    obtain ⟨f2, g2⟩ := e2; subst q2
    obtain ⟨f1, g1⟩ := e1; subst q1
    obtain ⟨f0, g0⟩ := e0; subst q0
    simp +zetaDelta only [decide_eq_true_eq, Bool.not_eq_true, decide_eq_false_iff_not] at hlt h21 hinv hmid hsplit hsplit1 hcont ⊢
    have hv := hval_eq a h hn (by omega)
    try simp only [hv] at hlt h21 hsplit hsplit1 ⊢
    obtain ⟨hs, hVb, h0, hle, hH, hk1⟩ := hcont
    obtain ⟨hsm, hVm, hVr, hrot, hvalm, hkm⟩ := hmid
    obtain ⟨hsa, hVa, hvala, hka⟩ := hinv
    have hL2 : 2 ≤ bo.2.toNat := by simp only [Bool.not_eq_false', decide_eq_true_eq] at hlt; omega
    obtain ⟨hg1, hg2, hpr, _⟩ := hg
    obtain ⟨P, hPdef⟩ : ∃ P, P = 2 ^ (h - bo.2.toNat) := ⟨_, rfl⟩
    simp only [← hPdef] at hvala hvalm hka hkm ⊢
    have hP0 : 0 < P := by rw [hPdef]; positivity
    have hpP : Cpp.shl 1 ((h : Int) - bo.2) = (P : Int) := by
      unfold Cpp.shl; rw [one_mul, show ((h : Int) - bo.2).toNat = h - bo.2.toNat by omega, hPdef]; push_cast; rfl
    have h4P : 2 ^ (h - bo.2.toNat + 2) = 4 * P := by rw [hPdef, pow_add]; ring
    have hc1 := range_cursor hsplit1
    have hpl1 := range_prefix_length hsplit1
    simp only [hpP] at hsplit
    have hc0 := range_cursor hsplit
    have hpl0 := range_prefix_length hsplit
    simp only [sub_zero, Int.toNat_natCast, zero_add] at hpl0 hc0 hc1
    have h2L : ((Cpp.shl 1 (bo.2 - 2) - 0).toNat) = 2 ^ (bo.2.toNat - 2) := by
      unfold Cpp.shl; rw [one_mul, sub_zero, show bo.2 - 2 = ((bo.2.toNat - 2 : Nat) : Int) by omega,
        Int.toNat_pow_of_nonneg (by norm_num)]; rfl
    rw [h2L] at hpl1
    have hoff : Cpp.shl cur1 ((h : Int) - bo.2 + 2) = ((pref1.length * (4 * P) : Nat) : Int) := by
      have h4Pi : (2 : Int) ^ (h - bo.2.toNat + 2) = 4 * (P : Int) := by exact_mod_cast h4P
      unfold Cpp.shl; rw [show ((h : Int) - bo.2 + 2).toNat = h - bo.2.toNat + 2 by omega, h4Pi, hc1]; push_cast; ring
    have hblk : (pref1.length + 1) * (4 * P) ≤ a.size := by
      rw [hn, show h = (bo.2.toNat - 2) + 2 + (h - bo.2.toNat) by omega, pow_add, pow_add, ← hPdef]
      have : pref1.length + 1 ≤ 2 ^ (bo.2.toNat - 2) := by omega
      calc (pref1.length + 1) * (4 * P) ≤ 2 ^ (bo.2.toNat - 2) * (4 * P) := Nat.mul_le_mul_right _ this
        _ = 2 ^ (bo.2.toNat - 2) * 2 ^ 2 * P := by ring
    simp only [hpP, hoff, hc0]
    obtain ⟨B, hB⟩ : ∃ B, B = pref1.length * (4 * P) := ⟨_, rfl⟩
    have hblk' : B + 4 * P ≤ a.size := by
      have := hblk; rw [show (pref1.length + 1) * (4 * P) = pref1.length * (4 * P) + 4 * P by ring] at this; omega
    rw [← hB]
    have e3 : (pref.length : Int) + (B : Int) + 3 * (P : Int) = ((B + 3 * P + pref.length : Nat) : Int) := by push_cast; ring
    have e2 : (pref.length : Int) + (B : Int) + 2 * (P : Int) = ((B + 2 * P + pref.length : Nat) : Int) := by push_cast; ring
    have e1 : (pref.length : Int) + (B : Int) + 1 * (P : Int) = ((B + P + pref.length : Nat) : Int) := by push_cast; ring
    have e0' : (pref.length : Int) + (B : Int) + 0 * (P : Int) = ((B + pref.length : Nat) : Int) := by push_cast; ring
    have e0 : (pref.length : Int) + (B : Int) = ((B + pref.length : Nat) : Int) := by push_cast; ring
    rw [e3, e2, e1, e0', e0]
    simp only [get_natCast]
    have hroot2 := hinfo.1.root 2 (by omega)
    have him2 : get info.iroot 2 = info.iroot[2]! := rfl
    rw [him2]
    have hRc : pref1.length < 2 ^ (bo.2.toNat - 2) := by omega
    obtain ⟨hVr2, hzr2⟩ := mul_spec mid.2 mid.2
    obtain ⟨hVr3, hzr3⟩ := mul_spec (mid.2 * mid.2) mid.2
    have hlt3 : B + 3 * P + pref.length < a.size := by omega
    have L4 := ilazy4 arr[B + pref.length]! arr[B + P + pref.length]! arr[B + 2 * P + pref.length]!
      arr[B + 3 * P + pref.length]! mid.2 (mid.2 * mid.2) (mid.2 * mid.2 * mid.2) info.iroot[2]!
      (hVa _ (by omega)) (hVa _ (by omega)) (hVa _ (by omega)) (hVa _ (by omega)) hVr hVr2 hVr3 hroot2.2.2.1 hm31
    simp only at L4
    obtain ⟨⟨hV0, hz0⟩, ⟨hV1, hz1⟩, ⟨hV2, hz2⟩, ⟨hV3, hz3⟩⟩ := L4
    have hiP : pref.length < P := by omega
    have hzrot : z mid.2 = (om m.toNat g bo.2.toNat ^ rev (bo.2.toNat - 2) pref1.length)⁻¹ := hrot hRc
    have hz2' : z (mid.2 * mid.2) = ((om m.toNat g bo.2.toNat ^ rev (bo.2.toNat - 2) pref1.length)⁻¹) ^ 2 := by
      rw [hzr2, hzrot, sq]
    have hz3' : z (mid.2 * mid.2 * mid.2) = ((om m.toNat g bo.2.toNat ^ rev (bo.2.toNat - 2) pref1.length)⁻¹) ^ 3 := by
      rw [hzr3, hz2', hzrot]; ring
    have hiroot : z info.iroot[2]! = (om m.toNat g 2)⁻¹ := hroot2.2.2.2
    have hunp : ∀ q, q < 4 → z arr[B + q * P + pref.length]! = z bo.1[B + q * P + pref.length]! := by
      intro q hq
      have hqP : q * P ≤ 3 * P := Nat.mul_le_mul_right _ (by omega)
      rw [hvala _ (by omega), if_neg]
      rintro (h' | ⟨_, _, h'⟩)
      · rw [hB] at h'; omega
      · rw [← hB, show B + q * P + pref.length - B = q * P + pref.length by omega,
          Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hiP] at h'
        omega
    have hO0 := hunp 0 (by norm_num)
    have hO1 := hunp 1 (by norm_num)
    have hO2 := hunp 2 (by norm_num)
    have hO3 := hunp 3 (by norm_num)
    simp only [Nat.zero_mul, Nat.add_zero, Nat.one_mul] at hO0 hO1
    have gs : ∀ (v : Array (cp.ModInt m)) (n : Nat) (w : cp.ModInt m) (j : Nat), n < v.size →
        (Cpp.set v (n : Int) w)[j]! = if j = n then w else v[j]! := by
      intro v n w j hn'; rw [getElemBang_set _ _ _ _ (by simpa using hn')]; simp
    have hmem := fun j => block_mem B P pref.length j hP0
    simp only [List.length_append, List.length_singleton]
    refine ⟨by simp [hsa], fun i hi => ?_, fun j hj => ?_, by omega⟩
    · rw [gs _ _ _ _ (by simp [hsa]; omega), gs _ _ _ _ (by simp [hsa]; omega), gs _ _ _ _ (by simp [hsa]; omega),
        gs _ _ _ _ (by simp [hsa]; omega)]
      split_ifs
      · exact hV3
      · exact hV2
      · exact hV1
      · exact hV0
      · exact hVa i hi
    · rw [gs _ _ _ _ (by simp [hsa]; omega), gs _ _ _ _ (by simp [hsa]; omega), gs _ _ _ _ (by simp [hsa]; omega),
        gs _ _ _ _ (by simp [hsa]; omega)]
      have hc4 : (pref1.length + 1) * (4 * P) = B + 4 * P := by rw [hB]; ring
      rw [hc4]
      have hcond : ∀ q, q < 4 → (B + q * P + pref.length < B ∨
          B ≤ B + q * P + pref.length ∧ B + q * P + pref.length < B + 4 * P ∧
          (B + q * P + pref.length - B) % P < pref.length + 1) := by
        intro q hq
        right
        have hqP : q * P ≤ 3 * P := Nat.mul_le_mul_right _ (by omega)
        refine ⟨by omega, by omega, ?_⟩
        rw [show B + q * P + pref.length - B = q * P + pref.length by omega, Nat.mul_comm, Nat.mul_add_mod,
          Nat.mod_eq_of_lt hiP]
        omega
      have hBq : B = pref1.length * (4 * P) := hB
      have key : ∀ q, q < 4 → inew4 (fun j => z bo.1[j]!) P (fun s => (om m.toNat g bo.2.toNat ^ rev (bo.2.toNat - 2) s)⁻¹) (om m.toNat g 2)⁻¹ (B + q * P + pref.length) =
          let a0 := z bo.1[B + pref.length]!
          let a1 := z bo.1[B + P + pref.length]!
          let a2 := z bo.1[B + 2 * P + pref.length]!
          let a3 := z bo.1[B + 3 * P + pref.length]!
          let e := (om m.toNat g bo.2.toNat ^ rev (bo.2.toNat - 2) pref1.length)⁻¹
          if q = 0 then a0 + a1 + a2 + a3
          else if q = 1 then (a0 - a1 + (a2 - a3) * (om m.toNat g 2)⁻¹) * e
          else if q = 2 then (a0 + a1 - a2 - a3) * e ^ 2
          else (a0 - a1 - (a2 - a3) * (om m.toNat g 2)⁻¹) * e ^ 3 := by
        intro q hq; rw [hBq]; exact inew4_at _ P _ _ pref1.length q pref.length hP0 hq hiP
      by_cases h3 : j = B + 3 * P + pref.length
      · rw [if_pos h3]; subst h3
        rw [if_pos (hcond 3 (by norm_num)), key 3 (by norm_num)]
        simp only
        rw [hz3, hz3', hiroot, hO0, hO1, hO2, hO3]
        simp
      rw [if_neg h3]
      by_cases h2 : j = B + 2 * P + pref.length
      · rw [if_pos h2]; subst h2
        rw [if_pos (hcond 2 (by norm_num)), key 2 (by norm_num)]
        simp only
        rw [hz2, hz2', hO0, hO1, hO2, hO3]
        simp
      rw [if_neg h2]
      by_cases h1 : j = B + P + pref.length
      · rw [if_pos h1]; subst h1
        have hc := hcond 1 (by norm_num); rw [Nat.one_mul] at hc
        have hk := key 1 (by norm_num); rw [Nat.one_mul] at hk
        rw [if_pos hc, hk]
        simp only
        rw [hz1, hzrot, hiroot, hO0, hO1, hO2, hO3]
        simp
      rw [if_neg h1]
      by_cases h0 : j = B + pref.length
      · rw [if_pos h0]; subst h0
        have hc := hcond 0 (by norm_num); rw [Nat.zero_mul, Nat.add_zero] at hc
        have hk := key 0 (by norm_num); simp only [Nat.zero_mul, Nat.add_zero] at hk
        rw [if_pos hc, hk]
        try simp only
        rw [hz0, hO0, hO1, hO2, hO3]
        simp
      rw [if_neg h0, hvala j hj, ← hBq, hc4]
      have hiff : (j < B ∨ B ≤ j ∧ j < B + 4 * P ∧ (j - B) % P < pref.length) ↔
          (j < B ∨ B ≤ j ∧ j < B + 4 * P ∧ (j - B) % P < pref.length + 1) := by
        constructor
        · rintro (h' | ⟨h1', h2', h3'⟩)
          · exact Or.inl h'
          · exact Or.inr ⟨h1', h2', by omega⟩
        · rintro (h' | ⟨h1', h2', h3'⟩)
          · exact Or.inl h'
          · refine Or.inr ⟨h1', h2', ?_⟩
            by_contra hc
            rcases hmem j h1' h2' (by omega) with e' | e' | e' | e'
            · exact h0 e'
            · exact h1 e'
            · exact h2 e'
            · exact h3 e'
      by_cases hc : (j < B ∨ B ≤ j ∧ j < B + 4 * P ∧ (j - B) % P < pref.length)
      · rw [if_pos hc, if_pos (hiff.1 hc)]
      · rw [if_neg hc, if_neg (fun h' => hc (hiff.2 h'))]


end Proofs.Cpp.Convolution
