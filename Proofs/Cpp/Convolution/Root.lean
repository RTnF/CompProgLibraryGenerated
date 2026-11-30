import Proofs.Cpp.Convolution.Scalar
import Proofs.Math.PrimitiveRootSearch

/-! # `primitive_root_constexpr(m)` (library/fps/convolution.hpp)

For a prime `m < 2^31` the result `g` satisfies `1 ≤ g < m` and has order `m - 1` modulo `m`. -/

open Std.Do Proofs.Cpp Proofs.Cpp.Gen Proofs.PrimitiveRoot

namespace Proofs.Cpp.Convolution

theorem cover_div {n x d : Nat} (hd : d.Prime) (hc : ∀ q, q.Prime → q ∣ n → q = 2 ∨ q ∣ x) (hx : d ∣ x)
    (h2 : d = 2) : ∀ q, q.Prime → q ∣ n → q = 2 ∨ q ∣ x / d := by
  intro q hq hqn
  rcases hc q hq hqn with h | h
  · exact Or.inl h
  · have : x = d * (x / d) := (Nat.mul_div_cancel' hx).symm
    rw [this] at h
    rcases (Nat.Prime.dvd_mul hq).1 h with h' | h'
    · left; subst h2; exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 h'
    · exact Or.inr h'

theorem cmod_nonneg (a b : Int) (ha : 0 ≤ a) (hb : 0 < b) : Cpp.mod a b = a % b := by
  unfold Cpp.mod; rw [Int.tmod_eq_emod_of_nonneg ha]

theorem cdiv_nonneg (a b : Int) (ha : 0 ≤ a) (hb : 0 < b) : Cpp.div a b = a / b := by
  unfold Cpp.div; rw [Int.tdiv_eq_ediv_of_nonneg ha]

/-- The trial division state: `divs[0..cnt)` is `2 :: G`, `x` the part of `m - 1` not yet factored, every prime
below `i` removed from `x`; the entries of `G` are below `lim`. -/
structure TD (m : Nat) (divs : Array Int) (cnt x i lim : Int) (G : List Nat) : Prop where
  size : divs.size = 20
  cnt_eq : cnt = (G.length : Int) + 1
  d0 : divs[0]! = 2
  dG : ∀ j, j < G.length → divs[j + 1]! = (G[j]! : Int)
  nd : G.Nodup
  gp : ∀ p ∈ G, p.Prime ∧ p ∣ m - 1 ∧ p % 2 = 1 ∧ (p : Int) < lim
  x0 : 0 < x
  xd : x.toNat ∣ m - 1
  xodd : x % 2 = 1
  i3 : 3 ≤ i
  iodd : i % 2 = 1
  cover : ∀ q : Nat, q.Prime → q ∣ m - 1 → q = 2 ∨ q ∈ G ∨ q ∣ x.toNat
  small : ∀ q : Nat, q.Prime → (q : Int) < i → ¬ q ∣ x.toNat

theorem toNat_dvd_of_emod (a b : Int) (ha : 0 ≤ a) (hb : 0 < b) (h : a % b = 0) : b.toNat ∣ a.toNat := by
  obtain ⟨a', rfl⟩ := Int.eq_ofNat_of_zero_le ha
  obtain ⟨b', rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_lt hb)
  rw [← Int.natCast_mod] at h
  simp only [Int.toNat_natCast]
  exact Nat.dvd_of_mod_eq_zero (by exact_mod_cast h)

theorem td_list_len {m : Nat} {divs : Array Int} {cnt x i lim : Int} {G : List Nat} (hT : TD m divs cnt x i lim G)
    (hm : m.Prime) (hm31 : m < 2 ^ 31) (hodd : m % 2 = 1) (p : Nat) (hp : p.Prime) (hpd : p ∣ m - 1)
    (hp2 : p % 2 = 1) (hpG : p ∉ G) : G.length + 1 ≤ 18 := by
  have := prime_list_len (G ++ [p]) (m - 1) (by have := hm.two_le; omega) (by omega)
    (List.nodup_append.2 ⟨hT.nd, List.nodup_singleton _, fun a ha b hb => by
      simp at hb; subst hb; intro h; subst h; exact hpG ha⟩)
    (fun q hq => by
      rcases List.mem_append.1 hq with h | h
      · exact ⟨(hT.gp q h).1, (hT.gp q h).2.1, (hT.gp q h).2.2.1⟩
      · simp at h; subst h; exact ⟨hp, hpd, hp2⟩)
    (by omega)
  simpa using this

/-- `i` divides the unfactored part: it is a new prime; it is stored at `cnt`. -/
theorem td_push {m : Nat} {divs : Array Int} {cnt x i : Int} {G : List Nat} (hT : TD m divs cnt x i i G)
    (hm : m.Prime) (hm31 : m < 2 ^ 31) (hodd : m % 2 = 1) (hdiv : i.toNat ∣ x.toNat) :
    TD m (Cpp.set divs cnt i) (cnt + 1) x i (i + 1) (G ++ [i.toNat]) ∧ cnt < 20 := by
  have hi3 := hT.i3
  have hip : i.toNat.Prime := by
    by_contra hnp
    have hmin := Nat.minFac_prime (show i.toNat ≠ 1 by omega)
    have hlt : i.toNat.minFac < i.toNat := (Nat.not_prime_iff_minFac_lt (by omega)).1 hnp
    exact hT.small _ hmin (by omega) (Nat.dvd_trans (Nat.minFac_dvd _) hdiv)
  have hiG : i.toNat ∉ G := fun h => by have := (hT.gp _ h).2.2.2; omega
  have hid : i.toNat ∣ m - 1 := Nat.dvd_trans hdiv hT.xd
  have hlen := td_list_len hT hm hm31 hodd i.toNat hip hid (by have := hT.iodd; omega) hiG
  have hc := hT.cnt_eq
  have hcs : (cnt.toNat) < divs.size := by rw [hT.size]; omega
  refine ⟨{ size := by simp [hT.size], cnt_eq := by simp; omega, d0 := ?_, dG := ?_,
            nd := List.nodup_append.2 ⟨hT.nd, List.nodup_singleton _, fun a ha b hb => by
              simp at hb; subst hb; intro h; subst h; exact hiG ha⟩,
            gp := ?_, x0 := hT.x0, xd := hT.xd, xodd := hT.xodd, i3 := hT.i3, iodd := hT.iodd,
            cover := ?_, small := hT.small }, by omega⟩
  · rw [getElemBang_set _ _ _ _ hcs, if_neg (by omega)]; exact hT.d0
  · intro j hj
    rw [getElemBang_set _ _ _ _ hcs]
    simp only [List.length_append, List.length_singleton] at hj
    by_cases hjG : j < G.length
    · rw [if_neg (by omega), hT.dG j hjG]
      simp [hjG, List.getElem!_eq_getElem?_getD, List.getElem?_append_left hjG]
    · have : j = G.length := by omega
      subst this
      rw [if_pos (by omega)]; simp; omega
  · intro p hp
    rcases List.mem_append.1 hp with h | h
    · obtain ⟨a, b, c, d⟩ := hT.gp p h; exact ⟨a, b, c, by omega⟩
    · simp at h; subst h; exact ⟨hip, hid, by have := hT.iodd; omega, by omega⟩
  · intro q hq hqd
    rcases hT.cover q hq hqd with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (List.mem_append_left _ h))
    · exact Or.inr (Or.inr h)

/-- Divide the unfactored part by a stored prime `i`. -/
theorem td_divide {m : Nat} {divs : Array Int} {cnt x i lim : Int} {G : List Nat} (hT : TD m divs cnt x i lim G)
    (hiG : i.toNat ∈ G) (hdiv : i.toNat ∣ x.toNat) : TD m divs cnt (x / i) i lim G := by
  have hi3 := hT.i3
  have hx0 := hT.x0
  have hxd : (x / i).toNat = x.toNat / i.toNat := by
    obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_lt hx0)
    obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le (show (0 : Int) ≤ i by omega)
    rw [← Int.natCast_div, Int.toNat_natCast, Int.toNat_natCast, Int.toNat_natCast]
  have hq : x.toNat = i.toNat * (x.toNat / i.toNat) := (Nat.mul_div_cancel' hdiv).symm
  have hpos : 0 < x.toNat / i.toNat := Nat.div_pos (Nat.le_of_dvd (by omega) hdiv) (by omega)
  refine { size := hT.size, cnt_eq := hT.cnt_eq, d0 := hT.d0, dG := hT.dG, nd := hT.nd, gp := hT.gp,
           x0 := by omega, xd := ?_, xodd := ?_, i3 := hT.i3, iodd := hT.iodd, cover := ?_, small := ?_ }
  · rw [hxd]; exact Nat.dvd_trans (Nat.div_dvd_of_dvd hdiv) hT.xd
  · have := hT.xodd; have := hT.iodd
    have h1 : x.toNat % 2 = 1 := by omega
    have h2 : (x.toNat / i.toNat) % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one (x.toNat / i.toNat) with h | h
      · exfalso; rw [hq, Nat.mul_mod, h] at h1; simp at h1
      · exact h
    omega
  · intro q hqp hqd
    rcases hT.cover q hqp hqd with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · rw [hq] at h
      rcases (Nat.Prime.dvd_mul hqp).1 h with h' | h'
      · have hip := (hT.gp _ hiG).1
        exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hqp hip).1 h' ▸ hiG))
      · rw [hxd]; exact Or.inr (Or.inr h')
  · intro q hqp hqi hqd
    rw [hxd] at hqd
    exact hT.small q hqp hqi (Nat.dvd_trans hqd (Nat.div_dvd_of_dvd hdiv))

/-- `i` does not divide the unfactored part: move to `i + 2`. -/
theorem td_next {m : Nat} {divs : Array Int} {cnt x i lim : Int} {G : List Nat} (hT : TD m divs cnt x i lim G)
    (hlim : lim ≤ i + 2) (hnot : ¬ i.toNat ∣ x.toNat) : TD m divs cnt x (i + 2) (i + 2) G := by
  have hi3 := hT.i3
  refine { size := hT.size, cnt_eq := hT.cnt_eq, d0 := hT.d0, dG := hT.dG, nd := hT.nd, gp := ?_,
           x0 := hT.x0, xd := hT.xd, xodd := hT.xodd, i3 := by omega, iodd := by have := hT.iodd; omega,
           cover := hT.cover, small := ?_ }
  · intro p hp; obtain ⟨a, b, c, d⟩ := hT.gp p hp; exact ⟨a, b, c, by omega⟩
  · intro q hqp hqi hqd
    by_cases h : (q : Int) < i
    · exact hT.small q hqp h hqd
    · by_cases he : (q : Int) = i
      · exact hnot (by have : q = i.toNat := by omega
                       exact this ▸ hqd)
      · have : (q : Int) = i + 1 := by omega
        have h2 : q % 2 = 0 := by have := hT.iodd; omega
        have := hqp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero h2)
        omega

/-- After the factor collection: `divs[0..cnt)` holds exactly the prime factors of `m - 1`. -/
def Facts (m : Nat) (divs : Array Int) (cnt : Int) : Prop :=
  divs.size = 20 ∧ 1 ≤ cnt ∧ cnt ≤ 20 ∧
  (∀ j : Nat, (j : Int) < cnt → ∃ p : Nat, divs[j]! = p ∧ p.Prime ∧ p ∣ m - 1) ∧
  (∀ q : Nat, q.Prime → q ∣ m - 1 → ∃ j : Nat, (j : Int) < cnt ∧ divs[j]! = q)

theorem td_entry {m : Nat} {divs : Array Int} {cnt x i lim : Int} {G : List Nat} (hT : TD m divs cnt x i lim G)
    (hm2 : 2 ∣ m - 1) (j : Nat) (hj : (j : Int) < cnt) : ∃ p : Nat, divs[j]! = p ∧ p.Prime ∧ p ∣ m - 1 := by
  have hc := hT.cnt_eq
  rcases j with _ | j
  · exact ⟨2, hT.d0, Nat.prime_two, hm2⟩
  · have hjG : j < G.length := by omega
    refine ⟨G[j]!, hT.dG j hjG, ?_⟩
    have hmem : G[j]! ∈ G := by rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hjG]; simp
    exact ⟨(hT.gp _ hmem).1, (hT.gp _ hmem).2.1⟩

theorem td_index {m : Nat} {divs : Array Int} {cnt x i lim : Int} {G : List Nat} (hT : TD m divs cnt x i lim G)
    (q : Nat) (hq : q ∈ G) : ∃ j : Nat, (j : Int) < cnt ∧ divs[j]! = q := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
  refine ⟨j + 1, by have := hT.cnt_eq; omega, ?_⟩
  rw [hT.dG j hj]; simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hj]

/-- The remaining part is `1`: the stored primes are all. -/
theorem facts_one {m : Nat} {divs : Array Int} {cnt x i : Int} {G : List Nat} (hT : TD m divs cnt x i i G)
    (hm : m.Prime) (hm31 : m < 2 ^ 31) (hodd : m % 2 = 1) (hx : ¬ x > 1) : Facts m divs cnt := by
  have hc := hT.cnt_eq
  have hx1 : x = 1 := by have := hT.x0; omega
  have hlen := prime_list_len G (m - 1) (by have := hm.two_le; omega) (by omega) hT.nd
    (fun p hp => ⟨(hT.gp p hp).1, (hT.gp p hp).2.1, (hT.gp p hp).2.2.1⟩) (by omega)
  refine ⟨hT.size, by omega, by omega, td_entry hT (by omega), ?_⟩
  intro q hq hqd
  rcases hT.cover q hq hqd with h | h | h
  · exact ⟨0, by omega, by rw [hT.d0, h]; rfl⟩
  · exact td_index hT q h
  · rw [hx1] at h; simp at h; exact absurd hq (h ▸ Nat.not_prime_one)

/-- The remaining part `x > 1` has no prime factor below `i` and `x < i * i`: a prime, stored at `cnt`. -/
theorem facts_push {m : Nat} {divs : Array Int} {cnt x i : Int} {G : List Nat} (hT : TD m divs cnt x i i G)
    (hm : m.Prime) (hm31 : m < 2 ^ 31) (hodd : m % 2 = 1) (hx : x > 1) (hxi : x < i * i) :
    Facts m (Cpp.set divs cnt x) (cnt + 1) := by
  have hc := hT.cnt_eq
  have hi3 := hT.i3
  have hxp : x.toNat.Prime := prime_of_no_small_factor x.toNat i.toNat (by omega) (fun q hq hqi => hT.small q hq (by omega))
    (by have : x.toNat < (i * i).toNat := by omega
        rwa [Int.toNat_mul (by omega) (by omega)] at this)
  have hxi' : i ≤ x := by
    by_contra h
    exact hT.small _ (Nat.minFac_prime (show x.toNat ≠ 1 by omega)) (by
      have := Nat.minFac_le (show 0 < x.toNat by omega); omega) (Nat.minFac_dvd _)
  have hxG : x.toNat ∉ G := fun h => by have := (hT.gp _ h).2.2.2; omega
  have hlen := td_list_len hT hm hm31 hodd x.toNat hxp hT.xd (by have := hT.xodd; omega) hxG
  have hcs : cnt.toNat < divs.size := by rw [hT.size]; omega
  refine ⟨by simp [hT.size], by omega, by omega, ?_, ?_⟩
  · intro j hj
    rw [getElemBang_set _ _ _ _ hcs]
    split
    · exact ⟨x.toNat, by omega, hxp, hT.xd⟩
    · exact td_entry hT (by omega) j (by omega)
  · intro q hq hqd
    rcases hT.cover q hq hqd with h | h | h
    · exact ⟨0, by omega, by rw [getElemBang_set _ _ _ _ hcs, if_neg (by omega), hT.d0, h]; rfl⟩
    · obtain ⟨j, hj, hjv⟩ := td_index hT q h
      exact ⟨j, by omega, by rw [getElemBang_set _ _ _ _ hcs, if_neg (by omega), hjv]⟩
    · have : q = x.toNat := (Nat.prime_dvd_prime_iff_eq hq hxp).1 h
      exact ⟨cnt.toNat, by omega, by rw [getElemBang_set _ _ _ _ hcs, if_pos rfl]; omega⟩

theorem powmod_one_iff (m g n : Nat) (hm : 2 ≤ m) :
    ((g : Int) % m) ^ n % m = 1 ↔ (g : ZMod m) ^ n = 1 := by
  have e : ((g : Int) % m) ^ n % m = ((g ^ n % m : Nat) : Int) := by
    push_cast
    exact Int.ModEq.pow n (Int.mod_modEq (g : Int) m)
  rw [e]
  have : (g : ZMod m) ^ n = ((g ^ n : Nat) : ZMod m) := by push_cast; rfl
  rw [this, show (1 : ZMod m) = ((1 : Nat) : ZMod m) by simp, ZMod.natCast_eq_natCast_iff',
    Nat.mod_eq_of_lt (show 1 < m by omega)]
  omega

theorem bitWidth_lt31 (n : Nat) (h : n < 2 ^ 31) : bitWidth n ≤ 31 := by
  unfold bitWidth; split
  · omega
  · have := Nat.log2_lt (n := n) (k := 31) (by omega); have := this.2 h; omega

theorem check_cast (m q : Nat) (hq : 0 < q) : (((m : Int) - 1) / (q : Int)).toNat = (m - 1) / q := by
  rcases Nat.eq_zero_or_pos m with h | h
  · subst h; simp; exact Int.ediv_neg_of_neg_of_pos (by omega) (by omega) |>.le
  · rw [show ((m : Int) - 1) = ((m - 1 : Nat) : Int) by omega, ← Int.natCast_div, Int.toNat_natCast]

theorem proot_of_int_checks {m : Nat} {divs : Array Int} {cnt g : Int} (hm : m.Prime) (hF : Facts m divs cnt)
    (hg2 : 2 ≤ g) (hgm : g < m)
    (hchk : ∀ j : Nat, (j : Int) < cnt → (g % m) ^ (((m : Int) - 1) / divs[j]!).toNat % m ≠ 1) :
    IsPRoot m g.toNat := by
  have hg : g = (g.toNat : Int) := by omega
  rw [proot_iff m g.toNat hm (zmod_ne_zero m g.toNat (by omega) (by omega))]
  intro q hq hqd he
  obtain ⟨j, hj, hjv⟩ := hF.2.2.2.2 q hq hqd
  apply hchk j hj
  rw [hjv, check_cast m q hq.pos, hg, powmod_one_iff m g.toNat _ hm.two_le]
  exact he

theorem not_proot_of_int_check {m : Nat} {divs : Array Int} {cnt g : Int} (hm : m.Prime) (hF : Facts m divs cnt)
    (hg2 : 2 ≤ g) (hgm : g < m) (j : Nat) (hj : (j : Int) < cnt)
    (he : (g % m) ^ (((m : Int) - 1) / divs[j]!).toNat % m = 1) : ¬ IsPRoot m g.toNat := by
  have hg : g = (g.toNat : Int) := by omega
  obtain ⟨p, hpv, hp, hpd⟩ := hF.2.2.2.1 j hj
  rw [proot_iff m g.toNat hm (zmod_ne_zero m g.toNat (by omega) (by omega))]
  intro h
  apply h p hp hpd
  rw [hpv, check_cast m p hp.pos, hg, powmod_one_iff m g.toNat _ hm.two_le] at he
  exact he

theorem wp_at' {α : Type} {x : M α} {Q : PostCond α PS} (k : Nat) (h : ⦃fun s => ⌜s = k⌝⦄ x ⦃Q⦄) :
    (wp⟦x⟧ Q k).down := (Triple.iff.mp h) k rfl

theorem primitive_root_constexpr_spec (m : Nat) (hm : m.Prime) (hm31 : m < 2 ^ 31) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.primitive_root_constexpr (m : Int)
    ⦃⇓ r c => ⌜1 ≤ r ∧ r < m ∧ IsPRoot m r.toNat ∧ (∀ h : Nat, 2 ≤ h → (h : Int) < r → ¬ IsPRoot m h) ∧
      c ≤ t0 + 100 + 1500 * m⌝⦄ := by
  mvcgen [cp.primitive_root_constexpr]
  case vc1.isTrue =>
    rename_i h
    simp +zetaDelta only [decide_eq_true_eq] at h
    have hv : m = 2 := by exact_mod_cast h
    subst hv
    exact ⟨by norm_num, by norm_num, by simpa using proot_two, fun h h2 hh => by omega, by omega⟩
  case vc2.isFalse.isTrue =>
    rename_i h
    simp +zetaDelta only [decide_eq_true_eq] at h
    have hv : m = 167772161 := by exact_mod_cast h
    subst hv
    refine ⟨by norm_num, by norm_num, by simpa using proot_167772161 hm, ?_, by omega⟩
    intro h h2 hh
    have : h = 2 := by omega
    subst this
    exact not_proot_two _ hm (by norm_num) (by norm_num) (by decide)
  case vc3.isFalse.isFalse.isTrue =>
    rename_i h
    simp +zetaDelta only [decide_eq_true_eq] at h
    have hv : m = 469762049 := by exact_mod_cast h
    subst hv
    refine ⟨by norm_num, by norm_num, by simpa using proot_469762049 hm, ?_, by omega⟩
    intro h h2 hh
    have : h = 2 := by omega
    subst this
    exact not_proot_two _ hm (by norm_num) (by norm_num) (by decide)
  case vc4.isFalse.isFalse.isFalse.isTrue =>
    rename_i h
    simp +zetaDelta only [decide_eq_true_eq] at h
    have hv : m = 754974721 := by exact_mod_cast h
    subst hv
    refine ⟨by norm_num, by norm_num, by simpa using proot_754974721 hm, ?_, by omega⟩
    intro h h2 hh
    have hlt : h < 11 := by omega
    have hch : pm h ((754974721 - 1) / 2) 754974721 = 1 ∨ pm h ((754974721 - 1) / 3) 754974721 = 1 ∨
        pm h ((754974721 - 1) / 5) 754974721 = 1 := by
      interval_cases h <;> decide
    have hz := zmod_ne_zero 754974721 h (by omega) (by omega)
    rcases hch with hc | hc | hc
    · exact not_proot_of_check _ _ 2 hm hz Nat.prime_two (by norm_num) (by norm_num) hc
    · exact not_proot_of_check _ _ 3 hm hz Nat.prime_three (by norm_num) (by norm_num) hc
    · exact not_proot_of_check _ _ 5 hm hz Nat.prime_five (by norm_num) (by norm_num) hc
  case vc5.isFalse.isFalse.isFalse.isFalse.isTrue =>
    rename_i h
    simp +zetaDelta only [decide_eq_true_eq] at h
    have hv : m = 998244353 := by exact_mod_cast h
    subst hv
    refine ⟨by norm_num, by norm_num, by simpa using proot_998244353 hm, ?_, by omega⟩
    intro h h2 hh
    have : h = 2 := by omega
    subst this
    exact not_proot_two _ hm (by norm_num) (by norm_num) (by decide)
  case vc6.inv =>
    exact ⟨fun x k => ⌜0 < x ∧ x.toNat ∣ m - 1 ∧ (∀ q, q.Prime → q ∣ m - 1 → q = 2 ∨ q ∣ x.toNat) ∧
              k + x.toNat ≤ t0 + 2 + m⌝,
           fun x k => ⌜0 < x ∧ x.toNat ∣ m - 1 ∧ (∀ q, q.Prime → q ∣ m - 1 → q = 2 ∨ q ∣ x.toNat) ∧
              x % 2 = 1 ∧ k + x.toNat ≤ t0 + 3 + m⌝,
           fun x => x.toNat⟩
  case vc7.step.isTrue =>
    rename_i x k hinv hodd
    obtain ⟨h0, hd, hc, hk⟩ := hinv
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hodd
    rw [cmod_nonneg _ _ (by omega) (by norm_num)] at hodd
    exact ⟨h0, hd, hc, by omega, by omega⟩
  case vc8.step.isFalse =>
    rename_i x k hinv heven _
    obtain ⟨h0, hd, hc, hk⟩ := hinv
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_not] at heven
    rw [cmod_nonneg _ _ (by omega) (by norm_num)] at heven
    simp +zetaDelta only
    rw [cdiv_nonneg _ _ (by omega) (by norm_num)]
    have h2 : 2 ∣ x.toNat := by omega
    have hxd : (x / 2).toNat = x.toNat / 2 := by omega
    refine ⟨⟨by omega, ?_, ?_, ?_⟩, ?_⟩
    · rw [hxd]; exact Nat.dvd_trans (Nat.div_dvd_of_dvd h2) hd
    · rw [hxd]; exact cover_div Nat.prime_two hc h2 rfl
    · rw [hxd]; omega
    · omega
  case vc10.inv =>
    exact ⟨fun b k => ⌜∃ G, TD m b.1 b.2.1 b.2.2.1 b.2.2.2 b.2.2.2 G ∧
              k + 2 * b.2.2.1.toNat + (m + 2 - b.2.2.2.toNat) ≤ t0 + 3 + 3 * m⌝,
           fun b k => ⌜∃ G, TD m b.1 b.2.1 b.2.2.1 b.2.2.2 b.2.2.2 G ∧ b.2.2.1 < b.2.2.2 * b.2.2.2 ∧
              k ≤ t0 + 4 + 3 * m⌝,
           fun b => b.2.2.1.toNat + (m + 2 - b.2.2.2.toNat)⟩
  case vc9.isFalse.isFalse.isFalse.isFalse.isFalse.pre =>
    simp +zetaDelta only [decide_eq_true_eq] at *
    have hm2 : m ≠ 2 := by intro h; subst h; simp_all
    have hodd : m % 2 = 1 := by rcases hm.eq_two_or_odd with h | h <;> omega
    have hm3 := hm.two_le
    rw [cdiv_nonneg _ _ (by omega) (by norm_num)]
    have hx : ((m : Int) - 1) / 2 = (((m - 1) / 2 : Nat) : Int) := by omega
    rw [hx, Int.toNat_natCast]
    have h2d : 2 ∣ m - 1 := by omega
    refine ⟨⟨by omega, Nat.div_dvd_of_dvd h2d, ?_, by omega⟩, by unfold Cpp.fuel; omega⟩
    exact cover_div (n := m - 1) (x := m - 1) Nat.prime_two (fun q _ h => Or.inr h) h2d rfl
  case vc18.isFalse.isFalse.isFalse.isFalse.isFalse.post.success.pre =>
    rename_i _ _ _ _ _ x k hdone
    obtain ⟨h0, hd, hc, hodd, hk⟩ := hdone
    dsimp only
    have h3 : (3 : Int).toNat = 3 := rfl
    rw [h3]
    have hm3 := hm.two_le
    refine ⟨⟨[], ?_, ?_⟩, ?_⟩
    · refine { size := by simp +zetaDelta, cnt_eq := by simp, d0 := by simp +zetaDelta [Cpp.set], dG := by simp,
               nd := List.nodup_nil, gp := by simp, x0 := h0, xd := hd, xodd := hodd, i3 := by norm_num,
               iodd := by norm_num, cover := ?_, small := ?_ }
      · intro q hq hqd; rcases hc q hq hqd with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · intro q hq hqi hqd
        have : q = 2 := by have := hq.two_le; omega
        subst this; omega
    · have := Nat.le_of_dvd (by omega) hd; omega
    · unfold Cpp.fuel; have := Nat.le_of_dvd (by omega) hd; omega
  case vc11.step.isTrue =>
    rename_i b _ _ _ _ _ _ k hcont hbrk
    simp +zetaDelta only [Bool.not_eq_true', decide_eq_false_iff_not, not_le] at hcont hbrk ⊢
    obtain ⟨G, hT, hk⟩ := hcont
    exact ⟨G, hT, hbrk, by omega⟩
  case vc12.inv =>
    rename_i b _ _ _ _ _ _ _ _ _ _ _ _ _
    exact ⟨fun x k => ⌜∃ G, TD m (Cpp.set b.1 b.2.1 b.2.2.2) (b.2.1 + 1) x b.2.2.2 (b.2.2.2 + 1) G ∧
              b.2.2.2.toNat ∈ G ∧ b.2.2.2.toNat ≤ m ∧ x.toNat ≤ b.2.2.1.toNat ∧
              k + 2 * x.toNat + (m + 2 - b.2.2.2.toNat) ≤ t0 + 4 + 3 * m⌝,
           fun x k => ⌜∃ G, TD m (Cpp.set b.1 b.2.1 b.2.2.2) (b.2.1 + 1) x b.2.2.2 (b.2.2.2 + 1) G ∧
              b.2.2.2.toNat ∈ G ∧ b.2.2.2.toNat ≤ m ∧ x.toNat ≤ b.2.2.1.toNat ∧ ¬ b.2.2.2.toNat ∣ x.toNat ∧
              k + 2 * x.toNat + (m + 2 - b.2.2.2.toNat) ≤ t0 + 5 + 3 * m⌝,
           fun x => x.toNat⟩
  case vc15.step.isFalse.isTrue.pre =>
    rename_i b _ _ _ _ _ _ k hcont hcond _ hdiv _ _
    have hm3 := hm.two_le
    have hmodd : m % 2 = 1 := by
      rcases hm.eq_two_or_odd with h | h
      · subst h; simp_all +zetaDelta
      · exact h
    simp +zetaDelta only [Bool.not_eq_true', decide_eq_false_iff_not, not_not, decide_eq_true_eq] at hcont hcond hdiv ⊢
    obtain ⟨G, hT, hk⟩ := hcont
    have hi3 := hT.i3
    have hx0 := hT.x0
    rw [cmod_nonneg _ _ (by omega) (by omega)] at hdiv
    have hdvd : b.2.2.2.toNat ∣ b.2.2.1.toNat := toNat_dvd_of_emod _ _ (by omega) (by omega) hdiv
    obtain ⟨hT', hcnt⟩ := td_push hT hm hm31 hmodd hdvd
    have hxm := Nat.le_of_dvd (by omega) hT.xd
    have hile : b.2.2.2.toNat ≤ m := by
      have : b.2.2.2 ≤ b.2.2.1 := by nlinarith
      omega
    exact ⟨⟨G ++ [b.2.2.2.toNat], hT', by simp, hile, le_refl _, by omega⟩, by unfold Cpp.fuel; omega⟩
  case vc13.step.isTrue =>
    rename_i b _ _ _ _ _ _ _ _ _ _ _ _ _ x0 k hinv hbrk
    obtain ⟨G, hT, hiG, hile, hxle, hk⟩ := hinv
    simp +zetaDelta only [Bool.not_eq_true', decide_eq_false_iff_not, not_not] at hbrk ⊢
    have hi3 := hT.i3
    have hx0 := hT.x0
    rw [cmod_nonneg _ _ (by omega) (by omega)] at hbrk
    refine ⟨G, hT, hiG, hile, hxle, fun hd => hbrk ?_, by omega⟩
    obtain ⟨c, hc⟩ := hd
    have h1 : x0 = ((b.2.2.2.toNat * c : Nat) : Int) := by omega
    rw [h1, Nat.cast_mul, Int.toNat_of_nonneg (by omega), Int.mul_emod_right]
  case vc14.step.isFalse =>
    rename_i b _ _ _ _ _ _ _ _ _ _ _ _ _ x0 k hinv hcond _
    obtain ⟨G, hT, hiG, hile, hxle, hk⟩ := hinv
    simp +zetaDelta only [Bool.not_eq_true', decide_eq_false_iff_not, not_not] at hcond ⊢
    have hi3 := hT.i3
    have hx0 := hT.x0
    rw [cmod_nonneg _ _ (by omega) (by omega)] at hcond
    rw [cdiv_nonneg _ _ (by omega) (by omega)]
    have hdvd := toNat_dvd_of_emod _ _ (by omega) (by omega) hcond
    have hT' := td_divide hT hiG hdvd
    have hxd : (x0 / b.2.2.2).toNat = x0.toNat / b.2.2.2.toNat := by
      have : x0 / b.2.2.2 = ((x0.toNat / b.2.2.2.toNat : Nat) : Int) := by
        rw [Int.natCast_div, Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]
      rw [this, Int.toNat_natCast]
    have hle3 : x0.toNat / b.2.2.2.toNat ≤ x0.toNat / 3 := Nat.div_le_div_left (by omega) (by omega)
    have hpos : 1 ≤ x0.toNat := by omega
    refine ⟨⟨G, hT', hiG, hile, by rw [hxd]; omega, by rw [hxd]; omega⟩, by rw [hxd]; omega⟩
  case vc16.step.isFalse.isTrue.post.success =>
    rename_i b _ _ _ _ _ _ k hcont hcond _ hdiv _ _ r _ k' hdone
    simp +zetaDelta only at hcont hcond hdone ⊢
    obtain ⟨G0, hT0, hk0⟩ := hcont
    obtain ⟨G, hT, hiG, hile, hxle, hndiv, hk⟩ := hdone
    have hi3 := hT.i3
    have hT' := td_next hT (by omega) hndiv
    refine ⟨⟨G, hT', ?_⟩, ?_⟩
    · omega
    · omega
  case vc17.step.isFalse.isFalse =>
    rename_i b _ _ _ _ _ _ k hcont hcond _ hndiv _
    simp +zetaDelta only [Bool.not_eq_true', decide_eq_false_iff_not, not_not, decide_eq_true_eq] at hcont hcond hndiv ⊢
    obtain ⟨G, hT, hk⟩ := hcont
    have hi3 := hT.i3
    have hx0 := hT.x0
    rw [cmod_nonneg _ _ (by omega) (by omega)] at hndiv
    have hnd : ¬ b.2.2.2.toNat ∣ b.2.2.1.toNat := by
      intro hd; apply hndiv
      obtain ⟨c, hc⟩ := hd
      have h1 : b.2.2.1 = ((b.2.2.2.toNat * c : Nat) : Int) := by omega
      rw [h1, Nat.cast_mul, Int.toNat_of_nonneg (by omega), Int.mul_emod_right]
    have hT' := td_next hT (by omega) hnd
    have hile : b.2.2.2 ≤ b.2.2.1 := by nlinarith
    have hxm := Nat.le_of_dvd (by have := hm.two_le; omega) hT.xd
    refine ⟨⟨G, hT', by omega⟩, by omega⟩
  case vc19.inv =>
    rename_i _ _ _ _ _ _ _ _ _ _ _ divs cnt _ _
    exact ⟨fun b k => ⌜Facts m divs cnt ∧ b.1 = none ∧ 2 ≤ b.2 ∧ b.2 < m ∧
              (∀ h : Nat, 2 ≤ h → (h : Int) < b.2 → ¬ IsPRoot m h) ∧
              k + 721 * (m - b.2.toNat) ≤ t0 + 10 + 724 * m⌝,
           fun b k => ⌜∃ r, b.1 = some r ∧ 1 ≤ r ∧ r < m ∧ IsPRoot m r.toNat ∧
              (∀ h : Nat, 2 ≤ h → (h : Int) < r → ¬ IsPRoot m h) ∧ k ≤ t0 + 10 + 724 * m⌝,
           fun b => m - b.2.toNat⟩
  case vc28.inv =>
    rename_i _ _ _ _ divs _ cnt _ _ _ _ _ _
    exact ⟨fun b k => ⌜Facts m divs cnt ∧ b.1 = none ∧ 2 ≤ b.2 ∧ b.2 < m ∧
              (∀ h : Nat, 2 ≤ h → (h : Int) < b.2 → ¬ IsPRoot m h) ∧
              k + 721 * (m - b.2.toNat) ≤ t0 + 10 + 724 * m⌝,
           fun b k => ⌜∃ r, b.1 = some r ∧ 1 ≤ r ∧ r < m ∧ IsPRoot m r.toNat ∧
              (∀ h : Nat, 2 ≤ h → (h : Int) < r → ¬ IsPRoot m h) ∧ k ≤ t0 + 10 + 724 * m⌝,
           fun b => m - b.2.toNat⟩
  case inv1 =>
    rename_i divs cnt _ _ b _ s0 _
    exact ⇓⟨xs, ok⟩ k => ⌜(ok = true → ∀ j : Nat, j < xs.prefix.length →
              ((b.2 % m) ^ (((m : Int) - 1) / divs[j]!).toNat % m ≠ 1)) ∧
              (ok = false → ¬ IsPRoot m b.2.toNat) ∧ k ≤ s0 + 1 + 36 * xs.prefix.length⌝
  case inv2 =>
    rename_i divs _ cnt _ _ _ _ _ _ b _ s0 _
    exact ⇓⟨xs, ok⟩ k => ⌜(ok = true → ∀ j : Nat, j < xs.prefix.length →
              ((b.2 % m) ^ (((m : Int) - 1) / divs[j]!).toNat % m ≠ 1)) ∧
              (ok = false → ¬ IsPRoot m b.2.toNat) ∧ k ≤ s0 + 1 + 36 * xs.prefix.length⌝
  case vc21.step.pre | vc30.step.pre =>
    exact ⟨fun h => by simp, fun h => by simp at h, by simp⟩
  case vc24.step.post.except | vc33.step.post.except => trivial
  case vc26.isFalse.isFalse.isFalse.isFalse.isFalse.post.success.post.success.isTrue.post.success.h_1 |
      vc35.isFalse.isFalse.isFalse.isFalse.isFalse.post.success.post.success.isFalse.post.success.h_1 =>
    rename_i r _ a hx k hdone
    obtain ⟨r', h1, h2, h3, h4, h6, h5⟩ := hdone
    simp +zetaDelta only at hx
    have : a = r' := by rw [hx] at h1; exact Option.some.inj h1
    subst this
    exact ⟨h2, h3, h4, h6, by omega⟩
  case vc27.isFalse.isFalse.isFalse.isFalse.isFalse.post.success.post.success.isTrue.post.success.h_2 |
      vc36.isFalse.isFalse.isFalse.isFalse.isFalse.post.success.post.success.isFalse.post.success.h_2 =>
    rename_i r _ hx
    intro k hdone
    obtain ⟨r', h1, _⟩ := hdone
    simp +zetaDelta only at hx
    rw [hx] at h1; exact absurd h1 (by simp)
  case vc25.isFalse.isFalse.isFalse.isFalse.isFalse.post.success.post.success.isTrue.pre =>
    rename_i _ _ _ r _ _ _ _ _ _ hx _ _ k hdone
    have hm3 := hm.two_le
    have hmodd : m % 2 = 1 := by
      rcases hm.eq_two_or_odd with h | h
      · subst h; simp_all +zetaDelta
      · exact h
    simp +zetaDelta only [decide_eq_true_eq] at hx hdone ⊢
    obtain ⟨G, hT, hxi, hk⟩ := hdone
    have hF := facts_push hT hm hm31 hmodd hx hxi
    refine ⟨⟨hF, trivial, le_refl _, by omega, fun h h2 hh => by omega, by simp; omega⟩, by unfold Cpp.fuel; simp; omega⟩
  case vc34.isFalse.isFalse.isFalse.isFalse.isFalse.post.success.post.success.isFalse.pre =>
    rename_i _ _ _ r _ _ _ _ _ _ hx k hdone
    have hm3 := hm.two_le
    have hmodd : m % 2 = 1 := by
      rcases hm.eq_two_or_odd with h | h
      · subst h; simp_all +zetaDelta
      · exact h
    simp +zetaDelta only [decide_eq_true_eq] at hx hdone ⊢
    obtain ⟨G, hT, hxi, hk⟩ := hdone
    have hF := facts_one hT hm hm31 hmodd hx
    refine ⟨⟨hF, trivial, le_refl _, by omega, fun h h2 hh => by omega, by simp; omega⟩, by unfold Cpp.fuel; simp; omega⟩
  case vc22.step.post.success.isTrue | vc31.step.post.success.isTrue =>
    rename_i b _ k0 hcont ok hok k hpost
    simp +zetaDelta only at hcont hpost ⊢
    obtain ⟨hF, hnone, hg2, hgm, hlow, hk0⟩ := hcont
    obtain ⟨h1, _, hk⟩ := hpost
    have hc20 := hF.2.2.1
    rw [range_length] at h1 hk
    refine ⟨b.2, rfl, by omega, hgm, proot_of_int_checks hm hF hg2 hgm (fun j hj => h1 hok j (by omega)), hlow, ?_⟩
    have : 1 ≤ m - b.2.toNat := by omega
    omega
  case vc23.step.post.success.isFalse | vc32.step.post.success.isFalse =>
    rename_i b _ k0 hcont ok hok _ k hpost
    simp +zetaDelta only [Bool.not_eq_true] at hcont hpost hok ⊢
    obtain ⟨hF, hnone, hg2, hgm, hlow, hk0⟩ := hcont
    obtain ⟨_, h2, hk⟩ := hpost
    have hc20 := hF.2.2.1
    rw [range_length] at hk
    have hnot := h2 hok
    have hlow' : ∀ h : Nat, 2 ≤ h → (h : Int) < b.2 + 1 → ¬ IsPRoot m h := by
      intro h h2' hh
      by_cases hlt : (h : Int) < b.2
      · exact hlow h h2' hlt
      · have : h = b.2.toNat := by omega
        subst this; exact hnot
    obtain ⟨r0, hr1, hrm, hr⟩ := exists_proot m hm
    have hr2 : 2 ≤ r0 := by
      by_contra hc
      have : r0 = 1 := by omega
      subst this
      unfold IsPRoot at hr; rw [Nat.cast_one, orderOf_one] at hr
      have hm2 : m = 2 := by have := hm.two_le; omega
      subst hm2
      omega
    have hgr : b.2 + 1 ≤ r0 := by
      by_contra hc; exact hlow' r0 hr2 (by omega) hr
    refine ⟨⟨hF, trivial, by omega, by omega, hlow', ?_⟩, ?_⟩
    · have : 1 ≤ m - b.2.toNat := by omega
      have : (b.2 + 1).toNat = b.2.toNat + 1 := by omega
      omega
    · omega
  case vc20.step =>
    rename_i divs cnt _ _ b0 _ k0 hcont pref cur suff hsplit ok k hinv
    have hcur := range_cursor hsplit
    have hpl := range_prefix_length hsplit
    simp only at hcont hinv
    obtain ⟨hF, hnone, hg2, hgm, hlow, hk0⟩ := hcont
    obtain ⟨hi1, hi2, hik⟩ := hinv
    have hc20 := hF.2.2.1
    obtain ⟨p, hpv, hp, hpd⟩ := hF.2.2.2.1 pref.length (by omega)
    have hcurv : get divs cur = (p : Int) := by rw [hcur, zero_add, get_natCast, hpv]
    have hm1 : (1 : Int) ≤ m := by have := hm.two_le; omega
    rw [hcurv, cdiv_nonneg _ _ (by omega) (by have := hp.pos; omega)]
    obtain ⟨n, hndef⟩ : ∃ n : Nat, n = (m - 1) / p := ⟨_, rfl⟩
    have hn : ((m : Int) - 1) / p = (n : Int) := by
      rw [hndef, Int.natCast_div]; congr 1; have := hm.two_le; omega
    have hnlt : n < 2 ^ 31 := by rw [hndef]; exact lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
    rw [hn]
    refine (Triple.iff.mp (wp_of_triple (fun t => pow_mod_constexpr_spec b0.2 (n : Int) m
      (by omega) (by omega) hm1 (by omega) t))) _ ?_
    intro r c ⟨hr, hc⟩
    have hbw := bitWidth_lt31 _ hnlt
    rw [Int.toNat_natCast] at hc hr
    by_cases hr1 : r = 1
    · simp only [hr1, decide_true, ite_true]
      refine ⟨fun h => by simp at h, fun _ => ?_, ?_⟩
      · apply not_proot_of_int_check hm hF hg2 hgm pref.length (by omega)
        rw [hpv, hn, Int.toNat_natCast, ← hr, hr1]
      · rw [range_length]; omega
    · simp only [hr1, decide_false, Bool.false_eq_true, ite_false]
      refine ⟨fun hok j hj => ?_, hi2, ?_⟩
      · simp only [List.length_append, List.length_singleton] at hj
        by_cases hjl : j < pref.length
        · exact hi1 hok j hjl
        · have : j = pref.length := by omega
          subst this
          rw [hpv, hn, Int.toNat_natCast, ← hr]; exact hr1
      · simp only [List.length_append, List.length_singleton]; omega
  case vc29.step =>
    rename_i divs _ cnt _ _ _ _ _ _ b0 _ k0 hcont pref cur suff hsplit ok k hinv
    have hcur := range_cursor hsplit
    have hpl := range_prefix_length hsplit
    simp only at hcont hinv
    obtain ⟨hF, hnone, hg2, hgm, hlow, hk0⟩ := hcont
    obtain ⟨hi1, hi2, hik⟩ := hinv
    have hc20 := hF.2.2.1
    obtain ⟨p, hpv, hp, hpd⟩ := hF.2.2.2.1 pref.length (by omega)
    have hcurv : get divs cur = (p : Int) := by rw [hcur, zero_add, get_natCast, hpv]
    have hm1 : (1 : Int) ≤ m := by have := hm.two_le; omega
    rw [hcurv, cdiv_nonneg _ _ (by omega) (by have := hp.pos; omega)]
    obtain ⟨n, hndef⟩ : ∃ n : Nat, n = (m - 1) / p := ⟨_, rfl⟩
    have hn : ((m : Int) - 1) / p = (n : Int) := by
      rw [hndef, Int.natCast_div]; congr 1; have := hm.two_le; omega
    have hnlt : n < 2 ^ 31 := by rw [hndef]; exact lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
    rw [hn]
    refine (Triple.iff.mp (wp_of_triple (fun t => pow_mod_constexpr_spec b0.2 (n : Int) m
      (by omega) (by omega) hm1 (by omega) t))) _ ?_
    intro r c ⟨hr, hc⟩
    have hbw := bitWidth_lt31 _ hnlt
    rw [Int.toNat_natCast] at hc hr
    by_cases hr1 : r = 1
    · simp only [hr1, decide_true, ite_true]
      refine ⟨fun h => by simp at h, fun _ => ?_, ?_⟩
      · apply not_proot_of_int_check hm hF hg2 hgm pref.length (by omega)
        rw [hpv, hn, Int.toNat_natCast, ← hr, hr1]
      · rw [range_length]; omega
    · simp only [hr1, decide_false, Bool.false_eq_true, ite_false]
      refine ⟨fun hok j hj => ?_, hi2, ?_⟩
      · simp only [List.length_append, List.length_singleton] at hj
        by_cases hjl : j < pref.length
        · exact hi1 hok j hjl
        · have : j = pref.length := by omega
          subst this
          rw [hpv, hn, Int.toNat_natCast, ← hr]; exact hr1
      · simp only [List.length_append, List.length_singleton]; omega

end Proofs.Cpp.Convolution
