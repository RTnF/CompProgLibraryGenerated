import Mathlib.Order.Basic
import Proofs.Cpp.Gen.Manacher
import Proofs.Cpp.Lib.Basic
import Proofs.Math.ManacherMath

/-! # `manacher` (library/string/manacher.hpp)

The main loop keeps `MainInv`: the radii of the processed centers are maximal (`IsRad`) and `(c, r)` is the
rightmost palindrome end. The initial radius `kInit` comes from the mirror inside it (`kInit_ok`, from
`ManacherMath.mirror_init` / `mirror_exact`), and the extension loop stops at the maximal radius; the extensions
are paid by the growth of `r` (`O(n)` steps). The answer at center `i` is the longest palindrome length
(`ManacherMath.answer`). -/

open Std.Do Proofs.Cpp Proofs.Cpp.Gen Proofs.ManacherMath

namespace Proofs.Cpp.Manacher

variable {T : Type} [Inhabited T] [DecidableEq T]

def sf (s : Array T) : Nat → T := fun j => s[j]!

/-- The main loop after `q` centers: their radii are maximal, `c` has the rightmost palindrome end `r`. -/
structure MainInv (s : Array T) (m : Nat) (rad : Array Int) (c r : Int) (q : Nat) : Prop where
  sz : rad.size = m
  radOK : ∀ x < q, 1 ≤ rad[x]! ∧ IsRad (sf s) m x rad[x]!.toNat
  c0 : 0 ≤ c
  r0 : 0 ≤ r
  rm : r ≤ m
  reach : (q = 0 ∧ c = 0 ∧ r = 0) ∨ (c < q ∧ r = c + rad[c.toNat]! ∧ ∀ x < q, x + rad[x]!.toNat ≤ r.toNat)

/-- The initial radius at `q`: inside the rightmost palindrome, the mirrored radius capped at its end. -/
def kInit (rad : Array Int) (c r : Int) (q : Nat) : Int :=
  if (q : Int) < r then (if rad[(2 * c - q).toNat]! < r - q then rad[(2 * c - q).toNat]! else r - q) else 1

theorem kInit_ok {s : Array T} {m : Nat} {rad : Array Int} {c r : Int} {q : Nat} (hI : MainInv s m rad c r q)
    (hq : q < m) :
    1 ≤ kInit rad c r q ∧ P (sf s) m q (kInit rad c r q).toNat ∧
      ((q : Int) < r → rad[(2 * c - q).toNat]! < r - q → ∀ k, IsRad (sf s) m q k → (k : Int) = kInit rad c r q) ∧
      (∀ k : Nat, kInit rad c r q ≤ k → IsRad (sf s) m q k →
        (k : Int) - kInit rad c r q ≤ max r (q + k) - r) := by
  have hc0 := hI.c0
  have hr0 := hI.r0
  unfold kInit
  by_cases hqr : (q : Int) < r
  · rcases hI.reach with ⟨-, -, h0⟩ | ⟨hcq, hrc, hmax⟩
    · omega
    · have hcn : c.toNat < q := by omega
      obtain ⟨hc1, hcR⟩ := hI.radOK c.toNat hcn
      have hcP := hcR.2.1
      have hrc' : r.toNat - c.toNat = rad[c.toNat]!.toNat := by omega
      have hcP' : P (sf s) m c.toNat (r.toNat - c.toNat) := by rw [hrc']; exact hcP
      have h2c : 2 * c.toNat ≥ q := by have := hcP.1; omega
      have hjn : (2 * c - q).toNat = 2 * c.toNat - q := by omega
      have hjq : 2 * c.toNat - q < q := by omega
      obtain ⟨hj1, hjR⟩ := hI.radOK (2 * c.toNat - q) hjq
      have hmi := mirror_init hcP' (by omega) (by omega) (by omega) hjR
      rw [if_pos hqr, hjn]
      by_cases hlt : rad[2 * c.toNat - q]! < r - q
      · rw [if_pos hlt]
        have hex := mirror_exact hcP' (by omega) (by omega) (by omega) hjR (by omega)
        refine ⟨hj1, hex.2.1, fun _ _ k hk => ?_, fun k hk1 hk2 => ?_⟩
        · have a := rad_max hk hex.2.1; have b := rad_max hex hk.2.1; omega
        · have a := rad_max hk2 hex.2.1; have b := rad_max hex hk2.2.1; omega
      · rw [if_neg hlt]
        rw [Nat.min_eq_right (by omega)] at hmi
        refine ⟨by omega, by rw [show (r - q).toNat = r.toNat - q by omega]; exact hmi, fun _ h => absurd h hlt,
          fun k hk1 hk2 => by omega⟩
  · rw [if_neg hqr]
    refine ⟨le_refl _, P_one hq, fun h => absurd h hqr, fun k hk1 hk2 => by omega⟩

theorem mainInv_step {s : Array T} {m : Nat} {rad : Array Int} {c r : Int} {q k : Nat}
    (hI : MainInv s m rad c r q) (hq : q < m) (hk : IsRad (sf s) m q k) :
    MainInv s m (set rad q k) (if (q : Int) + k > r then q else c) (if (q : Int) + k > r then q + k else r) (q + 1) := by
  have hk1 := hk.1
  have hkm := hk.2.1.2.1
  have hc0 := hI.c0
  have hr0 := hI.r0
  have hset : ∀ x : Nat, (set rad q k)[x]! = if x = q then (k : Int) else rad[x]! := by
    intro x; rw [getElemBang_set _ _ _ _ (by rw [hI.sz]; simpa using hq)]; simp
  refine ⟨by simp [set, hI.sz], fun x hx => ?_, by split <;> [omega; exact hI.c0], by split <;> [omega; exact hI.r0],
    by split <;> [omega; exact hI.rm], Or.inr ?_⟩
  · rw [hset]
    by_cases hxq : x = q
    · rw [if_pos hxq]; subst hxq; exact ⟨by omega, by simpa using hk⟩
    · rw [if_neg hxq]; exact hI.radOK x (by omega)
  · have hmax : ∀ x < q, x + rad[x]!.toNat ≤ r.toNat := by
      rcases hI.reach with ⟨rfl, -, -⟩ | ⟨-, -, h⟩
      · intro x hx; omega
      · exact h
    split
    · rename_i hgt
      refine ⟨by omega, by rw [hset, if_pos (by simp)], fun x hx => ?_⟩
      rw [hset]
      by_cases hxq : x = q
      · rw [if_pos hxq]; subst hxq; simp; omega
      · rw [if_neg hxq]; have := hmax x (by omega); omega
    · rename_i hle
      rcases hI.reach with ⟨rfl, rfl, rfl⟩ | ⟨hcq, hrc, -⟩
      · simp at hle; omega
      · refine ⟨by omega, ?_, fun x hx => ?_⟩
        · rw [hset, if_neg (by omega)]; exact hrc
        · rw [hset]
          by_cases hxq : x = q
          · rw [if_pos hxq]; subst hxq; simp; omega
          · rw [if_neg hxq]; exact hmax x (by omega)

/-- The loop condition of the extension `while` is the match of positions `q - k` and `q + k`. -/
theorem cond_iff (s : Array T) {q k : Nat} (hk : k ≤ q) :
    (Cpp.mod ((q : Int) - k) 2 = 1 ∨ get s (Cpp.div ((q : Int) - k) 2) = get s (Cpp.div ((q : Int) + k) 2)) ↔
      E (sf s) (q - k) (q + k) := by
  have h1 : Cpp.mod ((q : Int) - k) 2 = (((q - k) % 2 : Nat) : Int) := by
    unfold Cpp.mod; rw [Int.tmod_eq_emod_of_nonneg (by omega)]; omega
  have h2 : (Cpp.div ((q : Int) - k) 2).toNat = (q - k) / 2 := by
    unfold Cpp.div; rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; omega
  have h3 : (Cpp.div ((q : Int) + k) 2).toNat = (q + k) / 2 := by
    unfold Cpp.div; rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; omega
  simp only [get, h1, h2, h3, E, sf]
  constructor
  · rintro (h | h)
    · left; omega
    · rcases Nat.mod_two_eq_zero_or_one (q - k) with he | ho
      · right; exact ⟨he, by omega, h⟩
      · left; omega
  · rintro (⟨h, -⟩ | ⟨-, -, h⟩)
    · left; omega
    · right; exact h

/-- The value stored for center `i` with radius `x`. -/
def ansOf (i : Int) (x : Int) : Int := if Cpp.mod i 2 = 0 then Cpp.div (x - 1) 2 * 2 + 1 else Cpp.div x 2 * 2

theorem ansOf_eq (i R : Nat) (hR : 1 ≤ R) :
    ansOf i R = ((if i % 2 = 0 then (R - 1) / 2 * 2 + 1 else R / 2 * 2 : Nat) : Int) := by
  unfold ansOf Cpp.mod Cpp.div
  rw [Int.tmod_eq_emod_of_nonneg (by omega), Int.tdiv_eq_ediv_of_nonneg (by omega),
    Int.tdiv_eq_ediv_of_nonneg (by omega)]
  split <;> split <;> omega

theorem kInit_eq (rad : Array Int) (c r : Int) (q : Nat) :
    (if decide ((q : Int) < r) then (if decide (get rad (2 * c - q) < r - q) then get rad (2 * c - q) else r - q) else 1)
      = kInit rad c r q := by
  simp [kInit, get]

theorem manacher_spec (s : Array T) (hn : s.size < 2 ^ 29) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.manacher_vec s
    ⦃⇓ r c => ⌜r.size = 2 * s.size - 1 ∧ (∀ i < 2 * s.size - 1, 0 ≤ r[i]! ∧
        2 * ((i + 1 - r[i]!.toNat) / 2) + r[i]!.toNat = i + 1 ∧
        PalAt (sf s) s.size ((i + 1 - r[i]!.toNat) / 2) r[i]!.toNat ∧
        ∀ lo len, 2 * lo + len = i + 1 → PalAt (sf s) s.size lo len → len ≤ r[i]!.toNat) ∧
      c ≤ t0 + 1 + 14 * s.size⌝⦄ := by
  mvcgen [cp.manacher_vec]
  case inv1 =>
    rename_i s0 h0 n0 hn0 m0 rad0
    exact ⇓⟨xs, st⟩ c => ⌜MainInv s (2 * s.size - 1) st.1 st.2.1 st.2.2 xs.prefix.length ∧
      c ≤ s0 + 1 + (2 * s.size - 1) + 2 * xs.prefix.length + st.2.2.toNat⌝
  case vc2.inv =>
    rename_i s0 h0 n0 hn0 m0 rad0 pref cur suff hr b rad ss c r s1 hinv k0
    exact ⟨fun k c => ⌜kInit b.1 b.2.1 b.2.2 pref.length ≤ k ∧ 1 ≤ k ∧
        P (sf s) (2 * s.size - 1) pref.length k.toNat ∧
        c = s1 + 1 + (k - kInit b.1 b.2.1 b.2.2 pref.length).toNat⌝,
      fun k c => ⌜kInit b.1 b.2.1 b.2.2 pref.length ≤ k ∧ IsRad (sf s) (2 * s.size - 1) pref.length k.toNat ∧
        c = s1 + 1 + (k - kInit b.1 b.2.1 b.2.2 pref.length).toNat + 1⌝,
      fun k => 2 * s.size - k.toNat⟩
  case vc5.step.pre =>
    rename_i s0 h0 n0 hn0 m0 rad0 pref cur suff hr b rad ss c r s1 hinv k0
    have hcur := range_cursor hr
    have hlen := range_prefix_length hr
    simp only [m0, n0, size] at hcur hlen
    simp only at hinv
    obtain ⟨hI, hcI⟩ := hinv
    have hq : pref.length < 2 * s.size - 1 := by omega
    obtain ⟨hk1, hkP, hkex, hkcost⟩ := kInit_ok hI hq
    simp only [k0, rad, ss, c, r, hcur, Int.zero_add, kInit_eq]
    refine ⟨⟨le_refl _, hk1, hkP, by simp⟩, ?_⟩
    simp only [fuel]; omega
  case vc3.step.isTrue =>
    rename_i s0 h0 n0 hn0 m0 rad0 pref cur suff hr b rad ss c r s1 hinv k0 kk s2 hcont hbrk
    have hcur := range_cursor hr
    have hlen := range_prefix_length hr
    simp only [m0, n0, size] at hcur hlen
    simp only at hinv
    obtain ⟨hI, hcI⟩ := hinv
    have hq : pref.length < 2 * s.size - 1 := by omega
    obtain ⟨hk1, hkP, hkex, hkcost⟩ := kInit_ok hI hq
    simp only at hcont ⊢
    obtain ⟨hki, hk1', hkP', hc⟩ := hcont
    simp only [m0, n0, size, hcur, Int.zero_add, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
      Bool.or_eq_false_iff, not_le, not_lt, decide_eq_true_eq] at hbrk
    refine ⟨hki, ⟨by omega, hkP', ?_⟩, by omega⟩
    have hkle := hkP'.1
    have hkm := hkP'.2.1
    by_cases h1 : kk.toNat = pref.length + 1
    · exact Or.inl h1
    · by_cases h2 : pref.length + kk.toNat = 2 * s.size - 1
      · exact Or.inr (Or.inl h2)
      · right; right
        intro he
        rcases hbrk with (h | h) | ⟨h3, h4⟩
        · omega
        · omega
        · have := (cond_iff s (q := pref.length) (k := kk.toNat) (by omega)).mpr he
          rw [show ((kk.toNat : Nat) : Int) = kk by omega] at this
          rcases this with h | h
          · exact absurd h (by simpa using h3)
          · exact h4 h
  case vc4.step.isFalse =>
    rename_i s0 h0 n0 hn0 m0 rad0 pref cur suff hr b rad ss c r s1 hinv k0 kk s2 hcont hcond k1
    have hcur := range_cursor hr
    have hlen := range_prefix_length hr
    simp only [m0, n0, size] at hcur hlen
    simp only at hinv
    obtain ⟨hI, hcI⟩ := hinv
    have hq : pref.length < 2 * s.size - 1 := by omega
    obtain ⟨hk1, hkP, hkex, hkcost⟩ := kInit_ok hI hq
    simp only at hcont ⊢
    obtain ⟨hki, hk1', hkP', hc⟩ := hcont
    simp only [m0, n0, size, hcur, Int.zero_add, Bool.not_eq_true', Bool.not_eq_false', Bool.and_eq_true,
      Bool.or_eq_true, decide_eq_true_eq] at hcond
    have hcond := Bool.eq_true_of_not_eq_false hcond
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hcond
    obtain ⟨⟨h1, h2⟩, h3⟩ := hcond
    have hE : E (sf s) (pref.length - kk.toNat) (pref.length + kk.toNat) := by
      have := (cond_iff s (q := pref.length) (k := kk.toNat) (by omega)).mp
      rw [show ((kk.toNat : Nat) : Int) = kk by omega] at this
      exact this h3
    have hP := P_succ hkP' (by omega) (by omega) hE
    simp only [k1]
    refine ⟨⟨by omega, by omega, by rw [show (kk + 1).toNat = kk.toNat + 1 by omega]; exact hP, by omega⟩, by omega⟩
  case vc6.step.post.success.isTrue =>
    rename_i s0 h0 n0 hn0 m0 rad0 pref cur suff hr b rad ss c r s1 hinv k0 kf rad2 hgt rnew s2 hdone
    have hcur := range_cursor hr
    have hlen := range_prefix_length hr
    simp only [m0, n0, size] at hcur hlen
    simp only at hinv
    obtain ⟨hI, hcI⟩ := hinv
    have hq : pref.length < 2 * s.size - 1 := by omega
    obtain ⟨hk1, hkP, hkex, hkcost⟩ := kInit_ok hI hq
    simp only at hdone
    obtain ⟨hki, hkR, hc2⟩ := hdone
    have hkf1 := hkR.1
    have hst := mainInv_step hI hq hkR
    have hcst := hkcost kf.toNat (by omega) hkR
    have hkfI : ((kf.toNat : Nat) : Int) = kf := by omega
    rw [hkfI] at hst hcst
    simp only [rad, ss, c, r, rad2, rnew, hcur, Int.zero_add] at hgt hst hcst ⊢
    simp only [decide_eq_true_eq] at hgt
    rw [if_pos hgt, if_pos hgt] at hst
    simp only [List.length_append, List.length_singleton]
    refine ⟨hst, ?_⟩
    have := hI.r0
    omega
  case vc7.step.post.success.isFalse =>
    rename_i s0 h0 n0 hn0 m0 rad0 pref cur suff hr b rad ss c r s1 hinv k0 kf rad2 hle s2 hdone
    have hcur := range_cursor hr
    have hlen := range_prefix_length hr
    simp only [m0, n0, size] at hcur hlen
    simp only at hinv
    obtain ⟨hI, hcI⟩ := hinv
    have hq : pref.length < 2 * s.size - 1 := by omega
    obtain ⟨hk1, hkP, hkex, hkcost⟩ := kInit_ok hI hq
    simp only at hdone
    obtain ⟨hki, hkR, hc2⟩ := hdone
    have hkf1 := hkR.1
    have hst := mainInv_step hI hq hkR
    have hcst := hkcost kf.toNat (by omega) hkR
    have hkfI : ((kf.toNat : Nat) : Int) = kf := by omega
    rw [hkfI] at hst hcst
    simp only [rad, ss, c, r, rad2, hcur, Int.zero_add] at hle hst hcst ⊢
    simp only [decide_eq_true_eq, not_lt] at hle
    rw [if_neg (by omega), if_neg (by omega)] at hst
    simp only [List.length_append, List.length_singleton]
    refine ⟨hst, ?_⟩
    have := hI.r0
    omega
  case vc8.isFalse.pre =>
    rename_i s0 h0 n0 hn0 m0 rad0
    simp only [rad0, m0, n0, size]
    refine ⟨⟨by simp [replicate]; omega, fun x hx => by simp at hx, le_refl _, le_refl _, by omega,
      Or.inl ⟨rfl, rfl, rfl⟩⟩, by simp; omega⟩
  case inv2 =>
    rename_i s0 h0 n0 hn0 m0 rad0 rr radf s1 hmain res0
    exact ⇓⟨xs, res⟩ c => ⌜res.size = 2 * s.size - 1 ∧
      (∀ i < xs.prefix.length, res[i]! = ansOf i rr.1[i]!) ∧ c = s1 + (2 * s.size - 1) + xs.prefix.length⌝
  case vc11.isFalse.post.success.pre =>
    rename_i s0 h0 n0 hn0 m0 rad0 rr radf s1 hmain res0
    simp only [res0, m0, n0, size]
    exact ⟨by simp [replicate]; omega, fun i hi => by simp at hi, by simp; omega⟩
  case vc9.step.isTrue =>
    rename_i s0 h0 n0 hn0 m0 rad0 rr radf s1 hmain res0 pref cur suff hr b s2 hinv hpar res1
    have hcur := range_cursor hr
    have hlen := range_prefix_length hr
    simp only [m0, n0, size] at hcur hlen
    simp only at hinv ⊢
    obtain ⟨h1, h2, h3⟩ := hinv
    simp only [res1, radf]
    refine ⟨by simp [set, h1], fun i hi => ?_, by simp; omega⟩
    simp only [List.length_append, List.length_singleton] at hi
    rw [getElemBang_set _ _ _ _ (by rw [h1]; omega)]
    by_cases hik : i = pref.length
    · rw [if_pos (by omega)]
      simp only [decide_eq_true_eq] at hpar
      simp only [ansOf, hcur, Int.zero_add] at hpar ⊢
      rw [if_pos (by rw [hik]; exact hpar)]
      simp [get, hik]
    · rw [if_neg (by omega)]; exact h2 i (by omega)
  case vc10.step.isFalse =>
    rename_i s0 h0 n0 hn0 m0 rad0 rr radf s1 hmain res0 pref cur suff hr b s2 hinv hpar res1
    have hcur := range_cursor hr
    have hlen := range_prefix_length hr
    simp only [m0, n0, size] at hcur hlen
    simp only at hinv ⊢
    obtain ⟨h1, h2, h3⟩ := hinv
    simp only [res1, radf]
    refine ⟨by simp [set, h1], fun i hi => ?_, by simp; omega⟩
    simp only [List.length_append, List.length_singleton] at hi
    rw [getElemBang_set _ _ _ _ (by rw [h1]; omega)]
    by_cases hik : i = pref.length
    · rw [if_pos (by omega)]
      simp only [decide_eq_true_eq] at hpar
      simp only [ansOf, hcur, Int.zero_add] at hpar ⊢
      rw [if_neg (by rw [hik]; exact hpar)]
      simp [get, hik]
    · rw [if_neg (by omega)]; exact h2 i (by omega)
  case vc12.isFalse.post.success.post.success =>
    rename_i s0 h0 n0 hn0 m0 rad0 rr radf s1 hmain res0 rres s2 hres
    simp only [m0, n0, size, range_length] at hmain hres
    obtain ⟨hI, hc1⟩ := hmain
    obtain ⟨h1, h2, h3⟩ := hres
    have hm : ((2 * (s.size : Int) - 1) - 0).toNat = 2 * s.size - 1 := by omega
    rw [hm] at hI hc1 h2 h3
    have hn1 : 1 ≤ s.size := by
      rcases Nat.eq_zero_or_pos s.size with h | h
      · exact absurd (by simp [n0, size, h]) hn0
      · exact h
    refine ⟨h1, fun i hi => ?_, ?_⟩
    · obtain ⟨hr1, hrR⟩ := hI.radOK i hi
      rw [h2 i hi, show rr.1[i]! = ((rr.1[i]!.toNat : Nat) : Int) by omega, ansOf_eq i _ (by omega)]
      simp only [Int.toNat_natCast]
      exact ⟨by omega, answer hn1 hi hrR⟩
    · have := hI.rm; omega
  case vc1.isTrue =>
    rename_i s0 h0 n0 hn0
    simp only [n0, size, decide_eq_true_eq] at hn0
    have h0' : s.size = 0 := by omega
    simp [h0']; omega
  all_goals simp

theorem signed_size (s : Array Int) (h : s.size < 2 ^ 31) :
    toSigned 32 (UInt64.ofInt (size s)).toNat = s.size := by
  rw [size, UInt64.ofInt, Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]
  have h64 : s.size < UInt64.size := by
    change s.size < 2 ^ 64
    omega
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt h64]
  rw [toSigned, Nat.mod_eq_of_lt (by omega : s.size < 2 ^ 32)]
  simp only [show s.size < 2 ^ (32 - 1) from h, ↓reduceIte]

theorem copy_eq {r s : Array Int} (h1 : r.size = s.size) (h2 : ∀ j < s.size, r[j]! = s[j]!) : r = s := by
  refine Array.ext h1 (fun j hj _ => ?_)
  have := h2 j (by omega)
  rwa [getElem!_pos r j hj, getElem!_pos s j (by omega)] at this

theorem manacher_spec' (s : Array T) (t0 : Nat) :
    ⦃fun c => ⌜c = t0 ∧ s.size < 2 ^ 29⌝⦄ cp.manacher_vec s
    ⦃⇓ r c => ⌜r.size = 2 * s.size - 1 ∧ (∀ i < 2 * s.size - 1, 0 ≤ r[i]! ∧
        2 * ((i + 1 - r[i]!.toNat) / 2) + r[i]!.toNat = i + 1 ∧
        PalAt (sf s) s.size ((i + 1 - r[i]!.toNat) / 2) r[i]!.toNat ∧
        ∀ lo len, 2 * lo + len = i + 1 → PalAt (sf s) s.size lo len → len ≤ r[i]!.toNat) ∧
      c ≤ t0 + 1 + 14 * s.size⌝⦄ := by
  apply Triple.iff.mpr
  intro st hst
  simp at hst
  obtain ⟨h1, h2⟩ := hst
  exact Triple.iff.mp (manacher_spec s h2 t0) st (by simp [h1])

/-- The `std::string` overload (characters as their `char` values). -/
theorem manacher_string_spec (s : Array Int) (hn : s.size < 2 ^ 29) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.manacher_string s
    ⦃⇓ r c => ⌜r.size = 2 * s.size - 1 ∧ (∀ i < 2 * s.size - 1, 0 ≤ r[i]! ∧
        2 * ((i + 1 - r[i]!.toNat) / 2) + r[i]!.toNat = i + 1 ∧
        PalAt (sf s) s.size ((i + 1 - r[i]!.toNat) / 2) r[i]!.toNat ∧
        ∀ lo len, 2 * lo + len = i + 1 → PalAt (sf s) s.size lo len → len ≤ r[i]!.toNat) ∧
      c ≤ t0 + 2 + 16 * s.size⌝⦄ := by
  have hsz := signed_size s (by omega)
  simp only [cp.manacher_string, hsz]
  mvcgen [manacher_spec']
  case inv1 =>
    exact ⇓⟨xs, v⟩ c => ⌜v.size = s.size ∧ (∀ j < xs.prefix.length, v[j]! = s[j]!) ∧
      c = t0 + 1 + s.size + xs.prefix.length⌝
  case vc1.step =>
    rename_i pref cur suff hr b st hinv
    have hcur := range_cursor hr
    have hlen := range_prefix_length hr
    simp at hinv hlen ⊢
    obtain ⟨h1, h2, h3⟩ := hinv
    refine ⟨by simp [h1], fun j hj => ?_, by omega⟩
    rw [getElemBang_set _ _ _ _ (by omega)]
    split
    · simp [get]; congr 1; omega
    · exact h2 j (by omega)
  case vc2.pre =>
    simp [replicate]; omega
  case vc3.post.success.pre =>
    rename_i s0 h0 r s1 hinv
    simp [range_length] at hinv
    rw [copy_eq hinv.1 (fun j hj => hinv.2.1 j hj)]
    simp; omega
  case vc4.post.success.post.success =>
    rename_i s0 h0 r1 s1 hinv r s2
    simp [range_length] at hinv
    obtain ⟨h1, h2, h3⟩ := hinv
    rw [copy_eq h1 (fun j hj => h2 j hj)]
    intro e1 e2 e3
    exact ⟨e1, e2, by omega⟩
  all_goals simp

end Proofs.Cpp.Manacher
