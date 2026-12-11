import Proofs.Cpp.Gen.MaxIndependentSet
import Proofs.Math.MaxIndependentMath
import Proofs.Cpp.ChromaticNumber

/-! # `max_independent_set` (library/graph/max_independent_set.hpp)

`bs` is the set of a bitmask. `rec_spec` is the recursion (by the fuel), and `max_independent_set_spec`: the result is
a maximum independent set, in `O(1.381^n n + m)` steps. -/

open Std.Do Proofs.Cpp Proofs.Cpp.Gen Proofs.Math.MaxIndependent
open Proofs.Cpp.MinimumArborescence (rget rset rrep size_nat)
open Proofs.Cpp.EulerianTrail (range_at)
open Proofs.Cpp.ChromaticNumber (EE Msk msk_set Graph shl_one)

namespace Proofs.Cpp.MaxIndependentSet

/-- The elements of the set of a bitmask. -/
def bs (s : Int) : Finset Nat := (Finset.range 64).filter fun j => s.toNat.testBit j = true

/-- A set of the vertices less than `n`. -/
def Ok (n : Nat) (s : Int) : Prop := 0 ≤ s ∧ s < ((2 ^ n : Nat) : Int)

variable {n m : Nat} {fr to_ adj : Array Int} {R : Nat → Nat → Prop}

theorem Ok.lt {s : Int} (h : Ok n s) : s.toNat < 2 ^ n := by have := h.1; have := h.2; omega

theorem Ok.bit {s : Int} (h : Ok n s) {j : Nat} (hj : s.toNat.testBit j = true) : j < n := by
  by_contra hc
  rw [Proofs.BitwiseMath.testBit_high h.lt (by omega)] at hj
  cases hj

theorem Ok.mem (hn : n ≤ 62) {s : Int} (h : Ok n s) (j : Nat) : j ∈ bs s ↔ s.toNat.testBit j = true := by
  simp only [bs, Finset.mem_filter, Finset.mem_range]
  exact ⟨fun a => a.2, fun a => ⟨by have := h.bit a; omega, a⟩⟩

theorem Ok.of {k : Nat} (h : k < 2 ^ n) : Ok n (k : Int) := ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr h⟩

theorem ok_zero : Ok n 0 := ⟨le_rfl, by have := Nat.two_pow_pos n; omega⟩

theorem bs_zero : bs 0 = ∅ := by simp [bs]

theorem Ok.ext (hn : n ≤ 62) {s : Int} (h : Ok n s) (h0 : bs s = ∅) : s = 0 := by
  have : s.toNat = 0 := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.zero_testBit]
    by_contra hc
    have := (h.mem hn j).mpr (by simpa using hc)
    rw [h0] at this; simp at this
  have := h.1; omega

theorem Ok.eq {s : Int} (h : Ok n s) : s = (s.toNat : Int) := by have := h.1; omega

theorem ok_and {a b : Int} (ha : Ok n a) (hb : Ok n b) : Ok n (land a b) ∧ (land a b).toNat = a.toNat &&& b.toNat := by
  rw [ha.eq, hb.eq]
  exact ⟨Ok.of (Proofs.BitwiseMath.and_lt ha.lt), rfl⟩

theorem ok_xor {a b : Int} (ha : Ok n a) (hb : Ok n b) : Ok n (lxor a b) ∧ (lxor a b).toNat = a.toNat ^^^ b.toNat := by
  rw [ha.eq, hb.eq]
  exact ⟨Ok.of (Proofs.BitwiseMath.xor_lt ha.lt hb.lt), rfl⟩

theorem ok_one {v : Nat} (hv : v < n) : Ok n (shl 1 (v : Int)) ∧ (shl 1 (v : Int)).toNat = 2 ^ v := by
  rw [shl_one]
  exact ⟨Ok.of (Nat.pow_lt_pow_right (by norm_num) hv), rfl⟩

theorem bs_and (hn : n ≤ 62) {a b : Int} (ha : Ok n a) (hb : Ok n b) (j : Nat) :
    j ∈ bs (land a b) ↔ j ∈ bs a ∧ j ∈ bs b := by
  rw [(ok_and ha hb).1.mem hn, (ok_and ha hb).2, ha.mem hn, hb.mem hn, Nat.testBit_and, Bool.and_eq_true]

theorem bs_xor (hn : n ≤ 62) {a b : Int} (ha : Ok n a) (hb : Ok n b) (j : Nat) :
    j ∈ bs (lxor a b) ↔ ¬ (j ∈ bs a ↔ j ∈ bs b) := by
  rw [(ok_xor ha hb).1.mem hn, (ok_xor ha hb).2, ha.mem hn, hb.mem hn, Nat.testBit_xor]
  cases a.toNat.testBit j <;> cases b.toNat.testBit j <;> simp

theorem bs_one (hn : n ≤ 62) {v : Nat} (hv : v < n) (j : Nat) : j ∈ bs (shl 1 (v : Int)) ↔ j = v := by
  rw [(ok_one hv).1.mem hn, (ok_one hv).2, Nat.testBit_two_pow, decide_eq_true_eq, eq_comm]

theorem bs_erase (hn : n ≤ 62) {s : Int} {v : Nat} (h : Ok n s) (hv : v ∈ bs s) :
    Ok n (lxor s (shl 1 (v : Int))) ∧ bs (lxor s (shl 1 (v : Int))) = (bs s).erase v := by
  have hvn := h.bit ((h.mem hn v).mp hv)
  refine ⟨(ok_xor h (ok_one hvn).1).1, ?_⟩
  ext j
  rw [bs_xor hn h (ok_one hvn).1, bs_one hn hvn, Finset.mem_erase]
  by_cases c : j = v
  · subst c; simp [hv]
  · simp [c]

theorem bs_insert (hn : n ≤ 62) {s : Int} {v : Nat} (h : Ok n s) (hvn : v < n) (hv : v ∉ bs s) :
    Ok n (lxor s (shl 1 (v : Int))) ∧ bs (lxor s (shl 1 (v : Int))) = insert v (bs s) := by
  refine ⟨(ok_xor h (ok_one hvn).1).1, ?_⟩
  ext j
  rw [bs_xor hn h (ok_one hvn).1, bs_one hn hvn, Finset.mem_insert]
  by_cases c : j = v
  · subst c; simp [hv]
  · simp [c]

theorem bs_nb (hn : n ≤ 62) (hA : Msk n R adj) {s : Int} {v : Nat} (hR : ∀ u w, R u w → w < n) (h : Ok n s) (hv : v < n) :
    Ok n (land (get adj (v : Int)) s) ∧ bs (land (get adj (v : Int)) s) = nb R (bs s) v := by
  obtain ⟨A, h1, h2⟩ := hA.2 v hv
  have hok : Ok n (get adj (v : Int)) := by
    rw [rget, h1]
    refine Ok.of (Proofs.BitwiseMath.lt_of_testBit fun j hj => ?_)
    by_contra hc
    have := hR _ _ ((h2 j).mp (by simpa using hc))
    omega
  refine ⟨(ok_and hok h).1, ?_⟩
  ext j
  rw [bs_and hn hok h, mem_nb, hok.mem hn, rget, h1, Int.toNat_natCast, h2, and_comm]

theorem bs_sdiff (hn : n ≤ 62) {a b : Int} (ha : Ok n a) (hb : Ok n b) (hs : bs b ⊆ bs a) :
    Ok n (lxor a b) ∧ bs (lxor a b) = bs a \ bs b := by
  refine ⟨(ok_xor ha hb).1, ?_⟩
  ext j
  rw [bs_xor hn ha hb, Finset.mem_sdiff]
  have := @hs j
  tauto

theorem popcount_card (w s : Nat) : popcount w s = ((Finset.range w).filter fun j => s.testBit j = true).card := by
  induction w generalizing s with
  | zero => simp [popcount]
  | succ w ih =>
    rw [popcount, ih, Finset.card_filter, Finset.card_filter, Finset.sum_range_succ']
    simp only [Nat.testBit_succ, Nat.testBit_zero, decide_eq_true_eq]
    split <;> omega

theorem word {s : Nat} (h : s < 2 ^ 64) : (UInt64.ofInt (s : Int)).toNat = s := by
  have h1 : (UInt64.ofInt (s : Int)) = UInt64.ofNat ((s : Int) % 2 ^ 64).toNat := rfl
  have h2 : ((s : Int) % 2 ^ 64).toNat = s := by omega
  rw [h1, h2]
  exact UInt64.toNat_ofNat_of_lt' h

attribute [local irreducible] popcount

theorem size_spec {s : Int} (hn : n ≤ 62) (h : Ok n s) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.set_size s ⦃⇓ r c => ⌜r = ((bs s).card : Int) ∧ c = t0 + 2⌝⦄ := by
  have h1 : 2 ^ n ≤ 2 ^ 62 := Nat.pow_le_pow_right (by norm_num) hn
  have h2 := h.lt
  have key : Int.ofNat (popcount 64 (UInt64.ofInt s).toNat) = ((bs s).card : Int) := by
    rw [h.eq, word (by omega), popcount_card]; rfl
  mvcgen [cp.set_size]
  rename_i s0 h0
  exact ⟨key, by omega⟩

theorem bit_iff {s : Int} (hn : n ≤ 62) (h : Ok n s) (v : Nat) : land (shr s (v : Int)) 1 = 1 ↔ v ∈ bs s := by
  rw [h.mem hn, h.eq]
  have e : shr (s.toNat : Int) (v : Int) = ((s.toNat >>> v : Nat) : Int) := by
    simp [shr, Int.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  rw [e, show land ((s.toNat >>> v : Nat) : Int) 1 = ((s.toNat >>> v &&& 1 : Nat) : Int) from rfl, Nat.and_one_is_mod,
    Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq, Nat.shiftRight_eq_div_pow, Int.toNat_natCast]
  omega

/-- The vertex to branch on. -/
def Branch (R : Nat → Nat → Prop) (X : Finset Nat) (v : Nat) : Prop :=
  v ∈ X ∧ ((nb R X v).card ≤ 1 ∨ ∀ u ∈ X, 2 ≤ (nb R X u).card ∧ (nb R X u).card ≤ (nb R X v).card)

theorem branch_spec (hn : n ≤ 62) (hA : Msk n R adj) (hR : ∀ u w, R u w → w < n) {s : Int} (h : Ok n s) (hne : s ≠ 0)
    (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.branch_vertex adj s
    ⦃⇓ r c => ⌜(∃ v : Nat, r = (v : Int) ∧ Branch R (bs s) v) ∧ c ≤ t0 + 1 + 3 * n⌝⦄ := by
  have hz : size adj = (n : Int) := size_nat hA.1
  have hS := fun (x : Int) (hx : Ok n x) => size_spec hn hx
  mvcgen [cp.branch_vertex, hS]
  case inv1 =>
    exact ⇓⟨xs, ret, best, most⟩ c => ⌜c ≤ t0 + 1 + 3 * n ∧ ((xs.suffix ≠ [] → ret = none) ∧ (ret = none → c ≤ t0 + 1 + 3 * xs.prefix.length)) ∧
      (∀ x, ret = some x → ∃ v : Nat, x = (v : Int) ∧ v ∈ bs s ∧ (nb R (bs s) v).card ≤ 1) ∧
      (ret = none → (∀ u ∈ bs s, u < xs.prefix.length → 2 ≤ (nb R (bs s) u).card ∧ ((nb R (bs s) u).card : Int) ≤ most) ∧
        ((most = -1 ∧ ∀ u ∈ bs s, ¬ u < xs.prefix.length) ∨
          ∃ v : Nat, best = (v : Int) ∧ v ∈ bs s ∧ most = ((nb R (bs s) v).card : Int)))⌝
  case vc1.hx =>
    rename_i s0 h0 nn b0 m0 pref cur suff hr b s1 be mo s2 hI hc
    obtain ⟨rfl, hl⟩ := range_at hr
    have hl : pref.length < (size adj).toNat := hl
    rw [hz, Int.toNat_natCast] at hl
    exact (bs_nb hn hA hR h hl).1
  case vc2.step.isTrue.post.success.isTrue =>
    rename_i s0 h0 nn b0 m0 pref cur suff hr b s1 be mo s2 hI hc r hd s3 hq
    obtain ⟨g0, g1, g2, g3⟩ := hI
    obtain ⟨rfl, hl⟩ := range_at hr
    have hl : pref.length < (size adj).toNat := hl
    rw [hz, Int.toNat_natCast] at hl
    have hc := (bit_iff hn h _).mp (of_decide_eq_true hc)
    have hd : r ≤ 1 := of_decide_eq_true hd
    obtain ⟨q1, q2⟩ := hq
    rw [(bs_nb hn hA hR h hl).2] at q1
    have hnone := g1.1 (by simp)
    have g1 := g1.2 hnone
    dsimp only at g1
    refine ⟨by omega, ⟨fun e => absurd rfl e, fun e => by simp at e⟩, fun x hx => ⟨pref.length, ?_, hc, by omega⟩, fun e => by simp at e⟩
    simpa using hx.symm
  case vc3.step.isTrue.post.success.isFalse.isTrue =>
    rename_i s0 h0 nn b0 m0 pref cur suff hr b s1 be mo s2 hI hc r hd hm s3 hq
    obtain ⟨g0, g1, g2, g3⟩ := hI
    obtain ⟨rfl, hl⟩ := range_at hr
    have hl : pref.length < (size adj).toNat := hl
    rw [hz, Int.toNat_natCast] at hl
    have hc := (bit_iff hn h _).mp (of_decide_eq_true hc)
    have hd : ¬ r ≤ 1 := by simpa using hd
    have hm : r > mo := of_decide_eq_true hm
    obtain ⟨q1, q2⟩ := hq
    rw [(bs_nb hn hA hR h hl).2] at q1
    have hnone := g1.1 (by simp)
    have g1 := g1.2 hnone
    obtain ⟨g4, g5⟩ := g3 hnone
    dsimp only at g1 g4
    simp only [List.length_append, List.length_singleton]
    refine ⟨by omega, ⟨fun _ => by trivial, fun _ => by omega⟩, fun x hx => by simp at hx, fun _ => ⟨fun u hu hlt => ?_,
      Or.inr ⟨pref.length, rfl, hc, q1⟩⟩⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with c | rfl
    · have := g4 u hu c
      exact ⟨this.1, this.2.trans (le_of_lt hm)⟩
    · exact ⟨by omega, by omega⟩
  case vc4.step.isTrue.post.success.isFalse.isFalse =>
    rename_i s0 h0 nn b0 m0 pref cur suff hr b s1 be mo s2 hI hc r hd hm s3 hq
    obtain ⟨g0, g1, g2, g3⟩ := hI
    obtain ⟨rfl, hl⟩ := range_at hr
    have hl : pref.length < (size adj).toNat := hl
    rw [hz, Int.toNat_natCast] at hl
    have hc := (bit_iff hn h _).mp (of_decide_eq_true hc)
    have hd : ¬ r ≤ 1 := by simpa using hd
    have hm : ¬ r > mo := by simpa using hm
    obtain ⟨q1, q2⟩ := hq
    rw [(bs_nb hn hA hR h hl).2] at q1
    have hnone := g1.1 (by simp)
    have g1 := g1.2 hnone
    obtain ⟨g4, g5⟩ := g3 hnone
    dsimp only at g1 g4 g5
    simp only [List.length_append, List.length_singleton]
    refine ⟨by omega, ⟨fun _ => by trivial, fun _ => by omega⟩, fun x hx => by simp at hx, fun _ => ⟨fun u hu hlt => ?_, Or.inr ?_⟩⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with c | rfl
      · exact g4 u hu c
      · exact ⟨by omega, by omega⟩
    · rcases g5 with ⟨g5, -⟩ | g5
      · have g5 : mo = -1 := g5
        omega
      · exact g5
  case vc5.step.isFalse =>
    rename_i s0 h0 nn b0 m0 pref cur suff hr b s1 be mo s2 hI hc
    obtain ⟨g0, g1, g2, g3⟩ := hI
    obtain ⟨rfl, hl⟩ := range_at hr
    have hl : pref.length < (size adj).toNat := hl
    rw [hz, Int.toNat_natCast] at hl
    have hc : pref.length ∉ bs s := fun e => hc (decide_eq_true ((bit_iff hn h _).mpr e))
    have hnone := g1.1 (by simp)
    have g1 := g1.2 hnone
    obtain ⟨g4, g5⟩ := g3 hnone
    dsimp only at g1 g4 g5
    simp only [List.length_append, List.length_singleton]
    have hne : ∀ u ∈ bs s, u < pref.length + 1 → u < pref.length := fun u hu hlt => by
      have : u ≠ pref.length := fun e => hc (e ▸ hu)
      omega
    exact ⟨by omega, ⟨fun _ => by trivial, fun _ => by omega⟩, fun x hx => by simp at hx, fun _ => ⟨fun u hu hlt => g4 u hu (hne u hu hlt),
      g5.imp (fun a => ⟨a.1, fun u hu hlt => a.2 u hu (hne u hu hlt)⟩) id⟩⟩
  case vc6.pre =>
    rename_i s0 h0 nn b0 m0
    exact ⟨by omega, ⟨fun _ => by trivial, fun _ => by simp; omega⟩, fun x hx => by simp at hx, fun _ => ⟨fun u hu hlt => absurd hlt (by simp),
      Or.inl ⟨rfl, fun u hu hlt => absurd hlt (by simp)⟩⟩⟩
  case vc7.post.success.h_1 =>
    rename_i s0 h0 nn b0 m0 r ret st be a hx s1 hI
    obtain ⟨g0, g1, g2, g3⟩ := hI
    obtain ⟨v, e, h1, h2⟩ := g2 a hx
    exact ⟨⟨v, e, h1, Or.inl h2⟩, g0⟩
  case vc8.post.success.h_2 =>
    rename_i s0 h0 nn b0 m0 r ret st be hx s1 hI
    obtain ⟨g0, g1, g2, g3⟩ := hI
    obtain ⟨g4, g5⟩ := g3 hx
    have hl : (range 0 nn).length = n := by rw [range_length]; show (size adj - 0).toNat = n; omega
    dsimp only at g4 g5
    rw [hl] at g4 g5
    have hlt : ∀ u ∈ bs s, u < n := fun u hu => h.bit ((h.mem hn u).mp hu)
    refine ⟨?_, g0⟩
    rcases g5 with ⟨-, g5⟩ | ⟨v, e, h1, h2⟩
    · exfalso
      refine hne (h.ext hn (Finset.eq_empty_of_forall_notMem fun u hu => g5 u hu (hlt u hu)))
    · refine ⟨v, e, h1, Or.inr fun u hu => ?_⟩
      have := g4 u hu (hlt u hu)
      exact ⟨this.1, by have := this.2; omega⟩
  all_goals first | exact ExceptConds.entails_false | simp

/-- The sets of the calls. -/
theorem prep (hn : n ≤ 62) (hA : Msk n R adj) (hR : ∀ u w, R u w → w < n) (hi : ∀ u, ¬ R u u) {s : Int} {v : Nat}
    (h : Ok n s) (hv : v ∈ bs s) :
    v < n ∧ (Ok n (lxor s (shl 1 (v : Int))) ∧ bs (lxor s (shl 1 (v : Int))) = (bs s).erase v) ∧
      (Ok n (land (get adj (v : Int)) s) ∧ bs (land (get adj (v : Int)) s) = nb R (bs s) v) ∧
      (Ok n (lxor (lxor s (shl 1 (v : Int))) (land (get adj (v : Int)) s)) ∧
        bs (lxor (lxor s (shl 1 (v : Int))) (land (get adj (v : Int)) s)) = (bs s).erase v \ nb R (bs s) v) := by
  have hvn := h.bit ((h.mem hn v).mp hv)
  have h1 := bs_erase hn h hv
  have h2 := bs_nb hn hA hR h hvn
  refine ⟨hvn, h1, h2, ?_⟩
  have h3 := bs_sdiff hn h1.1 h2.1 (by
    rw [h1.2, h2.2]
    intro u hu
    rw [mem_nb] at hu
    exact Finset.mem_erase.mpr ⟨fun e => hi v (e ▸ hu.2), hu.1⟩)
  rw [h1.2, h2.2] at h3
  exact h3

theorem rec_spec (hn : n ≤ 62) (hA : Msk n R adj) (hR : ∀ u w, R u w → w < n) (hi : ∀ u, ¬ R u u)
    (hs : ∀ u w, R u w → R w u) (fu : Nat) : ∀ (s : Int), Ok n s → (bs s).card < fu → ∀ (t0 : Nat),
    ⦃fun c => ⌜c = t0⌝⦄ cp.independent_subset_rec fu adj s
    ⦃⇓ r c => ⌜Ok n r ∧ Opt R (bs s) (bs r) ∧ c ≤ t0 + (3 * n + 10) * calls (bs s).card ∧
      (Low R (bs s) → c ≤ t0 + (3 * n + 10) * (1 + calls ((bs s).card - 2)))⌝⦄ := by
  have hS := fun (x : Int) (hx : Ok n x) => size_spec hn hx
  have hB := fun (x : Int) (hx : Ok n x) (h0 : x ≠ 0) => branch_spec hn hA hR hx h0
  induction fu with
  | zero => intro s _ h; omega
  | succ fu ih =>
  intro s hok hf t0
  rw [cp.independent_subset_rec]
  have hC := fun (x : Int) (hx : Ok n x) (hc : (bs x).card < fu) => ih x hx hc
  generalize cp.independent_subset_rec fu = g at hC ⊢
  mvcgen [hS, hB, hC]
  case vc1.succ.isTrue =>
    rename_i s0 h0 hz
    have hz : s = 0 := of_decide_eq_true hz
    have := calls_pos (bs s).card
    subst hz
    rw [bs_zero]
    refine ⟨ok_zero, opt_empty, ?_, fun hl => ?_⟩
    · simp only [Finset.card_empty, calls]; omega
    · obtain ⟨-, u, hu, -⟩ := hl; simp at hu
  case vc3.h0 =>
    rename_i s0 h0 hz
    simpa using hz
  case vc4.hx =>
    rename_i s0 h0 hz v0 oth nr s1 hb
    obtain ⟨⟨v, rfl, hb⟩, -⟩ := hb
    exact (prep hn hA hR hi hok hb.1).2.2.2.1
  case vc5.hc =>
    rename_i s0 h0 hz v0 oth nr s1 hb
    obtain ⟨⟨v, rfl, hb⟩, -⟩ := hb
    show (bs (lxor (lxor s _) _)).card < fu
    rw [(prep hn hA hR hi hok hb.1).2.2.2.2]
    have := card_rest hi hb.1
    omega
  case vc6.hx =>
    rename_i s0 h0 hz v0 oth nr s1 hb w wi s2 hw
    obtain ⟨⟨v, rfl, hb⟩, -⟩ := hb
    exact (prep hn hA hR hi hok hb.1).2.2.1.1
  case vc7.succ.isFalse.post.success.post.success.post.success.isTrue =>
    rename_i s0 h0 hz v0 oth nr s1 hb w wi s2 hw d hd s3 hq
    obtain ⟨⟨v, rfl, hb⟩, hb2⟩ := hb
    obtain ⟨p0, p1, p2, p3⟩ := prep hn hA hR hi hok hb.1
    obtain ⟨w1, w2, w3, -⟩ := hw
    rw [show bs (lxor oth nr) = _ from p3.2] at w2 w3
    obtain ⟨q1, q2⟩ := hq
    rw [show bs nr = _ from p2.2] at q1
    have hd : d ≤ 1 := of_decide_eq_true hd
    obtain ⟨i1, i2⟩ := bs_insert hn w1 p0 (notMem w2.1)
    have hr := card_rest hi hb.1
    refine ⟨i1, ?_, ?_, fun hl => ?_⟩
    · rw [show bs wi = _ from i2]
      exact opt_low hi hs hb.1 w2 (by omega)
    · have c1 : 1 + calls ((bs s).erase v \ nb R (bs s) v).card ≤ calls (bs s).card := by
        have := calls_le_succ ((bs s).erase v \ nb R (bs s) v).card
        have := calls_mono (show ((bs s).erase v \ nb R (bs s) v).card + 1 ≤ (bs s).card by omega)
        omega
      have c2 := Nat.mul_le_mul_left (3 * n + 10) c1
      rw [Nat.mul_add, Nat.mul_one] at c2
      omega
    · have := hl.1 v hb.1
      have c1 := calls_mono (show ((bs s).erase v \ nb R (bs s) v).card ≤ (bs s).card - 2 by omega)
      have c2 := Nat.mul_le_mul_left (3 * n + 10) c1
      rw [Nat.mul_add, Nat.mul_one]
      omega
  case vc8.hx =>
    rename_i s0 h0 hz v0 oth nr s1 hb w wi s2 hw d hd s3 hq
    obtain ⟨⟨v, rfl, hb⟩, -⟩ := hb
    exact (prep hn hA hR hi hok hb.1).2.1.1
  case vc9.hc =>
    rename_i s0 h0 hz v0 oth nr s1 hb w wi s2 hw d hd s3 hq
    obtain ⟨⟨v, rfl, hb⟩, -⟩ := hb
    show (bs (lxor s _)).card < fu
    rw [(prep hn hA hR hi hok hb.1).2.1.2]
    have := Finset.card_erase_add_one hb.1
    omega
  case vc10.hx =>
    rename_i s0 h0 hz v0 oth nr s1 hb w wi s2 hw d hd s3 hq u s4 hu
    obtain ⟨⟨v, rfl, hb⟩, -⟩ := hb
    obtain ⟨p0, p1, p2, p3⟩ := prep hn hA hR hi hok hb.1
    obtain ⟨w1, w2, -⟩ := hw
    rw [show bs (lxor oth nr) = _ from p3.2] at w2
    exact (bs_insert hn w1 p0 (notMem w2.1)).1
  case vc11.hx =>
    rename_i s0 h0 hz v0 oth nr s1 hb w wi s2 hw d hd s3 hq u s4 hu p1 s5 hp1
    exact hu.1
  case vc12.succ.isFalse.post.success.post.success.post.success.isFalse.post.success.post.success.post.success =>
    rename_i s0 h0 hz v0 oth nr s1 hb w wi s2 hw d hd s3 hq u s4 hu c1 s5 hc1 c2 s6 hc2
    obtain ⟨⟨v, rfl, hb⟩, hb2⟩ := hb
    obtain ⟨p0, p1, p2, p3⟩ := prep hn hA hR hi hok hb.1
    obtain ⟨w1, w2, w3, -⟩ := hw
    rw [show bs (lxor oth nr) = _ from p3.2] at w2 w3
    obtain ⟨q1, q2⟩ := hq
    rw [show bs nr = _ from p2.2] at q1
    have hd : ¬ d ≤ 1 := by simpa using hd
    obtain ⟨i1, i2⟩ := bs_insert hn w1 p0 (notMem w2.1)
    have hr := card_rest hi hb.1
    obtain ⟨u1, u2, u3, u4⟩ := hu
    rw [show bs oth = _ from p1.2] at u2 u3 u4
    have he := Finset.card_erase_add_one hb.1
    obtain ⟨b1, b2⟩ := opt_branch hi hs hb.1 w2 u2
    obtain ⟨e1, e2⟩ := hc1
    obtain ⟨e3, e4⟩ := hc2
    rw [show bs wi = _ from i2] at e1
    have hall : ∀ u ∈ bs s, 2 ≤ (nb R (bs s) u).card ∧ (nb R (bs s) u).card ≤ (nb R (bs s) v).card := by
      rcases hb.2 with c | c
      · omega
      · exact c
    have hres : Ok n (if decide (c1 ≥ c2) = true then wi else u) ∧
        Opt R (bs s) (bs (if decide (c1 ≥ c2) = true then wi else u)) := by
      by_cases c : c1 ≥ c2
      · rw [decide_eq_true c, ite_eq_left rfl, show bs wi = _ from i2]
        exact ⟨i1, b1 (by omega)⟩
      · rw [decide_eq_false c, ite_eq_right (by simp)]
        exact ⟨u1, b2 (by omega)⟩
    refine ⟨hres.1, hres.2, ?_, fun hl => ?_⟩
    · have hcount : ∃ a b, calls ((bs s).erase v \ nb R (bs s) v).card ≤ a ∧ s4 ≤ s3 + (3 * n + 10) * b ∧
          1 + a + b ≤ calls (bs s).card := by
        by_cases h3 : 3 ≤ (nb R (bs s) v).card
        · refine ⟨calls ((bs s).card - 4), calls ((bs s).card - 1), calls_mono (by omega), ?_, ?_⟩
          · rw [show (bs s).card - 1 = ((bs s).erase v).card by omega]; exact u3
          · have := calls_three (show 4 ≤ (bs s).card by omega); omega
        · have h2 : ∀ u ∈ bs s, (nb R (bs s) u).card = 2 := fun u hu => by have := hall u hu; omega
          have hlow := u4 (low_erase hi hs hb.1 h2)
          refine ⟨calls ((bs s).card - 3), 1 + calls ((bs s).card - 3), calls_mono (by omega), ?_, ?_⟩
          · rw [show (bs s).card - 3 = ((bs s).erase v).card - 2 by omega]; exact hlow
          · have := calls_two (show 3 ≤ (bs s).card by omega); omega
      obtain ⟨a, b, f1, f2, f3⟩ := hcount
      have g1 := Nat.mul_le_mul_left (3 * n + 10) f1
      have g3 := Nat.mul_le_mul_left (3 * n + 10) f3
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_one] at g3
      omega
    · obtain ⟨-, x, hx, hx2⟩ := hl
      have := hall x hx
      omega
  all_goals first | exact ExceptConds.entails_false | simp

theorem subset_spec (hn : n ≤ 62) (hA : Msk n R adj) (hR : ∀ u w, R u w → w < n) (hi : ∀ u, ¬ R u u)
    (hs : ∀ u w, R u w → R w u) {s : Int} (h : Ok n s) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.independent_subset adj s
    ⦃⇓ r c => ⌜Ok n r ∧ Opt R (bs s) (bs r) ∧ c ≤ t0 + (3 * n + 10) * calls (bs s).card⌝⦄ := by
  have hc : (bs s).card < fuel := by
    have : (bs s).card ≤ 64 := by
      refine (Finset.card_le_card (Finset.filter_subset _ _)).trans ?_
      simp
    simp only [fuel]; omega
  have hC := rec_spec hn hA hR hi hs fuel s h hc
  unfold cp.independent_subset
  mvcgen [hC]
  case vc1.post.success =>
    rename_i s0 h0 r s1
    intro h1 h2 h3 _
    exact ⟨h1, h2, by omega⟩
  all_goals first | exact ExceptConds.entails_false | simp

/-- The edges as a relation. -/
def Adj (m : Nat) (fr to_ : Array Int) (v u : Nat) : Prop := EE fr to_ m u v ∨ EE fr to_ m v u

/-- The elements of `r` are a maximum independent set, in increasing order. -/
structure IsMax (n m : Nat) (fr to_ r : Array Int) : Prop where
  sorted : r.toList.Pairwise (· < ·)
  range : ∀ x ∈ r.toList, 0 ≤ x ∧ x < n
  ind : ∀ e < m, ¬ (fr[e]! ∈ r.toList ∧ to_[e]! ∈ r.toList)
  max : ∀ T : Finset Nat, (∀ x ∈ T, x < n) → (∀ e < m, ¬ ((fr[e]!).toNat ∈ T ∧ (to_[e]!).toNat ∈ T)) → T.card ≤ r.size

theorem adj_lt (hG : Graph n m fr to_) : ∀ u w, Adj m fr to_ u w → w < n := by
  rintro u w (⟨e, he, h1, h2⟩ | ⟨e, he, h1, h2⟩)
  · have := hG.f0 e he; omega
  · have := hG.t0 e he; omega

theorem isMax_of (hn : n ≤ 62) (hG : Graph n m fr to_) {s : Int} {r : Array Int} (h : Ok n s)
    (hO : Opt (Adj m fr to_) (Finset.range n) (bs s))
    (hr : r.toList = ((List.range n).filter fun v => decide (v ∈ bs s)).map fun (v : Nat) => (v : Int)) :
    IsMax n m fr to_ r := by
  have hm : ∀ x : Int, x ∈ r.toList ↔ ∃ v : Nat, x = (v : Int) ∧ v < n ∧ v ∈ bs s := fun x => by
    rw [hr, List.mem_map]
    constructor
    · rintro ⟨v, hv, rfl⟩
      rw [List.mem_filter, List.mem_range, decide_eq_true_eq] at hv
      exact ⟨v, rfl, hv.1, hv.2⟩
    · rintro ⟨v, rfl, h1, h2⟩
      exact ⟨v, by rw [List.mem_filter, List.mem_range, decide_eq_true_eq]; exact ⟨h1, h2⟩, rfl⟩
  constructor
  · rw [hr, List.pairwise_map]
    exact ((List.pairwise_lt_range (n := n)).filter _).imp fun h => by omega
  · intro x hx
    obtain ⟨v, rfl, h1, -⟩ := (hm x).mp hx
    omega
  · rintro e he ⟨h1, h2⟩
    obtain ⟨u, e1, -, hu⟩ := (hm _).mp h1
    obtain ⟨w, e2, -, hw⟩ := (hm _).mp h2
    exact hO.2.1 u hu w hw (Or.inr ⟨e, he, e1, e2⟩)
  · intro T hT hi
    have h1 := hO.2.2 T (fun x hx => Finset.mem_range.mpr (hT x hx)) (by
      rintro u hu w hw (⟨e, he, e1, e2⟩ | ⟨e, he, e1, e2⟩)
      · exact hi e he ⟨by rw [e1]; exact hw, by rw [e2]; exact hu⟩
      · exact hi e he ⟨by rw [e1]; exact hu, by rw [e2]; exact hw⟩)
    have h2 : r.size = ((List.range n).filter fun v => decide (v ∈ bs s)).length := by
      rw [← Array.length_toList, hr, List.length_map]
    have h3 : (bs s).card = ((List.range n).filter fun v => decide (v ∈ bs s)).length := by
      have nd : ((List.range n).filter fun v => decide (v ∈ bs s)).Nodup := List.nodup_range.filter _
      rw [← List.toFinset_card_of_nodup nd]
      congr 1
      ext v
      rw [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq]
      exact ⟨fun hv => ⟨h.bit ((h.mem hn v).mp hv), hv⟩, fun hv => hv.2⟩
    omega

/-- The result is a maximum independent set, in `O(1.381^n n + m)` steps. -/
theorem max_independent_set_spec (hn : n ≤ 62) (hG : Graph n m fr to_) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.max_independent_set (n : Int) fr to_
    ⦃⇓ r c => ⌜IsMax n m fr to_ r ∧ ∃ k, c ≤ t0 + 1 + 4 * n + m + (3 * n + 10) * k ∧ (k + 1) * 1000 ^ n ≤ 3 * 1381 ^ n⌝⦄ := by
  have hz : size fr = (m : Int) := size_nat hG.fs
  have hI := fun (a : Array Int) (s : Int) (hA : Msk n (Adj m fr to_) a) (h : Ok n s) =>
    subset_spec hn hA (adj_lt hG) (fun u h => h.elim (hG.irr u) (hG.irr u)) (fun u w h => h.symm) h
  have hfull : Ok n (shl 1 (n : Int) - 1) ∧ bs (shl 1 (n : Int) - 1) = Finset.range n := by
    rw [Proofs.Cpp.ChromaticNumber.full_cast]
    have hok : Ok n ((2 ^ n - 1 : Nat) : Int) := Ok.of (Proofs.Cpp.ChromaticNumber.full_lt n)
    refine ⟨hok, ?_⟩
    ext j
    rw [hok.mem hn, Int.toNat_natCast, Nat.testBit_two_pow_sub_one, decide_eq_true_eq, Finset.mem_range]
  mvcgen [cp.max_independent_set, hI]
  case inv1 =>
    exact ⇓⟨xs, adj⟩ c => ⌜Msk n (fun v u => EE fr to_ xs.prefix.length u v ∨ EE fr to_ xs.prefix.length v u) adj ∧
      c = t0 + 1 + n + xs.prefix.length⌝
  case inv2 =>
    rename_i s0 h0 mm t1 adj0 adj s hA r res s2 hr
    exact ⇓⟨xs, res⟩ c => ⌜res.toList = ((List.range xs.prefix.length).filter fun v => decide (v ∈ bs r)).map (fun (v : Nat) => (v : Int)) ∧
      c ≤ s2 + xs.prefix.length + xs.prefix.length⌝
  case vc1.step =>
    rename_i s0 h0 mm t1 adj0 pref cur suff hr adj s hI adj1 adj2
    obtain ⟨h1, h2⟩ := hI
    obtain ⟨rfl, hl⟩ := range_at hr
    have hl : pref.length < (size fr).toNat := hl
    rw [hz, Int.toNat_natCast] at hl
    dsimp only at h1 h2
    obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (hG.f0 _ hl).1
    obtain ⟨b, hb⟩ := Int.eq_ofNat_of_zero_le (hG.t0 _ hl).1
    have ha2 := (hG.f0 _ hl).2
    have hb2 := (hG.t0 _ hl).2
    have e1 : adj2 = set adj1 (b : Int) (lor (get adj1 (b : Int)) (shl 1 (a : Int))) := by
      show set adj1 (get to_ _) (lor (get adj1 (get to_ _)) (shl 1 (get fr _))) = _
      rw [rget, rget, ha, hb]
    have e2 : adj1 = set adj (a : Int) (lor (get adj (a : Int)) (shl 1 (b : Int))) := by
      show set adj (get fr _) (lor (get adj (get fr _)) (shl 1 (get to_ _))) = _
      rw [rget, rget, ha, hb]
    refine ⟨?_, by simp only [List.length_append, List.length_singleton]; omega⟩
    simp only [List.length_append, List.length_singleton]
    show Msk n _ adj2
    rw [e1, e2]
    have key : ∀ u v, EE fr to_ (pref.length + 1) u v ↔ EE fr to_ pref.length u v ∨ (u = a ∧ v = b) := fun u v => by
      constructor
      · rintro ⟨e, he, p, q⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp he with he | rfl
        · exact Or.inl ⟨e, he, p, q⟩
        · exact Or.inr ⟨by omega, by omega⟩
      · rintro (⟨e, he, p, q⟩ | ⟨rfl, rfl⟩)
        · exact ⟨e, by omega, p, q⟩
        · exact ⟨pref.length, by omega, ha, hb⟩
    refine msk_set (msk_set h1 (by omega) fun v u => Iff.rfl) (by omega) fun v u => ?_
    rw [key, key]
    constructor
    · rintro ((h | h) | (h | h))
      · exact Or.inl (Or.inl (Or.inl h))
      · exact Or.inr ⟨h.2, h.1⟩
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inl (Or.inr h)
    · rintro (((h | h) | h) | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · exact Or.inl (Or.inr ⟨h.2, h.1⟩)
  case vc2.pre =>
    rename_i s0 h0 mm t1 adj0
    refine ⟨⟨?_, fun v hv => ⟨0, ?_, fun u => ?_⟩⟩, ?_⟩
    · show (Cpp.replicate (n : Int) 0).size = n
      simp [Cpp.replicate]
    · show (Cpp.replicate (n : Int) (0 : Int))[v]! = _
      rw [rrep hv]; rfl
    · simp [EE]
    · show s0 + 1 + (n : Int).toNat = _
      simp [h0]
  case vc3.hA =>
    rename_i s0 h0 mm t1 adj0 adj s hA
    have hl : (range 0 mm).length = m := by rw [range_length]; show (size fr - 0).toNat = m; omega
    have h1 := hA.1
    dsimp only at h1
    rw [hl] at h1
    exact h1
  case vc4.h =>
    exact hfull.1
  case vc5.step.isTrue =>
    rename_i s0 h0 mm t1 adj0 adj s hA r res0 s2 hr pref cur suff hr' res s3 hI' hc res'
    obtain ⟨h1, h2⟩ := hI'
    obtain ⟨rfl, hl⟩ := range_at hr'
    dsimp only at h1 h2
    have hc := (bit_iff hn hr.1 _).mp (of_decide_eq_true hc)
    simp only [List.length_append, List.length_singleton]
    refine ⟨?_, by omega⟩
    show (res.push _).toList = _
    rw [Array.toList_push, h1, List.range_succ, List.filter_append, List.map_append]
    simp [hc]
  case vc6.step.isFalse =>
    rename_i s0 h0 mm t1 adj0 adj s hA r res0 s2 hr pref cur suff hr' res s3 hI' hc
    obtain ⟨h1, h2⟩ := hI'
    obtain ⟨rfl, hl⟩ := range_at hr'
    dsimp only at h1 h2
    have hc : pref.length ∉ bs r := fun e => hc (decide_eq_true ((bit_iff hn hr.1 _).mpr e))
    simp only [List.length_append, List.length_singleton]
    refine ⟨?_, by omega⟩
    show res.toList = _
    rw [h1, List.range_succ, List.filter_append, List.map_append]
    simp [hc]
  case vc7.post.success.post.success.pre =>
    exact ⟨rfl, by simp⟩
  case vc9.post.success.post.success.post.except => exact ExceptConds.entails_false
  case vc10.post.except => exact ExceptConds.entails_false
  rename_i s0 h0 mm t1 adj0 adj s hA r res0 s2 hr res s3 hI'
  obtain ⟨h1, h2⟩ := hI'
  have hl : (range 0 (n : Int)).length = n := by rw [range_length]; omega
  have hlm : (range 0 mm).length = m := by rw [range_length]; show (size fr - 0).toNat = m; omega
  have hA2 := hA.2
  dsimp only at h1 h2 hA2
  rw [hl] at h1 h2
  rw [hlm] at hA2
  obtain ⟨r1, r2, r3⟩ := hr
  rw [show bs (shl 1 (n : Int) - 1) = _ from hfull.2] at r2 r3
  rw [Finset.card_range] at r3
  have hsz : res.size ≤ n := by
    rw [← Array.length_toList, h1, List.length_map]
    exact (List.length_filter_le _ _).trans (by simp)
  exact ⟨isMax_of hn hG r1 r2 h1, calls n, by omega, calls_le n⟩

end Proofs.Cpp.MaxIndependentSet
