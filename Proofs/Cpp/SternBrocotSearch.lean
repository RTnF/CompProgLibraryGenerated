import Proofs.Cpp.Gen.SternBrocotSearch
import Proofs.Math.SternBrocotMath
import Proofs.Cpp.Lib.Basic

/-! # `stern_brocot_search` (library/number_theory/stern_brocot_search.hpp)

`search_spec`: the result are the greatest fraction with the monotone condition and the least one without it, and the
condition is evaluated `O(log n)` times (`Proofs/Math/SternBrocotMath.lean`). -/

open Std.Do Proofs.Cpp Proofs.Cpp.Gen Proofs.Math.SternBrocot

namespace Proofs.Cpp.SternBrocotSearch

theorem search_spec {F : Type} [Cpp.Invoke2 F Int Int Bool] (f : F) (n : Int) (hn : 1 ≤ n) (hn2 : n ≤ 10 ^ 18) (p : Int → Int → Bool) (cF : Nat)
    (hF : ∀ x y, Valid n x y → ∀ {Q : PostCond Bool PS}, ⦃fun t => Q.1 (p x y) (t + cF)⦄
      (Cpp.Invoke2.call (A := Int) (B := Int) (R := Bool) f x y) ⦃Q⦄)
    (hm : Mono n p) (h0 : p 0 1 = true) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.stern_brocot_search n f
    ⦃⇓ r c => ⌜Boundary n p r.1.1 r.1.2 r.2.1 r.2.2 ∧ c ≤ t0 + 2 + 5 * (2 * Nat.log2 n.toNat + 3) * (1 + cF)⌝⦄ := by
  have hK : ∀ m e : Nat, e ≤ m → 1 ≤ m → (2 * e + 2) * (1 + cF) + 1 ≤ m * (5 * (1 + cF)) := by
    intro m e h1 h2
    have g1 : (2 * e + 2) * (1 + cF) ≤ (4 * m) * (1 + cF) := Nat.mul_le_mul_right _ (by omega)
    have g2 : 1 * 1 ≤ m * (1 + cF) := Nat.mul_le_mul h2 (by omega)
    have g3 : m * (5 * (1 + cF)) = (4 * m) * (1 + cF) + m * (1 + cF) := by ring
    omega
  mvcgen [cp.stern_brocot_search, hF]
  case vc1.inv =>
    exact ⟨fun q c => ⌜St n p q.1 q.2.1 q.2.2.1 q.2.2.2 ∧ Alt n p q.1 q.2.1 q.2.2.1 q.2.2.2 ∧
        ∃ E : Nat, (2 : Int) ^ E ≤ (q.1 + q.2.1) * (q.2.2.1 + q.2.2.2) ∧ c ≤ t0 + 1 + E * (5 * (1 + cF))⌝,
      fun q c => ⌜St n p q.1 q.2.1 q.2.2.1 q.2.2.2 ∧ ¬ (q.1 + q.2.2.1 ≤ n ∧ q.2.1 + q.2.2.2 ≤ n) ∧
        ∃ E : Nat, (2 : Int) ^ E ≤ (q.1 + q.2.1) * (q.2.2.1 + q.2.2.2) ∧ c ≤ t0 + 2 + E * (5 * (1 + cF))⌝,
      fun q => (4 * n - (q.1 + q.2.1 + q.2.2.1 + q.2.2.2)).toNat⟩
  case vc2.step.isTrue =>
    rename_i s0 h0 h1 q a q1 b q2 c d s1 hI hc
    obtain ⟨hS, hA, E, hE, hT⟩ := hI
    refine ⟨hS, fun h => ?_, E, hE, by omega⟩
    have h : a + c ≤ n ∧ b + d ≤ n := h
    simp [h.1, h.2] at hc
  case vc3.a =>
    rename_i s0 h0 h1 q a q1 b q2 c d s1 hI hc
    obtain ⟨hS, hA, E, hE, hT⟩ := hI
    have hS : St n p a b c d := hS
    have hc : a + c ≤ n ∧ b + d ≤ n := by simpa using hc
    have := hS.right (k := 1) (by omega) (by omega) (by omega)
    rwa [one_mul, one_mul] at this
  case vc4.inv =>
    rename_i s0 h0 h1 q a q1 b q2 c d s1 hI hc side xp xq yp yq mp mq most
    exact ⟨fun k c => ⌜∃ e : Nat, k = 2 ^ e ∧ Ok n p xp xq yp yq side k ∧ c ≤ s1 + 1 + cF + e * (1 + cF)⌝,
      fun k c => ⌜∃ e : Nat, k = 2 ^ e ∧ Ok n p xp xq yp yq side k ∧ ¬ Ok n p xp xq yp yq side (2 * k) ∧
        c ≤ s1 + 1 + cF + (e + 1) * (1 + cF)⌝,
      fun k => (n - k).toNat⟩
  case vc5.step.isTrue =>
    rename_i s0 h0 h1 q a q1 b q2 c d s1 hI hc side xp xq yp yq mp mq most k s2 hJ hk
    obtain ⟨hS, hA, E, hE, hT⟩ := hI
    have hS : St n p a b c d := hS
    have hc : a + c ≤ n ∧ b + d ≤ n := by simpa using hc
    have hN : Ends n p xp xq yp yq side := hS.ends hc.1 hc.2 rfl
    have hM : ∀ {k : Int}, 1 ≤ k → (k ≤ most ↔ xp + k * yp ≤ n ∧ xq + k * yq ≤ n) := fun hk => hN.most hk
    obtain ⟨e, e1, e2, e3⟩ := hJ
    have hk : ¬ 2 * k ≤ most := by simpa using hk
    have hk1 : 1 ≤ k := by rw [e1]; exact one_le_pow₀ (by norm_num)
    refine ⟨e, e1, e2, fun h => hk ((hM (by omega)).mpr ⟨h.1, h.2.1⟩), ?_⟩
    rw [Nat.add_mul, Nat.one_mul]; omega
  case vc6.a =>
    rename_i s0 h0 h1 q a q1 b q2 c d s1 hI hc side xp xq yp yq mp mq most k s2 hJ hk
    obtain ⟨hS, hA, E, hE, hT⟩ := hI
    have hS : St n p a b c d := hS
    have hc : a + c ≤ n ∧ b + d ≤ n := by simpa using hc
    have hN : Ends n p xp xq yp yq side := hS.ends hc.1 hc.2 rfl
    have hM : ∀ {k : Int}, 1 ≤ k → (k ≤ most ↔ xp + k * yp ≤ n ∧ xq + k * yq ≤ n) := fun hk => hN.most hk
    obtain ⟨e, e1, e2, e3⟩ := hJ
    have hk : 2 * k ≤ most := by simpa using hk
    have hk1 : 1 ≤ k := by rw [e1]; exact one_le_pow₀ (by norm_num)
    have := (hM (by omega)).mp hk
    exact hN.val _ (by omega) this.1 this.2
  case vc7.step.isFalse.isTrue =>
    rename_i s0 h0 h1 q a q1 b q2 c d s1 hI hc side xp xq yp yq mp mq most k s2 hJ hk same hs
    obtain ⟨hS, hA, E, hE, hT⟩ := hI
    have hS : St n p a b c d := hS
    have hc : a + c ≤ n ∧ b + d ≤ n := by simpa using hc
    have hN : Ends n p xp xq yp yq side := hS.ends hc.1 hc.2 rfl
    have hM : ∀ {k : Int}, 1 ≤ k → (k ≤ most ↔ xp + k * yp ≤ n ∧ xq + k * yq ≤ n) := fun hk => hN.most hk
    obtain ⟨e, e1, e2, e3⟩ := hJ
    refine ⟨e, e1, e2, fun h => (of_decide_eq_true hs) h.2.2, ?_⟩
    rw [Nat.add_mul, Nat.one_mul]; omega
  case vc8.step.isFalse.isFalse =>
    rename_i s0 h0 h1 q a q1 b q2 c d s1 hI hc side xp xq yp yq mp mq most k s2 hJ hk same hs k2
    obtain ⟨hS, hA, E, hE, hT⟩ := hI
    have hS : St n p a b c d := hS
    have hc : a + c ≤ n ∧ b + d ≤ n := by simpa using hc
    have hN : Ends n p xp xq yp yq side := hS.ends hc.1 hc.2 rfl
    have hM : ∀ {k : Int}, 1 ≤ k → (k ≤ most ↔ xp + k * yp ≤ n ∧ xq + k * yq ≤ n) := fun hk => hN.most hk
    obtain ⟨e, e1, e2, e3⟩ := hJ
    have hk : 2 * k ≤ most := by simpa using hk
    have e1 : k = 2 ^ e := e1
    have hk1 : 1 ≤ k := by rw [e1]; exact one_le_pow₀ (by norm_num)
    have hg := (hM (by omega)).mp hk
    have hl := hN.le (by omega) hg.1 hg.2
    have hs : same = side := by simpa using hs
    refine ⟨⟨e + 1, ?_, ?_, ?_⟩, ?_⟩
    · show k * 2 = _; rw [e1, pow_succ]
    · show Ok n p xp xq yp yq side (k * 2); rw [Int.mul_comm k 2]; exact ⟨hg.1, hg.2, hs⟩
    · rw [Nat.add_mul, Nat.one_mul]; omega
    · show (n - k * 2).toNat < (n - k).toNat; omega
  case vc9.step.isFalse.pre =>
    rename_i s0 h0 h1 q a q1 b q2 c d s1 hI hc side xp xq yp yq mp mq most 
    obtain ⟨hS, hA, E, hE, hT⟩ := hI
    have hS : St n p a b c d := hS
    have hc : a + c ≤ n ∧ b + d ≤ n := by simpa using hc
    have hN : Ends n p xp xq yp yq side := hS.ends hc.1 hc.2 rfl
    have hM : ∀ {k : Int}, 1 ≤ k → (k ≤ most ↔ xp + k * yp ≤ n ∧ xq + k * yq ≤ n) := fun hk => hN.most hk
    refine ⟨⟨0, by norm_num, ⟨hN.f1, hN.f2, hN.p1⟩, by omega⟩, ?_⟩
    show (n - 1).toNat < 2 ^ 64; omega
  case vc10.inv =>
    rename_i s0 h0 h1 q a q1 b q2 c d s1 hI hc side xp xq yp yq mp mq most r t s2 hJ
    exact ⟨fun q c => ⌜∃ e j : Nat, (2 : Int) ^ e ≤ q.1 ∧ q.2 = (2 ^ j : Int) / 2 ∧ Ok n p xp xq yp yq side q.1 ∧
        ¬ Ok n p xp xq yp yq side (q.1 + 2 ^ j) ∧ c + j * (1 + cF) ≤ s1 + (2 * e + 2) * (1 + cF)⌝,
      fun q c => ⌜∃ e : Nat, (2 : Int) ^ e ≤ q.1 ∧ Ok n p xp xq yp yq side q.1 ∧ ¬ Ok n p xp xq yp yq side (q.1 + 1) ∧
        c ≤ s1 + (2 * e + 2) * (1 + cF) + 1⌝,
      fun q => q.2.toNat⟩
  case vc11.step.isTrue =>
    rename_i s0 h0 h1 q a q1 b q2 c d s1 hI hc side xp xq yp yq mp mq most r t s2 hJ q3 k t2 s3 hL ht
    obtain ⟨hS, hA, E, hE, hT⟩ := hI
    have hS : St n p a b c d := hS
    have hc : a + c ≤ n ∧ b + d ≤ n := by simpa using hc
    have hN : Ends n p xp xq yp yq side := hS.ends hc.1 hc.2 rfl
    have hM : ∀ {k : Int}, 1 ≤ k → (k ≤ most ↔ xp + k * yp ≤ n ∧ xq + k * yq ≤ n) := fun hk => hN.most hk
    obtain ⟨e, j, e1, e2, e3, e4, e5⟩ := hL
    have e1 : (2 : Int) ^ e ≤ k := e1
    have e2 : t2 = (2 ^ j : Int) / 2 := e2
    have hk1 : 1 ≤ k := le_trans (one_le_pow₀ (by norm_num)) e1
    have ht : ¬ t2 > 0 := by simpa using ht
    have : j = 0 := by
      rcases j with _ | i
      · rfl
      · rw [show (2 : Int) ^ (i + 1) / 2 = 2 ^ i by rw [pow_succ]; omega] at e2
        have : (0 : Int) < 2 ^ i := by positivity
        omega
    subst this
    refine ⟨e, e1, e3, by simpa using e4, by omega⟩
  case vc12.a =>
    rename_i s0 h0 h1 q a q1 b q2 c d s1 hI hc side xp xq yp yq mp mq most r t s2 hJ q3 k t2 s3 hL ht jp hk
    obtain ⟨hS, hA, E, hE, hT⟩ := hI
    have hS : St n p a b c d := hS
    have hc : a + c ≤ n ∧ b + d ≤ n := by simpa using hc
    have hN : Ends n p xp xq yp yq side := hS.ends hc.1 hc.2 rfl
    have hM : ∀ {k : Int}, 1 ≤ k → (k ≤ most ↔ xp + k * yp ≤ n ∧ xq + k * yq ≤ n) := fun hk => hN.most hk
    obtain ⟨e, j, e1, e2, e3, e4, e5⟩ := hL
    have e1 : (2 : Int) ^ e ≤ k := e1
    have e2 : t2 = (2 ^ j : Int) / 2 := e2
    have hk1 : 1 ≤ k := le_trans (one_le_pow₀ (by norm_num)) e1
    have ht : t2 > 0 := by simpa using ht
    have := (hM (k := k + t2) (by omega)).mp (of_decide_eq_true hk)
    exact hN.val _ (by omega) this.1 this.2
  case vc13.step.isFalse.isTrue.isTrue =>
    rename_i s0 h0 h1 q a q1 b q2 c d s1 hI hc side xp xq yp yq mp mq most r t s2 hJ q3 k t2 s3 hL ht jp hk same hs k3 t3
    obtain ⟨hS, hA, E, hE, hT⟩ := hI
    have hS : St n p a b c d := hS
    have hc : a + c ≤ n ∧ b + d ≤ n := by simpa using hc
    have hN : Ends n p xp xq yp yq side := hS.ends hc.1 hc.2 rfl
    have hM : ∀ {k : Int}, 1 ≤ k → (k ≤ most ↔ xp + k * yp ≤ n ∧ xq + k * yq ≤ n) := fun hk => hN.most hk
    obtain ⟨e, j, e1, e2, e3, e4, e5⟩ := hL
    have e1 : (2 : Int) ^ e ≤ k := e1
    have e2 : t2 = (2 ^ j : Int) / 2 := e2
    have hk1 : 1 ≤ k := le_trans (one_le_pow₀ (by norm_num)) e1
    have ht : t2 > 0 := by simpa using ht
    obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := by
      rcases j with _ | i
      · norm_num at e2; omega
      · exact ⟨i, rfl⟩
    rw [show (2 : Int) ^ (j + 1) / 2 = 2 ^ j by rw [pow_succ]; omega] at e2
    have e4 : ¬ Ok n p xp xq yp yq side (k + 2 ^ (j + 1)) := e4
    rw [show k + (2 : Int) ^ (j + 1) = k + t2 + 2 ^ j by rw [e2, pow_succ]; ring] at e4
    rw [Nat.add_mul, Nat.one_mul] at e5
    have hd : div t2 2 = (2 ^ j : Int) / 2 := by
      show Int.tdiv _ _ = _; rw [Int.tdiv_eq_ediv_of_nonneg (by omega), e2]
    have hg := (hM (k := k + t2) (by omega)).mp (of_decide_eq_true hk)
    refine ⟨⟨e, j, ?_, hd, ⟨hg.1, hg.2, of_decide_eq_true hs⟩, e4, by omega⟩, ?_⟩
    · show _ ≤ k + t2; omega
    · show (div t2 2).toNat < t2.toNat; rw [hd, ← e2]; omega
  case vc14.step.isFalse.isTrue.isFalse =>
    rename_i s0 h0 h1 q a q1 b q2 c d s1 hI hc side xp xq yp yq mp mq most r t s2 hJ q3 k t2 s3 hL ht jp hk same hs t3
    obtain ⟨hS, hA, E, hE, hT⟩ := hI
    have hS : St n p a b c d := hS
    have hc : a + c ≤ n ∧ b + d ≤ n := by simpa using hc
    have hN : Ends n p xp xq yp yq side := hS.ends hc.1 hc.2 rfl
    have hM : ∀ {k : Int}, 1 ≤ k → (k ≤ most ↔ xp + k * yp ≤ n ∧ xq + k * yq ≤ n) := fun hk => hN.most hk
    obtain ⟨e, j, e1, e2, e3, e4, e5⟩ := hL
    have e1 : (2 : Int) ^ e ≤ k := e1
    have e2 : t2 = (2 ^ j : Int) / 2 := e2
    have hk1 : 1 ≤ k := le_trans (one_le_pow₀ (by norm_num)) e1
    have ht : t2 > 0 := by simpa using ht
    obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := by
      rcases j with _ | i
      · norm_num at e2; omega
      · exact ⟨i, rfl⟩
    rw [show (2 : Int) ^ (j + 1) / 2 = 2 ^ j by rw [pow_succ]; omega] at e2
    have e4 : ¬ Ok n p xp xq yp yq side (k + 2 ^ (j + 1)) := e4
    rw [show k + (2 : Int) ^ (j + 1) = k + t2 + 2 ^ j by rw [e2, pow_succ]; ring] at e4
    rw [Nat.add_mul, Nat.one_mul] at e5
    have hd : div t2 2 = (2 ^ j : Int) / 2 := by
      show Int.tdiv _ _ = _; rw [Int.tdiv_eq_ediv_of_nonneg (by omega), e2]
    refine ⟨⟨e, j, e1, hd, e3, ?_, by omega⟩, ?_⟩
    · show ¬ Ok n p xp xq yp yq side (k + 2 ^ j)
      rw [← e2]; exact fun h => hs (decide_eq_true h.2.2)
    · show (div t2 2).toNat < t2.toNat; rw [hd, ← e2]; omega
  case vc15.step.isFalse.isFalse =>
    rename_i s0 h0 h1 q a q1 b q2 c d s1 hI hc side xp xq yp yq mp mq most r t s2 hJ q3 k t2 s3 hL ht jp hk t3
    obtain ⟨hS, hA, E, hE, hT⟩ := hI
    have hS : St n p a b c d := hS
    have hc : a + c ≤ n ∧ b + d ≤ n := by simpa using hc
    have hN : Ends n p xp xq yp yq side := hS.ends hc.1 hc.2 rfl
    have hM : ∀ {k : Int}, 1 ≤ k → (k ≤ most ↔ xp + k * yp ≤ n ∧ xq + k * yq ≤ n) := fun hk => hN.most hk
    obtain ⟨e, j, e1, e2, e3, e4, e5⟩ := hL
    have e1 : (2 : Int) ^ e ≤ k := e1
    have e2 : t2 = (2 ^ j : Int) / 2 := e2
    have hk1 : 1 ≤ k := le_trans (one_le_pow₀ (by norm_num)) e1
    have ht : t2 > 0 := by simpa using ht
    obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := by
      rcases j with _ | i
      · norm_num at e2; omega
      · exact ⟨i, rfl⟩
    rw [show (2 : Int) ^ (j + 1) / 2 = 2 ^ j by rw [pow_succ]; omega] at e2
    have e4 : ¬ Ok n p xp xq yp yq side (k + 2 ^ (j + 1)) := e4
    rw [show k + (2 : Int) ^ (j + 1) = k + t2 + 2 ^ j by rw [e2, pow_succ]; ring] at e4
    rw [Nat.add_mul, Nat.one_mul] at e5
    have hd : div t2 2 = (2 ^ j : Int) / 2 := by
      show Int.tdiv _ _ = _; rw [Int.tdiv_eq_ediv_of_nonneg (by omega), e2]
    refine ⟨⟨e, j, e1, hd, e3, ?_, by omega⟩, ?_⟩
    · show ¬ Ok n p xp xq yp yq side (k + 2 ^ j)
      rw [← e2]; exact fun h => hk (decide_eq_true ((hM (by omega)).mpr ⟨h.1, h.2.1⟩))
    · show (div t2 2).toNat < t2.toNat; rw [hd, ← e2]; omega
  case vc16.step.isFalse.post.success.pre =>
    rename_i s0 h0 h1 q a q1 b q2 c d s1 hI hc side xp xq yp yq mp mq most r t s2 hJ
    obtain ⟨hS, hA, E, hE, hT⟩ := hI
    have hS : St n p a b c d := hS
    have hc : a + c ≤ n ∧ b + d ≤ n := by simpa using hc
    have hN : Ends n p xp xq yp yq side := hS.ends hc.1 hc.2 rfl
    have hM : ∀ {k : Int}, 1 ≤ k → (k ≤ most ↔ xp + k * yp ≤ n ∧ xq + k * yq ≤ n) := fun hk => hN.most hk
    obtain ⟨e, e1, e2, e3, e4⟩ := hJ
    have hk1 : 1 ≤ r := by rw [e1]; exact one_le_pow₀ (by norm_num)
    have hl := hN.le hk1 e2.1 e2.2.1
    refine ⟨⟨e, e, le_of_eq e1.symm, ?_, e2, ?_, ?_⟩, ?_⟩
    · show Int.tdiv r 2 = _; rw [Int.tdiv_eq_ediv_of_nonneg (by omega), e1]
    · show ¬ Ok n p xp xq yp yq side (r + 2 ^ e); rw [← e1, ← Int.two_mul]; exact e3
    · have : (2 * e + 2) * (1 + cF) = (e + 1) * (1 + cF) + e * (1 + cF) + (1 + cF) := by ring
      omega
    · show (Int.tdiv r 2).toNat < 2 ^ 64; rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; omega
  case vc17.step.isFalse.post.success.post.success.isTrue =>
    rename_i s0 h0 h1 q a q1 b q2 c d s1 hI hc side xp xq yp yq mp mq most r t s2 hJ q3 k hs a2 b3 s3 hL
    obtain ⟨hS, hA, E, hE, hT⟩ := hI
    have hS : St n p a b c d := hS
    have hc : a + c ≤ n ∧ b + d ≤ n := by simpa using hc
    have hN : Ends n p xp xq yp yq side := hS.ends hc.1 hc.2 rfl
    have hM : ∀ {k : Int}, 1 ≤ k → (k ≤ most ↔ xp + k * yp ≤ n ∧ xq + k * yq ≤ n) := fun hk => hN.most hk
    obtain ⟨e, e1, hO, e3, e4⟩ := hL
    have hO : Ok n p xp xq yp yq side k := hO
    have e3 : ¬ Ok n p xp xq yp yq side (k + 1) := e3
    obtain ⟨o1, o2, o3⟩ := hO
    have e1 : (2 : Int) ^ e ≤ k := e1
    have hk1 : 1 ≤ k := le_trans (one_le_pow₀ (by norm_num)) e1
    have fx : xp = a := by show (if side = true then _ else _) = _; simp [hs]
    have fy : xq = b := by show (if side = true then _ else _) = _; simp [hs]
    have gx : yp = c := by show (if side = true then _ else _) = _; simp [hs]
    have gy : yq = d := by show (if side = true then _ else _) = _; simp [hs]
    simp only [fx, fy, gx, gy] at o1 o2 o3 e3
    have hsv : side = true := by exact hs
    rw [hsv] at o3 e3
    have hA' : (a + b) ≤ (c + d) := (hA hc.1 hc.2).1 hsv
    have hS' : St n p (a + k * c) (b + k * d) c d := hS.goRight hk1 o1 o2 o3
    have b1 := hS.a0; have b2 := hS.b0; have b3 := hS.c0; have b4 := hS.d0
    have b5 := hS'.an; have b6 := hS'.bn; have b7 := hS'.cn; have b8 := hS'.dn
    have hgr : (a + b) + (c + d) ≤ (a + b) + k * (c + d) := by nlinarith
    have hpr := grow (A := (a + b)) (B := (c + d)) (k := k) (E := E) (e := e) (hE) (by omega) hA' hk1 e1
    have hexp : k * (c + d) = k * c + k * d := by ring
    have ha1 : 1 ≤ k * (c + d) := by nlinarith
    refine ⟨⟨hS', ?_, E + max e 1, ?_, ?_⟩, ?_⟩
    · intro g1 g2
      have g1 : (a + k * c) + (c) ≤ n := g1
      have g2 : (b + k * d) + (d) ≤ n := g2
      clear_value k a b c d
      have hno : ¬ p ((a + k * c) + (c)) ((b + k * d) + (d)) = true := by
        intro hh
        refine e3 ⟨?_, ?_, ?_⟩
        · rw [Int.add_mul, Int.one_mul]; omega
        · rw [Int.add_mul, Int.one_mul]; omega
        · rw [Int.add_mul, Int.add_mul, Int.one_mul, Int.one_mul]
          rw [← hh]; congr 1 <;> omega
      show (_ → (a + k * c) + (b + k * d) ≤ c + d) ∧ (_ → c + d ≤ (a + k * c) + (b + k * d))
      exact ⟨fun hh => absurd hh hno, fun hh => by omega⟩
    · refine hpr.trans (le_of_eq ?_)
      show _ = ((a + k * c) + (b + k * d)) * (c + d)
      ring
    · have := hK (max e 1) e (Nat.le_max_left _ _) (Nat.le_max_right _ _)
      rw [Nat.add_mul]; omega
    · show (4 * n - ((a + k * c) + (b + k * d) + c + d)).toNat < (4 * n - (a + b + c + d)).toNat
      omega
  case vc18.step.isFalse.post.success.post.success.isFalse =>
    rename_i s0 h0 h1 q a q1 b q2 c d s1 hI hc side xp xq yp yq mp mq most r t s2 hJ q3 k hs c2 d2 s3 hL
    obtain ⟨hS, hA, E, hE, hT⟩ := hI
    have hS : St n p a b c d := hS
    have hc : a + c ≤ n ∧ b + d ≤ n := by simpa using hc
    have hN : Ends n p xp xq yp yq side := hS.ends hc.1 hc.2 rfl
    have hM : ∀ {k : Int}, 1 ≤ k → (k ≤ most ↔ xp + k * yp ≤ n ∧ xq + k * yq ≤ n) := fun hk => hN.most hk
    obtain ⟨e, e1, hO, e3, e4⟩ := hL
    have hO : Ok n p xp xq yp yq side k := hO
    have e3 : ¬ Ok n p xp xq yp yq side (k + 1) := e3
    obtain ⟨o1, o2, o3⟩ := hO
    have e1 : (2 : Int) ^ e ≤ k := e1
    have hk1 : 1 ≤ k := le_trans (one_le_pow₀ (by norm_num)) e1
    have fx : xp = c := by show (if side = true then _ else _) = _; simp [hs]
    have fy : xq = d := by show (if side = true then _ else _) = _; simp [hs]
    have gx : yp = a := by show (if side = true then _ else _) = _; simp [hs]
    have gy : yq = b := by show (if side = true then _ else _) = _; simp [hs]
    simp only [fx, fy, gx, gy] at o1 o2 o3 e3
    have hsv : side = false := by simpa using hs
    rw [hsv] at o3 e3
    have hA' : (c + d) ≤ (a + b) := (hA hc.1 hc.2).2 hsv
    have hS' : St n p a b (c + k * a) (d + k * b) := hS.goLeft hk1 o1 o2 o3
    have b1 := hS.a0; have b2 := hS.b0; have b3 := hS.c0; have b4 := hS.d0
    have b5 := hS'.an; have b6 := hS'.bn; have b7 := hS'.cn; have b8 := hS'.dn
    have hgr : (c + d) + (a + b) ≤ (c + d) + k * (a + b) := by nlinarith
    have hpr := grow (A := (c + d)) (B := (a + b)) (k := k) (E := E) (e := e) (by rw [Int.mul_comm]; exact hE) (by omega) hA' hk1 e1
    have hexp : k * (a + b) = k * a + k * b := by ring
    have ha1 : 1 ≤ k * (a + b) := by nlinarith
    refine ⟨⟨hS', ?_, E + max e 1, ?_, ?_⟩, ?_⟩
    · intro g1 g2
      have g1 : (a) + (c + k * a) ≤ n := g1
      have g2 : (b) + (d + k * b) ≤ n := g2
      clear_value k a b c d
      have hno : ¬ p ((a) + (c + k * a)) ((b) + (d + k * b)) = false := by
        intro hh
        refine e3 ⟨?_, ?_, ?_⟩
        · rw [Int.add_mul, Int.one_mul]; omega
        · rw [Int.add_mul, Int.one_mul]; omega
        · rw [Int.add_mul, Int.add_mul, Int.one_mul, Int.one_mul]
          rw [← hh]; congr 1 <;> omega
      show (_ → a + b ≤ (c + k * a) + (d + k * b)) ∧ (_ → (c + k * a) + (d + k * b) ≤ a + b)
      exact ⟨fun hh => by omega, fun hh => absurd hh hno⟩
    · refine hpr.trans (le_of_eq ?_)
      show _ = (a + b) * ((c + k * a) + (d + k * b))
      ring
    · have := hK (max e 1) e (Nat.le_max_left _ _) (Nat.le_max_right _ _)
      rw [Nat.add_mul]; omega
    · show (4 * n - (a + b + (c + k * a) + (d + k * b))).toNat < (4 * n - (a + b + c + d)).toNat
      omega
  case vc19.isTrue.pre =>
    refine ⟨⟨St.init hn h0, fun _ _ => ⟨fun _ => by norm_num, fun _ => by norm_num⟩, 0, by norm_num, by omega⟩, ?_⟩
    show (4 * n - (0 + 1 + 1 + 0)).toNat < 2 ^ 64; omega
  case vc20.isTrue.post.success =>
    rename_i s0 h0' h1 r a q1 b q2 c d s1 hI
    obtain ⟨hS, hc, E, hE, hT⟩ := hI
    have hS : St n p a b c d := hS
    refine ⟨hS.boundary hm hc, ?_⟩
    have := Nat.mul_le_mul_right (5 * (1 + cF)) (hS.few hE)
    have e : 5 * (2 * Nat.log2 n.toNat + 3) * (1 + cF) = (2 * Nat.log2 n.toNat + 3) * (5 * (1 + cF)) := by ring
    omega
  case vc21.isFalse =>
    rename_i s0 h0' h1
    exact absurd (decide_eq_true hn) h1

end Proofs.Cpp.SternBrocotSearch
