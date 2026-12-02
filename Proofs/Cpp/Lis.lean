import Proofs.Cpp.Gen.Lis
import Proofs.Cpp.LisSteps

/-! # `lis` (library/array/lis.hpp)

`lis_spec`: for a vector `a` over a linear order, `cp.lis a` returns one row per position of an LIS; row `k` lists
in increasing order the indices `i` with `P a k i` (`i` is at position `k` of some LIS, `Proofs.Math.Lis.mem_lis_iff`),
in at most `1 + 10 n + n ⌈log₂ (L + 1)⌉` steps (`n = a.size`, `L` the LIS length). The loop invariants are in
`Proofs.Cpp.LisSteps`. -/

open Std.Do Proofs.Cpp Proofs.Cpp.Gen Proofs.Math.Lis

namespace Proofs.Cpp.Lis

variable {T : Type} [LinearOrder T] [Inhabited T]

theorem rangeDown_cursor {a b cur : Int} {pref suff : List Int} (h : rangeDown a b = pref ++ cur :: suff) :
    cur = b - pref.length ∧ pref.length < (b - a + 1).toNat := by
  have hl : pref.length < (rangeDown a b).length := by rw [h]; simp
  have e := congrArg (fun l => l[pref.length]?) h
  simp only [List.getElem?_append_right (Nat.le_refl pref.length), Nat.sub_self, List.getElem?_cons_zero] at e
  simp only [rangeDown, List.length_map, List.length_range] at e hl
  rw [List.getElem?_map, List.getElem?_range hl] at e
  simp at e
  exact ⟨by omega, hl⟩

set_option maxHeartbeats 1000000 in
theorem lis_run (a : Array T) (hn : a.size < 2 ^ 31) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.lis a
    ⦃⇓ r c => ⌜r.size = L (V a) a.size ∧ (∀ k < L (V a) a.size, r[k]!.toList = (S a k).map (fun j : Nat => (j : Int))) ∧
      c ≤ t0 + 1 + 11 * a.size + a.size * bitWidth (L (V a) a.size)⌝⦄ := by
  mvcgen [cp.lis]
  case inv1 =>
    exact ⇓⟨xs, (tail, layer)⟩ c => ⌜Fwd a xs.prefix.length tail layer ∧
      c ≤ t0 + 1 + a.size + xs.prefix.length * (2 + bitWidth (L (V a) a.size))⌝
  case inv2 =>
    exact ⇓⟨xs, (tail, layer, cnt)⟩ c => ⌜Bwd a (a.size - xs.prefix.length) tail layer cnt ∧
      c ≤ t0 + 1 + a.size + a.size * (2 + bitWidth (L (V a) a.size)) + L (V a) a.size + xs.prefix.length⌝
  case inv3 =>
    exact ⇓⟨xs, cand⟩ c => ⌜Rows a xs.prefix.length cand ∧
      c ≤ t0 + 1 + 2 * a.size + a.size * (2 + bitWidth (L (V a) a.size)) + 2 * L (V a) a.size + xs.prefix.length +
        ((List.range xs.prefix.length).map (fun k => (S a k).length)).sum⌝
  case inv4 =>
    exact ⇓⟨xs, (cnt, cand)⟩ c => ⌜Fill a (a.size - xs.prefix.length) cnt cand ∧
      c ≤ t0 + 1 + 3 * a.size + a.size * (2 + bitWidth (L (V a) a.size)) + 3 * L (V a) a.size + L (V a) a.size +
        xs.prefix.length⌝
  case vc2.inv =>
    rename_i s0 h0 n0 tail0 layer0 pref cur suff hr b tail layer s hinv len hcond
    exact ⟨fun ⟨lo, w⟩ c => ⌜0 ≤ lo ∧ 1 ≤ w ∧ lo + w ≤ size b.1 ∧
                              (∀ k : Nat, (k : Int) < lo → b.1[k]! < V a pref.length) ∧
                              ¬ b.1[(lo + w - 1).toNat]! < V a pref.length ∧
                              c + bitWidth (w - 1).toNat ≤ s + 1 + bitWidth (size b.1 - 1).toNat⌝,
           fun ⟨lo, _⟩ c => ⌜0 ≤ lo ∧ lo < size b.1 ∧ (∀ k : Nat, (k : Int) < lo → b.1[k]! < V a pref.length) ∧
                              ¬ b.1[lo.toNat]! < V a pref.length ∧ c ≤ s + 2 + bitWidth (size b.1 - 1).toNat⌝,
           fun ⟨_, w⟩ => w.toNat⟩
  case vc1.step.isTrue =>
    rename_i s0 h0 n0 tail0 layer0 pref cur suff hr b tail1 layer1 s hinv len hcond layer' tail'
    have hcur := range_cursor hr
    have hlen := range_prefix_length hr
    simp only [n0] at hlen hcur
    simp at hinv ⊢
    obtain ⟨hF, hc⟩ := hinv
    have hi : pref.length < a.size := by simp [size] at hlen; omega
    have hx : get a cur = V a pref.length := by simp [hcur, get, V]
    have hall : ∀ k < b.1.size, b.1[k]! < V a pref.length := by
      intro k hk
      simp only [len, tail1, hx, Bool.or_eq_true, decide_eq_true_eq, size, get] at hcond
      rcases hcond with h0 | h0
      · omega
      · have : ((b.1.size : Int) - 1).toNat = b.1.size - 1 := by omega
        rw [this, show cur.toNat = pref.length by omega] at h0
        exact lt_of_le_of_lt (hF.le (k' := b.1.size - 1) (by omega) (by omega)) h0
    have := hF.push hi hall
    simp only [layer', tail', layer1, tail1, len, hx, hcur, size]
    refine ⟨by simpa [V] using this, ?_⟩
    have : (pref.length + 1) * (2 + bitWidth (L (V a) a.size)) =
        pref.length * (2 + bitWidth (L (V a) a.size)) + (2 + bitWidth (L (V a) a.size)) := by
      rw [Nat.add_mul, Nat.one_mul]
    omega
  case vc3.step.isTrue =>
    rename_i s0 h0 n0 tail0 layer0 pref cur suff hr b1 tail1 layer1 s1 hinv1 len hcond b lo w s hinv hw
    simp only [lo, w] at *
    simp at hinv hw ⊢
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hinv
    have e : b.2 = 1 := by omega
    rw [e] at h5 h6
    simp at h5 h6
    exact ⟨h1, by omega, h4, by simpa [show (b.1 + 1).toNat - 1 = b.1.toNat by omega] using h5, by omega⟩
  case vc4.step.isFalse =>
    rename_i s0 h0 n0 tail0 layer0 pref cur suff hr b1 tail1 layer1 s1 hinv1 len hcond b lo1 w1 s hinv hw h lo' w'
    have hcur := range_cursor hr
    have hcn : cur.toNat = pref.length := by omega
    simp at hinv1
    obtain ⟨hF, _⟩ := hinv1
    simp only [lo1, w1] at hw h
    simp at hinv hw
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hinv
    have hh : h = b.2 / 2 := by simp only [h, div]; rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]
    have hbw : bitWidth ((b.2 - b.2 / 2).toNat - 1) + 1 = bitWidth (b.2.toNat - 1) := by
      have := bitWidth_div_two (b.2.toNat - 1) (by omega)
      rw [show (b.2 - b.2 / 2).toNat - 1 = (b.2.toNat - 1) / 2 by omega]; exact this
    simp only [size, Int.toNat_natCast] at h3 h6
    simp only [lo', w', lo1, w1, tail1, hh, get, hcn] at *
    simp only [V] at h4 h5
    split
    · rename_i hc
      simp at hc
      simp
      refine ⟨⟨by omega, by omega, by simpa [size] using h3, fun k hk => ?_, h5, by simp [size]; omega⟩, by omega,
        by omega⟩
      by_cases hkl : (k : Int) < b.1
      · exact h4 k hkl
      · exact lt_of_le_of_lt (hF.le (k' := (b.1 + b.2 / 2).toNat - 1) (by omega) (by omega)) hc
    · rename_i hc
      simp at hc
      simp
      refine ⟨⟨h1, by omega, by simp [size]; omega, h4, le_trans hc (hF.le (by omega) (by omega)),
        by simp [size]; omega⟩, by omega, by omega⟩
  case vc5.step.isFalse.pre =>
    rename_i s0 h0 n0 tail0 layer0 pref cur suff hr b tail1 layer1 s hinv len hcond
    have hcur := range_cursor hr
    have hlen := range_prefix_length hr
    simp only [n0] at hcur hlen
    have hx : get a cur = V a pref.length := by simp [hcur, get, V]
    simp at hinv
    obtain ⟨hF, _⟩ := hinv
    have hsz : b.1.size ≤ a.size := by rw [hF.tsize]; exact Nat.le_trans (L_le _ _) (by simp [size] at hlen; omega)
    simp only [len, tail1, hx, Bool.or_eq_true, decide_eq_true_eq, size, get, not_or] at hcond
    obtain ⟨hc1, hc2⟩ := hcond
    simp only [len, tail1]
    simp [size, fuel]
    refine ⟨⟨by omega, ?_⟩, by omega⟩
    simpa [V, show cur.toNat = pref.length by omega] using hc2
  case vc6.step.isFalse.post.success =>
    rename_i s0 h0 n0 tail0 layer0 pref cur suff hr b tail1 layer1 s1 hinv1 len hcond r lo layer' tail' s hinv
    have hcur := range_cursor hr
    have hlen := range_prefix_length hr
    simp only [n0] at hcur hlen
    have hi : pref.length < a.size := by simp [size] at hlen; omega
    have hx : get a cur = V a pref.length := by simp [hcur, get, V]
    simp at hinv1 hinv
    obtain ⟨hF, hc1⟩ := hinv1
    obtain ⟨h1, h2, h3, h4, hc⟩ := hinv
    simp only [size] at h2 hc
    have := hF.replace hi r.1.toNat (by omega) (fun k hk => h3 k (by omega)) (not_lt.mpr h4)
    simp only [layer', tail', lo, hx, hcur, tail1, layer1]
    simp
    refine ⟨by simpa [V, show ((r.1.toNat : Nat) : Int) = r.1 by omega] using this, ?_⟩
    have hB : bitWidth ((b.1.size : Int).toNat - 1) ≤ bitWidth (L (V a) a.size) := by
      apply bitWidth_mono
      have := L_mono (V a) (show pref.length ≤ a.size by omega)
      rw [hF.tsize]; omega
    have : (pref.length + 1) * (2 + bitWidth (L (V a) a.size)) =
        pref.length * (2 + bitWidth (L (V a) a.size)) + (2 + bitWidth (L (V a) a.size)) := by
      rw [Nat.add_mul, Nat.one_mul]
    omega
  case vc7.pre =>
    rename_i s h n0 tail0 layer0
    simp only [tail0, layer0, n0]
    simp
    refine ⟨by simpa [replicate, size] using fwd_init a, by simp [size]; omega⟩
  case vc10.post.success.pre =>
    rename_i s0 h0 n0 tail0 layer0 r tail1 layer1 len s hinv cnt
    simp [range_length, n0, size] at hinv
    obtain ⟨hF, hc⟩ := hinv
    have := bwd_init hF
    simp only [cnt, len, tail1, layer1]
    simp
    refine ⟨by simpa [replicate, size, hF.tsize] using this, ?_⟩
    simp [size, hF.tsize]; omega
  case vc8.step.isTrue =>
    rename_i s0 h0 n0 tail0 layer0 r tail2 layer2 len s1 hinvF cnt0 pref cur suff hr b tail1 bs layer cnt1 s hinv k hcond tail' cnt'
    obtain ⟨hcur, hlen⟩ := rangeDown_cursor hr
    simp only [n0, size] at hcur hlen
    simp [range_length, n0, size] at hinvF
    obtain ⟨hF, _⟩ := hinvF
    simp at hinv
    obtain ⟨hB, hc⟩ := hinv
    have hi : a.size - 1 - pref.length < a.size := by omega
    have hb : a.size - pref.length = (a.size - 1 - pref.length) + 1 := by omega
    rw [hb] at hB
    have hcn : cur.toNat = a.size - 1 - pref.length := by omega
    simp only [k, tail', cnt', tail1, layer, cnt1, len, tail2, get, hcn, size] at hcond ⊢
    rw [hB.low_eq _ (by omega)] at hcond ⊢
    simp only [bs] at hcond ⊢
    generalize hI : a.size - 1 - pref.length = i at *
    have hf1 := f_pos (V a) i
    have e1 : ((f (V a) i : Int) - 1 + 1).toNat = f (V a) i := by omega
    have e2 : ((f (V a) i : Int) - 1) = ((f (V a) i - 1 : Nat) : Int) := by omega
    have e3 : ((f (V a) i : Int) - 1).toNat = f (V a) i - 1 := by omega
    rw [e1, hF.tsize] at hcond
    rw [e3]
    have hk : Kept (V a) a.size i := by
      apply (hB.decide hi).mp
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hcond
      rcases hcond with h | ⟨h1, h2⟩
      · left; omega
      · right; exact ⟨h1, h2⟩
    have := hB.keep hi hk
    simp only [List.length_append, List.length_singleton]
    refine ⟨?_, by omega⟩
    rw [show a.size - (pref.length + 1) = i by omega, e2]
    exact this
  case vc9.step.isFalse =>
    rename_i s0 h0 n0 tail0 layer0 r tail2 layer2 len s1 hinvF cnt0 pref cur suff hr b tail1 bs layer cnt1 s hinv k hcond layer'
    obtain ⟨hcur, hlen⟩ := rangeDown_cursor hr
    simp only [n0, size] at hcur hlen
    simp [range_length, n0, size] at hinvF
    obtain ⟨hF, _⟩ := hinvF
    simp at hinv
    obtain ⟨hB, hc⟩ := hinv
    have hi : a.size - 1 - pref.length < a.size := by omega
    have hb : a.size - pref.length = (a.size - 1 - pref.length) + 1 := by omega
    rw [hb] at hB
    have hcn : cur.toNat = a.size - 1 - pref.length := by omega
    have hcI : cur = ((a.size - 1 - pref.length : Nat) : Int) := by omega
    simp only [k, layer', tail1, layer, cnt1, len, tail2, get, hcn, size] at hcond ⊢
    rw [hB.low_eq _ (by omega)] at hcond
    simp only [bs] at hcond ⊢
    rw [hcI]
    generalize hI : a.size - 1 - pref.length = i at *
    have hf1 := f_pos (V a) i
    have e1 : ((f (V a) i : Int) - 1 + 1).toNat = f (V a) i := by omega
    rw [e1, hF.tsize] at hcond
    have hk : ¬ Kept (V a) a.size i := by
      intro hk
      apply hcond
      rcases (hB.decide hi).mpr hk with h | ⟨h1, h2⟩
      · simp; omega
      · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]; right; exact ⟨h1, h2⟩
    have := hB.drop hi hk
    simp
    refine ⟨?_, by omega⟩
    rw [show a.size - (pref.length + 1) = i by omega]
    exact this
  case vc11.step =>
    rename_i s0 h0 n0 tail0 layer0 r1 tail1 layer1 len s1 hinvF cnt0 r bs layer cnt s2 hinvB cand0 pref cur suff hr b s hinv t4 cand'
    have hcur := range_cursor hr
    have hlen := range_prefix_length hr
    simp [range_length, n0, size] at hinvF
    obtain ⟨hF, _⟩ := hinvF
    simp [rangeDown, n0, size] at hinvB
    obtain ⟨hB, _⟩ := hinvB
    simp only [len, tail1, size, hF.tsize] at hcur hlen
    simp at hinv
    obtain ⟨hR, hc⟩ := hinv
    have hm : pref.length < L (V a) a.size := by omega
    have hcI : cur = (pref.length : Int) := by omega
    have ht4 : t4 = ((S a pref.length).length : Int) := by
      simp only [t4, cnt, bs, get, hcI, Int.toNat_natCast]
      rw [hB.cnt_eq _ (by rw [hB.csize]; exact hm), cntFrom_zero]
    have := hR.step hm
    simp only [cand', ht4, hcI, get, Int.toNat_natCast]
    simp
    refine ⟨this, ?_⟩
    rw [List.range_succ, List.map_append, List.sum_append]
    simp
    omega
  case vc12.post.success.post.success.pre =>
    rename_i s0 h0 n0 tail0 layer0 r1 tail1 layer1 len s1 hinvF cnt0 r bs layer cnt s hinvB cand0
    simp [range_length, n0, size] at hinvF
    obtain ⟨hF, hc1⟩ := hinvF
    simp [rangeDown, n0, size] at hinvB
    obtain ⟨hB, hc⟩ := hinvB
    simp only [cand0, len, tail1, size, hF.tsize]
    simp
    refine ⟨by simpa [replicate] using rows_init a, by omega⟩
  case vc13.step.isTrue =>
    rename_i s0 h0 n0 tail0 layer0 r1 tail1 layer1 len s1 hinvF cnt0 r bs layer cnt s2 hinvB cand0 r3 s3 hinvR pref cur suff hr b cnt1 cand1 s hinv k hk cnt' cand'
    obtain ⟨hcur, hlen⟩ := rangeDown_cursor hr
    simp only [n0, size] at hcur hlen
    simp [rangeDown, n0, size] at hinvB
    obtain ⟨hB, _⟩ := hinvB
    simp at hinv
    obtain ⟨hFi, hc⟩ := hinv
    have hi : a.size - 1 - pref.length < a.size := by omega
    have hb : a.size - pref.length = (a.size - 1 - pref.length) + 1 := by omega
    rw [hb] at hFi
    have hcn : cur.toNat = a.size - 1 - pref.length := by omega
    have hcI : cur = ((a.size - 1 - pref.length : Nat) : Int) := by omega
    simp only [k, layer, bs, get, hcn] at hk
    simp only [cnt', cand', k, layer, bs, cnt1, cand1, get, hcn]
    rw [hB.high_eq _ (by omega) hi] at hk ⊢
    generalize hI : a.size - 1 - pref.length = i at *
    have hkept : Kept (V a) a.size i := by
      by_contra h; simp [h] at hk
    have hf1 := f_pos (V a) i
    simp only [hkept, if_true]
    have e2 : ((f (V a) i : Int) - 1) = ((f (V a) i - 1 : Nat) : Int) := by omega
    rw [e2]
    have := hFi.step hi (f (V a) i - 1) ((P_iff a _ _).mpr ⟨hkept, by omega⟩)
    simp
    refine ⟨?_, by omega⟩
    rw [show a.size - (pref.length + 1) = i by omega, hcI]
    simpa using this
  case vc14.step.isFalse =>
    rename_i s0 h0 n0 tail0 layer0 r1 tail1 layer1 len s1 hinvF cnt0 r bs layer cnt s2 hinvB cand0 r3 s3 hinvR pref cur suff hr b cnt1 cand1 s hinv k hk
    obtain ⟨hcur, hlen⟩ := rangeDown_cursor hr
    simp only [n0, size] at hcur hlen
    simp [rangeDown, n0, size] at hinvB
    obtain ⟨hB, _⟩ := hinvB
    simp at hinv
    obtain ⟨hFi, hc⟩ := hinv
    have hi : a.size - 1 - pref.length < a.size := by omega
    have hb : a.size - pref.length = (a.size - 1 - pref.length) + 1 := by omega
    rw [hb] at hFi
    have hcn : cur.toNat = a.size - 1 - pref.length := by omega
    simp only [k, layer, bs, get, hcn] at hk
    rw [hB.high_eq _ (by omega) hi] at hk
    generalize hI : a.size - 1 - pref.length = i at *
    have hkept : ¬ Kept (V a) a.size i := by
      intro h; have := f_pos (V a) i; simp [h] at hk; omega
    simp
    refine ⟨?_, by omega⟩
    rw [show a.size - (pref.length + 1) = i by omega]
    exact hFi.skip hkept
  case vc15.post.success.post.success.post.success.pre =>
    rename_i s0 h0 n0 tail0 layer0 r1 tail1 layer1 len s1 hinvF cnt0 r bs layer cnt s hinvB cand0 r3 s3 hinvR
    simp [range_length, n0, size] at hinvF
    obtain ⟨hF, _⟩ := hinvF
    simp [rangeDown, n0, size] at hinvB
    obtain ⟨hB, _⟩ := hinvB
    simp [range_length, len, tail1, size, hF.tsize] at hinvR
    obtain ⟨hR, hc⟩ := hinvR
    have := sum_S_le a (L (V a) a.size)
    simp only [cnt, bs]
    simp
    exact ⟨fill_init hB hR, by omega⟩
  case vc16.post.success.post.success.post.success.post.success =>
    rename_i s0 h0 n0 tail0 layer0 r1 tail1 layer1 len s1 hinvF cnt0 r bs layer cnt s2 hinvB cand0 r3 s3 hinvR r4 cand s hinv
    simp [rangeDown, n0, size] at hinv
    obtain ⟨hFi, hc⟩ := hinv
    have := L_le (V a) a.size
    simp only [cand]
    refine ⟨hFi.dsize, hFi.final, ?_⟩
    rw [hFi.dsize]
    have := Nat.mul_add a.size 2 (bitWidth (L (V a) a.size))
    omega
  all_goals simp

end Proofs.Cpp.Lis

namespace Proofs.Cpp.Lis

variable {T : Type} [LinearOrder T] [Inhabited T]

theorem mem_S_iff (a : Array T) (k i : Nat) :
    i ∈ S a k ↔ ∃ s : List Nat, IsLIS (V a) a.size s ∧ s[k]? = some i := by
  rw [mem_lis_iff]
  simp only [S, List.mem_filter, List.mem_range, P_iff]
  constructor
  · rintro ⟨_, h⟩; exact h
  · rintro ⟨h1, h2⟩; exact ⟨h1.1, h1, h2⟩

theorem S_pairwise (a : Array T) (k : Nat) :
    (S a k).Pairwise (fun i j => i < j ∧ V a j ≤ V a i) := by
  have h1 : (S a k).Pairwise (· < ·) := (List.pairwise_lt_range).filter _
  refine h1.imp_of_mem (fun {i j} hi hj hij => ⟨hij, ?_⟩)
  simp only [S, List.mem_filter, P_iff] at hi hj
  exact layer_antitone hij (by omega)

/-- `lis(a)` (library/array/lis.hpp). For `n = a.size < 2^31` and the LIS length `L`:

* the result has `L` rows, and `L` is the length of every LIS (a longest list of indices `i_0 < … < i_{L-1} < n` with
  `a[i_0] < … < a[i_{L-1}]`, `Proofs.Math.Lis.IsLIS`);
* an integer `i` is in row `k` iff `0 ≤ i` and `i` is the index at position `k` of some LIS;
* every row is increasing, and the values `a[i]` along a row are non-increasing;
* at most `1 + 11 n + n · bitWidth L` steps: `O(n log L)` time. -/
theorem lis_spec (a : Array T) (hn : a.size < 2 ^ 31) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.lis a
    ⦃⇓ r c => ⌜r.size = L (V a) a.size ∧
      (∀ s : List Nat, IsLIS (V a) a.size s → s.length = r.size) ∧
      (∃ s : List Nat, IsLIS (V a) a.size s) ∧
      (∀ k < r.size, ∀ i : Int, i ∈ r[k]!.toList ↔ 0 ≤ i ∧ ∃ s : List Nat, IsLIS (V a) a.size s ∧ s[k]? = some i.toNat) ∧
      (∀ k < r.size, r[k]!.toList.Pairwise (fun i j => i < j ∧ a[j.toNat]! ≤ a[i.toNat]!)) ∧
      c ≤ t0 + 1 + 11 * a.size + a.size * bitWidth (L (V a) a.size)⌝⦄ := by
  apply Triple.entails_wp_of_post (lis_run a hn t0)
  refine ⟨fun r c h => ?_, by simp⟩
  simp at h ⊢
  obtain ⟨hs, hrow, hc⟩ := h
  refine ⟨hs, fun s h => by rw [hs]; exact ((isLIS_iff _ _ _).mp h).2.2, ?_, fun k hk i => ?_, fun k hk => ?_, hc⟩
  · obtain ⟨s, h1, h2, h3⟩ := exists_long (V a) a.size
    exact ⟨s, (isLIS_iff _ _ _).mpr ⟨h1, h2, h3⟩⟩
  · rw [← Array.mem_toList_iff, hrow k (by omega)]
    simp only [List.mem_map]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact ⟨by omega, by simpa using (mem_S_iff a k j).mp hj⟩
    · rintro ⟨h0, h⟩; exact ⟨i.toNat, (mem_S_iff a k _).mpr h, by omega⟩
  · rw [hrow k (by omega), List.pairwise_map]
    exact (S_pairwise a k).imp (fun {i j} h => ⟨by omega, by simpa [V] using h.2⟩)

end Proofs.Cpp.Lis
