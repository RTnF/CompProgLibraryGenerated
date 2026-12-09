import Proofs.Math.WaveletMath
import Proofs.Cpp.Gen.WaveletMatrix
import Proofs.Cpp.Lib.Basic

open Std.Do Proofs.Cpp Proofs.Cpp.Gen Proofs.WaveletMath

namespace Proofs.Cpp.WaveletMatrix

theorem rangeDown_cursor {a b cur : Int} {pref suff : List Int} (h : rangeDown a b = pref ++ cur :: suff) :
    cur = b - pref.length ∧ pref.length < (b - a + 1).toNat := by
  have hl : pref.length < (rangeDown a b).length := by rw [h]; simp
  have e := congrArg (fun l => l[pref.length]?) h
  simp only [List.getElem?_append_right (Nat.le_refl pref.length), Nat.sub_self, List.getElem?_cons_zero] at e
  simp only [rangeDown, List.length_map, List.length_range] at e hl
  rw [List.getElem?_map, List.getElem?_range hl] at e
  simp at e
  exact ⟨by omega, hl⟩

/-- The representation: level `d` holds the zero counts of the sequence after `B - 1 - d` levels. -/
structure WInv (B : Nat) (a : List Int) (w : cp.WaveletMatrix (B : Int)) : Prop where
  hn : w.n = a.length
  zcs : w.zc.size = B
  nzs : w.nz.size = B
  rows : ∀ d, d < B → (w.zc[d]!).size = a.length + 1
  zcv : ∀ d i, d < B → i ≤ a.length → (w.zc[d]!)[i]! = (rank (z d) (lv B a (B - 1 - d)) i : Int)
  nzv : ∀ d, d < B → w.nz[d]! = ((lv B a (B - 1 - d)).countP (z d) : Int)
  vals : ∀ v ∈ a, 0 ≤ v ∧ v < 2 ^ B

theorem get_facts {B : Nat} {a : List Int} {w : cp.WaveletMatrix (B : Int)} (hw : WInv B a w) {L : Nat} (hL : L < B)
    {l : Int} (hl0 : 0 ≤ l) (hln : l ≤ a.length) :
    Cpp.get (Cpp.get w.zc ((B : Int) - 1 - L)) l = (rank (z (B - 1 - L)) (lv B a L) l.toNat : Int) ∧
    Cpp.get w.nz ((B : Int) - 1 - L) = ((lv B a L).countP (z (B - 1 - L)) : Int) := by
  have hd : ((B : Int) - 1 - L).toNat = B - 1 - L := by omega
  have e : B - 1 - (B - 1 - L) = L := by omega
  simp only [Cpp.get, hd]
  constructor
  · have := hw.zcv (B - 1 - L) l.toNat (by omega) (by omega)
    rw [e] at this; exact this
  · have := hw.nzv (B - 1 - L) (by omega)
    rw [e] at this; exact this

theorem bit_eq (x : Int) (hx : 0 ≤ x) (d : Nat) : Cpp.mod (Cpp.shr x (d : Int)) 2 = sh d x % 2 := by
  have h : Cpp.shr x (d : Int) = x / 2 ^ d := by simp [Cpp.shr, Int.shiftRight_eq_div_pow]
  rw [h]
  simp only [Cpp.mod]
  rw [Int.tmod_eq_emod_of_nonneg (Int.ediv_nonneg hx (by positivity))]
  rfl

theorem mem_slice {a : List Int} {l r : Nat} {v : Int} (h : v ∈ slice a l r) : v ∈ a :=
  List.mem_of_mem_drop (List.mem_of_mem_take h)

/-- The quantities of one query level, as naturals. -/
theorem level_facts {B : Nat} {a : List Int} {w : cp.WaveletMatrix (B : Int)} (hw : WInv B a w) {L : Nat}
    (hL : L < B) (l r : Int) (hl0 : 0 ≤ l) (hlr : l ≤ r) (hrn : r ≤ a.length) (A : List Int) (P : Int)
    (hs : slice (lv B a L) l.toNat r.toNat = A.filter (fun v => decide (sh (B - L) v = P)))
    (l0 r0 c : Int) (el : l0 = Cpp.get (Cpp.get w.zc ((B : Int) - 1 - L)) l)
    (er : r0 = Cpp.get (Cpp.get w.zc ((B : Int) - 1 - L)) r) (ec : c = Cpp.get w.nz ((B : Int) - 1 - L)) :
    0 ≤ l0 ∧ l0 ≤ r0 ∧ r0 ≤ c ∧ c + (r - r0) ≤ a.length ∧ l - l0 ≤ r - r0 ∧ 0 ≤ l - l0 ∧
    r0 - l0 = (A.countP (fun v => decide (sh (B - 1 - L) v = 2 * P)) : Int) ∧
    slice (lv B a (L + 1)) l0.toNat r0.toNat = A.filter (fun v => decide (sh (B - 1 - L) v = 2 * P)) ∧
    slice (lv B a (L + 1)) (c + (l - l0)).toNat (c + (r - r0)).toNat =
      A.filter (fun v => decide (sh (B - 1 - L) v = 2 * P + 1)) := by
  obtain ⟨g1, gn⟩ := get_facts hw hL hl0 (by omega)
  obtain ⟨g2, -⟩ := get_facts hw hL (by omega : 0 ≤ r) hrn
  rw [← el] at g1; rw [← er] at g2; rw [← ec] at gn
  have e1 : B - L = (B - 1 - L) + 1 := by omega
  rw [e1] at hs
  have hnext : lv B a (L + 1) = part (B - 1 - L) (lv B a L) := rfl
  rw [hnext]
  generalize B - 1 - L = d at *
  have hlen := lv_length B a L
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ :=
    level_step d (lv B a L) A P l.toNat r.toNat (by omega) (by omega) hs
  rw [g1, g2, gn]
  have hRl := rank_le_self (z d) (lv B a L) l.toNat
  have hRr := rank_le_self (z d) (lv B a L) r.toNat
  generalize rank (z d) (lv B a L) l.toNat = Rl at *
  generalize rank (z d) (lv B a L) r.toNat = Rr at *
  generalize (lv B a L).countP (z d) = C at *
  generalize A.countP (fun v => decide (sh d v = 2 * P)) = K at *
  generalize (lv B a L).length = N at *
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, ?_, ?_⟩
  · rw [Int.toNat_natCast, Int.toNat_natCast]; exact q7
  · rw [show (C : Int) + (l - Rl) = ((C + (l.toNat - Rl) : Nat) : Int) by omega,
      show (C : Int) + (r - Rr) = ((C + (r.toNat - Rr) : Nat) : Int) by omega,
      Int.toNat_natCast, Int.toNat_natCast]
    exact q8

theorem bit_cur (B L : Nat) (hL : L < B) (x : Int) (hx0 : 0 ≤ x) :
    Cpp.mod (Cpp.shr x ((B : Int) - 1 - L)) 2 = sh (B - 1 - L) x % 2 := by
  rw [show ((B : Int) - 1 - L) = ((B - 1 - L : Nat) : Int) by omega, bit_eq x hx0]

theorem sh_split (d : Nat) (x : Int) : sh d x = 2 * sh (d + 1) x + sh d x % 2 := by
  rw [sh_succ]; omega

/-- The invariant of `count_less` after `k` levels. -/
def CInv (B : Nat) (a A : List Int) (x : Int) (k : Nat) (l r res : Int) : Prop :=
  0 ≤ l ∧ l ≤ r ∧ r ≤ a.length ∧
  slice (lv B a k) l.toNat r.toNat = A.filter (fun v => decide (sh (B - k) v = sh (B - k) x)) ∧
  res = (A.countP (fun v => decide (sh (B - k) v < sh (B - k) x)) : Int)

theorem cl_next {B : Nat} {a : List Int} {w : cp.WaveletMatrix (B : Int)} (hw : WInv B a w) {L : Nat} (hL : L < B)
    (x : Int) (hx0 : 0 ≤ x) (A : List Int) (l r res : Int) (hi : CInv B a A x L l r res)
    (l0 r0 c : Int) (el : l0 = Cpp.get (Cpp.get w.zc ((B : Int) - 1 - L)) l)
    (er : r0 = Cpp.get (Cpp.get w.zc ((B : Int) - 1 - L)) r) (ec : c = Cpp.get w.nz ((B : Int) - 1 - L)) :
    (Cpp.mod (Cpp.shr x ((B : Int) - 1 - L)) 2 = 1 → CInv B a A x (L + 1) (c + (l - l0)) (c + (r - r0)) (res + (r0 - l0))) ∧
    (¬ Cpp.mod (Cpp.shr x ((B : Int) - 1 - L)) 2 = 1 → CInv B a A x (L + 1) l0 r0 res) := by
  obtain ⟨h1, h2, h3, hs, hres⟩ := hi
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9⟩ := level_facts hw hL l r h1 h2 h3 A _ hs l0 r0 c el er ec
  have e1 : B - L = (B - 1 - L) + 1 := by omega
  have e2 : B - (L + 1) = B - 1 - L := by omega
  rw [bit_cur B L hL x hx0]
  unfold CInv
  rw [e2]
  rw [e1] at hres f7 f8 f9
  have hsp := sh_split (B - 1 - L) x
  constructor
  · intro hb
    have hx : sh (B - 1 - L) x = 2 * sh (B - 1 - L + 1) x + 1 := by omega
    rw [hx, countP_lt_odd]
    exact ⟨by omega, by omega, by omega, f9, by rw [hres, f7]; push_cast; ring⟩
  · intro hb
    have hx : sh (B - 1 - L) x = 2 * sh (B - 1 - L + 1) x := by omega
    rw [hx, countP_lt_even]
    exact ⟨f1, f2, by omega, f8, hres⟩

/-- `count_less(l, r, x)`: the number of `i ∈ [l, r)` with `a[i] < x`, in `B + 1` steps. -/
theorem count_less_spec (B : Nat) (hB1 : 1 ≤ B) (hB : B ≤ 62) (a : List Int) (w : cp.WaveletMatrix (B : Int))
    (hw : WInv B a w) (l r x : Int) (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ a.length) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.WaveletMatrix.count_less w l r x
    ⦃⇓ res c => ⌜res = ((slice a l.toNat r.toNat).countP (fun v => decide (v < x)) : Int) ∧ c ≤ t0 + 1 + B⌝⦄ := by
  have hA : ∀ v ∈ slice a l.toNat r.toNat, 0 ≤ v ∧ v < 2 ^ B := fun v hv => hw.vals v (mem_slice hv)
  have hAlen : (slice a l.toNat r.toNat).length = r.toNat - l.toNat := slice_length a _ _ (by omega)
  mvcgen -trivial [cp.WaveletMatrix.count_less]
  case inv1 =>
    exact ⇓⟨xs, (l', r', res)⟩ c => ⌜CInv B a (slice a l.toNat r.toNat) x xs.prefix.length l' r' res ∧
      c = t0 + 1 + xs.prefix.length⌝
  case vc1.isTrue =>
    rename_i s0 hs0 zcv nzv hx
    simp only [decide_eq_true_eq] at hx
    refine ⟨?_, by omega⟩
    rw [List.countP_eq_zero.mpr (fun v hv => by have := hA v hv; simp; omega)]; rfl
  case vc2.isFalse.isTrue =>
    rename_i s0 hs0 zcv nzv hx1 hx2
    simp only [decide_eq_true_eq, Cpp.shl] at hx2
    refine ⟨?_, by omega⟩
    rw [List.countP_eq_length.mpr (fun v hv => by have := hA v hv; simp at hx2 ⊢; omega), hAlen]; omega
  case vc3.step.isTrue =>
    rename_i s0 hs0 zcv nzv hx1 hx2 pref cur suff hr b l1 ss r1 res1 s hinv l0 r0 hb resn ln rn
    rcases b with ⟨l', r', res'⟩
    obtain ⟨hcur, hL⟩ := rangeDown_cursor hr
    simp only [Int.sub_zero, Int.sub_add_cancel] at hcur hL
    subst hcur
    simp only [decide_eq_true_eq, decide_eq_false_iff_not, not_le] at hx1 hx2 hb
    obtain ⟨hi, ht⟩ := hinv
    dsimp only at hi ht
    refine ⟨?_, by simp only [List.length_append, List.length_singleton]; omega⟩
    simp only [List.length_append, List.length_singleton]
    exact (cl_next hw (by omega) x (by omega) _ l' r' res' hi _ _ _ rfl rfl rfl).1 hb
  case vc4.step.isFalse =>
    rename_i s0 hs0 zcv nzv hx1 hx2 pref cur suff hr b l1 ss r1 res1 s hinv l0 r0 hb
    rcases b with ⟨l', r', res'⟩
    obtain ⟨hcur, hL⟩ := rangeDown_cursor hr
    simp only [Int.sub_zero, Int.sub_add_cancel] at hcur hL
    subst hcur
    simp only [decide_eq_true_eq, decide_eq_false_iff_not, not_le] at hx1 hx2 hb
    obtain ⟨hi, ht⟩ := hinv
    dsimp only at hi ht
    refine ⟨?_, by simp only [List.length_append, List.length_singleton]; omega⟩
    simp only [List.length_append, List.length_singleton]
    exact (cl_next hw (by omega) x (by omega) _ l' r' res' hi _ _ _ rfl rfl rfl).2 hb
  case vc5.isFalse.isFalse.pre =>
    rename_i s0 hs0 zcv nzv hx1 hx2
    simp only [decide_eq_true_eq, decide_eq_false_iff_not, not_le, Cpp.shl] at hx1 hx2
    simp at hx2
    have hxB : sh B x = 0 := sh_top (by omega) hx2
    refine ⟨⟨hl, hlr, hr, ?_, ?_⟩, by simp; omega⟩
    · simp only [List.length_nil, Nat.sub_zero, lv, hxB]
      symm; apply List.filter_eq_self.mpr
      intro v hv; have := hA v hv; simp [sh_top this.1 this.2]
    · simp only [List.length_nil, Nat.sub_zero, hxB]
      rw [List.countP_eq_zero.mpr (fun v hv => by have := hA v hv; simp [sh_top this.1 this.2])]; rfl
  case vc6.isFalse.isFalse.post.success =>
    rename_i s0 hs0 zcv nzv hx1 hx2 rr ss res s hinv
    rcases rr with ⟨l', r', res'⟩
    obtain ⟨⟨-, -, -, -, hres⟩, ht⟩ := hinv
    have hlen : (rangeDown 0 ((B : Int) - 1)).length = B := by simp [rangeDown]
    rw [hlen, Nat.sub_self] at hres
    rw [hlen] at ht
    simp only [sh_zero] at hres
    exact ⟨hres, by omega⟩
  all_goals simp

/-- The invariant of `kth_smallest` after `k` levels: the slice holds the elements whose bits from `B - k` up are
`P`, the answer so far is `P · 2^(B-k)`, and `k0` is the number of smaller-prefix elements plus the rank left. -/
def KInv (B : Nat) (a A : List Int) (k0 : Nat) (L : Nat) (l r k res : Int) : Prop :=
  0 ≤ l ∧ l ≤ r ∧ r ≤ a.length ∧ 0 ≤ k ∧ k < r - l ∧
  ∃ P : Int, 0 ≤ P ∧ res = P * 2 ^ (B - L) ∧
    slice (lv B a L) l.toNat r.toNat = A.filter (fun v => decide (sh (B - L) v = P)) ∧
    (k0 : Int) = (A.countP (fun v => decide (sh (B - L) v < P)) : Int) + k

theorem kt_next {B : Nat} {a : List Int} {w : cp.WaveletMatrix (B : Int)} (hw : WInv B a w) {L : Nat} (hL : L < B)
    (A : List Int) (k0 : Nat) (l r k res : Int) (hi : KInv B a A k0 L l r k res)
    (l0 r0 c : Int) (el : l0 = Cpp.get (Cpp.get w.zc ((B : Int) - 1 - L)) l)
    (er : r0 = Cpp.get (Cpp.get w.zc ((B : Int) - 1 - L)) r) (ec : c = Cpp.get w.nz ((B : Int) - 1 - L)) :
    (k < r0 - l0 → KInv B a A k0 (L + 1) l0 r0 k res) ∧
    (¬ k < r0 - l0 → KInv B a A k0 (L + 1) (c + (l - l0)) (c + (r - r0)) (k - (r0 - l0))
      (res + Cpp.shl 1 ((B : Int) - 1 - L))) := by
  obtain ⟨h1, h2, h3, hk0, hk, P, hP, hres, hs, hk0e⟩ := hi
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9⟩ := level_facts hw hL l r h1 h2 h3 A P hs l0 r0 c el er ec
  have e1 : B - L = (B - 1 - L) + 1 := by omega
  have e2 : B - (L + 1) = B - 1 - L := by omega
  have hshl : Cpp.shl 1 ((B : Int) - 1 - L) = 2 ^ (B - 1 - L) := by
    simp only [Cpp.shl, Int.one_mul]; congr 1; omega
  unfold KInv
  rw [e2, hshl]
  rw [e1] at hres hs hk0e
  rw [pow_succ] at hres
  constructor
  · intro hb
    refine ⟨f1, f2, by omega, hk0, by omega, 2 * P, by omega, by rw [hres]; ring, f8, ?_⟩
    rw [countP_lt_even]; exact hk0e
  · intro hb
    refine ⟨by omega, by omega, by omega, by omega, by omega, 2 * P + 1, by omega, by rw [hres]; ring, f9, ?_⟩
    rw [countP_lt_odd]; push_cast; omega

theorem countP_le_split (A : List Int) (x : Int) :
    A.countP (fun v => decide (v ≤ x)) = A.countP (fun v => decide (v < x)) + A.countP (fun v => decide (v = x)) := by
  induction A with
  | nil => simp
  | cons v A ih =>
    simp only [List.countP_cons]
    rw [ih]
    split_ifs <;> simp_all <;> omega

/-- `kth_smallest(l, r, k)`: the value `v` with `count(a[i] < v) ≤ k < count(a[i] ≤ v)` over `i ∈ [l, r)`, i.e. the
`k`-th smallest (0-indexed) of `a[l, r)`, in `B + 1` steps. -/
theorem kth_smallest_spec (B : Nat) (hB1 : 1 ≤ B) (hB : B ≤ 62) (a : List Int) (w : cp.WaveletMatrix (B : Int))
    (hw : WInv B a w) (l r k : Int) (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ a.length) (hk0 : 0 ≤ k) (hk : k < r - l)
    (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.WaveletMatrix.kth_smallest w l r k
    ⦃⇓ res c => ⌜((slice a l.toNat r.toNat).countP (fun v => decide (v < res)) : Int) ≤ k ∧
      k < ((slice a l.toNat r.toNat).countP (fun v => decide (v ≤ res)) : Int) ∧ c = t0 + 1 + B⌝⦄ := by
  have hA : ∀ v ∈ slice a l.toNat r.toNat, 0 ≤ v ∧ v < 2 ^ B := fun v hv => hw.vals v (mem_slice hv)
  have hAlen : (slice a l.toNat r.toNat).length = r.toNat - l.toNat := slice_length a _ _ (by omega)
  mvcgen -trivial [cp.WaveletMatrix.kth_smallest]
  case inv1 =>
    exact ⇓⟨xs, (l', r', k', res)⟩ c => ⌜KInv B a (slice a l.toNat r.toNat) k.toNat xs.prefix.length l' r' k' res ∧
      c = t0 + 1 + xs.prefix.length⌝
  case vc1.step.isTrue =>
    rename_i s0 hs0 zcv nzv pref cur suff hr b l1 ss r1 ss2 k1 res1 s hinv l0 r0 hb
    rcases b with ⟨l', r', k', res'⟩
    obtain ⟨hcur, hL⟩ := rangeDown_cursor hr
    simp only [Int.sub_zero, Int.sub_add_cancel] at hcur hL
    subst hcur
    simp only [decide_eq_true_eq] at hb
    obtain ⟨hi, ht⟩ := hinv
    dsimp only at hi ht
    simp only [List.length_append, List.length_singleton]
    exact ⟨(kt_next hw (by omega) _ _ l' r' k' res' hi _ _ _ rfl rfl rfl).1 hb, by omega⟩
  case vc2.step.isFalse =>
    rename_i s0 hs0 zcv nzv pref cur suff hr b l1 ss r1 ss2 k1 res1 s hinv l0 r0 hb kn resn ln rn
    rcases b with ⟨l', r', k', res'⟩
    obtain ⟨hcur, hL⟩ := rangeDown_cursor hr
    simp only [Int.sub_zero, Int.sub_add_cancel] at hcur hL
    subst hcur
    simp only [decide_eq_true_eq] at hb
    obtain ⟨hi, ht⟩ := hinv
    dsimp only at hi ht
    simp only [List.length_append, List.length_singleton]
    exact ⟨(kt_next hw (by omega) _ _ l' r' k' res' hi _ _ _ rfl rfl rfl).2 hb, by omega⟩
  case vc3.pre =>
    rename_i s0 hs0 zcv nzv
    refine ⟨⟨hl, hlr, hr, hk0, hk, 0, le_refl _, by simp, ?_, ?_⟩, by simp; omega⟩
    · simp only [List.length_nil, Nat.sub_zero, lv]
      symm; apply List.filter_eq_self.mpr
      intro v hv; have := hA v hv; simp [sh_top this.1 this.2]
    · simp only [List.length_nil, Nat.sub_zero]
      rw [List.countP_eq_zero.mpr (fun v hv => by have := hA v hv; simp [sh_top this.1 this.2])]; simp; omega
  case vc4.post.success =>
    rename_i s0 hs0 zcv nzv rr ss ss2 res s hinv
    rcases rr with ⟨l', r', k', res'⟩
    obtain ⟨⟨h1, h2, h3, hk0', hk', P, hP, hres, hs, hk0e⟩, ht⟩ := hinv
    have hlen : (rangeDown 0 ((B : Int) - 1)).length = B := by simp [rangeDown]
    rw [hlen, Nat.sub_self] at hres hs hk0e
    rw [hlen] at ht
    simp only [sh_zero, pow_zero, Int.mul_one] at hres hs hk0e
    simp +zetaDelta only
    subst hres
    have hlen2 : (slice (lv B a B) l'.toNat r'.toNat).length = r'.toNat - l'.toNat :=
      slice_length _ _ _ (by rw [lv_length]; omega)
    rw [hs, ← List.countP_eq_length_filter] at hlen2
    rw [countP_le_split]
    refine ⟨by omega, by omega, ht⟩
  all_goals simp

theorem count_less_wp (B : Nat) (hB1 : 1 ≤ B) (hB : B ≤ 62) (a : List Int) (w : cp.WaveletMatrix (B : Int))
    (hw : WInv B a w) (l r x : Int) (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ a.length) {Q : PostCond Int PS} :
    ⦃fun t => ⌜∀ res c, res = ((slice a l.toNat r.toNat).countP (fun v => decide (v < x)) : Int) →
      c ≤ t + 1 + B → (Q.1 res c).down⌝⦄ cp.WaveletMatrix.count_less w l r x ⦃Q⦄ := by
  have W := wp_of_triple (Q := Q) (fun t0 => count_less_spec B hB1 hB a w hw l r x hl hlr hr t0)
  apply Triple.iff.mpr
  intro t ht
  apply (Triple.iff.mp W) t
  intro res c ⟨h1, h2⟩
  exact ht res c h1 h2

theorem countP_lt_succ (A : List Int) (x : Int) :
    A.countP (fun v => decide (v < x + 1)) = A.countP (fun v => decide (v < x)) + A.countP (fun v => decide (v = x)) := by
  induction A with
  | nil => simp
  | cons v A ih =>
    simp only [List.countP_cons]
    rw [ih]
    split_ifs <;> simp_all <;> omega

/-- `count(l, r, x)`: the number of `i ∈ [l, r)` with `a[i] = x`, in `2B + 3` steps. -/
theorem count_spec (B : Nat) (hB1 : 1 ≤ B) (hB : B ≤ 62) (a : List Int) (w : cp.WaveletMatrix (B : Int))
    (hw : WInv B a w) (l r x : Int) (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ a.length) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.WaveletMatrix.count w l r x
    ⦃⇓ res c => ⌜res = ((slice a l.toNat r.toNat).countP (fun v => decide (v = x)) : Int) ∧
      c ≤ t0 + 3 + 2 * B⌝⦄ := by
  have hA : ∀ v ∈ slice a l.toNat r.toNat, 0 ≤ v ∧ v < 2 ^ B := fun v hv => hw.vals v (mem_slice hv)
  mvcgen -trivial [cp.WaveletMatrix.count, count_less_wp]
  case vc4.a => exact a
  case vc2.hB1 => exact hB1
  case vc3.hB => exact hB
  case vc5.hw => exact hw
  case vc6.hl => exact hl
  case vc7.hlr => exact hlr
  case vc8.hr => exact hr
  case vc1.isTrue =>
    rename_i s0 hs0 nv zcv nzv hx
    simp only [Bool.or_eq_true, decide_eq_true_eq, Cpp.shl] at hx
    simp at hx
    refine ⟨?_, by omega⟩
    rw [List.countP_eq_zero.mpr (fun v hv => by have := hA v hv; simp; omega)]; rfl
  case vc9.isFalse =>
    rename_i s0 hs0 nv zcv nzv hx
    intro res c h1 h2
    simp only [WP.bind]
    refine (Triple.iff.mp (count_less_wp B hB1 hB a w hw l r x hl hlr hr)) c ?_
    intro res2 c2 h3 h4
    simp only [WP.pure]
    refine ⟨?_, by omega⟩
    rw [h1, h3, countP_lt_succ]; push_cast; ring

/-! Build -/

theorem bit0_iff (v : Int) (hv : 0 ≤ v) (d : Nat) : Cpp.mod (Cpp.shr v (d : Int)) 2 = 0 ↔ z d v = true := by
  rw [bit_eq v hv d, z_iff]

theorem get_list (x : Array Int) (S : List Int) (h : x.toList = S) (i : Nat) (hi : i < S.length) :
    Cpp.get x (i : Int) = S[i] := by
  simp only [Cpp.get, Int.toNat_natCast]
  have hs : i < x.size := by rw [← Array.length_toList, h]; exact hi
  rw [getElem!_pos x i hs]
  simp only [← Array.getElem_toList, h]

/-- The zero-count loop of level `d` after `I` elements. -/
def Z1 (B : Nat) (n : Nat) (d : Nat) (S : List Int) (zc0 zc : Array (Array Int)) (I : Nat) : Prop :=
  zc.size = B ∧ (∀ d', d' < B → (zc[d']!).size = n + 1) ∧ (∀ d', d' < B → d' ≠ d → zc[d']! = zc0[d']!) ∧
  (∀ i, i ≤ I → (zc[d]!)[i]! = (rank (z d) S i : Int))

theorem z1_step (B n d : Nat) (hd : d < B) (S : List Int) (hS : S.length = n) (hS0 : ∀ v ∈ S, 0 ≤ v)
    (curA : Array Int) (hcur : curA.toList = S) (zc0 zc : Array (Array Int)) (I : Nat) (hI : I < n)
    (h : Z1 B n d S zc0 zc I) :
    Z1 B n d S zc0 (Cpp.set zc (d : Int) (Cpp.set (Cpp.get zc (d : Int)) ((I : Int) + 1)
      (Cpp.get (Cpp.get zc (d : Int)) (I : Int) +
        (if decide (Cpp.mod (Cpp.shr (Cpp.get curA (I : Int)) (d : Int)) 2 = 0) then 1 else 0)))) (I + 1) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hg := get_list curA S hcur I (by omega)
  have hv0 : 0 ≤ S[I] := hS0 _ (List.getElem_mem _)
  have hrow : Cpp.get zc (d : Int) = zc[d]! := by simp [Cpp.get]
  have hval : Cpp.get (Cpp.get zc (d : Int)) (I : Int) +
      (if decide (Cpp.mod (Cpp.shr (Cpp.get curA (I : Int)) (d : Int)) 2 = 0) then 1 else 0) =
      (rank (z d) S (I + 1) : Int) := by
    rw [hrow, show Cpp.get zc[d]! (I : Int) = zc[d]![I]! by simp [Cpp.get], h4 I (le_refl _), hg,
      rank_succ _ _ _ (by omega)]
    by_cases hb : z d S[I] = true
    · rw [if_pos (by simpa using (bit0_iff _ hv0 d).mpr hb), if_pos hb]; push_cast; ring
    · rw [if_neg (by simpa using fun e => hb ((bit0_iff _ hv0 d).mp e)), if_neg hb]; simp
  rw [hval, hrow]
  have hzs : d < zc.size := by omega
  have hrs := h2 d hd
  refine ⟨by simp [h1], fun d' hd' => ?_, fun d' hd' hne => ?_, fun i hi => ?_⟩
  · rw [getElemBang_set _ _ _ _ (by simpa using hzs)]
    split
    · simp [hrs]
    · exact h2 d' hd'
  · rw [getElemBang_set _ _ _ _ (by simpa using hzs), if_neg (by simpa using hne)]
    exact h3 d' hd' hne
  · rw [getElemBang_set _ _ _ _ (by simpa using hzs), if_pos (by simp),
      getElemBang_set _ _ _ _ (by simp [hrs]; omega)]
    by_cases hiI : i = I + 1
    · rw [if_pos (by simp [hiI]), hiI]
    · rw [if_neg (by simp; omega)]; exact h4 i (by omega)

/-- The partition loop of level `d` after `I` elements: the zeros so far fill `[0, rank I)`, the ones so far fill
`[C, C + I - rank I)`. -/
def Z2 (n d : Nat) (S : List Int) (C : Nat) (nxt : Array Int) (p0 p1 : Int) (I : Nat) : Prop :=
  nxt.size = n ∧ p0 = (rank (z d) S I : Int) ∧ p1 = ((C + (I - rank (z d) S I) : Nat) : Int) ∧
  (∀ j, j < rank (z d) S I → nxt[j]! = ((S.take I).filter (z d))[j]!) ∧
  (∀ j, j < I - rank (z d) S I → nxt[C + j]! = ((S.take I).filter (fun v => !z d v))[j]!)

theorem notrank_lt (d : Nat) (S : List Int) (I : Nat) (hI : I < S.length) (hb : ¬ z d S[I] = true) :
    S.countP (z d) + (I - rank (z d) S I) < S.length := by
  have h1 := rank_not (z d) S (I + 1)
  have h2 := rank_le_count (fun v => !z d v) S (I + 1)
  have h3 := rank_succ (z d) S I hI
  have h4 := List.length_eq_countP_add_countP (z d) (l := S)
  have e : S.countP (fun v => !z d v) = S.countP (fun a => ¬ z d a = true) := by
    apply List.countP_congr; intro x _; simp
  rw [List.length_take, Nat.min_eq_left (by omega)] at h1
  rw [if_neg hb] at h3
  have := rank_le_self (z d) S I
  omega

theorem z2_zero (n d : Nat) (S : List Int) (hS : S.length = n) (curA : Array Int) (hcur : curA.toList = S)
    (nxt : Array Int) (p0 p1 : Int) (I : Nat) (hI : I < n) (h : Z2 n d S (S.countP (z d)) nxt p0 p1 I)
    (hb : z d (S[I]'(by omega)) = true) :
    Z2 n d S (S.countP (z d)) (Cpp.set nxt p0 (Cpp.get curA (I : Int))) (p0 + 1) p1 (I + 1) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hr := rank_succ (z d) S I (by omega)
  rw [if_pos hb] at hr
  have hrc := rank_le_count (z d) S (I + 1)
  have hft := filter_take_succ (z d) S I (by omega)
  have hfn := filter_take_succ (fun v => !z d v) S I (by omega)
  rw [if_pos hb] at hft
  rw [if_neg (by simp [hb])] at hfn
  rw [List.append_nil] at hfn
  have hlen := rank_eq_length (z d) S I
  have hg := get_list curA S hcur I (by omega)
  have hcl := List.countP_le_length (p := z d) (l := S)
  have hp0 : p0.toNat = rank (z d) S I := by omega
  have hp0s : p0.toNat < nxt.size := by omega
  refine ⟨by simp [h1], by rw [h2, hr]; push_cast; ring, by rw [h3, hr]; congr 2; omega, fun j hj => ?_,
    fun j hj => ?_⟩
  · rw [getElemBang_set _ _ _ _ hp0s, hft]
    by_cases hjr : j = rank (z d) S I
    · rw [if_pos (by omega), hg, hjr, getElem!_pos _ _ (by simp; omega)]
      rw [List.getElem_append_right (by omega)]; simp [hlen]
    · rw [if_neg (by omega), h4 j (by omega), getElem!_pos _ _ (by omega),
        getElem!_pos _ _ (by simp; omega), List.getElem_append_left (by omega)]
  · rw [getElemBang_set _ _ _ _ hp0s, if_neg (by omega), hfn]
    exact h5 j (by omega)

theorem z2_one (n d : Nat) (S : List Int) (hS : S.length = n) (curA : Array Int) (hcur : curA.toList = S)
    (nxt : Array Int) (p0 p1 : Int) (I : Nat) (hI : I < n) (h : Z2 n d S (S.countP (z d)) nxt p0 p1 I)
    (hb : ¬ z d (S[I]'(by omega)) = true) :
    Z2 n d S (S.countP (z d)) (Cpp.set nxt p1 (Cpp.get curA (I : Int))) p0 (p1 + 1) (I + 1) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hr := rank_succ (z d) S I (by omega)
  rw [if_neg hb] at hr
  have hrI := rank_le_self (z d) S I
  have hrc := rank_le_count (z d) S I
  have hlt := notrank_lt d S I (by omega) hb
  have hft := filter_take_succ (z d) S I (by omega)
  have hfn := filter_take_succ (fun v => !z d v) S I (by omega)
  rw [if_neg hb, List.append_nil] at hft
  rw [if_pos (by simp [hb])] at hfn
  have hnl : ((S.take I).filter (fun v => !z d v)).length = I - rank (z d) S I := by
    have := rank_not (z d) S I
    rw [List.length_take, Nat.min_eq_left (by omega)] at this
    rw [← this, rank_eq_length]
  have hg := get_list curA S hcur I (by omega)
  have hp1 : p1.toNat = S.countP (z d) + (I - rank (z d) S I) := by omega
  have hp1s : p1.toNat < nxt.size := by omega
  refine ⟨by simp [h1], by rw [h2, hr]; simp, by rw [h3, hr]; push_cast; omega, fun j hj => ?_, fun j hj => ?_⟩
  · rw [getElemBang_set _ _ _ _ hp1s, if_neg (by omega), hft]
    exact h4 j (by omega)
  · rw [getElemBang_set _ _ _ _ hp1s, hfn]
    by_cases hjr : j = I - rank (z d) S I
    · rw [if_pos (by omega), hg, hjr, getElem!_pos _ _ (by simp; omega)]
      rw [List.getElem_append_right (by omega)]; simp [hnl]
    · rw [if_neg (by omega), h5 j (by omega), getElem!_pos _ _ (by omega),
        getElem!_pos _ _ (by simp; omega), List.getElem_append_left (by omega)]

theorem z2_done (n d : Nat) (S : List Int) (hS : S.length = n) (nxt : Array Int) (p0 p1 : Int)
    (h : Z2 n d S (S.countP (z d)) nxt p0 p1 n) : nxt.toList = part d S := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have htk : S.take n = S := by rw [← hS]; exact List.take_length
  have hrn : rank (z d) S n = S.countP (z d) := by unfold rank; rw [htk]
  rw [htk] at h4 h5
  rw [hrn] at h4 h5
  have hfl : (S.filter (z d)).length = S.countP (z d) := by rw [List.countP_eq_length_filter]
  apply List.ext_getElem
  · simp [part_length, h1, hS]
  · intro j hj1 hj2
    simp only [Array.length_toList] at hj1
    have e := getElem!_pos nxt j hj1
    have hc := List.length_eq_countP_add_countP (z d) (l := S)
    have e2 : (S.filter (fun v => !z d v)).length = S.countP (fun a => ¬ z d a = true) := by
      rw [← List.countP_eq_length_filter]; apply List.countP_congr; intro x _; simp
    rw [Array.getElem_toList, ← e, ← getElem!_pos (part d S) j hj2]
    unfold part
    have hal : (S.filter (z d) ++ S.filter (fun v => !z d v)).length = S.length := by simp; omega
    by_cases hjc : j < S.countP (z d)
    · rw [h4 j hjc, getElem!_pos (S.filter (z d)) j (by omega), getElem!_pos _ j (by omega),
        List.getElem_append_left (by omega)]
    · have := h5 (j - S.countP (z d)) (by omega)
      rw [show S.countP (z d) + (j - S.countP (z d)) = j by omega] at this
      rw [this, getElem!_pos (S.filter _) _ (by omega), getElem!_pos _ j (by omega),
        List.getElem_append_right (by omega)]
      simp [hfl]

/-- The build after `L` levels: levels `d ≥ B - L` are filled, the other rows are still zero at index 0, and the
current sequence is `lv L`. -/
def OInv (B : Nat) (A : List Int) (L : Nat) (zc : Array (Array Int)) (nz cur nxt : Array Int) : Prop :=
  zc.size = B ∧ nz.size = B ∧ (∀ d, d < B → (zc[d]!).size = A.length + 1) ∧
  (∀ d, d < B → B - L ≤ d →
    (∀ i, i ≤ A.length → (zc[d]!)[i]! = (rank (z d) (lv B A (B - 1 - d)) i : Int)) ∧
    nz[d]! = ((lv B A (B - 1 - d)).countP (z d) : Int)) ∧
  (∀ d, d < B → d < B - L → (zc[d]!)[0]! = 0) ∧
  cur.toList = lv B A L ∧ nxt.size = A.length

theorem rank_full (q : Int → Bool) (S : List Int) : rank q S S.length = S.countP q := by
  unfold rank; rw [List.take_length]

theorem oinv_step (B : Nat) (A : List Int) (n : Nat) (hA : A.length = n) (L : Nat) (hL : L < B)
    (zcO : Array (Array Int)) (nzO curO nxtO : Array Int) (ho : OInv B A L zcO nzO curO nxtO)
    (r : Array (Array Int)) (hz : Z1 B n (B - 1 - L) (lv B A L) zcO r n)
    (nxt : Array Int) (p0 p1 : Int)
    (h2 : Z2 n (B - 1 - L) (lv B A L) ((lv B A L).countP (z (B - 1 - L))) nxt p0 p1 n) :
    OInv B A (L + 1) r (Cpp.set nzO ((B - 1 - L : Nat) : Int)
      (Cpp.get (Cpp.get r ((B - 1 - L : Nat) : Int)) (n : Int))) nxt nxt := by
  obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := ho
  obtain ⟨z1, z2, z3, z4⟩ := hz
  have hS : (lv B A L).length = n := by rw [lv_length, hA]
  have hdone := z2_done n (B - 1 - L) (lv B A L) hS nxt p0 p1 h2
  have hsz := h2.1
  have hval : Cpp.get (Cpp.get r ((B - 1 - L : Nat) : Int)) (n : Int) =
      ((lv B A L).countP (z (B - 1 - L)) : Int) := by
    simp only [Cpp.get, Int.toNat_natCast]
    rw [z4 n (le_refl _), ← hS, rank_full]
  rw [hval]
  have hnz : ((B - 1 - L : Nat) : Int).toNat < nzO.size := by simp; omega
  have e : B - 1 - (B - 1 - L) = L := by omega
  refine ⟨z1, by simp [o2], fun d hd => by rw [z2 d hd, hA], fun d hd hle => ?_, fun d hd hlt => ?_, ?_,
    by rw [hsz, hA]⟩
  · rw [getElemBang_set _ _ _ _ hnz]
    by_cases hdd : d = B - 1 - L
    · subst hdd
      refine ⟨fun i hi => ?_, by rw [if_pos (by simp), e]⟩
      rw [z4 i (by omega), e]
    · rw [if_neg (by simpa using hdd), z3 d hd hdd]
      exact o4 d hd (by omega)
  · rw [z3 d hd (by omega)]; exact o5 d hd (by omega)
  · rw [hdone]; rfl

/-- `WaveletMatrix<B>(a)` builds the representation of `a` in `2 + 3n + B(4n + 4)` steps. -/
theorem init_spec (B : Nat) (hB1 : 1 ≤ B) (hB : B ≤ 62) (a : Array Int) (hn : a.size < 2 ^ 31)
    (hv : ∀ v ∈ a.toList, 0 ≤ v ∧ v < 2 ^ B) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.WaveletMatrix.init (B := (B : Int)) a
    ⦃⇓ w c => ⌜WInv B a.toList w ∧ c = t0 + 2 + 3 * a.size + B * (4 * a.size + 4)⌝⦄ := by
  have hlvp : ∀ L, ∀ v ∈ lv B a.toList L, 0 ≤ v := fun L v hv' => (hv v ((lv_perm B a.toList L).mem_iff.mp hv')).1
  mvcgen -trivial [cp.WaveletMatrix.init]
  case inv1 =>
    exact ⇓⟨xs, (zc, nz, cur, nxt)⟩ c => ⌜OInv B a.toList xs.prefix.length zc nz cur nxt ∧
      c = t0 + 2 + 3 * a.size + B * (a.size + 3) + xs.prefix.length * (1 + 3 * a.size)⌝
  case inv2 =>
    rename_i s0 hs0 nv t1 t2 t3 zci t4 nzi pref cur suff hr b zc0 ss nz0 ss2 curA nxtA c1 hinv
    exact ⇓⟨xs, zc⟩ c => ⌜Z1 B a.size cur.toNat (lv B a.toList pref.length) b.1 zc xs.prefix.length ∧
      c = c1 + 1 + xs.prefix.length⌝
  case inv3 =>
    rename_i s0 hs0 nv t1 t2 t3 zci t4 nzi pref cur suff hr b zc0 ss nz0 ss2 curA nxtA c1 hinv zc1 nz1 p1 c2 hinv2
    exact ⇓⟨xs, (nxt, p0, p1)⟩ c => ⌜Z2 a.size cur.toNat (lv B a.toList pref.length)
      ((lv B a.toList pref.length).countP (z cur.toNat)) nxt p0 p1 xs.prefix.length ∧ c = c2 + xs.prefix.length⌝
  case vc1.step =>
    rename_i pref cur suff hr bo zc0 ss nz0 ss2 curA nxtA c1 hinv1 pref2 i suff2 hr2 b s hinv2 zcn
    rcases bo with ⟨zcO, nzO, curO, nxtO⟩
    obtain ⟨hcur, hL⟩ := rangeDown_cursor hr
    simp only [Int.sub_zero, Int.sub_add_cancel] at hcur hL
    have hi := range_cursor hr2
    have hiL := range_prefix_length hr2
    simp +zetaDelta only [Int.zero_add, Int.sub_zero, Proofs.Cpp.size] at hi hiL
    obtain ⟨⟨o1, o2, o3, o4, o5, o6, o7⟩, ht1⟩ := hinv1
    obtain ⟨hz, ht2⟩ := hinv2
    dsimp only at o6 hz ht2 ⊢
    have e : cur = ((B - 1 - pref.length : Nat) : Int) := by omega
    subst e hi
    simp only [Int.toNat_natCast, List.length_append, List.length_singleton] at hz ⊢
    refine ⟨?_, by omega⟩
    exact z1_step B a.size (B - 1 - pref.length) (by omega) _ (by rw [lv_length]; rfl) (hlvp _) curO o6 zcO b
      pref2.length (by omega) hz
  case vc2.step.pre =>
    rename_i pref cur suff hr bo zc0 ss nz0 ss2 curA nxtA c1 hinv1
    rcases bo with ⟨zcO, nzO, curO, nxtO⟩
    obtain ⟨hcur, hL⟩ := rangeDown_cursor hr
    simp only [Int.sub_zero, Int.sub_add_cancel] at hcur hL
    obtain ⟨⟨o1, o2, o3, o4, o5, o6, o7⟩, ht1⟩ := hinv1
    dsimp only at o4 o5 o6 ⊢
    simp only [SPred.down_pure]
    refine ⟨⟨o1, o3, fun _ _ _ => rfl, fun i hi => ?_⟩, by simp⟩
    have hi0 : i = 0 := by simpa using hi
    subst hi0
    rw [o5 _ (by omega) (by omega)]
    simp [rank]
  case vc3.step.isTrue =>
    rename_i pref cur suff hr bo zc0 ss nz0 ss2 curA nxtA c1 hinv1 r nzn p1i c2 hinv2 pref2 i suff2 hr2 b nxt1 ss3
      p0 p1 s hinv3 hb nxtn p0n
    rcases bo with ⟨zcO, nzO, curO, nxtO⟩
    rcases b with ⟨nxtB, p0B, p1B⟩
    obtain ⟨hcur, hL⟩ := rangeDown_cursor hr
    simp only [Int.sub_zero, Int.sub_add_cancel] at hcur hL
    have hi := range_cursor hr2
    have hiL := range_prefix_length hr2
    simp +zetaDelta only [Int.zero_add, Int.sub_zero, Proofs.Cpp.size] at hi hiL
    obtain ⟨⟨o1, o2, o3, o4, o5, o6, o7⟩, ht1⟩ := hinv1
    obtain ⟨hz, ht3⟩ := hinv3
    dsimp only at o6 hz ht3 ⊢
    have e : cur = ((B - 1 - pref.length : Nat) : Int) := by omega
    subst e hi
    simp only [Int.toNat_natCast, List.length_append, List.length_singleton] at hz ⊢
    have hS : (lv B a.toList pref.length).length = a.size := by rw [lv_length]; rfl
    have hg := get_list curO _ o6 pref2.length (by omega)
    have hbz : z (B - 1 - pref.length) ((lv B a.toList pref.length)[pref2.length]'(by omega)) = true := by
      rw [← bit0_iff _ (hlvp _ _ (List.getElem_mem _)), ← hg]; exact of_decide_eq_true hb
    exact ⟨z2_zero a.size _ _ hS curO o6 nxtB p0B p1B pref2.length (by omega) hz hbz, by omega⟩
  case vc4.step.isFalse =>
    rename_i pref cur suff hr bo zc0 ss nz0 ss2 curA nxtA c1 hinv1 r nzn p1i c2 hinv2 pref2 i suff2 hr2 b nxt1 ss3
      p0 p1 s hinv3 hb nxtn p1n
    rcases bo with ⟨zcO, nzO, curO, nxtO⟩
    rcases b with ⟨nxtB, p0B, p1B⟩
    obtain ⟨hcur, hL⟩ := rangeDown_cursor hr
    simp only [Int.sub_zero, Int.sub_add_cancel] at hcur hL
    have hi := range_cursor hr2
    have hiL := range_prefix_length hr2
    simp +zetaDelta only [Int.zero_add, Int.sub_zero, Proofs.Cpp.size] at hi hiL
    obtain ⟨⟨o1, o2, o3, o4, o5, o6, o7⟩, ht1⟩ := hinv1
    obtain ⟨hz, ht3⟩ := hinv3
    dsimp only at o6 hz ht3 ⊢
    have e : cur = ((B - 1 - pref.length : Nat) : Int) := by omega
    subst e hi
    simp only [Int.toNat_natCast, List.length_append, List.length_singleton] at hz ⊢
    have hS : (lv B a.toList pref.length).length = a.size := by rw [lv_length]; rfl
    have hg := get_list curO _ o6 pref2.length (by omega)
    have hbz : ¬ z (B - 1 - pref.length) ((lv B a.toList pref.length)[pref2.length]'(by omega)) = true := by
      rw [← bit0_iff _ (hlvp _ _ (List.getElem_mem _)), ← hg]; exact of_decide_eq_false (by simpa using hb)
    exact ⟨z2_one a.size _ _ hS curO o6 nxtB p0B p1B pref2.length (by omega) hz hbz, by omega⟩
  case vc5.step.post.success.pre =>
    rename_i pref cur suff hr bo zc0 ss nz0 ss2 curA nxtA c1 hinv1 r nzn p1i c2 hinv2
    rcases bo with ⟨zcO, nzO, curO, nxtO⟩
    obtain ⟨hcur, hL⟩ := rangeDown_cursor hr
    simp only [Int.sub_zero, Int.sub_add_cancel] at hcur hL
    obtain ⟨⟨o1, o2, o3, o4, o5, o6, o7⟩, ht1⟩ := hinv1
    obtain ⟨⟨z1, z2, z3, z4⟩, ht2⟩ := hinv2
    have hrl : (range 0 (size a)).length = a.size := by simp [range, Proofs.Cpp.size]
    dsimp only at o6 o7 z4 ht2 ⊢
    rw [hrl] at z4
    have e : cur = ((B - 1 - pref.length : Nat) : Int) := by omega
    subst e
    simp only [Int.toNat_natCast] at z4 ⊢
    have hS : (lv B a.toList pref.length).length = a.size := by rw [lv_length]; rfl
    have hnz : ((B - 1 - pref.length : Nat) : Int).toNat < nzO.size := by simp; omega
    refine ⟨⟨by rw [o7]; rfl, by simp [rank], ?_, fun j hj => by simp [rank] at hj, fun j hj => by simp [rank] at hj⟩,
      by simp <;> omega⟩
    simp +zetaDelta only [Cpp.get, Int.toNat_natCast]
    rw [getElemBang_set _ _ _ _ hnz, if_pos (by simp)]
    simp only [Cpp.get, Proofs.Cpp.size, Int.toNat_natCast]
    rw [z4 a.size (le_refl _), ← hS, rank_full]
    simp [rank]
  case vc6.step.post.success.post.success =>
    rename_i pref cur suff hr bo zc0 ss nz0 ss2 curA nxtA c1 hinv1 r nzn p1i c2 hinv2 r3 nxtn s hinv3
    rcases bo with ⟨zcO, nzO, curO, nxtO⟩
    rcases r3 with ⟨nxtB, p0B, p1B⟩
    obtain ⟨hcur, hL⟩ := rangeDown_cursor hr
    simp only [Int.sub_zero, Int.sub_add_cancel] at hcur hL
    obtain ⟨ho, ht1⟩ := hinv1
    obtain ⟨hz, ht2⟩ := hinv2
    obtain ⟨hz3, ht3⟩ := hinv3
    have hrl : (range 0 (size a)).length = a.size := by simp [range, Proofs.Cpp.size]
    dsimp only at ho hz ht1 ht2 hz3 ht3 ⊢
    rw [hrl] at hz hz3 ht2 ht3
    have e : cur = ((B - 1 - pref.length : Nat) : Int) := by omega
    subst e
    simp only [Int.toNat_natCast, List.length_append, List.length_singleton] at hz hz3 ⊢
    have hsz := hz3.1
    refine ⟨?_, ?_⟩
    · have := oinv_step B a.toList a.size rfl pref.length (by omega) zcO nzO curO nxtO ho r hz nxtB p0B p1B hz3
      simpa +zetaDelta [Proofs.Cpp.size] using this
    · rw [ht3, ht2, ht1, hsz]; ring
  case vc9.pre =>
    rename_i s0 hs0 nv t1 t2 t3 zci t4 nzi
    simp +zetaDelta only [Proofs.Cpp.replicate, Proofs.Cpp.size, List.length_nil, Nat.zero_mul, Nat.add_zero]
    refine ⟨⟨by simp, by simp, fun d hd => by simp [getElem!_pos, hd], fun d hd hle => by omega,
      fun d hd _ => by simp [getElem!_pos, hd], rfl, by simp⟩, ?_⟩
    simp only [Int.toNat_natCast, Array.size_replicate]
    rw [show ((a.size : Int) + 1).toNat = a.size + 1 by omega]; subst hs0; ring
  case vc10.post.success =>
    rename_i s0 hs0 nv t1 t2 t3 zci t4 nzi rr zc ss nz s hinv
    rcases rr with ⟨zcF, nzF, curF, nxtF⟩
    obtain ⟨⟨o1, o2, o3, o4, o5, o6, o7⟩, ht⟩ := hinv
    have hlen : (rangeDown 0 ((B : Int) - 1)).length = B := by simp [rangeDown]
    dsimp only at o4 ht ⊢
    rw [hlen] at o4 ht
    refine ⟨⟨by simp +zetaDelta [Proofs.Cpp.size], o1, o2, o3, fun d i hd hi => (o4 d hd (by omega)).1 i hi,
      fun d hd => (o4 d hd (by omega)).2, hv⟩, ?_⟩
    rw [ht]; ring
  all_goals simp

end Proofs.Cpp.WaveletMatrix
