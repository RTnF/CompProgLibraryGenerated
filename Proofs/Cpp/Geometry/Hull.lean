import Proofs.Cpp.Geometry.Polygon
import Proofs.Cpp.Lib.SortBy
import Proofs.Math.ConvexHull

/-! # `convex_hull` (library/geometry/polygon.hpp): the generated model computes the pure monotone chain -/

open Std.Do Proofs.Cpp Proofs.Cpp.Gen Proofs.Cpp.GeometryVector Proofs.ConvexHull

namespace Proofs.Cpp.GeometryHull

def toP (v : cp.Vec2 Int) : P := (v.x, v.y)

/-- The points sorted by `compare_x` (the lexicographic order on integers). -/
def sortedPts (p : Array (cp.Vec2 Int)) : Array (cp.Vec2 Int) :=
  (p.toList.mergeSort (fun a b => !Cpp.runBool (cp.Vec2.compare_x b a))).toArray

theorem foldl_take_succ {α β : Type} (f : β → α → β) (init : β) (l : List α) (i : Nat) (hi : i < l.length) :
    (l.take (i + 1)).foldl f init = f ((l.take i).foldl f init) l[i] := by
  rw [List.take_add_one, List.foldl_append]; simp [hi]

theorem popAll_length_le (strict : Bool) (lim : Nat) : ∀ (st : List P) (x : P), (popAll strict lim st x).length ≤ st.length
  | [], _ => by simp [popAll]
  | [a], _ => by simp [popAll]
  | a :: b :: r, x => by
      simp only [popAll]
      split
      · have := popAll_length_le strict lim (b :: r) x; simp at this ⊢; omega
      · simp

theorem pass_length_le (strict : Bool) (lim : Nat) : ∀ (xs st : List P),
    (xs.foldl (step strict lim) st).length ≤ st.length + xs.length
  | [], st => by simp
  | x :: xs, st => by
      simp only [List.foldl_cons]
      have h1 := pass_length_le strict lim xs (step strict lim st x)
      have h2 := popAll_length_le strict lim st x
      simp [step] at h1 ⊢; omega

theorem reverse_drop_getElem (st : List P) (m j : Nat) (hj : j < st.length - m) :
    (st.drop m).reverse[j]! = st.reverse[j]! := by
  have h1 : j < (st.drop m).reverse.length := by simp; omega
  have h2 : j < st.reverse.length := by simp; omega
  rw [getElem!_pos (st.drop m).reverse j h1, getElem!_pos st.reverse j h2]
  simp only [List.getElem_reverse, List.getElem_drop, List.length_drop]
  congr 1; omega

/-- The stack of the lower pass after the first `i` points. -/
def lowSt (strict : Bool) (qs : List P) (i : Nat) : List P := (qs.take i).foldl (step strict 2) []

/-- `ch[0, k)` holds the stack bottom first. -/
def ArrRel (ch : Array (cp.Vec2 Int)) (st : List P) : Prop := ∀ j < st.length, toP ch[j]! = st.reverse[j]!

/-- The current stack (the original with `k0 - k` elements removed) has its top two at `ch[k-1]`, `ch[k-2]`. -/
theorem cur_shape (st : List P) (k : Nat) (h2 : 2 ≤ k) (hk : k ≤ st.length) :
    st.drop (st.length - k) = st.reverse[k - 1]! :: st.reverse[k - 2]! :: st.drop (st.length - k + 2) := by
  have e1 : st.length - k < st.length := by omega
  have e2 : st.length - k + 1 < st.length := by omega
  rw [List.drop_eq_getElem_cons e1, List.drop_eq_getElem_cons e2]
  rw [getElem!_pos st.reverse (k - 1) (by simp; omega), getElem!_pos st.reverse (k - 2) (by simp; omega)]
  simp only [List.getElem_reverse, List.length_reverse,
    show st.length - 1 - (k - 1) = st.length - k by omega, show st.length - 1 - (k - 2) = st.length - k + 1 by omega,
    show st.length - k + 1 + 1 = st.length - k + 2 by omega]

theorem cur_short (st : List P) (k : Nat) (h2 : k < 2) (hk : k ≤ st.length) (strict : Bool) (x : P) :
    popAll strict 2 (st.drop (st.length - k)) x = st.drop (st.length - k) := by
  have hl : (st.drop (st.length - k)).length = k := by simp; omega
  match e : st.drop (st.length - k) with
  | [] => simp [popAll]
  | [a] => simp [popAll]
  | a :: b :: r => rw [e] at hl; simp at hl; omega

/-- The C++ test `sign(cross(...)) <= -1 + strict` is `popCond`. -/
theorem check_iff (strict : Bool) (c : Int) :
    decide (signVal c ≤ -1 + (if strict = true then 1 else 0)) = popCond strict c := by
  rw [signVal_int]
  unfold popCond
  cases strict <;> simp only [if_true, if_false, Bool.false_eq_true] <;>
    rcases lt_trichotomy c 0 with h | h | h <;>
    simp [Int.sign_eq_neg_one_of_neg, Int.sign_eq_one_of_pos, h] <;> omega

theorem sortedPts_size (p : Array (cp.Vec2 Int)) : (sortedPts p).size = p.size := by
  simp [sortedPts, List.length_mergeSort]

theorem lowSt_length (strict : Bool) (qs : List P) (i : Nat) : (lowSt strict qs i).length ≤ i := by
  have := pass_length_le strict 2 (qs.take i) []
  unfold lowSt; simp at this ⊢; omega

theorem toP_sub_cross (A B X : cp.Vec2 Int) :
    (A.x - B.x) * (X.y - A.y) - (A.y - B.y) * (X.x - A.x) = cr (sub (toP A) (toP B)) (sub (toP X) (toP A)) := by
  simp [toP, cr, sub]

theorem map_getElem (Q : Array (cp.Vec2 Int)) (i : Nat) (hi : i < Q.size) :
    (Q.toList.map toP)[i]'(by simp; omega) = toP Q[i]! := by
  simp [getElem!_pos Q i hi]

theorem arrRel_push (CH : Array (cp.Vec2 Int)) (st : List P) (m : Nat) (x : cp.Vec2 Int) (R : Nat)
    (hR : R = st.length - m) (hm : m ≤ st.length) (hsz : R < CH.size) (harr : ArrRel CH st) :
    ArrRel (Cpp.set CH (R : Int) x) (toP x :: st.drop m) := by
  intro j hj
  simp only [List.length_cons, List.length_drop] at hj
  rw [Cpp.getElemBang_set _ _ _ _ (by simpa using hsz)]
  simp only [Int.toNat_natCast, List.reverse_cons]
  by_cases hjR : j = R
  · subst hjR
    rw [if_pos rfl, getElem!_pos _ _ (by simp; omega), List.getElem_append_right (by simp; omega)]
    simp [hR]
  · rw [if_neg hjR, getElem!_pos CH j (by omega),
      getElem!_pos ((List.drop m st).reverse ++ [toP x]) j (by simp; omega),
      List.getElem_append_left (by simp; omega)]
    have := reverse_drop_getElem st m j (by omega)
    rw [getElem!_pos _ _ (by simp; omega)] at this
    rw [this, ← harr j (by omega), getElem!_pos CH j (by omega)]

theorem convex_hull_spec (p : Array (cp.Vec2 Int)) (strict : Bool) (hn : 3 ≤ p.size) (hsz : p.size < 2 ^ 31)
    (t : Nat) :
    ⦃fun k => ⌜k = t⌝⦄ cp.convex_hull p strict
    ⦃⇓ r k => ⌜r.2 = sortedPts p ∧ r.1.toList.map toP = hullList strict (r.2.toList.map toP) ∧
      k ≤ t + sortCost p.size + 60 * p.size + 20⌝⦄ := by
  mvcgen [cp.convex_hull, init_0_spec, op_sub_spec, cross_spec, sign_spec, Cpp.sortByM_spec]
  case vc2.inv =>
    rename_i _ _ _ _ Q _ _ _ _ _ S0 _
    exact ⟨fun b s => ⌜0 ≤ b.2.2 ∧ b.2.2 ≤ p.size ∧ b.2.1.size = 2 * p.size ∧
              b.1 = ((lowSt strict (Q.toList.map toP) b.2.2.toNat).length : Int) ∧
              ArrRel b.2.1 (lowSt strict (Q.toList.map toP) b.2.2.toNat) ∧ s + 8 * b.1.toNat ≤ S0 + 17 * b.2.2.toNat⌝,
           fun b s => ⌜b.2.2 = p.size ∧ b.2.1.size = 2 * p.size ∧
              b.1 = ((lowSt strict (Q.toList.map toP) p.size).length : Int) ∧
              ArrRel b.2.1 (lowSt strict (Q.toList.map toP) p.size) ∧ s + 8 * b.1.toNat ≤ S0 + 17 * p.size + 1⌝,
           fun b => (p.size - b.2.2).toNat⟩
  case vc4.inv =>
    rename_i _ _ _ _ Q _ _ _ _ _ _ _ _ k0 _ _ i s1 _ _
    exact ⟨fun k s => ⌜0 ≤ k ∧ k ≤ k0 ∧
              popAll strict 2 (lowSt strict (Q.toList.map toP) i.toNat) (toP Q[i.toNat]!) =
                popAll strict 2 ((lowSt strict (Q.toList.map toP) i.toNat).drop (k0 - k).toNat) (toP Q[i.toNat]!) ∧
              s + 8 * k.toNat ≤ s1 + 1 + 8 * k0.toNat⌝,
           fun k s => ⌜0 ≤ k ∧ k ≤ k0 ∧
              popAll strict 2 (lowSt strict (Q.toList.map toP) i.toNat) (toP Q[i.toNat]!) =
                (lowSt strict (Q.toList.map toP) i.toNat).drop (k0 - k).toNat ∧
              s + 8 * k.toNat ≤ s1 + 9 + 8 * k0.toNat⌝,
           fun k => k.toNat⟩
  case vc5.step.isTrue.post.success.post.success.post.success.post.success.isTrue =>
    rename_i _ _ _ _ Q _ _ hQ _ _ _ _ B K0 _ CH I S5 hout hcond KK S4 hin _ hge V1 S3 hv1 V2 S2 hv2 C S1 hc R S hr hchk
    obtain ⟨hI0, hIn, hchs, hK0, harr, hko⟩ := hout
    obtain ⟨hk0, hkK, hpopeq, hkt⟩ := hin
    obtain ⟨hQe, hQt⟩ := hQ
    simp +zetaDelta only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, not_lt] at hcond
    have hQs : Q.size = p.size := by rw [hQe]; exact sortedPts_size p
    set st0 := lowSt strict (Q.toList.map toP) I.toNat with hst0
    have hlen0 : st0.length ≤ I.toNat := lowSt_length strict _ _
    have hK0' : K0 = (st0.length : Int) := hK0
    have hIn' : I < p.size := by simp +zetaDelta [Cpp.size] at hcond; omega
    obtain ⟨rfl, rfl⟩ := hv1
    obtain ⟨rfl, rfl⟩ := hv2
    obtain ⟨rfl, rfl⟩ := hc
    obtain ⟨rfl, rfl⟩ := hr
    simp only [decide_eq_true_eq] at hge
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hchk
    have hk2 : 2 ≤ KK.toNat := by omega
    have hshape := cur_shape st0 KK.toNat hk2 (by omega)
    have hm : (K0 - KK).toNat = st0.length - KK.toNat := by omega
    refine ⟨hk0, hkK, ?_, by omega⟩
    rw [hpopeq, hm, hshape]
    simp only [popAll]
    rw [if_neg]
    rintro ⟨_, hc⟩
    apply hchk
    apply of_decide_eq_true
    rw [check_iff, toP_sub_cross]
    have ha := harr (KK.toNat - 1) (by omega)
    have hb := harr (KK.toNat - 2) (by omega)
    simp only [Cpp.get_eq]
    rw [show (KK - 1).toNat = KK.toNat - 1 by omega, show (KK - 2).toNat = KK.toNat - 2 by omega, ha, hb]
    exact hc
  case vc6.step.isTrue.post.success.post.success.post.success.post.success.isFalse =>
    rename_i _ _ _ _ Q _ _ hQ _ _ _ _ B K0 _ CH I S5 hout hcond KK S4 hin _ hge V1 S3 hv1 V2 S2 hv2 C S1 hc R S hr hchk _
    obtain ⟨hI0, hIn, hchs, hK0, harr, hko⟩ := hout
    obtain ⟨hk0, hkK, hpopeq, hkt⟩ := hin
    obtain ⟨hQe, hQt⟩ := hQ
    simp +zetaDelta only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, not_lt] at hcond
    have hQs : Q.size = p.size := by rw [hQe]; exact sortedPts_size p
    set st0 := lowSt strict (Q.toList.map toP) I.toNat with hst0
    have hlen0 : st0.length ≤ I.toNat := lowSt_length strict _ _
    have hK0' : K0 = (st0.length : Int) := hK0
    have hIn' : I < p.size := by simp +zetaDelta [Cpp.size] at hcond; omega
    obtain ⟨rfl, rfl⟩ := hv1
    obtain ⟨rfl, rfl⟩ := hv2
    obtain ⟨rfl, rfl⟩ := hc
    obtain ⟨rfl, rfl⟩ := hr
    simp only [decide_eq_true_eq] at hge
    simp only [Bool.not_eq_true', Bool.not_eq_false] at hchk
    have hk2 : 2 ≤ KK.toNat := by omega
    have hshape := cur_shape st0 KK.toNat hk2 (by omega)
    have hm : (K0 - KK).toNat = st0.length - KK.toNat := by omega
    have hm1 : (K0 - (KK - 1)).toNat = st0.length - KK.toNat + 1 := by omega
    refine ⟨⟨by omega, by omega, ?_, by simp +zetaDelta only; omega⟩, by simp +zetaDelta only; omega⟩
    rw [hpopeq, hm, hshape, hm1]
    have hc' : popCond strict (cr (sub st0.reverse[KK.toNat - 1]! st0.reverse[KK.toNat - 2]!)
        (sub (toP Q[I.toNat]!) st0.reverse[KK.toNat - 1]!)) = true := by
      have ha := harr (KK.toNat - 1) (by omega)
      have hb := harr (KK.toNat - 2) (by omega)
      have hceq : cr (sub st0.reverse[KK.toNat - 1]! st0.reverse[KK.toNat - 2]!)
          (sub (toP Q[I.toNat]!) st0.reverse[KK.toNat - 1]!) =
          ((Cpp.get CH (KK - 1)).x - (Cpp.get CH (KK - 2)).x) * ((Cpp.get Q I).y - (Cpp.get CH (KK - 1)).y) -
            ((Cpp.get CH (KK - 1)).y - (Cpp.get CH (KK - 2)).y) * ((Cpp.get Q I).x - (Cpp.get CH (KK - 1)).x) := by
        rw [← ha, ← hb, ← toP_sub_cross]
        simp only [Cpp.get_eq, show (KK - 1).toNat = KK.toNat - 1 by omega, show (KK - 2).toNat = KK.toNat - 2 by omega]
        rfl
      rw [hceq, ← check_iff]
      simpa using hchk
    simp only [popAll]
    rw [if_pos ⟨by simp, hc'⟩]
    have e1 : st0.length - KK.toNat + 1 < st0.length := by omega
    rw [List.drop_eq_getElem_cons (i := st0.length - KK.toNat + 1) (l := st0) e1,
      getElem!_pos st0.reverse (KK.toNat - 2) (by simp; omega)]
    simp only [List.getElem_reverse, List.length_reverse,
      show st0.length - 1 - (KK.toNat - 2) = st0.length - KK.toNat + 1 by omega,
      show st0.length - KK.toNat + 1 + 1 = st0.length - KK.toNat + 2 by omega]
  case vc7.step.isFalse.isTrue =>
    rename_i _ _ _ _ Q _ _ hQ _ _ _ _ B K0 _ CH I S5 hout hcond KK S4 hin _ hlt hbrk
    obtain ⟨hI0, hIn, hchs, hK0, harr, hko⟩ := hout
    obtain ⟨hk0, hkK, hpopeq, hkt⟩ := hin
    obtain ⟨hQe, hQt⟩ := hQ
    simp +zetaDelta only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, not_lt] at hcond
    have hQs : Q.size = p.size := by rw [hQe]; exact sortedPts_size p
    set st0 := lowSt strict (Q.toList.map toP) I.toNat with hst0
    have hlen0 : st0.length ≤ I.toNat := lowSt_length strict _ _
    have hK0' : K0 = (st0.length : Int) := hK0
    have hIn' : I < p.size := by simp +zetaDelta [Cpp.size] at hcond; omega
    simp only [decide_eq_true_eq, not_le] at hlt
    have hm : (K0 - KK).toNat = st0.length - KK.toNat := by omega
    refine ⟨hk0, hkK, ?_, by omega⟩
    rw [hpopeq, hm, cur_short st0 KK.toNat (by omega) (by omega)]
  case vc9.step.isFalse.pre =>
    rename_i _ _ _ _ Q _ _ hQ _ _ _ _ B K0 _ CH I S5 hout hcond
    obtain ⟨hI0, hIn, hchs, hK0, harr, hko⟩ := hout
    have hK0' : K0 = ((lowSt strict (Q.toList.map toP) I.toNat).length : Int) := hK0
    have hIn' : I ≤ p.size := hIn
    have hlen0 := lowSt_length strict (Q.toList.map toP) I.toNat
    refine ⟨⟨by omega, le_refl _, by simp, le_refl _⟩, ?_⟩
    simp only [Cpp.fuel]; omega
  case vc10.step.isFalse.post.success =>
    rename_i _ _ _ _ Q _ _ hQ _ _ _ _ B K0 _ CH I S5 hout hcond R _ _ _ S hdone
    obtain ⟨hI0, hIn, hchs, hK0, harr, hko⟩ := hout
    obtain ⟨hR0, hRK, hpopeq, hRt⟩ := hdone
    obtain ⟨hQe, hQt⟩ := hQ
    simp +zetaDelta only [Bool.not_eq_true', decide_eq_false_iff_not, not_lt, decide_eq_true_eq] at hcond
    have hQs : Q.size = p.size := by rw [hQe]; exact sortedPts_size p
    have hK0' : K0 = ((lowSt strict (Q.toList.map toP) I.toNat).length : Int) := hK0
    have hI0' : 0 ≤ I := hI0
    have hI' : I < p.size := by simp +zetaDelta [Cpp.size] at hcond; omega
    have hlen0 := lowSt_length strict (Q.toList.map toP) I.toNat
    have hst1 : lowSt strict (Q.toList.map toP) (I + 1).toNat =
        step strict 2 (lowSt strict (Q.toList.map toP) I.toNat) (toP Q[I.toNat]!) := by
      rw [show (I + 1).toNat = I.toNat + 1 by omega]
      unfold lowSt
      rw [foldl_take_succ _ _ _ _ (by simp; omega), map_getElem Q _ (by omega)]
    simp only [step] at hst1
    rw [hpopeq] at hst1
    have hB0 : 0 ≤ B.2.2 := hI0'
    have hB1 : B.2.2 < p.size := hI'
    simp only [Cpp.get_eq]
    refine ⟨⟨by simp +zetaDelta only; omega, by simp +zetaDelta only; omega, by simp +zetaDelta [hchs], ?_, ?_, ?_⟩,
      by simp +zetaDelta only; omega⟩
    · simp +zetaDelta only; rw [hst1]; simp; omega
    · simp +zetaDelta only; rw [hst1]
      have := arrRel_push CH (lowSt strict (Q.toList.map toP) I.toNat) (K0 - R).toNat Q[I.toNat]! R.toNat
        (by omega) (by omega) (by rw [hchs]; omega) harr
      rwa [Int.toNat_of_nonneg hR0] at this
    · simp +zetaDelta only; omega
  case vc11.isFalse.post.success.post.success.pre =>
    rename_i _ _ _ hn2 Q _ _ hQ Z _ S hZ
    obtain ⟨hQe, rfl⟩ := hQ
    obtain ⟨rfl, rfl⟩ := hZ
    refine ⟨⟨le_refl _, by simp +zetaDelta only; omega, by simp +zetaDelta [Cpp.replicate, Cpp.size]; omega, by simp [lowSt],
      fun j hj => by simp [lowSt] at hj, by simp⟩, ?_⟩
    simp +zetaDelta only [Cpp.fuel]; omega
  case vc3.step.isTrue =>
    rename_i _ _ _ _ Q _ _ hQ _ _ _ _ B K0 _ CH I S hout hcond
    obtain ⟨hI0, hIn, hchs, hK0, harr, hko⟩ := hout
    simp +zetaDelta only [Bool.not_eq_true', decide_eq_false_iff_not, not_lt, decide_eq_true_eq, Bool.not_eq_eq_eq_not,
      Bool.not_true] at hcond
    have hIle : B.2.2 ≤ p.size := hIn
    have hI : I = p.size := by
      show B.2.2 = p.size
      simp +zetaDelta [Cpp.size] at hcond; omega
    have hIn' : I = (p.size : Int) := hI
    refine ⟨hI, hchs, ?_, ?_, ?_⟩
    · rw [hK0]; simp +zetaDelta only [hIn', Int.toNat_natCast]
    · simp +zetaDelta only [hIn', Int.toNat_natCast] at harr; exact harr
    · simp +zetaDelta only [hIn', Int.toNat_natCast] at hko; omega
  all_goals trace_state
  all_goals sorry

end Proofs.Cpp.GeometryHull
