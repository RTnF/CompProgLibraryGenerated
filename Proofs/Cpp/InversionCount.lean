import Proofs.Math.InversionMath
import Proofs.Cpp.Gen.InversionCount
import Proofs.Cpp.Lib.Basic

open Std.Do Proofs.Cpp Proofs.Cpp.Gen Proofs.InversionMath

namespace Proofs.Cpp.InversionCount

/-- The elements `x[a], …, x[b - 1]`. -/
def seg {T : Type} [Inhabited T] (x : Array T) (a b : Nat) : List T := (List.range' a (b - a)).map (fun k => x[k]!)

section
variable {T : Type} [Inhabited T]

theorem seg_empty (x : Array T) (a : Nat) : seg x a a = [] := by simp [seg]

theorem seg_snoc (x : Array T) {a b : Nat} (h : a ≤ b) : seg x a (b + 1) = seg x a b ++ [x[b]!] := by
  unfold seg
  rw [show b + 1 - a = (b - a) + 1 by omega, List.range'_concat, List.map_append]
  simp [show a + (b - a) = b by omega]

theorem seg_append (x : Array T) {a b c : Nat} (h1 : a ≤ b) (h2 : b ≤ c) : seg x a c = seg x a b ++ seg x b c := by
  unfold seg
  rw [show c - a = (b - a) + (c - b) by omega, ← List.range'_append, List.map_append]
  simp [show a + (b - a) = b by omega]

theorem seg_cons (x : Array T) {a b : Nat} (h : a < b) : seg x a b = x[a]! :: seg x (a + 1) b := by
  unfold seg
  rw [show b - a = (b - (a + 1)) + 1 by omega, List.range'_succ]
  simp

theorem mem_seg (x : Array T) (a b : Nat) (r : T) : r ∈ seg x a b ↔ ∃ m, a ≤ m ∧ m < b ∧ x[m]! = r := by
  unfold seg
  simp only [List.mem_map, List.mem_range'_1]
  constructor
  · rintro ⟨k, hk, rfl⟩; exact ⟨k, by omega, by omega, rfl⟩
  · rintro ⟨m, h1, h2, rfl⟩; exact ⟨m, by omega, rfl⟩

theorem seg_congr {x y : Array T} {a b : Nat} (h : ∀ k, a ≤ k → k < b → x[k]! = y[k]!) : seg x a b = seg y a b := by
  unfold seg
  apply List.map_congr_left
  intro k hk
  simp only [List.mem_range'_1] at hk
  exact h _ (by omega) (by omega)

theorem seg_length (x : Array T) (a b : Nat) : (seg x a b).length = b - a := by simp [seg]

end

section
variable {T : Type} [Inhabited T] [LT T] [DecidableLT T]

theorem sorted_sub {x : Array T} {a b i : Nat} (h : Sorted (seg x a b)) (hi : a ≤ i) : Sorted (seg x i b) := by
  by_cases hib : i ≤ b
  · rw [seg_append x hi hib] at h
    exact (List.pairwise_append.mp h).2.1
  · simp [seg, show b - i = 0 by omega, Sorted]

/-- In a sorted run, nothing after position `i` is smaller than `x[i]`. -/
theorem sorted_after {x : Array T} {a b i : Nat} (h : Sorted (seg x a b)) (h1 : a ≤ i) (h2 : i < b) :
    ∀ r ∈ seg x (i + 1) b, ¬ r < x[i]! := by
  have hs := sorted_sub h h1
  rw [seg_cons x h2] at hs
  exact (List.pairwise_cons.mp hs).1

end

section
variable {T : Type} [Inhabited T] [LT T] [DecidableLT T]

/-- The merge loop after writing `dst[lo, k)` from `src[lo, i)` and `src[mid, j)`. -/
structure MInv (src dst : Array T) (lo mid hi : Nat) (k : Nat) (i j : Nat) (d : Array T) (acc : Nat) : Prop where
  bounds : lo ≤ i ∧ i ≤ mid ∧ mid ≤ j ∧ j ≤ hi
  count : k = lo + (i - lo) + (j - mid)
  size : d.size = dst.size
  outside : ∀ m, (m < lo ∨ k ≤ m) → d[m]! = dst[m]!
  sorted : Sorted (seg d lo k)
  perm : (seg d lo k).Perm (seg src lo i ++ seg src mid j)
  below : ∀ x ∈ seg d lo k, ∀ r ∈ seg src i mid ++ seg src j hi, ¬ r < x
  acc_eq : acc = cross (seg src lo mid) (seg src mid j)

theorem minv_start (src dst : Array T) (lo mid hi : Nat) (h1 : lo ≤ mid) (h2 : mid ≤ hi) :
    MInv src dst lo mid hi lo lo mid dst 0 := by
  refine ⟨⟨Nat.le_refl _, h1, Nat.le_refl _, h2⟩, by omega, rfl, fun _ _ => rfl, ?_, ?_, ?_, ?_⟩
  · simp [seg_empty, Sorted]
  · simp [seg_empty]
  · simp [seg_empty]
  · simp [seg_empty, cross]

theorem minv_right (sw : StrictWeak T) {src dst : Array T} {lo mid hi k i j : Nat} {d : Array T} {acc : Nat}
    (hs : hi ≤ src.size) (hd : dst.size = src.size) (hk : k < hi)
    (hL : Sorted (seg src lo mid)) (hR : Sorted (seg src mid hi))
    (h : MInv src dst lo mid hi k i j d acc) (hj : j < hi) (take : i = mid ∨ src[j]! < src[i]!) :
    MInv src dst lo mid hi (k + 1) i (j + 1) (d.set! k src[j]!) (acc + (mid - i)) := by
  obtain ⟨⟨b1, b2, b3, b4⟩, hcount, hsize, hout, hsort, hperm, hbelow, hacc⟩ := h
  have hks : k < d.size := by omega
  have ent : ∀ m, (d.set! k src[j]!)[m]! = if m = k then src[j]! else d[m]! := by
    intro m
    have := getElemBang_set d (k : Int) src[j]! m (by simpa using hks)
    simpa [Proofs.Cpp.set] using this
  have segk : seg (d.set! k src[j]!) lo k = seg d lo k :=
    seg_congr (fun m _ hm => by rw [ent, if_neg (by omega)])
  have segk1 : seg (d.set! k src[j]!) lo (k + 1) = seg d lo k ++ [src[j]!] := by
    rw [seg_snoc _ (by omega), segk, ent, if_pos rfl]
  have yrem : src[j]! ∈ seg src i mid ++ seg src j hi := by
    rw [List.mem_append, mem_seg, mem_seg]; exact Or.inr ⟨j, Nat.le_refl _, hj, rfl⟩
  -- every remaining left element is larger than the taken one
  have bigger : ∀ r ∈ seg src i mid, src[j]! < r := by
    intro r hr
    rcases take with e | lt
    · subst e; simp [seg_empty] at hr
    · obtain ⟨m, m1, m2, rfl⟩ := (mem_seg _ _ _ _).mp hr
      by_cases em : m = i
      · subst em; exact lt
      · exact sw.lt_of_lt_le lt (sorted_after hL (by omega) (by omega) _ ((mem_seg _ _ _ _).mpr ⟨m, by omega, m2, rfl⟩))
  refine ⟨⟨b1, b2, by omega, by omega⟩, by omega, by simp [hsize], ?_, ?_, ?_, ?_, ?_⟩
  · intro m hm
    rw [ent, if_neg (by omega)]
    exact hout m (by omega)
  · rw [segk1]
    unfold Sorted at hsort ⊢
    rw [List.pairwise_append]
    refine ⟨hsort, by simp, ?_⟩
    intro x hx y hy
    simp only [List.mem_singleton] at hy
    subst hy
    exact hbelow x hx _ yrem
  · rw [segk1, seg_snoc src (by omega)]
    simpa using hperm.append_right [src[j]!]
  · intro x hx r hr
    rw [segk1, List.mem_append, List.mem_singleton] at hx
    have hr' : r ∈ seg src i mid ++ seg src j hi := by
      rw [List.mem_append] at hr ⊢
      rcases hr with hr | hr
      · exact Or.inl hr
      · right; rw [seg_cons src hj]; exact List.mem_cons_of_mem _ hr
    rcases hx with hx | rfl
    · exact hbelow x hx r hr'
    · rw [List.mem_append] at hr
      rcases hr with hr | hr
      · exact sw.asymm (bigger r hr)
      · exact sorted_after hR (by omega) hj r hr
  · rw [hacc, seg_snoc src (by omega), cross_append_right, seg_append src b1 b2]
    simp only [cross, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.countP_append]
    have z : (seg src lo i).countP (fun x => decide (src[j]! < x)) = 0 := by
      rw [List.countP_eq_zero]
      intro x hx
      have hx' : x ∈ seg d lo k := hperm.symm.subset (List.mem_append_left _ hx)
      simpa using hbelow x hx' _ yrem
    have f : (seg src i mid).countP (fun x => decide (src[j]! < x)) = mid - i := by
      rw [List.countP_eq_length.mpr (fun x hx => by simpa using bigger x hx), seg_length]
    rw [z, f]
    omega

theorem minv_left (sw : StrictWeak T) {src dst : Array T} {lo mid hi k i j : Nat} {d : Array T} {acc : Nat}
    (hs : hi ≤ src.size) (hd : dst.size = src.size) (hk : k < hi)
    (hL : Sorted (seg src lo mid)) (hR : Sorted (seg src mid hi))
    (h : MInv src dst lo mid hi k i j d acc) (skip : ¬ (j < hi ∧ (i = mid ∨ src[j]! < src[i]!))) :
    MInv src dst lo mid hi (k + 1) (i + 1) j (d.set! k src[i]!) acc := by
  obtain ⟨⟨b1, b2, b3, b4⟩, hcount, hsize, hout, hsort, hperm, hbelow, hacc⟩ := h
  have him : i < mid := by
    apply Classical.byContradiction; intro hn
    have : j < hi := by omega
    exact skip ⟨this, Or.inl (by omega)⟩
  have hks : k < d.size := by omega
  have ent : ∀ m, (d.set! k src[i]!)[m]! = if m = k then src[i]! else d[m]! := by
    intro m
    have := getElemBang_set d (k : Int) src[i]! m (by simpa using hks)
    simpa [Proofs.Cpp.set] using this
  have segk : seg (d.set! k src[i]!) lo k = seg d lo k :=
    seg_congr (fun m _ hm => by rw [ent, if_neg (by omega)])
  have segk1 : seg (d.set! k src[i]!) lo (k + 1) = seg d lo k ++ [src[i]!] := by
    rw [seg_snoc _ (by omega), segk, ent, if_pos rfl]
  have xrem : src[i]! ∈ seg src i mid ++ seg src j hi := by
    rw [List.mem_append, mem_seg, mem_seg]; exact Or.inl ⟨i, Nat.le_refl _, him, rfl⟩
  refine ⟨⟨by omega, him, b3, b4⟩, by omega, by simp [hsize], ?_, ?_, ?_, ?_, hacc⟩
  · intro m hm
    rw [ent, if_neg (by omega)]
    exact hout m (by omega)
  · rw [segk1]
    unfold Sorted at hsort ⊢
    rw [List.pairwise_append]
    refine ⟨hsort, by simp, ?_⟩
    intro x hx y hy
    simp only [List.mem_singleton] at hy
    subst hy
    exact hbelow x hx _ xrem
  · rw [segk1, seg_snoc src b1]
    have : (seg d lo k ++ [src[i]!]).Perm (seg src lo i ++ seg src mid j ++ [src[i]!]) := hperm.append_right _
    refine this.trans ?_
    simp only [List.append_assoc]
    exact (List.perm_append_left_iff _).mpr List.perm_append_comm
  · intro x hx r hr
    rw [segk1, List.mem_append, List.mem_singleton] at hx
    have hr' : r ∈ seg src i mid ++ seg src j hi := by
      rw [List.mem_append] at hr ⊢
      rcases hr with hr | hr
      · left; rw [seg_cons src him]; exact List.mem_cons_of_mem _ hr
      · exact Or.inr hr
    rcases hx with hx | rfl
    · exact hbelow x hx r hr'
    · rw [List.mem_append] at hr
      rcases hr with hr | hr
      · exact sorted_after hL b1 him r hr
      · have hj : j < hi := by
          obtain ⟨m, _, m2, _⟩ := (mem_seg _ _ _ _).mp hr; omega
        have nlt : ¬ src[j]! < src[i]! := fun lt => skip ⟨hj, Or.inr lt⟩
        obtain ⟨m, m1, m2, rfl⟩ := (mem_seg _ _ _ _).mp hr
        by_cases em : m = j
        · subst em; exact nlt
        · exact sw.le_trans nlt (sorted_after hR (by omega) hj _ ((mem_seg _ _ _ _).mpr ⟨m, by omega, m2, rfl⟩))

end

theorem merge_spec {T : Type} [Inhabited T] [LT T] [DecidableLT T] (sw : StrictWeak T) (src dst : Array T)
    (lo mid hi : Nat) (h1 : lo ≤ mid) (h2 : mid ≤ hi) (hs : hi ≤ src.size) (hd : dst.size = src.size)
    (hL : Sorted (seg src lo mid)) (hR : Sorted (seg src mid hi)) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.inversion_merge_runs src dst (lo : Int) (mid : Int) (hi : Int)
    ⦃⇓ r c => ⌜r.1 = (cross (seg src lo mid) (seg src mid hi) : Int) ∧ r.2.size = dst.size ∧
      (∀ m, (m < lo ∨ hi ≤ m) → r.2[m]! = dst[m]!) ∧ Sorted (seg r.2 lo hi) ∧
      (seg r.2 lo hi).Perm (seg src lo hi) ∧ c = t0 + 1 + (hi - lo)⌝⦄ := by
  mvcgen [cp.inversion_merge_runs]
  case inv1 =>
    exact ⇓⟨xs, d, acc, i, j⟩ c => ⌜0 ≤ acc ∧ 0 ≤ i ∧ 0 ≤ j ∧
      MInv src dst lo mid hi (lo + xs.prefix.length) i.toNat j.toNat d acc.toNat ∧
      c = t0 + 1 + xs.prefix.length⌝
  case vc1.step.isTrue =>
    rename_i st0 hst i0 j0 pref cur suff hcur b _ _ _ _ _ _ sb hinv hcond _ _ _
    rcases b with ⟨d, acc, i, j⟩
    simp +zetaDelta only [Prod.fst, Prod.snd] at *
    obtain ⟨ha, hi0, hj0, hM, hc⟩ := hinv
    have e1 := range_cursor hcur
    have e2 := range_prefix_length hcur
    have hk : lo + pref.length < hi := by omega
    simp only [Bool.and_eq_true, Bool.or_eq_true, get_eq] at hcond
    obtain ⟨hjh, take⟩ := hcond
    have hjh' := of_decide_eq_true hjh
    have take' : i.toNat = mid ∨ src[j.toNat]! < src[i.toNat]! := by
      rcases take with e | e
      · left; have := of_decide_eq_true e; omega
      · right; exact of_decide_eq_true e
    have hm := minv_right sw hs hd hk hL hR hM (by omega) take'
    have hb := hM.bounds
    have hcn : cur.toNat = lo + pref.length := by omega
    refine ⟨by omega, hi0, by omega, ?_, by simp only [List.length_append, List.length_singleton]; omega⟩
    simp only [List.length_append, List.length_singleton]
    have ed : set d cur (get src j) = d.set! (lo + pref.length) src[j.toNat]! := by simp [set, get_eq, hcn]
    have ej : (j + 1).toNat = j.toNat + 1 := by omega
    have ea : (acc + (↑mid - i)).toNat = acc.toNat + (mid - i.toNat) := by omega
    rw [ed, ej, ea, ← Nat.add_assoc]
    exact hm
  case vc2.step.isFalse =>
    rename_i st0 hst i0 j0 pref cur suff hcur b _ _ _ _ _ _ sb hinv hcond _ _
    rcases b with ⟨d, acc, i, j⟩
    simp +zetaDelta only [Prod.fst, Prod.snd] at *
    obtain ⟨ha, hi0, hj0, hM, hc⟩ := hinv
    have e1 := range_cursor hcur
    have e2 := range_prefix_length hcur
    have hk : lo + pref.length < hi := by omega
    simp only [get_eq] at hcond
    have skip : ¬ (j.toNat < hi ∧ (i.toNat = mid ∨ src[j.toNat]! < src[i.toNat]!)) := by
      rintro ⟨a1, a2⟩
      apply hcond
      have d1 : decide (j < (hi : Int)) = true := decide_eq_true (by omega)
      rcases a2 with e | e
      · have d2 : decide (i = (mid : Int)) = true := decide_eq_true (by omega)
        simp [d1, d2]
      · have d3 : decide (src[j.toNat]! < src[i.toNat]!) = true := decide_eq_true e
        simp only [Bool.and_eq_true, Bool.or_eq_true]; exact ⟨d1, Or.inr d3⟩
    have hm := minv_left sw hs hd hk hL hR hM skip
    have hcn : cur.toNat = lo + pref.length := by omega
    refine ⟨ha, by omega, hj0, ?_, by simp only [List.length_append, List.length_singleton]; omega⟩
    simp only [List.length_append, List.length_singleton]
    have ed : set d cur (get src i) = d.set! (lo + pref.length) src[i.toNat]! := by simp [set, get_eq, hcn]
    have ei : (i + 1).toNat = i.toNat + 1 := by omega
    rw [ed, ei, ← Nat.add_assoc]
    exact hm
  case vc3.pre =>
    simp +zetaDelta only
    have := minv_start (T := T) src dst lo mid hi h1 h2
    refine ⟨le_refl _, by omega, by omega, ?_, by simp; omega⟩
    simpa using this
  case vc4.post.success =>
    rename_i st0 hst i0 j0 r _ _ _ sb hinv
    rcases r with ⟨d, acc, i, j⟩
    simp +zetaDelta only at hinv ⊢
    obtain ⟨ha, hi0, hj0, hM, hc⟩ := hinv
    have hl : (range (lo : Int) (hi : Int)).length = hi - lo := by rw [range_length]; omega
    rw [hl] at hM hc
    obtain ⟨⟨b1, b2, b3, b4⟩, hcount, hsize, hout, hsort, hperm, _, hacc⟩ := hM
    have ei : i.toNat = mid := by omega
    have ej : j.toNat = hi := by omega
    rw [ei, ej] at hperm
    rw [ej] at hacc
    rw [show lo + (hi - lo) = hi by omega] at hsort hperm hout
    refine ⟨by omega, hsize, fun m hm => hout m (by omega), hsort, ?_, by omega⟩
    rw [seg_append src h1 h2]; exact hperm
  all_goals simp

section
variable {T : Type} [Inhabited T] [LT T] [DecidableLT T]

/-- Every block `[b, b + w)` (clipped at `n`) with `b` a multiple of `w` is sorted. -/
def Blocks (x : Array T) (w n : Nat) : Prop := ∀ b, b % w = 0 → b < n → Sorted (seg x b (min (b + w) n))

theorem seg_full (x : Array T) : seg x 0 x.size = x.toList := by
  apply List.ext_getElem
  · simp [seg_length]
  · intro i h1 h2
    simp only [seg, List.getElem_map, List.getElem_range']
    simp at h2
    simp [getElem!_pos x i h2]

theorem blocks_one (sw : StrictWeak T) (x : Array T) (n : Nat) : Blocks x 1 n := by
  intro b _ hb
  rw [show min (b + 1) n = b + 1 by omega, seg_snoc x (Nat.le_refl b), seg_empty]
  simp [Sorted]

theorem sorted_of_blocks {x : Array T} {w n : Nat} (h : Blocks x w n) (hw : n ≤ w) : Sorted (seg x 0 n) := by
  by_cases hn : n = 0
  · subst hn; simp [seg_empty, Sorted]
  · have := h 0 (Nat.zero_mod w) (by omega)
    rwa [show min (0 + w) n = n by omega] at this

/-- One merge step of a level keeps the inversion count and makes the next `2w`-block sorted. -/
theorem level_step {a cur tmp tmp' : Array T} {w n lo : Nat} {acc : Nat}
    (hw : 0 < w) (hcs : cur.size = n) (hts : tmp.size = n) (hlo : lo < n) (hmod : lo % (2 * w) = 0)
    (hB : Blocks cur w n)
    (hT : ∀ b, b % (2 * w) = 0 → b < lo → Sorted (seg tmp b (min (b + 2 * w) n)))
    (hI : inv (seg a 0 n) = acc + inv (seg tmp 0 lo ++ seg cur lo n))
    (r1 : tmp'.size = tmp.size)
    (r2 : ∀ m, (m < lo ∨ min (lo + 2 * w) n ≤ m) → tmp'[m]! = tmp[m]!)
    (r3 : Sorted (seg tmp' lo (min (lo + 2 * w) n)))
    (r4 : (seg tmp' lo (min (lo + 2 * w) n)).Perm (seg cur lo (min (lo + 2 * w) n))) :
    let mid := min (lo + w) n
    let hi := min (lo + 2 * w) n
    (∀ b, b % (2 * w) = 0 → b < hi → Sorted (seg tmp' b (min (b + 2 * w) n))) ∧
    inv (seg a 0 n) = (acc + cross (seg cur lo mid) (seg cur mid hi)) + inv (seg tmp' 0 hi ++ seg cur hi n) := by
  intro mid hi
  have hL : Sorted (seg cur lo mid) := by
    have := hB lo (by rw [← Nat.mod_mod_of_dvd lo (Dvd.intro_left 2 rfl), hmod]; rfl) hlo
    exact this
  have hR : Sorted (seg cur mid hi) := by
    by_cases hm : lo + w < n
    · have e : mid = lo + w := by simp [mid]; omega
      have hmw : (lo + w) % w = 0 := by
        have : lo % w = 0 := by rw [← Nat.mod_mod_of_dvd lo (Dvd.intro_left 2 rfl), hmod]; rfl
        rw [Nat.add_mod_right]; exact this
      have := hB (lo + w) hmw hm
      rw [e, show min (lo + w + w) n = hi by simp [hi]; omega] at *
      exact this
    · have e1 : mid = n := by simp [mid]; omega
      have e2 : hi = n := by simp [hi]; omega
      rw [e1, e2, seg_empty]; simp [Sorted]
  have hmh : mid ≤ hi := by simp [mid, hi]; omega
  have hlm : lo ≤ mid := by simp [mid]; omega
  have hhn : hi ≤ n := by simp [hi]
  have hlh : lo < hi := by simp [hi]; omega
  have pre : seg tmp' 0 lo = seg tmp 0 lo := seg_congr (fun m _ hm => r2 m (Or.inl hm))
  constructor
  · intro b hb hbh
    by_cases hbl : b < lo
    · have hb2 : b + 2 * w ≤ lo := by
        have : b / (2 * w) < lo / (2 * w) := by
          apply Nat.div_lt_div_of_lt_of_dvd (Nat.dvd_of_mod_eq_zero hmod) hbl
        have e1 := Nat.div_add_mod b (2 * w)
        have e2 := Nat.div_add_mod lo (2 * w)
        rw [hb] at e1; rw [hmod] at e2
        have : (b / (2 * w) + 1) * (2 * w) ≤ lo / (2 * w) * (2 * w) := Nat.mul_le_mul_right _ this
        rw [Nat.add_mul, Nat.one_mul] at this
        rw [Nat.mul_comm] at e1 e2
        omega
      rw [seg_congr (fun m _ hm => r2 m (Or.inl (by omega)))]
      exact hT b hb hbl
    · have hbe : b = lo := by
        have e1 := Nat.div_add_mod b (2 * w)
        have e2 := Nat.div_add_mod lo (2 * w)
        rw [hb, Nat.mul_comm] at e1; rw [hmod, Nat.mul_comm] at e2
        have hhi : hi ≤ lo + 2 * w := by simp [hi]
        have : b / (2 * w) = lo / (2 * w) := by
          apply Nat.le_antisymm
          · apply Classical.byContradiction; intro hc
            have : (lo / (2 * w) + 1) * (2 * w) ≤ b / (2 * w) * (2 * w) := Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, Nat.one_mul] at this
            omega
          · apply Classical.byContradiction; intro hc
            have : (b / (2 * w) + 1) * (2 * w) ≤ lo / (2 * w) * (2 * w) := Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, Nat.one_mul] at this
            omega
        rw [this] at e1; omega
      subst hbe
      exact r3
  · have split : seg cur lo n = seg cur lo mid ++ seg cur mid hi ++ seg cur hi n := by
      rw [seg_append cur hlm (Nat.le_trans hmh hhn), seg_append cur hmh hhn, List.append_assoc]
    have newp : seg tmp' 0 hi = seg tmp 0 lo ++ seg tmp' lo hi := by
      rw [seg_append tmp' (Nat.zero_le lo) (Nat.le_of_lt hlh), pre]
    have perm' : (seg tmp' lo hi).Perm (seg cur lo mid ++ seg cur mid hi) := by
      rw [← seg_append cur hlm hmh]; exact r4
    have := inv_replace (seg tmp 0 lo) (seg cur lo mid) (seg cur mid hi) (seg tmp' lo hi) (seg cur hi n)
      hL hR r3 perm'
    rw [hI, split, newp]
    simp only [List.append_assoc] at this ⊢
    rw [this]
    omega

end

theorem time_step (c s L LO W n : Nat) (h1 : c = s + 1 + 1 + (min (LO + 2 * W) n - LO))
    (h2 : s ≤ L + 1 + 3 * LO) (h3 : LO < n) (h4 : 0 < W) : c ≤ L + 1 + 3 * min (LO + 2 * W) n := by omega

theorem measure_step (LO W n : Nat) (h3 : LO < n) (h4 : 0 < W) : n - (LO + 2 * W) < n - LO := by omega

theorem merge_spec_int {T : Type} [Inhabited T] [LT T] [DecidableLT T] (sw : StrictWeak T) (src dst : Array T)
    (lo mid hi : Int) (LO MID HI : Nat) (e1 : lo = LO) (e2 : mid = MID) (e3 : hi = HI)
    (h1 : LO ≤ MID) (h2 : MID ≤ HI) (hs : HI ≤ src.size) (hd : dst.size = src.size)
    (hL : Sorted (seg src LO MID)) (hR : Sorted (seg src MID HI)) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.inversion_merge_runs src dst lo mid hi
    ⦃⇓ r c => ⌜r.1 = (cross (seg src LO MID) (seg src MID HI) : Int) ∧ r.2.size = dst.size ∧
      (∀ m, (m < LO ∨ HI ≤ m) → r.2[m]! = dst[m]!) ∧ Sorted (seg r.2 LO HI) ∧
      (seg r.2 LO HI).Perm (seg src LO HI) ∧ c = t0 + 1 + (HI - LO)⌝⦄ := by
  subst e1 e2 e3
  exact merge_spec sw src dst LO MID HI h1 h2 hs hd hL hR t0

set_option maxHeartbeats 800000 in
theorem inversion_count_spec {T : Type} [Inhabited T] [LT T] [DecidableLT T] (sw : StrictWeak T) (a : Array T)
    (hn : a.size < 2 ^ 30) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.inversion_count a
    ⦃⇓ r c => ⌜r = (inv a.toList : Int) ∧
      c ≤ t0 + 2 + 2 * a.size + (Nat.log2 a.size + 1) * (4 * a.size + 3)⌝⦄ := by
  have hfull := seg_full a
  mvcgen [cp.inversion_count]
  case vc1.inv =>
    exact ⟨fun ⟨cur, tmp, acc, w⟩ t => ⌜1 ≤ w ∧ 0 ≤ acc ∧ cur.size = a.size ∧ tmp.size = a.size ∧
        Blocks cur w.toNat a.size ∧ inv (seg a 0 a.size) = acc.toNat + inv (seg cur 0 a.size) ∧
        ∃ l, w.toNat = 2 ^ l ∧ (l = 0 ∨ 2 ^ (l - 1) < a.size) ∧
          t ≤ t0 + 1 + 2 * a.size + l * (4 * a.size + 3)⌝,
      fun ⟨_, _, acc, _⟩ t => ⌜acc = (inv a.toList : Int) ∧
        t ≤ t0 + 2 + 2 * a.size + (Nat.log2 a.size + 1) * (4 * a.size + 3)⌝,
      fun ⟨_, _, _, w⟩ => a.size - w.toNat⟩
  case vc3.inv =>
    rename_i st0 hst n0 b _ _ _ _ _ _ L hcont hw
    exact ⟨fun ⟨tmp, acc, lo⟩ t => ⌜0 ≤ lo ∧ lo.toNat % (2 * b.2.2.2.toNat) = 0 ∧ 0 ≤ acc ∧ tmp.size = a.size ∧
        (∀ c, c % (2 * b.2.2.2.toNat) = 0 → c < min lo.toNat a.size →
          Sorted (seg tmp c (min (c + 2 * b.2.2.2.toNat) a.size))) ∧
        inv (seg a 0 a.size) = acc.toNat + inv (seg tmp 0 (min lo.toNat a.size) ++
          seg b.1 (min lo.toNat a.size) a.size) ∧
        t ≤ L + 1 + 3 * min lo.toNat a.size⌝,
      fun ⟨tmp, acc, _⟩ t => ⌜0 ≤ acc ∧ tmp.size = a.size ∧ Blocks tmp (2 * b.2.2.2.toNat) a.size ∧
        inv (seg a 0 a.size) = acc.toNat + inv (seg tmp 0 a.size) ∧ t ≤ L + 2 + 3 * a.size⌝,
      fun ⟨_, _, lo⟩ => a.size - lo.toNat⟩
  case vc8.pre =>
    rename_i st0 hst n0
    refine ⟨⟨le_refl _, le_refl _, rfl, rfl, by simpa using blocks_one sw a a.size, by simp, 0, by simp,
      Or.inl rfl, by omega⟩, ?_⟩
    simp only [fuel]; omega
  case vc2.step.isTrue =>
    rename_i st0 hst n0 b _ _ _ _ _ _ s hinv hg
    rcases b with ⟨cur, tmp, acc, w⟩
    simp +zetaDelta only [Prod.fst, Prod.snd, size] at *
    obtain ⟨hw1, ha, hcs, hts, hB, hI, l, hl, hl1, hc⟩ := hinv
    have hge : a.size ≤ w.toNat := by simp at hg; omega
    rw [inv_sorted (sorted_of_blocks hB hge), Nat.add_zero, hfull] at hI
    refine ⟨by omega, ?_⟩
    have hlog : l ≤ Nat.log2 a.size + 1 := by
      rcases hl1 with e | lt
      · omega
      · have h2 := Nat.lt_log2_self (n := a.size)
        have : 2 ^ (l - 1) < 2 ^ (Nat.log2 a.size + 1) := Nat.lt_trans lt h2
        have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp this
        omega
    have := Nat.mul_le_mul_right (4 * a.size + 3) hlog
    omega
  case vc9.post.success =>
    rename_i st0 hst n0 r _ _ _ s hdone
    rcases r with ⟨cur, tmp, acc, w⟩
    simp +zetaDelta only [Prod.fst, Prod.snd] at *
    exact hdone
  case vc6.step.isFalse.pre =>
    rename_i st0 hst n0 b _ _ _ _ _ _ s hinv hg
    rcases b with ⟨cur, tmp, acc, w⟩
    simp +zetaDelta only [Prod.fst, Prod.snd, size] at *
    obtain ⟨hw1, ha, hcs, hts, hB, hI, l, hl, hl1, hc⟩ := hinv
    refine ⟨⟨le_refl _, by simp, ha, hts, fun c _ hc => absurd hc (by simp), ?_, by simp⟩, ?_⟩
    · simpa [seg_empty] using hI
    · simp only [fuel]; omega
  case vc4.step.isTrue =>
    rename_i st0 hst n0 b0 _ _ _ _ _ _ L hout hw b _ _ _ _ s hinv hg
    rcases b0 with ⟨cur, tmp0, acc0, w⟩
    rcases b with ⟨tmp, acc, lo⟩
    simp +zetaDelta only [Prod.fst, Prod.snd, size] at *
    obtain ⟨hlo0, hmod, ha, hts, hT, hI, hc⟩ := hinv
    have hge : a.size ≤ lo.toNat := by simp at hg; omega
    have em : min lo.toNat a.size = a.size := by omega
    rw [em] at hI hT hc
    rw [seg_empty, List.append_nil] at hI
    refine ⟨ha, hts, fun c hc1 hc2 => hT c hc1 hc2, hI, by omega⟩
  case vc5.step.isFalse =>
    rename_i st0 hst n0 b0 _ _ _ _ _ _ L hout hw b _ _ _ _ s hinv hg mid hi
    rcases b0 with ⟨cur, tmp0, acc0, w⟩
    rcases b with ⟨tmp, acc, lo⟩
    simp +zetaDelta only [Prod.fst, Prod.snd, size] at hout hinv hg
    obtain ⟨hw1, ha0, hcs, hts0, hB, hI0, l, hl, hl1, hc0⟩ := hout
    obtain ⟨hlo0, hmod, ha, hts, hT, hI, hc⟩ := hinv
    have hlt : lo.toNat < a.size := by simp at hg; omega
    have hW : 0 < w.toNat := by omega
    rw [show min lo.toNat a.size = lo.toNat by omega] at hT hI hc
    have hL : Sorted (seg cur lo.toNat (min (lo.toNat + w.toNat) a.size)) := by
      have := hB lo.toNat (by rw [← Nat.mod_mod_of_dvd lo.toNat (Dvd.intro_left 2 rfl), hmod]; rfl) hlt
      exact this
    have hR : Sorted (seg cur (min (lo.toNat + w.toNat) a.size) (min (lo.toNat + 2 * w.toNat) a.size)) := by
      by_cases hm : lo.toNat + w.toNat < a.size
      · have hmw : (lo.toNat + w.toNat) % w.toNat = 0 := by
          have : lo.toNat % w.toNat = 0 := by
            rw [← Nat.mod_mod_of_dvd lo.toNat (Dvd.intro_left 2 rfl), hmod]; rfl
          rw [Nat.add_mod_right]; exact this
        have := hB (lo.toNat + w.toNat) hmw hm
        rw [show min (lo.toNat + w.toNat) a.size = lo.toNat + w.toNat by omega,
          show min (lo.toNat + 2 * w.toNat) a.size = min (lo.toNat + w.toNat + w.toNat) a.size by omega]
        exact this
      · rw [show min (lo.toNat + w.toNat) a.size = a.size by omega,
          show min (lo.toNat + 2 * w.toNat) a.size = a.size by omega, seg_empty]
        simp [Sorted]
    have e2 : mid = ((min (lo.toNat + w.toNat) a.size : Nat) : Int) := by
      simp +zetaDelta only [mid, size, decide_eq_true_eq]; split <;> omega
    have e3 : hi = ((min (lo.toNat + 2 * w.toNat) a.size : Nat) : Int) := by
      simp +zetaDelta only [hi, size, decide_eq_true_eq]; split <;> omega
    refine (Triple.iff.mp (wp_of_triple (fun t => merge_spec_int sw cur tmp lo mid hi lo.toNat
      (min (lo.toNat + w.toNat) a.size) (min (lo.toNat + 2 * w.toNat) a.size) (by omega)
      e2 e3 (by omega) (by omega) (by omega) (by omega) hL hR t))) (s + 1) ?_
    intro r c hr
    obtain ⟨r1, r2, r3, r4, r5, r6⟩ := hr
    obtain ⟨n1, n2⟩ := level_step (a := a) hW hcs hts hlt hmod hB hT hI r2 r3 r4 r5
    simp only [WP.pure]
    simp +zetaDelta only [Prod.fst, Prod.snd, size]
    have hcr : 0 ≤ r.1 := by rw [r1]; omega
    have e4 : (lo + 2 * w).toNat = lo.toNat + 2 * w.toNat := by omega
    have e5 : (acc + r.1).toNat = acc.toNat + cross (seg cur lo.toNat (min (lo.toNat + w.toNat) a.size))
        (seg cur (min (lo.toNat + w.toNat) a.size) (min (lo.toNat + 2 * w.toNat) a.size)) := by
      rw [r1]; exact Int.toNat_add_nat ha _
    simp only [e4, e5]
    exact ⟨⟨by omega, by rw [Nat.add_mod_right]; exact hmod, by omega, by rw [r2, hts], n1, n2,
      time_step _ _ _ _ _ _ r6 hc hlt hW⟩, measure_step _ _ _ hlt hW⟩
  case vc7.step.isFalse.post.success =>
    rename_i st0 hst n0 b _ _ _ _ _ _ L hout hw r _ _ _ s hdone w'
    rcases b with ⟨cur, tmp0, acc0, w⟩
    rcases r with ⟨tmp, acc, lo⟩
    simp +zetaDelta only [Prod.fst, Prod.snd, size] at *
    obtain ⟨hw1, ha0, hcs, hts0, hB, hI0, l, hl, hl1, hc0⟩ := hout
    obtain ⟨ha, hts, hT, hI, hc⟩ := hdone
    have hlt : w.toNat < a.size := by simp at hw; omega
    have e2 : (w * 2).toNat = 2 * w.toNat := by omega
    refine ⟨⟨by omega, ha, hts, hts, by rw [e2]; exact hT, hI, l + 1, by rw [e2, hl, Nat.pow_succ]; omega,
      Or.inr (by simp; omega), ?_⟩, ?_⟩
    · rw [hts, Nat.add_mul]; omega
    · simp only [e2]; exact Nat.sub_lt_sub_left hlt (by omega)
  all_goals simp


namespace Spec

alias inversion_count := inversion_count_spec
alias merge_runs := merge_spec

end Spec

end Proofs.Cpp.InversionCount
