import Proofs.Cpp.Gen.ClosestPair
import Proofs.Math.ClosestPairMath
import Proofs.Cpp.MinimumArborescence
import Proofs.Cpp.Kruskal

/-! # `closest_pair` (library/geometry/closest_pair.hpp)

For integer coordinates. `HS` is the state of one pass over the points, and `closest_pair_spec`: the result is the
closest pair (`IsClosest`), in `O(n log n)` steps. -/

open Std.Do Proofs.Cpp Proofs.Cpp.Gen Proofs.Math.ClosestPair
open Proofs.Cpp.MinimumArborescence (rget rset rrep size_nat)
open Proofs.Cpp.EulerianTrail (range_at)

namespace Proofs.Cpp.ClosestPair

/-- The elements of an array, and of an array of indices. -/
def fn (a : Array Int) : Nat → Int := fun i => a[i]!
def ix (a : Array Int) (i : Nat) : Nat := (a[i]!).toNat

/-- `o` are the indices of `v` in the order of the values. -/
structure Ord (n : Nat) (v o : Array Int) : Prop where
  sz : o.size = n
  nn : ∀ j < n, 0 ≤ o[j]!
  lt : ∀ j < n, ix o j < n
  inj : ∀ i < n, ∀ j < n, ix o i = ix o j → i = j
  surj : ∀ i < n, ∃ j < n, ix o j = i
  srt : ∀ i j, i ≤ j → j < n → fn v (ix o i) ≤ fn v (ix o j)

theorem keys_sort {n : Nat} {v o : Array Int} {ks : Array (Int × Int)}
    (h : ks.toList = (List.range n).map fun (i : Nat) => (v[i]!, (i : Int))) (hos : o.size = n)
    (ho : ∀ j < n, o[j]! = (sortLex ks)[j]!.2) : Ord n v o := by
  have hp : (sortLex ks).toList.Perm ks.toList := by
    simp only [sortLex, List.toList_toArray]; exact List.mergeSort_perm _ _
  have hs : (sortLex ks).size = n := by
    have := hp.length_eq
    rw [h] at this
    simpa using this
  have hm : ∀ q, q ∈ (sortLex ks).toList ↔ ∃ e : Nat, e < n ∧ q = (v[e]!, (e : Int)) := fun q => by
    rw [hp.mem_iff, h, List.mem_map]
    constructor
    · rintro ⟨e, he, rfl⟩; exact ⟨e, List.mem_range.mp he, rfl⟩
    · rintro ⟨e, he, rfl⟩; exact ⟨e, List.mem_range.mpr he, rfl⟩
  have hcode : ∀ j < n, ∃ e : Nat, e < n ∧ (sortLex ks)[j]! = (v[e]!, (e : Int)) := fun j hj => by
    refine (hm _).mp ?_
    rw [getElem!_pos _ j (by omega)]; simp
  have hix : ∀ j < n, ix o j < n ∧ o[j]! = (ix o j : Int) ∧ (sortLex ks)[j]! = (v[ix o j]!, (ix o j : Int)) := fun j hj => by
    obtain ⟨e, he, hq⟩ := hcode j hj
    have h1 : o[j]! = (e : Int) := by rw [ho j hj, hq]
    have h2 : ix o j = e := by unfold ix; rw [h1]; rfl
    rw [h2]; exact ⟨he, h1, hq⟩
  have hnd : ((sortLex ks).toList.map Prod.snd).Nodup := by
    rw [(hp.map Prod.snd).nodup_iff, h, List.map_map]
    exact List.Nodup.map (fun a b hab => by simpa using hab) List.nodup_range
  refine ⟨hos, fun j hj => by have := (hix j hj).2.1; omega, fun j hj => (hix j hj).1, fun i hi j hj hij => ?_, fun e he => ?_, fun i j hij hj => ?_⟩
  · have h1 := (hix i hi).2.2
    have h2 := (hix j hj).2.2
    rw [hij] at h1
    have h3 : (sortLex ks)[i]!.2 = (sortLex ks)[j]!.2 := by rw [h1, h2]
    rw [getElem!_pos _ i (by omega), getElem!_pos _ j (by omega)] at h3
    exact (hnd.getElem_inj_iff (hi := by simp; omega) (hj := by simp; omega)).mp (by simpa using h3)
  · obtain ⟨j, hj, hq⟩ := List.mem_iff_getElem.mp ((hm (v[e]!, (e : Int))).mpr ⟨e, he, rfl⟩)
    simp only [Array.length_toList, Array.getElem_toList] at hj hq
    refine ⟨j, by omega, ?_⟩
    have h1 := (hix j (by omega)).2.2
    rw [getElem!_pos _ j hj, hq] at h1
    have := congrArg Prod.snd h1
    simp only [Int.natCast_inj] at this
    exact this.symm
  · rcases Nat.lt_or_ge i j with c | c
    · have := List.pairwise_iff_getElem.mp (Proofs.Cpp.Kruskal.sorted_firsts ks) i j (by simp; omega) (by simp; omega) c
      simp only [Array.getElem_toList] at this
      have h1 := (hix i (by omega)).2.2
      have h2 := (hix j hj).2.2
      rw [getElem!_pos _ i (by omega)] at h1
      rw [getElem!_pos _ j (by omega)] at h2
      rw [h1, h2] at this
      exact this
    · have : i = j := by omega
      rw [this]

theorem value_order_spec (v : Array Int) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.value_order v
    ⦃⇓ r c => ⌜Ord v.size v r ∧ c ≤ t0 + 1 + 5 * v.size + sortCost v.size⌝⦄ := by
  mvcgen [cp.value_order]
  case inv1 =>
    exact ⇓⟨xs, ks⟩ c => ⌜ks.toList = (List.range xs.prefix.length).map (fun (i : Nat) => (v[i]!, (i : Int))) ∧ c ≤ t0 + 1 + 2 * xs.prefix.length⌝
  case inv2 =>
    rename_i s0 h0 n ks0 r s1 h1 ks o0
    exact ⇓⟨xs, o⟩ c => ⌜o.size = v.size ∧ (∀ j < xs.prefix.length, o[j]! = ks[j]!.2) ∧ c ≤ t0 + 1 + 3 * v.size + sortCost v.size + xs.prefix.length⌝
  case vc1.step =>
    rename_i s0 h0 n ks0 pref cur suff hr ks s hI ks'
    obtain ⟨h1, h2⟩ := hI
    obtain ⟨rfl, hlt⟩ := range_at hr
    dsimp only at h1 h2
    refine ⟨?_, by simp only [List.length_append, List.length_singleton]; omega⟩
    simp only [List.length_append, List.length_singleton]
    show (ks.push (get v (pref.length : Int), (pref.length : Int))).toList = _
    rw [List.range_succ, List.map_append, ← h1, rget]; simp
  case vc2.pre =>
    rename_i s0 h0 n ks0
    exact ⟨by simp [ks0], by simp; omega⟩
  case vc3.step =>
    rename_i s0 h0 n ks0 r s1 h1 ks o0 pref cur suff hr o s hI o'
    obtain ⟨h2, h3, h4⟩ := hI
    obtain ⟨rfl, hlt⟩ := range_at hr
    have hlt : pref.length < (size v).toNat := hlt
    rw [size_nat (a := v) rfl] at hlt
    dsimp only at h2 h3 h4
    refine ⟨?_, fun j hj => ?_, by simp only [List.length_append, List.length_singleton]; omega⟩
    · show (set o _ _).size = _
      simp [h2]
    · simp only [List.length_append, List.length_singleton] at hj
      show (set o (pref.length : Int) (get ks (pref.length : Int)).2)[j]! = _
      rw [rset (by omega)]
      split
      · rename_i c; rw [c]; rfl
      · exact h3 j (by omega)
  case vc4.post.success.pre =>
    rename_i s0 h0 n ks0 r s1 h1 ks o0
    obtain ⟨h1, h2⟩ := h1
    have hn : n = (v.size : Int) := rfl
    have hl : (range 0 n).length = v.size := by rw [range_length]; omega
    dsimp only at h1 h2
    rw [hl] at h1 h2
    have hrs : r.size = v.size := by have := congrArg List.length h1; simpa using this
    refine ⟨?_, fun j hj => absurd hj (by simp), ?_⟩
    · show (Cpp.replicate n 0).size = _
      rw [hn]; simp only [Cpp.replicate, Array.size_replicate, Int.toNat_natCast]
    · simp only [List.length_nil]; rw [hrs]; omega
  case vc5.post.success.post.success =>
    rename_i s0 h0 n ks0 r s1 h1 ks o0 o s hI
    obtain ⟨h1, h2⟩ := h1
    obtain ⟨h3, h4, h5⟩ := hI
    have hn : n = (v.size : Int) := rfl
    have hl : (range 0 n).length = v.size := by rw [range_length]; omega
    dsimp only at h1 h2 h3 h4 h5
    rw [hl] at h1 h4 h5
    exact ⟨keys_sort h1 h3 h4, by omega⟩
  all_goals simp

theorem squared_spec (x y : Array Int) (i j : Int) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.squared_distance x y i j
    ⦃⇓ r c => ⌜r = sq (fn x) (fn y) i.toNat j.toNat ∧ c = t0 + 1⌝⦄ := by
  mvcgen [cp.squared_distance]
  exact ⟨rfl, by omega⟩

theorem last_spec (x y strip : Array Int) (p best a b : Int) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.compare_last x y strip p best a b
    ⦃⇓ r c => ⌜r.1 ≤ best ∧ (∀ j < strip.size, strip.size ≤ j + 8 → r.1 ≤ sq (fn x) (fn y) p.toNat (ix strip j)) ∧
      (r = (best, a, b) ∨ ∃ j < strip.size, r = (sq (fn x) (fn y) p.toNat (ix strip j), strip[j]!, p)) ∧ c ≤ t0 + 17⌝⦄ := by
  have hk : max 0 (size strip - 8) = ((strip.size - 8 : Nat) : Int) := by rw [size_nat (a := strip) rfl]; omega
  mvcgen [cp.compare_last, squared_spec]
  case inv1 =>
    exact ⇓⟨xs, r⟩ c => ⌜r.1 ≤ best ∧ (∀ j < strip.size - 8 + xs.prefix.length, strip.size ≤ j + 8 → r.1 ≤ sq (fn x) (fn y) p.toNat (ix strip j)) ∧
      (r = (best, a, b) ∨ ∃ j < strip.size, r = (sq (fn x) (fn y) p.toNat (ix strip j), strip[j]!, p)) ∧ c ≤ t0 + 1 + 2 * xs.prefix.length⌝
  case vc1.step.post.success.isTrue =>
    rename_i s0 h0 k pref cur suff hr st be ps a' b' s hI r hlt a2 s2 hr2
    obtain ⟨h1, h2, h3, h4⟩ := hI
    have hcur := range_cursor hr
    have hcur : cur = ((strip.size - 8 + pref.length : Nat) : Int) := by rw [hcur]; show max 0 (size strip - 8) + _ = _; rw [hk]; push_cast; rfl
    have hlen : pref.length < (range (max 0 (k - 8)) k).length := by rw [hr]; simp
    have hk2 : k = (strip.size : Int) := rfl
    rw [range_length] at hlen
    have hlt : r < be := of_decide_eq_true hlt
    obtain ⟨hr3, hr4⟩ := hr2
    have hr3 : r = sq (fn x) (fn y) p.toNat (ix strip (strip.size - 8 + pref.length)) := by rw [hr3, hcur, rget]; rfl
    have ha2 : a2 = strip[strip.size - 8 + pref.length]! := by show get strip cur = _; rw [hcur, rget]
    dsimp only at h2 h4
    have h1 : be ≤ best := h1
    refine ⟨?_, fun j hj1 hj2 => ?_, Or.inr ⟨strip.size - 8 + pref.length, by omega, by rw [← hr3, ha2]⟩, by simp only [List.length_append, List.length_singleton]; omega⟩
    · show r ≤ best
      omega
    · simp only [List.length_append, List.length_singleton] at hj1
      show r ≤ _
      by_cases c : j = strip.size - 8 + pref.length
      · rw [c, hr3]
      · exact le_trans hlt.le (h2 j (by omega) hj2)
  case vc2.step.post.success.isFalse =>
    rename_i s0 h0 k pref cur suff hr st be ps a' b' s hI r hlt s2 hr2
    obtain ⟨h1, h2, h3, h4⟩ := hI
    have hcur := range_cursor hr
    have hcur : cur = ((strip.size - 8 + pref.length : Nat) : Int) := by rw [hcur]; show max 0 (size strip - 8) + _ = _; rw [hk]; push_cast; rfl
    have hlt : be ≤ r := not_lt.mp fun h => hlt (decide_eq_true h)
    obtain ⟨hr3, hr4⟩ := hr2
    have hr3 : r = sq (fn x) (fn y) p.toNat (ix strip (strip.size - 8 + pref.length)) := by rw [hr3, hcur, rget]; rfl
    dsimp only at h2 h4
    refine ⟨h1, fun j hj1 hj2 => ?_, h3, by simp only [List.length_append, List.length_singleton]; omega⟩
    simp only [List.length_append, List.length_singleton] at hj1
    by_cases c : j = strip.size - 8 + pref.length
    · rw [c, ← hr3]; exact hlt
    · exact h2 j (by omega) hj2
  case vc3.pre =>
    rename_i s0 h0 k
    refine ⟨le_refl _, fun j h1 h2 => ?_, Or.inl rfl, by simp only [List.length_nil]; omega⟩
    simp only [List.length_nil] at h1; omega
  case vc4.post.success =>
    rename_i s0 h0 k st be ps a' b' s hI
    obtain ⟨h1, h2, h3, h4⟩ := hI
    have hk2 : k = (strip.size : Int) := rfl
    have hl : (range (max 0 (k - 8)) k).length = strip.size - (strip.size - 8) := by rw [range_length]; omega
    dsimp only at h2 h4
    rw [hl] at h2 h4
    exact ⟨h1, fun j hj1 hj2 => h2 j (by omega) hj2, h3, by omega⟩
  all_goals simp

/-! ## The comparison of the halves -/

/-- The orders of the points. -/
structure PT (n : Nat) (x y bx rk bys : Array Int) : Prop where
  ox : Ord n x bx
  oy : Ord n y bys
  rn : ∀ p < n, 0 ≤ rk[p]!
  rl : ∀ p < n, ix rk p < n
  br : ∀ p < n, ix bx (ix rk p) = p

/-- The points in the same block of `w` are not nearer than `best`. -/
def Far (n : Nat) (x y rk : Array Int) (w : Nat) (best : Int) : Prop :=
  ∀ p < n, ∀ q < n, p ≠ q → ix rk p / w = ix rk q / w → best ≤ sq (fn x) (fn y) p q

/-- `best` is the squared distance of the points `a` and `b`. -/
def Is (n : Nat) (x y : Array Int) (best a b : Int) : Prop :=
  ∃ A B : Nat, a = (A : Int) ∧ b = (B : Int) ∧ A < n ∧ B < n ∧ A ≠ B ∧ best = sq (fn x) (fn y) A B

/-- The coordinate of the middle line of a block. -/
def xm (n : Nat) (x bx : Array Int) (w g : Nat) : Int := fn x (ix bx (min (g * (2 * w) + w) (n - 1)))

/-- The squared distance to the middle line. -/
def nd (n : Nat) (x bx rk : Array Int) (w p : Nat) : Int :=
  (fn x p - xm n x bx w (ix rk p / (2 * w))) * (fn x p - xm n x bx w (ix rk p / (2 * w)))

variable {n w : Nat} {x y bx rk bys : Array Int} {b0 best a b : Int}

theorem rank_mono (h : PT n x y bx rk bys) {p q : Nat} (hp : p < n) (hq : q < n) (hr : ix rk p ≤ ix rk q) : fn x p ≤ fn x q := by
  have := h.ox.srt _ _ hr (h.rl q hq)
  rwa [h.br p hp, h.br q hq] at this

/-- The points before the middle of the block are on the left of the line, and the others are on the right. -/
theorem sides (h : PT n x y bx rk bys) {p g : Nat} (hp : p < n) :
    (ix rk p < g * (2 * w) + w → fn x p ≤ xm n x bx w g) ∧ (g * (2 * w) + w ≤ ix rk p → xm n x bx w g ≤ fn x p) := by
  have hl := h.rl p hp
  constructor
  · intro hlt
    have := h.ox.srt (ix rk p) (min (g * (2 * w) + w) (n - 1)) (by omega) (by omega)
    rwa [h.br p hp] at this
  · intro hge
    have := h.ox.srt (min (g * (2 * w) + w) (n - 1)) (ix rk p) (by omega) (by omega)
    rwa [h.br p hp] at this

/-- The points on the same side of a block are in the same half. -/
theorem same_half (hw : 1 ≤ w) {r r' : Nat} (hg : r / (2 * w) = r' / (2 * w))
    (hs : r / (2 * w) * (2 * w) + w ≤ r ↔ r / (2 * w) * (2 * w) + w ≤ r') : r / w = r' / w := by
  have h1 := Nat.div_add_mod r (2 * w)
  have h2 := Nat.div_add_mod r' (2 * w)
  have m1 := Nat.mod_lt r (by omega : 0 < 2 * w)
  have m2 := Nat.mod_lt r' (by omega : 0 < 2 * w)
  rw [← hg] at h2
  rw [Nat.mul_comm] at h1 h2
  generalize r / (2 * w) = g at *
  have e0 : g * (2 * w) = (2 * g) * w := by ring
  have e1 : (2 * g + 1) * w = (2 * g) * w + w := by ring
  have e2 : (2 * g + 1 + 1) * w = (2 * g) * w + w + w := by ring
  by_cases c : g * (2 * w) + w ≤ r
  · have c' := hs.mp c
    rw [Nat.div_eq_of_lt_le (k := 2 * g + 1) (by omega) (by omega), Nat.div_eq_of_lt_le (k := 2 * g + 1) (by omega) (by omega)]
  · have c' : ¬ g * (2 * w) + w ≤ r' := fun h => c (hs.mpr h)
    rw [Nat.div_eq_of_lt_le (k := 2 * g) (by omega) (by omega), Nat.div_eq_of_lt_le (k := 2 * g) (by omega) (by omega)]

/-- The points of different halves are not nearer to the line than to each other. -/
theorem cross_near (h : PT n x y bx rk bys) (hw : 1 ≤ w) {p q : Nat} (hp : p < n) (hq : q < n)
    (hg : ix rk p / (2 * w) = ix rk q / (2 * w)) (hs : ix rk p / w ≠ ix rk q / w) :
    nd n x bx rk w p ≤ sq (fn x) (fn y) p q := by
  refine le_trans ?_ (sq_x _ _ _ _)
  unfold nd
  have sp := sides (w := w) (g := ix rk p / (2 * w)) h hp
  have sq' := sides (w := w) (g := ix rk p / (2 * w)) h hq
  have hne : ¬ (ix rk p / (2 * w) * (2 * w) + w ≤ ix rk p ↔ ix rk p / (2 * w) * (2 * w) + w ≤ ix rk q) := fun hc => hs (same_half hw hg hc)
  generalize xm n x bx w (ix rk p / (2 * w)) = m at *
  by_cases c : ix rk p / (2 * w) * (2 * w) + w ≤ ix rk p
  · have c' : ¬ ix rk p / (2 * w) * (2 * w) + w ≤ ix rk q := fun h => hne ⟨fun _ => h, fun _ => c⟩
    have h1 := sp.2 c
    have h2 := sq'.1 (by omega)
    nlinarith
  · have c' : ix rk p / (2 * w) * (2 * w) + w ≤ ix rk q := by
      by_contra h; exact hne ⟨fun h' => absurd h' c, fun h' => absurd h' h⟩
    have h1 := sp.1 (by omega)
    have h2 := sq'.2 c'
    nlinarith

/-- The state of `compare_halves` after `i` points. -/
structure HS (n : Nat) (x y bx rk bys : Array Int) (w : Nat) (b0 : Int) (i : Nat) (strips : Array (Array Int)) (best a b : Int) : Prop where
  sz : strips.size = n / (2 * w) + 1
  le : best ≤ b0
  is : Is n x y best a b
  el : ∀ g < strips.size, ∃ ps : Nat → Nat, (∀ j < strips[g]!.size, ps j < i ∧ ps j < n ∧ strips[g]![j]! = bys[ps j]! ∧
    ix rk (ix bys (ps j)) / (2 * w) = g ∧ nd n x bx rk w (ix bys (ps j)) < b0) ∧ ∀ j j', j < j' → j' < strips[g]!.size → ps j < ps j'
  mem : ∀ t < i, t < n → nd n x bx rk w (ix bys t) < best →
    ∃ j < strips[ix rk (ix bys t) / (2 * w)]!.size, ix strips[ix rk (ix bys t) / (2 * w)]! j = ix bys t
  far : ∀ t < i, ∀ t' < i, t < n → t' < n → t ≠ t' → ix rk (ix bys t) / (2 * w) = ix rk (ix bys t') / (2 * w) →
    best ≤ sq (fn x) (fn y) (ix bys t) (ix bys t')

variable {i : Nat} {strips : Array (Array Int)}

/-- The point `t` near to the new point `i` is one of the last 8 of the strip. -/
theorem in_last (h : PT n x y bx rk bys) (hw : 1 ≤ w) (hF : Far n x y rk w b0) (hS : HS n x y bx rk bys w b0 i strips best a b)
    (hi : i < n) {t : Nat} (ht : t < i) (hg : ix rk (ix bys i) / (2 * w) = ix rk (ix bys t) / (2 * w))
    (hd : sq (fn x) (fn y) (ix bys i) (ix bys t) < best) :
    nd n x bx rk w (ix bys i) < best ∧ ∃ j < strips[ix rk (ix bys i) / (2 * w)]!.size,
      strips[ix rk (ix bys i) / (2 * w)]!.size ≤ j + 8 ∧ ix strips[ix rk (ix bys i) / (2 * w)]! j = ix bys t := by
  have hP := h.oy.lt i hi
  have hQ := h.oy.lt t (by omega)
  have hne : ix bys i ≠ ix bys t := fun e => by have := h.oy.inj i hi t (by omega) e; omega
  have hle := hS.le
  have hcr : ix rk (ix bys i) / w ≠ ix rk (ix bys t) / w := fun e => by
    have := hF _ hP _ hQ hne e; omega
  have c1 := cross_near h hw hP hQ hg hcr
  have c2 := cross_near h hw hQ hP hg.symm (Ne.symm hcr)
  rw [sq_comm] at c2
  refine ⟨by omega, ?_⟩
  obtain ⟨j, hj, hjq⟩ := hS.mem t ht (by omega) (by omega)
  rw [← hg] at hj hjq
  refine ⟨j, hj, ?_, hjq⟩
  by_contra hcon
  have hgs : ix rk (ix bys i) / (2 * w) < strips.size := by
    rw [hS.sz]; exact Nat.lt_succ_of_le (Nat.div_le_div_right (h.rl _ hP).le)
  obtain ⟨ps, e1, e2⟩ := hS.el _ hgs
  generalize hG : ix rk (ix bys i) / (2 * w) = G at *
  have hpt : ps j = t := by
    obtain ⟨o1, o2, o3, -⟩ := e1 j hj
    refine h.oy.inj _ o2 _ (by omega) ?_
    rw [← hjq]; unfold ix; rw [o3]
  refine packing (fn x) (fn y) (fun q => G * (2 * w) + w ≤ ix rk q) (xm n x bx w G) (fn y (ix bys t)) b0
    (fun k => ix bys (ps (j + k.val))) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro k k' hkk
    have hk := k.isLt
    have hk' := k'.isLt
    have := h.oy.inj _ (e1 (j + k.val) (by omega)).2.1 _ (e1 (j + k'.val) (by omega)).2.1 hkk
    rcases Nat.lt_trichotomy k.val k'.val with c | c | c
    · have := e2 (j + k.val) (j + k'.val) (by omega) (by omega); omega
    · exact Fin.ext c
    · have := e2 (j + k'.val) (j + k.val) (by omega) (by omega); omega
  · intro k
    have hk := k.isLt
    obtain ⟨-, -, -, o4, o5⟩ := e1 (j + k.val) (by omega)
    unfold nd at o5
    rwa [o4] at o5
  · intro k hk0
    have hk := k.isLt
    exact (sides h (h.oy.lt _ (e1 (j + k.val) (by omega)).2.1)).1 (by simpa using hk0)
  · intro k hk0
    have hk := k.isLt
    exact (sides h (h.oy.lt _ (e1 (j + k.val) (by omega)).2.1)).2 hk0
  · intro k
    have hk := k.isLt
    refine h.oy.srt _ _ ?_ (e1 (j + k.val) (by omega)).2.1
    rcases Nat.eq_zero_or_pos k.val with c | c
    · rw [c, Nat.add_zero, hpt]
    · have := e2 j (j + k.val) (by omega) (by omega); omega
  · intro k
    have hk := k.isLt
    have u1 := h.oy.srt t (ps (j + k.val)) (by
      rcases Nat.eq_zero_or_pos k.val with c | c
      · rw [c, Nat.add_zero, hpt]
      · have := e2 j (j + k.val) (by omega) (by omega); omega) (e1 (j + k.val) (by omega)).2.1
    have u2 := h.oy.srt (ps (j + k.val)) i (by have := (e1 (j + k.val) (by omega)).1; omega) hi
    have u3 := sq_y (fn x) (fn y) (ix bys i) (ix bys t)
    nlinarith
  · intro k k' hkk hs
    have hk := k.isLt
    have hk' := k'.isLt
    have g1 := (e1 (j + k.val) (by omega)).2.2.2.1
    have g2 := (e1 (j + k'.val) (by omega)).2.2.2.1
    refine hF _ (h.oy.lt _ (e1 (j + k.val) (by omega)).2.1) _ (h.oy.lt _ (e1 (j + k'.val) (by omega)).2.1) hkk ?_
    exact same_half hw (g1.trans g2.symm) (by rw [g1]; exact hs)

/-- The new point has been compared. -/
theorem hs_skip (h : PT n x y bx rk bys) (hw : 1 ≤ w) (hF : Far n x y rk w b0) (hS : HS n x y bx rk bys w b0 i strips best a b)
    (hi : i < n) (hN : ¬ nd n x bx rk w (ix bys i) < best) : HS n x y bx rk bys w b0 (i + 1) strips best a b := by
  refine ⟨hS.sz, hS.le, hS.is, fun g hg => ?_, fun t ht htn hnd => ?_, fun t ht t' ht' htn htn' hne hg => ?_⟩
  · obtain ⟨ps, e1, e2⟩ := hS.el g hg
    exact ⟨ps, fun j hj => by obtain ⟨o1, o⟩ := e1 j hj; exact ⟨by omega, o⟩, e2⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp ht with c | c
    · exact hS.mem t c htn hnd
    · rw [c] at hnd; exact absurd hnd hN
  · rcases Nat.lt_succ_iff_lt_or_eq.mp ht with c | c <;> rcases Nat.lt_succ_iff_lt_or_eq.mp ht' with c' | c'
    · exact hS.far t c t' c' htn htn' hne hg
    · by_contra hcon
      rw [c', sq_comm] at hcon
      rw [c'] at hg
      exact hN (in_last h hw hF hS hi c hg.symm (by omega)).1
    · by_contra hcon
      rw [c] at hcon hg
      exact hN (in_last h hw hF hS hi c' hg (by omega)).1
    · omega

theorem hs_near (h : PT n x y bx rk bys) (hw : 1 ≤ w) (hF : Far n x y rk w b0) (hS : HS n x y bx rk bys w b0 i strips best a b)
    (hi : i < n) (hN : nd n x bx rk w (ix bys i) < best) {best' a' b' : Int} (hle : best' ≤ best) (his : Is n x y best' a' b')
    (hlast : ∀ j < strips[ix rk (ix bys i) / (2 * w)]!.size, strips[ix rk (ix bys i) / (2 * w)]!.size ≤ j + 8 →
      best' ≤ sq (fn x) (fn y) (ix bys i) (ix strips[ix rk (ix bys i) / (2 * w)]! j)) :
    HS n x y bx rk bys w b0 (i + 1) (set strips ((ix rk (ix bys i) / (2 * w) : Nat) : Int)
      (strips[ix rk (ix bys i) / (2 * w)]!.push bys[i]!)) best' a' b' := by
  have hP := h.oy.lt i hi
  have hgs : ix rk (ix bys i) / (2 * w) < strips.size := by
    rw [hS.sz]; exact Nat.lt_succ_of_le (Nat.div_le_div_right (h.rl _ hP).le)
  have key : ∀ t < i, ix rk (ix bys i) / (2 * w) = ix rk (ix bys t) / (2 * w) → best' ≤ sq (fn x) (fn y) (ix bys i) (ix bys t) := by
    intro t ht hg
    by_contra hcon
    obtain ⟨-, j, hj, hj8, hjq⟩ := in_last h hw hF hS hi ht hg (by omega)
    have := hlast j hj hj8
    rw [hjq] at this
    omega
  generalize hG : ix rk (ix bys i) / (2 * w) = G at *
  have hget : ∀ g, (set strips (G : Int) (strips[G]!.push bys[i]!))[g]! = if g = G then strips[G]!.push bys[i]! else strips[g]! := by
    intro g
    rw [getElemBang_set _ _ _ _ (by rwa [Int.toNat_natCast]), Int.toNat_natCast]
  have hpush : ∀ j, (strips[G]!.push bys[i]!)[j]! = if j = strips[G]!.size then bys[i]! else strips[G]![j]! := by
    intro j
    by_cases c : j = strips[G]!.size
    · rw [ite_eq_left c, c]; simp
    · rw [ite_eq_right c]
      by_cases c2 : j < strips[G]!.size
      · rw [getElem!_pos _ j (by simp; omega), getElem!_pos _ j c2, Array.getElem_push_lt]
      · rw [getElem!_neg _ j (by simp; omega), getElem!_neg _ j c2]
  refine ⟨by simp [hS.sz], le_trans hle hS.le, his, fun g hg => ?_, fun t ht htn hnd => ?_, fun t ht t' ht' htn htn' hne hg => ?_⟩
  · have hg : g < strips.size := by simpa using hg
    obtain ⟨ps, e1, e2⟩ := hS.el g hg
    rw [hget]
    split
    · rename_i c
      subst c
      refine ⟨fun j => if j = strips[g]!.size then i else ps j, fun j hj => ?_, fun j j' hjj hj' => ?_⟩
      · rw [hpush]
        simp only [Array.size_push] at hj
        by_cases c : j = strips[g]!.size
        · simp only [ite_eq_left c]
          exact ⟨by omega, hi, trivial, hG, lt_of_lt_of_le hN hS.le⟩
        · simp only [ite_eq_right c]
          obtain ⟨o1, o⟩ := e1 j (by omega)
          exact ⟨by omega, o⟩
      · simp only [Array.size_push] at hj'
        dsimp only
        rw [ite_eq_right (by omega : ¬ j = strips[g]!.size)]
        split
        · exact (e1 j (by omega)).1
        · exact e2 j j' hjj (by omega)
    · exact ⟨ps, fun j hj => by obtain ⟨o1, o⟩ := e1 j hj; exact ⟨by omega, o⟩, e2⟩
  · rw [hget]
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht with c | c
    · obtain ⟨j, hj, hjq⟩ := hS.mem t c htn (by omega)
      split
      · rename_i e
        rw [e] at hj hjq
        refine ⟨j, by simp; omega, ?_⟩
        unfold ix
        rw [hpush, ite_eq_right (by omega)]
        exact hjq
      · exact ⟨j, hj, hjq⟩
    · rw [c, ite_eq_left hG]
      refine ⟨strips[G]!.size, by simp, ?_⟩
      unfold ix
      rw [hpush, ite_eq_left rfl]
  · rcases Nat.lt_succ_iff_lt_or_eq.mp ht with c | c <;> rcases Nat.lt_succ_iff_lt_or_eq.mp ht' with c' | c'
    · exact le_trans hle (hS.far t c t' c' htn htn' hne hg)
    · rw [c', sq_comm]
      rw [c', hG] at hg
      exact key t c hg.symm
    · rw [c]
      rw [c, hG] at hg
      exact key t' c' hg
    · omega

theorem group_eq (h : PT n x y bx rk bys) (hi : i < n) (w : Nat) :
    Cpp.div (get rk (get bys (i : Int))) (2 * (w : Int)) = ((ix rk (ix bys i) / (2 * w) : Nat) : Int) ∧
      (get bys (i : Int)).toNat = ix bys i ∧ 0 ≤ get bys (i : Int) := by
  have hP := h.oy.lt i hi
  have h1 := h.oy.nn i hi
  have h2 := h.rn _ hP
  refine ⟨?_, rfl, h1⟩
  have e1 : get rk (get bys (i : Int)) = (ix rk (ix bys i) : Int) := by
    show rk[ix bys i]! = _
    unfold ix at h2 ⊢; omega
  rw [e1]; rfl

theorem dx_eq (hn : x.size = n) (hi : i < n) (w : Nat) :
    (get x (get bys (i : Int)) - get x (get bx (min (((ix rk (ix bys i) / (2 * w) : Nat) : Int) * (2 * (w : Int)) + (w : Int)) (size x - 1)))) *
      (get x (get bys (i : Int)) - get x (get bx (min (((ix rk (ix bys i) / (2 * w) : Nat) : Int) * (2 * (w : Int)) + (w : Int)) (size x - 1)))) =
    nd n x bx rk w (ix bys i) := by
  have e : min (((ix rk (ix bys i) / (2 * w) : Nat) : Int) * (2 * (w : Int)) + (w : Int)) (size x - 1) =
      ((min (ix rk (ix bys i) / (2 * w) * (2 * w) + w) (n - 1) : Nat) : Int) := by
    rw [size_nat hn]; push_cast
    rw [Nat.cast_sub (by omega)]; rfl
  rw [e]; rfl

theorem halves_spec (h : PT n x y bx rk bys) (hn : x.size = n) (w best a b : Int) (hw : 1 ≤ w)
    (hF : Far n x y rk w.toNat best) (hIs : Is n x y best a b) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.compare_halves x y bx rk bys w best a b
    ⦃⇓ r c => ⌜Far n x y rk (2 * w.toNat) r.1 ∧ Is n x y r.1 r.2.1 r.2.2 ∧ c ≤ t0 + 2 + 20 * n⌝⦄ := by
  obtain ⟨w, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ w)
  simp only [Int.toNat_natCast] at hF ⊢
  have hw : 1 ≤ w := by omega
  have hz : size x = (n : Int) := size_nat hn
  mvcgen [cp.compare_halves, last_spec]
  case inv1 =>
    rename_i s0 h0 nn t1 st0
    exact ⇓⟨xs, be, a', b', st⟩ c => ⌜HS n x y bx rk bys w best xs.prefix.length st be a' b' ∧ c ≤ s0 + 1 + t1.toNat + 19 * xs.prefix.length⌝
  case vc1.step.isTrue.post.success =>
    rename_i hw' s0 h0 nn t1 st0 pref cur suff hr st be ps a1 ps2 b1 sp s hI p g dx hlt r be2 a2 b2 s2 hr2 sp2
    obtain ⟨hS, hc⟩ := hI
    obtain ⟨rfl, hlen⟩ := range_at hr
    have hlen : pref.length < (size x).toNat := hlen
    rw [hz, Int.toNat_natCast] at hlen
    dsimp only at hS hc
    obtain ⟨q1, q2, q3⟩ := group_eq h hlen w
    have hdx : dx * dx = nd n x bx rk w (ix bys pref.length) := by
      have := dx_eq (bx := bx) (rk := rk) (bys := bys) hn hlen w
      rw [← q1] at this
      exact this
    have hgq : g = ((ix rk (ix bys pref.length) / (2 * w) : Nat) : Int) := q1
    have hlt : dx * dx < be := of_decide_eq_true hlt
    obtain ⟨r1, r2, r3, r4⟩ := hr2
    have hsg : get sp g = sp[ix rk (ix bys pref.length) / (2 * w)]! := by rw [hgq, get_eq, Int.toNat_natCast]
    have hp2 : p.toNat = ix bys pref.length := q2
    rw [hp2] at r2 r3
    rw [hsg] at r2 r3
    refine ⟨?_, by simp only [List.length_append, List.length_singleton]; omega⟩
    simp only [List.length_append, List.length_singleton]
    show HS n x y bx rk bys w best (pref.length + 1) (set sp g ((get sp g).push p)) be2 a2 b2
    rw [hsg, hgq]
    refine hs_near h hw hF hS hlen (by rw [← hdx]; exact hlt) r1 ?_ r2
    rcases r3 with r3 | ⟨j, hj, r3⟩
    · have e1 : be2 = be := congrArg Prod.fst r3
      have e2 : a2 = a1 := congrArg (fun q => q.2.1) r3
      have e3 : b2 = b1 := congrArg (fun q => q.2.2) r3
      rw [e1, e2, e3]; exact hS.is
    · have e1 : be2 = sq (fn x) (fn y) (ix bys pref.length) (ix sp[ix rk (ix bys pref.length) / (2 * w)]! j) := congrArg Prod.fst r3
      have e2 : a2 = sp[ix rk (ix bys pref.length) / (2 * w)]![j]! := congrArg (fun q => q.2.1) r3
      have e3 : b2 = p := congrArg (fun q => q.2.2) r3
      have hgs : ix rk (ix bys pref.length) / (2 * w) < sp.size := by
        rw [hS.sz]; exact Nat.lt_succ_of_le (Nat.div_le_div_right (h.rl _ (h.oy.lt _ hlen)).le)
      obtain ⟨pos, z1, -⟩ := hS.el _ hgs
      obtain ⟨o1, o2, o3, -⟩ := z1 j hj
      have e4 : ix sp[ix rk (ix bys pref.length) / (2 * w)]! j = ix bys (pos j) := by
        show (sp[ix rk (ix bys pref.length) / (2 * w)]![j]!).toNat = _
        rw [o3]; rfl
      rw [e4] at e1
      refine ⟨ix bys (pos j), ix bys pref.length, ?_, ?_, h.oy.lt _ o2, h.oy.lt _ hlen, fun e => ?_, by rw [e1, sq_comm]⟩
      · rw [e2, o3]
        have := h.oy.nn _ o2
        unfold ix; omega
      · have : 0 ≤ p := q3
        omega
      · have := h.oy.inj _ o2 _ hlen e; omega
  case vc2.step.isFalse =>
    rename_i hw' s0 h0 nn t1 st0 pref cur suff hr st be ps a1 ps2 b1 sp s hI p g dx hlt
    obtain ⟨hS, hc⟩ := hI
    obtain ⟨rfl, hlen⟩ := range_at hr
    have hlen : pref.length < (size x).toNat := hlen
    rw [hz, Int.toNat_natCast] at hlen
    dsimp only at hS hc
    obtain ⟨q1, q2, q3⟩ := group_eq h hlen w
    have hdx : dx * dx = nd n x bx rk w (ix bys pref.length) := by
      have := dx_eq (bx := bx) (rk := rk) (bys := bys) hn hlen w
      rw [← q1] at this
      exact this
    have hgq : g = ((ix rk (ix bys pref.length) / (2 * w) : Nat) : Int) := q1
    have hlt : ¬ dx * dx < be := fun h => hlt (decide_eq_true h)
    refine ⟨?_, by simp only [List.length_append, List.length_singleton]; omega⟩
    simp only [List.length_append, List.length_singleton]
    exact hs_skip h hw hF hS hlen (by rw [← hdx]; exact hlt)
  case vc3.pre =>
    rename_i hw' s0 h0 nn t1 st0
    have ht : t1 = ((n / (2 * w) + 1 : Nat) : Int) := by show Cpp.div (size x) (2 * (w : Int)) + 1 = _; rw [hz]; rfl
    have hsz : st0.size = n / (2 * w) + 1 := by
      show (Cpp.replicate t1 _).size = _
      rw [ht]; simp only [Cpp.replicate, Array.size_replicate, Int.toNat_natCast]
    refine ⟨⟨hsz, le_refl _, hIs, fun g hg => ⟨fun _ => 0, ?_⟩, fun t ht => absurd ht (by simp), fun t ht => absurd ht (by simp)⟩, by simp only [List.length_nil]; omega⟩
    have he : st0[g]!.size = 0 := by
      rw [getElem!_pos _ g hg]; simp [st0, Cpp.replicate]
    rw [he]
    exact ⟨fun j hj => absurd hj (by omega), fun j j' _ hj => absurd hj (by omega)⟩
  case vc4.post.success =>
    rename_i hw' s0 h0 nn t1 st0 r be ps a1 ps2 b1 s hI
    obtain ⟨hS, hc⟩ := hI
    have hl : (range 0 nn).length = n := by rw [range_length]; show (size x - 0).toNat = n; omega
    have ht : t1 = ((n / (2 * w) + 1 : Nat) : Int) := by show Cpp.div (size x) (2 * (w : Int)) + 1 = _; rw [hz]; rfl
    have hd : n / (2 * w) ≤ n := Nat.div_le_self _ _
    dsimp only at hS hc
    rw [hl] at hS hc
    refine ⟨fun p hp q hq hne hg => ?_, hS.is, by omega⟩
    obtain ⟨t, ht, rfl⟩ := h.oy.surj p hp
    obtain ⟨t', ht', rfl⟩ := h.oy.surj q hq
    exact hS.far t ht t' ht' ht ht' (fun e => hne (by rw [e])) hg
  all_goals simp

/-- `r` is the closest pair of the points. -/
def IsClosest (x y : Array Int) (r : Int × Int × Int) : Prop := ∃ i j : Nat, r.2 = ((i : Int), (j : Int)) ∧ i < j ∧ j < x.size ∧
  r.1 = (x[i]! - x[j]!) ^ 2 + (y[i]! - y[j]!) ^ 2 ∧
  ∀ p q, p < q → q < x.size → r.1 ≤ (x[p]! - x[q]!) ^ 2 + (y[p]! - y[q]!) ^ 2

theorem pt_of (h1 : Ord n x bx) (h2 : Ord n y bys) (h3 : rk.size = n ∧ ∀ j < n, 0 ≤ rk[ix bx j]! ∧ ix rk (ix bx j) = j) :
    PT n x y bx rk bys := by
  refine ⟨h1, h2, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩ <;> obtain ⟨j, hj, rfl⟩ := h1.surj p hp
  · exact (h3.2 j hj).1
  · rw [(h3.2 j hj).2]; exact hj
  · rw [(h3.2 j hj).2]

theorem closest_pair_spec (x y : Array Int) (hn : 2 ≤ x.size) (hy : y.size = x.size) (hB : x.size < 2 ^ 30) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.closest_pair x y
    ⦃⇓ r c => ⌜IsClosest x y r ∧ c ≤ t0 + 10 + 40 * x.size * (Nat.log2 x.size + 1)⌝⦄ := by
  obtain ⟨n, hN⟩ : ∃ n, n = x.size := ⟨_, rfl⟩
  have hz : size x = (n : Int) := size_nat hN.symm
  have hH := fun (by_x rank by_y : Array Int) (h : PT n x y by_x rank by_y) => halves_spec h hN.symm
  mvcgen [cp.closest_pair, value_order_spec, squared_spec, hH]
  case inv1 =>
    rename_i s0 h0 nn bx s1 h1 bys s2 h2 rk0
    exact ⇓⟨xs, rk⟩ c => ⌜rk.size = n ∧ (∀ j < xs.prefix.length, 0 ≤ rk[ix bx j]! ∧ ix rk (ix bx j) = j) ∧ c ≤ s2 + n + xs.prefix.length⌝
  case vc3.inv =>
    rename_i s0 h0 nn bx s1 h1 bys s2 h2 rk0 rk s3 h3 be0 s4 h4
    exact ⟨fun st c => ⌜∃ h : Nat, st.2.2.2 = ((2 ^ h : Nat) : Int) ∧ (h = 0 ∨ 2 ^ (h - 1) < n) ∧ Far n x y rk (2 ^ h) st.2.2.1 ∧
        Is n x y st.2.2.1 st.1 st.2.1 ∧ c ≤ s4 + h * (3 + 20 * n)⌝,
      fun st c => ⌜∃ h : Nat, n ≤ 2 ^ h ∧ (h = 0 ∨ 2 ^ (h - 1) < n) ∧ Far n x y rk (2 ^ h) st.2.2.1 ∧
        Is n x y st.2.2.1 st.1 st.2.1 ∧ c ≤ s4 + 1 + h * (3 + 20 * n)⌝,
      fun st => (2 * n - st.2.2.2).toNat⟩
  case vc1.step =>
    rename_i s0 h0 nn bx s1 h1 bys s2 h2 rk0 pref cur suff hr rk s hI rk'
    obtain ⟨i1, i2, i3⟩ := hI
    obtain ⟨rfl, hlen⟩ := range_at hr
    have hlen : pref.length < (size x).toNat := hlen
    rw [hz, Int.toNat_natCast] at hlen
    dsimp only at i1 i2 i3
    have hO : Ord n x bx := hN ▸ h1.1
    have hg : get bx (pref.length : Int) = (ix bx pref.length : Int) := by
      have := hO.nn _ hlen
      rw [rget]; unfold ix; omega
    have hlt := hO.lt _ hlen
    have hs : ∀ k, rk'[k]! = if k = ix bx pref.length then (pref.length : Int) else rk[k]! := fun k => by
      show (set rk (get bx (pref.length : Int)) (pref.length : Int))[k]! = _
      rw [hg, rset (by omega)]
    refine ⟨?_, fun j hj => ?_, by simp only [List.length_append, List.length_singleton]; omega⟩
    · show (set rk _ _).size = _
      simp [i1]
    · simp only [List.length_append, List.length_singleton] at hj
      show 0 ≤ rk'[ix bx j]! ∧ (rk'[ix bx j]!).toNat = j
      rw [hs]
      by_cases c : j = pref.length
      · rw [c, ite_eq_left rfl]; omega
      · rw [ite_eq_right (fun e => c (hO.inj j (by omega) _ hlen e))]
        exact i2 j (by omega)
  case vc2.post.success.post.success.pre =>
    rename_i s0 h0 nn bx s1 h1 bys s2 h2 rk0
    have hnn : nn = (n : Int) := hz
    refine ⟨?_, fun j hj => absurd hj (by simp), by simp only [List.length_nil]; omega⟩
    show (Cpp.replicate nn 0).size = _
    rw [hnn]; simp only [Cpp.replicate, Array.size_replicate, Int.toNat_natCast]
  case vc4.step.isTrue =>
    rename_i s0 h0 nn bx s1 h1 bys s2 h2 rk0 rk s3 h3 be0 s4 h4 st a ps b ps2 be w s hI hw
    obtain ⟨h, g1, g2, g3, g4, g5⟩ := hI
    have g1 : w = _ := g1
    have hw : ¬ w < nn := by simpa using hw
    have hnn : nn = (n : Int) := hz
    exact ⟨h, by omega, g2, g3, g4, by omega⟩
  case vc5.h =>
    rename_i s0 h0 nn bx s1 h1 bys s2 h2 rk0 rk s3 h3 be0 s4 h4 st a ps b ps2 be w s hI hw
    have hPT : PT n x y bx rk bys := by
      have hl : (range 0 nn).length = n := by rw [range_length]; show (size x - 0).toNat = n; omega
      obtain ⟨q1, q2, q3⟩ := h3
      dsimp only at q1 q2 q3
      rw [hl] at q2
      exact pt_of (hN ▸ h1.1) (by rw [hN, ← hy]; exact h2.1) ⟨q1, q2⟩
    exact hPT
  case vc6.hw =>
    rename_i s0 h0 nn bx s1 h1 bys s2 h2 rk0 rk s3 h3 be0 s4 h4 st a ps b ps2 be w s hI hw
    obtain ⟨h, g1, g2, g3, g4, g5⟩ := hI
    have g1 : w = _ := g1
    have := Nat.two_pow_pos h
    omega
  case vc7.hF =>
    rename_i s0 h0 nn bx s1 h1 bys s2 h2 rk0 rk s3 h3 be0 s4 h4 st a ps b ps2 be w s hI hw
    obtain ⟨h, g1, g2, g3, g4, g5⟩ := hI
    have g1 : w = _ := g1
    rw [g1, Int.toNat_natCast]
    exact g3
  case vc8.hIs =>
    rename_i s0 h0 nn bx s1 h1 bys s2 h2 rk0 rk s3 h3 be0 s4 h4 st a ps b ps2 be w s hI hw
    obtain ⟨h, g1, g2, g3, g4, g5⟩ := hI
    exact g4
  case vc9.step.isFalse.post.success =>
    rename_i s0 h0 nn bx s1 h1 bys s2 h2 rk0 rk s3 h3 be0 s4 h4 st a ps b ps2 be w s hI hw r be2 a2 b2 w2 s' hr
    obtain ⟨h, g1, g2, g3, g4, g5⟩ := hI
    have g1 : w = _ := g1
    have hw : w < nn := by simpa using hw
    have hnn : nn = (n : Int) := hz
    obtain ⟨r1, r2, r3⟩ := hr
    rw [g1, Int.toNat_natCast, ← pow_succ'] at r1
    have hw2 : w2 = w * 2 := rfl
    have hp := Nat.two_pow_pos h
    refine ⟨⟨h + 1, ?_, Or.inr (by rw [Nat.add_sub_cancel]; omega), r1, r2, ?_⟩, ?_⟩
    · show w2 = _
      rw [hw2, g1, pow_succ]; push_cast; rfl
    · rw [Nat.add_mul, Nat.one_mul]; omega
    · show (2 * (n : Int) - w2).toNat < (2 * (n : Int) - w).toNat
      omega
  case vc10.post.success.post.success.post.success.post.success.pre =>
    rename_i s0 h0 nn bx s1 h1 bys s2 h2 rk0 rk s3 h3 be0 s4 h4
    refine ⟨⟨0, by simp, Or.inl rfl, fun p hp q hq hne hg => ?_, ⟨0, 1, rfl, rfl, by omega, by omega, by omega, h4.1⟩, by omega⟩, ?_⟩
    have hPT : PT n x y bx rk bys := by
      have hl : (range 0 nn).length = n := by rw [range_length]; show (size x - 0).toNat = n; omega
      obtain ⟨q1, q2, q3⟩ := h3
      dsimp only at q1 q2 q3
      rw [hl] at q2
      exact pt_of (hN ▸ h1.1) (by rw [hN, ← hy]; exact h2.1) ⟨q1, q2⟩
    · exfalso
      simp only [pow_zero, Nat.div_one] at hg
      apply hne
      rw [← hPT.br p hp, ← hPT.br q hq, hg]
    · show (2 * (n : Int) - 1).toNat < 2 ^ 64
      omega
  case vc11.post.success.post.success.post.success.post.success.post.success =>
    rename_i s0 h0 nn bx s1 h1 bys s2 h2 rk0 rk s3 h3 be0 s4 h4 st a ps b ps2 be pts s hd
    obtain ⟨h, g1, g2, g3, g4, g5⟩ := hd
    have hPT : PT n x y bx rk bys := by
      have hl : (range 0 nn).length = n := by rw [range_length]; show (size x - 0).toNat = n; omega
      obtain ⟨q1, q2, q3⟩ := h3
      dsimp only at q1 q2 q3
      rw [hl] at q2
      exact pt_of (hN ▸ h1.1) (by rw [hN, ← hy]; exact h2.1) ⟨q1, q2⟩
    obtain ⟨A, B, e1, e2, e3, e4, e5, e6⟩ := g4
    have e1 : a = (A : Int) := e1
    have e2 : b = (B : Int) := e2
    have hsq : ∀ p q, Proofs.Math.ClosestPair.sq (fn x) (fn y) p q = (x[p]! - x[q]!) ^ 2 + (y[p]! - y[q]!) ^ 2 := fun p q => by unfold Proofs.Math.ClosestPair.sq fn; ring
    refine ⟨⟨min A B, max A B, ?_, by omega, by omega, ?_, fun p q hpq hq => ?_⟩, ?_⟩
    · show (min a b, max a b) = _
      rw [e1, e2]; push_cast; rfl
    · rw [← hsq]
      refine (show be = _ from e6).trans ?_
      rcases le_total A B with c | c
      · rw [min_eq_left c, max_eq_right c]
      · rw [min_eq_right c, max_eq_left c, sq_comm]
    · rw [← hsq]
      refine g3 p (by omega) q (by omega) (by omega) ?_
      rw [Nat.div_eq_of_lt (lt_of_lt_of_le (hPT.rl p (by omega)) g1), Nat.div_eq_of_lt (lt_of_lt_of_le (hPT.rl q (by omega)) g1)]
    · have c1 := h1.2
      have c2 := h2.2
      have c3 := h3.2.2
      have c4 := h4.2
      have hl : (range 0 nn).length = n := by rw [range_length]; show (size x - 0).toNat = n; omega
      dsimp only at c3
      rw [hl] at c3
      rw [hy, ← hN] at c2
      rw [← hN] at c1 ⊢
      unfold sortCost at c1 c2
      have hlog : h ≤ Nat.log2 n + 1 := by
        rcases g2 with e | e
        · omega
        · have := (Nat.le_log2 (by omega : n ≠ 0)).mpr e.le
          omega
      obtain ⟨L, hL⟩ : ∃ L, L = Nat.log2 n + 1 := ⟨_, rfl⟩
      rw [← hL] at hlog c1 c2 ⊢
      have hm := Nat.mul_le_mul_right (3 + 20 * n) hlog
      have e7 : L * (3 + 20 * n) = 3 * L + 20 * (n * L) := by ring
      have e8 : 40 * n * L = 40 * (n * L) := by ring
      have e9 : n * 1 ≤ n * L := Nat.mul_le_mul_left _ (by omega)
      have e10 : 1 * L ≤ n * L := Nat.mul_le_mul_right _ (by omega)
      rw [e7] at hm
      rw [e8]
      omega
  all_goals simp

end Proofs.Cpp.ClosestPair
