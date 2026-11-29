import Proofs.Cpp.Tree.Init
import Proofs.Cpp.TreeAncestor
import Proofs.Math.TreeLca

/-! # `Tree::ancestor`, `Tree::lowest_common_ancestor`, `Tree::distance` (library/tree/tree.hpp)

The ancestor table `ancestor_` is `doubling(parent_[root_], max(n - 1, 1))`: row `k` maps `x` to `f^(2^k) x` for the
parent function `f`. `ancestor(v, i)` reads the rows of the set bits of `i` and returns `f^i v` (`ancestor_spec`,
for any table of this form). -/

open Std.Do Proofs.Cpp Proofs.Cpp.Gen

namespace Proofs.Cpp.Tree

/-- `i & 2^k` is nonzero exactly when bit `k` of `i` is set. -/
theorem land_pow (I K : Nat) : Cpp.land (I : Int) ((2 ^ K : Nat) : Int) ≠ 0 ↔ I / 2 ^ K % 2 = 1 := by
  have h : I &&& 2 ^ K = if I / 2 ^ K % 2 = 1 then 2 ^ K else 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_two_pow]
    split
    · rename_i hb
      by_cases hik : K = i
      · subst hik; simp [Nat.testBit_eq_decide_div_mod_eq, hb]
      · simp [hik, Nat.testBit_two_pow_of_ne hik]
    · rename_i hb
      by_cases hik : K = i
      · subst hik; simp [Nat.testBit_eq_decide_div_mod_eq, hb]
      · simp [hik]
  show (Int.ofNat (I &&& 2 ^ K)) ≠ 0 ↔ _
  rw [h]; split
  · rename_i hb; simp [hb]
  · rename_i hb; simp [hb]

/-- The bit tests `i & 2^k ≠ 0` and `(i / 2^k) % 2 = 1` agree. -/
theorem land_bit (I K : Nat) :
    decide (Cpp.land (I : Int) ((2 ^ K : Nat) : Int) ≠ 0) = decide (mod (div (I : Int) ((2 ^ K : Nat) : Int)) 2 = 1) := by
  rw [TreeAncestor.bit_eq]
  have := land_pow I K
  by_cases h : I / 2 ^ K % 2 = 1
  · simp [h] at this ⊢; exact this
  · simp [h] at this ⊢; rw [this]; simp; have := Nat.mod_lt (I / 2 ^ K) (by norm_num : 2 > 0); exact_mod_cast (by omega : I / 2 ^ K % 2 = 0)

/-- `ancestor(v, i) = f^i(v)` when the ancestor table is the doubling table of `f` (a map of `[0, n)` into
itself); `bitWidth i + 2` steps. -/
theorem ancestor_spec {Cost E : Type} (g : cp.Tree Cost E) (f : Int → Int) (n v i : Int)
    (hf : ∀ x, 0 ≤ x → x < n → 0 ≤ f x ∧ f x < n) (hv : 0 ≤ v ∧ v < n) (hi : 0 ≤ i) (hi2 : i < 2 ^ 30)
    (htab : TreeAncestor.TabOK g.ancestor_ f n i.toNat) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.Tree.ancestor g v i
    ⦃⇓ r c => ⌜r = f^[i.toNat] v ∧ c = t0 + 2 + bitWidth i.toNat⌝⦄ := by
  obtain ⟨I, rfl⟩ := Int.eq_ofNat_of_zero_le hi
  have hw : bitWidth I ≤ 30 := bitWidth_lt_pow I 30 (by exact_mod_cast hi2)
  clear hi hi2
  simp only [Int.toNat_natCast] at *
  mvcgen [cp.Tree.ancestor]
  case inv =>
    exact ⟨fun ⟨w, k, j⟩ c => ⌜0 ≤ k ∧ j = 2 ^ k.toNat ∧ k.toNat ≤ bitWidth I ∧
             w = f^[I % 2 ^ k.toNat] v ∧ 0 ≤ w ∧ w < n ∧ c = t0 + 1 + k.toNat⌝,
           fun ⟨w, _, _⟩ c => ⌜w = f^[I] v ∧ c = t0 + 2 + bitWidth I⌝,
           fun ⟨_, k, _⟩ => bitWidth I - k.toNat⟩
  all_goals simp +zetaDelta [fuel, shl] at *
  · exact TreeAncestor.brk f v _ _ _ _ _ _ ‹_› ‹_›
  · rename_i b _ _ _ _ _ _ _ _ _ hinv hle hbit
    have hj : b.2.2 = ((2 ^ b.2.1.toNat : Nat) : Int) := by rw [hinv.2.1]; push_cast; rfl
    have hb : true = decide (mod (div (I : Int) ((2 ^ b.2.1.toNat : Nat) : Int)) 2 = 1) := by
      rw [← land_bit, eq_comm, decide_eq_true_eq, ← hj]; exact hbit
    have := TreeAncestor.cont g.ancestor_ f n v _ _ _ _ _ _ hf hv htab hinv hle true (by rw [hb, ← hj])
    simpa using this
  · rename_i b _ _ _ _ _ _ _ _ hinv hle hbit
    have hj : b.2.2 = ((2 ^ b.2.1.toNat : Nat) : Int) := by rw [hinv.2.1]; push_cast; rfl
    have hb : false = decide (mod (div (I : Int) ((2 ^ b.2.1.toNat : Nat) : Int)) 2 = 1) := by
      rw [← land_bit, eq_comm, decide_eq_false_iff_not, ← hj]; simpa using hbit
    have := TreeAncestor.cont g.ancestor_ f n v _ _ _ _ _ _ hf hv htab hinv hle false (by rw [hb, ← hj])
    simpa using this
  · exact ⟨⟨by simp [Nat.mod_one], hv.1, hv.2, ‹_›⟩, by omega⟩
  · exact ‹_ ∧ _›

theorem ancestor_wp {Cost E : Type} (g : cp.Tree Cost E) (f : Int → Int) (n v i : Int)
    (hf : ∀ x, 0 ≤ x → x < n → 0 ≤ f x ∧ f x < n) (hv : 0 ≤ v ∧ v < n) (hi : 0 ≤ i) (hi2 : i < 2 ^ 30)
    (htab : TreeAncestor.TabOK g.ancestor_ f n i.toNat) {Q : PostCond Int PS} :
    ⦃fun t => Q.1 (f^[i.toNat] v) (t + 2 + bitWidth i.toNat)⦄ cp.Tree.ancestor g v i ⦃Q⦄ := by
  have W := wp_of_triple (Q := Q) (fun t0 => ancestor_spec g f n v i hf hv hi hi2 htab t0)
  apply Triple.iff.mpr
  intro s hs
  apply (Triple.iff.mp W) s
  intro r t' ⟨hE, ht'⟩
  rw [hE, ht']
  exact hs

theorem rangeDown_cursor {a b cur : Int} {pref suff : List Int} (h : rangeDown a b = pref ++ cur :: suff) :
    cur = b - pref.length ∧ pref.length < (b - a + 1).toNat := by
  have hl : pref.length < (rangeDown a b).length := by rw [h]; simp
  have e := congrArg (fun l => l[pref.length]?) h
  simp only [List.getElem?_append_right (Nat.le_refl pref.length), Nat.sub_self, List.getElem?_cons_zero] at e
  unfold rangeDown at e hl
  simp at hl
  obtain ⟨k, hk, hck⟩ := (by simpa using e : ∃ k, (List.range (b - a + 1).toNat)[pref.length]? = some k ∧ b - ↑k = cur)
  rw [List.getElem?_range (by omega)] at hk
  simp at hk; subst hk
  exact ⟨hck.symm, by omega⟩

section Lca
open Proofs.TreeMetric
variable {n r : Nat} {q dep : Nat → Nat} (T : RT n r q dep) (f : Int → Int)
  (hf : ∀ x : Nat, x < n → f x = ((up r q x : Nat) : Int))
include T hf

theorem f_iter : ∀ (m x : Nat), x < n → f^[m] (x : Int) = (((up r q)^[m] x : Nat) : Int) := by
  intro m
  induction m with
  | zero => intro x _; rfl
  | succ m ih =>
    intro x hx
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hf x hx, ih _ (up_lt T hx)]

theorem f_range : ∀ x : Int, 0 ≤ x → x < n → 0 ≤ f x ∧ f x < n := by
  intro x h0 h1
  have := hf x.toNat (by omega)
  rw [show ((x.toNat : Nat) : Int) = x by omega] at this
  rw [this]; have := up_lt T (show x.toNat < n by omega); omega

/-- The table rows: `A[k][x] = f^(2^k)(x)` for the `W` levels, `n ≤ 2^W`. -/
def TabK (A : Array (Array Int)) (f : Int → Int) (n W : Nat) : Prop :=
  A.size = W ∧ ∀ k : Nat, k < W → ∀ x : Nat, x < n → (A[k]!)[x]! = f^[2 ^ k] (x : Int)

omit hf in
theorem tabOK_of {A : Array (Array Int)} {W : Nat} (hA : TabK A f n W) (hW : n ≤ 2 ^ W) (i : Nat) (hi : i < n) :
    TreeAncestor.TabOK A f n i := by
  intro k hk x hx0 hxn
  have hkW : k < W := by
    by_contra h
    have : 2 ^ W ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have := hA.2 k hkW x.toNat (by omega)
  rw [show ((x.toNat : Nat) : Int) = x by omega] at this
  exact this

/-- The state of the descending search: `j` levels are left. -/
def LInv (L0 : Nat) (a b : Int) (j : Nat) : Prop :=
  ∃ a' b' : Nat, a = a' ∧ b = b' ∧ a' < n ∧ b' < n ∧ a' ≠ b' ∧ dep a' = dep b' ∧ L r q dep a' b' = L0 ∧
    dep a' - dep L0 ≤ 2 ^ j

omit hf in
theorem L_of_inv {L0 : Nat} {a b : Int} {j : Nat} (h : LInv (n := n) (r := r) (q := q) (dep := dep) L0 a b j) :
    True := trivial

theorem lca_step {A : Array (Array Int)} {W : Nat} (hA : TabK A f n W) {L0 : Nat} {a b : Int} {k : Nat}
    (hk : k < W) (h : LInv (n := n) (r := r) (q := q) (dep := dep) L0 a b (k + 1)) :
    let na := get (get A k) a
    let nb := get (get A k) b
    (na ≠ nb → LInv (n := n) (r := r) (q := q) (dep := dep) L0 na nb k) ∧
      (¬ na ≠ nb → LInv (n := n) (r := r) (q := q) (dep := dep) L0 a b k) := by
  intro na nb
  obtain ⟨a', b', rfl, rfl, ha, hb, hne, hd, hL, ht⟩ := h
  have ea : na = (((up r q)^[2 ^ k] a' : Nat) : Int) := by
    simp only [na, get_eq, Int.toNat_natCast]; rw [hA.2 k hk a' ha, f_iter T f hf _ _ ha]
  have eb : nb = (((up r q)^[2 ^ k] b' : Nat) : Int) := by
    simp only [nb, get_eq, Int.toNat_natCast]; rw [hA.2 k hk b' hb, f_iter T f hf _ _ hb]
  obtain ⟨S1, S2⟩ := lift_step T ha hb hd hne k
  rw [hL] at S1 S2
  refine ⟨fun hab => ?_, fun hab => ?_⟩
  · by_cases hlt : 2 ^ k < dep a' - dep L0
    · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := S1 hlt
      refine ⟨_, _, ea, eb, h2, h3, h1, h4, h5, ?_⟩
      rw [h5] at h6; rw [h6]; rw [Nat.pow_succ] at ht; omega
    · exfalso; apply hab; rw [ea, eb, S2 (by omega)]
  · refine ⟨a', b', rfl, rfl, ha, hb, hne, hd, hL, ?_⟩
    by_contra hlt
    have := (S1 (by omega)).1
    exact hab (by rw [ea, eb]; exact fun e => this (by exact_mod_cast e))

theorem lca_final {A : Array (Array Int)} {W : Nat} (hA : TabK A f n W) (hW : 1 ≤ W) {L0 : Nat} {a b : Int}
    (h : LInv (n := n) (r := r) (q := q) (dep := dep) L0 a b 0) : get (get A 0) a = (L0 : Int) := by
  obtain ⟨a', b', rfl, rfl, ha, hb, hne, hd, hL, ht⟩ := h
  simp only [get_eq, Int.toNat_natCast, Int.toNat_zero]
  rw [hA.2 0 hW a' ha, f_iter T f hf _ _ ha]
  simp only [pow_zero, Function.iterate_one]
  rw [lift_final T ha hb hd hne (by rw [hL]; simpa using ht), hL]

end Lca

section LcaSpec
open Proofs.TreeMetric

/-- Equal depths and the original lowest common ancestor: either equal vertices (the answer) or the start of the
descending search. -/
theorem lca_start {n r : Nat} {q dep : Nat → Nat} (T : RT n r q dep) {W : Nat} (hW : n ≤ 2 ^ W) {a b L0 : Nat}
    (ha : a < n) (hb : b < n) (hd : dep a = dep b) (hL : L r q dep a b = L0) :
    (a = b → a = L0) ∧ (a ≠ b → LInv (n := n) (r := r) (q := q) (dep := dep) L0 a b W) := by
  refine ⟨fun h => ?_, fun h => ⟨a, b, rfl, rfl, ha, hb, h, hd, hL, ?_⟩⟩
  · subst h; rw [← hL, L_self T ha]
  · have : dep a < n := depth_lt T ha
    omega

section
variable {n r : Nat} {q dep : Nat → Nat} (T : RT n r q dep) (f : Int → Int)
  (hf : ∀ x : Nat, x < n → f x = ((up r q x : Nat) : Int))
include T hf

theorem lca_loop_step {A : Array (Array Int)} {W : Nat} (hA : TabK A f n W) {L0 : Nat} {a b cur : Int}
    {pref suff : List Int} (hsplit : rangeDown 0 (size A - 1) = pref ++ cur :: suff)
    (h : LInv (n := n) (r := r) (q := q) (dep := dep) L0 a b (W - pref.length)) :
    (get (get A cur) a ≠ get (get A cur) b →
      LInv (n := n) (r := r) (q := q) (dep := dep) L0 (get (get A cur) a) (get (get A cur) b)
        (W - (pref ++ [cur]).length)) ∧
    (¬ get (get A cur) a ≠ get (get A cur) b →
      LInv (n := n) (r := r) (q := q) (dep := dep) L0 a b (W - (pref ++ [cur]).length)) := by
  obtain ⟨hc, hl⟩ := rangeDown_cursor hsplit
  have hs : (size A : Int) = W := by simp [size, hA.1]
  rw [hs] at hc hl
  have hk : cur = ((W - 1 - pref.length : Nat) : Int) := by omega
  have e1 : W - pref.length = (W - 1 - pref.length) + 1 := by omega
  have e2 : W - (pref ++ [cur]).length = W - 1 - pref.length := by simp; omega
  rw [e1] at h; rw [e2, hk]
  exact lca_step T f hf hA (by omega) h

theorem lca_loop_end {A : Array (Array Int)} {W : Nat} (hA : TabK A f n W) (hW : 1 ≤ W) {L0 : Nat} {a b : Int}
    (h : LInv (n := n) (r := r) (q := q) (dep := dep) L0 a b (W - (rangeDown 0 (size A - 1)).length)) :
    get (get A 0) a = (L0 : Int) := by
  have : (rangeDown 0 (size A - 1)).length = W := by simp [rangeDown, size, hA.1]
  rw [this, Nat.sub_self] at h
  exact lca_final T f hf hA hW h

/-- After lifting `u` (deeper) to the depth of `v`. -/
theorem lca_start_u {W : Nat} (hW : n ≤ 2 ^ W) {u v : Nat} (hu : u < n) (hv : v < n) (hlt : dep v < dep u) :
    let a := f^[((dep u : Int) - dep v).toNat] (u : Int)
    (a = v → a = L r q dep u v) ∧ (a ≠ v → LInv (n := n) (r := r) (q := q) (dep := dep) (L r q dep u v) a v W) := by
  intro a
  have hm : ((dep u : Int) - dep v).toNat = dep u - dep v := by omega
  have ha : a = (((up r q)^[dep u - dep v] u : Nat) : Int) := by simp only [a, hm]; exact f_iter T f hf _ _ hu
  have hl := L_lift T hu hv (by omega)
  have hun := iter_lt T (dep u - dep v) hu
  have S := lca_start T hW hun hv (by rw [d_iter T _ hu]; omega) hl.symm
  rw [ha]
  exact ⟨fun h => by exact_mod_cast S.1 (by exact_mod_cast h), fun h => S.2 (fun e => h (by exact_mod_cast e))⟩

/-- After lifting `v` (deeper) to the depth of `u`. -/
theorem lca_start_v {W : Nat} (hW : n ≤ 2 ^ W) {u v : Nat} (hu : u < n) (hv : v < n) (hlt : dep u < dep v) :
    let b := f^[((dep v : Int) - dep u).toNat] (v : Int)
    ((u : Int) = b → (u : Int) = L r q dep u v) ∧
      ((u : Int) ≠ b → LInv (n := n) (r := r) (q := q) (dep := dep) (L r q dep u v) u b W) := by
  intro b
  have hm : ((dep v : Int) - dep u).toNat = dep v - dep u := by omega
  have hb : b = (((up r q)^[dep v - dep u] v : Nat) : Int) := by simp only [b, hm]; exact f_iter T f hf _ _ hv
  have hvn := iter_lt T (dep v - dep u) hv
  have hl : L r q dep u v = L r q dep u ((up r q)^[dep v - dep u] v) := by
    rw [L_symm T hu hv, L_lift T hv hu (by omega), L_symm T hvn hu]
  have S := lca_start T hW hu hvn (by rw [d_iter T _ hv]; omega) hl.symm
  rw [hb]
  exact ⟨fun h => by exact_mod_cast S.1 (by exact_mod_cast h), fun h => S.2 (fun e => h (by exact_mod_cast e))⟩

end

theorem lca_spec {Cost E : Type} (g : cp.Tree Cost E) (n r W : Nat) (q dep : Nat → Nat) (T : RT n r q dep)
    (f : Int → Int) (hf : ∀ x : Nat, x < n → f x = ((up r q x : Nat) : Int)) (hroot : g.root_ = r)
    (hD : ∀ x : Nat, x < n → get (get g.depth_ r) x = dep x) (hA : TabK g.ancestor_ f n W) (hW : n ≤ 2 ^ W)
    (hW1 : 1 ≤ W) (hn : n < 2 ^ 30) (u v : Nat) (hu : u < n) (hv : v < n) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.Tree.lowest_common_ancestor g u v
    ⦃⇓ res c => ⌜res = L r q dep u v ∧ c ≤ t0 + 4 + bitWidth n + W⌝⦄ := by
  have hAw : ∀ (g' : cp.Tree Cost E) (vv ii : Int) {Q : PostCond Int PS}, _ :=
    fun g' vv ii {Q} => ancestor_wp (Q := Q) g' f n vv ii
  have hdu : get (get g.depth_ g.root_) (u : Int) = (dep u : Int) := by rw [hroot]; exact hD u hu
  have hdv : get (get g.depth_ g.root_) (v : Int) = (dep v : Int) := by rw [hroot]; exact hD v hv
  have hdun : dep u < n := depth_lt T hu
  have hdvn : dep v < n := depth_lt T hv
  have hbw : ∀ m, m < n → bitWidth m ≤ bitWidth n := fun m hm => bitWidth_mono (by omega)
  have hfi := f_iter T f hf
  set L0 := L r q dep u v with hL0
  mvcgen [cp.Tree.lowest_common_ancestor, hAw]
  case inv1 | inv2 | inv3 =>
    exact ⇓⟨xs, st⟩ c => ⌜LInv (n := n) (r := r) (q := q) (dep := dep) L0 st.1 st.2 (W - xs.prefix.length) ∧
      c ≤ t0 + 3 + bitWidth n + xs.prefix.length⌝
  all_goals simp +zetaDelta only [hdu, hdv] at *
  case vc1.hf | vc12.hf => exact f_range T f hf
  case vc2.hv | vc13.hv => constructor <;> omega
  case vc3.hi | vc14.hi => rename_i h; simp only [decide_eq_true_eq] at h; omega
  case vc4.hi2 | vc15.hi2 => omega
  case vc5.htab => exact tabOK_of T f hA hW _ (by omega)
  case vc16.htab => exact tabOK_of T f hA hW _ (by omega)
  case vc6.isTrue.isTrue =>
    rename_i h1 h2
    simp only [decide_eq_true_eq] at h1 h2
    have hm := hbw ((dep u : Int) - dep v).toNat (by omega)
    exact ⟨(lca_start_u T f hf hW hu hv (by omega)).1 h2, by omega⟩
  case vc17.isFalse.isTrue.isTrue =>
    rename_i h0 h1 h2
    simp only [decide_eq_true_eq] at h1 h2
    have hm := hbw ((dep v : Int) - dep u).toNat (by omega)
    exact ⟨(lca_start_v T f hf hW hu hv (by omega)).1 h2, by omega⟩
  case vc23.isFalse.isFalse.isTrue =>
    rename_i h0 h1 h2
    simp only [decide_eq_true_eq, gt_iff_lt, not_lt] at h0 h1 h2
    have hd : dep u = dep v := by omega
    exact ⟨by exact_mod_cast (lca_start T hW hu hv hd rfl).1 (by exact_mod_cast h0), by omega⟩
  case vc7.step.isTrue =>
    rename_i pref cur suff hsplit b _ _ c hinv _ _ hcond _ _
    obtain ⟨hI, hc⟩ := hinv
    exact ⟨(lca_loop_step T f hf hA hsplit hI).1 (by simpa using hcond), by simp; omega⟩
  case vc8.step.isFalse =>
    rename_i pref cur suff hsplit b _ _ c hinv _ _ hcond _ _
    obtain ⟨hI, hc⟩ := hinv
    exact ⟨(lca_loop_step T f hf hA hsplit hI).2 (by simpa using hcond), by simp; omega⟩
  case vc18.step.isTrue =>
    rename_i pref cur suff hsplit b _ _ c hinv _ _ hcond _ _ _
    obtain ⟨hI, hc⟩ := hinv
    exact ⟨(lca_loop_step T f hf hA hsplit hI).1 (by simpa using hcond), by simp; omega⟩
  case vc24.step.isTrue =>
    rename_i pref cur suff hsplit b _ _ c hinv _ _ hcond _ _
    obtain ⟨hI, hc⟩ := hinv
    exact ⟨(lca_loop_step T f hf hA hsplit hI).1 (by simpa using hcond), by simp; omega⟩
  case vc19.step.isFalse =>
    rename_i pref cur suff hsplit b _ _ c hinv _ _ hcond _ _ _
    obtain ⟨hI, hc⟩ := hinv
    exact ⟨(lca_loop_step T f hf hA hsplit hI).2 (by simpa using hcond), by simp; omega⟩
  case vc25.step.isFalse =>
    rename_i pref cur suff hsplit b _ _ c hinv _ _ hcond _ _
    obtain ⟨hI, hc⟩ := hinv
    exact ⟨(lca_loop_step T f hf hA hsplit hI).2 (by simpa using hcond), by simp; omega⟩
  case vc9.isTrue.isFalse.pre =>
    rename_i h1 h2
    simp only [decide_eq_true_eq] at h1 h2
    have hm := hbw ((dep u : Int) - dep v).toNat (by omega)
    exact ⟨by simpa using (lca_start_u T f hf hW hu hv (by omega)).2 h2,
      by simp only [List.length_nil, Nat.add_zero]; omega⟩
  case vc20.isFalse.isTrue.isFalse.pre =>
    rename_i h0 h1 h2
    simp only [decide_eq_true_eq] at h1 h2
    have hm := hbw ((dep v : Int) - dep u).toNat (by omega)
    exact ⟨by simpa using (lca_start_v T f hf hW hu hv (by omega)).2 h2,
      by simp only [List.length_nil, Nat.add_zero]; omega⟩
  case vc26.isFalse.isFalse.isFalse.pre =>
    rename_i h0 h1 h2
    simp only [decide_eq_true_eq, gt_iff_lt, not_lt] at h0 h1 h2
    have hd : dep u = dep v := by omega
    exact ⟨by simpa using (lca_start T hW hu hv hd rfl).2 (fun e => h0 (by simp [e])),
      by simp only [List.length_nil, Nat.add_zero]; omega⟩
  case vc10.isTrue.isFalse.post.success =>
    rename_i r _ c hinv _ _
    obtain ⟨hI, hc⟩ := hinv
    have hlen : (rangeDown 0 (size g.ancestor_ - 1)).length = W := by simp [rangeDown, size, hA.1]
    rw [hlen] at hc
    exact ⟨lca_loop_end T f hf hA hW1 hI, by omega⟩
  case vc21.isFalse.isTrue.isFalse.post.success =>
    rename_i r _ c hinv _ _ _
    obtain ⟨hI, hc⟩ := hinv
    have hlen : (rangeDown 0 (size g.ancestor_ - 1)).length = W := by simp [rangeDown, size, hA.1]
    rw [hlen] at hc
    exact ⟨lca_loop_end T f hf hA hW1 hI, by omega⟩
  case vc27.isFalse.isFalse.isFalse.post.success =>
    rename_i r _ c hinv _ _
    obtain ⟨hI, hc⟩ := hinv
    have hlen : (rangeDown 0 (size g.ancestor_ - 1)).length = W := by simp [rangeDown, size, hA.1]
    rw [hlen] at hc
    exact ⟨lca_loop_end T f hf hA hW1 hI, by omega⟩
  all_goals (first | trivial | simp)

end LcaSpec

end Proofs.Cpp.Tree
