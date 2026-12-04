import Proofs.Cpp.Gen.XorBasis
import Proofs.Cpp.Lib.Basic

/-! # `XorBasis` (library/number/xor_basis.hpp)

The state invariant `BInv B L st`: the entries are in echelon form (entry `i` is `0` or has highest bit `i`), they span
the same space over GF(2) as the inserted values `L`, and `rank_` counts the nonzero entries. Elimination (`redFrom`)
is linear and kills the entries, so it decides membership (`red_zero_iff`); `insert` stops at the first set bit whose
entry is empty; `max_xor` sets bits greedily from the top (`mx_step`). Every operation takes `O(B)` steps. -/

namespace Proofs.XorMath

/-- `v` is a xor of elements of `G` (the span over GF(2)). -/
inductive InSpan (G : List Nat) : Nat → Prop
  | zero : InSpan G 0
  | step {v g : Nat} : InSpan G v → g ∈ G → InSpan G (v ^^^ g)

theorem InSpan.gen {G : List Nat} {g : Nat} (h : g ∈ G) : InSpan G g := by
  simpa using InSpan.step InSpan.zero h

theorem InSpan.xor {G : List Nat} {u v : Nat} (hu : InSpan G u) (hv : InSpan G v) : InSpan G (u ^^^ v) := by
  induction hv with
  | zero => simpa using hu
  | step _ hg ih => rw [← Nat.xor_assoc]; exact InSpan.step ih hg

theorem InSpan.mono {G H : List Nat} (hGH : ∀ g ∈ G, InSpan H g) {v : Nat} (h : InSpan G v) : InSpan H v := by
  induction h with
  | zero => exact InSpan.zero
  | step _ hg ih => exact ih.xor (hGH _ hg)

/-- Echelon form: entry `i` is `0` or has highest bit `i`. -/
def Echelon (bv : Nat → Nat) (B : Nat) : Prop := ∀ i < B, bv i = 0 ∨ (bv i).testBit i = true ∧ bv i < 2 ^ (i + 1)

/-- Eliminate bit `i` with entry `i`. -/
def step (bv : Nat → Nat) (i x : Nat) : Nat := if x.testBit i then x ^^^ bv i else x

/-- Eliminate bits `i - 1, ..., 0` (top down). -/
def redFrom (bv : Nat → Nat) : Nat → Nat → Nat
  | 0, x => x
  | i + 1, x => redFrom bv i (step bv i x)

def gens (bv : Nat → Nat) (B : Nat) : List Nat := (List.range B).map bv

theorem step_xor (bv : Nat → Nat) (i u v : Nat) : step bv i (u ^^^ v) = step bv i u ^^^ step bv i v := by
  unfold step
  rw [Nat.testBit_xor]
  cases hu : u.testBit i <;> cases hv : v.testBit i <;> simp only [Bool.xor_false, Bool.xor_true, Bool.not_true,
    Bool.not_false, Bool.false_eq_true, if_false, if_true] <;> apply Nat.eq_of_testBit_eq <;> intro k <;>
    simp only [Nat.testBit_xor] <;> cases (bv i).testBit k <;> cases u.testBit k <;> cases v.testBit k <;> rfl

theorem redFrom_xor (bv : Nat → Nat) (i u v : Nat) : redFrom bv i (u ^^^ v) = redFrom bv i u ^^^ redFrom bv i v := by
  induction i generalizing u v with
  | zero => rfl
  | succ i ih => simp only [redFrom]; rw [step_xor, ih]

theorem redFrom_zero (bv : Nat → Nat) (i : Nat) : redFrom bv i 0 = 0 := by
  have := redFrom_xor bv i 0 0; simp at this; omega

/-- Bits at or above `i` are untouched by the elimination of the lower bits. -/
theorem redFrom_testBit {bv : Nat → Nat} {B : Nat} (he : Echelon bv B) {i j : Nat} (hiB : i ≤ B) (hj : i ≤ j)
    (x : Nat) : (redFrom bv i x).testBit j = x.testBit j := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih =>
    simp only [redFrom]; rw [ih (by omega) (by omega)]
    unfold step; split
    · rw [Nat.testBit_xor]
      rcases he i (by omega) with h | ⟨-, h⟩
      · simp [h]
      · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by omega) (by omega)))]; simp
    · rfl

/-- On values below `2^k`, the steps at `k` and above do nothing. -/
theorem redFrom_small {bv : Nat → Nat} {k : Nat} (x : Nat) (hx : x < 2 ^ k) :
    ∀ i, k ≤ i → redFrom bv i x = redFrom bv k x := by
  intro i hi
  induction i with
  | zero => have : k = 0 := by omega
            subst this; rfl
  | succ i ih =>
    by_cases e : k = i + 1
    · subst e; rfl
    · simp only [redFrom]
      have : step bv i x = x := by
        unfold step; rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega)))]; simp
      rw [this, ih (by omega)]

theorem red_gen {bv : Nat → Nat} {B : Nat} (he : Echelon bv B) {j : Nat} (hj : j < B) : redFrom bv B (bv j) = 0 := by
  rcases he j hj with h | ⟨h1, h2⟩
  · rw [h]; exact redFrom_zero bv B
  · rw [redFrom_small (bv j) h2 B (by omega)]
    simp only [redFrom, step, h1, if_true, Nat.xor_self]; exact redFrom_zero bv j

theorem red_span {bv : Nat → Nat} {B : Nat} (he : Echelon bv B) {v : Nat} (h : InSpan (gens bv B) v) :
    redFrom bv B v = 0 := by
  induction h with
  | zero => exact redFrom_zero bv B
  | step _ hg ih =>
    simp only [gens, List.mem_map, List.mem_range] at hg
    obtain ⟨j, hj, rfl⟩ := hg
    rw [redFrom_xor, ih, red_gen he hj]; rfl

/-- Each step xors a span element. -/
theorem step_span (bv : Nat → Nat) {B i : Nat} (hi : i < B) (x : Nat) :
    ∃ w, InSpan (gens bv B) w ∧ step bv i x = x ^^^ w := by
  unfold step; split
  · exact ⟨bv i, InSpan.gen (by simp [gens]; exact ⟨i, hi, rfl⟩), rfl⟩
  · exact ⟨0, InSpan.zero, by simp⟩

theorem redFrom_span (bv : Nat → Nat) {B i : Nat} (hi : i ≤ B) (x : Nat) :
    ∃ w, InSpan (gens bv B) w ∧ redFrom bv i x = x ^^^ w := by
  induction i generalizing x with
  | zero => exact ⟨0, InSpan.zero, by simp [redFrom]⟩
  | succ i ih =>
    obtain ⟨w1, h1, e1⟩ := step_span bv (B := B) (show i < B by omega) x
    obtain ⟨w2, h2, e2⟩ := ih (by omega) (step bv i x)
    exact ⟨w1 ^^^ w2, h1.xor h2, by simp only [redFrom]; rw [e2, e1, Nat.xor_assoc]⟩

theorem red_zero_iff {bv : Nat → Nat} {B : Nat} (he : Echelon bv B) (x : Nat) :
    redFrom bv B x = 0 ↔ InSpan (gens bv B) x := by
  constructor
  · intro h
    obtain ⟨w, hw, e⟩ := redFrom_span bv (Nat.le_refl B) x
    rw [h] at e
    have : x = w := by have := congrArg (· ^^^ w) e; simpa [Nat.xor_assoc] using this.symm
    rw [this]; exact hw
  · exact red_span he

/-- A span element with highest bit `j` needs a nonzero entry `j`. -/
theorem echelon_top {bv : Nat → Nat} {B : Nat} (he : Echelon bv B) {v j : Nat} (hj : j < B)
    (hv : InSpan (gens bv B) v) (hlt : v < 2 ^ (j + 1)) (hbit : v.testBit j = true) : bv j ≠ 0 := by
  intro h0
  have hr := red_span he hv
  rw [redFrom_small v hlt B (by omega)] at hr
  simp only [redFrom, step, hbit, if_true, h0, Nat.xor_zero] at hr
  have := redFrom_testBit he (i := j) (j := j) (by omega) (Nat.le_refl _) v
  rw [hr, hbit] at this; simp at this

theorem div_bit (t j : Nat) : t / 2 ^ j = 2 * (t / 2 ^ (j + 1)) + (if t.testBit j then 1 else 0) := by
  rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, Nat.testBit_eq_decide_div_mod_eq]
  generalize t / 2 ^ j = y
  by_cases h : y % 2 = 1 <;> simp [h] <;> omega

theorem xor_div (a b k : Nat) : (a ^^^ b) / 2 ^ k = a / 2 ^ k ^^^ b / 2 ^ k := by
  simp only [← Nat.shiftRight_eq_div_pow, Nat.shiftRight_xor_distrib]

theorem gens_lt {bv : Nat → Nat} {B : Nat} (he : Echelon bv B) : ∀ g ∈ gens bv B, g < 2 ^ B := by
  intro g hg
  simp only [gens, List.mem_map, List.mem_range] at hg
  obtain ⟨i, hi, rfl⟩ := hg
  rcases he i hi with h | ⟨-, h⟩
  · rw [h]; exact Nat.two_pow_pos B
  · exact Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by omega) (by omega))

theorem span_lt {G : List Nat} {B : Nat} (hG : ∀ g ∈ G, g < 2 ^ B) {v : Nat} (h : InSpan G v) : v < 2 ^ B := by
  induction h with
  | zero => exact Nat.two_pow_pos B
  | step _ hg ih => exact Nat.xor_lt_two_pow ih (hG _ hg)

/-- Greedy step for the maximum: set bit `j` with entry `j` if it is clear. -/
def mstep (bv : Nat → Nat) (j x : Nat) : Nat := if x.testBit j then x else x ^^^ bv j

/-- After fixing bits `≥ i`: `cur` is in the coset `x + span` and is maximal there on bits `≥ i`. -/
def MX (bv : Nat → Nat) (B x i cur : Nat) : Prop :=
  (∃ w, InSpan (gens bv B) w ∧ cur = x ^^^ w) ∧ ∀ v, InSpan (gens bv B) v → (x ^^^ v) / 2 ^ i ≤ cur / 2 ^ i

theorem mx_start {bv : Nat → Nat} {B x : Nat} (he : Echelon bv B) (hx : x < 2 ^ B) : MX bv B x B x := by
  refine ⟨⟨0, InSpan.zero, by simp⟩, fun v hv => ?_⟩
  have := span_lt (gens_lt he) hv
  rw [Nat.div_eq_of_lt (Nat.xor_lt_two_pow hx this)]; exact Nat.zero_le _

theorem mx_step {bv : Nat → Nat} {B x j cur : Nat} (he : Echelon bv B) (hj : j < B) (h : MX bv B x (j + 1) cur) :
    MX bv B x j (mstep bv j cur) := by
  obtain ⟨⟨w, hw, hcur⟩, hopt⟩ := h
  have hgj : InSpan (gens bv B) (bv j) := InSpan.gen (by simp [gens]; exact ⟨j, hj, rfl⟩)
  have hsmall : bv j < 2 ^ (j + 1) := by
    rcases he j hj with h | ⟨-, h⟩
    · rw [h]; exact Nat.two_pow_pos _
    · exact h
  have htop : bv j / 2 ^ (j + 1) = 0 := Nat.div_eq_of_lt hsmall
  -- the new value keeps the bits above `j`
  have hhi : mstep bv j cur / 2 ^ (j + 1) = cur / 2 ^ (j + 1) := by
    unfold mstep; split
    · rfl
    · rw [xor_div, htop, Nat.xor_zero]
  refine ⟨?_, fun v hv => ?_⟩
  · unfold mstep; split
    · exact ⟨w, hw, hcur⟩
    · exact ⟨w ^^^ bv j, hw.xor hgj, by rw [hcur, Nat.xor_assoc]⟩
  · have h1 := hopt v hv
    rw [div_bit (x ^^^ v) j, div_bit (mstep bv j cur) j, hhi]
    rcases Nat.lt_or_ge ((x ^^^ v) / 2 ^ (j + 1)) (cur / 2 ^ (j + 1)) with hlt | hge
    · split <;> split <;> omega
    · have heq : (x ^^^ v) / 2 ^ (j + 1) = cur / 2 ^ (j + 1) := by omega
      by_cases hb : (mstep bv j cur).testBit j = true
      · simp only [hb, if_true]; split <;> omega
      · -- bit `j` stays clear: entry `j` is zero and `cur` has bit `j` clear
        have hc : cur.testBit j = false := by
          unfold mstep at hb; split at hb
          · simp_all
          · rename_i hcb; simpa using hcb
        have hz : bv j = 0 := by
          rcases he j hj with h | ⟨h1', -⟩
          · exact h
          · unfold mstep at hb; rw [hc] at hb; simp [Nat.testBit_xor, hc, h1'] at hb
        -- `u = (x ^^^ v) ^^^ cur` is a span element below `2^(j+1)`
        have hu : InSpan (gens bv B) (v ^^^ w) := hv.xor hw
        have hue : (x ^^^ v) ^^^ cur = v ^^^ w := by
          rw [hcur]; apply Nat.eq_of_testBit_eq; intro k; simp only [Nat.testBit_xor]
          cases x.testBit k <;> cases v.testBit k <;> cases w.testBit k <;> rfl
        have hult : v ^^^ w < 2 ^ (j + 1) := by
          rw [← hue]
          have : ((x ^^^ v) ^^^ cur) / 2 ^ (j + 1) = 0 := by rw [xor_div, heq, Nat.xor_self]
          exact (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)).mp this
        have hxv : (x ^^^ v).testBit j = false := by
          cases hne' : (x ^^^ v).testBit j
          · rfl
          · have : (v ^^^ w).testBit j = true := by rw [← hue, Nat.testBit_xor, hne', hc]; rfl
            exact absurd hz (echelon_top he hj hu hult this)
        simp only [hxv, hb]; simp; omega

end Proofs.XorMath




open Std.Do Proofs.Cpp Proofs.Cpp.Gen Proofs.XorMath

namespace Proofs.Cpp.XorBasis

theorem bit_u64 (x : UInt64) (b : Int) (h0 : 0 ≤ b) (h : b < 64) :
    (decide (((x >>> (UInt64.ofInt b)) &&& (1 : UInt64)) ≠ (0 : UInt64))) = x.toNat.testBit b.toNat := by
  have hb : (UInt64.ofInt b).toNat = b.toNat := by
    simp only [UInt64.ofInt, UInt64.toNat_ofNat']
    rw [Int.emod_eq_of_lt h0 (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [Nat.testBit_eq_decide_div_mod_eq]
  congr 1
  apply propext
  rw [ne_eq, ← UInt64.toNat_inj, UInt64.toNat_and, UInt64.toNat_shiftRight, hb]
  simp only [UInt64.toNat_ofNat, UInt64.toNat_zero]
  rw [Nat.mod_eq_of_lt (by omega : b.toNat < 64), Nat.shiftRight_eq_div_pow]
  rw [show (1 : Nat) % 2 ^ 64 = 1 by decide, show (0 : Nat) % 2 ^ 64 = 0 by decide, Nat.and_one_is_mod]
  omega


theorem rangeDown_cursor {a b cur : Int} {pref suff : List Int} (h : rangeDown a b = pref ++ cur :: suff) :
    cur = b - pref.length ∧ pref.length < (b - a + 1).toNat := by
  have hl : pref.length < (rangeDown a b).length := by rw [h]; simp
  have e := congrArg (fun l => l[pref.length]?) h
  simp only [List.getElem?_append_right (Nat.le_refl pref.length), Nat.sub_self, List.getElem?_cons_zero] at e
  simp only [rangeDown, List.length_map, List.length_range] at e hl
  rw [List.getElem?_map, List.getElem?_range hl] at e
  simp at e
  exact ⟨by omega, hl⟩

/-- The basis entries as natural numbers. -/
def bvOf (st : cp.XorBasis (B : Int)) (i : Nat) : Nat := st.b_[i]!.toNat

structure BInv (B : Nat) (L : List Nat) (st : cp.XorBasis (B : Int)) : Prop where
  hB : B ≤ 64
  sz : st.b_.size = B
  ech : Echelon (bvOf st) B
  span : ∀ v, InSpan (gens (bvOf st) B) v ↔ InSpan L v
  rank : st.rank_ = (((List.range B).filter (fun i => bvOf st i ≠ 0)).length : Int)

/-- One loop position: the bit test and the entry read at `cur = B - 1 - d`. -/
theorem pos_facts {B : Nat} (hB : B ≤ 64) {cur : Int} {pref suff : List Int}
    (hr : rangeDown 0 ((B : Int) - 1) = pref ++ cur :: suff) (x : UInt64) (b : Array UInt64) :
    pref.length < B ∧ cur.toNat = B - pref.length - 1 ∧ 0 ≤ cur ∧
    (decide (((x >>> (UInt64.ofInt cur)) &&& (1 : UInt64)) ≠ (0 : UInt64))) = x.toNat.testBit (B - pref.length - 1) ∧
    (get b cur).toNat = b[B - pref.length - 1]!.toNat := by
  obtain ⟨hc, hl⟩ := rangeDown_cursor hr
  have hl' : pref.length < B := by omega
  have hcn : cur.toNat = B - pref.length - 1 := by omega
  refine ⟨hl', hcn, by omega, ?_, by simp [get, hcn]⟩
  rw [bit_u64 x cur (by omega) (by omega), hcn]

theorem contains_spec (B : Nat) (L : List Nat) (st : cp.XorBasis (B : Int)) (hI : BInv B L st) (x : UInt64)
    (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.XorBasis.contains st x
    ⦃⇓ r c => ⌜(r = true ↔ InSpan L x.toNat) ∧ c = t0 + 1 + B⌝⦄ := by
  mvcgen [cp.XorBasis.contains]
  case inv1 =>
    exact ⇓⟨xs, z⟩ c => ⌜redFrom (bvOf st) (B - xs.prefix.length) z.toNat = redFrom (bvOf st) B x.toNat ∧
      c = t0 + 1 + xs.prefix.length⌝
  case vc1.step.isTrue =>
    rename_i s0 h0 b0 pref cur suff hr b s hinv hbit x'
    obtain ⟨hlt, hcn, hc0, hb1, hb2⟩ := pos_facts hI.hB hr b st.b_
    obtain ⟨hred, hc⟩ := hinv
    rw [hb1] at hbit
    refine ⟨?_, by simp at hc ⊢; omega⟩
    simp only [List.length_append, List.length_singleton, x', b0, UInt64.toNat_xor, hb2]
    rw [← hred, show B - pref.length = (B - (pref.length + 1)) + 1 by omega]
    simp only [redFrom, step, show B - (pref.length + 1) = B - pref.length - 1 by omega, hbit, if_true, bvOf,
      Nat.add_sub_cancel]
  case vc2.step.isFalse =>
    rename_i s0 h0 b0 pref cur suff hr b s hinv hbit
    obtain ⟨hlt, hcn, hc0, hb1, hb2⟩ := pos_facts hI.hB hr b st.b_
    obtain ⟨hred, hc⟩ := hinv
    rw [hb1] at hbit
    refine ⟨?_, by simp at hc ⊢; omega⟩
    simp only [List.length_append, List.length_singleton]
    rw [← hred, show B - pref.length = (B - (pref.length + 1)) + 1 by omega]
    simp only [redFrom, step, show B - (pref.length + 1) = B - pref.length - 1 by omega]
    simp at hbit; simp [hbit]
  case vc3.pre =>
    exact ⟨by simp, by simp; omega⟩
  case vc4.post.success =>
    rename_i s0 h0 b0 r s hinv
    obtain ⟨hred, hc⟩ := hinv
    have hlen : (rangeDown 0 ((B : Int) - 1)).length = B := by simp [rangeDown]
    simp only [hlen, Nat.sub_self, redFrom] at hred hc
    refine ⟨?_, by omega⟩
    rw [← (hI.span _), ← red_zero_iff hI.ech, ← hred]
    simp only [decide_eq_true_eq]
    constructor
    · intro h; rw [h]; rfl
    · intro h; exact UInt64.toNat_inj.mp (by rw [h]; rfl)
  all_goals simp

theorem max_xor_spec (B : Nat) (L : List Nat) (st : cp.XorBasis (B : Int)) (hI : BInv B L st) (x : UInt64)
    (hx : x.toNat < 2 ^ B) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.XorBasis.max_xor st x
    ⦃⇓ r c => ⌜(∃ w, InSpan L w ∧ r.toNat = x.toNat ^^^ w) ∧ (∀ v, InSpan L v → x.toNat ^^^ v ≤ r.toNat) ∧
      c = t0 + 1 + B⌝⦄ := by
  mvcgen [cp.XorBasis.max_xor]
  case inv1 =>
    exact ⇓⟨xs, z⟩ c => ⌜MX (bvOf st) B x.toNat (B - xs.prefix.length) z.toNat ∧ c = t0 + 1 + xs.prefix.length⌝
  case vc1.step.isTrue =>
    rename_i s0 h0 b0 pref cur suff hr b s hinv hbit x'
    obtain ⟨hlt, hcn, hc0, hb1, hb2⟩ := pos_facts hI.hB hr b st.b_
    obtain ⟨hM, hc⟩ := hinv
    have hbit' : b.toNat.testBit (B - pref.length - 1) = false := by
      have : ¬ (decide (b >>> UInt64.ofInt cur &&& 1 ≠ 0)) = true := by simpa using hbit
      rw [hb1] at this; simpa using this
    have key := mx_step hI.ech (j := B - pref.length - 1) (by omega)
      (by rw [show B - pref.length - 1 + 1 = B - pref.length by omega]; exact hM)
    refine ⟨?_, by simp at hc ⊢; omega⟩
    simp only [List.length_append, List.length_singleton, x', b0, UInt64.toNat_xor, hb2]
    rw [show B - (pref.length + 1) = B - pref.length - 1 by omega]
    simpa [mstep, hbit', bvOf] using key
  case vc2.step.isFalse =>
    rename_i s0 h0 b0 pref cur suff hr b s hinv hbit
    obtain ⟨hlt, hcn, hc0, hb1, hb2⟩ := pos_facts hI.hB hr b st.b_
    obtain ⟨hM, hc⟩ := hinv
    have hbit' : b.toNat.testBit (B - pref.length - 1) = true := by
      have : (decide (b >>> UInt64.ofInt cur &&& 1 ≠ 0)) = true := by simpa using hbit
      rw [hb1] at this; exact this
    have key := mx_step hI.ech (j := B - pref.length - 1) (by omega)
      (by rw [show B - pref.length - 1 + 1 = B - pref.length by omega]; exact hM)
    refine ⟨?_, by simp at hc ⊢; omega⟩
    simp only [List.length_append, List.length_singleton]
    rw [show B - (pref.length + 1) = B - pref.length - 1 by omega]
    simpa [mstep, hbit'] using key
  case vc3.pre =>
    exact ⟨by simpa using mx_start hI.ech hx, by simp; omega⟩
  case vc4.post.success =>
    rename_i s0 h0 b0 r s hinv
    obtain ⟨⟨⟨w, hw, hr⟩, hopt⟩, hc⟩ := hinv
    have hlen : (rangeDown 0 ((B : Int) - 1)).length = B := by simp [rangeDown]
    simp only [hlen, Nat.sub_self, Nat.pow_zero, Nat.div_one] at hr hopt hc
    exact ⟨⟨w, (hI.span w).mp hw, hr⟩, fun v hv => hopt v ((hI.span v).mpr hv), by omega⟩
  all_goals simp

theorem span_append_of_mem {L : List Nat} {x : Nat} (hx : InSpan L x) (v : Nat) :
    InSpan (L ++ [x]) v ↔ InSpan L v := by
  constructor
  · intro h; refine InSpan.mono (fun g hg => ?_) h
    rcases List.mem_append.mp hg with hg | hg
    · exact InSpan.gen hg
    · simp at hg; rw [hg]; exact hx
  · exact InSpan.mono (fun g hg => InSpan.gen (List.mem_append_left _ hg))

theorem countP_range_update (n i : Nat) (hi : i < n) (p q : Nat → Bool) (hpq : ∀ k, k ≠ i → q k = p k)
    (hp : p i = false) (hq : q i = true) : (List.range n).countP q = (List.range n).countP p + 1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.countP_append, List.countP_append]
    by_cases e : i = n
    · subst e
      have : (List.range i).countP q = (List.range i).countP p := by
        apply List.countP_congr; intro k hk; simp at hk; rw [hpq k (by omega)]
      simp [this, hp, hq]
    · rw [ih (by omega)]; simp [hpq n (Ne.symm e)]; omega

theorem basis_insert {B : Nat} {L : List Nat} {st : cp.XorBasis (B : Int)} (hI : BInv B L st) {i : Nat} (hi : i < B)
    (hz : bvOf st i = 0) (c : UInt64) (hcb : c.toNat.testBit i = true) (hcl : c.toNat < 2 ^ (i + 1))
    {x w : Nat} (hw : InSpan L w) (hc : c.toNat = x ^^^ w) :
    ¬ InSpan L x ∧ BInv B (L ++ [x]) ⟨set st.b_ (i : Int) c, st.rank_ + 1⟩ := by
  have hiS : (i : Int).toNat < st.b_.size := by rw [hI.sz]; simpa using hi
  have hbv : ∀ k, bvOf (B := B) ⟨set st.b_ (i : Int) c, st.rank_ + 1⟩ k = if k = i then c.toNat else bvOf st k := by
    intro k; simp only [bvOf]; rw [getElemBang_set _ _ _ _ hiS]; simp only [Int.toNat_natCast]; split <;> rfl
  have hwG : InSpan (gens (bvOf st) B) w := (hI.span w).mpr hw
  refine ⟨fun hx => ?_, ⟨hI.hB, by simp [set, hI.sz], fun k hk => ?_, fun v => ?_, ?_⟩⟩
  · have hcG : InSpan (gens (bvOf st) B) c.toNat := by rw [hc]; exact ((hI.span x).mpr hx).xor hwG
    exact echelon_top hI.ech hi hcG hcl hcb hz
  · rw [hbv]; split
    · rename_i e; subst e; right; exact ⟨hcb, hcl⟩
    · exact hI.ech k hk
  · -- generators of the new basis lie in the span of `L ++ [x]` and back
    have hsub : ∀ v, InSpan L v → InSpan (L ++ [x]) v :=
      fun v h => InSpan.mono (fun g hg => InSpan.gen (List.mem_append_left _ hg)) h
    have hxL : InSpan (L ++ [x]) x := InSpan.gen (by simp)
    have hold : ∀ k, k < B → InSpan (gens (bvOf (B := B) ⟨set st.b_ (i : Int) c, st.rank_ + 1⟩) B) (bvOf st k) := by
      intro k hk
      by_cases e : k = i
      · rw [e, hz]; exact InSpan.zero
      · have : bvOf st k = bvOf (B := B) ⟨set st.b_ (i : Int) c, st.rank_ + 1⟩ k := by rw [hbv, if_neg e]
        rw [this]; exact InSpan.gen (by simp [gens]; exact ⟨k, hk, rfl⟩)
    have hcN : InSpan (gens (bvOf (B := B) ⟨set st.b_ (i : Int) c, st.rank_ + 1⟩) B) c.toNat := by
      have : c.toNat = bvOf (B := B) ⟨set st.b_ (i : Int) c, st.rank_ + 1⟩ i := by rw [hbv, if_pos rfl]
      rw [this]; exact InSpan.gen (by simp [gens]; exact ⟨i, hi, rfl⟩)
    have hOld : ∀ u, InSpan (gens (bvOf st) B) u →
        InSpan (gens (bvOf (B := B) ⟨set st.b_ (i : Int) c, st.rank_ + 1⟩) B) u := by
      intro u hu; refine InSpan.mono (fun g hg => ?_) hu
      simp only [gens, List.mem_map, List.mem_range] at hg; obtain ⟨k, hk, rfl⟩ := hg; exact hold k hk
    constructor
    · intro h; refine InSpan.mono (fun g hg => ?_) h
      simp only [gens, List.mem_map, List.mem_range] at hg; obtain ⟨k, hk, rfl⟩ := hg
      rw [hbv]; split
      · rw [hc]; exact hxL.xor (hsub w hw)
      · exact hsub _ ((hI.span _).mp (InSpan.gen (by simp [gens]; exact ⟨k, hk, rfl⟩)))
    · intro h; refine InSpan.mono (fun g hg => ?_) h
      rcases List.mem_append.mp hg with hg | hg
      · exact hOld g ((hI.span g).mpr (InSpan.gen hg))
      · simp at hg; rw [hg]
        have : x = c.toNat ^^^ w := by rw [hc, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
        rw [this]; exact hcN.xor (hOld w hwG)
  · simp only
    have hc0 : c.toNat ≠ 0 := by intro h; rw [h] at hcb; simp at hcb
    have h := countP_range_update B i hi (fun k => decide (bvOf st k ≠ 0))
      (fun k => decide (bvOf (B := B) ⟨set st.b_ (i : Int) c, st.rank_ + 1⟩ k ≠ 0))
      (fun k hk => by simp only [hbv, if_neg hk]) (by simp [hz]) (by simp [hbv, hc0])
    rw [← List.countP_eq_length_filter, h, hI.rank, ← List.countP_eq_length_filter]
    push_cast; rfl

theorem lt_of_bit_clear {a i : Nat} (h : a < 2 ^ (i + 1)) (hb : a.testBit i = false) : a < 2 ^ i := by
  apply Nat.lt_pow_two_of_testBit; intro k hk
  by_cases e : k = i
  · rw [e]; exact hb
  · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by omega) (by omega)))

theorem xor_top_lt {a b i : Nat} (ha : a < 2 ^ (i + 1)) (hb : b < 2 ^ (i + 1)) (hai : a.testBit i = true)
    (hbi : b.testBit i = true) : a ^^^ b < 2 ^ i :=
  lt_of_bit_clear (Nat.xor_lt_two_pow ha hb) (by rw [Nat.testBit_xor, hai, hbi]; rfl)

theorem insert_spec (B : Nat) (L : List Nat) (st : cp.XorBasis (B : Int)) (hI : BInv B L st) (x : UInt64)
    (hx : x.toNat < 2 ^ B) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.XorBasis.insert st x
    ⦃⇓ r c => ⌜(r.1 = true ↔ ¬ InSpan L x.toNat) ∧ BInv B (L ++ [x.toNat]) r.2 ∧ c ≤ t0 + 1 + B⌝⦄ := by
  mvcgen [cp.XorBasis.insert]
  case inv1 =>
    exact ⇓⟨xs, z⟩ c => ⌜((z.1 = none ∧ z.2.1 = st.b_ ∧ z.2.2.1 = st.rank_ ∧
        (∃ w, InSpan L w ∧ z.2.2.2.toNat = x.toNat ^^^ w) ∧ z.2.2.2.toNat < 2 ^ (B - xs.prefix.length)) ∨
      (∃ st', z.1 = some (true, st') ∧ ¬ InSpan L x.toNat ∧ BInv B (L ++ [x.toNat]) st' ∧ xs.suffix = [])) ∧
      c ≤ t0 + 1 + xs.prefix.length⌝
  case vc1.step.isTrue.isTrue =>
    rename_i s0 h0 b0 r0 pref cur suff hr b S1 B1 S2 R1 X s hinv hbit hz B' R'
    obtain ⟨⟨hn, hB1, hR1, ⟨w, hw, hX⟩, hXl⟩ | ⟨st', hs, -, -, hsuf⟩, hc⟩ := hinv
    · obtain ⟨hlt, hcn, hc0, hb1, hb2⟩ := pos_facts hI.hB hr b.2.2.2 st.b_
      simp only [X, S1, S2] at hbit hX hXl
      rw [hb1] at hbit
      simp only [B1, S1, hB1, decide_eq_true_eq] at hz
      have hz' : bvOf st (B - pref.length - 1) = 0 := by
        have := congrArg UInt64.toNat hz; rw [hb2] at this; simpa [bvOf] using this
      have hXl' : b.2.2.2.toNat < 2 ^ (B - pref.length - 1 + 1) := by
        rw [show B - pref.length - 1 + 1 = B - pref.length by omega]; exact hXl
      obtain ⟨hnot, hbas⟩ := basis_insert hI (by omega) hz' b.2.2.2 hbit hXl' hw hX
      have hcI : cur = ((B - pref.length - 1 : Nat) : Int) := by omega
      have hlen : (rangeDown 0 ((B : Int) - 1)).length = B := by simp [rangeDown]
      have hc' : s ≤ t0 + 1 + pref.length := hc
      refine ⟨Or.inr ⟨_, rfl, hnot, ?_, rfl⟩, by simp only [hlen]; omega⟩
      simp only [B', R', B1, R1, S1, S2, hB1, hR1, X, hcI]; exact hbas
    · simp at hsuf
  case vc2.step.isTrue.isFalse =>
    rename_i s0 h0 b0 r0 pref cur suff hr b S1 B1 S2 R1 X s hinv hbit hnz X'
    obtain ⟨⟨hn, hB1, hR1, ⟨w, hw, hX⟩, hXl⟩ | ⟨st', hs, -, -, hsuf⟩, hc⟩ := hinv
    · obtain ⟨hlt, hcn, hc0, hb1, hb2⟩ := pos_facts hI.hB hr b.2.2.2 st.b_
      simp only [X, S1, S2] at hbit hX hXl
      rw [hb1] at hbit
      simp only [B1, S1, hB1, decide_eq_true_eq] at hnz
      have hnz' : bvOf st (B - pref.length - 1) ≠ 0 := by
        intro h0; apply hnz; apply UInt64.toNat_inj.mp; rw [hb2]; simpa [bvOf] using h0
      obtain ⟨hgb, hgl⟩ : (bvOf st (B - pref.length - 1)).testBit (B - pref.length - 1) = true ∧
          bvOf st (B - pref.length - 1) < 2 ^ (B - pref.length - 1 + 1) := by
        rcases hI.ech (B - pref.length - 1) (by omega) with h | h
        · exact absurd h hnz'
        · exact h
      have hXl' : b.2.2.2.toNat < 2 ^ (B - pref.length - 1 + 1) := by
        rw [show B - pref.length - 1 + 1 = B - pref.length by omega]; exact hXl
      have hgS : InSpan L (bvOf st (B - pref.length - 1)) :=
        (hI.span _).mp (InSpan.gen (by simp [gens]; exact ⟨B - pref.length - 1, by omega, rfl⟩))
      have hc' : s ≤ t0 + 1 + pref.length := hc
      refine ⟨Or.inl ⟨rfl, hB1, hR1, ⟨w ^^^ bvOf st (B - pref.length - 1), hw.xor hgS, ?_⟩, ?_⟩, by simp; omega⟩
      · simp only [X', X, S1, S2, B1, hB1, UInt64.toNat_xor, hb2, hX, Nat.xor_assoc]; rfl
      · simp only [X', X, S1, S2, B1, hB1, UInt64.toNat_xor, hb2, List.length_append, List.length_singleton]
        rw [show B - (pref.length + 1) = B - pref.length - 1 by omega]
        exact xor_top_lt hXl' hgl hbit hgb
    · simp at hsuf
  case vc3.step.isFalse =>
    rename_i s0 h0 b0 r0 pref cur suff hr b S1 B1 S2 R1 X s hinv hbit
    obtain ⟨⟨hn, hB1, hR1, ⟨w, hw, hX⟩, hXl⟩ | ⟨st', hs, -, -, hsuf⟩, hc⟩ := hinv
    · obtain ⟨hlt, hcn, hc0, hb1, hb2⟩ := pos_facts hI.hB hr b.2.2.2 st.b_
      simp only [X, S1, S2] at hbit hX hXl
      have hbit' : b.2.2.2.toNat.testBit (B - pref.length - 1) = false := by
        have : ¬ (decide (b.2.2.2 >>> UInt64.ofInt cur &&& 1 ≠ 0)) = true := hbit
        rw [hb1] at this; simpa using this
      have hXl' : b.2.2.2.toNat < 2 ^ (B - pref.length - 1 + 1) := by
        rw [show B - pref.length - 1 + 1 = B - pref.length by omega]; exact hXl
      have hc' : s ≤ t0 + 1 + pref.length := hc
      refine ⟨Or.inl ⟨by simp, hB1, hR1, ⟨w, hw, hX⟩, ?_⟩, by simp; omega⟩
      simp only [List.length_append, List.length_singleton]
      rw [show B - (pref.length + 1) = B - pref.length - 1 by omega]
      exact lt_of_bit_clear hXl' hbit'
    · simp at hsuf
  case vc4.pre =>
    exact ⟨Or.inl ⟨rfl, rfl, rfl, ⟨0, InSpan.zero, by simp⟩, by simpa using hx⟩, by simp; omega⟩
  case vc5.post.success.h_1 =>
    rename_i s0 h0 b0 r0 r rr S1 B1 S2 R1 a hx' s hinv
    obtain ⟨⟨hn, -⟩ | ⟨st', hs, hnot, hbas, -⟩, hc⟩ := hinv
    · have : r.1 = some a := hx'; rw [this] at hn; simp at hn
    · have : r.1 = some a := hx'; rw [this] at hs; simp at hs
      have hlen : (rangeDown 0 ((B : Int) - 1)).length = B := by simp [rangeDown]
      simp only [hlen] at hc
      rw [hs]; exact ⟨by simpa using hnot, hbas, by omega⟩
  case vc6.post.success.h_2 =>
    rename_i s0 h0 b0 r0 r rr S1 B1 S2 R1 hx' s hinv
    obtain ⟨⟨hn, hB1, hR1, ⟨w, hw, hX⟩, hXl⟩ | ⟨st', hs, -, -, -⟩, hc⟩ := hinv
    · have hlen : (rangeDown 0 ((B : Int) - 1)).length = B := by simp [rangeDown]
      simp only [hlen, Nat.sub_self, Nat.pow_zero] at hXl hc
      have hx0 : x.toNat = w := by
        have : r.2.2.2.toNat = 0 := by omega
        rw [this] at hX
        have := congrArg (· ^^^ w) hX; simpa [Nat.xor_assoc] using this.symm
      have hxS : InSpan L x.toNat := by rw [hx0]; exact hw
      refine ⟨by simpa using hxS, ?_, by omega⟩
      simp only [B1, R1, S1, S2, hB1, hR1]
      exact ⟨hI.hB, hI.sz, hI.ech, fun v => (hI.span v).trans (span_append_of_mem hxS v).symm, hI.rank⟩
    · have : r.1 = none := hx'; rw [this] at hs; simp at hs
  all_goals simp

theorem init_spec (B : Nat) (hB : B ≤ 64) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.XorBasis.init (B := (B : Int))
    ⦃⇓ r c => ⌜BInv B [] r ∧ c = t0 + 1 + B⌝⦄ := by
  mvcgen [cp.XorBasis.init]
  rename_i s0 h0 t1 A
  have hz : ∀ i, bvOf (B := B) ⟨A, 0⟩ i = 0 := by
    intro i; simp only [bvOf, A, t1, replicate, Int.toNat_natCast]
    by_cases h : i < B
    · rw [getElem!_pos (Array.replicate B (0 : UInt64)) i (by simpa using h)]; simp
    · rw [getElem!_neg (Array.replicate B (0 : UInt64)) i (by simpa using h)]; rfl
  refine ⟨⟨hB, by simp [A, t1, replicate], fun i _ => Or.inl (hz i), fun v => ?_, ?_⟩, by simp [t1]; omega⟩
  · constructor
    · intro h; induction h with
      | zero => exact InSpan.zero
      | step _ hg ih =>
        simp only [gens, List.mem_map, List.mem_range] at hg
        obtain ⟨i, -, rfl⟩ := hg; rw [hz i, Nat.xor_zero]; exact ih
    · intro h; induction h with
      | zero => exact InSpan.zero
      | step _ hg => simp at hg
  · simp only [hz]; simp

theorem rank_spec (B : Nat) (L : List Nat) (st : cp.XorBasis (B : Int)) (hI : BInv B L st) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.XorBasis.rank st
    ⦃⇓ r c => ⌜r = (((List.range B).filter (fun i => bvOf st i ≠ 0)).length : Int) ∧ c = t0 + 1⌝⦄ := by
  mvcgen [cp.XorBasis.rank]
  exact ⟨hI.rank, by omega⟩

/-- The rank is the dimension: the nonzero entries have distinct highest bits (so they are independent) and span
the inserted values. -/
theorem rank_dim (B : Nat) (L : List Nat) (st : cp.XorBasis (B : Int)) (hI : BInv B L st) :
    let E := ((List.range B).filter (fun i => bvOf st i ≠ 0)).map (bvOf st)
    (E.length : Int) = st.rank_ ∧ (∀ v, InSpan E v ↔ InSpan L v) ∧
    (∀ i < B, bvOf st i ≠ 0 → (bvOf st i).testBit i = true ∧ bvOf st i < 2 ^ (i + 1)) := by
  intro E
  refine ⟨by simp [E, hI.rank], fun v => ?_, fun i hi h => ?_⟩
  · rw [← hI.span v]
    constructor
    · intro h; refine InSpan.mono (fun g hg => ?_) h
      simp only [E, List.mem_map, List.mem_filter, List.mem_range] at hg
      obtain ⟨i, ⟨hi, -⟩, rfl⟩ := hg; exact InSpan.gen (by simp [gens]; exact ⟨i, hi, rfl⟩)
    · intro h; refine InSpan.mono (fun g hg => ?_) h
      simp only [gens, List.mem_map, List.mem_range] at hg
      obtain ⟨i, hi, rfl⟩ := hg
      by_cases hz : bvOf st i = 0
      · rw [hz]; exact InSpan.zero
      · exact InSpan.gen (by simp only [E, List.mem_map, List.mem_filter, List.mem_range]; exact ⟨i, ⟨hi, by simpa using hz⟩, rfl⟩)
  · rcases hI.ech i hi with h0 | h1
    · exact absurd h0 h
    · exact h1

end Proofs.Cpp.XorBasis
