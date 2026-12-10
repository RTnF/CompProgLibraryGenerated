import Proofs.Cpp.Gen.DivisorTransform
import Proofs.Math.DivisorMath
import Proofs.Cpp.Sieve
import Proofs.Cpp.BitwiseConvolution
import Proofs.Cpp.SegmentTree

/-! # Sums over divisors and multiples (library/number_theory/divisor_transform.hpp)

`z` maps `T` into a commutative ring (`Rep`, with the valid values `V`). `Val`: the vector holds the values of a function
on `1 .. n`; `Mix`: during the pass for one prime, the new values `G` where `Done`, the old values `F` elsewhere. The
passes add one prime to the set of `Proofs.DivisorMath.Zd` / `Zm`. -/

open Std.Do Proofs.Cpp Proofs.Cpp.Gen Proofs.DivisorMath Proofs.Cpp.BitwiseConvolution
open scoped Classical

namespace Proofs.Cpp.DivisorTransform

variable {T : Type} [Inhabited T] [_root_.Add T] [Sub T] [Mul T]
variable {R : Type} [CommRing R]

/-- `b` holds `F 1 .. F n`, and `e` at the position 0. -/
def Val (V : T → Prop) (z : T → R) (n : Nat) (e : T) (b : Array T) (F : Nat → R) : Prop :=
  b.size = n + 1 ∧ b[0]! = e ∧ ∀ m, 1 ≤ m → m ≤ n → V b[m]! ∧ z b[m]! = F m

def Mix (V : T → Prop) (z : T → R) (n : Nat) (e : T) (b : Array T) (D : Nat → Prop) (F G : Nat → R) : Prop :=
  b.size = n + 1 ∧ b[0]! = e ∧ ∀ m, 1 ≤ m → m ≤ n → V b[m]! ∧ z b[m]! = if D m then G m else F m

section Passes

variable {V : T → Prop} {z : T → R} {n : Nat} {e : T} {b : Array T} {F G : Nat → R} {p k h : Nat}

theorem mix_init {D : Nat → Prop} (hv : Val V z n e b F) (hD : ∀ m, 1 ≤ m → m ≤ n → D m → G m = F m) :
    Mix V z n e b D F G := by
  refine ⟨hv.1, hv.2.1, fun m h1 h2 => ?_⟩
  obtain ⟨a1, a2⟩ := hv.2.2 m h1 h2
  refine ⟨a1, ?_⟩
  split
  · next c => rw [a2, hD m h1 h2 c]
  · exact a2

theorem mix_done {D : Nat → Prop} (hm : Mix V z n e b D F G) (hD : ∀ m, 1 ≤ m → m ≤ n → ¬ D m → G m = F m) :
    Val V z n e b G := by
  refine ⟨hm.1, hm.2.1, fun m h1 h2 => ?_⟩
  obtain ⟨a1, a2⟩ := hm.2.2 m h1 h2
  refine ⟨a1, ?_⟩
  by_cases c : D m
  · rw [if_pos c] at a2; exact a2
  · rw [if_neg c] at a2; rw [a2, hD m h1 h2 c]

theorem mix_step {D D' : Nat → Prop} (hm : Mix V z n e b D F G) {x : Nat} (h1 : 1 ≤ x) (h2 : x ≤ n) {xI : Int}
    (ex : xI = x) {v : T} (hv : V v ∧ z v = G x) (hx : D' x)
    (hD : ∀ m, 1 ≤ m → m ≤ n → m ≠ x → (D' m ↔ D m) ∨ G m = F m) : Mix V z n e (set b xI v) D' F G := by
  subst ex
  have hs : ∀ m, (set b (x : Int) v)[m]! = if m = x then v else b[m]! := fun m => by
    rw [getElemBang_set _ _ _ _ (by rw [hm.1]; simpa using h2)]; simp
  refine ⟨by simp [hm.1], by rw [hs, if_neg (by omega)]; exact hm.2.1, fun m a1 a2 => ?_⟩
  rw [hs]
  by_cases c : m = x
  · rw [if_pos c, c, if_pos hx]; exact hv
  · rw [if_neg c]
    obtain ⟨b1, b2⟩ := hm.2.2 m a1 a2
    refine ⟨b1, ?_⟩
    rw [b2]
    rcases hD m a1 a2 c with d | d
    · rw [if_congr d rfl rfl]
    · rw [d, ite_self, ite_self]

theorem div_le_bound (hp : 0 < p) (hh : h = n / p) (hk : k ≤ h) : k * p ≤ n := by
  subst hh
  exact (Nat.mul_le_mul_right p hk).trans (Nat.div_mul_le_self n p)

theorem dvd_bound (hp : 0 < p) (hh : h = n / p) {m : Nat} (hm : m ≤ n) (hd : p ∣ m) : m / p ≤ h := by
  subst hh; exact Nat.div_le_div_right hm

theorem mul_div_self' (hp : 0 < p) {m : Nat} (hd : p ∣ m) : m / p * p = m := Nat.div_mul_cancel hd

/-- divisor_zeta: after `k` positions. -/
def DUp (p k m : Nat) : Prop := p ∣ m ∧ m / p ≤ k
/-- divisor_mobius: the positions above `k`. -/
def DDown (p k m : Nat) : Prop := p ∣ m ∧ k < m / p

theorem dz_step (hR : Rep V z) (hp : 2 ≤ p) (hh : h = n / p) (hk : k + 1 ≤ h)
    (hG : ∀ m, 1 ≤ m → m ≤ n → G m = F m + if p ∣ m then G (m / p) else 0)
    (hm : Mix V z n e b (DUp p k) F G) {kI pI : Int} (ek : kI = ((k + 1 : Nat) : Int)) (ep : pI = p) :
    Mix V z n e (set b (kI * pI) (get b (kI * pI) + get b kI)) (DUp p (k + 1)) F G := by
  subst ek ep
  have hb := div_le_bound (n := n) (by omega) hh hk
  have hkp : k + 1 ≤ (k + 1) * p := Nat.le_mul_of_pos_right _ (by omega)
  have ex : ((k + 1 : Nat) : Int) * (p : Int) = (((k + 1) * p : Nat) : Int) := by push_cast; ring
  rw [ex]
  simp only [get_eq, Int.toNat_natCast]
  obtain ⟨a1, a2⟩ := hm.2.2 ((k + 1) * p) (by omega) hb
  obtain ⟨b1, b2⟩ := hm.2.2 (k + 1) (by omega) (by omega)
  obtain ⟨c1, c2⟩ := hR.add _ _ a1 b1
  refine mix_step hm (by omega) hb rfl ⟨c1, ?_⟩ ⟨dvd_mul_left _ _, by rw [Nat.mul_div_cancel _ (by omega)]⟩
    (fun m d1 d2 d3 => Or.inl ?_)
  · rw [c2, a2, b2, hG _ (by omega) hb, if_pos (dvd_mul_left _ _), Nat.mul_div_cancel _ (by omega : 0 < p)]
    rw [if_neg (show ¬ DUp p k ((k + 1) * p) from fun c => by
      have := c.2; rw [Nat.mul_div_cancel _ (by omega)] at this; omega)]
    by_cases c : p ∣ k + 1
    · rw [if_pos ⟨c, by have := Nat.div_lt_self (show 0 < k + 1 by omega) (show 1 < p by omega); omega⟩]
    · rw [if_neg (fun c2 => c c2.1), hG (k + 1) (by omega) (by omega), if_neg c, add_zero]
  · unfold DUp
    refine and_congr_right (fun hd => ?_)
    have : m / p ≠ k + 1 := fun c => d3 (by rw [← c, mul_div_self' (by omega) hd])
    omega

theorem dm_step (hR : Rep V z) (hp : 2 ≤ p) (hh : h = n / p) (hk : k + 1 ≤ h)
    (hG : ∀ m, 1 ≤ m → m ≤ n → G m = F m - if p ∣ m then F (m / p) else 0)
    (hm : Mix V z n e b (DDown p (k + 1)) F G) {kI pI : Int} (ek : kI = ((k + 1 : Nat) : Int)) (ep : pI = p) :
    Mix V z n e (set b (kI * pI) (get b (kI * pI) - get b kI)) (DDown p k) F G := by
  subst ek ep
  have hb := div_le_bound (n := n) (by omega) hh hk
  have hkp : k + 1 ≤ (k + 1) * p := Nat.le_mul_of_pos_right _ (by omega)
  have ex : ((k + 1 : Nat) : Int) * (p : Int) = (((k + 1) * p : Nat) : Int) := by push_cast; ring
  rw [ex]
  simp only [get_eq, Int.toNat_natCast]
  obtain ⟨a1, a2⟩ := hm.2.2 ((k + 1) * p) (by omega) hb
  obtain ⟨b1, b2⟩ := hm.2.2 (k + 1) (by omega) (by omega)
  obtain ⟨c1, c2⟩ := hR.sub _ _ a1 b1
  refine mix_step hm (by omega) hb rfl ⟨c1, ?_⟩ ⟨dvd_mul_left _ _, by rw [Nat.mul_div_cancel _ (by omega)]; omega⟩
    (fun m d1 d2 d3 => Or.inl ?_)
  · rw [c2, a2, b2, hG _ (by omega) hb, if_pos (dvd_mul_left _ _), Nat.mul_div_cancel _ (by omega : 0 < p)]
    rw [if_neg (show ¬ DDown p (k + 1) ((k + 1) * p) from fun c => by
      have := c.2; rw [Nat.mul_div_cancel _ (by omega)] at this; omega)]
    rw [if_neg (show ¬ DDown p (k + 1) (k + 1) from fun c => by
      have := c.2; have := Nat.div_le_self (k + 1) p; omega)]
  · unfold DDown
    refine and_congr_right (fun hd => ?_)
    have : m / p ≠ k + 1 := fun c => d3 (by rw [← c, mul_div_self' (by omega) hd])
    omega

theorem mz_step (hR : Rep V z) (hp : 2 ≤ p) (hh : h = n / p) (hk : k + 1 ≤ h)
    (hG : ∀ m, 1 ≤ m → m ≤ n → G m = F m + if m * p ≤ n then G (m * p) else 0)
    (hm : Mix V z n e b (fun m => k + 1 < m) F G) {kI pI : Int} (ek : kI = ((k + 1 : Nat) : Int)) (ep : pI = p) :
    Mix V z n e (set b kI (get b kI + get b (kI * pI))) (fun m => k < m) F G := by
  subst ek ep
  have hb := div_le_bound (n := n) (by omega) hh hk
  have hkp : (k + 1) * 2 ≤ (k + 1) * p := Nat.mul_le_mul_left _ hp
  have ex : ((k + 1 : Nat) : Int) * (p : Int) = (((k + 1) * p : Nat) : Int) := by push_cast; ring
  rw [ex]
  simp only [get_eq, Int.toNat_natCast]
  obtain ⟨a1, a2⟩ := hm.2.2 ((k + 1) * p) (by omega) hb
  obtain ⟨b1, b2⟩ := hm.2.2 (k + 1) (by omega) (by omega)
  obtain ⟨c1, c2⟩ := hR.add _ _ b1 a1
  refine mix_step hm (by omega) (by omega) rfl ⟨c1, ?_⟩ (by omega) (fun m d1 d2 d3 => Or.inl (by omega))
  rw [c2, a2, b2, if_neg (by omega), if_pos (by omega), hG (k + 1) (by omega) (by omega), if_pos hb]

theorem mm_step (hR : Rep V z) (hp : 2 ≤ p) (hh : h = n / p) (hk : k + 1 ≤ h)
    (hG : ∀ m, 1 ≤ m → m ≤ n → G m = F m - if m * p ≤ n then F (m * p) else 0)
    (hm : Mix V z n e b (fun m => m ≤ k) F G) {kI pI : Int} (ek : kI = ((k + 1 : Nat) : Int)) (ep : pI = p) :
    Mix V z n e (set b kI (get b kI - get b (kI * pI))) (fun m => m ≤ k + 1) F G := by
  subst ek ep
  have hb := div_le_bound (n := n) (by omega) hh hk
  have hkp : (k + 1) * 2 ≤ (k + 1) * p := Nat.mul_le_mul_left _ hp
  have ex : ((k + 1 : Nat) : Int) * (p : Int) = (((k + 1) * p : Nat) : Int) := by push_cast; ring
  rw [ex]
  simp only [get_eq, Int.toNat_natCast]
  obtain ⟨a1, a2⟩ := hm.2.2 ((k + 1) * p) (by omega) hb
  obtain ⟨b1, b2⟩ := hm.2.2 (k + 1) (by omega) (by omega)
  obtain ⟨c1, c2⟩ := hR.sub _ _ b1 a1
  refine mix_step hm (by omega) (by omega) rfl ⟨c1, ?_⟩ (by omega) (fun m d1 d2 d3 => Or.inl (by omega))
  rw [c2, a2, b2, if_neg (by omega), if_neg (by omega), hG (k + 1) (by omega) (by omega), if_pos hb]

end Passes

/-! ## The primes -/

/-- The primes of the list `l`. -/
def SL (l : List Int) (q : Nat) : Prop := (q : Int) ∈ l

theorem sl_add (l : List Int) (p : Nat) : SL (l ++ [(p : Int)]) = Adj (SL l) p := by
  funext q
  simp [SL, Adj]

abbrev pb (n : Nat) : List Int := Proofs.Cpp.Sieve.primesBelow (n + 1)

theorem pb_all (n : Nat) : ∀ r, r.Prime → r ≤ n → SL (pb n) r := by
  intro r hr h
  simp only [SL, pb, Proofs.Cpp.Sieve.primesBelow, List.mem_map, List.mem_filter, List.mem_range]
  exact ⟨r, ⟨by omega, by simpa using hr⟩, rfl⟩

/-- The next prime. -/
theorem pb_at {n : Nat} {pref suff : List Int} {cur : Int} (h : pb n = pref ++ cur :: suff) :
    ∃ p : Nat, cur = p ∧ p.Prime ∧ p ≤ n ∧ ¬ SL pref p := by
  have hm : cur ∈ pb n := by rw [h]; simp
  simp only [pb, Proofs.Cpp.Sieve.primesBelow, List.mem_map, List.mem_filter, List.mem_range] at hm
  obtain ⟨p, ⟨h1, h2⟩, rfl⟩ := hm
  refine ⟨p, rfl, by simpa using h2, by omega, fun hp => ?_⟩
  have hn : (pb n).Nodup := by
    refine List.Nodup.map ?_ (List.Nodup.filter _ List.nodup_range)
    intro a b hab; simpa using hab
  rw [h] at hn
  exact (List.nodup_append.mp hn).2.2 _ hp _ List.mem_cons_self rfl

/-- The steps for the primes of `l`. -/
def steps (n : Nat) (l : List Int) : Nat := (l.map (fun p => 1 + n / p.toNat)).sum

theorem steps_snoc (n : Nat) (l : List Int) (p : Nat) : steps n (l ++ [(p : Int)]) = steps n l + (1 + n / p) := by
  simp [steps]

theorem steps_le (n : Nat) : steps n (pb n) ≤ 2 * (n * (3 + 2 * Nat.log2 (Nat.log2 n))) := by
  have h := prime_sum_le n
  have e : steps n (pb n) = ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, (1 + n / p) := by
    have hl : ((List.range (n + 1)).filter (fun p => decide p.Prime)).toFinset = (Finset.Icc 1 n).filter Nat.Prime := by
      ext p
      simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨a, b⟩; exact ⟨⟨b.pos, by omega⟩, b⟩
      · rintro ⟨⟨_, a⟩, b⟩; exact ⟨by omega, b⟩
    rw [← hl, List.sum_toFinset _ (List.Nodup.filter _ List.nodup_range)]
    unfold steps pb Proofs.Cpp.Sieve.primesBelow
    rw [List.map_map]
    rfl
  rw [e]
  have : ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, (1 + n / p) ≤ ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, 2 * (n / p) := by
    refine Finset.sum_le_sum (fun p hp => ?_)
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hp
    have : 1 ≤ n / p := Nat.div_pos (Finset.mem_Icc.mp h1).2 h2.pos
    omega
  rw [← Finset.mul_sum] at this
  omega

theorem pb_len (n : Nat) : (pb n).length ≤ n + 1 := by
  simp only [pb, Proofs.Cpp.Sieve.primesBelow, List.length_map]
  exact (List.length_filter_le _ _).trans (by simp)

theorem div_cast (n p : Nat) : div (n : Int) (p : Int) = ((n / p : Nat) : Int) := rfl

/-- The time of one transform. -/
def tb (n : Nat) : Nat := 7 * n + 7 + 2 * (n * (3 + 2 * Nat.log2 (Nat.log2 n)))

theorem sieve_init (n : Nat) (hb : n < 2 ^ 31 - 2) (m : Int) (hm : m = n) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.Sieve.init m ⦃⇓ S c => ⌜Proofs.Cpp.Sieve.Valid n S ∧ c ≤ t0 + 3 + 5 * n⌝⦄ := by
  subst hm; exact Proofs.Cpp.Sieve.init_spec n (by omega) t0

theorem n_cast {a : Array T} {n : Nat} (hn : a.size = n + 1) : size a - 1 = (n : Int) := by
  simp only [size, hn]; omega

theorem divisor_zeta_spec (V : T → Prop) (z : T → R) (hR : Rep V z) (a : Array T) (n : Nat) (hn : a.size = n + 1)
    (hb : n < 2 ^ 31 - 2) (hV : ∀ i, 1 ≤ i → i ≤ n → V a[i]!) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.divisor_zeta a
    ⦃⇓ r c => ⌜Val V z n a[0]! r (dz n (fun i => z a[i]!)) ∧ c ≤ t0 + tb n⌝⦄ := by
  have hs := fun m h => sieve_init n hb m h
  have hp := fun S h => Proofs.Cpp.Sieve.primes_spec n S h
  mvcgen [cp.divisor_zeta, hs, hp]
  case inv1 =>
    exact ⇓⟨xs, q⟩ c => ⌜Val V z n a[0]! q (Zd (SL xs.prefix) n (fun i => z a[i]!)) ∧ c ≤ t0 + 7 * n + 7 + steps n xs.prefix⌝
  case inv2 =>
    rename_i s0 h0 nI S s1 hS ps s2 hps pref cur suff hr bb s3 hI h
    exact ⇓⟨ys, q⟩ c => ⌜Mix V z n a[0]! q (DUp cur.toNat ys.prefix.length) (Zd (SL pref) n (fun i => z a[i]!)) (Zd (SL (pref ++ [cur])) n (fun i => z a[i]!)) ∧
      c = s3 + 1 + ys.prefix.length⌝
  case vc1.h => exact n_cast hn
  case vc2.h =>
    rename_i h
    exact h.1
  case vc3.step =>
    rename_i s0 h0 nI S s1 hS ps s2 hps pref cur suff hr bb s3 hI h pref2 cur2 suff2 hr2 b2 s4 hJ b3
    obtain ⟨hJ, hc2⟩ := hJ
    dsimp only at hJ hc2
    obtain ⟨p, rfl, hpr, hpl, hpn⟩ := pb_at (hps.1.symm.trans hr)
    have hh : h = ((n / p : Nat) : Int) := by
      show div (size a - 1) (p : Int) = _
      rw [n_cast hn]; rfl
    simp only [Int.toNat_natCast] at *
    have hcur := range_cursor hr2
    have hl := congrArg List.length hr2
    simp only [range_length, List.length_append, List.length_cons] at hl
    have hlt : pref2.length + 1 ≤ n / p := by omega
    have hG : ∀ m, 1 ≤ m → m ≤ n → (Zd (SL (pref ++ [(p : Int)])) n (fun i => z a[i]!)) m = (Zd (SL pref) n (fun i => z a[i]!)) m + if p ∣ m then (Zd (SL (pref ++ [(p : Int)])) n (fun i => z a[i]!)) (m / p) else 0 := fun m _ _ => by
      rw [sl_add]; exact zd_step hpr hpn _ m
    simp only [List.length_append, List.length_singleton]
    exact ⟨dz_step hR hpr.two_le rfl hlt hG hJ (by rw [hcur]; push_cast; ring) rfl, by omega⟩
  case vc4.step.pre =>
    rename_i s0 h0 nI S s1 hS ps s2 hps pref cur suff hr bb s3 hI h
    obtain ⟨hI, hc⟩ := hI
    dsimp only at hI hc
    obtain ⟨p, rfl, hpr, hpl, hpn⟩ := pb_at (hps.1.symm.trans hr)
    have hh : h = ((n / p : Nat) : Int) := by
      show div (size a - 1) (p : Int) = _
      rw [n_cast hn]; rfl
    simp only [Int.toNat_natCast] at *
    have hG : ∀ m, 1 ≤ m → m ≤ n → (Zd (SL (pref ++ [(p : Int)])) n (fun i => z a[i]!)) m = (Zd (SL pref) n (fun i => z a[i]!)) m + if p ∣ m then (Zd (SL (pref ++ [(p : Int)])) n (fun i => z a[i]!)) (m / p) else 0 := fun m _ _ => by
      rw [sl_add]; exact zd_step hpr hpn _ m
    refine ⟨mix_init hI (fun m h1 h2 c => by
      have h3 := Nat.div_pos (Nat.le_of_dvd h1 c.1) hpr.pos
      have h4 : m / p ≤ 0 := c.2
      exact absurd h3 (by rw [Nat.le_zero.mp h4]; exact lt_irrefl 0)), by simp⟩
  case vc5.step.post.success =>
    rename_i s0 h0 nI S s1 hS ps s2 hps pref cur suff hr bb s3 hI h b2 s4 hJ
    obtain ⟨hI, hc⟩ := hI
    dsimp only at hI hc
    obtain ⟨hJ, hc2⟩ := hJ
    obtain ⟨p, rfl, hpr, hpl, hpn⟩ := pb_at (hps.1.symm.trans hr)
    have hh : h = ((n / p : Nat) : Int) := by
      show div (size a - 1) (p : Int) = _
      rw [n_cast hn]; rfl
    simp only [Int.toNat_natCast] at *
    have hrl : (range 1 (h + 1)).length = n / p := by rw [hh]; generalize n / p = w; simp [range_length]
    rw [hrl] at hJ hc2
    have hG : ∀ m, 1 ≤ m → m ≤ n → (Zd (SL (pref ++ [(p : Int)])) n (fun i => z a[i]!)) m = (Zd (SL pref) n (fun i => z a[i]!)) m + if p ∣ m then (Zd (SL (pref ++ [(p : Int)])) n (fun i => z a[i]!)) (m / p) else 0 := fun m _ _ => by
      rw [sl_add]; exact zd_step hpr hpn _ m
    simp only [steps_snoc]
    exact ⟨mix_done hJ (fun m h1 h2 c => by
      rw [hG m h1 h2, if_neg (fun hd => c ⟨hd, dvd_bound hpr.pos rfl h2 hd⟩), add_zero]), by omega⟩
  case vc7.post.success.post.success.pre =>
    rename_i s0 h0 nI S s1 hS ps s2 hps
    have h1 := hS.2
    have h2 := hps.2
    have h3 : ps.toList.length ≤ n + 1 := by rw [hps.1]; exact pb_len n
    simp only [Array.length_toList] at h3
    refine ⟨⟨hn, rfl, fun m h1 h2 => ⟨hV m h1 h2, ?_⟩⟩, ?_⟩
    · rw [zd_none (fun r hr => by simp [SL] at hr) _ h1 h2]
    · simp only [steps, List.map_nil, List.sum_nil]
      omega
  case vc8.post.success.post.success.post.success =>
    rename_i s0 h0 nI S s1 hS ps s2 hps b2 s4 hI
    obtain ⟨hI, hc⟩ := hI
    dsimp only at hI hc
    rw [hps.1] at hI hc
    have h9 : steps n (Proofs.Cpp.Sieve.primesBelow (n + 1)) ≤ 2 * (n * (3 + 2 * Nat.log2 (Nat.log2 n))) := steps_le n
    unfold tb
    refine ⟨⟨hI.1, hI.2.1, fun m h1 h2 => ?_⟩, by omega⟩
    obtain ⟨a1, a2⟩ := hI.2.2 m h1 h2
    exact ⟨a1, by rw [a2, zd_all (pb_all n) _ h1 h2]⟩
  all_goals simp

theorem divisor_mobius_spec (V : T → Prop) (z : T → R) (hR : Rep V z) (a : Array T) (n : Nat) (hn : a.size = n + 1)
    (hb : n < 2 ^ 31 - 2) (hV : ∀ i, 1 ≤ i → i ≤ n → V a[i]!) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.divisor_mobius a
    ⦃⇓ r c => ⌜Val V z n a[0]! r (fun i => z r[i]!) ∧ (∀ m, 1 ≤ m → m ≤ n → dz n (fun i => z r[i]!) m = z a[m]!) ∧ c ≤ t0 + tb n⌝⦄ := by
  have hs := fun m h => sieve_init n hb m h
  have hp := fun S h => Proofs.Cpp.Sieve.primes_spec n S h
  mvcgen [cp.divisor_mobius, hs, hp]
  case inv1 =>
    exact ⇓⟨xs, q⟩ c => ⌜(Val V z n a[0]! q (fun i => z q[i]!) ∧ ∀ m, 1 ≤ m → m ≤ n → Zd (SL xs.prefix) n (fun i => z q[i]!) m = z a[m]!) ∧ c ≤ t0 + 7 * n + 7 + steps n xs.prefix⌝
  case inv2 =>
    rename_i s0 h0 nI S s1 hS ps s2 hps pref cur suff hr bb s3 hI h
    exact ⇓⟨ys, q⟩ c => ⌜Mix V z n a[0]! q (DDown cur.toNat (n / cur.toNat - ys.prefix.length)) (fun i => z bb[i]!) (fun m => z bb[m]! - if cur.toNat ∣ m then z bb[m / cur.toNat]! else 0) ∧
      c = s3 + 1 + ys.prefix.length⌝
  case vc1.h => exact n_cast hn
  case vc2.h =>
    rename_i h
    exact h.1
  case vc3.step =>
    rename_i s0 h0 nI S s1 hS ps s2 hps pref cur suff hr bb s3 hI h pref2 cur2 suff2 hr2 b2 s4 hJ b3
    obtain ⟨hJ, hc2⟩ := hJ
    dsimp only at hJ hc2
    obtain ⟨p, rfl, hpr, hpl, hpn⟩ := pb_at (hps.1.symm.trans hr)
    have hh : h = ((n / p : Nat) : Int) := by
      show div (size a - 1) (p : Int) = _
      rw [n_cast hn]; rfl
    simp only [Int.toNat_natCast] at *
    obtain ⟨hcur, hl⟩ := Proofs.Cpp.SegmentTree.rangeDown_cursor hr2
    have hlt : n / p - (pref2.length + 1) + 1 ≤ n / p := by omega
    rw [show n / p - pref2.length = n / p - (pref2.length + 1) + 1 by omega] at hJ
    have hG : ∀ m, 1 ≤ m → m ≤ n → (fun m => z bb[m]! - if p ∣ m then z bb[m / p]! else 0) m = (fun i => z bb[i]!) m - if p ∣ m then (fun i => z bb[i]!) (m / p) else 0 := fun m _ _ => rfl
    simp only [List.length_append, List.length_singleton]
    exact ⟨dm_step hR hpr.two_le rfl hlt hG hJ (by rw [hcur]; omega) rfl, by omega⟩
  case vc4.step.pre =>
    rename_i s0 h0 nI S s1 hS ps s2 hps pref cur suff hr bb s3 hI h
    obtain ⟨hI, hc⟩ := hI
    dsimp only at hI hc
    obtain ⟨p, rfl, hpr, hpl, hpn⟩ := pb_at (hps.1.symm.trans hr)
    have hh : h = ((n / p : Nat) : Int) := by
      show div (size a - 1) (p : Int) = _
      rw [n_cast hn]; rfl
    simp only [Int.toNat_natCast] at *
    have hG : ∀ m, 1 ≤ m → m ≤ n → (fun m => z bb[m]! - if p ∣ m then z bb[m / p]! else 0) m = (fun i => z bb[i]!) m - if p ∣ m then (fun i => z bb[i]!) (m / p) else 0 := fun m _ _ => rfl
    refine ⟨mix_init hI.1 (fun m h1 h2 c => by
      have h3 := dvd_bound hpr.pos rfl h2 c.1
      have h4 : n / p - 0 < m / p := c.2
      exact absurd h3 (Nat.not_le.mpr h4)), by simp⟩
  case vc5.step.post.success =>
    rename_i s0 h0 nI S s1 hS ps s2 hps pref cur suff hr bb s3 hI h b2 s4 hJ
    obtain ⟨hI, hc⟩ := hI
    dsimp only at hI hc
    obtain ⟨hJ, hc2⟩ := hJ
    obtain ⟨p, rfl, hpr, hpl, hpn⟩ := pb_at (hps.1.symm.trans hr)
    have hh : h = ((n / p : Nat) : Int) := by
      show div (size a - 1) (p : Int) = _
      rw [n_cast hn]; rfl
    simp only [Int.toNat_natCast] at *
    have hrl : (rangeDown 1 h).length = n / p := by rw [hh]; generalize n / p = w; simp [rangeDown]
    rw [hrl] at hJ hc2
    have hG : ∀ m, 1 ≤ m → m ≤ n → (fun m => z bb[m]! - if p ∣ m then z bb[m / p]! else 0) m = (fun i => z bb[i]!) m - if p ∣ m then (fun i => z bb[i]!) (m / p) else 0 := fun m _ _ => rfl
    simp only [steps_snoc]
    have hv := mix_done hJ (fun m h1 h2 c => by
      rw [if_neg (fun hd => c ⟨hd, by have := Nat.div_pos (Nat.le_of_dvd h1 hd) hpr.pos; omega⟩), sub_zero])
    refine ⟨⟨⟨hv.1, hv.2.1, fun m h1 h2 => ⟨(hv.2.2 m h1 h2).1, rfl⟩⟩, fun m h1 h2 => ?_⟩, by omega⟩
    rw [sl_add, zd_mob hpr hpn (fun m h1 h2 => (hv.2.2 m h1 h2).2) h2]
    exact hI.2 m h1 h2
  case vc7.post.success.post.success.pre =>
    rename_i s0 h0 nI S s1 hS ps s2 hps
    have h1 := hS.2
    have h2 := hps.2
    have h3 : ps.toList.length ≤ n + 1 := by rw [hps.1]; exact pb_len n
    simp only [Array.length_toList] at h3
    refine ⟨⟨⟨hn, rfl, fun m h1 h2 => ⟨hV m h1 h2, rfl⟩⟩, fun m h1 h2 => ?_⟩, ?_⟩
    · rw [zd_none (fun r hr => by simp [SL] at hr) _ h1 h2]
    · simp only [steps, List.map_nil, List.sum_nil]
      omega
  case vc8.post.success.post.success.post.success =>
    rename_i s0 h0 nI S s1 hS ps s2 hps b2 s4 hI
    obtain ⟨hI, hc⟩ := hI
    dsimp only at hI hc
    rw [hps.1] at hI hc
    have h9 : steps n (Proofs.Cpp.Sieve.primesBelow (n + 1)) ≤ 2 * (n * (3 + 2 * Nat.log2 (Nat.log2 n))) := steps_le n
    unfold tb
    refine ⟨hI.1, fun m h1 h2 => ?_, by omega⟩
    rw [← hI.2 m h1 h2, zd_all (pb_all n) _ h1 h2]
  all_goals simp

theorem multiple_zeta_spec (V : T → Prop) (z : T → R) (hR : Rep V z) (a : Array T) (n : Nat) (hn : a.size = n + 1)
    (hb : n < 2 ^ 31 - 2) (hV : ∀ i, 1 ≤ i → i ≤ n → V a[i]!) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.multiple_zeta a
    ⦃⇓ r c => ⌜Val V z n a[0]! r (mz n (fun i => z a[i]!)) ∧ c ≤ t0 + tb n⌝⦄ := by
  have hs := fun m h => sieve_init n hb m h
  have hp := fun S h => Proofs.Cpp.Sieve.primes_spec n S h
  mvcgen [cp.multiple_zeta, hs, hp]
  case inv1 =>
    exact ⇓⟨xs, q⟩ c => ⌜Val V z n a[0]! q (Zm (SL xs.prefix) n (fun i => z a[i]!)) ∧ c ≤ t0 + 7 * n + 7 + steps n xs.prefix⌝
  case inv2 =>
    rename_i s0 h0 nI S s1 hS ps s2 hps pref cur suff hr bb s3 hI h
    exact ⇓⟨ys, q⟩ c => ⌜Mix V z n a[0]! q (fun m => n / cur.toNat - ys.prefix.length < m) (Zm (SL pref) n (fun i => z a[i]!)) (Zm (SL (pref ++ [cur])) n (fun i => z a[i]!)) ∧
      c = s3 + 1 + ys.prefix.length⌝
  case vc1.h => exact n_cast hn
  case vc2.h =>
    rename_i h
    exact h.1
  case vc3.step =>
    rename_i s0 h0 nI S s1 hS ps s2 hps pref cur suff hr bb s3 hI h pref2 cur2 suff2 hr2 b2 s4 hJ b3
    obtain ⟨hJ, hc2⟩ := hJ
    dsimp only at hJ hc2
    obtain ⟨p, rfl, hpr, hpl, hpn⟩ := pb_at (hps.1.symm.trans hr)
    have hh : h = ((n / p : Nat) : Int) := by
      show div (size a - 1) (p : Int) = _
      rw [n_cast hn]; rfl
    simp only [Int.toNat_natCast] at *
    obtain ⟨hcur, hl⟩ := Proofs.Cpp.SegmentTree.rangeDown_cursor hr2
    have hlt : n / p - (pref2.length + 1) + 1 ≤ n / p := by omega
    rw [show n / p - pref2.length = n / p - (pref2.length + 1) + 1 by omega] at hJ
    have hG : ∀ m, 1 ≤ m → m ≤ n → (Zm (SL (pref ++ [(p : Int)])) n (fun i => z a[i]!)) m = (Zm (SL pref) n (fun i => z a[i]!)) m + if m * p ≤ n then (Zm (SL (pref ++ [(p : Int)])) n (fun i => z a[i]!)) (m * p) else 0 := fun m h1 _ => by
      rw [sl_add]; exact zm_step hpr hpn _ h1
    simp only [List.length_append, List.length_singleton]
    exact ⟨mz_step hR hpr.two_le rfl hlt hG hJ (by rw [hcur]; omega) rfl, by omega⟩
  case vc4.step.pre =>
    rename_i s0 h0 nI S s1 hS ps s2 hps pref cur suff hr bb s3 hI h
    obtain ⟨hI, hc⟩ := hI
    dsimp only at hI hc
    obtain ⟨p, rfl, hpr, hpl, hpn⟩ := pb_at (hps.1.symm.trans hr)
    have hh : h = ((n / p : Nat) : Int) := by
      show div (size a - 1) (p : Int) = _
      rw [n_cast hn]; rfl
    simp only [Int.toNat_natCast] at *
    have hG : ∀ m, 1 ≤ m → m ≤ n → (Zm (SL (pref ++ [(p : Int)])) n (fun i => z a[i]!)) m = (Zm (SL pref) n (fun i => z a[i]!)) m + if m * p ≤ n then (Zm (SL (pref ++ [(p : Int)])) n (fun i => z a[i]!)) (m * p) else 0 := fun m h1 _ => by
      rw [sl_add]; exact zm_step hpr hpn _ h1
    refine ⟨mix_init hI (fun m h1 h2 c => by
      have c : n / p - 0 < m := c
      rw [hG m h1 h2, if_neg (fun hd => by have := (Nat.le_div_iff_mul_le hpr.pos).mpr hd; omega), add_zero]), by simp⟩
  case vc5.step.post.success =>
    rename_i s0 h0 nI S s1 hS ps s2 hps pref cur suff hr bb s3 hI h b2 s4 hJ
    obtain ⟨hI, hc⟩ := hI
    dsimp only at hI hc
    obtain ⟨hJ, hc2⟩ := hJ
    obtain ⟨p, rfl, hpr, hpl, hpn⟩ := pb_at (hps.1.symm.trans hr)
    have hh : h = ((n / p : Nat) : Int) := by
      show div (size a - 1) (p : Int) = _
      rw [n_cast hn]; rfl
    simp only [Int.toNat_natCast] at *
    have hrl : (rangeDown 1 h).length = n / p := by rw [hh]; generalize n / p = w; simp [rangeDown]
    rw [hrl] at hJ hc2
    have hG : ∀ m, 1 ≤ m → m ≤ n → (Zm (SL (pref ++ [(p : Int)])) n (fun i => z a[i]!)) m = (Zm (SL pref) n (fun i => z a[i]!)) m + if m * p ≤ n then (Zm (SL (pref ++ [(p : Int)])) n (fun i => z a[i]!)) (m * p) else 0 := fun m h1 _ => by
      rw [sl_add]; exact zm_step hpr hpn _ h1
    simp only [steps_snoc]
    exact ⟨mix_done hJ (fun m h1 h2 c => by
      have c : ¬ n / p - n / p < m := c
      omega), by omega⟩
  case vc7.post.success.post.success.pre =>
    rename_i s0 h0 nI S s1 hS ps s2 hps
    have h1 := hS.2
    have h2 := hps.2
    have h3 : ps.toList.length ≤ n + 1 := by rw [hps.1]; exact pb_len n
    simp only [Array.length_toList] at h3
    refine ⟨⟨hn, rfl, fun m h1 h2 => ⟨hV m h1 h2, ?_⟩⟩, ?_⟩
    · rw [zm_none (fun r hr => by simp [SL] at hr) _ h1 h2]
    · simp only [steps, List.map_nil, List.sum_nil]
      omega
  case vc8.post.success.post.success.post.success =>
    rename_i s0 h0 nI S s1 hS ps s2 hps b2 s4 hI
    obtain ⟨hI, hc⟩ := hI
    dsimp only at hI hc
    rw [hps.1] at hI hc
    have h9 : steps n (Proofs.Cpp.Sieve.primesBelow (n + 1)) ≤ 2 * (n * (3 + 2 * Nat.log2 (Nat.log2 n))) := steps_le n
    unfold tb
    refine ⟨⟨hI.1, hI.2.1, fun m h1 h2 => ?_⟩, by omega⟩
    obtain ⟨a1, a2⟩ := hI.2.2 m h1 h2
    exact ⟨a1, by rw [a2, zm_all (pb_all n)]⟩
  all_goals simp

theorem multiple_mobius_spec (V : T → Prop) (z : T → R) (hR : Rep V z) (a : Array T) (n : Nat) (hn : a.size = n + 1)
    (hb : n < 2 ^ 31 - 2) (hV : ∀ i, 1 ≤ i → i ≤ n → V a[i]!) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.multiple_mobius a
    ⦃⇓ r c => ⌜Val V z n a[0]! r (fun i => z r[i]!) ∧ (∀ m, 1 ≤ m → m ≤ n → mz n (fun i => z r[i]!) m = z a[m]!) ∧ c ≤ t0 + tb n⌝⦄ := by
  have hs := fun m h => sieve_init n hb m h
  have hp := fun S h => Proofs.Cpp.Sieve.primes_spec n S h
  mvcgen [cp.multiple_mobius, hs, hp]
  case inv1 =>
    exact ⇓⟨xs, q⟩ c => ⌜(Val V z n a[0]! q (fun i => z q[i]!) ∧ ∀ m, 1 ≤ m → m ≤ n → Zm (SL xs.prefix) n (fun i => z q[i]!) m = z a[m]!) ∧ c ≤ t0 + 7 * n + 7 + steps n xs.prefix⌝
  case inv2 =>
    rename_i s0 h0 nI S s1 hS ps s2 hps pref cur suff hr bb s3 hI h
    exact ⇓⟨ys, q⟩ c => ⌜Mix V z n a[0]! q (fun m => m ≤ ys.prefix.length) (fun i => z bb[i]!) (fun m => z bb[m]! - if m * cur.toNat ≤ n then z bb[m * cur.toNat]! else 0) ∧
      c = s3 + 1 + ys.prefix.length⌝
  case vc1.h => exact n_cast hn
  case vc2.h =>
    rename_i h
    exact h.1
  case vc3.step =>
    rename_i s0 h0 nI S s1 hS ps s2 hps pref cur suff hr bb s3 hI h pref2 cur2 suff2 hr2 b2 s4 hJ b3
    obtain ⟨hJ, hc2⟩ := hJ
    dsimp only at hJ hc2
    obtain ⟨p, rfl, hpr, hpl, hpn⟩ := pb_at (hps.1.symm.trans hr)
    have hh : h = ((n / p : Nat) : Int) := by
      show div (size a - 1) (p : Int) = _
      rw [n_cast hn]; rfl
    simp only [Int.toNat_natCast] at *
    have hcur := range_cursor hr2
    have hl := congrArg List.length hr2
    simp only [range_length, List.length_append, List.length_cons] at hl
    have hlt : pref2.length + 1 ≤ n / p := by omega
    have hG : ∀ m, 1 ≤ m → m ≤ n → (fun m => z bb[m]! - if m * p ≤ n then z bb[m * p]! else 0) m = (fun i => z bb[i]!) m - if m * p ≤ n then (fun i => z bb[i]!) (m * p) else 0 := fun m _ _ => rfl
    simp only [List.length_append, List.length_singleton]
    exact ⟨mm_step hR hpr.two_le rfl hlt hG hJ (by rw [hcur]; push_cast; ring) rfl, by omega⟩
  case vc4.step.pre =>
    rename_i s0 h0 nI S s1 hS ps s2 hps pref cur suff hr bb s3 hI h
    obtain ⟨hI, hc⟩ := hI
    dsimp only at hI hc
    obtain ⟨p, rfl, hpr, hpl, hpn⟩ := pb_at (hps.1.symm.trans hr)
    have hh : h = ((n / p : Nat) : Int) := by
      show div (size a - 1) (p : Int) = _
      rw [n_cast hn]; rfl
    simp only [Int.toNat_natCast] at *
    have hG : ∀ m, 1 ≤ m → m ≤ n → (fun m => z bb[m]! - if m * p ≤ n then z bb[m * p]! else 0) m = (fun i => z bb[i]!) m - if m * p ≤ n then (fun i => z bb[i]!) (m * p) else 0 := fun m _ _ => rfl
    refine ⟨mix_init hI.1 (fun m h1 h2 c => by
      have c : m ≤ 0 := c
      omega), by simp⟩
  case vc5.step.post.success =>
    rename_i s0 h0 nI S s1 hS ps s2 hps pref cur suff hr bb s3 hI h b2 s4 hJ
    obtain ⟨hI, hc⟩ := hI
    dsimp only at hI hc
    obtain ⟨hJ, hc2⟩ := hJ
    obtain ⟨p, rfl, hpr, hpl, hpn⟩ := pb_at (hps.1.symm.trans hr)
    have hh : h = ((n / p : Nat) : Int) := by
      show div (size a - 1) (p : Int) = _
      rw [n_cast hn]; rfl
    simp only [Int.toNat_natCast] at *
    have hrl : (range 1 (h + 1)).length = n / p := by rw [hh]; generalize n / p = w; simp [range_length]
    rw [hrl] at hJ hc2
    have hG : ∀ m, 1 ≤ m → m ≤ n → (fun m => z bb[m]! - if m * p ≤ n then z bb[m * p]! else 0) m = (fun i => z bb[i]!) m - if m * p ≤ n then (fun i => z bb[i]!) (m * p) else 0 := fun m _ _ => rfl
    simp only [steps_snoc]
    have hv := mix_done hJ (fun m h1 h2 c => by
      have c : ¬ m ≤ n / p := c
      rw [if_neg (fun hd => by have := (Nat.le_div_iff_mul_le hpr.pos).mpr hd; omega), sub_zero])
    refine ⟨⟨⟨hv.1, hv.2.1, fun m h1 h2 => ⟨(hv.2.2 m h1 h2).1, rfl⟩⟩, fun m h1 h2 => ?_⟩, by omega⟩
    rw [sl_add, zm_mob hpr hpn (fun m h1 h2 => (hv.2.2 m h1 h2).2) h1]
    exact hI.2 m h1 h2
  case vc7.post.success.post.success.pre =>
    rename_i s0 h0 nI S s1 hS ps s2 hps
    have h1 := hS.2
    have h2 := hps.2
    have h3 : ps.toList.length ≤ n + 1 := by rw [hps.1]; exact pb_len n
    simp only [Array.length_toList] at h3
    refine ⟨⟨⟨hn, rfl, fun m h1 h2 => ⟨hV m h1 h2, rfl⟩⟩, fun m h1 h2 => ?_⟩, ?_⟩
    · rw [zm_none (fun r hr => by simp [SL] at hr) _ h1 h2]
    · simp only [steps, List.map_nil, List.sum_nil]
      omega
  case vc8.post.success.post.success.post.success =>
    rename_i s0 h0 nI S s1 hS ps s2 hps b2 s4 hI
    obtain ⟨hI, hc⟩ := hI
    dsimp only at hI hc
    rw [hps.1] at hI hc
    have h9 : steps n (Proofs.Cpp.Sieve.primesBelow (n + 1)) ≤ 2 * (n * (3 + 2 * Nat.log2 (Nat.log2 n))) := steps_le n
    unfold tb
    refine ⟨hI.1, fun m h1 h2 => ?_, by omega⟩
    rw [← hI.2 m h1 h2, zm_all (pb_all n)]
  all_goals simp

/-- The products up to `k`. -/
def Pr (n : Nat) (fa fb : Array T) (k : Nat) (q : Array T) : Prop :=
  q.size = n + 1 ∧ (∀ j < k, q[j]! = fa[j]! * fb[j]!) ∧ ∀ j, k ≤ j → q[j]! = fa[j]!

theorem pr_step {n k : Nat} {fa fb q : Array T} (h : Pr n fa fb k q) (hk : k < n + 1) :
    Pr n fa fb (k + 1) (set q (k : Int) (get q (k : Int) * get fb (k : Int))) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hs : ∀ m v, (set q (k : Int) v)[m]! = if m = k then v else q[m]! := fun m v => by
    rw [getElemBang_set _ _ _ _ (by rw [h1]; simpa using hk)]; simp
  refine ⟨by simp [h1], fun j hj => ?_, fun j hj => ?_⟩
  · rw [hs]
    by_cases c : j = k
    · rw [if_pos c, get_eq, get_eq, Int.toNat_natCast, h3 k (le_refl _), c]
    · rw [if_neg c]; exact h2 j (by omega)
  · rw [hs, if_neg (by omega)]; exact h3 j (by omega)

theorem gcd_convolution_spec (V : T → Prop) (z : T → R) (hR : Rep V z) (a b : Array T) (n : Nat) (hn : a.size = n + 1)
    (hn2 : b.size = n + 1) (hb : n < 2 ^ 31 - 2) (hV : ∀ i, 1 ≤ i → i ≤ n → V a[i]!) (hV2 : ∀ i, 1 ≤ i → i ≤ n → V b[i]!)
    (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.gcd_convolution a b
    ⦃⇓ r c => ⌜Val V z n (a[0]! * b[0]!) r
        (fun m => pairSum n (fun i => z a[i]!) (fun i => z b[i]!) (fun u v => Nat.gcd u v = m)) ∧
      c ≤ t0 + 3 * tb n + n + 2⌝⦄ := by
  have hz := fun (a : Array T) (hn : a.size = n + 1) hV => multiple_zeta_spec V z hR a n hn hb hV
  have hm := fun (a : Array T) (hn : a.size = n + 1) hV => multiple_mobius_spec V z hR a n hn hb hV
  mvcgen [cp.gcd_convolution, hz, hm]
  case inv1 =>
    rename_i s0 h0 len r1 s1 hA r2 s2 hB
    exact ⇓⟨xs, q⟩ c => ⌜Pr n r1 r2 xs.prefix.length q ∧ c ≤ t0 + 1 + 2 * tb n + xs.prefix.length⌝
  case vc5.step =>
    rename_i s0 h0 len r1 s1 hA r2 s2 hB pref cur suff hr q s3 hJ fa2
    obtain ⟨hJ, hc⟩ := hJ
    dsimp only at hJ hc
    have hcur : cur = pref.length := by simpa using range_cursor hr
    have hl := congrArg List.length hr
    simp only [range_length, List.length_append, List.length_cons, len, size, hn] at hl
    subst hcur
    simp only [List.length_append, List.length_singleton]
    exact ⟨pr_step hJ (by omega), by omega⟩
  case vc6.post.success.post.success.pre =>
    rename_i s0 h0 len r1 s1 hA r2 s2 hB
    exact ⟨⟨hA.1.1, fun j hj => by simp at hj, fun j _ => rfl⟩, by have := hA.2; have := hB.2; simp only [List.length_nil]; omega⟩
  case vc8 =>
    rename_i s0 h0 len r1 s1 hA r2 s2 hB r3
    intro s h
    exact h.1.1
  case vc9 =>
    rename_i s0 h0 len r1 s1 hA r2 s2 hB r3
    intro s h i h1 h2
    obtain ⟨h, -⟩ := h
    dsimp only at h
    rw [show (range 0 len).length = n + 1 by simp [range_length, len, size, hn]] at h
    rw [h.2.1 i (by omega)]
    exact (hR.mul _ _).1
  case vc7.post.success.post.success.post.success.post.success =>
    rename_i s0 h0 len r1 s1 hA r2 s2 hB r3 s3 hJ r4 s4
    intro g1 g2 g3
    obtain ⟨hJ, hc⟩ := hJ
    dsimp only at hJ hc
    rw [show (range 0 len).length = n + 1 by simp [range_length, len, size, hn]] at hJ hc
    refine ⟨⟨g1.1, ?_, fun m h1 h2 => ⟨(g1.2.2 m h1 h2).1, ?_⟩⟩, by omega⟩
    · rw [g1.2.1, hJ.2.1 0 (by omega), hA.1.2.1, hB.1.2.1]
    · refine mz_inj (n := n) (f := fun i => z r4[i]!)
        (g := fun m => pairSum n (fun i => z a[i]!) (fun i => z b[i]!) (fun u v => Nat.gcd u v = m)) (fun m h1 h2 => ?_) m h1 h2
      rw [g2 m h1 h2, hJ.2.1 m (by omega), (hR.mul _ _).2, (hA.1.2.2 m h1 h2).2, (hB.1.2.2 m h1 h2).2, gcd_conv ]
  all_goals simp

theorem lcm_convolution_spec (V : T → Prop) (z : T → R) (hR : Rep V z) (a b : Array T) (n : Nat) (hn : a.size = n + 1)
    (hn2 : b.size = n + 1) (hb : n < 2 ^ 31 - 2) (hV : ∀ i, 1 ≤ i → i ≤ n → V a[i]!) (hV2 : ∀ i, 1 ≤ i → i ≤ n → V b[i]!)
    (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.lcm_convolution a b
    ⦃⇓ r c => ⌜Val V z n (a[0]! * b[0]!) r
        (fun m => pairSum n (fun i => z a[i]!) (fun i => z b[i]!) (fun u v => Nat.lcm u v = m)) ∧
      c ≤ t0 + 3 * tb n + n + 2⌝⦄ := by
  have hz := fun (a : Array T) (hn : a.size = n + 1) hV => divisor_zeta_spec V z hR a n hn hb hV
  have hm := fun (a : Array T) (hn : a.size = n + 1) hV => divisor_mobius_spec V z hR a n hn hb hV
  mvcgen [cp.lcm_convolution, hz, hm]
  case inv1 =>
    rename_i s0 h0 len r1 s1 hA r2 s2 hB
    exact ⇓⟨xs, q⟩ c => ⌜Pr n r1 r2 xs.prefix.length q ∧ c ≤ t0 + 1 + 2 * tb n + xs.prefix.length⌝
  case vc5.step =>
    rename_i s0 h0 len r1 s1 hA r2 s2 hB pref cur suff hr q s3 hJ fa2
    obtain ⟨hJ, hc⟩ := hJ
    dsimp only at hJ hc
    have hcur : cur = pref.length := by simpa using range_cursor hr
    have hl := congrArg List.length hr
    simp only [range_length, List.length_append, List.length_cons, len, size, hn] at hl
    subst hcur
    simp only [List.length_append, List.length_singleton]
    exact ⟨pr_step hJ (by omega), by omega⟩
  case vc6.post.success.post.success.pre =>
    rename_i s0 h0 len r1 s1 hA r2 s2 hB
    exact ⟨⟨hA.1.1, fun j hj => by simp at hj, fun j _ => rfl⟩, by have := hA.2; have := hB.2; simp only [List.length_nil]; omega⟩
  case vc8 =>
    rename_i s0 h0 len r1 s1 hA r2 s2 hB r3
    intro s h
    exact h.1.1
  case vc9 =>
    rename_i s0 h0 len r1 s1 hA r2 s2 hB r3
    intro s h i h1 h2
    obtain ⟨h, -⟩ := h
    dsimp only at h
    rw [show (range 0 len).length = n + 1 by simp [range_length, len, size, hn]] at h
    rw [h.2.1 i (by omega)]
    exact (hR.mul _ _).1
  case vc7.post.success.post.success.post.success.post.success =>
    rename_i s0 h0 len r1 s1 hA r2 s2 hB r3 s3 hJ r4 s4
    intro g1 g2 g3
    obtain ⟨hJ, hc⟩ := hJ
    dsimp only at hJ hc
    rw [show (range 0 len).length = n + 1 by simp [range_length, len, size, hn]] at hJ hc
    refine ⟨⟨g1.1, ?_, fun m h1 h2 => ⟨(g1.2.2 m h1 h2).1, ?_⟩⟩, by omega⟩
    · rw [g1.2.1, hJ.2.1 0 (by omega), hA.1.2.1, hB.1.2.1]
    · refine dz_inj (n := n) (f := fun i => z r4[i]!)
        (g := fun m => pairSum n (fun i => z a[i]!) (fun i => z b[i]!) (fun u v => Nat.lcm u v = m)) (fun m h1 h2 => ?_) m h1 h2
      rw [g2 m h1 h2, hJ.2.1 m (by omega), (hR.mul _ _).2, (hA.1.2.2 m h1 h2).2, (hB.1.2.2 m h1 h2).2, lcm_conv _ _ h1 h2]
  all_goals simp

/-! ## Inverse to each other -/

/-- `divisor_mobius` undoes `divisor_zeta`: a sequence is determined by its sums over the divisors. -/
theorem divisor_unique {n : Nat} {f g : Nat → R} (h : ∀ m, 1 ≤ m → m ≤ n → dz n f m = dz n g m) :
    ∀ m, 1 ≤ m → m ≤ n → f m = g m := dz_inj h

/-- The same for the multiples. -/
theorem multiple_unique {n : Nat} {f g : Nat → R} (h : ∀ m, 1 ≤ m → m ≤ n → mz n f m = mz n g m) :
    ∀ m, 1 ≤ m → m ≤ n → f m = g m := mz_inj h

/-! ## Instances -/

/-- `T = Int`. -/
theorem gcd_convolution_int (a b : Array Int) (n : Nat) (hn : a.size = n + 1) (hn2 : b.size = n + 1)
    (hb : n < 2 ^ 31 - 2) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.gcd_convolution a b
    ⦃⇓ r c => ⌜r.size = n + 1 ∧ (∀ m, 1 ≤ m → m ≤ n →
        r[m]! = pairSum n (fun i => a[i]!) (fun i => b[i]!) (fun u v => Nat.gcd u v = m)) ∧
      c ≤ t0 + 3 * tb n + n + 2⌝⦄ := by
  have h := gcd_convolution_spec (fun _ => True) id rep_int a b n hn hn2 hb (fun _ _ _ => trivial) (fun _ _ _ => trivial) t0
  mvcgen [h]
  exact fun h1 h2 => ⟨h1.1, fun m a b => (h1.2.2 m a b).2, h2⟩

end Proofs.Cpp.DivisorTransform
