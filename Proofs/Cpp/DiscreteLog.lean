import Proofs.Math.DiscreteLogMath
import Proofs.Cpp.Gen.DiscreteLog
import Proofs.Cpp.Lib.Basic
import Proofs.Cpp.SortUtil

open Std.Do Proofs.Cpp Proofs.Cpp.Gen Proofs.DiscreteLogMath

/-! `discrete_log` (library/number_theory/discrete_log.hpp)

The smallest `k ≥ 0` with `x^k ≡ y (mod m)` by baby-step giant-step, for any `x` (not necessarily coprime to `m`). -/

namespace Proofs.Cpp.DiscreteLog

theorem emod_pow (b m : Int) (k : Nat) : (b % m) ^ k % m = b ^ k % m := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, Int.mul_emod, ih, Int.emod_emod, ← Int.mul_emod]

theorem pow_split (b : Int) (E : Nat) : b ^ E = (if E % 2 = 1 then b else 1) * (b * b) ^ (E / 2) := by
  have h : E = 2 * (E / 2) + E % 2 := (Nat.div_add_mod E 2).symm
  conv_lhs => rw [h, pow_add, pow_mul, sq]
  rcases Nat.mod_two_eq_zero_or_one E with h0 | h1
  · rw [h0]; simp
  · rw [h1, pow_one, mul_comm]; simp

theorem step_eq (r b m : Int) (E : Nat) :
    (if E % 2 = 1 then r * b % m else r) * (b * b % m) ^ (E / 2) % m = r * b ^ E % m := by
  rw [Int.mul_emod, emod_pow, ← Int.mul_emod, pow_split b E]
  split
  · rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod, mul_assoc]
  · simp

theorem mod_eq (a b : Int) (ha : 0 ≤ a) : Cpp.mod a b = a % b := by
  simp only [Cpp.mod]; rw [Int.tmod_eq_emod_of_nonneg ha]

theorem div_eq (a b : Int) (ha : 0 ≤ a) : Cpp.div a b = a / b := by
  simp only [Cpp.div]; rw [Int.tdiv_eq_ediv_of_nonneg ha]

/-- `discrete_log_pow(x, e, m) = x^e mod m` in `bitWidth e + 2` steps. -/
theorem pow_spec (x e m : Int) (hx : 0 ≤ x) (he : 0 ≤ e) (he2 : e < 2 ^ 62) (hm : 1 ≤ m) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.discrete_log_pow x e m
    ⦃⇓ r c => ⌜r = x ^ e.toNat % m ∧ c = t0 + 2 + bitWidth e.toNat⌝⦄ := by
  mvcgen [cp.discrete_log_pow]
  case inv =>
    exact ⟨fun ⟨e', r, b⟩ c => ⌜0 ≤ e' ∧ 0 ≤ r ∧ r < m ∧ 0 ≤ b ∧ r * b ^ e'.toNat % m = x ^ e.toNat % m ∧
        c + bitWidth e'.toNat = t0 + 1 + bitWidth e.toNat⌝,
      fun ⟨_, r, _⟩ c => ⌜r = x ^ e.toNat % m ∧ c = t0 + 2 + bitWidth e.toNat⌝,
      fun ⟨e', _, _⟩ => e'.toNat⟩
  case vc2.step.isTrue =>
    rename_i b0 _ _ _ _ s hinv hg
    rcases b0 with ⟨e', r, b⟩
    simp +zetaDelta only at *
    obtain ⟨h1, h2, h2', h3, h4, h5⟩ := hinv
    have : e' = 0 := by simp at hg; omega
    subst this
    simp at h4 h5
    refine ⟨?_, by omega⟩
    rw [← h4, Int.emod_eq_of_lt h2 h2']
  case vc5.pre =>
    rename_i s0 h0 r0
    simp +zetaDelta only [fuel, mod_eq 1 m (by omega)]
    refine ⟨⟨he, Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega), hx, ?_, by omega⟩, by omega⟩
    rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod, one_mul]
  case vc3.step.isFalse.isTrue =>
    rename_i b0 _ _ _ _ s hinv hg jp hp _ _ _
    clear jp
    rcases b0 with ⟨e', r, b⟩
    simp +zetaDelta only at *
    obtain ⟨h1, h2, h2', h3, h4, h5⟩ := hinv
    have hpos : 0 < e' := by simp at hg; omega
    have key := step_eq r b m e'.toNat
    have hbw := bitWidth_div_two e'.toNat (by omega)
    have hd : (e' / 2).toNat = e'.toNat / 2 := by omega
    try simp only [fuel]
    have hp' : e'.toNat % 2 = 1 := by simp only [decide_eq_true_eq] at hp; rw [mod_eq _ _ h1] at hp; omega
    rw [if_pos hp'] at key
    rw [mod_eq _ _ (by positivity), mod_eq _ _ (by positivity), div_eq _ _ h1, hd]
    refine ⟨⟨by omega, Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega),
      Int.emod_nonneg _ (by omega), by rw [key, h4], by omega⟩, by omega⟩
  case vc4.step.isFalse.isFalse =>
    rename_i b0 _ _ _ _ s hinv hg jp hp _ _
    clear jp
    rcases b0 with ⟨e', r, b⟩
    simp +zetaDelta only at *
    obtain ⟨h1, h2, h2', h3, h4, h5⟩ := hinv
    have hpos : 0 < e' := by simp at hg; omega
    have key := step_eq r b m e'.toNat
    have hbw := bitWidth_div_two e'.toNat (by omega)
    have hd : (e' / 2).toNat = e'.toNat / 2 := by omega
    try simp only [fuel]
    have hp' : ¬ e'.toNat % 2 = 1 := by simp only [decide_eq_true_eq] at hp; rw [mod_eq _ _ h1] at hp; omega
    rw [if_neg hp'] at key
    rw [mod_eq _ _ (by positivity), div_eq _ _ h1, hd]
    refine ⟨⟨by omega, h2, h2', Int.emod_nonneg _ (by omega), by rw [key, h4], by omega⟩, by omega⟩
  case vc6.post.success =>
    rename_i r0 _ _ _ hd
    rcases r0 with ⟨e', r, b⟩
    exact hd

theorem pow_wp (x e m : Int) (hx : 0 ≤ x) (he : 0 ≤ e) (he2 : e < 2 ^ 62) (hm : 1 ≤ m) {Q : PostCond Int PS} :
    ⦃fun t => Q.1 (x ^ e.toNat % m) (t + 2 + bitWidth e.toNat)⦄ cp.discrete_log_pow x e m ⦃Q⦄ := by
  have W := wp_of_triple (Q := Q) (fun t0 => pow_spec x e m hx he he2 hm t0)
  apply Triple.iff.mpr
  intro s hs
  apply (Triple.iff.mp W) s
  intro r t' ⟨hE, ht'⟩
  rw [hE, ht']
  exact hs

/-- `std::lower_bound` on a strictly increasing array: the elements before the index are below the key, the rest
are not. -/
theorem lb_props (u : Array Int) (hs : u.toList.Pairwise (· < ·)) (key : Int) :
    0 ≤ lowerBound u key ∧ (lowerBound u key).toNat ≤ u.size ∧
    (∀ i, i < (lowerBound u key).toNat → u[i]! < key) ∧
    (∀ i, (lowerBound u key).toNat ≤ i → i < u.size → key ≤ u[i]!) := by
  have hle : u.toList.findIdx (fun a => !decide (a < key)) ≤ u.toList.length := List.findIdx_le_length
  simp only [Array.length_toList] at hle
  have e : (lowerBound u key).toNat = u.toList.findIdx (fun a => !decide (a < key)) := by simp [lowerBound]
  refine ⟨by simp [lowerBound], by omega, ?_, ?_⟩
  · intro i hi
    rw [e] at hi
    have := List.not_of_lt_findIdx (p := fun a => !decide (a < key)) (xs := u.toList) (i := i) hi
    rw [getElem!_pos u i (by omega)]
    simpa using this
  · intro i hi hiu
    rw [e] at hi
    set f := u.toList.findIdx (fun a => !decide (a < key)) with hf
    have hlt : f < u.toList.length := by simp; omega
    have hk := List.findIdx_getElem (w := hlt)
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not, not_lt] at hk
    have hkf : key ≤ u[f]! := by rw [getElem!_pos u f (by simpa using hlt)]; simpa using hk
    rcases Nat.lt_or_eq_of_le hi with h | h
    · exact le_of_lt (lt_of_le_of_lt hkf (Proofs.Cpp.SortUtil.strict_idx u hs f i h hiu))
    · rw [← h]; exact hkf

/-- The baby-step table: sorted keys `(y x^j mod m) * 2^16 + j` for `j < s`. -/
structure Table (baby : Array Int) (x y m : Int) (s : Nat) : Prop where
  size : baby.size = s
  sorted : baby.toList.Pairwise (· < ·)
  mem : ∀ e, e ∈ baby.toList ↔ ∃ j, j < s ∧ e = vj x y m j * 65536 + j

theorem table_lookup {baby : Array Int} {x y m : Int} {s : Nat} (T : Table baby x y m s) (hs : s < 65536)
    (hm : 1 ≤ m) (g lo e : Int) (hlo : lo = lowerBound baby ((g + 1) * 65536)) (he : e = baby[(lo - 1).toNat]!) :
    ((lo > 0 ∧ e / 65536 = g) → ∃ j' : Nat, e % 65536 = (j' : Int) ∧ j' < s ∧ vj x y m j' = g ∧
        ∀ j, j < s → vj x y m j = g → j ≤ j') ∧
    (¬ (lo > 0 ∧ e / 65536 = g) → ∀ j, j < s → vj x y m j ≠ g) := by
  obtain ⟨L1, L2, L3, L4⟩ := lb_props baby T.sorted ((g + 1) * 65536)
  rw [← hlo] at L1 L2 L3 L4
  generalize hL : lo.toNat = L at *
  have hL1 : (lo - 1).toNat = L - 1 := by omega
  rw [hL1] at he
  clear hL1
  have vnn : ∀ j, 0 ≤ vj x y m j := fun j => Int.emod_nonneg _ (by omega)
  -- an index holding the key of `j`
  have idx_of : ∀ j, j < s → ∃ i, i < baby.size ∧ baby[i]! = vj x y m j * 65536 + j := by
    intro j hj
    obtain ⟨i, hi, hbi⟩ := List.getElem_of_mem ((T.mem _).mpr ⟨j, hj, rfl⟩)
    simp only [Array.length_toList] at hi
    exact ⟨i, hi, by rw [getElem!_pos baby i hi]; simpa using hbi⟩
  -- the key of `j` with value `g` is at an index below `lo`
  have below : ∀ j, j < s → vj x y m j = g → ∃ i, i < lo.toNat ∧ baby[i]! = g * 65536 + j := by
    intro j hj hv
    obtain ⟨i, hi, hbi⟩ := idx_of j hj
    refine ⟨i, ?_, by rw [hbi, hv]⟩
    apply Classical.byContradiction; intro hc
    have := L4 i (by omega) hi
    rw [hbi, hv] at this; omega
  have hlo_le : L ≤ baby.size := L2
  have e_mem : 0 < lo → ∃ j', j' < s ∧ e = vj x y m j' * 65536 + j' := by
    intro hlo
    apply (T.mem e).mp
    rw [he, getElem!_pos baby _ (by omega)]
    exact Array.getElem_mem_toList _
  have e_ge : ∀ j, j < s → vj x y m j = g → g * 65536 + j ≤ e := by
    intro j hj hv
    obtain ⟨i, hi, hbi⟩ := below j hj hv
    rw [← hbi, he]
    rcases Nat.lt_or_eq_of_le (show i ≤ L - 1 by omega) with h | h
    · exact le_of_lt (Proofs.Cpp.SortUtil.strict_idx baby T.sorted i _ h (by omega))
    · rw [h]
  constructor
  · rintro ⟨hlo, hg⟩
    obtain ⟨j', hj', he'⟩ := e_mem hlo
    have hv : vj x y m j' = g := by have := vnn j'; rw [he'] at hg; omega
    refine ⟨j', by rw [he']; have := vnn j'; omega, hj', hv, fun j hj hvj => ?_⟩
    have := e_ge j hj hvj
    rw [he', hv] at this; omega
  · intro hn j hj hv
    apply hn
    obtain ⟨i, hi, hbi⟩ := below j hj hv
    have hlo : 0 < lo := by clear e_mem idx_of below e_ge hn; omega
    refine ⟨hlo, ?_⟩
    have h1 := e_ge j hj hv
    have h2 : e < (g + 1) * 65536 := by rw [he]; exact L3 (L - 1) (by clear e_mem idx_of below e_ge hn; omega)
    clear e_mem idx_of below e_ge hn
    omega

theorem table_nonneg {baby : Array Int} {x y m : Int} {s : Nat} (T : Table baby x y m s) (hm : 1 ≤ m) (i : Nat) :
    0 ≤ baby[i]! := by
  by_cases hi : i < baby.size
  · rw [getElem!_pos baby i hi]
    obtain ⟨j, _, e⟩ := (T.mem _).mp (Array.getElem_mem_toList (xs := baby) hi)
    rw [e]; have : 0 ≤ vj x y m j := Int.emod_nonneg _ (by omega)
    omega
  · rw [getElem!_neg baby i hi]; rfl

theorem g_step (x m : Int) (hm : 1 ≤ m) (a t : Nat) : Cpp.mod (pw x m a * (x ^ t % m)) m = pw x m (a + t) := by
  have h1 : 0 ≤ pw x m a := Int.emod_nonneg _ (by omega)
  have h2 : 0 ≤ x ^ t % m := Int.emod_nonneg _ (by omega)
  rw [mod_eq _ _ (Int.mul_nonneg h1 h2), pw_add']

def Res (x y m r : Int) : Prop :=
  (r = -1 ∧ ∀ k, pw x m k ≠ y) ∨ (0 ≤ r ∧ pw x m r.toNat = y ∧ ∀ k, k < r.toNat → pw x m k ≠ y)

theorem gstep_facts {x m : Int} {S : Nat} (hm : 1 ≤ m) {pref suff : List Int} {cur : Int}
    (hr : range 1 ((S : Int) + 1) = pref ++ cur :: suff) (g g' : Int) (hg : g = pw x m (32 + pref.length * S))
    (hg' : g' = Cpp.mod (g * (x ^ (S : Int).toNat % m)) m) :
    cur = 1 + pref.length ∧ pref.length < S ∧ g' = pw x m (32 + (pref.length + 1) * S) := by
  have h1 := range_cursor hr
  have h2 := range_prefix_length hr
  refine ⟨h1, by omega, ?_⟩
  rw [hg', hg, Int.toNat_natCast, g_step x m hm, Nat.add_mul, Nat.one_mul, Nat.add_assoc]

theorem cond_iff {baby : Array Int} {x y m : Int} {S : Nat} (T : Table baby x y m S) (hm : 1 ≤ m) (lo g : Int) :
    ((decide (lo > 0) && decide (Cpp.div (Cpp.get baby (lo - 1)) 65536 = g)) = true) ↔
      (lo > 0 ∧ baby[(lo - 1).toNat]! / 65536 = g) := by
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  unfold Cpp.get
  rw [div_eq _ _ (table_nonneg T hm _)]

theorem match_facts {baby : Array Int} {x y m : Int} {S : Nat} (T : Table baby x y m S) (hS1 : 1 ≤ S)
    (hS2 : S < 65536) (hm : 1 ≤ m) {pref suff : List Int} {cur : Int}
    (hr : range 1 ((S : Int) + 1) = pref ++ cur :: suff)
    (g g' lo k : Int) (hg : g = pw x m (32 + pref.length * S)) (hg' : g' = Cpp.mod (g * (x ^ (S : Int).toNat % m)) m)
    (hlo : lo = lowerBound baby ((g' + 1) * 65536))
    (hk : k = 32 + cur * (S : Int) - Cpp.mod (Cpp.get baby (lo - 1)) 65536)
    (hc : (decide (lo > 0) && decide (Cpp.div (Cpp.get baby (lo - 1)) 65536 = g')) = true) :
    ∃ j', j' < S ∧ vj x y m j' = pw x m (32 + (pref.length + 1) * S) ∧
      (∀ j, j < S → vj x y m j = pw x m (32 + (pref.length + 1) * S) → j ≤ j') ∧
      0 ≤ k ∧ k.toNat = 32 + (pref.length + 1) * S - j' ∧ 32 < k.toNat ∧ k < 2 ^ 62 := by
  obtain ⟨hcur, hL, hgs⟩ := gstep_facts hm hr g g' hg hg'
  rw [cond_iff T hm] at hc
  obtain ⟨j', hj'e, hj's, hv, hmax⟩ := (table_lookup T hS2 hm g' lo _ hlo rfl).1 hc
  rw [hgs] at hv hmax
  have hmod : Cpp.mod (Cpp.get baby (lo - 1)) 65536 = (j' : Int) := by
    simp only [Cpp.get]; rw [mod_eq _ _ (table_nonneg T hm _), hj'e]
  have hm1 : S ≤ (pref.length + 1) * S := Nat.le_mul_of_pos_left S (by omega)
  have hm2 : (pref.length + 1) * S ≤ S * S := Nat.mul_le_mul_right S (by omega)
  have hSS : S * S < 2 ^ 32 := by have := Nat.mul_lt_mul'' hS2 hS2; omega
  have hck : cur * (S : Int) = (((pref.length + 1) * S : Nat) : Int) := by rw [hcur]; push_cast; ring
  rw [hmod, hck] at hk
  refine ⟨j', hj's, hv, hmax, by omega, by omega, by omega, by omega⟩

theorem nomatch_facts {baby : Array Int} {x y m : Int} {S : Nat} (T : Table baby x y m S)
    (hS2 : S < 65536) (hm : 1 ≤ m) {pref suff : List Int} {cur : Int}
    (hr : range 1 ((S : Int) + 1) = pref ++ cur :: suff)
    (g g' lo : Int) (hg : g = pw x m (32 + pref.length * S)) (hg' : g' = Cpp.mod (g * (x ^ (S : Int).toNat % m)) m)
    (hlo : lo = lowerBound baby ((g' + 1) * 65536))
    (hc : ¬ (decide (lo > 0) && decide (Cpp.div (Cpp.get baby (lo - 1)) 65536 = g')) = true) :
    ∀ j, j < S → vj x y m j ≠ pw x m (32 + (pref.length + 1) * S) := by
  obtain ⟨hcur, hL, hgs⟩ := gstep_facts hm hr g g' hg hg'
  rw [cond_iff T hm] at hc
  have := (table_lookup T hS2 hm g' lo _ hlo rfl).2 hc
  rw [hgs] at this
  exact this

theorem giant_spec (baby : Array Int) (x y m s p : Int) (S : Nat) (hS : s = S) (hS1 : 1 ≤ S) (hS2 : S < 65536)
    (hx : 0 ≤ x) (hm : 1 ≤ m) (hm2 : m < 2 ^ 31) (hms : m ≤ (S * S : Nat))
    (T : Table baby x y m S) (hp : p = pw x m 32) (hlow : ∀ k, k ≤ 32 → pw x m k ≠ y) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.discrete_log_giant baby x y m s p
    ⦃⇓ r c => ⌜Res x y m r ∧ c ≤ t0 + 54 + S * (Nat.log2 S + 2)⌝⦄ := by
  subst hS
  have hsz := T.size
  have hbS : bitWidth S ≤ 16 := bitWidth_lt_pow S 16 (by omega)
  have hSS : S * S < 2 ^ 32 := by
    have := Nat.mul_lt_mul'' hS2 hS2; omega
  obtain ⟨P, hP1, hPm, hper⟩ := periodic_int x m hx hm hm2
  have h62 : (S : Int) < 2 ^ 62 := by omega
  have h0S : (0 : Int) ≤ S := by omega
  mvcgen -trivial [cp.discrete_log_giant, pow_wp]
  case inv1 =>
    exact ⇓⟨xs, (ret, g)⟩ c => ⌜(ret = none ∧ g = pw x m (32 + xs.prefix.length * S) ∧
        (∀ i j, 1 ≤ i → i ≤ xs.prefix.length → j < S → vj x y m j ≠ pw x m (32 + i * S)) ∧
        c ≤ t0 + 3 + bitWidth S + xs.prefix.length * (Nat.log2 S + 2)) ∨
      (∃ r, ret = some r ∧ Res x y m r ∧ xs.suffix = [] ∧ c ≤ t0 + 54 + S * (Nat.log2 S + 2))⌝
  case vc12.pre =>
    rename_i s0 hs0 sv xsv
    left
    refine ⟨rfl, by simp [hp], fun i j h1 h2 => by simp at h2; omega, ?_⟩
    simp +zetaDelta only [List.length_nil, Nat.zero_mul, Nat.add_zero, Int.toNat_natCast]
    omega
  case vc6.he =>
    rename_i st h0 s1 xs pref cur suff hr b g s hinv g' lo hc k
    rcases b with ⟨ret, g0⟩
    rcases hinv with ⟨hret, hg, hno, htime⟩ | ⟨r, _, _, hsuf, _⟩
    · dsimp only at hg hno htime
      obtain ⟨j', _, _, _, h1, _⟩ := match_facts T hS1 hS2 hm hr g0 g' lo k hg rfl rfl rfl hc
      exact h1
    · simp at hsuf
  case vc7.he2 =>
    rename_i st h0 s1 xs pref cur suff hr b g s hinv g' lo hc k
    rcases b with ⟨ret, g0⟩
    rcases hinv with ⟨hret, hg, hno, htime⟩ | ⟨r, _, _, hsuf, _⟩
    · dsimp only at hg hno htime
      obtain ⟨j', _, _, _, _, _, _, h1⟩ := match_facts T hS1 hS2 hm hr g0 g' lo k hg rfl rfl rfl hc
      exact h1
    · simp at hsuf
  case vc9.step.isTrue.isTrue =>
    rename_i st h0 s1 xs pref cur suff hr b g s hinv g' lo hc k hver
    rcases b with ⟨ret, g0⟩
    rcases hinv with ⟨hret, hg, hno, htime⟩ | ⟨r, _, _, hsuf, _⟩
    · dsimp only at hg hno htime
      obtain ⟨j', hj', hv, hmax, hk0, hkn, hk32, hk62⟩ := match_facts T hS1 hS2 hm hr g0 g' lo k hg rfl rfl rfl hc
      obtain ⟨hcur, hL, -⟩ := gstep_facts hm hr g0 g' hg rfl
      simp only [decide_eq_true_eq] at hver
      right
      refine ⟨k, rfl, Or.inr ⟨hk0, hver, ?_⟩, rfl, ?_⟩
      · rw [hkn]
        exact giant_min (i := pref.length + 1) hS1 (by omega) (by omega) hj'
          (fun i j h1 h2 h3 => hno i j h1 (by omega) h3) hmax hlow
      · have hbk : bitWidth k.toNat ≤ 33 := bitWidth_lt_pow _ 33 (by have := Nat.mul_le_mul_right S (show pref.length + 1 ≤ S by omega); omega)
        have := Nat.mul_le_mul_right (Nat.log2 S + 2) (show pref.length + 1 ≤ S by omega)
        rw [hsz]
        simp only [Nat.add_mul, Nat.one_mul] at this
        omega
    · simp at hsuf
  case vc10.step.isTrue.isFalse =>
    rename_i st h0 s1 xs pref cur suff hr b g s hinv g' lo hc k hver
    rcases b with ⟨ret, g0⟩
    rcases hinv with ⟨hret, hg, hno, htime⟩ | ⟨r, _, _, hsuf, _⟩
    · dsimp only at hg hno htime
      obtain ⟨j', hj', hv, hmax, hk0, hkn, hk32, hk62⟩ := match_facts T hS1 hS2 hm hr g0 g' lo k hg rfl rfl rfl hc
      obtain ⟨hcur, hL, -⟩ := gstep_facts hm hr g0 g' hg rfl
      simp only [decide_eq_true_eq] at hver
      right
      refine ⟨-1, rfl, Or.inl ⟨rfl, fun K hK => ?_⟩, rfl, ?_⟩
      · by_cases hK32 : K ≤ 32
        · exact hlow K hK32 hK
        · apply hver
          have := giant_sol (s := S) hper hP1 (by omega) hK (i := pref.length + 1) (by omega) hj' hv
          rw [← hkn] at this
          exact this
      · have hbk : bitWidth k.toNat ≤ 33 := bitWidth_lt_pow _ 33 (by have := Nat.mul_le_mul_right S (show pref.length + 1 ≤ S by omega); omega)
        have := Nat.mul_le_mul_right (Nat.log2 S + 2) (show pref.length + 1 ≤ S by omega)
        rw [hsz]
        simp only [Nat.add_mul, Nat.one_mul] at this
        omega
    · simp at hsuf
  case vc11.step.isFalse =>
    rename_i st h0 s1 xs pref cur suff hr b g s hinv g' lo hc
    rcases b with ⟨ret, g0⟩
    rcases hinv with ⟨hret, hg, hno, htime⟩ | ⟨r, _, _, hsuf, _⟩
    · dsimp only at hg hno htime
      have hnm := nomatch_facts T hS2 hm hr g0 g' lo hg rfl rfl hc
      obtain ⟨hcur, hL, hgs⟩ := gstep_facts hm hr g0 g' hg rfl
      left
      simp only [List.length_append, List.length_singleton]
      refine ⟨by simp [hret], hgs, fun i j h1 h2 h3 => ?_, ?_⟩
      · rcases Nat.lt_or_eq_of_le h2 with h | h
        · exact hno i j h1 (by omega) h3
        · rw [h]; exact hnm j h3
      · rw [hsz, Nat.add_mul, Nat.one_mul]; omega
    · simp at hsuf
  case vc13.post.success.h_1 =>
    rename_i st h0 s1 xs r rr a hra s hinv
    rcases r with ⟨ret, g0⟩
    simp +zetaDelta only at hra
    rcases hinv with ⟨hret, _, _, _⟩ | ⟨r, hr, hres, _, htime⟩
    · rw [hret] at hra; simp at hra
    · rw [hr] at hra; simp at hra; subst hra; exact ⟨hres, htime⟩
  case vc14.post.success.h_2 =>
    rename_i st h0 s1 xs r rr hra s hinv
    rcases r with ⟨ret, g0⟩
    simp +zetaDelta only at hra
    rcases hinv with ⟨hret, hg, hno, htime⟩ | ⟨r, hr, hres, _, htime⟩
    · have hlen : (range 1 ((S : Int) + 1)).length = S := by simp [range_length]
      rw [hlen] at hno htime
      refine ⟨Or.inl ⟨rfl, fun K hK => ?_⟩, by omega⟩
      by_cases hK32 : K ≤ 32
      · exact hlow K hK32 hK
      · obtain ⟨i, j, hi, his, hj, hv⟩ := giant_exists hper hP1 hPm hS1 hms (by omega) hK
        exact hno i j hi his hj hv
    · rw [hr] at hra; simp at hra
  case vc1.hx => exact hx
  case vc2.he => exact h0S
  case vc3.he2 => exact h62
  case vc4.hm => exact hm
  case vc5.hx => exact hx
  case vc8.hm => exact hm
  all_goals simp

theorem giant_wp (baby : Array Int) (x y m s p : Int) (hs1 : 1 ≤ s) (hs2 : s < 65536)
    (hx : 0 ≤ x) (hm : 1 ≤ m) (hm2 : m < 2 ^ 31) (hms : m ≤ s * s)
    (T : Table baby x y m s.toNat) (hp : p = pw x m 32) (hlow : ∀ k, k ≤ 32 → pw x m k ≠ y) {Q : PostCond Int PS} :
    ⦃fun t => ⌜∀ r c, Res x y m r → c ≤ t + 54 + s.toNat * (Nat.log2 s.toNat + 2) → (Q.1 r c).down⌝⦄
      cp.discrete_log_giant baby x y m s p ⦃Q⦄ := by
  have W := wp_of_triple (Q := Q) (fun t0 => giant_spec baby x y m s p s.toNat (by omega) (by omega) (by omega)
    hx hm hm2 (by rw [Int.natCast_mul, Int.toNat_of_nonneg (by omega)]; exact hms) T hp hlow t0)
  apply Triple.iff.mpr
  intro t ht
  apply (Triple.iff.mp W) t
  intro r c ⟨h1, h2⟩
  exact ht r c h1 h2

theorem table_of_fill (baby : Array Int) (x y m : Int) (S : Nat) (hm : 1 ≤ m) (hS : S < 65536)
    (hsz : baby.size = S) (hb : ∀ j, j < S → baby[j]! = vj x y m j * 65536 + j) :
    Table (Cpp.sort baby) x y m S := by
  have vnn : ∀ j, 0 ≤ vj x y m j := fun j => Int.emod_nonneg _ (by omega)
  have hmem : ∀ e, e ∈ baby.toList ↔ ∃ j, j < S ∧ e = vj x y m j * 65536 + j := by
    intro e
    constructor
    · intro he
      obtain ⟨j, hj, hje⟩ := List.getElem_of_mem he
      simp only [Array.length_toList] at hj
      refine ⟨j, by omega, ?_⟩
      rw [← hb j (by omega), getElem!_pos baby j hj]; simpa using hje.symm
    · rintro ⟨j, hj, rfl⟩
      rw [← hb j hj, getElem!_pos baby j (by omega)]
      exact Array.getElem_mem_toList _
  have hnd : baby.toList.Nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij heq
    simp only [Array.length_toList] at hi hj
    have e1 := hb i (by omega)
    have e2 := hb j (by omega)
    rw [getElem!_pos baby i hi] at e1
    rw [getElem!_pos baby j hj] at e2
    simp only [Array.getElem_toList] at heq
    rw [e1, e2] at heq
    have := vnn i; have := vnn j
    omega
  have hperm := Proofs.Cpp.SortUtil.sort_perm baby
  refine ⟨by rw [Proofs.Cpp.SortUtil.sort_size, hsz], ?_, fun e => by rw [hperm.mem_iff]; exact hmem e⟩
  have hnd' := hperm.nodup_iff.mpr hnd
  have hle := Proofs.Cpp.SortUtil.sort_sorted baby
  exact (hle.and hnd').imp (fun ⟨a, b⟩ => lt_of_le_of_ne a b)

theorem vj_succ (x y m : Int) (j : Nat) : y * x ^ j % m * x % m = vj x y m (j + 1) := by
  simp only [vj]; rw [emod_mul_emod, pow_succ, mul_assoc]

theorem s_bounds (S m : Int) (h1 : 1 ≤ S) (h2 : (S - 1) * (S - 1) < m) (hm2 : m < 2 ^ 31) :
    S < 65536 ∧ S.toNat ≤ Nat.sqrt m.toNat + 1 := by
  constructor
  · apply Classical.byContradiction; intro h
    have : (65535 : Int) * 65535 ≤ (S - 1) * (S - 1) := Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
    omega
  · have hN : ((S.toNat - 1 : Nat) : Int) = S - 1 := by omega
    have h3 : (((S.toNat - 1) * (S.toNat - 1) : Nat) : Int) < m := by rw [Int.natCast_mul, hN]; exact h2
    have h4 : (S.toNat - 1) * (S.toNat - 1) ≤ m.toNat := by omega
    have := Nat.le_sqrt.mpr h4
    omega

theorem time_final (N B : Nat) (hN1 : 1 ≤ N) (hNB : N ≤ B) :
    N * (2 * Nat.log2 N + 6) ≤ B * (2 * bitWidth B + 4) := by
  have hb : bitWidth N = Nat.log2 N + 1 := by simp [bitWidth]; omega
  have := bitWidth_mono hNB
  calc N * (2 * Nat.log2 N + 6) = N * (2 * bitWidth N + 4) := by rw [hb]; ring
    _ ≤ B * (2 * bitWidth B + 4) := Nat.mul_le_mul hNB (by omega)

theorem discrete_log_spec (x y m : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) (hm : 1 ≤ m) (hm2 : m < 2 ^ 31) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.discrete_log x y m
    ⦃⇓ r c => ⌜Res (Cpp.mod x m) (Cpp.mod y m) m r ∧
      c ≤ t0 + 88 + (Nat.sqrt m.toNat + 1) * (2 * bitWidth (Nat.sqrt m.toNat + 1) + 4)⌝⦄ := by
  have hX : Cpp.mod x m = x % m := mod_eq x m hx
  have hY : Cpp.mod y m = y % m := mod_eq y m hy
  have hX0 : 0 ≤ x % m := Int.emod_nonneg _ (by omega)
  have hX1 : x % m < m := Int.emod_lt_of_pos _ (by omega)
  have hY0 : 0 ≤ y % m := Int.emod_nonneg _ (by omega)
  have hY1 : y % m < m := Int.emod_lt_of_pos _ (by omega)
  have hXa : 0 ≤ Cpp.mod x m := by rw [hX]; exact hX0
  have hXb : Cpp.mod x m < m := by rw [hX]; exact hX1
  have hYa : 0 ≤ Cpp.mod y m := by rw [hY]; exact hY0
  have hYb : Cpp.mod y m < m := by rw [hY]; exact hY1
  have pstep : ∀ L, Cpp.mod (pw (Cpp.mod x m) m L * Cpp.mod x m) m = pw (Cpp.mod x m) m (L + 1) := by
    intro L
    have h0 : 0 ≤ pw (Cpp.mod x m) m L := Int.emod_nonneg _ (by omega)
    rw [mod_eq (pw (Cpp.mod x m) m L * Cpp.mod x m) m (Int.mul_nonneg h0 hXa), pw_add, pow_one]
  mvcgen -trivial [cp.discrete_log, giant_wp]
  case inv1 =>
    exact ⇓⟨xs, (ret, p)⟩ c => ⌜(ret = none ∧ p = pw (Cpp.mod x m) m (min xs.prefix.length 32) ∧
        (∀ k, k < xs.prefix.length → pw (Cpp.mod x m) m k ≠ Cpp.mod y m) ∧ c = t0 + 1 + xs.prefix.length) ∨
      (∃ r, ret = some r ∧ Res (Cpp.mod x m) (Cpp.mod y m) m r ∧ xs.suffix = [] ∧ c ≤ t0 + 34)⌝
  case vc6.inv =>
    rename_i s0 hs0 xv yv pv r rr pp hrr c1 hinv1
    exact ⟨fun s' t => ⌜1 ≤ s' ∧ (s' - 1) * (s' - 1) < m ∧ t = c1 + (s' - 1).toNat⌝,
      fun s' t => ⌜1 ≤ s' ∧ (s' - 1) * (s' - 1) < m ∧ m ≤ s' * s' ∧ t = c1 + s'.toNat⌝,
      fun s' => (m - s').toNat⟩
  case inv2 =>
    rename_i s0 hs0 xv yv pv r rr pp hrr c1 hinv1 S c2 hw bb
    exact ⇓⟨xs, (baby, v)⟩ c => ⌜baby.size = S.toNat ∧ v = vj (Cpp.mod x m) (Cpp.mod y m) m xs.prefix.length ∧
        (∀ j, j < xs.prefix.length → baby[j]! = vj (Cpp.mod x m) (Cpp.mod y m) m j * 65536 + j) ∧
        c = c2 + S.toNat + xs.prefix.length⌝
  case vc1.step.isTrue =>
    rename_i s0 hs0 xv yv pv pref cur suff hr b p s hinv hpy
    rcases b with ⟨ret, p0⟩
    simp +zetaDelta only at hpy ⊢
    rcases hinv with ⟨hret, hp, hno, ht⟩ | ⟨r, _, _, hsuf, _⟩
    · dsimp only at hp hno ht
      have hcur := range_cursor hr
      have hL := range_prefix_length hr
      simp only [decide_eq_true_eq] at hpy
      simp only [Int.zero_add] at hcur
      right
      refine ⟨cur, rfl, Or.inr ⟨by omega, ?_, ?_⟩, trivial, by omega⟩
      · rw [show cur.toNat = pref.length by omega, ← show min pref.length 32 = pref.length by omega, ← hp]
        exact hpy
      · intro k hk; exact hno k (by omega)
    · simp at hsuf
  case vc2.step.isFalse.isTrue =>
    rename_i s0 hs0 xv yv pv pref cur suff hr b p s hinv hpy hc p'
    rcases b with ⟨ret, p0⟩
    simp +zetaDelta only at hpy ⊢
    rcases hinv with ⟨hret, hp, hno, ht⟩ | ⟨r, _, _, hsuf, _⟩
    · dsimp only at hp hno ht
      have hcur := range_cursor hr
      simp only [decide_eq_true_eq] at hpy hc
      simp only [Int.zero_add] at hcur
      left
      simp only [List.length_append, List.length_singleton]
      refine ⟨by simp [hret], ?_, fun k hk => ?_, by omega⟩
      · rw [hp, show min pref.length 32 = pref.length by omega, pstep,
          show min (pref.length + 1) 32 = pref.length + 1 by omega]
      · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with h | h
        · exact hno k h
        · rw [h, ← show min pref.length 32 = pref.length by omega, ← hp]; exact hpy
    · simp at hsuf
  case vc3.step.isFalse.isFalse =>
    rename_i s0 hs0 xv yv pv pref cur suff hr b p s hinv hpy hc
    rcases b with ⟨ret, p0⟩
    simp +zetaDelta only at hpy ⊢
    rcases hinv with ⟨hret, hp, hno, ht⟩ | ⟨r, _, _, hsuf, _⟩
    · dsimp only at hp hno ht
      have hcur := range_cursor hr
      have hL := range_prefix_length hr
      simp only [decide_eq_true_eq] at hpy hc
      simp only [Int.zero_add] at hcur
      left
      simp only [List.length_append, List.length_singleton]
      refine ⟨by simp [hret], ?_, fun k hk => ?_, by omega⟩
      · rw [hp, show min pref.length 32 = 32 by omega, show min (pref.length + 1) 32 = 32 by omega]
      · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with h | h
        · exact hno k h
        · rw [h]; rw [hp, show min pref.length 32 = 32 by omega] at hpy
          rw [show pref.length = 32 by omega]; exact hpy
    · simp at hsuf
  case vc4.pre =>
    rename_i s0 hs0 xv yv pv
    left
    refine ⟨rfl, ?_, fun k hk => by simp at hk, by simp; omega⟩
    simp +zetaDelta only [List.length_nil, Nat.zero_min, pw, pow_zero]
    exact mod_eq 1 m (by omega)
  case vc5.post.success.h_1 =>
    rename_i s0 hs0 xv yv pv r rr pp a hra s hinv
    rcases r with ⟨ret, p0⟩
    simp +zetaDelta only at hra
    rcases hinv with ⟨hret, _, _, _⟩ | ⟨r, hr, hres, _, htime⟩
    · rw [hret] at hra; simp at hra
    · rw [hr] at hra; simp at hra; subst hra; exact ⟨hres, by omega⟩
  case vc7.step.isTrue =>
    rename_i s0 hs0 xv yv pv r rr pp hrr c1 hinv1 b s hc hg
    dsimp only at hc ⊢
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, Int.not_lt] at hg
    obtain ⟨h1, h2, h3⟩ := hc
    exact ⟨h1, h2, hg, by omega⟩
  case vc8.step.isFalse =>
    rename_i s0 hs0 xv yv pv r rr pp hrr c1 hinv1 b s hc hg sn
    simp +zetaDelta only at hc ⊢
    have hg' : b * b < m := by simpa using hg
    obtain ⟨h1, h2, h3⟩ := hc
    have : b < m := by nlinarith
    exact ⟨⟨by omega, by simpa using hg', by omega⟩, by omega⟩
  case vc9.post.success.h_2.pre =>
    rename_i s0 hs0 xv yv pv r rr pp hrr c1 hinv1
    dsimp only
    simp only [fuel]
    exact ⟨⟨le_refl _, by simp; omega, by simp⟩, by omega⟩
  case vc10.step =>
    rename_i s0 hs0 xv yv pv r rr pp hrr c1 hinv1 S c2 hw bb pref cur suff hr b baby v s hinv2 baby' v'
    rcases b with ⟨baby0, v0⟩
    simp +zetaDelta only at hinv2 ⊢
    obtain ⟨hsz, hv, hb, ht⟩ := hinv2
    have hcur := range_cursor hr
    have hL := range_prefix_length hr
    simp only [Int.zero_add, Int.sub_zero] at hcur hL
    simp only [List.length_append, List.length_singleton]
    have hv0 : 0 ≤ v0 := by rw [hv]; exact Int.emod_nonneg _ (by omega)
    refine ⟨by rw [size_set, hsz], ?_, fun j hj => ?_, by omega⟩
    · rw [mod_eq _ _ (Int.mul_nonneg hv0 hXa), hv]; exact vj_succ _ _ _ _
    · rw [getElemBang_set _ _ _ _ (by omega)]
      by_cases hjL : j = pref.length
      · rw [if_pos (by omega), hv, hcur, hjL]
      · rw [if_neg (by omega)]; exact hb j (by omega)
  case vc11.post.success.h_2.post.success.pre =>
    rename_i s0 hs0 xv yv pv r rr pp hrr c1 hinv1 S c2 hw bb
    simp +zetaDelta only
    refine ⟨by simp [Cpp.replicate], ?_, fun j hj => by simp at hj, by simp⟩
    simp only [List.length_nil, vj, pow_zero, mul_one]
    rw [Int.emod_eq_of_lt hYa hYb]
  case vc12.hs1 | vc13.hs2 | vc14.hx | vc15.hm | vc16.hm2 | vc17.hms | vc18.T | vc19.hp | vc20.hlow |
      vc21.post.success.h_2.post.success.post.success =>
    rename_i s0 hs0 xv yv pv r rr pp hrr c1 hinv1 S c2 hw bb r2 b1 c3 hinv2 bs
    rcases r with ⟨ret, p0⟩
    simp +zetaDelta only at hrr
    rcases hinv1 with ⟨_, hp, hno, ht1⟩ | ⟨_, hr, _⟩
    · rcases r2 with ⟨baby, v⟩
      dsimp only at hw hinv2 hp hno ht1
      obtain ⟨hS1, hSm, hmS, ht2⟩ := hw
      obtain ⟨hsz, hv, hb, ht3⟩ := hinv2
      have l33 : (range 0 33).length = 33 := by simp [range_length]
      have lS : (range 0 S).length = S.toNat := by simp [range_length]
      rw [l33] at hp hno ht1
      rw [lS] at hb ht3
      obtain ⟨hS65, hSB⟩ := s_bounds S m hS1 hSm hm2
      first
      | exact hS1
      | exact hS65
      | exact hXa
      | exact hm
      | exact hm2
      | exact hmS
      | exact table_of_fill baby _ _ m S.toNat hm (by omega) hsz hb
      | exact hp
      | exact (fun k hk => hno k (by omega))
      | (intro r c hres hc
         refine ⟨hres, ?_⟩
         have := time_final S.toNat (Nat.sqrt m.toNat + 1) (by omega) hSB
         have e : S.toNat * (2 * Nat.log2 S.toNat + 6) =
             S.toNat * (Nat.log2 S.toNat + 1) + S.toNat * (Nat.log2 S.toNat + 2) + 3 * S.toNat := by ring
         simp +zetaDelta only [Cpp.sortCost, hsz] at hc
         omega)
    · rw [hrr] at hr; simp at hr
  all_goals simp

/-- `discrete_log(x, y, m)` is the smallest `k ≥ 0` with `x^k ≡ y (mod m)`, or `-1` if there is none, for
`0 ≤ x, y` and `1 ≤ m < 2^31`, in `O(√m log m)` steps. -/
theorem discrete_log_correct (x y m : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) (hm : 1 ≤ m) (hm2 : m < 2 ^ 31) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.discrete_log x y m
    ⦃⇓ r c => ⌜((r = -1 ∧ ∀ k : Nat, x ^ k % m ≠ y % m) ∨
        (0 ≤ r ∧ x ^ r.toNat % m = y % m ∧ ∀ k : Nat, k < r.toNat → x ^ k % m ≠ y % m)) ∧
      c ≤ t0 + 88 + (Nat.sqrt m.toNat + 1) * (2 * bitWidth (Nat.sqrt m.toNat + 1) + 4)⌝⦄ := by
  have conv : ∀ k : Nat, pw (Cpp.mod x m) m k = x ^ k % m := fun k => by
    simp only [pw]; rw [mod_eq x m hx, emod_pow]
  apply Triple.iff.mpr
  intro s hs
  refine (Triple.iff.mp (wp_of_triple (fun t => discrete_log_spec x y m hx hy hm hm2 t))) s ?_
  intro r c ⟨h1, h2⟩
  have hs' : s = t0 := hs
  refine ⟨?_, by omega⟩
  simp only [Res, conv, mod_eq y m hy] at h1
  exact h1

namespace Spec

alias discrete_log := discrete_log_correct
alias discrete_log_giant := giant_spec
alias discrete_log_pow := pow_spec

end Spec

end Proofs.Cpp.DiscreteLog
