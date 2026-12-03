import Mathlib.Order.Basic

/-! # Borders and the prefix function (library/string/prefix_function.hpp)

For a sequence `s : Nat → T`, `Border s i l`: the prefix of length `l` of `s[0..i]` equals its suffix of length `l`,
and `l ≤ i` (proper). `IsPi s i v`: `v` is the longest such `l`.

* `border_mono`: a border of a border is a border.
* `border_shorter`: a border of `s[0..i]` shorter than a border `k` is a border of `s[0..k-1]`.
* `border_succ`: `l + 1` is a border of `s[0..i+1]` iff `l` is a border of `s[0..i]` and `s l = s (i + 1)`.
-/

namespace Proofs.KmpMath

variable {T : Type}

/-- The prefix of length `l` of `s[0..i]` is also its suffix, `l ≤ i`. -/
def Border (s : Nat → T) (i l : Nat) : Prop := l ≤ i ∧ ∀ t < l, s t = s (i + 1 - l + t)

/-- `v` is the longest proper border of `s[0..i]`. -/
def IsPi (s : Nat → T) (i v : Nat) : Prop := Border s i v ∧ ∀ l, Border s i l → l ≤ v

theorem border_zero (s : Nat → T) (i : Nat) : Border s i 0 := ⟨Nat.zero_le _, fun _ ht => absurd ht (Nat.not_lt_zero _)⟩

theorem IsPi.unique {s : Nat → T} {i v w : Nat} (h1 : IsPi s i v) (h2 : IsPi s i w) : v = w :=
  Nat.le_antisymm (h2.2 v h1.1) (h1.2 w h2.1)

/-- A border `l` of `s[0..k-1]`, where `k ≥ 1` is a border of `s[0..i]`, is a border of `s[0..i]`. -/
theorem border_trans {s : Nat → T} {i k l : Nat} (hk : Border s i k) (hk1 : 1 ≤ k) (hl : Border s (k - 1) l) :
    Border s i l := by
  obtain ⟨hki, hk⟩ := hk
  obtain ⟨hlk, hl⟩ := hl
  refine ⟨by omega, fun t ht => ?_⟩
  rw [hl t ht]
  have := hk (k - 1 + 1 - l + t) (by omega)
  rw [this]
  congr 1; omega

/-- A border `l < k` of `s[0..i]`, where `k` is a border of `s[0..i]`, is a border of `s[0..k-1]`. -/
theorem border_shorter {s : Nat → T} {i k l : Nat} (hk : Border s i k) (hl : Border s i l) (hlk : l < k) :
    Border s (k - 1) l := by
  obtain ⟨hki, hk⟩ := hk
  obtain ⟨hli, hl⟩ := hl
  refine ⟨by omega, fun t ht => ?_⟩
  rw [hl t ht]
  have := hk (k - l + t) (by omega)
  rw [show k - 1 + 1 - l + t = k - l + t by omega, this]
  congr 1; omega

/-- `l + 1` is a border of `s[0..i+1]` iff `l` is a border of `s[0..i]` and the next symbols agree. -/
theorem border_succ (s : Nat → T) (i l : Nat) : Border s (i + 1) (l + 1) ↔ Border s i l ∧ s l = s (i + 1) := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨by omega, fun t ht => ?_⟩, ?_⟩
    · rw [h2 t (by omega)]; congr 1; omega
    · rw [h2 l (by omega)]; congr 1; omega
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨by omega, fun t ht => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht | ht
    · rw [h2 t ht]; congr 1; omega
    · subst ht; rw [h3]; congr 1; omega

/-! ## The prefix-function step -/

/-- The loop of step `i ≥ 1`: `k` is a border of `s[0..i-1]` and every longer border fails at `s i`. -/
def StepInv (s : Nat → T) (i k : Nat) : Prop :=
  Border s (i - 1) k ∧ ∀ l, Border s (i - 1) l → k < l → s l ≠ s i

theorem stepInv_init {s : Nat → T} {i v : Nat} (h : IsPi s (i - 1) v) : StepInv s i v :=
  ⟨h.1, fun l hl hvl => absurd (h.2 l hl) (by omega)⟩

theorem stepInv_next {s : Nat → T} {i k k' : Nat} (h : StepInv s i k) (hk : 1 ≤ k) (hne : s k ≠ s i)
    (hpi : IsPi s (k - 1) k') : StepInv s i k' := by
  obtain ⟨hb, hlong⟩ := h
  refine ⟨border_trans hb hk hpi.1, fun l hl hkl => ?_⟩
  rcases Nat.lt_trichotomy l k with hlt | heq | hgt
  · have := hpi.2 l (border_shorter hb hl hlt); omega
  · subst heq; exact hne
  · exact hlong l hl hgt

theorem pi_lt {s : Nat → T} {k k' : Nat} (hk : 1 ≤ k) (hpi : IsPi s (k - 1) k') : k' < k := by
  have := hpi.1.1; omega

theorem stepInv_done {s : Nat → T} [DecidableEq T] {i k : Nat} (hi : 1 ≤ i) (h : StepInv s i k)
    (hexit : k = 0 ∨ s k = s i) : IsPi s i (if s k = s i then k + 1 else 0) := by
  obtain ⟨hb, hlong⟩ := h
  have hi' : i - 1 + 1 = i := by omega
  have hsucc : ∀ l, Border s i (l + 1) ↔ Border s (i - 1) l ∧ s l = s i := by
    intro l; have := border_succ s (i - 1) l; rw [hi'] at this; exact this
  split
  · rename_i heq
    refine ⟨(hsucc k).mpr ⟨hb, heq⟩, fun L hL => ?_⟩
    rcases L with _ | l
    · omega
    · obtain ⟨hl1, hl2⟩ := (hsucc l).mp hL
      by_contra hc
      exact hlong l hl1 (by omega) hl2
  · rename_i hne
    refine ⟨border_zero s i, fun L hL => ?_⟩
    rcases L with _ | l
    · exact Nat.le_refl _
    · obtain ⟨hl1, hl2⟩ := (hsucc l).mp hL
      exfalso
      rcases hexit with h0 | h0
      · subst h0
        rcases Nat.eq_zero_or_pos l with hl0 | hl0
        · subst hl0; exact hne hl2
        · exact hlong l hl1 hl0 hl2
      · exact hne h0

theorem isPi_zero (s : Nat → T) : IsPi s 0 0 := ⟨border_zero s 0, fun _ hl => hl.1⟩

/-! ## Matching a pattern against a text -/

/-- The prefix of length `l` of the pattern `q` ends at position `i` of the text `t` (`t[i-l..i) = q[0..l)`). -/
def Match (q t : Nat → T) (i l : Nat) : Prop := l ≤ i ∧ ∀ u < l, q u = t (i - l + u)

/-- The longest match shorter than `m`. -/
def IsState (q t : Nat → T) (m i k : Nat) : Prop := k < m ∧ Match q t i k ∧ ∀ l, l < m → Match q t i l → l ≤ k

theorem match_zero (q t : Nat → T) (i : Nat) : Match q t i 0 := ⟨Nat.zero_le _, fun _ h => absurd h (Nat.not_lt_zero _)⟩

theorem match_succ (q t : Nat → T) (i l : Nat) : Match q t (i + 1) (l + 1) ↔ Match q t i l ∧ q l = t i := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨by omega, fun u hu => ?_⟩, ?_⟩
    · rw [h2 u (by omega)]; congr 1; omega
    · rw [h2 l (by omega)]; congr 1; omega
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨by omega, fun u hu => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hu | hu
    · rw [h2 u hu]; congr 1; omega
    · subst hu; rw [h3]; congr 1; omega

theorem match_trans {q t : Nat → T} {i k l : Nat} (hk : Match q t i k) (hk1 : 1 ≤ k) (hl : Border q (k - 1) l) :
    Match q t i l := by
  obtain ⟨hki, hk⟩ := hk
  obtain ⟨hlk, hl⟩ := hl
  refine ⟨by omega, fun u hu => ?_⟩
  rw [hl u hu]
  have := hk (k - 1 + 1 - l + u) (by omega)
  rw [this]; congr 1; omega

theorem match_shorter {q t : Nat → T} {i k l : Nat} (hk : Match q t i k) (hl : Match q t i l) (hlk : l < k) :
    Border q (k - 1) l := by
  obtain ⟨hki, hk⟩ := hk
  obtain ⟨hli, hl⟩ := hl
  refine ⟨by omega, fun u hu => ?_⟩
  rw [hl u hu]
  have := hk (k - l + u) (by omega)
  rw [show k - 1 + 1 - l + u = k - l + u by omega, this]
  congr 1; omega

/-- The loop at text position `i`: `k < m` matches at `i`, every longer match below `m` fails at `t i`. -/
def ScanInv (q t : Nat → T) (m i k : Nat) : Prop :=
  k < m ∧ Match q t i k ∧ ∀ l, l < m → Match q t i l → k < l → q l ≠ t i

theorem scanInv_init {q t : Nat → T} {m i k : Nat} (h : IsState q t m i k) : ScanInv q t m i k :=
  ⟨h.1, h.2.1, fun l hlm hl hkl => absurd (h.2.2 l hlm hl) (by omega)⟩

theorem scanInv_next {q t : Nat → T} {m i k k' : Nat} (h : ScanInv q t m i k) (hk : 1 ≤ k) (hne : q k ≠ t i)
    (hpi : IsPi q (k - 1) k') : ScanInv q t m i k' := by
  obtain ⟨hkm, hb, hlong⟩ := h
  refine ⟨by have := pi_lt hk hpi; omega, match_trans hb hk hpi.1, fun l hlm hl hkl => ?_⟩
  rcases Nat.lt_trichotomy l k with hlt | heq | hgt
  · have := hpi.2 l (match_shorter hb hl hlt); omega
  · subst heq; exact hne
  · exact hlong l hlm hl hgt

/-- After the loop: the longest match at `i + 1` of length at most `m`. -/
theorem scanInv_done {q t : Nat → T} [DecidableEq T] {m i k : Nat} (h : ScanInv q t m i k)
    (hexit : k = 0 ∨ q k = t i) :
    let k' := if q k = t i then k + 1 else 0
    k' ≤ m ∧ Match q t (i + 1) k' ∧ ∀ l, l ≤ m → Match q t (i + 1) l → l ≤ k' := by
  obtain ⟨hkm, hb, hlong⟩ := h
  intro k'
  simp only [k']
  split
  · rename_i heq
    refine ⟨by omega, (match_succ q t i k).mpr ⟨hb, heq⟩, fun L hLm hL => ?_⟩
    rcases L with _ | l
    · omega
    · obtain ⟨hl1, hl2⟩ := (match_succ q t i l).mp hL
      by_contra hc
      exact hlong l (by omega) hl1 (by omega) hl2
  · rename_i hne
    refine ⟨by omega, match_zero q t (i + 1), fun L hLm hL => ?_⟩
    rcases L with _ | l
    · exact Nat.le_refl _
    · obtain ⟨hl1, hl2⟩ := (match_succ q t i l).mp hL
      exfalso
      rcases hexit with h0 | h0
      · subst h0
        rcases Nat.eq_zero_or_pos l with hl0 | hl0
        · subst hl0; exact hne hl2
        · exact hlong l (by omega) hl1 hl0 hl2
      · exact hne h0

/-- A full match at `i + 1`: the next state is the longest proper border of the pattern. -/
theorem state_after_full {q t : Nat → T} {m i v : Nat} (hm : 1 ≤ m) (hfull : Match q t (i + 1) m)
    (hpi : IsPi q (m - 1) v) : IsState q t m (i + 1) v :=
  ⟨pi_lt hm hpi, match_trans hfull hm hpi.1, fun l hlm hl => hpi.2 l (match_shorter hfull hl hlm)⟩

theorem state_of_short {q t : Nat → T} {m i k : Nat} (hk : k < m) (hmk : Match q t (i + 1) k)
    (hmax : ∀ l, l ≤ m → Match q t (i + 1) l → l ≤ k) : IsState q t m (i + 1) k :=
  ⟨hk, hmk, fun l hlm hl => hmax l (by omega) hl⟩

theorem state_zero (q t : Nat → T) {m : Nat} (hm : 1 ≤ m) : IsState q t m 0 0 :=
  ⟨by omega, match_zero q t 0, fun l _ hl => hl.1⟩

/-- An occurrence of the pattern at `p` is a full match ending at `p + m`. -/
theorem occ_iff (q t : Nat → T) (m p : Nat) : Match q t (p + m) m ↔ ∀ u < m, t (p + u) = q u := by
  unfold Match
  constructor
  · rintro ⟨_, h⟩ u hu; rw [h u hu]; congr 1; omega
  · intro h; refine ⟨by omega, fun u hu => ?_⟩; rw [← h u hu]; congr 1; omega

end Proofs.KmpMath
