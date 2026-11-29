import Proofs.Cpp.Gen.ZAlgorithm
import Proofs.Cpp.Lib.CommonPrefix
import Proofs.Cpp.CharCount

/-! Z values and the rightmost-box invariant. Extension work is charged to
the increase of the right endpoint. The vector version maintains only the
output vector and scalar indices. The string version also fills one input-sized
vector, as tracked by its copy invariant. -/

open Std.Do Proofs.Cpp Proofs.Cpp.Gen Proofs.Cpp.CommonPrefix

namespace Proofs.Cpp.ZAlgorithm

variable {T : Type} [Inhabited T]

def Box (s : Array T) (i l r : Int) : Prop :=
  (l = 0 ∧ r = 0) ∨ (1 ≤ l ∧ l < i ∧ Matches s 0 l (r - l))

def Entries (s : Array T) (z : Array Int) (i : Int) : Prop :=
  size z = size s ∧ ∀ j, 0 ≤ j → j < i → Longest s 0 j (get z j)

theorem Box.bound {s : Array T} {i l r : Int} (h : Box s i l r) :
    0 ≤ r ∧ r ≤ size s := by
  rcases h with ⟨_, rfl⟩ | ⟨hl, _, _, _, hh, _, hr, _⟩
  · have : 0 ≤ size s := by simp [size]
    omega
  · omega

theorem seed_spec {s : Array T} {z : Array Int} {i l r : Int}
    (hi : 1 ≤ i) (hin : i < size s) (hz : Entries s z i) (hb : Box s i l r) :
    let h := if i < r then min (r - i) (get z (i - l)) else 0
    Matches s 0 i h ∧ (r ≤ i + h ∨ Longest s 0 i h) := by
  by_cases hir : i < r
  · simp only [hir, ite_true]
    rcases hb with ⟨_, rfl⟩ | ⟨hl, hli, _, _, _, _, hbound, hbox⟩
    · omega
    let d := i - l
    let g := get z d
    have hprior : Longest s 0 d g := hz.2 d (by dsimp [d]; omega) (by dsimp [d]; omega)
    obtain ⟨⟨_, _, hg, _, _, heq⟩, hstop⟩ := hprior
    change Matches s 0 i (min (r - i) g) ∧ _
    have hm : Matches s 0 i (min (r - i) g) := by
      refine ⟨by omega, by omega, le_min (by omega) hg, ?_, ?_, ?_⟩
      · have := min_le_left (r - i) g
        omega
      · have := min_le_left (r - i) g
        omega
      · intro k hk hk'
        have hkg : k < g := lt_of_lt_of_le hk' (min_le_right _ _)
        have hkr : k < r - i := lt_of_lt_of_le hk' (min_le_left _ _)
        have hb' := hbox (d + k) (by dsimp [d]; omega) (by dsimp [d]; omega)
        rw [show l + (d + k) = i + k by dsimp [d]; omega] at hb'
        simpa only [Int.zero_add] using (heq k hk hkg).trans (by simpa only [Int.zero_add] using hb')
    refine ⟨hm, ?_⟩
    by_cases hge : r - i ≤ g
    · left; rw [min_eq_left hge]; omega
    · have hlt : g < r - i := by omega
      rw [min_eq_right (le_of_lt hlt)] at hm ⊢
      right
      refine ⟨hm, Or.inr (Or.inr ?_)⟩
      rcases hstop with e | e | e
      · omega
      · dsimp [d] at e; omega
      · have hb' := hbox (d + g) (by dsimp [d]; omega) (by dsimp [d]; omega)
        rw [show l + (d + g) = i + g by dsimp [d]; omega] at hb'
        intro he
        simp only [Int.zero_add] at he e hb'
        exact e (he.trans hb'.symm)
  · simp only [hir, ite_false]
    have hs := hb.bound.1
    exact ⟨Matches.zero s (by omega) (by omega) (by omega) (by omega), Or.inl (by omega)⟩

theorem Entries.step {s : Array T} {z : Array Int} {i h : Int}
    (hi : 0 ≤ i) (hin : i < size s) (hz : Entries s z i) (hh : Longest s 0 i h) :
    Entries s (set z i h) (i + 1) := by
  have hzin := hz.1 ▸ hin
  refine ⟨by simpa [size, set, Array.set!] using hz.1, ?_⟩
  intro j hj hji
  by_cases e : j = i
  · subst j
    rwa [get_set_at hi hzin]
  · rw [get_set_other hi hzin hj e]
    exact hz.2 j hj (by omega)

theorem charge {s : Array T} {i r seed h : Int} (hr : 0 ≤ r)
    (hseed : r ≤ i + seed ∨ Longest s 0 i seed)
    (hh : Longest s 0 i h) (hle : seed ≤ h) :
    r.toNat + (h - seed).toNat ≤ (max r (i + h)).toNat := by
  rcases hseed with hlarge | hstop
  · have hmax : r ≤ i + h := by omega
    rw [max_eq_right hmax]
    omega
  · have hsmall := hstop.upper hh.1
    have hz : h - seed = 0 := by omega
    rw [hz]
    have hmax := le_max_left r (i + h)
    omega

omit [Inhabited T] in
theorem cursor_bounds {s : Array T} {i : Int} {pref suff : List Int}
    (hc : range 1 (size s) = pref ++ i :: suff) :
    i = 1 + pref.length ∧ 1 ≤ i ∧ i < size s := by
  have hx := range_cursor hc
  have hl := range_prefix_length hc
  exact ⟨hx, by omega, by omega⟩

theorem outer_step {s : Array T} {state : Array Int × Int × Int}
    {p : Nat} {i h : Int} {t old c : Nat}
    (hc : i = 1 + p) (hi : 1 ≤ i) (hin : i < size s)
    (hz : Entries s state.1 (1 + p)) (hb : Box s (1 + p) state.2.1 state.2.2)
    (hcost : old ≤ t + 1 + s.size + 2 * p + state.2.2.toNat)
    (hh : Longest s 0 i h)
    (hh' : let k := if i < state.2.2 then min (state.2.2 - i) (get state.1 (i - state.2.1)) else 0
           k ≤ h ∧ c = old + 2 + (h - k).toNat) :
    let l := if state.2.2 < i + h then i else state.2.1
    let r := max state.2.2 (i + h)
    Entries s (set state.1 i h) (1 + ((p : Int) + 1)) ∧
      Box s (1 + ((p : Int) + 1)) l r ∧
      c ≤ t + 1 + s.size + 2 * (p + 1) + r.toNat := by
  rw [← hc] at hz hb
  have hseed := seed_spec hi hin hz hb
  have hf := charge hb.bound.1 hseed.2 hh hh'.1
  refine ⟨by rw [show 1 + ((p : Int) + 1) = i + 1 by omega]; exact hz.step (by omega) hin hh, ?_, ?_⟩
  ·
    by_cases hnew : state.2.2 < i + h
    · rw [ite_eq_left hnew, max_eq_right (le_of_lt hnew)]
      exact Or.inr ⟨hi, by omega, by simpa using hh.1⟩
    · rw [ite_eq_right hnew, max_eq_left (by omega)]
      rcases hb with hb | ⟨hl, hli, hm⟩
      · exact Or.inl hb
      · exact Or.inr ⟨hl, by omega, hm⟩
  ·
    have := hh'.2
    omega

variable [DecidableEq T]

theorem z_spec (s : Array T) (hn : s.size ≤ 100000000) (t : Nat) :
    ⦃fun c => ⌜c = t⌝⦄ cp.z_algorithm_vec s
    ⦃⇓ z c => ⌜Entries s z (size s) ∧ c ≤ t + 1 + 5 * s.size⌝⦄ := by
  mvcgen [cp.z_algorithm_vec]
  case inv1 =>
    exact ⇓⟨xs, z, l, r⟩ c =>
      ⌜Entries s z (1 + (xs.prefix.length : Int)) ∧
        Box s (1 + (xs.prefix.length : Int)) l r ∧
        c ≤ t + 1 + s.size + 2 * xs.prefix.length + r.toNat⌝
  case vc2.inv =>
    rename_i initial _ n _ _ _ pref i suff cursor state z lr l r c _ start
    exact {
      cont := fun h c' => ⌜Matches s 0 i h ∧ start ≤ h ∧ c' = c + 1 + (h - start).toNat⌝
      done := fun h c' => ⌜Longest s 0 i h ∧ start ≤ h ∧ c' = c + 2 + (h - start).toNat⌝
      measure := fun h => (size s - i - h).toNat }
  all_goals simp +zetaDelta at *
  case vc1.isTrue =>
    rename_i c hc _ _ hz
    have n0 : s.size = 0 := by simpa [size] using hz
    simp [n0, size, replicate, Entries, hc]
    omega
  case vc3.step.isTrue =>
    rename_i h c _ hcont hstop
    obtain ⟨hm, hle, hclock⟩ := hcont
    have hb := hm.2.2.2.2.1
    refine ⟨⟨hm, ?_⟩, hle, by omega⟩
    rcases hstop with hn | he
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (by simpa using he))
  case vc4.step.isFalse =>
    rename_i h c _ _ hcont htest
    obtain ⟨hm, hle, hclock⟩ := hcont
    obtain ⟨hbound, heq⟩ := htest
    have hj := hm.2.1
    refine ⟨⟨hm.extend (by omega) hbound (by simpa using heq), by omega, by omega⟩, by omega⟩
  case vc5.step.pre =>
    rename_i pref i suff hc state _ _ _ _ c hinv _ _
    obtain ⟨heq, hlow, hhigh⟩ := cursor_bounds hc
    obtain ⟨hz, hb, _⟩ := hinv
    rw [← heq] at hz hb
    have hs := (seed_spec hlow hhigh hz hb).1
    refine ⟨hs, ?_⟩
    generalize (if i < state.2.2 then min (state.2.2 - i) (get state.1 (i - state.2.1)) else 0) = seed at hs ⊢
    have hn' := hs.2.2.1
    unfold fuel size at *
    omega
  case vc6.step.post.success.isTrue =>
    rename_i pref i suff hc state _ _ _ _ old hinv _ h _ _ c _ hup hdone
    obtain ⟨heq, hlow, hhigh⟩ := cursor_bounds hc
    simpa only [ite_eq_left hup, max_eq_right (le_of_lt hup)] using
      (outer_step heq hlow hhigh hinv.1 hinv.2.1 hinv.2.2 hdone.1 hdone.2)
  case vc7.step.post.success.isFalse =>
    rename_i pref i suff hc state _ _ _ _ old hinv _ h _ c _ hup hdone
    obtain ⟨heq, hlow, hhigh⟩ := cursor_bounds hc
    simpa only [ite_eq_right (not_lt_of_ge hup), max_eq_left hup] using
      (outer_step heq hlow hhigh hinv.1 hinv.2.1 hinv.2.2 hdone.1 hdone.2)
  case vc8.isFalse.pre =>
    rename_i c hc _ _ _ hnz
    have hn' : 0 < size s := by unfold size at *; omega
    have hs : Entries s (replicate (size s) 0) 0 :=
      ⟨by simp [size, replicate], fun j hj hj' => by omega⟩
    have hself : Longest s 0 0 (size s) :=
      ⟨⟨by omega, by omega, by omega, by omega, by omega, fun _ _ _ => rfl⟩, Or.inl (by omega)⟩
    exact ⟨by simpa using hs.step (by omega) hn' hself, Or.inl ⟨rfl, rfl⟩, by simp [hc, size]⟩
  case vc9.isFalse.post.success =>
    rename_i state _ c hinv hnz
    obtain ⟨he, hb, ht⟩ := hinv
    have hl := hb.bound.2
    rw [range_length] at he ht
    have hrange : 1 + ((size s - 1).toNat : Int) = size s := by unfold size at *; omega
    rw [hrange] at he
    have hs := he.1
    unfold size at *
    exact ⟨he, by omega⟩
theorem z_string_spec (s : Array Int) (hn : s.size ≤ 100000000) (t : Nat) :
    ⦃fun c => ⌜c = t⌝⦄ cp.z_algorithm_string s
    ⦃⇓ z c => ⌜Entries s z (size s) ∧ c ≤ t + 2 + 7 * s.size⌝⦄ := by
  have hcast := CharCount.signed_size s (by omega)
  have call_spec (symbols : Array Int) :
      ⦃fun c => ⌜symbols = s ∧ c ≤ t + 1 + 2 * s.size⌝⦄ cp.z_algorithm_vec symbols
      ⦃⇓ z c => ⌜Entries s z (size s) ∧ c ≤ t + 2 + 7 * s.size⌝⦄ := by
    apply Triple.iff.mpr
    intro c hc
    change symbols = s ∧ c ≤ t + 1 + 2 * s.size at hc
    obtain ⟨rfl, hc⟩ := hc
    obtain ⟨z, out, he, hz, htime⟩ := run_of_triple (z_spec symbols hn c)
    simp [wp, he]
    exact ⟨hz, by omega⟩
  mvcgen [cp.z_algorithm_string, call_spec]
  case inv1 =>
    exact ⇓⟨xs, symbols⟩ c =>
      ⌜size symbols = size s ∧
        (∀ i, 0 ≤ i → i < (xs.prefix.length : Int) → get symbols i = get s i) ∧
        c ≤ t + 1 + s.size + xs.prefix.length⌝
  all_goals simp +zetaDelta [hcast] at *
  case vc1.step =>
    rename_i pref i suff hc symbols c hinv _
    change range 0 (toSigned 32 (UInt64.ofInt (size s)).toNat) = _ at hc
    rw [CharCount.signed_size s (by omega)] at hc
    have he := range_cursor hc
    have hb := range_prefix_length hc
    simp at hb
    have hi : 0 ≤ i := by omega
    have hin : i < size symbols := by have hs := hinv.1; unfold size at *; omega
    refine ⟨by simpa [size] using hinv.1, ?_, by have ht := hinv.2.2; omega⟩
    intro k hk hk'
    by_cases hki : k = i
    · subst k
      exact get_set_at hi hin
    · rw [get_set_other hi hin hk hki]
      exact hinv.2.1 k hk (by omega)
  case vc2.pre =>
    refine ⟨by simp [size, replicate], fun i hi hlt => by omega, by omega⟩
  case vc3.post.success =>
    rename_i symbols c _ hinv
    refine ⟨array_ext_int hinv.1 (by simpa [size] using hinv.2.1), ?_⟩
    have hc := hinv.2.2
    omega

end Proofs.Cpp.ZAlgorithm
