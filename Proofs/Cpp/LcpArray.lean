import Proofs.Cpp.Gen.LcpArray
import Proofs.Cpp.Lib.SuffixOrder
import Proofs.Cpp.CharCount

/-! Kasai's algorithm. After shifting a matched suffix pair by one,
lexicographic order ensures the next suffix also matches its predecessor
through the shifted prefix. The retained prefix length pays for the next
iteration's matching work. The rank array has exactly one entry per
symbol. The string wrapper allocates another array of that size. -/

open Std.Do Proofs.Cpp Proofs.Cpp.Gen Proofs.Cpp.CommonPrefix Proofs.Cpp.SuffixOrder

namespace Proofs.Cpp.LcpArray

section
variable {T : Type} [Inhabited T] [LinearOrder T]

def Inverse (sa rank : Array Int) (bound : Int) : Prop :=
  size rank = size sa ∧ ∀ r, 0 ≤ r → r < bound → get rank (get sa r) = r

theorem Inverse.lookup {s : Array T} {sa rank : Array Int} (valid : Valid s sa)
    (hr : Inverse sa rank (size s)) {i : Int} (hi : 0 ≤ i) (hin : i < size s) :
    0 ≤ get rank i ∧ get rank i < size s ∧ get sa (get rank i) = i := by
  obtain ⟨r, hr0, hrn, hrval⟩ := valid.surjective i hi hin
  have he := hr.2 r hr0 hrn
  rw [hrval] at he
  rw [he]
  exact ⟨hr0, hrn, hrval⟩

theorem Valid.rank_order {s : Array T} {sa rank : Array Int}
    (valid : Valid s sa) (hr : Inverse sa rank (size s)) {i j : Int}
    (hi : 0 ≤ i) (hin : i < size s) (hj : 0 ≤ j) (hjn : j < size s)
    (hlt : SuffixLT s i j) : get rank i < get rank j := by
  obtain ⟨ri0, rin, rie⟩ := hr.lookup valid hi hin
  obtain ⟨rj0, rjn, rje⟩ := hr.lookup valid hj hjn
  rcases lt_trichotomy (get rank i) (get rank j) with e | e | e
  · exact e
  · rw [e, rje] at rie
    subst j
    exact (hlt.asymm hlt).elim
  · have hs := valid.sorted _ _ rj0 e rin
    rw [rie, rje] at hs
    exact (hlt.asymm hs).elim

def Seed (s : Array T) (sa rank : Array Int) (i h : Int) : Prop :=
  0 ≤ h ∧ i + h ≤ size s ∧
    (h > 0 → 0 < get rank i ∧ Matches s i (get sa (get rank i - 1)) h)

theorem seeded_match {s : Array T} {sa rank : Array Int}
    (valid : Valid s sa) (hr : Inverse sa rank (size s)) {i h : Int}
    (hi : 0 ≤ i) (hin : i < size s) (hs : Seed s sa rank i h) (hr0 : get rank i ≠ 0) :
    Matches s i (get sa (get rank i - 1)) h := by
  by_cases hh : 0 < h
  · exact (hs.2.2 hh).2
  · obtain ⟨hr0', hrn', _⟩ := hr.lookup valid hi hin
    have hj := valid.in_bounds (get rank i - 1) (by omega) (by omega)
    have hz : h = 0 := by have := hs.1; omega
    rw [hz]
    exact Matches.zero s hi hj.1 (by omega) (by have := hj.2; omega)

theorem next_seed {s : Array T} {sa rank : Array Int}
    (valid : Valid s sa) (hr : Inverse sa rank (size s)) {i h : Int}
    (hi : 0 ≤ i) (hin : i < size s) (hr0 : get rank i ≠ 0)
    (hm : Matches s i (get sa (get rank i - 1)) h) :
    Seed s sa rank (i + 1) (max 0 (h - 1)) := by
  obtain ⟨hr0', hrn, hri⟩ := hr.lookup valid hi hin
  obtain ⟨_, hj, hh, hb, hb', heq⟩ := hm
  refine ⟨le_max_left _ _, ?_, ?_⟩
  · have : max 0 (h - 1) ≤ size s - i - 1 := max_le (by omega) (by omega)
    omega
  · intro hp
    have hmax : max 0 (h - 1) = h - 1 := max_eq_right (by
      by_contra! hbad
      rw [max_eq_left (by omega)] at hp
      omega)
    rw [hmax] at hp ⊢
    let j := get sa (get rank i - 1)
    have hji := valid.sorted (get rank i - 1) (get rank i) (by omega) (by omega) hrn
    rw [hri] at hji
    have hshift : SuffixLT s (j + 1) (i + 1) := hji.shift (by dsimp [j] at *; omega) (by
      symm
      simpa [j] using heq 0 (by omega) (by omega))
    have hrlt := Valid.rank_order valid hr (i := j + 1) (j := i + 1)
      (by dsimp [j] at *; omega) (by dsimp [j] at *; omega) (by omega) (by omega) hshift
    have hrj := hr.lookup valid (i := j + 1) (by dsimp [j] at *; omega) (by dsimp [j] at *; omega)
    have hri' := hr.lookup valid (i := i + 1) (by omega) (by omega)
    have hp0 : 0 ≤ get rank (i + 1) - 1 := by have := hrj.1; omega
    have hmatch : Matches s (j + 1) (i + 1) (h - 1) := by
      refine ⟨by dsimp [j] at *; omega, by omega, by omega,
        by dsimp [j] at *; omega, by omega, ?_⟩
      intro k hk hk'
      simpa only [j, ← Int.add_assoc] using (heq (1 + k) (by omega) (by omega)).symm
    refine ⟨by omega, ?_⟩
    have hbetween : Matches s (get sa (get rank (i + 1) - 1)) (i + 1) (h - 1) := by
      by_cases e : get rank (j + 1) = get rank (i + 1) - 1
      · rwa [← e, hrj.2.2]
      · have hx := valid.sorted (get rank (j + 1)) (get rank (i + 1) - 1)
          hrj.1 (by omega) (by have := hri'.2.1; omega)
        have hy := valid.sorted (get rank (i + 1) - 1) (get rank (i + 1))
          hp0 (by omega) hri'.2.1
        rw [hrj.2.2] at hx
        rw [hri'.2.2] at hy
        exact between_matches hx hy hmatch
    obtain ⟨a, b, c, d, e, f⟩ := hbetween
    exact ⟨b, a, c, e, d, fun k hk hk' => (f k hk hk').symm⟩

def Computed (s : Array T) (sa lcp : Array Int) (i : Int) : Prop :=
  size lcp = size s - 1 ∧
    ∀ r, 0 ≤ r → r + 1 < size s → get sa (r + 1) < i →
      Longest s (get sa (r + 1)) (get sa r) (get lcp r)

theorem inverse_step {s : Array T} {sa rank : Array Int} (valid : Valid s sa)
    {i : Int} (hi : 0 ≤ i) (hin : i < size s) (hr : Inverse sa rank i) :
    Inverse sa (set rank (get sa i) i) (i + 1) := by
  obtain ⟨hp, hpn⟩ := valid.in_bounds i hi hin
  have hpr : get sa i < size rank := by rw [hr.1, valid.length]; omega
  refine ⟨by simpa [size] using hr.1, ?_⟩
  intro r hr0 hrn
  by_cases he : r = i
  · subst r
    exact get_set_at hp hpr
  · have hr' : r < i := by omega
    have hn := valid.in_bounds r hr0 (by omega)
    have hne := fun e => he (valid.injective r i hr0 (by omega) hi hin e)
    rw [get_set_other hp hpr hn.1 hne]
    exact hr.2 r hr0 hr'

theorem computed_skip {s : Array T} {sa rank lcp : Array Int}
    (valid : Valid s sa) (hr : Inverse sa rank (size s))
    {i : Int} (_hi : 0 ≤ i) (_hin : i < size s) (hzero : get rank i = 0)
    (hc : Computed s sa lcp i) : Computed s sa lcp (i + 1) := by
  refine ⟨hc.1, ?_⟩
  intro r hr0 hrn hri
  have hs := valid.in_bounds (r + 1) (by omega) hrn
  have hh := hr.2 (r + 1) (by omega) hrn
  have hlt : get sa (r + 1) < i := by
    by_contra! hn
    have he : get sa (r + 1) = i := by omega
    rw [he, hzero] at hh
    omega
  exact hc.2 r hr0 hrn hlt

theorem computed_step {s : Array T} {sa rank lcp : Array Int}
    (valid : Valid s sa) (hr : Inverse sa rank (size s)) {i h : Int}
    (hi : 0 ≤ i) (hin : i < size s) (hr0 : get rank i ≠ 0)
    (hc : Computed s sa lcp i)
    (hm : Longest s i (get sa (get rank i - 1)) h) :
    Computed s sa (set lcp (get rank i - 1) h) (i + 1) := by
  obtain ⟨hlo, hhi, hget⟩ := hr.lookup valid hi hin
  refine ⟨by simpa [size] using hc.1, ?_⟩
  intro r hr' hrn hri
  have hwrite : get rank i - 1 < size lcp := by rw [hc.1]; omega
  by_cases he : r = get rank i - 1
  · subst r
    rwa [get_set_at (by omega) hwrite, show get rank i - 1 + 1 = get rank i by omega, hget]
  · rw [get_set_other (by omega) hwrite hr' he]
    apply hc.2 r hr' hrn
    by_contra! hn
    have e : get sa (r + 1) = i := by omega
    have hh := hr.2 (r + 1) (by omega) hrn
    rw [e] at hh
    omega

omit [Inhabited T] [LinearOrder T] in
theorem zero_cursor {s : Array T} {i : Int} {pref suff : List Int}
    (hc : range 0 (size s) = pref ++ i :: suff) :
    i = pref.length ∧ 0 ≤ i ∧ i < size s := by
  have he := range_cursor hc
  have hb := range_prefix_length hc
  simp [size] at hb
  exact ⟨by omega, by omega, by unfold size; omega⟩

theorem lcp_step {s : Array T} {sa rank lcp : Array Int} (valid : Valid s sa)
    (hr : Inverse sa rank (size s)) {i h result : Int} {p t c out : Nat}
    (hei : i = p) (hi : 0 ≤ i) (hin : i < size s) (hr0 : get rank i ≠ 0)
    (hcomp : Computed s sa lcp p) (hseed : Seed s sa rank p h)
    (ht : c ≤ t + 1 + 3 * s.size + 3 * p + h.toNat)
    (hresult : Longest s i (get sa (get rank i - 1)) result)
    (hle : h ≤ result) (hout : out = c + 2 + (result - h).toNat) :
    Computed s sa (set lcp (get rank i - 1) result) ((p : Int) + 1) ∧
      Seed s sa rank ((p : Int) + 1) (max 0 (result - 1)) ∧
      out ≤ t + 1 + 3 * s.size + 3 * (p + 1) + (max 0 (result - 1)).toNat := by
  have h0 := hseed.1
  rw [← hei] at hcomp ⊢
  exact ⟨computed_step valid hr hi hin hr0 hcomp hresult,
    next_seed valid hr hi hin hr0 hresult.1,
    by omega⟩

theorem lcp_spec (s : Array T) (sa : Array Int) (valid : Valid s sa)
    (hn0 : 0 < s.size) (hn : s.size ≤ 100000000) (t : Nat) :
    ⦃fun c => ⌜c = t⌝⦄ cp.lcp_array_vec_vec s sa
    ⦃⇓ lcp c => ⌜Computed s sa lcp (size s) ∧ c ≤ t + 1 + 7 * s.size⌝⦄ := by
  have hlen : (range 0 (size s)).length = s.size := by simp [size]
  mvcgen [cp.lcp_array_vec_vec]
  case inv1 =>
    exact ⇓⟨xs, rank⟩ c =>
      ⌜Inverse sa rank xs.prefix.length ∧ c ≤ t + 1 + s.size + xs.prefix.length⌝
  case inv2 =>
    rename_i _ _ _ _ rank _ _ _ _
    exact ⇓⟨xs, lcp, h⟩ c =>
      ⌜Computed s sa lcp xs.prefix.length ∧ Seed s sa rank xs.prefix.length h ∧
        c ≤ t + 1 + 3 * s.size + 3 * xs.prefix.length + h.toNat⌝
  case vc4.inv =>
    rename_i rank _ _ _ _ pref i suff _ state _ _ old _ _ _ j
    exact {
      cont := fun h c => ⌜Matches s i j h ∧ state.2 ≤ h ∧ c = old + 1 + (h - state.2).toNat⌝
      done := fun h c => ⌜Longest s i j h ∧ state.2 ≤ h ∧ c = old + 2 + (h - state.2).toNat⌝
      measure := fun h => (size s - i - h).toNat }
  all_goals simp +zetaDelta [hlen] at *
  case vc1.step =>
    rename_i pref i suff hcur rank c hinv _
    obtain ⟨he, hi, hhigh⟩ := zero_cursor hcur
    have hs := hinv.1
    rw [← he] at hs ⊢
    exact ⟨inverse_step valid hi hhigh hs, by have ht := hinv.2; omega⟩
  case vc2.pre =>
    refine ⟨⟨by simpa [size, replicate] using valid.length.symm,
      fun r h0 h1 => by omega⟩, ?_⟩
    simp [size]
    omega
  case vc3.step.isTrue =>
    rename_i rank _ _ _ pref i suff hc state _ _ c hinv _ hri hz
    obtain ⟨he, hi, hhigh⟩ := zero_cursor hc
    have h0 : state.2 = 0 := by
      have hs := hinv.2.1
      rw [← he] at hs
      have hp := hs.2.2
      have hnonneg := hs.1
      omega
    rw [← he]
    refine ⟨computed_skip valid hri.1 hi hhigh hz (he ▸ hinv.1), ?_, ?_⟩
    · refine ⟨by omega, by omega, fun bad => by omega⟩
    · have ht := hinv.2.2
      omega
  case vc5.step.isTrue =>
    rename_i h c hcont _ _ htest
    obtain ⟨hm, hle, ht⟩ := hcont
    have hbi := hm.2.2.2.1
    have hbj := hm.2.2.2.2.1
    refine ⟨⟨hm, ?_⟩, hle, by omega⟩
    rcases htest with (e | e) | e
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr e)
  case vc6.step.isFalse =>
    rename_i h c hcont _ _ _ htest
    obtain ⟨hm, hle, ht⟩ := hcont
    obtain ⟨⟨hi, hj⟩, he⟩ := htest
    exact ⟨⟨hm.extend hi hj he, by omega, by omega⟩, by omega⟩
  case vc7.step.isFalse.pre =>
    rename_i rank _ _ _ pref i suff hc state _ _ c hinv _ _ hri hz
    obtain ⟨he, hi, hhigh⟩ := zero_cursor hc
    have hs := hinv.2.1
    rw [← he] at hs
    refine ⟨seeded_match valid hri.1 hi hhigh hs hz, ?_⟩
    have h0 := hs.1
    unfold fuel size at *
    omega
  case vc8.step.isFalse.post.success.isTrue =>
    rename_i rank _ _ _ pref i suff hc state _ _ c hinv _ _ h _ _ out hd hri hz hp
    obtain ⟨he, hi, hhigh⟩ := zero_cursor hc
    have hh : max 0 (h - 1) = h - 1 := max_eq_right (by omega)
    have hnats : (h - 1).toNat = h.toNat - 1 := by omega
    simpa only [hh, hnats] using
      lcp_step valid hri.1 he hi hhigh hz hinv.1 hinv.2.1 hinv.2.2 hd.1 hd.2.1 hd.2.2
  case vc9.step.isFalse.post.success.isFalse =>
    rename_i rank _ _ _ pref i suff hc state _ _ c hinv _ _ h _ out hd hri hz hp
    obtain ⟨he, hi, hhigh⟩ := zero_cursor hc
    have h0 := hd.1.1.2.2.1
    have hh : max 0 (h - 1) = h := by rw [max_eq_left (by omega)]; omega
    simpa only [hh] using
      lcp_step valid hri.1 he hi hhigh hz hinv.1 hinv.2.1 hinv.2.2 hd.1 hd.2.1 hd.2.2
  case vc10.post.success.pre =>
    rename_i rank _ c _ hinv
    have hsz : 0 ≤ size s - 1 := by unfold size; omega
    refine ⟨⟨by simp [size, replicate]; omega, ?_⟩, ⟨by omega, hsz.trans (by omega), ?_⟩, ?_⟩
    · intro r hr0 hrn hbad
      have hh := valid.in_bounds (r + 1) (by omega) hrn
      omega
    · omega
    · have ht := hinv.2
      simp [size]
      omega
  case vc11.post.success.post.success =>
    rename_i state _ c hinv
    have hs := hinv.1.1
    have hh := hinv.2.1.2.1
    have ht := hinv.2.2
    exact ⟨hinv.1, by unfold size at *; omega⟩

end

def byteValue (x : Int) : Int := if x < 0 then x + 256 else x

def ByteEncoding (s : Array Int) : Prop :=
  (∀ i, 0 ≤ i → i < size s → -128 ≤ get s i ∧ get s i < 128) ∨
  (∀ i, 0 ≤ i → i < size s → 0 ≤ get s i ∧ get s i < 256)

@[simp] theorem size_bytes (s : Array Int) : size (s.map byteValue) = size s := by simp [size]

theorem get_byte {s : Array Int} {i : Int} (hi : 0 ≤ i) (hin : i < size s) :
    get (s.map byteValue) i = byteValue (get s i) := by
  have hn : i.toNat < s.size := by unfold size at hin; omega
  simp [get, getElem!_pos, hn]

theorem bytes_injective {s : Array Int} (henc : ByteEncoding s) {i j : Int}
    (hi : 0 ≤ i) (hin : i < size s) (hj : 0 ≤ j) (hjn : j < size s)
    (e : get (s.map byteValue) i = get (s.map byteValue) j) : get s i = get s j := by
  rw [get_byte hi hin, get_byte hj hjn, byteValue, byteValue] at e
  rcases henc with hs | hu
  · obtain ⟨_, _⟩ := hs i hi hin
    obtain ⟨_, _⟩ := hs j hj hjn
    split at e <;> split at e <;> omega
  · obtain ⟨h0, _⟩ := hu i hi hin
    obtain ⟨h0', _⟩ := hu j hj hjn
    simpa [show ¬ get s i < 0 by omega, show ¬ get s j < 0 by omega] using e

theorem longest_bytes {s : Array Int} (henc : ByteEncoding s) {i j h : Int}
    (hm : Longest (s.map byteValue) i j h) : Longest s i j h := by
  obtain ⟨⟨hi, hj, hh, hbi, hbj, heq⟩, hstop⟩ := hm
  simp only [size_bytes] at hbi hbj hstop
  refine ⟨⟨hi, hj, hh, hbi, hbj, ?_⟩, ?_⟩
  · intro k h0 hlt
    exact bytes_injective henc (by omega) (by omega) (by omega) (by omega) (heq k h0 hlt)
  · by_cases hni : i + h = size s
    · exact Or.inl hni
    · by_cases hnj : j + h = size s
      · exact Or.inr (Or.inl hnj)
      · refine Or.inr (Or.inr (fun e => ?_))
        have hn := (hstop.resolve_left hni).resolve_left hnj
        apply hn
        rw [get_byte (by omega) (by omega), get_byte (by omega) (by omega), e]

theorem copy_byte_step {s symbols : Array Int} {pref suff : List Int} {i value : Int} {t c : Nat}
    (hn : s.size ≤ 100000000)
    (hc : range 0 (toSigned 32 (UInt64.ofInt (size s)).toNat) = pref ++ i :: suff)
    (hinv : size symbols = size s ∧
      (∀ k, 0 ≤ k → k < (pref.length : Int) → get symbols k = byteValue (get s k)) ∧
      c ≤ t + 1 + s.size + pref.length)
    (hval : value = byteValue (get s i)) :
    size (set symbols i value) = size s ∧
      (∀ k, 0 ≤ k → k < (pref.length : Int) + 1 → get (set symbols i value) k = byteValue (get s k)) ∧
      c + 1 ≤ t + 1 + s.size + (pref.length + 1) := by
  rw [CharCount.signed_size s (by omega)] at hc
  obtain ⟨he, hi, hhigh⟩ := zero_cursor (s := s) hc
  have hin : i < size symbols := by rw [hinv.1]; exact hhigh
  refine ⟨by simpa [size] using hinv.1, ?_, by have ht := hinv.2.2; omega⟩
  intro k hk hk'
  by_cases hki : k = i
  · subst k
    rwa [get_set_at hi hin]
  · rw [get_set_other hi hin hk hki]
    exact hinv.2.1 k hk (by omega)

theorem lcp_string_spec (s : Array Int) (sa : Array Int) (henc : ByteEncoding s)
    (valid : Valid (s.map byteValue) sa) (hn0 : 0 < s.size) (hn : s.size ≤ 100000000) (t : Nat) :
    ⦃fun c => ⌜c = t⌝⦄ cp.lcp_array_string_vec s sa
    ⦃⇓ lcp c => ⌜Computed s sa lcp (size s) ∧ c ≤ t + 2 + 9 * s.size⌝⦄ := by
  have hcast := CharCount.signed_size s (by omega)
  have call_spec (symbols : Array Int) :
      ⦃fun c => ⌜symbols = s.map byteValue ∧ c ≤ t + 1 + 2 * s.size⌝⦄ cp.lcp_array_vec_vec symbols sa
      ⦃⇓ lcp c => ⌜Computed s sa lcp (size s) ∧ c ≤ t + 2 + 9 * s.size⌝⦄ := by
    apply Triple.iff.mpr
    intro c hc
    change symbols = s.map byteValue ∧ c ≤ t + 1 + 2 * s.size at hc
    obtain ⟨rfl, hc⟩ := hc
    obtain ⟨lcp, out, he, hs, htime⟩ := run_of_triple
      (lcp_spec (s.map byteValue) sa valid (by simpa using hn0) (by simpa using hn) c)
    simp [wp, he]
    refine ⟨⟨by simpa using hs.1, ?_⟩, ?_⟩
    · intro r h0 h1 hr
      exact longest_bytes henc (hs.2 r h0 (by simpa using h1) (by simpa using hr))
    · simp at htime
      omega
  mvcgen [cp.lcp_array_string_vec, call_spec]
  case inv1 =>
    exact ⇓⟨xs, symbols⟩ c =>
      ⌜size symbols = size s ∧
        (∀ i, 0 ≤ i → i < (xs.prefix.length : Int) → get symbols i = byteValue (get s i)) ∧
        c ≤ t + 1 + s.size + xs.prefix.length⌝
  all_goals simp +zetaDelta [hcast] at *
  case vc1.step.isTrue =>
    rename_i hc symbols c hi _ _ _ _ htest
    exact copy_byte_step hn hc hi (by simp [byteValue, htest])
  case vc2.step.isFalse =>
    rename_i hc symbols c hi _ _ _ htest
    exact copy_byte_step hn hc hi (by simp [byteValue, not_lt_of_ge htest])
  case vc3.pre =>
    exact ⟨by simp [size, replicate], fun _ _ _ => by omega, by omega⟩
  case vc4.post.success =>
    rename_i symbols c _ hinv
    refine ⟨array_ext_int (by simpa using hinv.1) ?_, by have ht := hinv.2.2; omega⟩
    intro j hj hjn
    have hbound : j < size s := by simpa using hjn
    rw [get_byte hj hbound]
    exact hinv.2.1 j hj hbound

end Proofs.Cpp.LcpArray
