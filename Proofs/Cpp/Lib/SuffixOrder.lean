import Proofs.Cpp.Lib.CommonPrefix

/-! Strict lexicographic suffix order and the suffix array specification. -/

open Proofs.Cpp Proofs.Cpp.CommonPrefix

namespace Proofs.Cpp.SuffixOrder

variable {T : Type} [Inhabited T] [LinearOrder T]

/-- Strict lexicographic order of suffixes, including the shorter-prefix rule. -/
def SuffixLT (s : Array T) (i j : Int) : Prop :=
  ∃ h, Matches s i j h ∧
    ((i + h = size s ∧ j + h < size s) ∨
     (i + h < size s ∧ j + h < size s ∧ get s (i + h) < get s (j + h)))

theorem SuffixLT.asymm {s : Array T} {i j : Int}
    (hij : SuffixLT s i j) (hji : SuffixLT s j i) : False := by
  obtain ⟨a, ha, e⟩ := hij
  obtain ⟨b, hb, f⟩ := hji
  rcases lt_trichotomy a b with h | rfl | h
  · rcases e with ⟨e, _⟩ | ⟨_, _, e⟩
    · have := hb.2.2.2.2.1
      omega
    · have he := hb.2.2.2.2.2 a ha.2.2.1 h
      exact lt_irrefl _ (he ▸ e)
  · rcases e with ⟨e, e'⟩ | ⟨e, e', hel⟩ <;>
      rcases f with ⟨f, f'⟩ | ⟨f, f', hfl⟩
    · omega
    · omega
    · omega
    · exact lt_asymm hel hfl
  · rcases f with ⟨f, _⟩ | ⟨_, _, f⟩
    · have := ha.2.2.2.2.1
      omega
    · have he := ha.2.2.2.2.2 b hb.2.2.1 h
      exact lt_irrefl _ (he ▸ f)

theorem SuffixLT.trans {s : Array T} {i j k : Int}
    (hij : SuffixLT s i j) (hjk : SuffixLT s j k) : SuffixLT s i k := by
  obtain ⟨a, ⟨hi, _, ha, hia, hja, hab⟩, hcmpa⟩ := hij
  obtain ⟨b, ⟨_, hk, hb, hjb, hkb, hbc⟩, hcmpb⟩ := hjk
  have hm : Matches s i k (min a b) := by
    refine ⟨hi, hk, le_min ha hb, ?_, ?_, ?_⟩
    · have := min_le_left a b
      omega
    · have := min_le_right a b
      omega
    · intro d hd hlt
      exact (hab d hd (lt_of_lt_of_le hlt (min_le_left _ _))).trans
        (hbc d hd (lt_of_lt_of_le hlt (min_le_right _ _)))
  refine ⟨min a b, hm, ?_⟩
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · rw [min_eq_left (le_of_lt hlt)]
    rcases hcmpa with ⟨he, _⟩ | ⟨hs, _, he⟩
    · exact Or.inl ⟨he, by omega⟩
    · rw [hbc a ha hlt] at he
      exact Or.inr ⟨hs, by omega, he⟩
  · rw [min_self]
    rcases hcmpa with ⟨he, hj⟩ | ⟨hs, hj, hlt⟩ <;>
      rcases hcmpb with ⟨he', _⟩ | ⟨_, hks, hgt⟩
    · omega
    · exact Or.inl ⟨he, hks⟩
    · omega
    · exact Or.inr ⟨hs, hks, lt_trans hlt hgt⟩
  · rw [min_eq_right (le_of_lt hgt)]
    rcases hcmpb with ⟨he, _⟩ | ⟨_, hks, he⟩
    · omega
    · rw [← hab b hb hgt] at he
      exact Or.inr ⟨by omega, hks, he⟩

theorem SuffixLT.shift {s : Array T} {i j : Int}
    (hlt : SuffixLT s i j) (hn : i < size s)
    (he : get s i = get s j) : SuffixLT s (i + 1) (j + 1) := by
  obtain ⟨h, ⟨hi, hj, hh, hb, hb', heq⟩, hcmp⟩ := hlt
  have hp : 1 ≤ h := by
    by_contra! hlt
    have hz : h = 0 := by omega
    subst h
    simp only [Int.add_zero] at hcmp
    rcases hcmp with ⟨e, _⟩ | ⟨_, _, e⟩
    · omega
    · exact lt_irrefl _ (he ▸ e)
  refine ⟨h - 1, ⟨by omega, by omega, by omega, by omega, by omega, ?_⟩, ?_⟩
  · intro k hk hk'
    simpa only [← Int.add_assoc] using heq (1 + k) (by omega) (by omega)
  · rwa [show i + 1 + (h - 1) = i + h by omega, show j + 1 + (h - 1) = j + h by omega]

theorem between_matches {s : Array T} {a b c k : Int}
    (hab : SuffixLT s a b) (hbc : SuffixLT s b c) (hm : Matches s a c k) :
    Matches s b c k := by
  obtain ⟨x, hx, hcmpx⟩ := hab
  obtain ⟨y, hy, hcmpy⟩ := hbc
  rcases hm with ⟨_, hc, hk, haend, hcend, heq⟩
  have hxy : k ≤ x ∨ k ≤ y := by
    by_contra! hn
    have h0x := hx.2.2.1
    have h0y := hy.2.2.1
    rcases lt_trichotomy x y with h | rfl | h
    · have e := (heq x h0x hn.1).trans (hy.2.2.2.2.2 x h0x h).symm
      rcases hcmpx with ⟨h', _⟩ | ⟨_, _, h'⟩
      · omega
      · exact lt_irrefl _ (e ▸ h')
    · have e := heq x h0x hn.1
      rcases hcmpx with ⟨h', _⟩ | ⟨_, hbx, h'⟩
      · omega
      · rcases hcmpy with ⟨hy', _⟩ | ⟨_, _, hy'⟩
        · omega
        · exact lt_irrefl _ (e ▸ lt_trans h' hy')
    · have e := (hx.2.2.2.2.2 y h0y h).symm.trans (heq y h0y hn.2)
      rcases hcmpy with ⟨h', _⟩ | ⟨_, _, h'⟩
      · have := hx.2.2.2.2.1
        omega
      · exact lt_irrefl _ (e ▸ h')
  rcases hxy with h | h
  · refine ⟨hx.2.1, hc, hk, ?_, hcend, ?_⟩
    · have := hx.2.2.2.2.1
      omega
    · intro d hd hd'
      exact (hx.2.2.2.2.2 d hd (by omega)).symm.trans (heq d hd hd')
  · exact ⟨hy.1, hc, hk, by have := hy.2.2.2.1; omega, hcend,
      fun d hd hd' => hy.2.2.2.2.2 d hd (by omega)⟩

structure Valid (s : Array T) (sa : Array Int) : Prop where
  length : size sa = size s
  in_bounds : ∀ r, 0 ≤ r → r < size s → 0 ≤ get sa r ∧ get sa r < size s
  injective : ∀ r t, 0 ≤ r → r < size s → 0 ≤ t → t < size s → get sa r = get sa t → r = t
  surjective : ∀ i, 0 ≤ i → i < size s → ∃ r, 0 ≤ r ∧ r < size s ∧ get sa r = i
  sorted : ∀ r t, 0 ≤ r → r < t → t < size s → SuffixLT s (get sa r) (get sa t)

theorem sorted_of_adjacent {s : Array T} {sa : Array Int}
    (hs : ∀ r, 0 ≤ r → r + 1 < size s → SuffixLT s (get sa r) (get sa (r + 1))) :
    ∀ r t, 0 ≤ r → r < t → t < size s → SuffixLT s (get sa r) (get sa t) := by
  intro r t h0 hrt htn
  have chain (d : Nat) (hd : r + (d : Int) + 1 < size s) :
      SuffixLT s (get sa r) (get sa (r + (d : Int) + 1)) := by
    induction d with
    | zero => simpa using hs r h0 (by simpa using hd)
    | succ d ih =>
      have hprev := ih (by omega)
      have hstep := hs (r + (d : Int) + 1) (by omega) (by omega)
      have h := hprev.trans hstep
      rw [show r + (d : Int) + 1 + 1 = r + ((d + 1 : Nat) : Int) + 1 by omega] at h
      exact h
  have he : r + ((t - r - 1).toNat : Int) + 1 = t := by omega
  have h := chain (t - r - 1).toNat (by omega)
  rwa [he] at h

end Proofs.Cpp.SuffixOrder
