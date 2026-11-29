import Proofs.Cpp.Gen.SuffixArray
import Proofs.Cpp.Lib.CommonPrefix

open Std.Do Proofs.Cpp Proofs.Cpp.CommonPrefix Proofs.Cpp.Gen

namespace Proofs.Cpp.SuffixArray

def frequency (s : Array Int) (p : Nat) (c : Int) : Int :=
  (List.range p).countP (fun i : Nat => decide (get s (i : Int) = c))

def below (s : Array Int) (p : Nat) (c : Int) : Int :=
  (List.range p).countP (fun i : Nat => decide (get s (i : Int) < c))

theorem frequency_succ (s : Array Int) (p : Nat) (c : Int) :
    frequency s (p + 1) c = frequency s p c + if get s (p : Int) = c then 1 else 0 := by
  by_cases h : s[p]! = c <;> simp [frequency, List.range_succ, h]

theorem below_succ (s : Array Int) (p : Nat) (c : Int) :
    below s (p + 1) c = below s p c + if get s (p : Int) < c then 1 else 0 := by
  by_cases h : s[p]! < c <;> simp [below, List.range_succ, h]

theorem below_shift (s : Array Int) (p : Nat) (c : Int) :
    below s p c + frequency s p c = below s p (c + 1) := by
  induction p with
  | zero => simp [below, frequency]
  | succ p ih =>
    rw [below_succ, below_succ, frequency_succ]
    by_cases h : get s (p : Int) < c <;>
      by_cases he : get s (p : Int) = c <;>
      by_cases h' : get s (p : Int) < c + 1 <;>
      simp only [h, he, h', ite_true, ite_false] <;> omega

def Bounded (s : Array Int) (upper : Int) : Prop :=
  ∀ i : Nat, i < s.size → 0 ≤ get s (i : Int) ∧ get s (i : Int) ≤ upper

theorem below_zero {s : Array Int} {p : Nat} {upper : Int} (hs : Bounded s upper) (hp : p ≤ s.size) :
    below s p 0 = 0 := by
  induction p with
  | zero => simp [below]
  | succ p ih =>
    have hn := (hs p (by omega)).1
    rw [below_succ, ih (by omega), ite_eq_right (not_lt_of_ge hn)]
    rfl

theorem frequency_neg_one {s : Array Int} {p : Nat} {upper : Int} (hs : Bounded s upper) (hp : p ≤ s.size) :
    frequency s p (-1) = 0 := by
  induction p with
  | zero => simp [frequency]
  | succ p ih =>
    have hn := (hs p (by omega)).1
    rw [frequency_succ, ih (by omega), ite_eq_right (by omega)]
    rfl

def Histogram (s a : Array Int) (upper : Int) (p : Nat) : Prop :=
  size a = upper + 2 ∧ ∀ c, 0 ≤ c → c < upper + 2 → get a c = frequency s p (c - 1)

def Boundaries (s a : Array Int) (upper p : Int) : Prop :=
  size a = upper + 2 ∧ ∀ c, 0 ≤ c → c < upper + 2 →
    get a c = if c ≤ p then below s s.size c else frequency s s.size (c - 1)

theorem histogram_step {s a : Array Int} {p : Nat} {upper i : Int}
    (h : Histogram s a upper p) (he : i = p) (hb : Bounded s upper) (hp : p < s.size) :
    Histogram s (set a (get s i + 1) (get a (get s i + 1) + 1)) upper (p + 1) := by
  subst i
  obtain ⟨hlo, hhi⟩ := hb p hp
  have hwrite : get s (p : Int) + 1 < size a := by rw [h.1]; omega
  refine ⟨by simpa [size] using h.1, ?_⟩
  intro c hc hcn
  rw [frequency_succ]
  by_cases e : c = get s (p : Int) + 1
  · subst c
    rw [get_set_at (by omega) hwrite, h.2 _ (by omega) (by omega)]
    have hz : get s (p : Int) + 1 - 1 = get s (p : Int) := by omega
    simp only [hz, ite_true]
  · rw [get_set_other (by omega) hwrite hc e, h.2 c hc hcn]
    have hf : ¬get s (p : Int) = c - 1 := by omega
    simp only [hf, ite_false, add_zero]

theorem histogram_finish {s a : Array Int} {upper : Int} (hb : Bounded s upper)
    (h : Histogram s a upper s.size) : Boundaries s a upper 0 := by
  refine ⟨h.1, ?_⟩
  intro c hc hcn
  rw [h.2 c hc hcn]
  by_cases e : c = 0
  · subst c
    simpa [below_zero hb (le_refl s.size)] using frequency_neg_one hb (le_refl s.size)
  · rw [ite_eq_right (by omega)]

theorem boundaries_step {s a : Array Int} {p upper : Int}
    (hp : 0 ≤ p) (hpin : p + 1 < upper + 2) (h : Boundaries s a upper p) :
    Boundaries s (set a (p + 1) (get a (p + 1) + get a p)) upper (p + 1) := by
  have hwrite : p + 1 < size a := by rw [h.1]; omega
  refine ⟨by simpa [size] using h.1, ?_⟩
  intro c hc hcn
  by_cases e : c = p + 1
  · subst c
    rw [get_set_at (by omega) hwrite, h.2 (p + 1) (by omega) hpin, h.2 p hp (by omega)]
    simp [show ¬ p + 1 ≤ p by omega, show p + 1 - 1 = p by omega, add_comm, below_shift]
  · rw [get_set_other (by omega) hwrite hc e, h.2 c hc hcn]
    have he : c ≤ p ↔ c ≤ p + 1 := by omega
    simp only [he]

theorem bucket_boundaries_spec (s : Array Int) (upper : Int) (hu : 0 ≤ upper) (hs : Bounded s upper)
    (t : Nat) :
    ⦃fun c => ⌜c = t⌝⦄ cp.suffix_array_detail.bucket_boundaries s upper
    ⦃⇓ buckets c => ⌜Boundaries s buckets upper (upper + 1) ∧
      c ≤ t + 1 + s.size + 3 * (upper + 2).toNat⌝⦄ := by
  have hlen : (range 0 (size s)).length = s.size := by simp [size]
  mvcgen [cp.suffix_array_detail.bucket_boundaries]
  case inv1 =>
    exact ⇓⟨xs, a⟩ c =>
      ⌜Histogram s a upper xs.prefix.length ∧ c ≤ t + 1 + (upper + 2).toNat + xs.prefix.length⌝
  case inv2 =>
    exact ⇓⟨xs, a⟩ c =>
      ⌜Boundaries s a upper xs.prefix.length ∧ c ≤ t + 1 + (upper + 2).toNat + s.size + xs.prefix.length⌝
  all_goals simp +zetaDelta [hlen] at *
  case vc1.step =>
    rename_i pref i suff hc a c hinv _
    have he := range_cursor hc
    simp only [zero_add] at he
    have hp := range_prefix_length hc
    change pref.length < (size s - 0).toNat at hp
    exact ⟨histogram_step hinv.1 he hs (by simpa [size] using hp), by have ht := hinv.2; omega⟩
  case vc2.pre =>
    refine ⟨⟨by simp [size, replicate]; omega, ?_⟩, by omega⟩
    intro c hc hn
    have hcn : c.toNat < (upper + 2).toNat := by omega
    simp [frequency, get, replicate, getElem!_pos, hcn]
  case vc3.step =>
    rename_i pref i suff hc a c hinv _ _
    have he := range_cursor hc
    have hp := range_prefix_length hc
    have hbound : (pref.length : Int) + 1 < upper + 2 := by omega
    have h := boundaries_step (by omega : 0 ≤ (pref.length : Int)) hbound hinv.1
    rw [he, show 1 + (pref.length : Int) - 1 = (pref.length : Int) by omega,
      show 1 + (pref.length : Int) = (pref.length : Int) + 1 by omega]
    exact ⟨h, by have ht := hinv.2; omega⟩
  case vc4.post.success.pre =>
    have hi := ‹Histogram s _ upper s.size ∧ _›
    exact ⟨histogram_finish hs hi.1, hi.2⟩
  case vc5.post.success.post.success =>
    rename_i a c hinv _
    obtain ⟨h, ht⟩ := hinv
    rw [range_length] at h ht
    have he : (((upper + 2 - 1).toNat : Nat) : Int) = upper + 1 := by omega
    rw [he] at h
    have hsize := h.1
    unfold size at hsize
    exact ⟨h, by omega⟩

end Proofs.Cpp.SuffixArray
