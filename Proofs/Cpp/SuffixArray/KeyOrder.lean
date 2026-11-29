import Proofs.Cpp.SuffixArray.InitialKeys

open Proofs.Cpp

namespace Proofs.Cpp.SuffixArray

def KeyLT (s : Array Int) (strict : Bool) (i j : Int) : Prop :=
  inductionKey s strict i < inductionKey s strict j

theorem KeyLT.asymm {s : Array Int} {strict : Bool} {i j : Int}
    (h : KeyLT s strict i j) (h' : KeyLT s strict j i) : False :=
  lt_asymm h h'

theorem KeyLT.trans {s : Array Int} {strict : Bool} {i j k : Int}
    (h : KeyLT s strict i j) (h' : KeyLT s strict j k) : KeyLT s strict i k :=
  lt_trans h h'

theorem inductionKey_getLast (s : Array Int) (strict : Bool) (i : Int) :
    (inductionKey s strict i).getLast? = some (blockEnd s strict i) := by
  simp [inductionKey, List.getLast?_append]

theorem inductionKey_injective {s : Array Int} {strict : Bool} {i j : Int}
    (hn : 1 < size s) (hi : i < size s) (hj : j < size s)
    (hp : ∀ k, 0 ≤ k → k < size s - 1 → 0 < get s k)
    (hz : get s (size s - 1) = 0) (he : inductionKey s strict i = inductionKey s strict j) :
    i = j := by
  have h1 := congrArg List.getLast? he
  rw [inductionKey_getLast, inductionKey_getLast, Option.some.injEq] at h1
  have h2 := congrArg List.length he
  simp only [inductionKey, List.length_append, List.length_singleton, typedBlock_size] at h2
  have hib := (blockEnd_bounds (strict := strict) hn hi hp hz).1
  have hjb := (blockEnd_bounds (strict := strict) hn hj hp hz).1
  omega

theorem inductionKey_head {s : Array Int} {strict : Bool} {i : Int}
    (h : i ≤ blockEnd s strict i) : ∃ rest, inductionKey s strict i = typedSymbol s i :: rest := by
  unfold inductionKey
  dsimp only
  rw [typedBlock_tail s h, List.cons_append]
  exact ⟨_, rfl⟩

private theorem lex_heads {a b : Int} {as bs : List Int}
    (h : List.Lex (· < ·) (a :: as) (b :: bs)) : a ≤ b := by
  cases h with
  | rel h => exact le_of_lt h
  | cons h => exact le_refl _

theorem key_head_mono {s : Array Int} {strict : Bool} {i j : Int}
    (hn : 1 < size s) (hi : i < size s) (hj : j < size s)
    (hp : ∀ k, 0 ≤ k → k < size s - 1 → 0 < get s k)
    (hz : get s (size s - 1) = 0) (h : KeyLT s strict i j) :
    get s i ≤ get s j ∧ (get s i = get s j → IsS s i → IsS s j) := by
  obtain ⟨v, hv⟩ := inductionKey_head (blockEnd_bounds (strict := strict) hn hi hp hz).1
  obtain ⟨w, hw⟩ := inductionKey_head (blockEnd_bounds (strict := strict) hn hj hp hz).1
  change List.Lex (· < ·) (inductionKey s strict i) (inductionKey s strict j) at h
  rw [hv, hw] at h
  have leading := lex_heads h
  rcases lt_or_eq_of_le leading with hlt | he
  · rcases typedSymbol_lt.mp hlt with h | ⟨he, hn, hs⟩
    · exact ⟨le_of_lt h, by omega⟩
    · exact ⟨le_of_eq he, fun _ _ => hs⟩
  · obtain ⟨he, ht⟩ := typedSymbol_eq.mp he
    exact ⟨le_of_eq he, fun _ => ht.mp⟩

theorem key_head_lt {s : Array Int} {strict : Bool} {i j : Int}
    (hn : 1 < size s) (hi : i < size s) (hj : j < size s)
    (hp : ∀ k, 0 ≤ k → k < size s - 1 → 0 < get s k)
    (hz : get s (size s - 1) = 0) (hlt : typedSymbol s i < typedSymbol s j) :
    KeyLT s strict i j := by
  obtain ⟨v, hv⟩ := inductionKey_head (blockEnd_bounds (strict := strict) hn hi hp hz).1
  obtain ⟨w, hw⟩ := inductionKey_head (blockEnd_bounds (strict := strict) hn hj hp hz).1
  change List.Lex (· < ·) (inductionKey s strict i) (inductionKey s strict j)
  rw [hv, hw]
  exact List.Lex.rel hlt

theorem key_compare_tails {s : Array Int} {strict : Bool} {i j : Int}
    (hn : 1 < size s) (hi : i < size s) (hj : j < size s)
    (hp : ∀ k, 0 ≤ k → k < size s - 1 → 0 < get s k)
    (hz : get s (size s - 1) = 0)
    (hei : blockEnd s strict i = blockEnd s strict (i + 1))
    (hej : blockEnd s strict j = blockEnd s strict (j + 1))
    (hc : typedSymbol s i = typedSymbol s j) :
    KeyLT s strict i j ↔ KeyLT s strict (i + 1) (j + 1) := by
  change List.Lex (· < ·) (inductionKey s strict i) (inductionKey s strict j) ↔ _
  rw [inductionKey_cons (blockEnd_bounds hn hi hp hz).1 hei,
      inductionKey_cons (blockEnd_bounds hn hj hp hz).1 hej, hc]
  exact List.lex_cons_iff

theorem key_compare_lms_seeds {s : Array Int} {i j : Int}
    (hn : 1 < size s) (hi : LMS s i) (hj : LMS s j)
    (hp : ∀ k, 0 ≤ k → k < size s - 1 → 0 < get s k)
    (hz : get s (size s - 1) = 0) (hc : get s i = get s j) (hij : i < j) :
    KeyLT s false i j := by
  have h1 := blockEnd_spec (strict := false) hn hi.2.1 hp hz
  have h2 := blockEnd_spec (strict := false) hn hj.2.1 hp hz
  simp only [blockStart, Bool.false_and, Bool.false_eq_true, ite_false] at h1 h2
  have he1 := h1.unique (NextLms.at_lms hi)
  have he2 := h2.unique (NextLms.at_lms hj)
  have hs := typedSymbol_eq.mpr ⟨hc, iff_of_true hi.2.2.2 hj.2.2.2⟩
  change List.Lex (· < ·) (inductionKey s false i) (inductionKey s false j)
  simp only [inductionKey, he1, he2]
  rw [typedBlock_tail s (le_refl i), typedBlock_tail s (le_refl j), hs]
  have empty (k : Int) : typedBlock s (k + 1) k = [] := by
    unfold typedBlock
    rw [sub_self]
    simp
  rw [empty, empty]
  exact .cons (.rel hij)

end Proofs.Cpp.SuffixArray
