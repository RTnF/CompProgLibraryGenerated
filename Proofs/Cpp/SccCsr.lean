import Proofs.Cpp.CsrBuild

/-! # The CSR arrays of `scc` as a graph

From `csr_build_spec`: `head[k]` is the number of edges with source below `k`, and edge `i` (source `u`) lands at
`head[u] + (the number of earlier edges with source u)`. So the slots `head[u] .. head[u + 1])` hold exactly the
targets of the edges leaving `u` (`csr_arc_iff`).
-/

open Proofs.Cpp Proofs.CsrBuildMath

namespace Proofs.Cpp.SccCsr

/-- Every rank below the out-degree is the rank of some edge. -/
theorem cnt_surj (F : Nat → Nat) (u : Nat) : ∀ m r, r < cnt F u m → ∃ i < m, F i = u ∧ cnt F u i = r := by
  intro m
  induction m with
  | zero => intro r h; simp [cnt] at h
  | succ m ih =>
    intro r h
    rw [cnt_succ] at h
    by_cases hr : r < cnt F u m
    · obtain ⟨i, hi, e1, e2⟩ := ih r hr
      exact ⟨i, by omega, e1, e2⟩
    · by_cases hF : F m = u
      · rw [if_pos hF] at h
        exact ⟨m, by omega, hF, by omega⟩
      · rw [if_neg hF] at h; omega

theorem ocnt_succ_k (F : Nat → Nat) (m k : Nat) : ocnt F m (k + 1) = ocnt F m k + cnt F k m := rfl

/-- The arcs of the CSR arrays are the edges. `head[k] = ocnt` and the placement of every edge come from
`csr_build_spec`. -/
theorem csr_arc_iff (n : Nat) (fr to_ head target : Array Int)
    (hF : ∀ i, i < fr.size → 0 ≤ fr[i]! ∧ fr[i]! < n)
    (hhead : ∀ k, k ≤ n → head[k]! = (ocnt (CsrBuild.src fr) fr.size k : Int))
    (htarget : ∀ i, i < fr.size → target[ocnt (CsrBuild.src fr) fr.size (fr[i]!).toNat +
      cnt (CsrBuild.src fr) (fr[i]!).toNat i]! = to_[i]!)
    (u : Nat) (hu : u < n) (w : Int) :
    (∃ k : Nat, head[u]! ≤ (k : Int) ∧ (k : Int) < head[u + 1]! ∧ target[k]! = w) ↔
      ∃ i < fr.size, fr[i]! = (u : Int) ∧ to_[i]! = w := by
  rw [hhead u (by omega), hhead (u + 1) (by omega), ocnt_succ_k]
  constructor
  · rintro ⟨k, h1, h2, h3⟩
    obtain ⟨i, hi, e1, e2⟩ := cnt_surj (CsrBuild.src fr) u fr.size (k - ocnt (CsrBuild.src fr) fr.size u) (by omega)
    refine ⟨i, hi, ?_, ?_⟩
    · have := hF i hi; unfold CsrBuild.src at e1; omega
    · have hfi : (fr[i]!).toNat = u := e1
      have := htarget i hi
      rw [hfi, e2, show ocnt (CsrBuild.src fr) fr.size u + (k - ocnt (CsrBuild.src fr) fr.size u) = k by omega] at this
      rw [← this, h3]
  · rintro ⟨i, hi, e1, e2⟩
    have hfi : (fr[i]!).toNat = u := by omega
    have hlt := cnt_lt (CsrBuild.src fr) hi
    have hsrc : CsrBuild.src fr i = u := hfi
    rw [hsrc] at hlt
    refine ⟨ocnt (CsrBuild.src fr) fr.size u + cnt (CsrBuild.src fr) u i, by omega, by push_cast; omega, ?_⟩
    have := htarget i hi
    rw [hfi] at this
    rw [this, e2]

end Proofs.Cpp.SccCsr

namespace Proofs.Cpp.SccCsr

/-- An edge of the input. -/
def Adj (edges : Array (Int × Int)) (u w : Nat) : Prop := ∃ e < edges.size, edges[e]! = ((u : Int), (w : Int))

/-- Reachability along the input edges. -/
inductive Path (edges : Array (Int × Int)) : Nat → Nat → Prop where
  | refl (u : Nat) : Path edges u u
  | step {u v w : Nat} : Adj edges u v → Path edges v w → Path edges u w

theorem Path.trans {edges : Array (Int × Int)} {u v w : Nat} (h1 : Path edges u v) (h2 : Path edges v w) :
    Path edges u w := by
  induction h1 with
  | refl => exact h2
  | step e _ ih => exact Path.step e (ih h2)

end Proofs.Cpp.SccCsr
