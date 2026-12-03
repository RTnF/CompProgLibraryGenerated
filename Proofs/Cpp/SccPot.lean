import Proofs.Cpp.Lib.Basic

/-! # The potential of the DFS of `scc`

`rem v`: the arcs of `v` still to scan, plus 3 while `v` is white and 1 while active. `pot = Σ_v rem v` drops by at least 1 in every
step that does not pop the call stack; the total work is bounded by `pot` at the start, `m + 3 n`. -/

open Proofs.Cpp

namespace Proofs.Cpp.Scc

/-- Unfinished work of vertex `v`: its arcs still to scan, plus 3 while white and 1 while active. -/
def rem (N : Nat) (head ord it : Array Int) (v : Nat) : Nat :=
  if ord[v]! = -1 then (head[v + 1]! - head[v]!).toNat + 3
  else (head[v + 1]! - it[v]!).toNat + (if ord[v]! = N then 0 else 1)

/-- The potential. -/
def pot (N : Nat) (head ord it : Array Int) : Nat := ((List.range N).map (rem N head ord it)).sum

theorem sum_update (N w : Nat) (hw : w < N) (f g : Nat → Nat) (h : ∀ v, v ≠ w → f v = g v) :
    ((List.range N).map f).sum + g w = ((List.range N).map g).sum + f w := by
  have e : List.range N = List.range w ++ w :: (List.range (N - w - 1)).map (w + 1 + ·) := by
    rw [show N = (w + 1) + (N - w - 1) by omega, List.range_add, List.range_succ]
    simp only [List.append_assoc, List.singleton_append]
    simp only [show w + 1 + (N - w - 1) - w - 1 = N - w - 1 by omega]
  rw [e]
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
  have h1 : (List.range w).map f = (List.range w).map g :=
    List.map_congr_left (fun v hv => h v (by simp at hv; omega))
  have h2 : ((List.range (N - w - 1)).map (w + 1 + ·)).map f = ((List.range (N - w - 1)).map (w + 1 + ·)).map g :=
    List.map_congr_left (fun v hv => h v (by simp at hv; omega))
  rw [h1, h2]; omega

theorem pot_update (N w : Nat) (hw : w < N) (head ord it ord' it' : Array Int)
    (h : ∀ v, v ≠ w → ord'[v]! = ord[v]! ∧ it'[v]! = it[v]!) :
    pot N head ord' it' + rem N head ord it w = pot N head ord it + rem N head ord' it' w := by
  unfold pot
  have := sum_update N w hw (rem N head ord' it') (rem N head ord it) (fun v hv => by
    unfold rem; rw [(h v hv).1, (h v hv).2])
  omega

theorem sum_tele (head : Array Int) (hmono : ∀ u < N, head[u]! ≤ head[u + 1]!) :
    ((List.range N).map (fun v => (head[v + 1]! - head[v]!).toNat)).sum = (head[N]! - head[0]!).toNat := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih (fun u hu => hmono u (by omega))]
    simp
    have := hmono N (by omega)
    have : head[0]! ≤ head[N]! := by
      clear ih
      induction N with
      | zero => exact le_refl _
      | succ N ih2 => exact le_trans (ih2 (fun u hu => hmono u (by omega)) (hmono N (by omega))) (hmono N (by omega))
    omega

theorem pot_init (N : Nat) (head : Array Int) (hmono : ∀ u < N, head[u]! ≤ head[u + 1]!) :
    pot N head (Array.replicate N (-1)) (Array.replicate N 0) = (head[N]! - head[0]!).toNat + 3 * N := by
  unfold pot rem
  have : ∀ v ∈ List.range N, (if (Array.replicate N (-1 : Int))[v]! = -1 then (head[v + 1]! - head[v]!).toNat + 3
      else (head[v + 1]! - (Array.replicate N (0 : Int))[v]!).toNat +
        (if (Array.replicate N (-1 : Int))[v]! = N then 0 else 1)) = (head[v + 1]! - head[v]!).toNat + 3 := by
    intro v hv
    simp at hv
    rw [getElem!_pos _ v (by simp; omega)]; simp
  rw [List.map_congr_left this, ← sum_tele head hmono]
  clear this
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.map_append, List.map_append, List.sum_append, List.sum_append,
      ih (fun u hu => hmono u (by omega))]
    simp; omega

end Proofs.Cpp.Scc
