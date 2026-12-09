import Proofs.Cpp.CentroidDecomposition.Find
import Proofs.Cpp.SccCsr

/-! The tree precondition and the CSR arrays of `centroid_decomposition` -/

open Proofs.Cpp Proofs.CsrBuildMath Proofs.HldMath Proofs.CentroidMath

namespace Proofs.Cpp.CentroidDecomposition

/-- `(a, b)` is the tree edge between `c` and its parent `p c`, in either orientation. -/
def TEdge (n : Nat) (p : Nat → Nat) (a b : Int) (c : Nat) : Prop :=
  1 ≤ c ∧ c < n ∧ ((a = c ∧ b = p c) ∨ (a = p c ∧ b = c))

/-- The input is a tree: there is a rooted tree `(p, d)` at `0` whose edges `{c, p c}` (`1 ≤ c < n`) are exactly the
input edges, each given once in either orientation. -/
structure TreeEdges (n : Nat) (p d : Nat → Nat) (edges : Array (Int × Int)) : Prop where
  rooted : Rooted n 0 p d
  each : ∀ e < edges.size, ∃ c, TEdge n p edges[e]!.1 edges[e]!.2 c
  inj : ∀ e1 < edges.size, ∀ e2 < edges.size, ∀ c, TEdge n p edges[e1]!.1 edges[e1]!.2 c →
    TEdge n p edges[e2]!.1 edges[e2]!.2 c → e1 = e2
  cover : ∀ c, 1 ≤ c → c < n → ∃ e < edges.size, TEdge n p edges[e]!.1 edges[e]!.2 c

variable {n : Nat} {p d : Nat → Nat}

theorem tedge_symm {a b : Int} {c : Nat} : TEdge n p a b c ↔ TEdge n p b a c := by
  unfold TEdge; constructor <;> rintro ⟨h1, h2, h3 | h3⟩ <;> exact ⟨h1, h2, by tauto⟩

theorem tedge_unique (T : Rooted n 0 p d) {a b : Int} {c1 c2 : Nat} (h1 : TEdge n p a b c1) (h2 : TEdge n p a b c2) :
    c1 = c2 := by
  obtain ⟨l1, u1, k1⟩ := h1
  obtain ⟨l2, u2, k2⟩ := h2
  have e1 := T.d_succ c1 u1 (by omega)
  have e2 := T.d_succ c2 u2 (by omega)
  rcases k1 with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;> rcases k2 with ⟨a2, b2⟩ | ⟨a2, b2⟩
  · omega
  · have x1 : c1 = p c2 := by omega
    have x2 : c2 = p c1 := by omega
    rw [← x1] at e2; rw [← x2] at e1; omega
  · have x1 : c2 = p c1 := by omega
    have x2 : c1 = p c2 := by omega
    rw [← x1] at e1; rw [← x2] at e2; omega
  · omega

theorem tedge_ne (T : Rooted n 0 p d) {a : Int} {c : Nat} (h : TEdge n p a a c) : False := by
  obtain ⟨l, u, k⟩ := h
  have e := T.d_succ c u (by omega)
  have : p c = c := by omega
  rw [this] at e; omega

theorem tedge_range (T : Rooted n 0 p d) {a b : Int} {c : Nat} (h : TEdge n p a b c) :
    0 ≤ a ∧ a < n ∧ 0 ≤ b ∧ b < n := by
  obtain ⟨l, u, k⟩ := h
  have := T.p_lt c u
  omega

/-- The doubled arc arrays built by the copy loop. -/
structure Arcs (edges : Array (Int × Int)) (fr to_ : Array Int) : Prop where
  szf : fr.size = 2 * edges.size
  szt : to_.size = 2 * edges.size
  ev : ∀ e < edges.size, fr[2 * e]! = edges[e]!.1 ∧ to_[2 * e]! = edges[e]!.2
  od : ∀ e < edges.size, fr[2 * e + 1]! = edges[e]!.2 ∧ to_[2 * e + 1]! = edges[e]!.1

theorem arc_tedge {edges : Array (Int × Int)} {fr to_ : Array Int} (E : TreeEdges n p d edges) (R : Arcs edges fr to_)
    (i : Nat) (hi : i < fr.size) : ∃ c, TEdge n p fr[i]! to_[i]! c ∧ TEdge n p edges[i / 2]!.1 edges[i / 2]!.2 c := by
  have he : i / 2 < edges.size := by have := R.szf; omega
  obtain ⟨c, hc⟩ := E.each (i / 2) he
  rcases Nat.even_or_odd' i with ⟨e, rfl | rfl⟩
  · rw [show 2 * e / 2 = e by omega] at hc ⊢
    obtain ⟨h1, h2⟩ := R.ev e (by omega)
    exact ⟨c, by rw [h1, h2]; exact hc, hc⟩
  · rw [show (2 * e + 1) / 2 = e by omega] at hc ⊢
    obtain ⟨h1, h2⟩ := R.od e (by omega)
    exact ⟨c, by rw [h1, h2]; exact tedge_symm.mp hc, hc⟩

/-- Every slot of row `u` holds the target of one arc leaving `u`, at its rank among those arcs. -/
theorem csr_slot (fr to_ head target : Array Int)
    (hhead : ∀ k, k ≤ n → head[k]! = (ocnt (CsrBuild.src fr) fr.size k : Int))
    (htarget : ∀ i, i < fr.size → target[ocnt (CsrBuild.src fr) fr.size (fr[i]!).toNat +
      cnt (CsrBuild.src fr) (fr[i]!).toNat i]! = to_[i]!)
    (hF : ∀ i, i < fr.size → 0 ≤ fr[i]! ∧ fr[i]! < n)
    (u : Nat) (hu : u < n) (k : Nat) (h1 : head[u]! ≤ k) (h2 : (k : Int) < head[u + 1]!) :
    ∃ i < fr.size, fr[i]! = (u : Int) ∧ k = ocnt (CsrBuild.src fr) fr.size u + cnt (CsrBuild.src fr) u i ∧
      target[k]! = to_[i]! := by
  rw [hhead u (by omega)] at h1
  rw [hhead (u + 1) (by omega), SccCsr.ocnt_succ_k] at h2
  obtain ⟨i, hi, e1, e2⟩ := SccCsr.cnt_surj (CsrBuild.src fr) u fr.size (k - ocnt (CsrBuild.src fr) fr.size u)
    (by omega)
  have hfi : (fr[i]!).toNat = u := e1
  have := hF i hi
  refine ⟨i, hi, by omega, by omega, ?_⟩
  have h := htarget i hi
  rw [hfi, e2, show ocnt (CsrBuild.src fr) fr.size u + (k - ocnt (CsrBuild.src fr) fr.size u) = k by omega] at h
  exact h

theorem cnt_inj (F : Nat → Nat) {u i1 i2 : Nat} (h1 : F i1 = u) (h2 : F i2 = u) (h : cnt F u i1 = cnt F u i2) :
    i1 = i2 := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hl | hl
  · have := cnt_lt F (m := i2) hl; rw [h1] at this; omega
  · have := cnt_lt F (m := i1) hl; rw [h2] at this; omega

theorem adj_of_csr {edges : Array (Int × Int)} {fr to_ head target : Array Int} (E : TreeEdges n p d edges)
    (R : Arcs edges fr to_) (hsz : head.size = n + 1)
    (hhead : ∀ k, k ≤ n → head[k]! = (ocnt (CsrBuild.src fr) fr.size k : Int))
    (htsz : target.size = fr.size)
    (htarget : ∀ i, i < fr.size → target[ocnt (CsrBuild.src fr) fr.size (fr[i]!).toNat +
      cnt (CsrBuild.src fr) (fr[i]!).toNat i]! = to_[i]!) : Adj n p head target := by
  have T := E.rooted
  have hF : ∀ i, i < fr.size → 0 ≤ fr[i]! ∧ fr[i]! < n := by
    intro i hi
    obtain ⟨c, hc, -⟩ := arc_tedge E R i hi
    have := tedge_range T hc; omega
  have harc := SccCsr.csr_arc_iff n fr to_ head target hF hhead htarget
  refine ⟨hsz, fun x hx => by rw [hhead x hx]; omega, fun x hx => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hhead x (by omega), hhead (x + 1) (by omega)]
    exact_mod_cast ocnt_mono _ _ (by omega)
  · rw [hhead n (by omega), ocnt_total _ n fr.size (fun j hj => by
      have := hF j hj; unfold CsrBuild.src; omega), htsz]
  · intro x hx e h1 h2
    obtain ⟨i, hi, e1, e2⟩ := (harc x hx _).mp ⟨e, h1, h2, rfl⟩
    obtain ⟨c, hc, -⟩ := arc_tedge E R i hi
    rw [e1, e2] at hc
    have hr := tedge_range T hc
    refine ⟨hr.2.2.1, by omega, ?_⟩
    obtain ⟨l, u, k⟩ := hc
    rcases k with ⟨a, b⟩ | ⟨a, b⟩
    · right; refine ⟨by omega, ?_⟩
      have : x = c := by omega
      subst this; omega
    · left; refine ⟨by omega, ?_⟩
      rw [show target[e]!.toNat = c by omega]; omega
  · intro x hx c hc hch
    obtain ⟨e, he, ht⟩ := E.cover c (by have := hch.1; omega) hc
    obtain ⟨l, u, k⟩ := ht
    have hx' : (x : Int) = (p c : Int) := by rw [hch.2]
    rcases k with ⟨a, b⟩ | ⟨a, b⟩
    · obtain ⟨k, k1, k2, k3⟩ := (harc x hx _).mpr ⟨2 * e + 1, by have := R.szf; omega,
        by rw [(R.od e he).1, b, hx'], by rw [(R.od e he).2, a]⟩
      exact ⟨k, k1, k2, k3⟩
    · obtain ⟨k, k1, k2, k3⟩ := (harc x hx _).mpr ⟨2 * e, by have := R.szf; omega,
        by rw [(R.ev e he).1, a, hx'], by rw [(R.ev e he).2, b]⟩
      exact ⟨k, k1, k2, k3⟩
  · intro x hx hx0
    obtain ⟨e, he, ht⟩ := E.cover x (by omega) hx
    obtain ⟨l, u, k⟩ := ht
    rcases k with ⟨a, b⟩ | ⟨a, b⟩
    · obtain ⟨k, k1, k2, k3⟩ := (harc x hx _).mpr ⟨2 * e, by have := R.szf; omega,
        by rw [(R.ev e he).1, a], by rw [(R.ev e he).2, b]⟩
      exact ⟨k, k1, k2, k3⟩
    · obtain ⟨k, k1, k2, k3⟩ := (harc x hx _).mpr ⟨2 * e + 1, by have := R.szf; omega,
        by rw [(R.od e he).1, b], by rw [(R.od e he).2, a]⟩
      exact ⟨k, k1, k2, k3⟩
  · intro x hx k1 k2 a1 b1 a2 b2 heq
    obtain ⟨i1, hi1, f1, s1, t1⟩ := csr_slot fr to_ head target hhead htarget hF x hx k1 a1 b1
    obtain ⟨i2, hi2, f2, s2, t2⟩ := csr_slot fr to_ head target hhead htarget hF x hx k2 a2 b2
    obtain ⟨c1, hc1, he1⟩ := arc_tedge E R i1 hi1
    obtain ⟨c2, hc2, he2⟩ := arc_tedge E R i2 hi2
    have hto : to_[i1]! = to_[i2]! := by rw [← t1, ← t2, heq]
    rw [f1] at hc1; rw [f2, ← hto] at hc2
    have hcc := tedge_unique T hc1 hc2
    subst hcc
    have hee := E.inj (i1 / 2) (by have := R.szf; omega) (i2 / 2) (by have := R.szf; omega) c1 he1 he2
    have hii : i1 = i2 := by
      by_contra hne
      have hpair : (i1 = 2 * (i1 / 2) ∧ i2 = 2 * (i1 / 2) + 1) ∨ (i1 = 2 * (i1 / 2) + 1 ∧ i2 = 2 * (i1 / 2)) := by
        omega
      have he := E.each (i1 / 2) (by have := R.szf; omega)
      obtain ⟨c, hc⟩ := he
      have hab : edges[i1 / 2]!.1 = edges[i1 / 2]!.2 := by
        have ev := R.ev (i1 / 2) (by have := R.szf; omega)
        have od := R.od (i1 / 2) (by have := R.szf; omega)
        rcases hpair with ⟨q1, q2⟩ | ⟨q1, q2⟩
        · rw [← q1] at ev; rw [← q2] at od; rw [← ev.1, ← od.1, f1, f2]
        · rw [← q1] at od; rw [← q2] at ev; rw [← ev.1, ← od.1, f1, f2]
      rw [hab] at hc
      exact tedge_ne T hc
    subst hii
    omega

end Proofs.Cpp.CentroidDecomposition
