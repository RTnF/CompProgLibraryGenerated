import Proofs.Math.CentroidMath
import Proofs.Cpp.Gen.CentroidDecomposition
import Proofs.Cpp.CsrBuild
import Proofs.Cpp.Lib.Basic

open Std.Do Proofs.Cpp Proofs.Cpp.Gen Proofs.HldMath Proofs.CentroidMath

namespace Proofs.Cpp.CentroidDecomposition

/-- The CSR arrays list the neighbours of each vertex of the tree rooted at `0` (its children and its parent), each
once. -/
structure Adj (n : Nat) (p : Nat → Nat) (head target : Array Int) : Prop where
  hsz : head.size = n + 1
  h0 : ∀ x, x ≤ n → 0 ≤ head[x]!
  mono : ∀ x, x < n → head[x]! ≤ head[x + 1]!
  hn : head[n]! = target.size
  nb : ∀ x, x < n → ∀ e : Nat, head[x]! ≤ e → (e : Int) < head[x + 1]! →
    0 ≤ target[e]! ∧ target[e]!.toNat < n ∧ (Child 0 p x target[e]!.toNat ∨ (x ≠ 0 ∧ target[e]!.toNat = p x))
  kid : ∀ x, x < n → ∀ c, c < n → Child 0 p x c → ∃ e : Nat, head[x]! ≤ e ∧ (e : Int) < head[x + 1]! ∧ target[e]! = c
  up : ∀ x, x < n → x ≠ 0 → ∃ e : Nat, head[x]! ≤ e ∧ (e : Int) < head[x + 1]! ∧ target[e]! = p x
  nodup : ∀ x, x < n → ∀ e1 e2 : Nat, head[x]! ≤ e1 → (e1 : Int) < head[x + 1]! → head[x]! ≤ e2 →
    (e2 : Int) < head[x + 1]! → target[e1]! = target[e2]! → e1 = e2

/-- The alive vertices: `removed[x] = 0`. -/
def Al (removed : Array Int) : Nat → Prop := fun x => removed[x]! = 0

section Bfs

variable {n : Nat} {p d : Nat → Nat} {head target removed : Array Int} {t : Nat}

/-- The BFS of the component of `t` after `tail` vertices were queued and `k` processed; while processing `que[k]`,
`pre` are the scanned positions of its adjacency. `sz` is `1` at the first `szk` queued vertices. -/
structure BInv (n : Nat) (p : Nat → Nat) (target removed : Array Int) (t : Nat) (bp sz que : Array Int)
    (tail k szk : Nat) (pre : List Int) : Prop where
  szb : bp.size = n
  szs : sz.size = n
  szq : que.size = n
  kt : k ≤ tail
  tn : tail ≤ n
  t1 : 1 ≤ tail
  ent : ∀ i < tail, 0 ≤ que[i]! ∧ InK p n (Al removed) t que[i]!.toNat
  inj : ∀ i < tail, ∀ j < tail, que[i]! = que[j]! → i = j
  q0 : que[0]! = t
  bpt : bp[t]! = -1
  bpv : ∀ i < tail, 0 < i → bp[que[i]!.toNat]! = (p que[i]!.toNat : Int)
  par : ∀ i < tail, 0 < i → que[i]!.toNat ≠ t ∧
    ∃ j < i, que[j]!.toNat = p que[i]!.toNat ∧ (j < k ∨ (j = k ∧ ∃ e ∈ pre, 0 ≤ e ∧ target[e.toNat]! = que[i]!))
  clo : ∀ i < k, ∀ c ∈ akids p n (Al removed) que[i]!.toNat, ∃ j < tail, que[j]! = c
  cloPre : k < tail → ∀ c ∈ akids p n (Al removed) que[k]!.toNat,
    (∃ e ∈ pre, 0 ≤ e ∧ target[e.toNat]! = c) → ∃ j < tail, que[j]! = c
  szv : ∀ i < szk, i < tail → sz[que[i]!.toNat]! = 1

theorem nodup_le_countP {l : List Nat} (hl : l.Nodup) {n : Nat} {P : Nat → Bool} (h : ∀ x ∈ l, x < n ∧ P x) :
    l.length ≤ (List.range n).countP P := by
  rw [List.countP_eq_length_filter]
  apply (hl.subperm _).length_le
  intro x hx
  obtain ⟨h1, h2⟩ := h x hx
  simp [List.mem_filter, h1, h2]

theorem mem_range' {a b e : Int} : e ∈ range a b ↔ a ≤ e ∧ e < b := by
  unfold range
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩; omega
  · intro h; exact ⟨(e - a).toNat, by omega, by omega⟩

theorem range_nodup' (a b : Int) : (range a b).Nodup := by
  unfold range
  exact List.Nodup.map (fun x y h => by simpa using h) List.nodup_range

theorem queued_nodup (que : Array Int) (tail : Nat) (ent : ∀ i < tail, 0 ≤ que[i]!)
    (inj : ∀ i < tail, ∀ j < tail, que[i]! = que[j]! → i = j) :
    ((List.range tail).map (fun i => que[i]!.toNat)).Nodup := by
  induction tail with
  | zero => simp
  | succ t ih =>
    rw [List.range_succ, List.map_append, List.nodup_append]
    refine ⟨ih (fun i hi => ent i (by omega)) (fun i hi j hj => inj i (by omega) j (by omega)), by simp, ?_⟩
    intro a ha b hb e
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
    subst hb
    rw [List.mem_range] at hi
    have h1 := ent i (by omega); have h2 := ent t (by omega)
    have := inj i (by omega) t (by omega) (by omega)
    omega

open Classical in
/-- The queued vertices are distinct vertices of the component, so at most its size. -/
theorem queued_le (que : Array Int) (tail : Nat) (al : Nat → Prop) (ent : ∀ i < tail, 0 ≤ que[i]! ∧ InK p n al t que[i]!.toNat)
    (inj : ∀ i < tail, ∀ j < tail, que[i]! = que[j]! → i = j) : tail ≤ csz p n al t := by
  have := nodup_le_countP (queued_nodup que tail (fun i hi => (ent i hi).1) inj) (n := n)
    (P := fun x => decide (InK p n al t x)) (by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      have := (ent i (List.mem_range.mp hi)).2
      exact ⟨this.1, by simpa using this⟩)
  simpa [csz] using this

theorem child_ne_par (T : Rooted n 0 p d) {v c : Nat} (hv : v < n) (hc : c < n) (h : Child 0 p v c) : c ≠ p v := by
  intro e
  have h1 := child_depth T h hc
  have hvr : v ≠ 0 := by
    intro hv0; subst hv0; rw [T.p_root] at e; exact h.1 e
  have h2 := T.d_succ v hv hvr
  rw [← e] at h2; omega

/-- The top condition: the parent of the top is not alive. -/
def Top (p : Nat → Nat) (removed : Array Int) (t : Nat) : Prop := t = 0 ∨ ¬ Al removed (p t)

theorem bfs_push (T : Rooted n 0 p d) (A : Adj n p head target) (htop : Top p removed t)
    {bp sz que : Array Int} {tail k : Nat} {pre suff : List Int} {e : Int}
    (hI : BInv n p target removed t bp sz que tail k (k + 1) pre) (hk : k < tail)
    (hsplit : range head[que[k]!.toNat]! head[que[k]!.toNat + 1]! = pre ++ e :: suff)
    (hne : target[e.toNat]! ≠ bp[que[k]!.toNat]!) (hal : removed[target[e.toNat]!.toNat]! = 0) :
    BInv n p target removed t (set bp target[e.toNat]! que[k]!) sz (set que tail target[e.toNat]!) (tail + 1) k (k + 1)
      (pre ++ [e]) := by
  obtain ⟨hk0, hkK⟩ := hI.ent k hk
  set x := que[k]!.toNat with hx
  set w := target[e.toNat]! with hw
  clear_value x w
  have hxn : x < n := hkK.1
  have hemem : e ∈ range head[x]! head[x + 1]! := by rw [hsplit]; simp
  obtain ⟨he1, he2⟩ := mem_range'.mp hemem
  have hh0 := A.h0 x (by omega)
  have he0 : 0 ≤ e := by omega
  obtain ⟨hw0, hwn, hwch⟩ := A.nb x hxn e.toNat (by omega) (by omega)
  rw [← hw] at hw0 hwn hwch
  -- `w` is an alive child of `x`
  have hchild : Child 0 p x w.toNat := by
    rcases hwch with h | ⟨h1, h2⟩
    · exact h
    · exfalso
      by_cases hxt : x = t
      · rcases htop with h0 | hnal
        · exact h1 (hxt.trans h0)
        · apply hnal; rw [← hxt, ← h2]; exact hal
      · have hi0 : 0 < k := by
          rcases Nat.eq_zero_or_pos k with h | h
          · subst h; exact absurd (by rw [hx, hI.q0]; simp) hxt
          · exact h
        apply hne; rw [hx, hI.bpv k hk hi0, ← hx, ← h2]; omega
  have hwK : InK p n (Al removed) t w.toNat := inK_child T hkK hchild hwn hal
  have hwak : w.toNat ∈ akids p n (Al removed) x := mem_akids.mpr ⟨hwn, hchild, hal⟩
  -- `w` is not queued yet
  have hnew : ∀ i < tail, que[i]! ≠ w := by
    intro i hi e'
    rcases Nat.eq_zero_or_pos i with hi0 | hi0
    · subst hi0
      rw [hI.q0] at e'
      have h1 := (desc_depth T hxn hkK.2.1).1
      have h2 := child_depth T hchild hwn
      rw [← e'] at h2; simp at h2; omega
    · obtain ⟨-, j, hj, hjp, hjk⟩ := hI.par i hi hi0
      rw [e', hchild.2] at hjp
      have hjv : que[j]! = que[k]! := by
        have h1 := (hI.ent j (by omega)).1
        have h2 : que[j]!.toNat = que[k]!.toNat := hjp.trans hx
        rw [← Int.toNat_of_nonneg h1, ← Int.toNat_of_nonneg hk0, h2]
      rcases hjk with hjk | ⟨-, e2, he2m, he20, he2t⟩
      · exact absurd (hI.inj j (by omega) k hk hjv) (by omega)
      · rw [e'] at he2t
        have hnd := range_nodup' head[x]! head[x + 1]!
        rw [hsplit, List.nodup_append] at hnd
        have hne2 : e2 ≠ e := fun h => hnd.2.2 e2 he2m e List.mem_cons_self h
        have hm2 : e2 ∈ range head[x]! head[x + 1]! := by rw [hsplit]; exact List.mem_append_left _ he2m
        obtain ⟨h21, h22⟩ := mem_range'.mp hm2
        have := A.nodup x hxn e2.toNat e.toNat (by omega) (by omega) (by omega) (by omega) (he2t.trans hw)
        omega
  have hroom : tail < n := by
    have hnd := queued_nodup que tail (fun i hi => (hI.ent i hi).1) hI.inj
    have hnd' : (w.toNat :: (List.range tail).map (fun i => que[i]!.toNat)).Nodup := by
      refine List.nodup_cons.mpr ⟨fun hm => ?_, hnd⟩
      obtain ⟨i, hi, e'⟩ := List.mem_map.mp hm
      rw [List.mem_range] at hi
      have := (hI.ent i hi).1
      exact hnew i hi (by omega)
    have := nodup_le_countP hnd' (n := n) (P := fun _ => true) (by
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨hwn, rfl⟩
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
        exact ⟨((hI.ent i (List.mem_range.mp hi)).2).1, rfl⟩)
    simp at this; omega
  have hQt : ∀ i, i < tail → (set que tail w)[i]! = que[i]! := by
    intro i hi; rw [getElemBang_set _ _ _ _ (by simp [hI.szq]; omega), if_neg (by simp; omega)]
  have hQnew : (set que tail w)[tail]! = w := by
    rw [getElemBang_set _ _ _ _ (by simp [hI.szq]; omega), if_pos (by simp)]
  have hQk : (set que tail w)[k]! = que[k]! := hQt k hk
  have hBset : ∀ y : Nat, (set bp w que[k]!)[y]! = if y = w.toNat then que[k]! else bp[y]! := by
    intro y; exact getElemBang_set _ _ _ _ (by rw [hI.szb]; exact hwn)
  have hqne : ∀ i < tail, que[i]!.toNat ≠ w.toNat := by
    intro i hi e'; apply hnew i hi; have := (hI.ent i hi).1; omega
  have htw : t ≠ w.toNat := by
    have := hqne 0 hI.t1; rw [hI.q0] at this; simpa using this
  refine ⟨by simp [hI.szb], hI.szs, by simp [hI.szq], by omega, by omega, by omega,
    ?ent, ?inj, by rw [hQt 0 hI.t1]; exact hI.q0, by rw [hBset, if_neg htw]; exact hI.bpt, ?bpv, ?par, ?clo,
    ?cloPre, ?szv⟩
  case ent =>
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
    · rw [hQt i h]; exact hI.ent i h
    · rw [hQnew]; exact ⟨hw0, hwK⟩
  case inj =>
    intro i hi j hj e'
    have hval : ∀ y < tail + 1, (set que tail w)[y]! = if y = tail then w else que[y]! := by
      intro y hy
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hy) with h | rfl
      · rw [hQt y h, if_neg (by omega)]
      · rw [hQnew, if_pos rfl]
    rw [hval i hi, hval j hj] at e'
    by_cases hit : i = tail <;> by_cases hjt : j = tail <;> simp only [hit, hjt, if_true, if_false] at e'
    · omega
    · exact absurd e'.symm (hnew j (by omega))
    · exact absurd e' (hnew i (by omega))
    · exact hI.inj i (by omega) j (by omega) e'
  case bpv =>
    intro i hi hi0
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
    · rw [hQt i h, hBset, if_neg (hqne i h)]; exact hI.bpv i h hi0
    · rw [hQnew, hBset, if_pos rfl, hchild.2, hx]; omega
  case par =>
    intro i hi hi0
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
    · rw [hQt i h]
      obtain ⟨hr, j, hj, hjp, hjk⟩ := hI.par i h hi0
      refine ⟨hr, j, hj, by rw [hQt j (by omega)]; exact hjp, ?_⟩
      rcases hjk with hjk | ⟨rfl, e2, hm, h0, ht⟩
      · exact Or.inl hjk
      · exact Or.inr ⟨rfl, e2, List.mem_append_left _ hm, h0, ht⟩
    · rw [hQnew]
      exact ⟨Ne.symm htw, k, hk, by rw [hQk, hchild.2, hx], Or.inr ⟨rfl, e, by simp, he0, hw.symm⟩⟩
  case clo =>
    intro i hi c hc
    rw [hQt i (by omega)] at hc
    obtain ⟨j, hj, e'⟩ := hI.clo i hi c hc
    exact ⟨j, by omega, by rw [hQt j hj]; exact e'⟩
  case cloPre =>
    intro _ c hc hin
    rw [hQk] at hc
    obtain ⟨e2, hm, h0, ht⟩ := hin
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨j, hj, e'⟩ := hI.cloPre hk c hc ⟨e2, hm, h0, ht⟩
      exact ⟨j, by omega, by rw [hQt j hj]; exact e'⟩
    · simp only [List.mem_singleton] at hm
      subst hm
      exact ⟨tail, by omega, by rw [hQnew, hw, ht]⟩
  case szv =>
    intro i hi1 hi2
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi2) with h | rfl
    · rw [hQt i h]; exact hI.szv i hi1 h
    · omega

theorem bfs_skip (T : Rooted n 0 p d) (A : Adj n p head target)
    {bp sz que : Array Int} {tail k : Nat} {pre suff : List Int} {e : Int}
    (hI : BInv n p target removed t bp sz que tail k (k + 1) pre) (hk : k < tail)
    (hsplit : range head[que[k]!.toNat]! head[que[k]!.toNat + 1]! = pre ++ e :: suff)
    (hc : ¬ (target[e.toNat]! ≠ bp[que[k]!.toNat]! ∧ removed[target[e.toNat]!.toNat]! = 0)) :
    BInv n p target removed t bp sz que tail k (k + 1) (pre ++ [e]) := by
  obtain ⟨hk0, hkK⟩ := hI.ent k hk
  have hxn : que[k]!.toNat < n := hkK.1
  have hemem : e ∈ range head[que[k]!.toNat]! head[que[k]!.toNat + 1]! := by rw [hsplit]; simp
  obtain ⟨he1, he2⟩ := mem_range'.mp hemem
  have hh0 := A.h0 (que[k]!.toNat) (by omega)
  refine ⟨hI.szb, hI.szs, hI.szq, hI.kt, hI.tn, hI.t1, hI.ent, hI.inj, hI.q0, hI.bpt, hI.bpv,
    fun i hi hi0 => ?par, hI.clo, fun _ c hc' hin => ?cloPre, hI.szv⟩
  case cloPre =>
    obtain ⟨e2, hm, h0, ht⟩ := hin
    rcases List.mem_append.mp hm with hm | hm
    · exact hI.cloPre hk c hc' ⟨e2, hm, h0, ht⟩
    · simp only [List.mem_singleton] at hm
      subst hm
      exfalso
      obtain ⟨hcn, hch, hcal⟩ := mem_akids.mp hc'
      apply hc
      refine ⟨fun heq => ?_, by rw [ht]; exact hcal⟩
      rw [ht] at heq
      by_cases hxt : que[k]!.toNat = t
      · rw [hxt, hI.bpt] at heq; omega
      · have hi0 : 0 < k := by
          rcases Nat.eq_zero_or_pos k with h | h
          · subst h; exact absurd (by rw [hI.q0]; simp) hxt
          · exact h
        rw [hI.bpv k hk hi0] at heq
        exact child_ne_par T hxn hcn hch (by omega)
  case par =>
    obtain ⟨hr, j, hj, hjp, hjk⟩ := hI.par i hi hi0
    refine ⟨hr, j, hj, hjp, ?_⟩
    rcases hjk with hjk | ⟨hjk, e2, hm, h0, ht⟩
    · exact Or.inl hjk
    · exact Or.inr ⟨hjk, e2, List.mem_append_left _ hm, h0, ht⟩

theorem bfs_sz {bp sz que : Array Int} {tail k : Nat}
    (hI : BInv n p target removed t bp sz que tail k k []) (hk : k < tail) :
    BInv n p target removed t bp (set sz que[k]! 1) que tail k (k + 1) [] := by
  have hk0 := (hI.ent k hk)
  refine { hI with szs := by simp [hI.szs], szv := fun i hi1 hi2 => ?_ }
  rw [getElemBang_set _ _ _ _ (by rw [hI.szs]; exact hk0.2.1)]
  by_cases hik : i = k
  · subst hik; simp
  · have h1 := (hI.ent i hi2).1
    have hne : que[i]!.toNat ≠ que[k]!.toNat := by
      intro h; apply hik; apply hI.inj i hi2 k hk; omega
    rw [if_neg hne]; exact hI.szv i (by omega) hi2

theorem bfs_next (A : Adj n p head target) {bp sz que : Array Int} {tail k : Nat}
    (hI : BInv n p target removed t bp sz que tail k (k + 1)
      (range head[que[k]!.toNat]! head[que[k]!.toNat + 1]!)) (hk : k < tail) :
    BInv n p target removed t bp sz que tail (k + 1) (k + 1) [] := by
  obtain ⟨hk0, hkK⟩ := hI.ent k hk
  refine ⟨hI.szb, hI.szs, hI.szq, by omega, hI.tn, hI.t1, hI.ent, hI.inj, hI.q0, hI.bpt, hI.bpv,
    fun i hi hi0 => ?_, fun i hi c hc => ?_, fun _ c _ hin => by simp at hin, hI.szv⟩
  · obtain ⟨hr, j, hj, hjp, hjk⟩ := hI.par i hi hi0
    refine ⟨hr, j, hj, hjp, Or.inl ?_⟩
    rcases hjk with hjk | ⟨hjk, -⟩ <;> omega
  · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
    · exact hI.clo i h c hc
    · obtain ⟨hcn, hch, -⟩ := mem_akids.mp hc
      obtain ⟨e, he1, he2, he3⟩ := A.kid _ hkK.1 c hcn hch
      exact hI.cloPre hk c hc ⟨e, mem_range'.mpr ⟨he1, he2⟩, by omega, by simpa using he3⟩

theorem bfs_init (T : Rooted n 0 p d) {bp sz que : Array Int} (hb : bp.size = n) (hs : sz.size = n)
    (hq : que.size = n) (ht : t < n) (hal : Al removed t) :
    BInv n p target removed t (set bp t (-1)) sz (set que 0 t) 1 0 0 [] := by
  have hQ0 : (set que 0 (t : Int))[0]! = t := by
    rw [getElemBang_set _ _ _ _ (by simp; omega), if_pos (by simp)]
  refine ⟨by simp [hb], hs, by simp [hq], by omega, by omega, le_refl _,
    fun i hi => ?_, fun i hi j hj _ => by omega, hQ0, ?_, fun i hi hi0 => by omega, fun i hi hi0 => by omega,
    fun i hi => by omega, fun _ _ _ hin => by simp at hin, fun i hi => by omega⟩
  · have : i = 0 := by omega
    subst this; rw [hQ0]; simpa using inK_self T ht hal
  · rw [getElemBang_set _ _ _ _ (by simp; omega), if_pos (by simp)]

open Classical in
/-- When the queue is exhausted, it holds exactly the component. -/
theorem bfs_done (T : Rooted n 0 p d) {bp sz que : Array Int} {tail : Nat}
    (hI : BInv n p target removed t bp sz que tail tail tail []) :
    (∀ x, InK p n (Al removed) t x → ∃ i < tail, que[i]! = x) ∧ tail = csz p n (Al removed) t := by
  have ht : t < n := by have := (hI.ent 0 hI.t1).2; rw [hI.q0] at this; simpa using inK_top_lt T this
  have hall : ∀ m, ∀ x, InK p n (Al removed) t x → d x - d t = m → ∃ i < tail, que[i]! = x := by
    intro m
    induction m with
    | zero =>
      intro x hx hm
      have h1 := (desc_depth T hx.1 hx.2.1)
      have : x = t := by
        have e := h1.2; rw [show d x - d t = 0 by omega] at e; exact e
      exact ⟨0, hI.t1, by rw [hI.q0, this]⟩
    | succ m ih =>
      intro x hx hm
      have hxt : x ≠ t := by intro e; rw [e] at hm; omega
      have hpK := inK_parent T hx hxt
      have hx0 : x ≠ 0 := by
        intro e; subst e; rw [T.d_root] at hm; omega
      have hdx := T.d_succ x hx.1 hx0
      obtain ⟨i, hi, e⟩ := ih (p x) hpK (by have := (desc_depth T hpK.1 hpK.2.1).1; omega)
      have hii := (hI.ent i hi).1
      exact hI.clo i hi x (mem_akids.mpr ⟨hx.1, ⟨hx0, by rw [show que[i]!.toNat = p x by omega]⟩, inK_al hx⟩)
  have hall' : ∀ x, InK p n (Al removed) t x → ∃ i < tail, que[i]! = x := fun x hx => hall _ x hx rfl
  refine ⟨hall', le_antisymm (queued_le que tail _ hI.ent hI.inj) ?_⟩
  unfold csz
  rw [List.countP_eq_length_filter]
  have := (((List.nodup_range (n := n)).filter (fun x => decide (InK p n (Al removed) t x))).subperm (l₂ := (List.range tail).map (fun i => que[i]!.toNat)) (by
    intro x hx
    rw [List.mem_filter] at hx
    obtain ⟨i, hi, e⟩ := hall' x (by simpa using hx.2)
    exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, by rw [e]; simp⟩)).length_le
  rw [List.length_map, List.length_range] at this
  exact this

/-! Sizes, by the BFS positions from the back. -/

theorem sum_filter_insert {l : List Nat} (hl : l.Nodup) (q q' : Nat → Bool) (f : Nat → Nat) {v : Nat}
    (hv : v ∈ l) (hqv : q v = false) (hq'v : q' v = true) (h : ∀ x ∈ l, x ≠ v → q' x = q x) :
    ((l.filter q').map f).sum = ((l.filter q).map f).sum + f v := by
  induction l with
  | nil => simp at hv
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    by_cases ha : a = v
    · subst ha
      have ht : t.filter q' = t.filter q := List.filter_congr (fun x hx => h x (List.mem_cons_of_mem _ hx)
        (fun e => hl.1 (e ▸ hx)))
      simp [List.filter_cons, hqv, hq'v, ht]; omega
    · have hvt : v ∈ t := by
        rcases List.mem_cons.mp hv with e | e
        · exact absurd e.symm ha
        · exact e
      have := ih hl.2 hvt (fun x hx hxv => h x (List.mem_cons_of_mem _ hx) hxv)
      rw [List.filter_cons, List.filter_cons, h a List.mem_cons_self ha]
      split <;> simp_all <;> omega

/-- `c` sits at a BFS position in `[lo, tail)`. -/
def PF (que : Array Int) (tail lo c : Nat) : Prop := ∃ j, lo ≤ j ∧ j < tail ∧ que[j]! = c

open Classical in
/-- After the positions `lo .. tail-1` were added to their parents. -/
def SInv (n : Nat) (p : Nat → Nat) (removed : Array Int) (t : Nat) (que : Array Int) (tail : Nat) (sz : Array Int)
    (lo : Nat) : Prop :=
  sz.size = n ∧ ∀ x, InK p n (Al removed) t x →
    sz[x]! = 1 + ((((akids p n (Al removed) x).filter (fun c => decide (PF que tail lo c))).map
      (csz p n (Al removed))).sum : Nat)

/-- A child in the component comes after its parent in the BFS order. -/
theorem kid_later (T : Rooted n 0 p d) {bp sz que : Array Int} {tail : Nat}
    (hI : BInv n p target removed t bp sz que tail tail tail [])
    (hcov : ∀ x, InK p n (Al removed) t x → ∃ i < tail, que[i]! = x) {i : Nat} (hi : i < tail) {c : Nat}
    (hc : c ∈ akids p n (Al removed) que[i]!.toNat) : PF que tail (i + 1) c := by
  obtain ⟨hcn, hch, hcal⟩ := mem_akids.mp hc
  have hcK : InK p n (Al removed) t c := inK_child T (hI.ent i hi).2 hch hcn hcal
  obtain ⟨j, hj, e⟩ := hcov c hcK
  have hj0 : 0 < j := by
    rcases Nat.eq_zero_or_pos j with h | h
    · subst h
      rw [hI.q0] at e
      have h1 : c = t := by simpa using e.symm
      have := (desc_depth T hcK.1 (desc_trans (hI.ent i hi).2.2.1 ⟨1, hch.2⟩)).1
      have := child_depth T hch hcn
      have := (desc_depth T (hI.ent i hi).2.1 (hI.ent i hi).2.2.1).1
      rw [h1] at *; omega
    · exact h
  obtain ⟨-, j', hj', hjp, -⟩ := hI.par j hj hj0
  rw [e, Int.toNat_natCast, hch.2] at hjp
  have hji : j' = i := hI.inj j' (by omega) i hi (by have := (hI.ent j' (by omega)).1; have := (hI.ent i hi).1; omega)
  exact ⟨j, by omega, hj, e⟩

open Classical in
theorem size_init {bp sz que : Array Int} {tail : Nat}
    (hI : BInv n p target removed t bp sz que tail tail tail [])
    (hcov : ∀ x, InK p n (Al removed) t x → ∃ i < tail, que[i]! = x) :
    SInv n p removed t que tail sz tail := by
  refine ⟨hI.szs, fun x hx => ?_⟩
  obtain ⟨i, hi, e⟩ := hcov x hx
  rw [List.filter_eq_nil_iff.mpr (fun c _ => by simp only [decide_eq_true_eq]; rintro ⟨j, h1, h2, -⟩; omega)]
  have := hI.szv i hi hi
  rw [e] at this; simpa using this

open Classical in
theorem size_step (T : Rooted n 0 p d) {bp sz0 que sz : Array Int} {tail i : Nat}
    (hI : BInv n p target removed t bp sz0 que tail tail tail [])
    (hcov : ∀ x, InK p n (Al removed) t x → ∃ i < tail, que[i]! = x) (hi1 : 1 ≤ i) (hi : i < tail)
    (hS : SInv n p removed t que tail sz (i + 1)) :
    SInv n p removed t que tail (set sz bp[que[i]!.toNat]! (sz[bp[que[i]!.toNat]!.toNat]! + sz[que[i]!.toNat]!)) i := by
  obtain ⟨hsz, hval⟩ := hS
  obtain ⟨hi0, hxK⟩ := hI.ent i hi
  have hbp := hI.bpv i hi (by omega)
  obtain ⟨hxt, -⟩ := hI.par i hi (by omega)
  set x := que[i]!.toNat with hx
  clear_value x
  have hqK := inK_parent T hxK hxt
  have hx0 : x ≠ 0 := by
    intro e; subst e
    have h1 := desc_depth T hxK.1 hxK.2.1
    rw [T.d_root] at h1
    have e := h1.2
    rw [show (0 : Nat) - d t = 0 by omega] at e
    exact hxt (by simpa [anc] using e)
  have hxkid : x ∈ akids p n (Al removed) (p x) := mem_akids.mpr ⟨hxK.1, ⟨hx0, rfl⟩, inK_al hxK⟩
  -- the final size of `x`
  have hxfin : sz[x]! = (csz p n (Al removed) x : Int) := by
    rw [hval x hxK, csz_succ T hxK.1 (inK_al hxK)]
    push_cast; congr 2
    rw [List.filter_eq_self.mpr]
    intro c hc
    have := kid_later T hI hcov hi (by rw [← hx]; exact hc)
    simpa using this
  rw [hbp]
  simp only [Int.toNat_natCast]
  refine ⟨by simp [hsz], fun y hy => ?_⟩
  rw [getElemBang_set _ _ _ _ (by simp [hsz]; exact hqK.1)]
  have hPF : ∀ c, PF que tail i c ↔ PF que tail (i + 1) c ∨ c = x := by
    intro c
    constructor
    · rintro ⟨j, h1, h2, e⟩
      rcases Nat.lt_or_eq_of_le h1 with h | rfl
      · exact Or.inl ⟨j, h, h2, e⟩
      · right; rw [hx, e]; simp
    · rintro (⟨j, h1, h2, e⟩ | rfl)
      · exact ⟨j, by omega, h2, e⟩
      · exact ⟨i, le_refl _, hi, by rw [hx]; omega⟩
  have hxnot : ¬ PF que tail (i + 1) x := by
    rintro ⟨j, h1, h2, e⟩
    have := hI.inj j h2 i hi (by rw [e, hx]; omega)
    omega
  by_cases hyq : y = p x
  · subst hyq
    rw [if_pos (by simp), hval _ hqK, hxfin]
    rw [sum_filter_insert (akids_nodup _ _) (fun c => decide (PF que tail (i + 1) c))
      (fun c => decide (PF que tail i c)) (csz p n (Al removed)) hxkid (by simpa using hxnot)
      (by simpa using (hPF x).mpr (Or.inr rfl)) (fun c _ hcx => by simp [hPF c, hcx])]
    push_cast; ring
  · rw [if_neg (by simpa using hyq), hval y hy]
    have hf : (akids p n (Al removed) y).filter (fun c => decide (PF que tail (i + 1) c)) =
        (akids p n (Al removed) y).filter (fun c => decide (PF que tail i c)) := by
      apply List.filter_congr
      intro c hc
      have : c ≠ x := by
        rintro rfl
        exact hyq (mem_akids.mp hc).2.1.2.symm
      simp [hPF c, this]
    rw [hf]

open Classical in
theorem size_done (T : Rooted n 0 p d) {bp sz0 que sz : Array Int} {tail : Nat}
    (hI : BInv n p target removed t bp sz0 que tail tail tail [])
    (hcov : ∀ x, InK p n (Al removed) t x → ∃ i < tail, que[i]! = x)
    (hS : SInv n p removed t que tail sz 1) : ∀ x, InK p n (Al removed) t x → sz[x]! = csz p n (Al removed) x := by
  intro x hx
  rw [hS.2 x hx, csz_succ T hx.1 (inK_al hx)]
  push_cast; congr 2
  rw [List.filter_eq_self.mpr]
  intro c hc
  obtain ⟨i, hi, e⟩ := hcov x hx
  have := kid_later T hI hcov hi (by rw [e]; simpa using hc)
  obtain ⟨j, h1, h2, h3⟩ := this
  simpa using ⟨j, by omega, h2, h3⟩

/-- The degree of `x` in the CSR arrays. -/
def deg (head : Array Int) (x : Nat) : Nat := (head[x + 1]! - head[x]!).toNat

/-- The total degree of the first `k` queued vertices. -/
def degQ (head que : Array Int) (k : Nat) : Nat := ((List.range k).map (fun i => deg head que[i]!.toNat)).sum

theorem degQ_succ (head que : Array Int) (k : Nat) : degQ head que (k + 1) = degQ head que k + deg head que[k]!.toNat := by
  simp [degQ, List.range_succ]

theorem degQ_congr (head que que' : Array Int) (k : Nat) (h : ∀ i < k, que'[i]! = que[i]!) :
    degQ head que' k = degQ head que k := by
  unfold degQ; congr 1; apply List.map_congr_left; intro i hi; rw [h i (List.mem_range.mp hi)]

open Classical in
/-- The total degree of the component. -/
noncomputable def degK (p : Nat → Nat) (n : Nat) (head : Array Int) (al : Nat → Prop) (t : Nat) : Nat :=
  ((((List.range n).filter (fun x => decide (InK p n al t x)))).map (deg head)).sum

open Classical in
theorem degQ_eq (T : Rooted n 0 p d) {bp sz que : Array Int} {tail : Nat}
    (hI : BInv n p target removed t bp sz que tail tail tail [])
    (hcov : ∀ x, InK p n (Al removed) t x → ∃ i < tail, que[i]! = x) :
    degQ head que tail = degK p n head (Al removed) t := by
  have hperm : ((List.range tail).map (fun i => que[i]!.toNat)).Perm
      ((List.range n).filter (fun x => decide (InK p n (Al removed) t x))) := by
    apply (List.perm_ext_iff_of_nodup (queued_nodup que tail (fun i hi => (hI.ent i hi).1) hI.inj)
      (List.nodup_range.filter _)).mpr
    intro x
    simp only [List.mem_map, List.mem_range, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨(hI.ent i hi).2.1, (hI.ent i hi).2⟩
    · rintro ⟨-, hx⟩
      obtain ⟨i, hi, e⟩ := hcov x hx
      exact ⟨i, hi, by rw [e]; simp⟩
  unfold degQ degK
  rw [← (hperm.map (deg head)).sum_eq, List.map_map]
  rfl

end Bfs

theorem rangeDown_cursor {a b cur : Int} {pref suff : List Int} (h : rangeDown a b = pref ++ cur :: suff) :
    cur = b - pref.length ∧ pref.length < (b - a + 1).toNat := by
  have hl : pref.length < (rangeDown a b).length := by rw [h]; simp
  have e := congrArg (fun l => l[pref.length]?) h
  simp only [List.getElem?_append_right (Nat.le_refl pref.length), Nat.sub_self, List.getElem?_cons_zero] at e
  simp only [rangeDown, List.length_map, List.length_range] at e hl
  rw [List.getElem?_map, List.getElem?_range hl] at e
  simp at e
  exact ⟨by omega, hl⟩

open Classical in
/-- What `centroid_find` returns: a centroid `c` of the component of `t` (the smallest part size among the vertices
with `2 csz ≥ |K|`), the BFS parent of `c`, and the scratch arrays with their sizes. -/
def FindPost (n : Nat) (p : Nat → Nat) (removed : Array Int) (t : Nat) (r : Int × Array Int × Array Int × Array Int) :
    Prop :=
  r.2.1.size = n ∧ r.2.2.1.size = n ∧ r.2.2.2.size = n ∧ 0 ≤ r.1 ∧ InK p n (Al removed) t r.1.toNat ∧
  csz p n (Al removed) t ≤ 2 * csz p n (Al removed) r.1.toNat ∧
  (∀ x, InK p n (Al removed) t x → csz p n (Al removed) t ≤ 2 * csz p n (Al removed) x →
    csz p n (Al removed) r.1.toNat ≤ csz p n (Al removed) x) ∧
  r.2.1[r.1.toNat]! = (if r.1.toNat = t then -1 else (p r.1.toNat : Int))

open Classical in
theorem find_spec {n : Nat} {p d : Nat → Nat} (T : Rooted n 0 p d) {head target : Array Int}
    (A : Adj n p head target) (removed : Array Int) (hrs : removed.size = n) (t : Nat) (ht : t < n)
    (hal : Al removed t) (htop : Top p removed t) (bp sz que : Array Int) (hb : bp.size = n) (hs : sz.size = n)
    (hq : que.size = n) (hn : n < 2 ^ 30) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.centroid_find t head target removed bp sz que
    ⦃⇓ r c => ⌜FindPost n p removed t r ∧
      c = t0 + 1 + 3 * csz p n (Al removed) t + degK p n head (Al removed) t⌝⦄ := by
  mvcgen [cp.centroid_find]
  case vc1.inv =>
    rename_i s0 h0 que1 bp1
    exact ⟨fun st c => ⌜BInv n p target removed t st.1 st.2.1 st.2.2.1 st.2.2.2.1.toNat st.2.2.2.2.toNat
        st.2.2.2.2.toNat [] ∧ 0 ≤ st.2.2.2.2 ∧ 1 ≤ st.2.2.2.1 ∧
        c = t0 + 1 + st.2.2.2.2.toNat + degQ head st.2.2.1 st.2.2.2.2.toNat⌝,
      fun st c => ⌜BInv n p target removed t st.1 st.2.1 st.2.2.1 st.2.2.2.1.toNat st.2.2.2.1.toNat
        st.2.2.2.1.toNat [] ∧ st.2.2.2.2 = st.2.2.2.1 ∧ 1 ≤ st.2.2.2.1 ∧
        c = t0 + 1 + st.2.2.2.1.toNat + degQ head st.2.2.1 st.2.2.2.1.toNat + 1⌝,
      fun st => n + 1 - st.2.2.2.2.toNat⟩
  case inv1 =>
    rename_i s0 h0 que1 bp1 b bpB ss2 szB ss1 queB ss tailB kB s1 hcont hlt x szN
    exact ⇓⟨xs, bb⟩ c => ⌜BInv n p target removed t bb.1 szN bb.2.1 bb.2.2.toNat kB.toNat (kB.toNat + 1) xs.prefix ∧
      tailB ≤ bb.2.2 ∧ (∀ i < tailB.toNat, bb.2.1[i]! = queB[i]!) ∧ c = s1 + 1 + xs.prefix.length⌝
  case vc2.step.isTrue =>
    rename_i s0 h0 que1 bp1 b bpB ss2 szB ss1 queB ss tailB kB s1 hcont hge
    simp only [bpB, ss2, szB, ss1, queB, ss, tailB, kB] at hcont hge ⊢
    obtain ⟨hI, hK0, hT1, hc⟩ := hcont
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_lt] at hge
    have hkt := hI.kt
    have hKT : b.2.2.2.2 = b.2.2.2.1 := by omega
    rw [hKT] at hc hI
    exact ⟨hI, hKT, hT1, by omega⟩
  case vc5.step.isFalse.pre =>
    rename_i s0 h0 que1 bp1 b bpB ss2 szB ss1 queB ss tailB kB s1 hcont hlt x szN
    simp only [x, szN, bpB, ss2, szB, ss1, queB, ss, tailB, kB] at hcont hlt ⊢
    obtain ⟨hI, hK0, hT1, hc⟩ := hcont
    have hlt' : b.2.2.2.2.toNat < b.2.2.2.1.toNat := by simp at hlt; omega
    have := bfs_sz hI hlt'
    refine ⟨by simpa [get] using this, le_refl _, ?_, by simp⟩
    simp
  case vc3.step.isTrue =>
    rename_i s0 h0 que1 bp1 b bpB ss2 szB ss1 queB ss tailB kB s1 hcont hlt x szN pref cur suff hr bb bpI sa queI
      tailI s2 hinv w hcond bpN queN tailN
    simp only [x, szN, bpB, ss2, szB, ss1, queB, ss, tailB, kB, bpI, sa, queI, tailI, w, bpN, queN, tailN]
      at hcont hlt hr hinv hcond ⊢
    obtain ⟨hI0, hK0, hT1, hc⟩ := hcont
    obtain ⟨hI, hTT, hagree, hc2⟩ := hinv
    have hlt' : b.2.2.2.2.toNat < b.2.2.2.1.toNat := by simp at hlt; omega
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    generalize bb.2.2 = T1 at *
    have hKT1 : b.2.2.2.2.toNat < T1.toNat := by omega
    have hvB : bb.2.1[b.2.2.2.2.toNat]! = get b.2.2.1 b.2.2.2.2 := by rw [hagree _ hlt']; rfl
    have hx0 : 0 ≤ get b.2.2.1 b.2.2.2.2 := by rw [← hvB]; exact (hI.ent _ hKT1).1
    have hsplit : range head[bb.2.1[b.2.2.2.2.toNat]!.toNat]! head[bb.2.1[b.2.2.2.2.toNat]!.toNat + 1]! =
        pref ++ cur :: suff := by
      rw [hvB, ← hr]; simp only [get] at hx0 ⊢; congr 2; omega
    have hne : target[cur.toNat]! ≠ bb.1[bb.2.1[b.2.2.2.2.toNat]!.toNat]! := by rw [hvB]; exact hcond.1
    have hA := bfs_push T A htop hI hKT1 hsplit hne hcond.2
    have hT1n : ((T1.toNat : Nat) : Int) = T1 := by omega
    rw [hT1n, hvB] at hA
    have hT2 : (T1 + 1).toNat = T1.toNat + 1 := by omega
    rw [hT2]
    refine ⟨?_, by omega, fun i hi => ?_, by simp; omega⟩
    · simpa [get] using hA
    · rw [getElemBang_set _ _ _ _ (by have := hI.szq; have := hA.tn; omega), if_neg (by omega)]
      exact hagree i hi
  case vc4.step.isFalse =>
    rename_i s0 h0 que1 bp1 b bpB ss2 szB ss1 queB ss tailB kB s1 hcont hlt x szN pref cur suff hr bb bpI sa queI
      tailI s2 hinv w hcond
    simp only [x, szN, bpB, ss2, szB, ss1, queB, ss, tailB, kB, bpI, sa, queI, tailI, w]
      at hcont hlt hr hinv hcond ⊢
    obtain ⟨hI0, hK0, hT1, hc⟩ := hcont
    obtain ⟨hI, hTT, hagree, hc2⟩ := hinv
    have hlt' : b.2.2.2.2.toNat < b.2.2.2.1.toNat := by simp at hlt; omega
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    generalize bb.2.2 = T1 at *
    have hKT1 : b.2.2.2.2.toNat < T1.toNat := by omega
    have hvB : bb.2.1[b.2.2.2.2.toNat]! = get b.2.2.1 b.2.2.2.2 := by rw [hagree _ hlt']; rfl
    have hx0 : 0 ≤ get b.2.2.1 b.2.2.2.2 := by rw [← hvB]; exact (hI.ent _ hKT1).1
    have hsplit : range head[bb.2.1[b.2.2.2.2.toNat]!.toNat]! head[bb.2.1[b.2.2.2.2.toNat]!.toNat + 1]! =
        pref ++ cur :: suff := by
      rw [hvB, ← hr]; simp only [get] at hx0 ⊢; congr 2; omega
    have hc' : ¬ (target[cur.toNat]! ≠ bb.1[bb.2.1[b.2.2.2.2.toNat]!.toNat]! ∧
        removed[target[cur.toNat]!.toNat]! = 0) := by rw [hvB]; simpa [get] using hcond
    exact ⟨bfs_skip T A hI hKT1 hsplit hc', hTT, hagree, by simp; omega⟩
  case vc6.step.isFalse.post.success =>
    rename_i s0 h0 que1 bp1 b bpB ss2 szB ss1 queB ss tailB kB s1 hcont hlt x szN r bpR sa queR tailR kN s2 hpost
    simp only [x, szN, bpB, ss2, szB, ss1, queB, ss, tailB, kB, bpR, sa, queR, tailR, kN] at hcont hlt hpost ⊢
    obtain ⟨hI0, hK0, hT1, hc⟩ := hcont
    obtain ⟨hI, hTT, hagree, hc2⟩ := hpost
    have hlt' : b.2.2.2.2.toNat < b.2.2.2.1.toNat := by simp at hlt; omega
    have hKT1 : b.2.2.2.2.toNat < r.2.2.toNat := by omega
    have hvB : r.2.1[b.2.2.2.2.toNat]! = get b.2.2.1 b.2.2.2.2 := by rw [hagree _ hlt']; rfl
    have hx0 : 0 ≤ get b.2.2.1 b.2.2.2.2 := by rw [← hvB]; exact (hI.ent _ hKT1).1
    have hrng : range (get head (get b.2.2.1 b.2.2.2.2)) (get head (get b.2.2.1 b.2.2.2.2 + 1)) =
        range head[r.2.1[b.2.2.2.2.toNat]!.toNat]! head[r.2.1[b.2.2.2.2.toNat]!.toNat + 1]! := by
      rw [hvB]; simp only [get] at hx0 ⊢; congr 2; omega
    rw [hrng] at hI hc2
    have hN := bfs_next A hI hKT1
    have hK1 : (b.2.2.2.2 + 1).toNat = b.2.2.2.2.toNat + 1 := by omega
    have hdeg := degQ_congr head b.2.2.1 r.2.1 b.2.2.2.2.toNat (fun i hi => hagree i (by omega))
    have htn := hI0.tn
    rw [hK1]
    refine ⟨⟨hN, by omega, by omega, ?_⟩, by omega⟩
    have hvB' : r.2.1[b.2.2.2.2.toNat]! = b.2.2.1[b.2.2.2.2.toNat]! := hagree _ hlt'
    rw [degQ_succ, hdeg]
    rw [range_length, hvB'] at hc2
    simp only [deg] at hc2 ⊢
    rw [hvB']; omega
  case vc8.pre =>
    rename_i s0 h0 que1 bp1
    simp only
    refine ⟨⟨?_, by omega, by omega, ?_⟩, by simp [fuel]; omega⟩
    · simpa [que1, bp1] using bfs_init (target := target) T hb hs hq ht hal
    · simp [degQ]; omega
  case inv2 =>
    rename_i s0 h0 que1 bp1 r bpF ss2 szF ss1 queF ss tailF s1 hdone
    exact ⇓⟨xs, szc⟩ c => ⌜SInv n p removed t r.2.2.1 r.2.2.2.1.toNat szc (r.2.2.2.1.toNat - xs.prefix.length) ∧
      xs.prefix.length < r.2.2.2.1.toNat ∧ c = s1 + xs.prefix.length⌝
  case vc10.post.success.pre =>
    rename_i s0 h0 que1 bp1 r bpF ss2 szF ss1 queF ss tailF s1 hdone
    simp only [bpF, ss2, szF, ss1, queF, ss, tailF] at hdone ⊢
    obtain ⟨hI, hKT, hT1, hc⟩ := hdone
    obtain ⟨hcov, -⟩ := bfs_done T hI
    exact ⟨by simpa using size_init hI hcov, by simp; omega, by simp⟩
  case vc9.step =>
    rename_i s0 h0 que1 bp1 r bpF ss2 szF ss1 queF ss tailF s1 hdone pref cur suff hr b s2 hinv x1 szN
    simp only [bpF, ss2, szF, ss1, queF, ss, tailF, x1, szN] at hdone hinv hr ⊢
    obtain ⟨hI, hKT, hT1, hc⟩ := hdone
    obtain ⟨hcov, -⟩ := bfs_done T hI
    obtain ⟨hcur, hlen⟩ := rangeDown_cursor hr
    obtain ⟨hS, hpl, hc2⟩ := hinv
    have hi : cur.toNat < r.2.2.2.1.toNat := by omega
    have hlo : r.2.2.2.1.toNat - pref.length = cur.toNat + 1 := by omega
    rw [hlo] at hS
    have hS' := size_step T hI hcov (by omega) hi hS
    have hcn : ((cur.toNat : Nat) : Int) = cur := by omega
    refine ⟨?_, by simp; omega, by simp; omega⟩
    rw [show r.2.2.2.1.toNat - (pref ++ [cur]).length = cur.toNat by simp; omega]
    simpa [get, hcn] using hS'
  case inv3 =>
    rename_i s0 h0 que1 bp1 r bpF ss2 szF ss1 queF ss tailF s1 hdone r2 c0 s2 hinv2
    exact ⇓⟨xs, c⟩ cc => ⌜0 ≤ c ∧ InK p n (Al removed) t c.toNat ∧
      r.2.2.2.1.toNat ≤ 2 * csz p n (Al removed) c.toNat ∧
      (∀ j < xs.prefix.length, r.2.2.2.1.toNat ≤ 2 * csz p n (Al removed) r.2.2.1[j]!.toNat →
        csz p n (Al removed) c.toNat ≤ csz p n (Al removed) r.2.2.1[j]!.toNat) ∧
      (c.toNat = t ∨ ∃ j, 0 < j ∧ j < r.2.2.2.1.toNat ∧ r.2.2.1[j]! = c) ∧ cc = s2 + xs.prefix.length⌝
  case vc13.post.success.post.success.pre =>
    rename_i s0 h0 que1 bp1 r bpF ss2 szF ss1 queF ss tailF s1 hdone r2 c0 s2 hinv2
    simp only [bpF, ss2, szF, ss1, queF, ss, tailF, c0] at hdone hinv2 ⊢
    obtain ⟨hI, hKT, hT1, hc⟩ := hdone
    obtain ⟨hcov, htail⟩ := bfs_done T hI
    refine ⟨by omega, by simpa using inK_self T ht hal, by simp; omega, fun j hj => by simp at hj,
      Or.inl (by simp), by simp⟩
  case vc11.step.isTrue =>
    rename_i s0 h0 que1 bp1 r bpF ss2 szF ss1 queF ss tailF s1 hdone r2 c0 s2 hinv2 pref cur suff hr b s3 hinv x2
      hcond
    simp only [bpF, ss2, szF, ss1, queF, ss, tailF, c0, x2] at hdone hinv2 hinv hr hcond ⊢
    obtain ⟨hI, hKT, hT1, hc⟩ := hdone
    obtain ⟨hcov, htail⟩ := bfs_done T hI
    obtain ⟨hS, -, -⟩ := hinv2
    have hlenD : (rangeDown 1 (r.2.2.2.1 - 1)).length = r.2.2.2.1.toNat - 1 := by simp [rangeDown] <;> omega
    rw [hlenD, show r.2.2.2.1.toNat - (r.2.2.2.1.toNat - 1) = 1 by omega] at hS
    have hsz := size_done T hI hcov hS
    have hcu := range_cursor hr
    have hpl := range_prefix_length hr
    simp only [Int.zero_add, Int.sub_zero] at hcu hpl
    subst hcu
    obtain ⟨hc0, hcK, hc2, hcmin, hcbp, hct⟩ := hinv
    have hi : pref.length < r.2.2.2.1.toNat := by omega
    obtain ⟨hx0, hxK⟩ := hI.ent _ hi
    rw [Bool.and_eq_true] at hcond
    have hc1 := of_decide_eq_true hcond.1
    have hc2' := of_decide_eq_true hcond.2
    simp only [get, Int.toNat_natCast] at hc1 hc2'
    rw [hsz _ hxK] at hc1 hc2'
    rw [hsz _ hcK] at hc2'
    simp only [get, Int.toNat_natCast]
    refine ⟨hx0, hxK, by omega, fun j hj => ?_, ?_, by simp; omega⟩
    · simp only [List.length_append, List.length_singleton] at hj
      intro hj2
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | rfl
      · have := hcmin j h hj2; omega
      · exact le_refl _
    · rcases Nat.eq_zero_or_pos pref.length with h | h
      · left; rw [h, hI.q0]; simp
      · right; exact ⟨pref.length, h, hi, rfl⟩
  case vc12.step.isFalse =>
    rename_i s0 h0 que1 bp1 r bpF ss2 szF ss1 queF ss tailF s1 hdone r2 c0 s2 hinv2 pref cur suff hr b s3 hinv x2
      hcond
    simp only [bpF, ss2, szF, ss1, queF, ss, tailF, c0, x2] at hdone hinv2 hinv hr hcond ⊢
    obtain ⟨hI, hKT, hT1, hc⟩ := hdone
    obtain ⟨hcov, htail⟩ := bfs_done T hI
    obtain ⟨hS, -, -⟩ := hinv2
    have hlenD : (rangeDown 1 (r.2.2.2.1 - 1)).length = r.2.2.2.1.toNat - 1 := by simp [rangeDown] <;> omega
    rw [hlenD, show r.2.2.2.1.toNat - (r.2.2.2.1.toNat - 1) = 1 by omega] at hS
    have hsz := size_done T hI hcov hS
    have hcu := range_cursor hr
    have hpl := range_prefix_length hr
    simp only [Int.zero_add, Int.sub_zero] at hcu hpl
    subst hcu
    obtain ⟨hc0, hcK, hc2, hcmin, hcbp, hct⟩ := hinv
    have hi : pref.length < r.2.2.2.1.toNat := by omega
    obtain ⟨hx0, hxK⟩ := hI.ent _ hi
    have hcond' : ¬ (r.2.2.2.1 ≤ 2 * r2[r.2.2.1[pref.length]!.toNat]! ∧
        r2[r.2.2.1[pref.length]!.toNat]! < r2[b.toNat]!) := by
      intro ⟨a, b'⟩; apply hcond; rw [Bool.and_eq_true]; exact ⟨decide_eq_true a, decide_eq_true b'⟩
    rw [hsz _ hxK, hsz _ hcK] at hcond'
    refine ⟨hc0, hcK, hc2, fun j hj => ?_, hcbp, by simp; omega⟩
    simp only [List.length_append, List.length_singleton] at hj
    intro hj2
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | rfl
    · exact hcmin j h hj2
    · by_contra hlt; exact hcond' ⟨by omega, by omega⟩
  case vc14.post.success.post.success.post.success =>
    rename_i s0 h0 que1 bp1 r bpF ss2 szF ss1 queF ss tailF s1 hdone r2 c0 s2 hinv2 r3 s3 hinv3
    simp only [bpF, ss2, szF, ss1, queF, ss, tailF, c0] at hdone hinv2 hinv3 ⊢
    obtain ⟨hI, hKT, hT1, hc⟩ := hdone
    obtain ⟨hcov, htail⟩ := bfs_done T hI
    obtain ⟨hS, hpl2, hc2⟩ := hinv2
    obtain ⟨hc0, hcK, hcc, hcmin, hcbp, hc3⟩ := hinv3
    have hdq := degQ_eq (head := head) T hI hcov
    have hlenD : (rangeDown 1 (r.2.2.2.1 - 1)).length = r.2.2.2.1.toNat - 1 := by simp [rangeDown] <;> omega
    have hlenR : (range 0 r.2.2.2.1).length = r.2.2.2.1.toNat := by simp [range_length]
    rw [hlenD] at hc2 hS
    rw [hlenR] at hcmin hc3
    rw [show r.2.2.2.1.toNat - (r.2.2.2.1.toNat - 1) = 1 by omega] at hS
    refine ⟨⟨hI.szb, hS.1, hI.szq, hc0, hcK, by show _ ≤ 2 * csz p n (Al removed) r3.toNat; rw [← htail]; exact hcc, fun x hx hx2 => ?_, ?_⟩, ?_⟩
    · obtain ⟨i, hi, e⟩ := hcov x hx
      have := hcmin i (by omega) (by rw [e]; simp; omega)
      rw [e] at this; simpa using this
    · rcases hcbp with h | ⟨j, hj0, hj, e⟩
      · rw [if_pos h, h]; exact hI.bpt
      · have hjt := (hI.par j hj hj0).1
        rw [← e, if_neg hjt]; exact hI.bpv j hj hj0
    · rw [hc3, hc2, hc, hdq, ← htail]
      have hT1' : 1 ≤ r.2.2.2.1.toNat := by clear hcbp; omega
      generalize r.2.2.2.1.toNat = T at hT1' ⊢
      omega
  all_goals simp

end Proofs.Cpp.CentroidDecomposition
