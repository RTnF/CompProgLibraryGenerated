import Proofs.Cpp.Gen.BiconnectedComponents
import Proofs.Math.BiconnectedMath
import Proofs.Cpp.EulerianTrail
import Proofs.Cpp.SegmentTree

/-! # `two_edge_components`, `biconnected_components` (library/graph/biconnected_components.hpp)

`dfs_forest` gives a depth-first search forest (`FO`, with `Proofs.Bicc.Forest`), `low_ranks` the numbers `Low`, and
the components are those of `Proofs.Bicc.te_iff` and `Proofs.Bicc.same_iff`. `UArc edges e u w`: the edge `e` joins
`u` and `w`. -/

open Std.Do Proofs.Cpp Proofs.Cpp.Gen Proofs.Bicc Proofs.Cpp.EulerianTrail Relation

namespace Proofs.Cpp.BiconnectedComponents

theorem gr (edges : Array (Int × Int)) : Gr (UArc edges) where
  symm := fun ⟨h, h1⟩ => ⟨h, h1.symm⟩
  uniq := by
    rintro e u w a b ⟨_, h1⟩ ⟨_, h2⟩
    have key : ∀ {p q r s : Nat}, ((p : Int), (q : Int)) = ((r : Int), (s : Int)) → p = r ∧ q = s := by
      intro p q r s h
      have h3 := congrArg Prod.fst h
      have h4 := congrArg Prod.snd h
      simp only at h3 h4
      omega
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> have := key (h1.symm.trans h2) <;> omega

/-- `p` is the parent of `v`. -/
def Pa (n : Nat) (pv : Array Int) (p v : Nat) : Prop := p < n ∧ v < n ∧ pv[v]! = p

/-- The constant data of the search: the arcs and the lists of arcs. -/
structure Ctx (edges : Array (Int × Int)) (n : Nat) (from_ to_ nxt : Array Int) : Prop where
  fs : from_.size = 2 * edges.size
  ts : to_.size = 2 * edges.size
  both : Both edges from_ to_ edges.size
  nx : ∀ j < 2 * edges.size, LastOk (at_ from_) j (at_ from_ j) nxt[j]!

theorem Ctx.arc {edges : Array (Int × Int)} {n : Nat} {from_ to_ nxt : Array Int} (C : Ctx edges n from_ to_ nxt)
    (hE : Ends edges n) {e u w : Nat} :
    UArc edges e u w ↔ ∃ i, i < 2 * edges.size ∧ i / 2 = e ∧ at_ from_ i = u ∧ at_ to_ i = w := by
  have := arc_both hE (fr := at_ from_) (tr := at_ to_) (fun e he => by
    obtain ⟨a, b, c, d⟩ := C.both e he
    unfold at_; rw [a, b, c, d]; simp)
  rw [← this]; rfl

theorem Ctx.arc_lt {edges : Array (Int × Int)} {n : Nat} {from_ to_ nxt : Array Int} (C : Ctx edges n from_ to_ nxt)
    (hE : Ends edges n) {i : Nat} (hi : i < 2 * edges.size) :
    at_ from_ i < n ∧ at_ to_ i < n ∧ to_[i]! = (at_ to_ i : Int) := by
  have h := C.both (i / 2) (by omega)
  have he := hE (i / 2) (by omega)
  unfold at_
  rcases Nat.mod_two_eq_zero_or_one i with c | c
  · rw [show 2 * (i / 2) = i by omega] at h
    rw [h.1, h.2.1]; omega
  · rw [show 2 * (i / 2) + 1 = i by omega] at h
    rw [h.2.2.1, h.2.2.2]; omega

/-- The state of the search; `F` is the stack, from the bottom. -/
structure D (edges : Array (Int × Int)) (n : Nat) (from_ to_ : Array Int) (vs rk pv pe it : Array Int)
    (F : List Nat) : Prop where
  srk : rk.size = n
  spv : pv.size = n
  spe : pe.size = n
  sit : it.size = n
  vs1 : ∀ i < vs.size, ∃ v < n, vs[i]! = (v : Int) ∧ rk[v]! = (i : Int)
  vs2 : ∀ v < n, 0 ≤ rk[v]! → rk[v]! < vs.size ∧ vs[rk[v]!.toNat]! = (v : Int)
  par : ∀ v < n, (pv[v]! = -1 ∧ pe[v]! = -1) ∨
    ∃ p e : Nat, p < n ∧ pv[v]! = (p : Int) ∧ pe[v]! = (e : Int) ∧ UArc edges e p v ∧ 0 ≤ rk[p]! ∧ rk[p]! < rk[v]!
  cmp : ∀ {e u w : Nat}, UArc edges e u w → 0 ≤ rk[u]! → rk[u]! < rk[w]! → Anc (Pa n pv) u w
  itp : ∀ v < n, ∀ j < 2 * edges.size, at_ from_ j = v → it[v]! < (j : Int) → 0 ≤ rk[at_ to_ j]!
  itq : ∀ v < n, 0 ≤ it[v]! → ∃ j < 2 * edges.size, it[v]! = (j : Int) ∧ at_ from_ j = v
  stk : ∀ v < n, 0 ≤ rk[v]! → v ∈ F ∨ it[v]! < 0
  stv : ∀ v ∈ F, v < n ∧ 0 ≤ rk[v]!
  chn : F.Pairwise (Anc (Pa n pv))

section Steps

variable {edges : Array (Int × Int)} {n : Nat} {from_ to_ nxt vs rk pv pe it : Array Int} {F : List Nat}

theorem uarc_lt (hE : Ends edges n) {e u w : Nat} (h : UArc edges e u w) : u < n ∧ w < n := by
  have := hE e h.1
  rcases h.2 with a | a <;> rw [a] at this <;> simp only at this <;> omega

/-- A new vertex is visited. -/
theorem D.visit (hE : Ends edges n) (C : Ctx edges n from_ to_ nxt) (h : D edges n from_ to_ vs rk pv pe it F)
    {w : Nat} (hw : w < n) (hr : rk[w]! < 0) {wI : Int} (ew : wI = w) {pv' pe' : Array Int} (s1 : pv'.size = n)
    (s2 : pe'.size = n) (hne : ∀ u : Nat, u ≠ w → pv'[u]! = pv[u]! ∧ pe'[u]! = pe[u]!)
    (hp : (pv'[w]! = -1 ∧ pe'[w]! = -1) ∨
      ∃ p e : Nat, p < n ∧ pv'[w]! = (p : Int) ∧ pe'[w]! = (e : Int) ∧ UArc edges e p w ∧ 0 ≤ rk[p]!)
    (hF : ∀ u ∈ F, Anc (Pa n pv) u w ∨ ∃ p : Nat, pv'[w]! = (p : Int) ∧ p < n ∧ Anc (Pa n pv) u p) :
    D edges n from_ to_ (vs.push wI) (set rk wI (size vs)) pv' pe' it (F ++ [w]) := by
  subst ew
  have hs : ∀ v : Nat, (set rk w (size vs))[v]! = if v = w then (vs.size : Int) else rk[v]! := fun v => by
    rw [getElemBang_set _ _ _ _ (by rw [h.srk]; simpa using hw)]; simp [size]
  have hge : ∀ v : Nat, (0 : Int) ≤ rk[v]! → v ≠ w ∧ 0 ≤ (set rk w (size vs))[v]! := fun v hv => by
    have : v ≠ w := by rintro rfl; omega
    refine ⟨this, ?_⟩; rw [hs, if_neg this]; exact hv
  have mono : ∀ {a b : Nat}, Anc (Pa n pv) a b → Anc (Pa n pv') a b := by
    intro a b hab
    induction hab with
    | refl => exact ReflTransGen.refl
    | tail hx0 hpv ih =>
      rename_i p v
      refine ih.tail ?_
      obtain ⟨h1, h2, h3⟩ := hpv
      refine ⟨h1, h2, ?_⟩
      have : v ≠ w := by
        rintro rfl
        rcases h.par v h2 with ⟨h4, _⟩ | ⟨q, e, _, h4, _, _, h5, h6⟩
        · omega
        · omega
      rw [(hne v this).1]; exact h3
  have hFw : ∀ u ∈ F, Anc (Pa n pv') u w := by
    intro u hu
    rcases hF u hu with h1 | ⟨p, h1, h2, h3⟩
    · exact mono h1
    · exact (mono h3).tail ⟨h2, hw, h1⟩
  refine ⟨by simp [h.srk], s1, s2, h.sit, ?_, ?_, ?_, ?_, ?_, h.itq, ?_, ?_, ?_⟩
  · intro i hi
    rw [Array.size_push] at hi
    by_cases e : i = vs.size
    · refine ⟨w, hw, ?_, by rw [hs, if_pos rfl, e]⟩
      rw [getElemBang_push, if_neg (by omega), if_pos e]
    · obtain ⟨v, h1, h2, h3⟩ := h.vs1 i (by omega)
      refine ⟨v, h1, by rw [getElemBang_push, if_pos (by omega)]; exact h2, ?_⟩
      rw [hs, if_neg (by rintro rfl; omega)]; exact h3
  · intro v hv
    rw [hs, Array.size_push]
    by_cases e : v = w
    · intro _
      rw [if_pos e]
      refine ⟨by omega, ?_⟩
      rw [Int.toNat_natCast, getElemBang_push, if_neg (by omega), if_pos rfl, e]
    · rw [if_neg e]
      intro h0
      obtain ⟨h1, h2⟩ := h.vs2 v hv h0
      refine ⟨by omega, ?_⟩
      rw [getElemBang_push, if_pos (by omega)]; exact h2
  · intro v hv
    by_cases e : v = w
    · subst e
      rcases hp with hp | ⟨p, e, h1, h2, h3, h4, h5⟩
      · exact Or.inl hp
      · refine Or.inr ⟨p, e, h1, h2, h3, h4, (hge p h5).2, ?_⟩
        rw [hs, hs, if_neg (hge p h5).1, if_pos rfl]
        exact (h.vs2 p h1 h5).1
    · rw [(hne v e).1, (hne v e).2]
      rcases h.par v hv with hp | ⟨p, e', h1, h2, h3, h4, h5, h6⟩
      · exact Or.inl hp
      · refine Or.inr ⟨p, e', h1, h2, h3, h4, (hge p h5).2, ?_⟩
        rw [hs, hs, if_neg (hge p h5).1, if_neg e]
        exact h6
  · intro e u x hj h0 hlt
    obtain ⟨b1, b2⟩ := uarc_lt hE hj
    rw [hs] at h0 hlt
    rw [hs] at hlt
    by_cases eu : u = w
    · rw [if_pos eu] at hlt
      by_cases ex : x = w
      · rw [if_pos ex] at hlt; omega
      · rw [if_neg ex] at hlt
        have := (h.vs2 x b2 (by omega)).1
        omega
    · rw [if_neg eu] at hlt h0
      by_cases ex : x = w
      · subst ex
        rcases h.stk u b1 h0 with hm | hm
        · exact hFw u hm
        · obtain ⟨j, j1, j2, j3, j4⟩ := (C.arc hE).mp hj
          have := h.itp u b1 j j1 j3 (by omega)
          rw [j4] at this
          omega
      · rw [if_neg ex] at hlt
        exact mono (h.cmp hj h0 hlt)
  · intro v hv j hj h1 h2
    exact (hge _ (h.itp v hv j hj h1 h2)).2
  · intro v hv h0
    by_cases e : v = w
    · left; rw [e]; simp
    · rw [hs, if_neg e] at h0
      rcases h.stk v hv h0 with h1 | h1
      · exact Or.inl (List.mem_append_left _ h1)
      · exact Or.inr h1
  · intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · exact ⟨(h.stv v hv).1, (hge v (h.stv v hv).2).2⟩
    · simp only [List.mem_singleton] at hv
      subst hv
      exact ⟨hw, by rw [hs, if_pos rfl]; omega⟩
  · refine List.pairwise_append.mpr ⟨h.chn.imp mono, by simp, fun a ha b hb => ?_⟩
    simp only [List.mem_singleton] at hb
    subst hb
    exact hFw a ha

/-- The vertex at the top of the stack goes to its next arc. -/
theorem D.scan (C : Ctx edges n from_ to_ nxt) (h : D edges n from_ to_ vs rk pv pe it F) {v j : Nat} {vI : Int}
    (ev : vI = v) (hv : v ∈ F) (hj : j < 2 * edges.size) (hi : it[v]! = (j : Int)) (hf : at_ from_ j = v)
    (hr : 0 ≤ rk[at_ to_ j]!) : D edges n from_ to_ vs rk pv pe (set it vI nxt[j]!) F := by
  subst ev
  have hvn := (h.stv v hv).1
  have hs : ∀ u : Nat, (set it v nxt[j]!)[u]! = if u = v then nxt[j]! else it[u]! := fun u => by
    rw [getElemBang_set _ _ _ _ (by rw [h.sit]; simpa using hvn)]; simp
  obtain ⟨l1, l2, l3⟩ := C.nx j hj
  rw [hf] at l2 l3
  refine ⟨h.srk, h.spv, h.spe, by simp [h.sit], h.vs1, h.vs2, h.par, h.cmp, ?_, ?_, ?_, h.stv, h.chn⟩
  · intro u hu i hi2 h1 h2
    rw [hs] at h2
    by_cases e : u = v
    · rw [if_pos e] at h2
      by_cases c : i = j
      · rw [c]; exact hr
      · by_cases c2 : i < j
        · have := l2 i c2 (h1.trans e); omega
        · exact h.itp u hu i hi2 h1 (by rw [e, hi]; omega)
    · rw [if_neg e] at h2; exact h.itp u hu i hi2 h1 h2
  · intro u hu h0
    rw [hs] at h0 ⊢
    by_cases e : u = v
    · rw [if_pos e] at h0 ⊢
      obtain ⟨i, i1, i2, i3⟩ := l3 h0
      exact ⟨i, by omega, i2, i3.trans e.symm⟩
    · rw [if_neg e] at h0 ⊢; exact h.itq u hu h0
  · intro u hu h0
    by_cases e : u = v
    · left; rw [e]; exact hv
    · rw [hs, if_neg e]; exact h.stk u hu h0

theorem D.pop {v : Nat} (h : D edges n from_ to_ vs rk pv pe it (F ++ [v])) (hi : it[v]! < 0) :
    D edges n from_ to_ vs rk pv pe it F := by
  refine ⟨h.srk, h.spv, h.spe, h.sit, h.vs1, h.vs2, h.par, h.cmp, h.itp, h.itq, ?_, ?_, ?_⟩
  · intro u hu h0
    rcases h.stk u hu h0 with h1 | h1
    · rcases List.mem_append.mp h1 with h1 | h1
      · exact Or.inl h1
      · simp only [List.mem_singleton] at h1; subst h1; exact Or.inr hi
    · exact Or.inr h1
  · exact fun u hu => h.stv u (List.mem_append_left _ hu)
  · exact (List.pairwise_append.mp h.chn).1

theorem D.top {v : Nat} (h : D edges n from_ to_ vs rk pv pe it (F ++ [v])) :
    ∀ u ∈ F ++ [v], Anc (Pa n pv) u v := by
  intro u hu
  rcases List.mem_append.mp hu with hu | hu
  · exact (List.pairwise_append.mp h.chn).2.2 u hu v (by simp)
  · simp only [List.mem_singleton] at hu; subst hu; exact ReflTransGen.refl

end Steps

/-- The result of `dfs_forest`. -/
def rkF (rk : Array Int) (v : Nat) : Nat := rk[v]!.toNat
def tF (n : Nat) (pe : Array Int) (v : Nat) : Int := if v < n then pe[v]! else -1

structure FO (edges : Array (Int × Int)) (n : Nat) (vs rk pv pe : Array Int) : Prop where
  svs : vs.size = n
  srk : rk.size = n
  spv : pv.size = n
  spe : pe.size = n
  vs1 : ∀ i < n, ∃ v < n, vs[i]! = (v : Int) ∧ rk[v]! = (i : Int)
  rk0 : ∀ v < n, 0 ≤ rk[v]! ∧ rk[v]! < n
  pv0 : ∀ v < n, pv[v]! = -1 ∨ ∃ p, p < n ∧ pv[v]! = (p : Int)
  F : Forest (UArc edges) n (rkF rk) (Pa n pv) (tF n pe)

theorem D.done {edges : Array (Int × Int)} {n : Nat} {from_ to_ vs rk pv pe it : Array Int} {F : List Nat}
    (hE : Ends edges n) (h : D edges n from_ to_ vs rk pv pe it F) (hall : ∀ v < n, 0 ≤ rk[v]!) :
    FO edges n vs rk pv pe := by
  have inj : ∀ {u v}, u < n → v < n → rk[u]! = rk[v]! → u = v := by
    intro u v hu hv e
    have h1 := (h.vs2 u hu (hall u hu)).2
    have h2 := (h.vs2 v hv (hall v hv)).2
    rw [e] at h1
    omega
  have hsz : vs.size = n := by
    have a1 : n ≤ vs.size := by
      have : ((List.range n).map (fun v => rk[v]!.toNat)).Nodup := by
        refine List.Nodup.map_on ?_ List.nodup_range
        intro x hx y hy e
        have hx := List.mem_range.mp hx
        have hy := List.mem_range.mp hy
        have := hall x hx
        have := hall y hy
        exact inj hx hy (by omega)
      have := List.Nodup.length_le_of_subset this (l₂ := List.range vs.size) (fun x hx => by
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
        have hv := List.mem_range.mp hv
        have := (h.vs2 v hv (hall v hv)).1
        have := hall v hv
        exact List.mem_range.mpr (by omega))
      simpa using this
    have a2 : vs.size ≤ n := by
      have : ((List.range vs.size).map (fun i => vs[i]!.toNat)).Nodup := by
        refine List.Nodup.map_on ?_ List.nodup_range
        intro x hx y hy e
        obtain ⟨v, _, v1, v2⟩ := h.vs1 x (List.mem_range.mp hx)
        obtain ⟨w, _, w1, w2⟩ := h.vs1 y (List.mem_range.mp hy)
        have : v = w := by omega
        subst this; omega
      have := List.Nodup.length_le_of_subset this (l₂ := List.range n) (fun x hx => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
        obtain ⟨v, v0, v1, v2⟩ := h.vs1 i (List.mem_range.mp hi)
        exact List.mem_range.mpr (by omega))
      simpa using this
    omega
  refine ⟨hsz, h.srk, h.spv, h.spe, fun i hi => h.vs1 i (by omega), fun v hv => ⟨hall v hv, ?_⟩, fun v hv => ?_, ?_⟩
  · have := (h.vs2 v hv (hall v hv)).1; omega
  · rcases h.par v hv with ⟨a, _⟩ | ⟨p, _, a, b, _⟩
    · exact Or.inl a
    · exact Or.inr ⟨p, a, b⟩
  · refine ⟨?_, ?_, ?_, fun hp => ⟨hp.1, hp.2.1⟩, ?_, ?_, fun hj => uarc_lt hE hj, ?_⟩
    · rintro p q v ⟨_, _, a⟩ ⟨_, _, b⟩; omega
    · rintro p v ⟨a, b, c⟩
      rcases h.par v b with ⟨d, _⟩ | ⟨q, _, d, e, _, _, f, g⟩
      · omega
      · have : p = q := by omega
        subst this
        unfold rkF; omega
    · intro u v hu hv e
      have := hall u hu
      have := hall v hv
      exact inj hu hv (by unfold rkF at e; omega)
    · rintro p v ⟨a, b, c⟩
      rcases h.par v b with ⟨d, _⟩ | ⟨q, e, d, d2, d3, d4, _⟩
      · omega
      · have : p = q := by omega
        subst this
        exact ⟨e, by unfold tF; rw [if_pos b]; exact d3, d4⟩
    · intro v hv
      unfold tF
      split
      · next b =>
        rcases h.par v b with ⟨_, d⟩ | ⟨q, e, d, d2, _⟩
        · omega
        · exact absurd ⟨d, b, d2⟩ (hv q)
      · omega
    · intro e u w hj
      obtain ⟨b1, b2⟩ := uarc_lt hE hj
      rcases lt_trichotomy rk[u]! rk[w]! with c | c | c
      · exact Or.inl (h.cmp hj (hall u b1) c)
      · rw [inj b1 b2 c]; exact Or.inl ReflTransGen.refl
      · exact Or.inr (h.cmp ((gr edges).symm hj) (hall w b2) c)

theorem both_step {edges : Array (Int × Int)} {i : Nat} {from_ to_ : Array Int}
    (h : from_.size = 2 * edges.size ∧ to_.size = 2 * edges.size ∧ Both edges from_ to_ i) (hi : i < edges.size) :
    let f := set (set from_ (2 * (i : Int)) (get edges i).1) (2 * (i : Int) + 1) (get edges i).2
    let t := set (set to_ (2 * (i : Int)) (get edges i).2) (2 * (i : Int) + 1) (get edges i).1
    f.size = 2 * edges.size ∧ t.size = 2 * edges.size ∧ Both edges f t (i + 1) := by
  obtain ⟨h1, h2, h4⟩ := h
  have he : get edges (i : Int) = edges[i]! := by simp [get]
  rw [he]
  obtain ⟨f1, f2, f3⟩ := two_sets (l := from_) (i := i) (a := edges[i]!.1) (b := edges[i]!.2) (by omega)
  obtain ⟨t1, t2, t3⟩ := two_sets (l := to_) (i := i) (a := edges[i]!.2) (b := edges[i]!.1) (by omega)
  refine ⟨by simp [h1], by simp [h2], fun e he' => ?_⟩
  by_cases c : e = i
  · subst c; exact ⟨f1, t1, f2, t2⟩
  · obtain ⟨a, b, c, d⟩ := h4 e (by omega)
    rw [f3 _ (by omega), f3 _ (by omega), t3 _ (by omega), t3 _ (by omega)]
    exact ⟨a, b, c, d⟩

/-- The invariant of the loops of `dfs_forest`: the vertices below `k` are visited. -/
def SI (edges : Array (Int × Int)) (n : Nat) (from_ to_ : Array Int) (k : Nat) (vs rk pv pe it st : Array Int) : Prop :=
  ∃ F, D edges n from_ to_ vs rk pv pe it F ∧ st = (F.map (fun v : Nat => (v : Int))).toArray ∧ ∀ v < k, 0 ≤ rk[v]!

section Loop

variable {edges : Array (Int × Int)} {n k : Nat} {from_ to_ nxt vs rk pv pe it st : Array Int}

theorem rk_set_ge {w : Nat} (hw : w < rk.size) {x : Int} (hx : 0 ≤ x) {v : Nat} (h : 0 ≤ rk[v]!) : 0 ≤ (set rk w x)[v]! := by
  rw [getElemBang_set _ _ _ _ (by simpa using hw)]
  split
  · exact hx
  · exact h

theorem si_root (hE : Ends edges n) (C : Ctx edges n from_ to_ nxt) (h : SI edges n from_ to_ k vs rk pv pe it st)
    (hst : st.size = 0) (hk : k < n) (hr : rk[k]! < 0) :
    SI edges n from_ to_ (k + 1) (vs.push k) (set rk k (size vs)) pv pe it (st.push k) := by
  obtain ⟨F, h1, h2, h3⟩ := h
  have hF : F = [] := by rw [h2] at hst; simpa using hst
  subst hF
  have hp : pv[k]! = -1 ∧ pe[k]! = -1 := by
    rcases h1.par k hk with h | ⟨p, e, _, _, _, _, h4, h5⟩
    · exact h
    · omega
  refine ⟨[k], h1.visit hE C hk hr rfl h1.spv h1.spe (fun _ _ => ⟨rfl, rfl⟩) (Or.inl hp) (by simp), by rw [h2]; simp, ?_⟩
  intro v hv
  by_cases e : v = k
  · rw [getElemBang_set _ _ _ _ (by rw [h1.srk]; simpa using hk), if_pos (by simpa using e)]; simp [size]
  · exact rk_set_ge (by rw [h1.srk]; exact hk) (by simp [size]) (h3 v (by omega))

theorem si_pop (h : SI edges n from_ to_ k vs rk pv pe it st) (hne : st.size ≠ 0) (hi : get it (back st) < 0) :
    SI edges n from_ to_ k vs rk pv pe it st.pop ∧ st.pop.size + 1 = st.size := by
  obtain ⟨F, h1, h2, h3⟩ := h
  rcases List.eq_nil_or_concat F with rfl | ⟨F, v, rfl⟩
  · rw [h2] at hne; simp at hne
  · rw [List.concat_eq_append] at h1 h2
    rw [h2, back_map, get_eq, Int.toNat_natCast] at hi
    refine ⟨⟨F, h1.pop hi, by rw [h2]; simp, h3⟩, by rw [h2]; simp⟩

/-- What a step of the scan needs to know. -/
theorem si_arc (hE : Ends edges n) (C : Ctx edges n from_ to_ nxt) (h : SI edges n from_ to_ k vs rk pv pe it st)
    (hne : st.size ≠ 0) (hi : ¬ get it (back st) < 0) :
    ∃ (F : List Nat) (v j w : Nat), D edges n from_ to_ vs rk pv pe it (F ++ [v]) ∧ back st = (v : Int) ∧ v < n ∧
      st = ((F ++ [v]).map (fun v : Nat => (v : Int))).toArray ∧ j < 2 * edges.size ∧ it[v]! = (j : Int) ∧
      at_ from_ j = v ∧ at_ to_ j = w ∧ w < n ∧ get to_ (get it (back st)) = (w : Int) ∧
      get nxt (get it (back st)) = nxt[j]! ∧ get it (back st) = (j : Int) ∧ nxt[j]! < (j : Int) ∧
      (∀ v < k, 0 ≤ rk[v]!) := by
  obtain ⟨F, h1, h2, h3⟩ := h
  rcases List.eq_nil_or_concat F with rfl | ⟨F, v, rfl⟩
  · rw [h2] at hne; simp at hne
  · rw [List.concat_eq_append] at h1 h2
    have hb : back st = (v : Int) := by rw [h2, back_map]
    have hv : v < n := (h1.stv v (by simp)).1
    have hg : get it (back st) = it[v]! := by rw [hb, get_eq, Int.toNat_natCast]
    rw [hg] at hi ⊢
    obtain ⟨j, j1, j2, j3⟩ := h1.itq v hv (by omega)
    obtain ⟨a1, a2, a3⟩ := C.arc_lt hE j1
    refine ⟨F, v, j, at_ to_ j, h1, hb, hv, h2, j1, j2, j3, rfl, a2, ?_, ?_, j2, (C.nx j j1).1, h3⟩
    · rw [j2, get_eq, Int.toNat_natCast, a3]
    · rw [j2, get_eq, Int.toNat_natCast]

theorem si_seen (hE : Ends edges n) (C : Ctx edges n from_ to_ nxt) (h : SI edges n from_ to_ k vs rk pv pe it st)
    (hne : st.size ≠ 0) (hi : ¬ get it (back st) < 0) (hr : ¬ get rk (get to_ (get it (back st))) < 0) :
    SI edges n from_ to_ k vs rk pv pe (set it (back st) (get nxt (get it (back st)))) st ∧
      rem (2 * edges.size) (at_ from_) (set it (back st) (get nxt (get it (back st)))) <
        rem (2 * edges.size) (at_ from_) it := by
  obtain ⟨F, v, j, w, h1, hb, hv, h2, j1, j2, j3, j4, hw, j5, j6, j7, j8, h3⟩ := si_arc hE C h hne hi
  rw [j5, get_eq, Int.toNat_natCast] at hr
  rw [j6, hb]
  refine ⟨⟨F ++ [v], h1.scan C rfl (by simp) j1 j2 j3 (by rw [j4]; omega), h2, h3⟩, ?_⟩
  exact rem_set j1 (by simpa using j3.symm) (by rw [j3, h1.sit]; exact hv) (by rw [j3]; exact j2) j8

theorem si_push (hE : Ends edges n) (C : Ctx edges n from_ to_ nxt) (h : SI edges n from_ to_ k vs rk pv pe it st)
    (hne : st.size ≠ 0) (hi : ¬ get it (back st) < 0) (hr : get rk (get to_ (get it (back st))) < 0) :
    SI edges n from_ to_ k (vs.push (get to_ (get it (back st)))) (set rk (get to_ (get it (back st))) (size vs))
      (set pv (get to_ (get it (back st))) (back st)) (set pe (get to_ (get it (back st))) (div (get it (back st)) 2))
      (set it (back st) (get nxt (get it (back st)))) (st.push (get to_ (get it (back st)))) ∧
      rem (2 * edges.size) (at_ from_) (set it (back st) (get nxt (get it (back st)))) <
        rem (2 * edges.size) (at_ from_) it := by
  obtain ⟨F, v, j, w, h1, hb, hv, h2, j1, j2, j3, j4, hw, j5, j6, j7, j8, h3⟩ := si_arc hE C h hne hi
  rw [j5, get_eq, Int.toNat_natCast] at hr
  rw [j6, j5, j7, hb]
  have e1 : ∀ u : Nat, (set pv w v)[u]! = if u = w then (v : Int) else pv[u]! := fun u => by
    rw [getElemBang_set _ _ _ _ (by rw [h1.spv]; simpa using hw)]; simp
  have e2 : ∀ u : Nat, (set pe w (div j 2))[u]! = if u = w then ((j / 2 : Nat) : Int) else pe[u]! := fun u => by
    rw [getElemBang_set _ _ _ _ (by rw [h1.spe]; simpa using hw)]
    rw [show div (j : Int) 2 = ((j / 2 : Nat) : Int) from rfl]; simp
  have hrv := (h1.stv v (by simp)).2
  have h4 := h1.visit hE C hw hr (wI := w) rfl (pv' := set pv w v) (pe' := set pe w (div j 2)) (by simp [h1.spv])
    (by simp [h1.spe]) (fun u hu => by rw [e1, e2, if_neg hu, if_neg hu]; exact ⟨rfl, rfl⟩)
    (Or.inr ⟨v, j / 2, hv, by rw [e1, if_pos rfl], by rw [e2, if_pos rfl], (C.arc hE).mpr ⟨j, j1, rfl, j3, j4⟩, hrv⟩)
    (fun u hu => Or.inr ⟨v, by rw [e1, if_pos rfl], hv, h1.top u hu⟩)
  have hrw : 0 ≤ (set rk w (size vs))[at_ to_ j]! := by
    rw [j4, getElemBang_set _ _ _ _ (by rw [h1.srk]; simpa using hw), if_pos (by simp)]; simp [size]
  refine ⟨⟨F ++ [v] ++ [w], h4.scan C rfl (by simp) j1 j2 j3 hrw, by rw [h2]; simp, fun u hu => ?_⟩, ?_⟩
  · exact rk_set_ge (by rw [h1.srk]; exact hw) (by simp [size]) (h3 u hu)
  · exact rem_set j1 (by simpa using j3.symm) (by rw [j3, h1.sit]; exact hv) (by rw [j3]; exact j2) j8

end Loop

theorem dfs_forest_spec (n : Nat) (edges : Array (Int × Int)) (hn : n < 2 ^ 30) (hm : edges.size < 2 ^ 30)
    (hE : Ends edges n) (vs rk pv pe : Array Int) (hvs : vs.size = 0) (hrk : rk.size = n ∧ ∀ v < n, rk[v]! = -1)
    (hpv : pv.size = n ∧ ∀ v < n, pv[v]! = -1) (hpe : pe.size = n ∧ ∀ v < n, pe[v]! = -1) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.dfs_forest n edges vs rk pv pe
    ⦃⇓ r c => ⌜FO edges n r.1 r.2.1 r.2.2.1 r.2.2.2 ∧ c ≤ t0 + 6 * n + 17 * edges.size + 1⌝⦄ := by
  have len1 : (range 0 (size edges)).length = edges.size := by simp [range_length, size]
  have len2 : (range 0 (2 * size edges)).length = 2 * edges.size := by simp [range_length, size]; omega
  have len3 : (range 0 (n : Int)).length = n := by simp [range_length]
  have ctx : ∀ (r q : Array Int × Array Int), (r.1.size = 2 * edges.size ∧ r.2.size = 2 * edges.size ∧
      Both edges r.1 r.2 edges.size) → Bld (at_ r.1) n (2 * edges.size) (2 * edges.size) q.1 q.2 →
      Ctx edges n r.1 r.2 q.2 := fun r q h1 h2 => ⟨h1.1, h1.2.1, h1.2.2, h2.2.2.2⟩
  mvcgen [cp.dfs_forest]
  case inv1 =>
    exact ⇓⟨xs, q⟩ c => ⌜(q.1.size = 2 * edges.size ∧ q.2.size = 2 * edges.size ∧ Both edges q.1 q.2 xs.prefix.length) ∧
      c = t0 + 1 + 4 * edges.size + xs.prefix.length⌝
  case inv2 =>
    rename_i s0 h0 m t1 f0 t2 g0 r from_ to_ t3 s1 hI it0 t4 nxt0
    exact ⇓⟨xs, q⟩ c => ⌜Bld (at_ from_) n (2 * edges.size) xs.prefix.length q.1 q.2 ∧
      c = t0 + 1 + 5 * edges.size + n + 2 * edges.size + xs.prefix.length⌝
  case inv3 =>
    rename_i s0 h0 m t1 f0 t2 g0 r from_ to_ t3 s1 hI it0 t4 nxt0 r2 it1 nxt st0 s2 hJ
    exact ⇓⟨xs, q⟩ c => ⌜SI edges n from_ to_ xs.prefix.length q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2 ∧
      q.2.2.2.2.2.size = 0 ∧ c + 4 * rem (2 * edges.size) (at_ from_) q.2.2.2.2.1 ≤
        t0 + 1 + 17 * edges.size + n + 5 * xs.prefix.length⌝
  case vc5.inv =>
    rename_i s0 h0 m t1 f0 t2 g0 r from_ to_ t3 s1 hI it0 t4 nxt0 r2 it1 nxt st0 s2 hJ pref cur suff hr b vsa x1 rka x2 pva x3 pea x4 ita sta s3 hS hneg rkb vsb stb
    exact ⟨fun q c => ⌜SI edges n from_ to_ (pref.length + 1) q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2 ∧
        c + 4 * rem (2 * edges.size) (at_ from_) q.2.2.2.2.1 + q.2.2.2.2.2.size ≤
          t0 + 1 + 17 * edges.size + n + 5 * pref.length + 4⌝,
      fun q c => ⌜SI edges n from_ to_ (pref.length + 1) q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2 ∧
        q.2.2.2.2.2.size = 0 ∧ c + 4 * rem (2 * edges.size) (at_ from_) q.2.2.2.2.1 ≤
          t0 + 1 + 17 * edges.size + n + 5 * pref.length + 5⌝,
      fun q => 2 * rem (2 * edges.size) (at_ from_) q.2.2.2.2.1 + q.2.2.2.2.2.size⟩
  case vc1.step =>
    rename_i s0 h0 m t1 f0 t2 g0 pref cur suff hr b f1 g1 s1 hI f2 g2 f3 g3
    obtain ⟨hI, hc⟩ := hI
    dsimp only at hI hc
    obtain ⟨hcur, hlt⟩ := range_at hr
    have hlt : pref.length < edges.size := by simpa [m, size] using hlt
    subst hcur
    simp only [List.length_append, List.length_singleton]
    exact ⟨both_step hI hlt, by omega⟩
  case vc2.pre =>
    rename_i s0 h0 m t1 f0 t2 g0
    simp only [f0, g0, t1, t2, m, size, replicate, List.length_nil]
    refine ⟨⟨by simp; omega, by simp; omega, fun j hj => by omega⟩, by omega⟩
  case vc3.step =>
    rename_i s0 h0 m t1 f0 t2 g0 r from_ to_ t3 s1 hI it0 t4 nxt0 pref cur suff hr b it1 nxt1 s2 hJ nxt2 it2
    obtain ⟨hI, -⟩ := hI
    simp only [m, len1] at hI
    obtain ⟨hJ, hc⟩ := hJ
    dsimp only at hJ hc
    obtain ⟨hcur, hlt⟩ := range_at hr
    have hlt : pref.length < 2 * edges.size := by simp only [m, size] at hlt; omega
    subst hcur
    simp only [List.length_append, List.length_singleton]
    refine ⟨bld_step hJ hlt ?_, by omega⟩
    have h := hI.2.2 (pref.length / 2) (by omega)
    have he := hE (pref.length / 2) (by omega)
    rcases Nat.mod_two_eq_zero_or_one pref.length with c | c
    · rw [show 2 * (pref.length / 2) = pref.length by omega] at h
      rw [h.1]; omega
    · rw [show 2 * (pref.length / 2) + 1 = pref.length by omega] at h
      rw [h.2.2.1]; omega
  case vc4.post.success.pre =>
    rename_i s0 h0 m t1 f0 t2 g0 r from_ to_ t3 s1 hI it0 t4 nxt0
    obtain ⟨-, hc⟩ := hI
    simp only [m, len1] at hc
    simp only [it0, nxt0, t3, t4, m, size, replicate, List.length_nil]
    refine ⟨⟨by simp, by simp; omega, fun v hv => ?_, fun j hj => by omega⟩, by omega⟩
    rw [getElem!_pos _ v (by simpa using hv), Array.getElem_replicate]
    exact ⟨by omega, fun j hj => by omega, fun h => by omega⟩
  case vc6.step.isTrue =>
    rename_i s0 h0 m t1 f0 t2 g0 r from_ to_ t3 s1 hI it0 t4 nxt0 r2 it1 nxt st0 s2 hJ pref cur suff hr b vsa x1 rka x2 pva x3 pea x4 ita sta s3 hS hneg rkb vsb stb b2 vsc y1 rkc y2 pvc y3 pec y4 itc stc s4 hW hz
    obtain ⟨w1, w2⟩ := hW
    have hz : stc.size = 0 := by simpa using hz
    have w2 : s4 + 4 * rem (2 * edges.size) (at_ from_) itc + stc.size ≤
      t0 + 1 + 17 * edges.size + n + 5 * pref.length + 4 := w2
    refine ⟨w1, hz, ?_⟩
    show s4 + 1 + 4 * rem (2 * edges.size) (at_ from_) itc ≤ _
    omega
  case vc7.step.isFalse.isTrue =>
    rename_i s0 h0 m t1 f0 t2 g0 r from_ to_ t3 s1 hI it0 t4 nxt0 r2 it1 nxt st0 s2 hJ pref cur suff hr b vsa x1 rka x2 pva x3 pea x4 ita sta s3 hS hneg rkb vsb stb b2 vsc y1 rkc y2 pvc y3 pec y4 itc stc s4 hW hz v i hi st2
    obtain ⟨w1, w2⟩ := hW
    have hz : stc.size ≠ 0 := by simpa using hz
    obtain ⟨p1, p2⟩ := si_pop w1 hz (of_decide_eq_true hi)
    have p2 : stc.pop.size + 1 = stc.size := p2
    have w2 : s4 + 4 * rem (2 * edges.size) (at_ from_) itc + stc.size ≤
      t0 + 1 + 17 * edges.size + n + 5 * pref.length + 4 := w2
    refine ⟨⟨p1, ?_⟩, ?_⟩
    · show s4 + 1 + 4 * rem (2 * edges.size) (at_ from_) itc + stc.pop.size ≤ _
      omega
    · show 2 * rem (2 * edges.size) (at_ from_) itc + stc.pop.size < 2 * rem (2 * edges.size) (at_ from_) itc + stc.size
      omega
  case vc8.step.isFalse.isFalse.isTrue =>
    rename_i s0 h0 m t1 f0 t2 g0 r from_ to_ t3 s1 hI it0 t4 nxt0 r2 it1 nxt st0 s2 hJ pref cur suff hr b vsa x1 rka x2 pva x3 pea x4 ita sta s3 hS hneg rkb vsb stb b2 vsc y1 rkc y2 pvc y3 pec y4 itc stc s4 hW hz v i hi it2 w hw rk2 pv2 pe2 vs2 st2
    obtain ⟨hI, -⟩ := hI
    simp only [m, len1] at hI
    obtain ⟨hJ, -⟩ := hJ
    simp only [m, len2] at hJ
    obtain ⟨w1, w2⟩ := hW
    have hz : stc.size ≠ 0 := by simpa using hz
    rw [decide_eq_true_eq] at hi hw
    obtain ⟨p1, p2⟩ := si_push hE (ctx r r2 hI hJ) w1 hz hi hw
    have p2 : rem (2 * edges.size) (at_ from_) it2 < rem (2 * edges.size) (at_ from_) itc := p2
    have w2 : s4 + 4 * rem (2 * edges.size) (at_ from_) itc + stc.size ≤
      t0 + 1 + 17 * edges.size + n + 5 * pref.length + 4 := w2
    have hs2 : st2.size = stc.size + 1 := by simp only [st2, Array.size_push]
    refine ⟨⟨p1, ?_⟩, ?_⟩
    · show s4 + 1 + 1 + 1 + 4 * rem (2 * edges.size) (at_ from_) it2 + st2.size ≤ _
      omega
    · show 2 * rem (2 * edges.size) (at_ from_) it2 + st2.size < 2 * rem (2 * edges.size) (at_ from_) itc + stc.size
      omega
  case vc9.step.isFalse.isFalse.isFalse =>
    rename_i s0 h0 m t1 f0 t2 g0 r from_ to_ t3 s1 hI it0 t4 nxt0 r2 it1 nxt st0 s2 hJ pref cur suff hr b vsa x1 rka x2 pva x3 pea x4 ita sta s3 hS hneg rkb vsb stb b2 vsc y1 rkc y2 pvc y3 pec y4 itc stc s4 hW hz v i hi it2 w hw
    obtain ⟨hI, -⟩ := hI
    simp only [m, len1] at hI
    obtain ⟨hJ, -⟩ := hJ
    simp only [m, len2] at hJ
    obtain ⟨w1, w2⟩ := hW
    have hz : stc.size ≠ 0 := by simpa using hz
    rw [decide_eq_true_eq] at hi hw
    obtain ⟨p1, p2⟩ := si_seen hE (ctx r r2 hI hJ) w1 hz hi hw
    have p2 : rem (2 * edges.size) (at_ from_) it2 < rem (2 * edges.size) (at_ from_) itc := p2
    have w2 : s4 + 4 * rem (2 * edges.size) (at_ from_) itc + stc.size ≤
      t0 + 1 + 17 * edges.size + n + 5 * pref.length + 4 := w2
    refine ⟨⟨p1, ?_⟩, ?_⟩
    · show s4 + 1 + 4 * rem (2 * edges.size) (at_ from_) it2 + stc.size ≤ _
      omega
    · show 2 * rem (2 * edges.size) (at_ from_) it2 + stc.size < 2 * rem (2 * edges.size) (at_ from_) itc + stc.size
      omega
  case vc10.step.isTrue.pre =>
    rename_i s0 h0 m t1 f0 t2 g0 r from_ to_ t3 s1 hI it0 t4 nxt0 r2 it1 nxt st0 s2 hJ pref cur suff hr b vsa x1 rka x2 pva x3 pea x4 ita sta s3 hS hneg rkb vsb stb
    obtain ⟨hI, -⟩ := hI
    simp only [m, len1] at hI
    obtain ⟨hJ, -⟩ := hJ
    simp only [m, len2] at hJ
    obtain ⟨w1, w2, w3⟩ := hS
    dsimp only at w1
    have w2 : sta.size = 0 := w2
    have w3 : s3 + 4 * rem (2 * edges.size) (at_ from_) ita ≤ t0 + 1 + 17 * edges.size + n + 5 * pref.length := w3
    obtain ⟨hcur, hlt⟩ := range_at hr
    have hlt : pref.length < n := by simpa using hlt
    subst hcur
    rw [decide_eq_true_eq] at hneg
    have hs2 : stb.size = 1 := by simp only [stb, Array.size_push]; omega
    have := rem_le (A := 2 * edges.size) (fr := at_ from_) ita
    refine ⟨⟨si_root hE (ctx r r2 hI hJ) w1 w2 hlt hneg, ?_⟩, ?_⟩
    · show s3 + 1 + 1 + 1 + 4 * rem (2 * edges.size) (at_ from_) ita + stb.size ≤ _
      omega
    · show 2 * rem (2 * edges.size) (at_ from_) ita + stb.size < 2 ^ 64
      omega
  case vc11.step.isTrue.post.success =>
    rename_i s0 h0 m t1 f0 t2 g0 r from_ to_ t3 s1 hI it0 t4 nxt0 r2 it1 nxt st0 s2 hJ pref cur suff hr b vsa x1 rka x2 pva x3 pea x4 ita sta s3 hS hneg rkb vsb stb r3 vsc y1 rkc y2 pvc y3 pec y4 itc stc s4 hW
    obtain ⟨w1, w2, w3⟩ := hW
    simp only [List.length_append, List.length_singleton]
    refine ⟨w1, w2, ?_⟩
    have w3 : s4 + 4 * rem (2 * edges.size) (at_ from_) itc ≤ t0 + 1 + 17 * edges.size + n + 5 * pref.length + 5 := w3
    show s4 + 4 * rem (2 * edges.size) (at_ from_) itc ≤ _
    omega
  case vc12.step.isFalse =>
    rename_i s0 h0 m t1 f0 t2 g0 r from_ to_ t3 s1 hI it0 t4 nxt0 r2 it1 nxt st0 s2 hJ pref cur suff hr b vsa x1 rka x2 pva x3 pea x4 ita sta s3 hS hneg
    obtain ⟨w1, w2, w3⟩ := hS
    dsimp only at w1
    have w2 : sta.size = 0 := w2
    have w3 : s3 + 4 * rem (2 * edges.size) (at_ from_) ita ≤ t0 + 1 + 17 * edges.size + n + 5 * pref.length := w3
    obtain ⟨hcur, hlt⟩ := range_at hr
    subst hcur
    rw [decide_eq_true_eq, get_eq, Int.toNat_natCast] at hneg
    simp only [List.length_append, List.length_singleton]
    obtain ⟨F, f1, f2, f3⟩ := w1
    refine ⟨⟨F, f1, f2, fun v hv => ?_⟩, w2, by show s3 + 1 + 4 * rem (2 * edges.size) (at_ from_) ita ≤ _; omega⟩
    by_cases e : v = pref.length
    · rw [e]; omega
    · exact f3 v (by omega)
  case vc13.post.success.post.success.pre =>
    rename_i s0 h0 m t1 f0 t2 g0 r from_ to_ t3 s1 hI it0 t4 nxt0 r2 it1 nxt st0 s2 hJ
    obtain ⟨hJ, hc⟩ := hJ
    simp only [m, len2] at hJ hc
    have := rem_le (A := 2 * edges.size) (fr := at_ from_) it1
    obtain ⟨b1, b2, b3, b4⟩ := hJ
    refine ⟨⟨[], ?_, by simp [st0], fun v hv => by simp at hv⟩, by simp [st0], ?_⟩
    · refine ⟨hrk.1, hpv.1, hpe.1, b1, fun i hi => by have hi : i < vs.size := hi; omega, fun v hv h => ?_, fun v hv => Or.inl ⟨hpv.2 v hv, hpe.2 v hv⟩,
        fun hj h => ?_, fun v hv j hj h1 h2 => ?_, fun v hv h => ?_, fun v hv h => ?_, by simp, by simp⟩
      · rw [hrk.2 v hv] at h; omega
      · rw [hrk.2 _ (uarc_lt hE hj).1] at h; omega
      · have h3 := (b3 v hv).2.1 j hj h1
        have h2 : r2.1[v]! < (j : Int) := h2
        omega
      · exact (b3 v hv).2.2 h
      · rw [hrk.2 v hv] at h; omega
    · show s2 + 4 * rem (2 * edges.size) (at_ from_) it1 ≤ _
      simp only [List.length_nil]
      omega
  case vc14.post.success.post.success.post.success =>
    rename_i s0 h0 m t1 f0 t2 g0 r from_ to_ t3 s1 hI it0 t4 nxt0 r2 it1 nxt st0 s2 hJ r3 vsc y1 rkc y2 pvc y3 pec s4 hW
    obtain ⟨⟨F, f1, f2, f3⟩, w2, w3⟩ := hW
    rw [len3] at f3 w3
    exact ⟨f1.done hE f3, by omega⟩
  all_goals simp

/-- `x` is the least of `rk v` and the `rk w` over the candidates `Q v e w`. -/
def LowA (rk : Nat → Nat) (Q : Nat → Nat → Nat → Prop) (v : Nat) (x : Int) : Prop :=
  x ≤ rk v ∧ (∀ e w, Q v e w → x ≤ rk w) ∧ (x = rk v ∨ ∃ e w, Q v e w ∧ x = rk w)

theorem LowA.congr {rk : Nat → Nat} {Q Q' : Nat → Nat → Nat → Prop} {v : Nat} {x : Int} (h : LowA rk Q v x)
    (e : ∀ f w, Q v f w ↔ Q' v f w) : LowA rk Q' v x := by
  have : Q v = Q' v := by funext f w; exact propext (e f w)
  unfold LowA at h ⊢
  rw [this] at h
  exact h

theorem LowA.merge {rk : Nat → Nat} {Q Q' Q'' : Nat → Nat → Nat → Prop} {v u : Nat} {x y : Int} (h : LowA rk Q v x)
    (h2 : LowA rk Q' u y) (hu : rk v ≤ rk u) (hQ : ∀ e w, Q'' v e w ↔ Q v e w ∨ Q' u e w) :
    LowA rk Q'' v (min x y) := by
  obtain ⟨a1, a2, a3⟩ := h
  obtain ⟨b1, b2, b3⟩ := h2
  refine ⟨by omega, fun e w hq => ?_, ?_⟩
  · rcases (hQ e w).mp hq with h | h
    · have := a2 e w h; omega
    · have := b2 e w h; omega
  · rcases le_total x y with c | c
    · rw [min_eq_left c]
      rcases a3 with a3 | ⟨e, w, h, a3⟩
      · exact Or.inl a3
      · exact Or.inr ⟨e, w, (hQ e w).mpr (Or.inl h), a3⟩
    · rw [min_eq_right c]
      rcases b3 with b3 | ⟨e, w, h, b3⟩
      · left; omega
      · exact Or.inr ⟨e, w, (hQ e w).mpr (Or.inr h), b3⟩

/-- One more candidate. -/
theorem LowA.add {rk : Nat → Nat} {Q Q' : Nat → Nat → Nat → Prop} {v e w : Nat} {x : Int} (h : LowA rk Q v x)
    (hQ : ∀ f z, Q' v f z ↔ Q v f z ∨ (f = e ∧ z = w)) : LowA rk Q' v (min x (rk w)) := by
  obtain ⟨a1, a2, a3⟩ := h
  refine ⟨by omega, fun f z hq => ?_, ?_⟩
  · rcases (hQ f z).mp hq with h | ⟨rfl, rfl⟩
    · have := a2 f z h; omega
    · omega
  · rcases le_total x (rk w : Int) with c | c
    · rw [min_eq_left c]
      rcases a3 with a3 | ⟨f, z, h, a3⟩
      · exact Or.inl a3
      · exact Or.inr ⟨f, z, (hQ f z).mpr (Or.inl h), a3⟩
    · rw [min_eq_right c]
      exact Or.inr ⟨e, w, (hQ e w).mpr (Or.inr ⟨rfl, rfl⟩), rfl⟩

section Low

variable {edges : Array (Int × Int)} {n : Nat} {vs rk pv pe low : Array Int}

theorem FO.rkI (h : FO edges n vs rk pv pe) {v : Nat} (hv : v < n) : rk[v]! = (rkF rk v : Int) := by
  have := h.rk0 v hv; unfold rkF; omega

/-- The candidates from the first `k` edges. -/
def Qk (edges : Array (Int × Int)) (pe : Array Int) (k : Nat) (v e w : Nat) : Prop :=
  e < k ∧ UArc edges e v w ∧ pe[v]! ≠ (e : Int)

def LI2 (edges : Array (Int × Int)) (n : Nat) (rk pe : Array Int) (k : Nat) (low : Array Int) : Prop :=
  low.size = n ∧ ∀ v < n, LowA (rkF rk) (Qk edges pe k) v low[v]!

/-- Both ifs for the edge `k`. -/
theorem li2_step (hE : Ends edges n) (hf : FO edges n vs rk pv pe) {k : Nat} (hk : k < edges.size)
    (h : LI2 edges n rk pe k low) {a b : Int} (ha : a = (get edges k).1) (hb : b = (get edges k).2) :
    (get pe a ≠ k → get pe b ≠ k → LI2 edges n rk pe (k + 1)
      (set (set low a (min (get low a) (get rk b))) b
        (min (get (set low a (min (get low a) (get rk b))) b) (get rk a)))) ∧
    (get pe a ≠ k → ¬ get pe b ≠ k → LI2 edges n rk pe (k + 1) (set low a (min (get low a) (get rk b)))) ∧
    (¬ get pe a ≠ k → get pe b ≠ k → LI2 edges n rk pe (k + 1) (set low b (min (get low b) (get rk a)))) ∧
    (¬ get pe a ≠ k → ¬ get pe b ≠ k → LI2 edges n rk pe (k + 1) low) := by
  have he : get edges (k : Int) = edges[k]! := by simp [get]
  rw [he] at ha hb
  have hin := hE k hk
  obtain ⟨A, rfl⟩ : ∃ A : Nat, a = A := ⟨a.toNat, by omega⟩
  obtain ⟨B, rfl⟩ : ∃ B : Nat, b = B := ⟨b.toNat, by omega⟩
  have hA : A < n := by omega
  have hB : B < n := by omega
  have hj : ∀ {v w : Nat}, UArc edges k v w ↔ (v = A ∧ w = B) ∨ (v = B ∧ w = A) := by
    intro v w
    have e : edges[k]! = ((A : Int), (B : Int)) := by rw [ha, hb]
    unfold UArc
    rw [e]
    simp only [Prod.mk.injEq, Nat.cast_inj]
    omega
  obtain ⟨h1, h2⟩ := h
  simp only [get_eq, Int.toNat_natCast, hf.rkI hA, hf.rkI hB]
  have hset : ∀ (l : Array Int) (c : Nat), l.size = n → c < n → ∀ (x : Int) (v : Nat),
      (set l (c : Int) x)[v]! = if v = c then x else l[v]! := fun l c hl hc x v => by
    rw [getElemBang_set _ _ _ _ (by rw [hl]; simpa using hc)]; simp
  have hlt : ∀ {v e w : Nat}, Qk edges pe (k + 1) v e w ↔ Qk edges pe k v e w ∨
      (e = k ∧ ((v = A ∧ w = B) ∨ (v = B ∧ w = A)) ∧ pe[v]! ≠ (k : Int)) := by
    intro v e w
    unfold Qk
    constructor
    · rintro ⟨q1, q2, q3⟩
      by_cases c : e = k
      · subst c; exact Or.inr ⟨rfl, hj.mp q2, q3⟩
      · exact Or.inl ⟨by omega, q2, q3⟩
    · rintro (⟨q1, q2, q3⟩ | ⟨rfl, q2, q3⟩)
      · exact ⟨by omega, q2, q3⟩
      · exact ⟨by omega, hj.mpr q2, q3⟩
  refine ⟨fun ca cb => ⟨by simp [h1], fun v hv => ?_⟩, fun ca cb => ⟨by simp [h1], fun v hv => ?_⟩,
    fun ca cb => ⟨by simp [h1], fun v hv => ?_⟩, fun ca cb => ⟨h1, fun v hv => ?_⟩⟩
  · have hs1 : (set low A (min low[A]! (rkF rk B))).size = n := by simp [h1]
    rw [hset _ _ hs1 hB, hset _ _ h1 hA, hset _ _ h1 hA]
    by_cases eB : v = B
    · rw [if_pos eB, ← eB]
      by_cases eA : v = A
      · rw [if_pos eA, ← eA]
        have hAB : A = B := by omega
        have := (h2 v hv).add (Q' := Qk edges pe (k + 1)) (e := k) (w := v) (fun f z => by
          rw [hlt, ← eA, ← eB]
          rw [← eB] at cb
          constructor
          · rintro (h | ⟨h3, h4, _⟩)
            · exact Or.inl h
            · exact Or.inr ⟨h3, by omega⟩
          · rintro (h | ⟨h3, h4⟩)
            · exact Or.inl h
            · exact Or.inr ⟨h3, by omega, cb⟩)
        rw [min_assoc, min_self]; exact this
      · rw [if_neg eA]
        refine (h2 v hv).add (e := k) (w := A) (fun f z => ?_)
        rw [hlt, ← eB]
        rw [← eB] at cb
        constructor
        · rintro (h | ⟨h3, h4, _⟩)
          · exact Or.inl h
          · exact Or.inr ⟨h3, by omega⟩
        · rintro (h | ⟨h3, h4⟩)
          · exact Or.inl h
          · exact Or.inr ⟨h3, by omega, cb⟩
    · rw [if_neg eB]
      by_cases eA : v = A
      · rw [if_pos eA, ← eA]
        refine (h2 v hv).add (e := k) (w := B) (fun f z => ?_)
        rw [hlt, ← eA]
        rw [← eA] at ca
        constructor
        · rintro (h | ⟨h3, h4, _⟩)
          · exact Or.inl h
          · exact Or.inr ⟨h3, by omega⟩
        · rintro (h | ⟨h3, h4⟩)
          · exact Or.inl h
          · exact Or.inr ⟨h3, by omega, ca⟩
      · rw [if_neg eA]
        refine (h2 v hv).congr (fun f z => ?_)
        rw [hlt]
        constructor
        · exact Or.inl
        · rintro (h | ⟨h3, h4, _⟩)
          · exact h
          · omega
  · rw [hset _ _ h1 hA]
    by_cases eA : v = A
    · rw [if_pos eA, ← eA]
      refine (h2 v hv).add (e := k) (w := B) (fun f z => ?_)
      rw [hlt, ← eA]
      rw [← eA] at ca
      constructor
      · rintro (h | ⟨h3, h4, h5⟩)
        · exact Or.inl h
        · refine Or.inr ⟨h3, ?_⟩
          rcases h4 with h4 | h4
          · exact h4.2
          · rw [← h4.1] at cb; exact absurd h5 cb
      · rintro (h | ⟨h3, h4⟩)
        · exact Or.inl h
        · exact Or.inr ⟨h3, by omega, ca⟩
    · rw [if_neg eA]
      refine (h2 v hv).congr (fun f z => ?_)
      rw [hlt]
      constructor
      · exact Or.inl
      · rintro (h | ⟨h3, h4, h5⟩)
        · exact h
        · rcases h4 with h4 | h4
          · exact absurd h4.1 eA
          · rw [← h4.1] at cb; exact absurd h5 cb
  · rw [hset _ _ h1 hB]
    by_cases eB : v = B
    · rw [if_pos eB, ← eB]
      refine (h2 v hv).add (e := k) (w := A) (fun f z => ?_)
      rw [hlt, ← eB]
      rw [← eB] at cb
      constructor
      · rintro (h | ⟨h3, h4, h5⟩)
        · exact Or.inl h
        · refine Or.inr ⟨h3, ?_⟩
          rcases h4 with h4 | h4
          · rw [← h4.1] at ca; exact absurd h5 ca
          · exact h4.2
      · rintro (h | ⟨h3, h4⟩)
        · exact Or.inl h
        · exact Or.inr ⟨h3, by omega, cb⟩
    · rw [if_neg eB]
      refine (h2 v hv).congr (fun f z => ?_)
      rw [hlt]
      constructor
      · exact Or.inl
      · rintro (h | ⟨h3, h4, h5⟩)
        · exact h
        · rcases h4 with h4 | h4
          · rw [← h4.1] at ca; exact absurd h5 ca
          · exact absurd h4.1 eB
  · refine (h2 v hv).congr (fun f z => ?_)
    rw [hlt]
    constructor
    · exact Or.inl
    · rintro (h | ⟨h3, h4, h5⟩)
      · exact h
      · rcases h4 with h4 | h4
        · rw [← h4.1] at ca; exact absurd h5 ca
        · rw [← h4.1] at cb; exact absurd h5 cb

/-- The candidates of `v` when the vertices with `rk ≥ t` have been handed to their parents. -/
def Qt (edges : Array (Int × Int)) (n : Nat) (rk pv pe : Array Int) (t : Nat) (v e w : Nat) : Prop :=
  ∃ u, (u = v ∨ ∃ c, Pa n pv v c ∧ t ≤ rkF rk c ∧ Anc (Pa n pv) c u) ∧ Qk edges pe edges.size u e w

def LI3 (edges : Array (Int × Int)) (n : Nat) (rk pv pe : Array Int) (t : Nat) (low : Array Int) : Prop :=
  low.size = n ∧ ∀ v < n, LowA (rkF rk) (Qt edges n rk pv pe t) v low[v]!

theorem li3_init (hf : FO edges n vs rk pv pe) (h : LI2 edges n rk pe edges.size low) :
    LI3 edges n rk pv pe n low := by
  refine ⟨h.1, fun v hv => (h.2 v hv).congr (fun f z => ?_)⟩
  constructor
  · exact fun h => ⟨v, Or.inl rfl, h⟩
  · rintro ⟨u, rfl | ⟨c, c1, c2, _⟩, h⟩
    · exact h
    · have := hf.rk0 c c1.2.1
      unfold rkF at c2; omega

theorem li3_skip (hf : FO edges n vs rk pv pe) {t : Nat} (ht : t < n) (h : LI3 edges n rk pv pe (t + 1) low) {v : Int}
    (hv : v = get vs t) (hp : ¬ get pv v ≥ 0) : LI3 edges n rk pv pe t low := by
  obtain ⟨x, hx, h1, h2⟩ := hf.vs1 t ht
  have e : v = x := by rw [hv, get_eq]; simpa using h1
  rw [e, get_eq, Int.toNat_natCast] at hp
  refine ⟨h.1, fun v hv => (h.2 v hv).congr (fun f z => ?_)⟩
  constructor
  · rintro ⟨u, h | ⟨c, c1, c2, c3⟩, h3⟩
    · exact ⟨u, Or.inl h, h3⟩
    · exact ⟨u, Or.inr ⟨c, c1, by omega, c3⟩, h3⟩
  · rintro ⟨u, h | ⟨c, c1, c2, c3⟩, h3⟩
    · exact ⟨u, Or.inl h, h3⟩
    · refine ⟨u, Or.inr ⟨c, c1, ?_, c3⟩, h3⟩
      by_contra c4
      have : c = x := hf.F.inj c1.2.1 hx (by unfold rkF at *; omega)
      rw [← this, c1.2.2] at hp
      omega

theorem li3_step (hf : FO edges n vs rk pv pe) {t : Nat} (ht : t < n) (h : LI3 edges n rk pv pe (t + 1) low)
    {v p : Int} (hv : v = get vs t) (hp : p = get pv v) (hp0 : p ≥ 0) :
    LI3 edges n rk pv pe t (set low p (min (get low p) (get low v))) := by
  obtain ⟨x, hx, h1, h2⟩ := hf.vs1 t ht
  have e : v = x := by rw [hv, get_eq]; simpa using h1
  rw [e, get_eq, Int.toNat_natCast] at hp
  obtain ⟨q, hq, hq2⟩ : ∃ q, q < n ∧ pv[x]! = (q : Int) := by
    rcases hf.pv0 x hx with c | c
    · omega
    · exact c
  have ep : p = q := hp.trans hq2
  have hP : Pa n pv q x := ⟨hq, hx, hq2⟩
  have hrx : rkF rk x = t := by unfold rkF; omega
  rw [ep, e]
  simp only [get_eq, Int.toNat_natCast]
  refine ⟨by simp [h.1], fun v hv => ?_⟩
  rw [getElemBang_set _ _ _ _ (by rw [h.1]; simpa using hq), Int.toNat_natCast]
  by_cases ev : v = q
  · rw [if_pos ev, ev]
    -- all candidates of the subtree of `x`
    have hfull : LowA (rkF rk) (fun v e w => ∃ u, Anc (Pa n pv) v u ∧ Qk edges pe edges.size u e w) x low[x]! := by
      refine (h.2 x hx).congr (fun f z => ?_)
      constructor
      · rintro ⟨u, rfl | ⟨c, c1, c2, c3⟩, h3⟩
        · exact ⟨u, ReflTransGen.refl, h3⟩
        · exact ⟨u, (ReflTransGen.single c1).trans c3, h3⟩
      · rintro ⟨u, c, h3⟩
        rcases ReflTransGen.cases_head c with rfl | ⟨c, c1, c2⟩
        · exact ⟨x, Or.inl rfl, h3⟩
        · exact ⟨u, Or.inr ⟨c, c1, by have := hf.F.lt c1; omega, c2⟩, h3⟩
    refine (h.2 q hq).merge hfull (le_of_lt (hf.F.lt hP)) (fun f z => ?_)
    constructor
    · rintro ⟨u, c | ⟨c, c1, c2, c3⟩, h3⟩
      · exact Or.inl ⟨u, Or.inl c, h3⟩
      · by_cases c4 : rkF rk c = t
        · have : c = x := hf.F.inj c1.2.1 hx (by omega)
          subst this
          exact Or.inr ⟨u, c3, h3⟩
        · exact Or.inl ⟨u, Or.inr ⟨c, c1, by omega, c3⟩, h3⟩
    · rintro (⟨u, c | ⟨c, c1, c2, c3⟩, h3⟩ | ⟨u, c, h3⟩)
      · exact ⟨u, Or.inl c, h3⟩
      · exact ⟨u, Or.inr ⟨c, c1, by omega, c3⟩, h3⟩
      · exact ⟨u, Or.inr ⟨x, hP, by omega, c⟩, h3⟩
  · rw [if_neg ev]
    refine (h.2 v hv).congr (fun f z => ?_)
    constructor
    · rintro ⟨u, h | ⟨c, c1, c2, c3⟩, h3⟩
      · exact ⟨u, Or.inl h, h3⟩
      · exact ⟨u, Or.inr ⟨c, c1, by omega, c3⟩, h3⟩
    · rintro ⟨u, h | ⟨c, c1, c2, c3⟩, h3⟩
      · exact ⟨u, Or.inl h, h3⟩
      · refine ⟨u, Or.inr ⟨c, c1, ?_, c3⟩, h3⟩
        by_contra c4
        have : c = x := hf.F.inj c1.2.1 hx (by omega)
        subst this
        exact ev (hf.F.fn c1 hP)

/-- The result of `low_ranks`. -/
def LO (edges : Array (Int × Int)) (n : Nat) (rk pv pe low : Array Int) : Prop :=
  low.size = n ∧ ∀ v < n, Low (UArc edges) (rkF rk) (Pa n pv) (tF n pe) v low[v]!

theorem li3_done (hE : Ends edges n) (h : LI3 edges n rk pv pe 0 low) : LO edges n rk pv pe low := by
  have hT : ∀ u e, u < n → (pe[u]! ≠ (e : Int) ↔ (e : Int) ≠ tF n pe u) := by
    intro u e hu; unfold tF; rw [if_pos hu]; exact ne_comm
  refine ⟨h.1, fun v hv => ?_⟩
  obtain ⟨a1, a2, a3⟩ := h.2 v hv
  refine ⟨a1, fun e u w hj he hu => a2 e w ⟨u, ?_, hj.1, hj, (hT u e (uarc_lt hE hj).1).mpr he⟩, ?_⟩
  · rcases ReflTransGen.cases_head hu with rfl | ⟨c, c1, c2⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨c, c1, by omega, c2⟩
  · rcases a3 with a3 | ⟨e, w, ⟨u, hu, q1, q2, q3⟩, a3⟩
    · exact Or.inl a3
    · refine Or.inr ⟨e, u, w, q2, (hT u e (uarc_lt hE q2).1).mp q3, ?_, a3⟩
      rcases hu with rfl | ⟨c, c1, _, c2⟩
      · exact ReflTransGen.refl
      · exact (ReflTransGen.single c1).trans c2

end Low

theorem low_ranks_spec (n : Nat) (edges : Array (Int × Int)) (hE : Ends edges n) (vs rk pv pe : Array Int)
    (hf : FO edges n vs rk pv pe) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.low_ranks n edges vs rk pv pe
    ⦃⇓ r c => ⌜LO edges n rk pv pe r ∧ c ≤ t0 + 4 * n + edges.size + 1⌝⦄ := by
  have len1 : (range 0 (size edges)).length = edges.size := by simp [range_length, size]
  have len3 : (range 0 (n : Int)).length = n := by simp [range_length]
  have len4 : (rangeDown 0 ((n : Int) - 1)).length = n := by simp [rangeDown]
  mvcgen [cp.low_ranks]
  case inv1 =>
    exact ⇓⟨xs, q⟩ c => ⌜(q.size = n ∧ ∀ v < xs.prefix.length, q[v]! = rk[v]!) ∧ c = t0 + 1 + n + xs.prefix.length⌝
  case inv2 =>
    exact ⇓⟨xs, q⟩ c => ⌜LI2 edges n rk pe xs.prefix.length q ∧ c = t0 + 1 + 2 * n + xs.prefix.length⌝
  case inv3 =>
    exact ⇓⟨xs, q⟩ c => ⌜LI3 edges n rk pv pe (n - xs.prefix.length) q ∧
      c = t0 + 1 + 2 * n + edges.size + xs.prefix.length⌝
  case vc1.step =>
    rename_i s0 h0 m t1 low0 pref cur suff hr b s1 hI low1
    obtain ⟨⟨h1, h2⟩, hc⟩ := hI
    dsimp only at h1 h2 hc
    obtain ⟨hcur, hlt⟩ := range_at hr
    have hlt : pref.length < n := by simpa using hlt
    subst hcur
    simp only [List.length_append, List.length_singleton]
    refine ⟨⟨by simp [low1, h1], fun v hv => ?_⟩, by omega⟩
    rw [getElemBang_set _ _ _ _ (by rw [h1]; simpa using hlt), get_eq, Int.toNat_natCast]
    by_cases e : v = pref.length
    · rw [if_pos e, e]
    · rw [if_neg e]; exact h2 v (by omega)
  case vc2.pre =>
    rename_i s0 h0 m t1 low0
    refine ⟨⟨by simp [low0, t1, replicate], fun v hv => by simp at hv⟩, ?_⟩
    simp only [t1, Int.toNat_natCast, List.length_nil]
    omega
  case vc3.step.isTrue.isTrue =>
    rename_i s0 h0 m t1 low0 r s1 hJ pref cur suff hr b s2 hI a bb jp ha low1 hb low2
    obtain ⟨hI, hc⟩ := hI
    dsimp only at hI hc
    obtain ⟨hcur, hlt⟩ := range_at hr
    have hlt : pref.length < edges.size := by simpa [m, size] using hlt
    subst hcur
    simp only [List.length_append, List.length_singleton]
    exact ⟨(li2_step hE hf hlt hI rfl rfl).1 (of_decide_eq_true ha) (of_decide_eq_true hb), by omega⟩
  case vc4.step.isTrue.isFalse =>
    rename_i s0 h0 m t1 low0 r s1 hJ pref cur suff hr b s2 hI a bb jp ha low1 hb
    obtain ⟨hI, hc⟩ := hI
    dsimp only at hI hc
    obtain ⟨hcur, hlt⟩ := range_at hr
    have hlt : pref.length < edges.size := by simpa [m, size] using hlt
    subst hcur
    simp only [List.length_append, List.length_singleton]
    exact ⟨(li2_step hE hf hlt hI rfl rfl).2.1 (of_decide_eq_true ha) (fun h => hb (decide_eq_true h)), by omega⟩
  case vc5.step.isFalse.isTrue =>
    rename_i s0 h0 m t1 low0 r s1 hJ pref cur suff hr b s2 hI a bb jp ha hb low1
    obtain ⟨hI, hc⟩ := hI
    dsimp only at hI hc
    obtain ⟨hcur, hlt⟩ := range_at hr
    have hlt : pref.length < edges.size := by simpa [m, size] using hlt
    subst hcur
    simp only [List.length_append, List.length_singleton]
    exact ⟨(li2_step hE hf hlt hI rfl rfl).2.2.1 (fun h => ha (decide_eq_true h)) (of_decide_eq_true hb), by omega⟩
  case vc6.step.isFalse.isFalse =>
    rename_i s0 h0 m t1 low0 r s1 hJ pref cur suff hr b s2 hI a bb jp ha hb
    obtain ⟨hI, hc⟩ := hI
    dsimp only at hI hc
    obtain ⟨hcur, hlt⟩ := range_at hr
    have hlt : pref.length < edges.size := by simpa [m, size] using hlt
    subst hcur
    simp only [List.length_append, List.length_singleton]
    exact ⟨(li2_step hE hf hlt hI rfl rfl).2.2.2 (fun h => ha (decide_eq_true h)) (fun h => hb (decide_eq_true h)),
      by omega⟩
  case vc7.post.success.pre =>
    rename_i s0 h0 m t1 low0 r s1 hJ
    obtain ⟨⟨h1, h2⟩, hc⟩ := hJ
    rw [len3] at h2 hc
    refine ⟨⟨h1, fun v hv => ?_⟩, by simp only [List.length_nil]; omega⟩
    rw [h2 v hv, hf.rkI hv]
    exact ⟨le_refl _, fun e w h => by simp [Qk] at h, Or.inl rfl⟩
  case vc8.step.isTrue =>
    rename_i s0 h0 m t1 low0 r s1 hJ r2 s2 hJ2 pref cur suff hr b s3 hI v p hp low1
    obtain ⟨hI, hc⟩ := hI
    dsimp only at hI hc
    obtain ⟨hcur, hlt⟩ := Proofs.Cpp.SegmentTree.rangeDown_cursor hr
    have ec : cur = ((n - (pref.length + 1) : Nat) : Int) := by omega
    subst ec
    simp only [List.length_append, List.length_singleton]
    rw [show n - pref.length = n - (pref.length + 1) + 1 by omega] at hI
    exact ⟨li3_step hf (by omega) hI rfl rfl (of_decide_eq_true hp), by omega⟩
  case vc9.step.isFalse =>
    rename_i s0 h0 m t1 low0 r s1 hJ r2 s2 hJ2 pref cur suff hr b s3 hI v p hp
    obtain ⟨hI, hc⟩ := hI
    dsimp only at hI hc
    obtain ⟨hcur, hlt⟩ := Proofs.Cpp.SegmentTree.rangeDown_cursor hr
    have ec : cur = ((n - (pref.length + 1) : Nat) : Int) := by omega
    subst ec
    simp only [List.length_append, List.length_singleton]
    rw [show n - pref.length = n - (pref.length + 1) + 1 by omega] at hI
    exact ⟨li3_skip hf (by omega) hI rfl (fun h => hp (decide_eq_true h)), by omega⟩
  case vc10.post.success.post.success.pre =>
    rename_i s0 h0 m t1 low0 r s1 hJ r2 s2 hJ2
    obtain ⟨h1, hc⟩ := hJ2
    simp only [m, len1] at h1 hc
    exact ⟨li3_init hf h1, by simp only [List.length_nil]; omega⟩
  case vc11.post.success.post.success.post.success =>
    rename_i s0 h0 m t1 low0 r s1 hJ r2 s2 hJ2 r3 s3 hJ3
    obtain ⟨h1, hc⟩ := hJ3
    rw [len4] at h1 hc
    rw [Nat.sub_self] at h1
    have := h1.1
    exact ⟨li3_done hE h1, by omega⟩
  all_goals simp

/-! ## Numbering the heads -/

/-- The numbers `comp` of the heads of the vertices of rank below `i` (those with `Dom`); `c` heads so far. -/
def CI (n : Nat) (rk : Nat → Nat) (P : Nat → Nat → Prop) (H Dom : Nat → Prop) (i : Nat) (comp : Array Int) (c : Int) :
    Prop :=
  comp.size = n ∧ ∃ hs : List Nat, c = hs.length ∧
    (∀ x < hs.length, hs[x]! < n ∧ rk hs[x]! < i ∧ H hs[x]! ∧ comp[hs[x]!]! = (x : Int)) ∧
    ∀ v < n, rk v < i → Dom v → ∃ h x, x < hs.length ∧ hs[x]! = h ∧ Hd H P v h ∧ comp[v]! = (x : Int)

section Number

variable {n : Nat} {rk : Nat → Nat} {P : Nat → Nat → Prop} {H Dom : Nat → Prop} {i : Nat} {comp : Array Int} {c : Int}

theorem ci_init : CI n rk P H Dom 0 (replicate (n : Int) c) 0 := by
  refine ⟨by simp [replicate], [], rfl, by simp, fun v _ h => by omega⟩

theorem set_at {l : Array Int} {v : Nat} (hl : l.size = n) (hv : v < n) (x : Int) (u : Nat) :
    (set l (v : Int) x)[u]! = if u = v then x else l[u]! := by
  rw [getElemBang_set _ _ _ _ (by rw [hl]; simpa using hv)]; simp

theorem ci_new (inj : ∀ {u v}, u < n → v < n → rk u = rk v → u = v) (h : CI n rk P H Dom i comp c) {v : Nat}
    (hv : v < n) (hr : rk v = i) (hH : H v) : CI n rk P H Dom (i + 1) (set comp v c) (c + 1) := by
  obtain ⟨h1, hs, h2, h3, h4⟩ := h
  have hne : ∀ u, rk u < i → u ≠ v := by rintro u hu rfl; omega
  have hg : ∀ x < hs.length, (hs ++ [v])[x]! = hs[x]! := fun x hx => by
    rw [getElem!_pos _ x (by simp; omega), getElem!_pos _ x hx, List.getElem_append_left hx]
  have hgv : (hs ++ [v])[hs.length]! = v := by simp
  refine ⟨by simp [h1], hs ++ [v], by simp [h2], fun x hx => ?_, fun u hu hru hd => ?_⟩
  · rw [List.length_append, List.length_singleton] at hx
    rw [set_at h1 hv]
    by_cases e : x = hs.length
    · subst e
      rw [hgv, if_pos rfl]
      exact ⟨hv, by omega, hH, h2⟩
    · obtain ⟨a1, a2, a3, a4⟩ := h3 x (by omega)
      rw [hg x (by omega), if_neg (hne _ a2)]
      exact ⟨a1, by omega, a3, a4⟩
  · rw [set_at h1 hv]
    by_cases e : u = v
    · subst e
      rw [if_pos rfl]
      exact ⟨u, hs.length, by simp, hgv, Hd.self hH, h2⟩
    · have : rk u ≠ i := fun c => e (inj hu hv (c.trans hr.symm))
      obtain ⟨g, x, a1, a2, a3, a4⟩ := h4 u hu (by omega) hd
      rw [if_neg e]
      exact ⟨g, x, by simp; omega, by rw [hg x a1]; exact a2, a3, a4⟩

theorem ci_old (inj : ∀ {u v}, u < n → v < n → rk u = rk v → u = v) (h : CI n rk P H Dom i comp c) {v p : Nat}
    (hv : v < n) (hr : rk v = i) (hH : ¬ H v) (hp : P p v) (hpn : p < n) (hpr : rk p < i) (hd : Dom p) :
    CI n rk P H Dom (i + 1) (set comp v comp[p]!) c := by
  obtain ⟨h1, hs, h2, h3, h4⟩ := h
  have hne : ∀ u, rk u < i → u ≠ v := by rintro u hu rfl; omega
  refine ⟨by simp [h1], hs, h2, fun x hx => ?_, fun u hu hru hd2 => ?_⟩
  · obtain ⟨a1, a2, a3, a4⟩ := h3 x hx
    rw [set_at h1 hv, if_neg (hne _ a2)]
    exact ⟨a1, by omega, a3, a4⟩
  · rw [set_at h1 hv]
    by_cases e : u = v
    · subst e
      rw [if_pos rfl]
      obtain ⟨g, x, a1, a2, a3, a4⟩ := h4 p hpn hpr hd
      exact ⟨g, x, a1, a2, Hd.up hH hp a3, a4⟩
    · have : rk u ≠ i := fun c => e (inj hu hv (c.trans hr.symm))
      obtain ⟨g, x, a1, a2, a3, a4⟩ := h4 u hu (by omega) hd2
      rw [if_neg e]
      exact ⟨g, x, a1, a2, a3, a4⟩

theorem ci_skip (inj : ∀ {u v}, u < n → v < n → rk u = rk v → u = v) (h : CI n rk P H Dom i comp c) {v : Nat}
    (hv : v < n) (hr : rk v = i) (hd : ¬ Dom v) : CI n rk P H Dom (i + 1) comp c := by
  obtain ⟨h1, hs, h2, h3, h4⟩ := h
  refine ⟨h1, hs, h2, fun x hx => ?_, fun u hu hru hd2 => ?_⟩
  · obtain ⟨a1, a2, a3⟩ := h3 x hx
    exact ⟨a1, by omega, a3⟩
  · by_cases e : rk u = i
    · exact absurd hd2 (inj hu hv (e.trans hr.symm) ▸ hd)
    · exact h4 u hu (by omega) hd2

end Number

/-- The result of `two_edge_components`. -/
def TeAns (edges : Array (Int × Int)) (n : Nat) (r : Array Int) : Prop :=
  r.size = n ∧ (∃ c : Nat, (∀ v < n, 0 ≤ r[v]! ∧ r[v]! < c) ∧ ∀ x < c, ∃ v < n, r[v]! = (x : Int)) ∧
    ∀ u < n, ∀ v < n, (r[u]! = r[v]! ↔ TE (UArc edges) u v)

theorem replicate_neg (n : Nat) : (replicate (n : Int) (-1 : Int)).size = n ∧ ∀ v < n, (replicate (n : Int) (-1 : Int))[v]! = -1 := by
  refine ⟨by simp [replicate], fun v hv => ?_⟩
  simp [replicate, getElem!_pos, hv]

abbrev HE (edges : Array (Int × Int)) (n : Nat) (pv pe : Array Int) : Nat → Prop := HeadE (UArc edges) (Pa n pv) (tF n pe)
abbrev HB (edges : Array (Int × Int)) (n : Nat) (pv : Array Int) : Nat → Prop := HeadB (UArc edges) (Pa n pv)
abbrev HasP (n : Nat) (pv : Array Int) (v : Nat) : Prop := ∃ p, Pa n pv p v

section Steps

variable {edges : Array (Int × Int)} {n : Nat} {vs rk pv pe low comp : Array Int} {c : Int} {i : Nat}

/-- The vertex at position `i`. -/
theorem FO.at (hf : FO edges n vs rk pv pe) (hi : i < n) : ∃ x : Nat, x < n ∧ get vs i = (x : Int) ∧ rkF rk x = i ∧
    rk[x]! = (i : Int) := by
  obtain ⟨x, hx, h1, h2⟩ := hf.vs1 i hi
  exact ⟨x, hx, by rw [get_eq]; simpa using h1, by unfold rkF; omega, h2⟩

theorem te_new (hf : FO edges n vs rk pv pe) (hl : LO edges n rk pv pe low)
    (h : CI n (rkF rk) (Pa n pv) (HE edges n pv pe) (fun _ => True) i comp c) (hi : i < n)
    (hc : get low (get vs i) = get rk (get vs i)) :
    CI n (rkF rk) (Pa n pv) (HE edges n pv pe) (fun _ => True) (i + 1) (set comp (get vs i) c) (c + 1) := by
  obtain ⟨x, hx, e1, e2, e3⟩ := hf.at hi
  rw [e1] at hc ⊢
  simp only [get_eq, Int.toNat_natCast] at hc
  refine ci_new hf.F.inj h hx e2 ((headE_iff (gr edges) hf.F (hl.2 x hx)).mp ?_)
  rw [hc, hf.rkI hx]

theorem te_old (hf : FO edges n vs rk pv pe) (hl : LO edges n rk pv pe low)
    (h : CI n (rkF rk) (Pa n pv) (HE edges n pv pe) (fun _ => True) i comp c) (hi : i < n)
    (hc : ¬ get low (get vs i) = get rk (get vs i)) :
    CI n (rkF rk) (Pa n pv) (HE edges n pv pe) (fun _ => True) (i + 1)
      (set comp (get vs i) (get comp (get pv (get vs i)))) c := by
  obtain ⟨x, hx, e1, e2, e3⟩ := hf.at hi
  rw [e1] at hc ⊢
  simp only [get_eq, Int.toNat_natCast] at hc ⊢
  have hH : ¬ HE edges n pv pe x := fun hh => hc (by
    rw [(headE_iff (gr edges) hf.F (hl.2 x hx)).mpr hh, hf.rkI hx])
  obtain ⟨p, _, _, _, hp, _⟩ := not_headE hf.F hH
  have hp2 : pv[x]! = (p : Int) := hp.2.2
  rw [hp2, Int.toNat_natCast]
  exact ci_old hf.F.inj h hx e2 hH hp hp.1 (by have := hf.F.lt hp; omega) trivial

theorem te_done (hf : FO edges n vs rk pv pe)
    (h : CI n (rkF rk) (Pa n pv) (HE edges n pv pe) (fun _ => True) n comp c) : TeAns edges n comp := by
  obtain ⟨h1, hs, h2, h3, h4⟩ := h
  have hr : ∀ v < n, rkF rk v < n := fun v hv => by have := hf.rk0 v hv; unfold rkF; omega
  refine ⟨h1, ⟨hs.length, fun v hv => ?_, fun x hx => ⟨_, (h3 x hx).1, (h3 x hx).2.2.2⟩⟩, fun u hu v hv => ?_⟩
  · obtain ⟨h, x, a1, _, _, a4⟩ := h4 v hv (hr v hv) trivial
    omega
  · obtain ⟨h, x, a1, a2, a3, a4⟩ := h4 u hu (hr u hu) trivial
    obtain ⟨g, y, b1, b2, b3, b4⟩ := h4 v hv (hr v hv) trivial
    rw [← te_iff (gr edges) hf.F a3 b3]
    constructor
    · intro e
      have : x = y := by omega
      subst this; rw [← a2, ← b2]
    · rintro rfl
      have c1 := (h3 x a1).2.2.2
      have c2 := (h3 y b1).2.2.2
      rw [a2] at c1
      rw [b2] at c2
      rw [a4, b4, ← c1, ← c2]

theorem bc_new (hf : FO edges n vs rk pv pe) (hl : LO edges n rk pv pe low)
    (h : CI n (rkF rk) (Pa n pv) (HB edges n pv) (HasP n pv) i comp c) (hi : i < n)
    (hp : get pv (get vs i) ≥ 0) (hc : get low (get vs i) ≥ get rk (get pv (get vs i))) :
    CI n (rkF rk) (Pa n pv) (HB edges n pv) (HasP n pv) (i + 1) (set comp (get vs i) c) (c + 1) := by
  obtain ⟨x, hx, e1, e2, e3⟩ := hf.at hi
  rw [e1] at hc hp ⊢
  simp only [get_eq, Int.toNat_natCast] at hc hp
  obtain ⟨q, hq, hq2⟩ : ∃ q, q < n ∧ pv[x]! = (q : Int) := (hf.pv0 x hx).resolve_left (by omega)
  rw [hq2, Int.toNat_natCast, hf.rkI hq] at hc
  exact ci_new hf.F.inj h hx e2 ((headB_iff (gr edges) hf.F ⟨hq, hx, hq2⟩ (hl.2 x hx)).mp hc)

theorem bc_old (hf : FO edges n vs rk pv pe) (hl : LO edges n rk pv pe low)
    (h : CI n (rkF rk) (Pa n pv) (HB edges n pv) (HasP n pv) i comp c) (hi : i < n)
    (hp : get pv (get vs i) ≥ 0) (hc : ¬ get low (get vs i) ≥ get rk (get pv (get vs i))) :
    CI n (rkF rk) (Pa n pv) (HB edges n pv) (HasP n pv) (i + 1) (set comp (get vs i) (get comp (get pv (get vs i)))) c := by
  obtain ⟨x, hx, e1, e2, e3⟩ := hf.at hi
  rw [e1] at hc hp ⊢
  simp only [get_eq, Int.toNat_natCast] at hc hp ⊢
  obtain ⟨q, hq, hq2⟩ : ∃ q, q < n ∧ pv[x]! = (q : Int) := (hf.pv0 x hx).resolve_left (by omega)
  have hP : Pa n pv q x := ⟨hq, hx, hq2⟩
  rw [hq2, Int.toNat_natCast, hf.rkI hq] at hc
  rw [hq2, Int.toNat_natCast]
  have hH : ¬ HB edges n pv x := fun hh => hc ((headB_iff (gr edges) hf.F hP (hl.2 x hx)).mpr hh)
  obtain ⟨_, _, w, _, _, hw, hwq, _⟩ := not_headB (gr edges) hf.F hP hH
  exact ci_old hf.F.inj h hx e2 hH hP hq (by have := hf.F.lt hP; omega) (anc_parent hw hwq)

theorem bc_skip (hf : FO edges n vs rk pv pe) (h : CI n (rkF rk) (Pa n pv) (HB edges n pv) (HasP n pv) i comp c)
    (hi : i < n) (hp : ¬ get pv (get vs i) ≥ 0) :
    CI n (rkF rk) (Pa n pv) (HB edges n pv) (HasP n pv) (i + 1) comp c := by
  obtain ⟨x, hx, e1, e2, e3⟩ := hf.at hi
  rw [e1] at hp
  simp only [get_eq, Int.toNat_natCast] at hp
  exact ci_skip hf.F.inj h hx e2 (by rintro ⟨p, hp2⟩; have := hp2.2.2; omega)

/-- The components `k` of the first `j` edges: the loops get the numbers from `c0` on. -/
def EI (edges : Array (Int × Int)) (rk : Array Int) (id_ : Array Int) (c0 : Int) (j : Nat) (c : Int) (k : Array Int) :
    Prop :=
  k.size = edges.size ∧ ∃ ls : List Nat, c = c0 + ls.length ∧
    (∀ x < ls.length, ls[x]! < j ∧ k[ls[x]!]! = c0 + (x : Int)) ∧
    ∀ e < j, ((∃ a, UArc edges e a a) ∧ ∃ x < ls.length, ls[x]! = e) ∨
      ∃ u, Lower (UArc edges) (rkF rk) e u ∧ k[e]! = id_[u]!

theorem ei_step (hf : FO edges n vs rk pv pe) (hE : Ends edges n) {id_ k : Array Int} {c0 c : Int} {j : Nat}
    (h : EI edges rk id_ c0 j c k) (hj : j < edges.size) :
    ((get edges j).1 = (get edges j).2 → EI edges rk id_ c0 (j + 1) (c + 1) (set k j c)) ∧
    (¬ (get edges j).1 = (get edges j).2 → EI edges rk id_ c0 (j + 1) c
      (set k j (if decide (get rk (get edges j).1 < get rk (get edges j).2) then get id_ (get edges j).2
        else get id_ (get edges j).1))) := by
  obtain ⟨h1, ls, h2, h3, h4⟩ := h
  have he : get edges (j : Int) = edges[j]! := by simp [get]
  rw [he]
  have hin := hE j hj
  obtain ⟨A, hA⟩ : ∃ A : Nat, edges[j]!.1 = A := ⟨edges[j]!.1.toNat, by omega⟩
  obtain ⟨B, hB⟩ : ∃ B : Nat, edges[j]!.2 = B := ⟨edges[j]!.2.toNat, by omega⟩
  have hAn : A < n := by omega
  have hBn : B < n := by omega
  have hU : UArc edges j A B := ⟨hj, Or.inl (Prod.ext hA hB)⟩
  rw [hA, hB]
  have hset : ∀ (x : Int) (v : Nat), (set k (j : Int) x)[v]! = if v = j then x else k[v]! := fun x v => by
    rw [getElemBang_set _ _ _ _ (by rw [h1]; simpa using hj)]; simp
  refine ⟨fun hc => ⟨by simp [h1], ls ++ [j], by simp [h2]; omega, fun x hx => ?_, fun e he => ?_⟩,
    fun hc => ⟨by simp [h1], ls, h2, fun x hx => ?_, fun e he => ?_⟩⟩
  · rw [List.length_append, List.length_singleton] at hx
    by_cases e : x = ls.length
    · subst e
      rw [show (ls ++ [j])[ls.length]! = j by simp, hset, if_pos rfl]
      exact ⟨by omega, h2⟩
    · have hg : (ls ++ [j])[x]! = ls[x]! := by
        rw [getElem!_pos _ x (by simp; omega), getElem!_pos _ x (by omega), List.getElem_append_left (by omega)]
      obtain ⟨a1, a2⟩ := h3 x (by omega)
      rw [hg, hset, if_neg (by omega)]
      exact ⟨by omega, a2⟩
  · by_cases ej : e = j
    · left
      subst ej
      have : A = B := by omega
      subst this
      exact ⟨⟨A, hU⟩, ls.length, by simp, by simp⟩
    · rcases h4 e (by omega) with ⟨a1, x, hx, a2⟩ | ⟨u, a1, a2⟩
      · refine Or.inl ⟨a1, x, by simp; omega, ?_⟩
        rw [getElem!_pos _ x (by simp; omega), List.getElem_append_left hx, ← getElem!_pos _ x hx]; exact a2
      · refine Or.inr ⟨u, a1, ?_⟩
        rw [hset, if_neg ej]; exact a2
  · obtain ⟨a1, a2⟩ := h3 x hx
    rw [hset, if_neg (by omega)]
    exact ⟨by omega, a2⟩
  · by_cases ej : e = j
    · right
      subst ej
      rw [hset, if_pos rfl]
      have gA : get rk (A : Int) = (rkF rk A : Int) := by rw [get_eq, Int.toNat_natCast, hf.rkI hAn]
      have gB : get rk (B : Int) = (rkF rk B : Int) := by rw [get_eq, Int.toNat_natCast, hf.rkI hBn]
      have hne : rkF rk A ≠ rkF rk B := fun c => hc (by rw [hf.F.inj hAn hBn c])
      by_cases hlt : rkF rk A < rkF rk B
      · refine ⟨B, ⟨A, (gr edges).symm hU, hlt⟩, ?_⟩
        rw [if_pos (decide_eq_true (by rw [gA, gB]; exact_mod_cast hlt)), get_eq, Int.toNat_natCast]
      · refine ⟨A, ⟨B, hU, by omega⟩, ?_⟩
        rw [if_neg (by rw [decide_eq_true_eq, gA, gB]; exact_mod_cast hlt), get_eq, Int.toNat_natCast]
    · rcases h4 e (by omega) with a | ⟨u, a1, a2⟩
      · exact Or.inl a
      · refine Or.inr ⟨u, a1, ?_⟩
        rw [hset, if_neg ej]; exact a2

/-- The components of the edges are right. -/
def KOk (edges : Array (Int × Int)) (c : Int) (k : Array Int) : Prop :=
  k.size = edges.size ∧ 0 ≤ c ∧ (∀ e < edges.size, 0 ≤ k[e]! ∧ k[e]! < c) ∧
    (∀ x : Nat, (x : Int) < c → ∃ e < edges.size, k[e]! = (x : Int)) ∧
    ∀ e < edges.size, ∀ f < edges.size, e ≠ f → (k[e]! = k[f]! ↔ OnCyc (UArc edges) e f)

theorem ei_done (hf : FO edges n vs rk pv pe) (hE : Ends edges n) {id_ k : Array Int} {c0 c : Int}
    (hid : CI n (rkF rk) (Pa n pv) (HB edges n pv) (HasP n pv) n id_ c0) (h : EI edges rk id_ c0 edges.size c k) :
    KOk edges c k := by
  obtain ⟨_, hs, g2, g3, g4⟩ := hid
  obtain ⟨h1, ls, h2, h3, h4⟩ := h
  have hr : ∀ v < n, rkF rk v < n := fun v hv => by have := hf.rk0 v hv; unfold rkF; omega
  -- the heads
  have hh : ∀ {e u : Nat}, Lower (UArc edges) (rkF rk) e u → ∃ h x, x < hs.length ∧ hs[x]! = h ∧
      Hd (HB edges n pv) (Pa n pv) u h ∧ id_[u]! = (x : Int) := by
    rintro e u ⟨w, hj, hlt⟩
    have hu := (uarc_lt hE hj).1
    refine g4 u hu (hr u hu) ?_
    have hw : Anc (Pa n pv) w u := by
      rcases hf.F.cmp hj with a | a
      · have := anc_le hf.F a; omega
      · exact a
    exact anc_parent hw (by rintro rfl; omega)
  have hex : ∀ e < edges.size, ((∃ a, UArc edges e a a) ∧ ∃ x < ls.length, ls[x]! = e ∧ k[e]! = c0 + (x : Int)) ∨
      ∃ u h x, Lower (UArc edges) (rkF rk) e u ∧ x < hs.length ∧ hs[x]! = h ∧
        Hd (HB edges n pv) (Pa n pv) u h ∧ k[e]! = (x : Int) := by
    intro e he
    rcases h4 e he with ⟨a1, x, hx, a2⟩ | ⟨u, a1, a2⟩
    · exact Or.inl ⟨a1, x, hx, a2, by rw [← a2]; exact (h3 x hx).2⟩
    · obtain ⟨h, x, b1, b2, b3, b4⟩ := hh a1
      exact Or.inr ⟨u, h, x, a1, b1, b2, b3, by rw [a2, b4]⟩
  refine ⟨h1, by omega, fun e he => ?_, fun x hx => ?_, fun e he f hf2 hne => ?_⟩
  · rcases hex e he with ⟨_, x, hx, _, a⟩ | ⟨_, _, x, _, hx, _, _, a⟩ <;> omega
  · by_cases hx2 : x < hs.length
    · obtain ⟨a1, a2, ⟨p, hp, hB⟩, a4⟩ := g3 x hx2
      obtain ⟨e, _, hj⟩ := hf.F.edge hp
      have hlt := hf.F.lt hp
      refine ⟨e, hj.1, ?_⟩
      rcases h4 e hj.1 with ⟨⟨a, ha⟩, _⟩ | ⟨u, ⟨w, hw, hlt2⟩, b2⟩
      · rcases (gr edges).uniq ha hj with ⟨rfl, c⟩ | ⟨rfl, c⟩ <;> rw [c] at hlt <;> omega
      · rcases (gr edges).uniq hj hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · omega
        · rw [b2, a4]
    · obtain ⟨a1, a2⟩ := h3 (x - hs.length) (by omega)
      exact ⟨_, a1, by rw [a2]; omega⟩
  · rcases hex e he with ⟨⟨a, ha⟩, x, hx, a1, a2⟩ | ⟨u, h, x, hu, hx, a1, a2, a3⟩
    · refine ⟨fun c => ?_, fun ⟨l, v, c1, c2, c3⟩ => absurd (cyc_loop (gr edges) c1 c2 ha c3).symm hne⟩
      rcases hex f hf2 with ⟨_, y, hy, b1, b2⟩ | ⟨_, _, y, _, hy, _, _, b⟩
      · have : x = y := by omega
        subst this; omega
      · omega
    · rcases hex f hf2 with ⟨⟨b, hb⟩, y, hy, b1, b2⟩ | ⟨v, g, y, hv, hy, b1, b2, b3⟩
      · exact ⟨fun c => by omega, fun ⟨l, v, c1, c2, c3⟩ => absurd (cyc_loop (gr edges) c1 c3 hb c2) hne⟩
      · rw [← same_iff (gr edges) hf.F hu hv a2 b2 hne]
        constructor
        · intro e
          have : x = y := by omega
          subst this; rw [← a1, ← b1]
        · rintro rfl
          have c1 := (g3 x hx).2.2.2
          have c2 := (g3 y hy).2.2.2
          rw [a1] at c1
          rw [b1] at c2
          rw [a3, b3, ← c1, ← c2]

/-- The lists after the first `j` edges. -/
def RI (c : Nat) (k : Array Int) (j : Nat) (res : Array (Array Int)) : Prop :=
  res.size = c ∧ ∀ x < c, res[x]! = ints ((List.range j).filter (fun e => decide (k[e]!.toNat = x)))

theorem ri_step {c : Int} {k : Array Int} (hk : KOk edges c k) {j : Nat} (hj : j < edges.size)
    {res : Array (Array Int)} (h : RI c.toNat k j res) :
    RI c.toNat k (j + 1) (set res (get k j) ((get res (get k j)).push j)) := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨_, k1, k2, _⟩ := hk
  have := k2 j hj
  have e : get k (j : Int) = k[j]! := by rw [get_eq, Int.toNat_natCast]
  rw [e]
  refine ⟨by simp [h1], fun x hx => ?_⟩
  rw [getElemBang_set _ _ _ _ (by rw [h1]; omega), List.range_succ, List.filter_append]
  by_cases ex : x = k[j]!.toNat
  · rw [if_pos ex, get_eq, h2 _ (by omega), ← ex]
    have : List.filter (fun e => decide (k[e]!.toNat = x)) [j] = [j] := by simp [ex]
    rw [this]
    simp [ints]
  · rw [if_neg ex, h2 x hx]
    have : List.filter (fun e => decide (k[e]!.toNat = x)) [j] = [] := by simp; exact fun c => ex c.symm
    rw [this, List.append_nil]

end Steps

theorem two_edge_components_spec (n : Nat) (edges : Array (Int × Int)) (hn : n < 2 ^ 30) (hm : edges.size < 2 ^ 30)
    (hE : Ends edges n) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.two_edge_components n edges
    ⦃⇓ r c => ⌜TeAns edges n r ∧ c ≤ t0 + 16 * n + 18 * edges.size + 3⌝⦄ := by
  have hd := fun vs rk pv pe h1 h2 h3 h4 => dfs_forest_spec n edges hn hm hE vs rk pv pe h1 h2 h3 h4
  have hl := fun vs rk pv pe hf => low_ranks_spec n edges hE vs rk pv pe hf
  have hR := replicate_neg n
  have len3 : (range 0 (n : Int)).length = n := by simp [range_length]
  mvcgen [cp.two_edge_components, hd, hl]
  case inv1 =>
    rename_i s0 h0 nn vs0 rk0 pv0 pe0 r vs rk pv pe s1 hf low s2 hlo comp0
    exact ⇓⟨xs, q⟩ c => ⌜CI n (rkF rk) (Pa n pv) (HE edges n pv pe) (fun _ => True) xs.prefix.length q.1 q.2 ∧
      c ≤ t0 + 14 * n + 18 * edges.size + 3 + xs.prefix.length⌝
  case vc5.hf =>
    rename_i h
    exact h.1
  case vc6.step.isTrue =>
    rename_i s0 h0 nn vs0 rk0 pv0 pe0 r vs rk pv pe s1 hf low s2 hlo comp0 pref cur suff hr b comp c s3 hI v hc comp1 c1
    obtain ⟨hI, hc2⟩ := hI
    dsimp only at hI hc2
    obtain ⟨hcur, hlt⟩ := range_at hr
    have hlt : pref.length < n := by simpa [nn] using hlt
    subst hcur
    simp only [List.length_append, List.length_singleton]
    exact ⟨te_new hf.1 hlo.1 hI hlt (of_decide_eq_true hc), by omega⟩
  case vc7.step.isFalse =>
    rename_i s0 h0 nn vs0 rk0 pv0 pe0 r vs rk pv pe s1 hf low s2 hlo comp0 pref cur suff hr b comp c s3 hI v hc comp1
    obtain ⟨hI, hc2⟩ := hI
    dsimp only at hI hc2
    obtain ⟨hcur, hlt⟩ := range_at hr
    have hlt : pref.length < n := by simpa [nn] using hlt
    subst hcur
    simp only [List.length_append, List.length_singleton]
    exact ⟨te_old hf.1 hlo.1 hI hlt (fun h => hc (decide_eq_true h)), by omega⟩
  case vc8.post.success.post.success.pre =>
    rename_i s0 h0 nn vs0 rk0 pv0 pe0 r vs rk pv pe s1 hf low s2 hlo comp0
    refine ⟨ci_init, ?_⟩
    have h1 := hf.2
    have h2 := hlo.2
    simp only [nn, Int.toNat_natCast, List.length_nil] at h1 h2 ⊢
    omega
  case vc9.post.success.post.success.post.success =>
    rename_i s0 h0 nn vs0 rk0 pv0 pe0 r vs rk pv pe s1 hf low s2 hlo comp0 r3 comp s3 hI
    obtain ⟨hI, hc⟩ := hI
    simp only [nn, len3] at hI hc
    have := hI.1
    exact ⟨te_done hf.1 hI, by simp only [comp]; omega⟩
  all_goals simp

/-- The result of `biconnected_components`: the edge `e` is in the list `K e`. -/
def BccAns (edges : Array (Int × Int)) (r : Array (Array Int)) : Prop :=
  ∃ K : Nat → Nat, (∀ e < edges.size, K e < r.size) ∧
    (∀ x < r.size, (∃ e < edges.size, K e = x) ∧
      r[x]! = ints ((List.range edges.size).filter (fun e => decide (K e = x)))) ∧
    ∀ e < edges.size, ∀ f < edges.size, e ≠ f → (K e = K f ↔ OnCyc (UArc edges) e f)

theorem kok_le {edges : Array (Int × Int)} {c : Int} {k : Array Int} (h : KOk edges c k) : c.toNat ≤ edges.size := by
  have := List.Nodup.length_le_of_subset (l₁ := List.range c.toNat)
    (l₂ := (List.range edges.size).map (fun e => k[e]!.toNat)) List.nodup_range (fun x hx => by
      have hx := List.mem_range.mp hx
      obtain ⟨e, he, h2⟩ := h.2.2.2.1 x (by omega)
      exact List.mem_map.mpr ⟨e, List.mem_range.mpr he, by rw [h2]; simp⟩)
  simpa using this

theorem ri_done {edges : Array (Int × Int)} {c : Int} {k : Array Int} (h : KOk edges c k) {res : Array (Array Int)}
    (hr : RI c.toNat k edges.size res) : BccAns edges res := by
  obtain ⟨_, h1, h2, h3, h4⟩ := h
  refine ⟨fun e => k[e]!.toNat, fun e he => ?_, fun x hx => ⟨?_, hr.2 x (by have := hr.1; omega)⟩,
    fun e he f hf hne => ?_⟩
  · have := h2 e he; have := hr.1; simp only; omega
  · obtain ⟨e, he, h5⟩ := h3 x (by have := hr.1; omega)
    exact ⟨e, he, by simp only [h5]; simp⟩
  · rw [← h4 e he f hf hne]
    have := h2 e he
    have := h2 f hf
    simp only
    omega

theorem biconnected_components_spec (n : Nat) (edges : Array (Int × Int)) (hn : n < 2 ^ 30) (hm : edges.size < 2 ^ 30)
    (hE : Ends edges n) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.biconnected_components n edges
    ⦃⇓ r c => ⌜BccAns edges r ∧ c ≤ t0 + 15 * n + 24 * edges.size + 3⌝⦄ := by
  have hd := fun vs rk pv pe h1 h2 h3 h4 => dfs_forest_spec n edges hn hm hE vs rk pv pe h1 h2 h3 h4
  have hl := fun vs rk pv pe hf => low_ranks_spec n edges hE vs rk pv pe hf
  have hR := replicate_neg n
  have len1 : (range 0 (size edges)).length = edges.size := by simp [range_length, size]
  have len3 : (range 0 (n : Int)).length = n := by simp [range_length]
  mvcgen [cp.biconnected_components, hd, hl]
  case inv1 =>
    rename_i s0 h0 nn vs0 rk0 pv0 pe0 r vs rk pv pe s1 hf low s2 hlo id0
    exact ⇓⟨xs, q⟩ c => ⌜CI n (rkF rk) (Pa n pv) (HB edges n pv) (HasP n pv) xs.prefix.length q.1 q.2 ∧
      c ≤ t0 + 14 * n + 18 * edges.size + 3 + xs.prefix.length⌝
  case inv2 =>
    rename_i s0 h0 nn vs0 rk0 pv0 pe0 r vs rk pv pe s1 hf low s2 hlo id0 r3 id_ c m s3 hI k0
    exact ⇓⟨xs, q⟩ c2 => ⌜EI edges rk id_ c xs.prefix.length q.1 q.2 ∧
      c2 ≤ t0 + 15 * n + 19 * edges.size + 3 + xs.prefix.length⌝
  case inv3 =>
    rename_i s0 h0 nn vs0 rk0 pv0 pe0 r vs rk pv pe s1 hf low s2 hlo id0 r3 id_ c m s3 hI k0 r4 c4 k s4 hJ res0
    exact ⇓⟨xs, q⟩ c2 => ⌜RI c4.toNat k xs.prefix.length q ∧
      c2 ≤ t0 + 15 * n + 20 * edges.size + 3 + c4.toNat + 2 * xs.prefix.length⌝
  case vc5.hf =>
    rename_i h
    exact h.1
  case vc6.step.isTrue.isTrue =>
    rename_i s0 h0 nn vs0 rk0 pv0 pe0 r vs rk pv pe s1 hf low s2 hlo id0 pref cur suff hr b id_ c s3 hI v p hp hc id1 c1
    obtain ⟨hI, hc2⟩ := hI
    dsimp only at hI hc2
    obtain ⟨hcur, hlt⟩ := range_at hr
    have hlt : pref.length < n := by simpa [nn] using hlt
    subst hcur
    simp only [List.length_append, List.length_singleton]
    exact ⟨bc_new hf.1 hlo.1 hI hlt (of_decide_eq_true hp) (of_decide_eq_true hc), by omega⟩
  case vc7.step.isTrue.isFalse =>
    rename_i s0 h0 nn vs0 rk0 pv0 pe0 r vs rk pv pe s1 hf low s2 hlo id0 pref cur suff hr b id_ c s3 hI v p hp hc id1
    obtain ⟨hI, hc2⟩ := hI
    dsimp only at hI hc2
    obtain ⟨hcur, hlt⟩ := range_at hr
    have hlt : pref.length < n := by simpa [nn] using hlt
    subst hcur
    simp only [List.length_append, List.length_singleton]
    exact ⟨bc_old hf.1 hlo.1 hI hlt (of_decide_eq_true hp) (fun h => hc (decide_eq_true h)), by omega⟩
  case vc8.step.isFalse =>
    rename_i s0 h0 nn vs0 rk0 pv0 pe0 r vs rk pv pe s1 hf low s2 hlo id0 pref cur suff hr b id_ c s3 hI v p hp
    obtain ⟨hI, hc2⟩ := hI
    dsimp only at hI hc2
    obtain ⟨hcur, hlt⟩ := range_at hr
    have hlt : pref.length < n := by simpa [nn] using hlt
    subst hcur
    simp only [List.length_append, List.length_singleton]
    exact ⟨bc_skip hf.1 hI hlt (fun h => hp (decide_eq_true h)), by omega⟩
  case vc9.post.success.post.success.pre =>
    rename_i s0 h0 nn vs0 rk0 pv0 pe0 r vs rk pv pe s1 hf low s2 hlo id0
    refine ⟨ci_init, ?_⟩
    have h1 := hf.2
    have h2 := hlo.2
    simp only [nn, Int.toNat_natCast, List.length_nil] at h1 h2 ⊢
    omega
  case vc10.step.isTrue =>
    rename_i s0 h0 nn vs0 rk0 pv0 pe0 r vs rk pv pe s1 hf low s2 hlo id0 r3 id_ c m s3 hI k0 pref cur suff hr b' c4 k s4 hJ a b hab k1 c5
    obtain ⟨hJ, hc2⟩ := hJ
    dsimp only at hJ hc2
    obtain ⟨hcur, hlt⟩ := range_at hr
    have hlt : pref.length < edges.size := by simpa [m, size] using hlt
    subst hcur
    simp only [List.length_append, List.length_singleton]
    exact ⟨(ei_step hf.1 hE hJ hlt).1 (of_decide_eq_true hab), by omega⟩
  case vc11.step.isFalse =>
    rename_i s0 h0 nn vs0 rk0 pv0 pe0 r vs rk pv pe s1 hf low s2 hlo id0 r3 id_ c m s3 hI k0 pref cur suff hr b' c4 k s4 hJ a b hab k1
    obtain ⟨hJ, hc2⟩ := hJ
    dsimp only at hJ hc2
    obtain ⟨hcur, hlt⟩ := range_at hr
    have hlt : pref.length < edges.size := by simpa [m, size] using hlt
    subst hcur
    simp only [List.length_append, List.length_singleton]
    exact ⟨(ei_step hf.1 hE hJ hlt).2 (fun h => hab (decide_eq_true h)), by omega⟩
  case vc12.post.success.post.success.post.success.pre =>
    rename_i s0 h0 nn vs0 rk0 pv0 pe0 r vs rk pv pe s1 hf low s2 hlo id0 r3 id_ c m s3 hI k0
    obtain ⟨-, hc⟩ := hI
    simp only [nn, len3] at hc
    refine ⟨⟨by simp [k0, m, size, replicate], [], by simp, by simp, fun e he => by simp at he⟩, ?_⟩
    simp only [m, size, Int.toNat_natCast, List.length_nil]
    omega
  case vc13.step =>
    rename_i s0 h0 nn vs0 rk0 pv0 pe0 r vs rk pv pe s1 hf low s2 hlo id0 r3 id_ c m s3 hI k0 r4 c4 k s4 hJ res0 pref cur suff hr b' s5 hK res1
    obtain ⟨hI, -⟩ := hI
    simp only [nn, len3] at hI
    obtain ⟨hJ, -⟩ := hJ
    simp only [m, len1] at hJ
    obtain ⟨hK, hc2⟩ := hK
    dsimp only at hK hc2
    obtain ⟨hcur, hlt⟩ := range_at hr
    have hlt : pref.length < edges.size := by simpa [m, size] using hlt
    subst hcur
    simp only [List.length_append, List.length_singleton]
    exact ⟨ri_step (ei_done hf.1 hE hI hJ) hlt hK, by omega⟩
  case vc14.post.success.post.success.post.success.post.success.pre =>
    rename_i s0 h0 nn vs0 rk0 pv0 pe0 r vs rk pv pe s1 hf low s2 hlo id0 r3 id_ c m s3 hI k0 r4 c4 k s4 hJ res0
    obtain ⟨-, hc⟩ := hJ
    simp only [m, len1] at hc
    refine ⟨⟨by simp [res0, replicate], fun x hx => ?_⟩, by simp only [List.length_nil]; omega⟩
    simp only [res0, replicate, List.length_nil, List.range_zero, List.filter_nil]
    rw [getElem!_pos _ x (by simpa using hx), Array.getElem_replicate]; rfl
  case vc15.post.success.post.success.post.success.post.success.post.success =>
    rename_i s0 h0 nn vs0 rk0 pv0 pe0 r vs rk pv pe s1 hf low s2 hlo id0 r3 id_ c m s3 hI k0 r4 c4 k s4 hJ res0 r5 s5 hK
    obtain ⟨hI, -⟩ := hI
    simp only [nn, len3] at hI
    obtain ⟨hJ, -⟩ := hJ
    simp only [m, len1] at hJ
    obtain ⟨hK, hc2⟩ := hK
    simp only [m, len1] at hK hc2
    have hk := ei_done hf.1 hE hI hJ
    have h1 := kok_le hk
    have h2 := hK.1
    have h1 : c4.toNat ≤ edges.size := h1
    have h2 : r5.size = c4.toNat := h2
    exact ⟨ri_done hk hK, by omega⟩
  all_goals simp [hR]

end Proofs.Cpp.BiconnectedComponents
