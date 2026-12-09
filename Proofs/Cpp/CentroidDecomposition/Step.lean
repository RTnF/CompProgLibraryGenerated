import Proofs.Cpp.CentroidDecomposition.Find

open Std.Do Proofs.Cpp Proofs.Cpp.Gen Proofs.HldMath Proofs.CentroidMath

namespace Proofs.Cpp.CentroidDecomposition

variable {n : Nat} {p d : Nat → Nat}

theorem al_set {removed : Array Int} (hrs : removed.size = n) {c : Nat} (hc : c < n) (x : Nat) :
    Al (set removed c 1) x ↔ rm (Al removed) c x := by
  unfold Al rm
  rw [getElemBang_set _ _ _ _ (by simp; omega)]
  by_cases h : x = c
  · subst h; simp
  · simp [h]

/-- The tops pushed after removing the centroid `c` of the component of `t`: the alive neighbours of `c`, the parent
replaced by `t`. -/
def newTops (head target removed : Array Int) (t c bpc : Int) : List Int :=
  ((range head[c.toNat]! head[(c + 1).toNat]!).filter
    (fun e => decide ((set removed c 1)[target[e.toNat]!.toNat]! = 0))).map
    (fun e => if target[e.toNat]! = bpc then t else target[e.toNat]!)

theorem mem_newTops (T : Rooted n 0 p d) {head target removed : Array Int} (A : Adj n p head target)
    (hrs : removed.size = n) {t c : Nat} (htop : Top p removed t) (hcK : InK p n (Al removed) t c) (v : Int) :
    v ∈ newTops head target removed t c (if c = t then -1 else (p c : Int)) ↔
      (∃ w ∈ akids p n (Al removed) c, v = w) ∨ (c ≠ t ∧ v = t) := by
  have hcn : c < n := hcK.1
  have hh0 := A.h0 c (by omega)
  unfold newTops
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq, Int.toNat_natCast]
  constructor
  · rintro ⟨e, ⟨hem, hal⟩, rfl⟩
    obtain ⟨he1, he2⟩ := mem_range'.mp hem
    rw [show ((c : Int) + 1).toNat = c + 1 by omega] at he2
    obtain ⟨hw0, hwn, hwch⟩ := A.nb c hcn e.toNat (by omega) (by omega)
    have hal' := (al_set hrs hcn _).mp hal
    rcases hwch with hch | ⟨hc0, hpc⟩
    · left
      refine ⟨target[e.toNat]!.toNat, mem_akids.mpr ⟨hwn, hch, hal'.1⟩, ?_⟩
      have hne : target[e.toNat]! ≠ (if c = t then -1 else (p c : Int)) := by
        split
        · omega
        · intro h; exact child_ne_par T hcn hwn hch (by omega)
      rw [if_neg hne]; omega
    · right
      have hct : c ≠ t := by
        intro h; subst h
        rcases htop with h0 | hnal
        · exact hc0 h0
        · exact hnal (by rw [← hpc]; exact hal'.1)
      refine ⟨hct, ?_⟩
      rw [if_pos (by simp only [hct, if_false]; omega)]
  · rintro (⟨w, hw, rfl⟩ | ⟨hct, rfl⟩)
    · obtain ⟨hwn, hch, hwal⟩ := mem_akids.mp hw
      obtain ⟨e, he1, he2, he3⟩ := A.kid c hcn w hwn hch
      have hwc : w ≠ c := by
        intro h; have := child_depth T hch hwn; rw [h] at this; omega
      refine ⟨e, ⟨mem_range'.mpr ⟨he1, by rw [show ((c : Int) + 1).toNat = c + 1 by omega]; exact he2⟩, ?_⟩, ?_⟩
      · simp only [Int.toNat_natCast] at *
        simp only [he3, Int.toNat_natCast]; exact (al_set hrs hcn w).mpr ⟨hwal, hwc⟩
      · have hne : (w : Int) ≠ (if c = t then -1 else (p c : Int)) := by
          split
          · omega
          · intro h; exact child_ne_par T hcn hwn hch (by omega)
        simp only [Int.toNat_natCast] at *
        simp only [he3, if_neg hne]
    · have hpK := inK_parent T hcK hct
      have hc0 : c ≠ 0 := by
        intro h0
        have := (desc_depth T hcK.1 hcK.2.1).1
        rw [h0, T.d_root] at this
        have e := (desc_depth T hcK.1 hcK.2.1).2
        rw [h0, T.d_root, show (0 : Nat) - d t = 0 by omega] at e
        exact hct (by rw [h0]; simpa [anc] using e)
      obtain ⟨e, he1, he2, he3⟩ := A.up c hcn hc0
      have hpc : p c ≠ c := by
        intro h; have := T.d_succ c hcn hc0; rw [h] at this; omega
      refine ⟨e, ⟨mem_range'.mpr ⟨he1, by rw [show ((c : Int) + 1).toNat = c + 1 by omega]; exact he2⟩, ?_⟩, ?_⟩
      · simp only [Int.toNat_natCast] at *
        simp only [he3, Int.toNat_natCast]; exact (al_set hrs hcn _).mpr ⟨inK_al hpK, hpc⟩
      · simp only [Int.toNat_natCast] at *
        simp only [he3, if_neg hct, if_true]

theorem newTops_nodup (T : Rooted n 0 p d) {head target removed : Array Int} (A : Adj n p head target)
    (hrs : removed.size = n) {t c : Nat} (hcK : InK p n (Al removed) t c) :
    (newTops head target removed t c (if c = t then -1 else (p c : Int))).Nodup := by
  have hcn : c < n := hcK.1
  have hh0 := A.h0 c (by omega)
  unfold newTops
  simp only [Int.toNat_natCast]
  apply List.Nodup.map_on _ ((range_nodup' _ _).filter _)
  intro e1 he1 e2 he2 heq
  simp only [List.mem_filter, decide_eq_true_eq] at he1 he2
  obtain ⟨h11, h12⟩ := mem_range'.mp he1.1
  obtain ⟨h21, h22⟩ := mem_range'.mp he2.1
  rw [show ((c : Int) + 1).toNat = c + 1 by omega] at h12 h22
  obtain ⟨hw10, hw1n, hw1ch⟩ := A.nb c hcn e1.toNat (by omega) (by omega)
  obtain ⟨hw20, hw2n, hw2ch⟩ := A.nb c hcn e2.toNat (by omega) (by omega)
  -- a child of `c` differs from the top `t`
  have hchild_ne_t : ∀ w, Child 0 p c w → w < n → w ≠ t := by
    intro w hw hwn h
    have := child_depth T hw hwn
    have := (desc_depth T hcn hcK.2.1).1
    rw [h] at *; omega
  have key : target[e1.toNat]! = target[e2.toNat]! := by
    by_cases b1 : target[e1.toNat]! = (if c = t then -1 else (p c : Int)) <;>
      by_cases b2 : target[e2.toNat]! = (if c = t then -1 else (p c : Int)) <;>
      simp only [b1, b2, if_true, if_false] at heq
    · rw [b1, b2]
    · exfalso
      rcases hw2ch with hch | ⟨hc0, hpc⟩
      · exact hchild_ne_t _ hch hw2n (by omega)
      · by_cases hct : c = t
        · subst hct
          have := T.d_succ c hcn hc0
          have e : p c = c := by omega
          rw [e] at this; omega
        · exact b2 (by rw [if_neg hct]; omega)
    · exfalso
      rcases hw1ch with hch | ⟨hc0, hpc⟩
      · exact hchild_ne_t _ hch hw1n (by omega)
      · by_cases hct : c = t
        · subst hct
          have := T.d_succ c hcn hc0
          have e : p c = c := by omega
          rw [e] at this; omega
        · exact b1 (by rw [if_neg hct]; omega)
    · exact heq
  have := A.nodup c hcn e1.toNat e2.toNat (by omega) (by omega) (by omega) (by omega) key
  omega

theorem newTops_length (head target removed : Array Int) (t c bpc : Int) :
    (newTops head target removed t c bpc).length ≤ (range head[c.toNat]! head[(c + 1).toNat]!).length := by
  unfold newTops; rw [List.length_map]; exact List.length_filter_le _ _

/-- One step up: the recorded parent of a vertex, `-1` and other values stay. -/
def upF (n : Nat) (up : Nat → Int) (v : Int) : Int := if 0 ≤ v ∧ v < n then up v.toNat else v

open Classical in
/-- The size of the recorded component of `c`. -/
noncomputable def compSz (n : Nat) (comp : Nat → Nat → Prop) (c : Nat) : Nat :=
  (List.range n).countP (fun x => decide (comp c x))

/-- The main loop: the stack entries `(st[j], sp[j], sd[j])` (top, parent centroid, depth) partition the alive
vertices into components; every removed vertex `c` has its component `comp c`, the vertices whose chain of recorded
parents `up` reaches `c`. -/
structure MInv (n : Nat) (p : Nat → Nat) (par dep removed st sp sd : Array Int) (comp : Nat → Nat → Prop)
    (up : Nat → Int) (lev : Nat → Nat) : Prop where
  szpar : par.size = n
  szdep : dep.size = n
  szrem : removed.size = n
  szsp : sp.size = st.size
  szsd : sd.size = st.size
  rv : ∀ x < n, removed[x]! = 0 ∨ removed[x]! = 1
  ent : ∀ j < st.size, 0 ≤ st[j]! ∧ st[j]!.toNat < n ∧ Al removed st[j]!.toNat ∧ Top p removed st[j]!.toNat
  cover : ∀ x < n, Al removed x → ∃ j < st.size, InK p n (Al removed) st[j]!.toNat x
  uniq : ∀ j1 < st.size, ∀ j2 < st.size, ∀ x, InK p n (Al removed) st[j1]!.toNat x →
    InK p n (Al removed) st[j2]!.toNat x → j1 = j2
  entp : ∀ j < st.size, (sp[j]! = -1 ∧ sd[j]! = 0 ∧ st.size = 1 ∧ ∀ x < n, Al removed x) ∨
    (0 ≤ sp[j]! ∧ sp[j]!.toNat < n ∧ ¬ Al removed sp[j]!.toNat ∧ sd[j]! = dep[sp[j]!.toNat]! + 1 ∧
      2 * csz p n (Al removed) st[j]!.toNat ≤ compSz n comp sp[j]!.toNat ∧
      ∀ x, InK p n (Al removed) st[j]!.toNat x → comp sp[j]!.toNat x)
  lvl : ∀ j < st.size, 0 ≤ sd[j]! ∧ 2 ^ sd[j]!.toNat * csz p n (Al removed) st[j]!.toNat ≤ n
  levx : ∀ j < st.size, ∀ x, InK p n (Al removed) st[j]!.toNat x → lev x = sd[j]!.toNat
  upr : ∀ x < n, ¬ Al removed x → up x = par[x]!
  upa : ∀ j < st.size, ∀ x, InK p n (Al removed) st[j]!.toNat x → up x = sp[j]!
  upv : ∀ x < n, up x = -1 ∨ (0 ≤ up x ∧ (up x).toNat < n ∧ ¬ Al removed (up x).toNat)
  rem : ∀ c < n, ¬ Al removed c → comp c c ∧
    (∃ tp, comp c tp ∧ ∀ x, comp c x → x < n ∧ Desc p tp x ∧ (x ≠ tp → comp c (p x))) ∧
    0 ≤ dep[c]! ∧ 2 ^ dep[c]!.toNat * compSz n comp c ≤ n ∧
    ((par[c]! = -1 ∧ dep[c]! = 0) ∨ (0 ≤ par[c]! ∧ par[c]!.toNat < n ∧ ¬ Al removed par[c]!.toNat ∧
      dep[c]! = dep[par[c]!.toNat]! + 1 ∧ 2 * compSz n comp c ≤ compSz n comp par[c]!.toNat))
  root1 : ∀ c1 < n, ∀ c2 < n, ¬ Al removed c1 → ¬ Al removed c2 → par[c1]! = -1 → par[c2]! = -1 → c1 = c2
  hasroot : (∀ x < n, Al removed x) ∨ ∃ r < n, ¬ Al removed r ∧ par[r]! = -1
  chain : ∀ c < n, ¬ Al removed c → ∀ x < n, (comp c x ↔ ∃ k, (upF n up)^[k] (x : Int) = c)
  edge : ∀ x < n, x ≠ 0 → (¬ Al removed x ∨ ¬ Al removed (p x)) →
    (¬ Al removed x ∧ comp x (p x)) ∨ (¬ Al removed (p x) ∧ comp (p x) x)

open Classical in
/-- The potential paying for the rest of the loop: every alive vertex of level `l` still pays `(L + 1 - l)` times
`3 + deg` for the BFS of the components it will be in, and `2 + 4 deg` for its own removal. -/
noncomputable def pot (n L : Nat) (head removed : Array Int) (lev : Nat → Nat) : Nat :=
  ((List.range n).map (fun x => if Al removed x then (L + 1 - lev x) * (3 + deg head x) + (2 + 4 * deg head x)
    else 0)).sum

section Step

variable {head target par dep removed st sp sd : Array Int} {comp : Nat → Nat → Prop} {up : Nat → Int}
  {lev : Nat → Nat} {t c : Nat}

/-- The old entries below the popped one do not contain `c`. -/
theorem old_not_c (I : MInv n p par dep removed st sp sd comp up lev) (hS : 0 < st.size)
    (htj : st[st.size - 1]! = t) (hcK : InK p n (Al removed) t c) :
    ∀ j < st.size - 1, ¬ InK p n (Al removed) st[j]!.toNat c := by
  intro j hj h
  have := I.uniq j (by omega) (st.size - 1) (by omega) c h (by rw [htj]; simpa using hcK)
  omega

theorem old_same (T : Rooted n 0 p d) (I : MInv n p par dep removed st sp sd comp up lev) (hS : 0 < st.size)
    (htj : st[st.size - 1]! = t) (hcK : InK p n (Al removed) t c) :
    ∀ j < st.size - 1, ∀ x, InK p n (rm (Al removed) c) st[j]!.toNat x ↔ InK p n (Al removed) st[j]!.toNat x :=
  fun j hj x => inK_rm_other T (old_not_c I hS htj hcK j hj) hcK.1

open Classical in
theorem old_csz (T : Rooted n 0 p d) (I : MInv n p par dep removed st sp sd comp up lev) (hS : 0 < st.size)
    (htj : st[st.size - 1]! = t) (hcK : InK p n (Al removed) t c) :
    ∀ j < st.size - 1, csz p n (rm (Al removed) c) st[j]!.toNat = csz p n (Al removed) st[j]!.toNat := by
  intro j hj
  unfold csz; apply List.countP_congr; intro x _; simp [old_same T I hS htj hcK j hj x]

/-- The new tops: an alive child of `c`, or `t` when `c ≠ t`. -/
theorem new_top (T : Rooted n 0 p d) (A : Adj n p head target) (hrs : removed.size = n) (htop : Top p removed t)
    (hcK : InK p n (Al removed) t c) (i : Nat)
    (hi : i < (newTops head target removed t c (if c = t then -1 else (p c : Int))).length) :
    (∃ w ∈ akids p n (Al removed) c, (newTops head target removed t c (if c = t then -1 else (p c : Int)))[i]! = w) ∨
    (c ≠ t ∧ (newTops head target removed t c (if c = t then -1 else (p c : Int)))[i]! = t) := by
  apply (mem_newTops T A hrs htop hcK _).mp
  rw [getElem!_pos (newTops head target removed t c (if c = t then -1 else (p c : Int))) i hi]
  exact List.getElem_mem hi

theorem new_top_nn (T : Rooted n 0 p d) (A : Adj n p head target) (hrs : removed.size = n) (htop : Top p removed t)
    (hcK : InK p n (Al removed) t c) (i : Nat)
    (hi : i < (newTops head target removed t c (if c = t then -1 else (p c : Int))).length) :
    0 ≤ (newTops head target removed t c (if c = t then -1 else (p c : Int)))[i]! := by
  rcases new_top T A hrs htop hcK i hi with ⟨w, -, e⟩ | ⟨-, e⟩ <;> rw [e] <;> omega

/-- The component of a new top is inside the popped component, without `c`. -/
theorem new_sub (T : Rooted n 0 p d) (A : Adj n p head target) (hrs : removed.size = n) (htop : Top p removed t)
    (hcK : InK p n (Al removed) t c) (i : Nat)
    (hi : i < (newTops head target removed t c (if c = t then -1 else (p c : Int))).length) (x : Nat)
    (hx : InK p n (rm (Al removed) c)
      (newTops head target removed t c (if c = t then -1 else (p c : Int)))[i]!.toNat x) :
    InK p n (Al removed) t x ∧ x ≠ c := by
  refine ⟨?_, (inK_al hx).2⟩
  rcases new_top T A hrs htop hcK i hi with ⟨w, hw, e⟩ | ⟨hct, e⟩ <;> rw [e] at hx <;> simp only [Int.toNat_natCast] at hx
  · exact inK_child_sub T hcK hw ((inK_rm_child T (mem_akids.mp hw).2.1 (mem_akids.mp hw).1).mp hx)
  · exact inK_mono (fun y hy => hy.1) hx

open Classical in
/-- Halving: every new component has at most half the vertices of the popped one. -/
theorem new_half (T : Rooted n 0 p d) (A : Adj n p head target) (hrs : removed.size = n) (htop : Top p removed t)
    (hcK : InK p n (Al removed) t c) (hc2 : csz p n (Al removed) t ≤ 2 * csz p n (Al removed) c)
    (hmin : ∀ x, InK p n (Al removed) t x → csz p n (Al removed) t ≤ 2 * csz p n (Al removed) x →
      csz p n (Al removed) c ≤ csz p n (Al removed) x) (i : Nat)
    (hi : i < (newTops head target removed t c (if c = t then -1 else (p c : Int))).length) :
    2 * csz p n (rm (Al removed) c) (newTops head target removed t c (if c = t then -1 else (p c : Int)))[i]!.toNat ≤
      csz p n (Al removed) t := by
  rcases new_top T A hrs htop hcK i hi with ⟨w, hw, e⟩ | ⟨hct, e⟩ <;> rw [e] <;> simp only [Int.toNat_natCast]
  · obtain ⟨hwn, hch, hwal⟩ := mem_akids.mp hw
    rw [csz_rm_child T hch hwn]
    have hlt := csz_kid_lt T hcK.1 (inK_al hcK) hw
    have hwK : InK p n (Al removed) t w := inK_child T hcK hch hwn hwal
    by_contra h
    have := hmin w hwK (by omega)
    omega
  · have := csz_rm_top T hcK
    omega

/-- Orbits under `upF` started in the stable set (outside `[0, n)` or removed) agree for `up` and `up'` when `up'`
only differs on alive vertices. -/
theorem orbit_stable {up up' : Nat → Int} {al : Nat → Prop}
    (hupv : ∀ x < n, up x = -1 ∨ (0 ≤ up x ∧ (up x).toNat < n ∧ ¬ al (up x).toNat))
    (hagree : ∀ x < n, ¬ al x → up' x = up x) :
    ∀ k (v : Int), (v < 0 ∨ n ≤ v ∨ (0 ≤ v ∧ v < n ∧ ¬ al v.toNat)) →
      (upF n up')^[k] v = (upF n up)^[k] v ∧
      ((upF n up)^[k] v < 0 ∨ n ≤ (upF n up)^[k] v ∨ (0 ≤ (upF n up)^[k] v ∧ (upF n up)^[k] v < n ∧
        ¬ al ((upF n up)^[k] v).toNat)) := by
  intro k
  induction k with
  | zero => intro v hv; exact ⟨rfl, hv⟩
  | succ k ih =>
    intro v hv
    have hstep : upF n up' v = upF n up v ∧ (upF n up v < 0 ∨ n ≤ upF n up v ∨
        (0 ≤ upF n up v ∧ upF n up v < n ∧ ¬ al (upF n up v).toNat)) := by
      unfold upF
      by_cases hr : 0 ≤ v ∧ v < n
      · rw [if_pos hr, if_pos hr]
        have hnal : ¬ al v.toNat := by
          rcases hv with h | h | ⟨-, -, h⟩
          · omega
          · omega
          · exact h
        refine ⟨hagree v.toNat (by omega) hnal, ?_⟩
        rcases hupv v.toNat (by omega) with h | h
        · left; omega
        · right; right; exact ⟨h.1, by omega, h.2.2⟩
      · rw [if_neg hr, if_neg hr]; exact ⟨rfl, hv⟩
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hstep.1]
    exact ih _ hstep.2

theorem iter_ne_of_stable {up : Nat → Int} {al : Nat → Prop}
    (hupv : ∀ x < n, up x = -1 ∨ (0 ≤ up x ∧ (up x).toNat < n ∧ ¬ al (up x).toNat)) {c : Nat} (hc : al c) (hcn : c < n)
    (k : Nat) (v : Int) (hv : v < 0 ∨ n ≤ v ∨ (0 ≤ v ∧ v < n ∧ ¬ al v.toNat)) : (upF n up)^[k] v ≠ c := by
  have := (orbit_stable (up' := up) hupv (fun _ _ _ => rfl) k v hv).2
  intro e; rw [e] at this
  rcases this with h | h | ⟨-, -, h⟩
  · omega
  · omega
  · exact h (by simpa using hc)

/-- One iteration of the main loop: the popped entry `(t, pc, dd)`, its centroid `c`, and the new arrays. -/
structure StepH (n : Nat) (p : Nat → Nat) (head target par dep removed st sp sd : Array Int) (comp : Nat → Nat → Prop)
    (up : Nat → Int) (lev : Nat → Nat) (t c : Nat) (pc dd : Int) (par' dep' removed' st' sp' sd' : Array Int) :
    Prop where
  I : MInv n p par dep removed st sp sd comp up lev
  hS : 0 < st.size
  htj : st[st.size - 1]! = t
  hpj : sp[st.size - 1]! = pc
  hdj : sd[st.size - 1]! = dd
  hcK : InK p n (Al removed) t c
  hc2 : csz p n (Al removed) t ≤ 2 * csz p n (Al removed) c
  hmin : ∀ x, InK p n (Al removed) t x → csz p n (Al removed) t ≤ 2 * csz p n (Al removed) x →
    csz p n (Al removed) c ≤ csz p n (Al removed) x
  hpar : par' = set par c pc
  hdep : dep' = set dep c dd
  hrem : removed' = set removed c 1
  hst : st'.size = st.size - 1 + (newTops head target removed t c (if c = t then -1 else (p c : Int))).length
  hst1 : ∀ j < st.size - 1, st'[j]! = st[j]!
  hst2 : ∀ i < (newTops head target removed t c (if c = t then -1 else (p c : Int))).length,
    st'[st.size - 1 + i]! = (newTops head target removed t c (if c = t then -1 else (p c : Int)))[i]!
  hsp : sp'.size = st'.size
  hsp1 : ∀ j < st.size - 1, sp'[j]! = sp[j]!
  hsp2 : ∀ j < st'.size, st.size - 1 ≤ j → sp'[j]! = c
  hsd : sd'.size = st'.size
  hsd1 : ∀ j < st.size - 1, sd'[j]! = sd[j]!
  hsd2 : ∀ j < st'.size, st.size - 1 ≤ j → sd'[j]! = dd + 1

/-- The recorded components after the step. -/
def compN (comp : Nat → Nat → Prop) (p : Nat → Nat) (n : Nat) (removed : Array Int) (t c : Nat) : Nat → Nat → Prop :=
  fun y => if y = c then InK p n (Al removed) t else comp y

open Classical in
/-- The recorded parents after the step. -/
noncomputable def upN (up : Nat → Int) (p : Nat → Nat) (n : Nat) (removed : Array Int) (t c : Nat) : Nat → Int :=
  fun x => if InK p n (Al removed) t x ∧ x ≠ c then (c : Int) else up x

open Classical in
/-- The levels after the step. -/
noncomputable def levN (lev : Nat → Nat) (p : Nat → Nat) (n : Nat) (removed : Array Int) (t c : Nat) (dd : Int) :
    Nat → Nat :=
  fun x => if InK p n (Al removed) t x ∧ x ≠ c then dd.toNat + 1 else lev x

section StepLemmas

variable {head target par dep removed st sp sd par' dep' removed' st' sp' sd' : Array Int}
  {comp : Nat → Nat → Prop} {up : Nat → Int} {lev : Nat → Nat} {t c : Nat} {pc dd : Int}

theorem stepH_basic (H : StepH n p head target par dep removed st sp sd comp up lev t c pc dd par' dep' removed' st' sp'
    sd') : t < n ∧ Al removed t ∧ Top p removed t ∧ c < n ∧ Al removed c := by
  obtain ⟨h0, h1, h2, h3⟩ := H.I.ent (st.size - 1) (by have := H.hS; omega)
  rw [H.htj] at h1 h2 h3
  simp only [Int.toNat_natCast] at h1 h2 h3
  exact ⟨h1, h2, h3, H.hcK.1, inK_al H.hcK⟩

theorem stepH_split (H : StepH n p head target par dep removed st sp sd comp up lev t c pc dd par' dep' removed' st' sp'
    sd') (j : Nat) (hj : j < st'.size) :
    j < st.size - 1 ∨ ∃ i < (newTops head target removed t c (if c = t then -1 else (p c : Int))).length,
      j = st.size - 1 + i := by
  by_cases h : j < st.size - 1
  · exact Or.inl h
  · right; exact ⟨j - (st.size - 1), by have := H.hst; omega, by omega⟩

set_option quotPrecheck false in
local notation "NT" => newTops head target removed t c (if c = t then -1 else (p c : Int))

theorem stepH_al (H : StepH n p head target par dep removed st sp sd comp up lev t c pc dd par' dep' removed' st' sp'
    sd') : Al removed' = rm (Al removed) c := by
  funext x
  rw [H.hrem]
  exact propext (al_set H.I.szrem H.hcK.1 x)

theorem stepH_new_mem (H : StepH n p head target par dep removed st sp sd comp up lev t c pc dd par' dep' removed' st'
    sp' sd') (v : Int) (hv : v ∈ NT) : ∃ i < (NT).length, st'[st.size - 1 + i]! = v := by
  obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp hv
  exact ⟨i, hi, by rw [H.hst2 i hi, getElem!_pos NT i hi, e]⟩

theorem step_ent (T : Rooted n 0 p d) (A : Adj n p head target)
    (H : StepH n p head target par dep removed st sp sd comp up lev t c pc dd par' dep' removed' st' sp' sd') :
    ∀ j < st'.size, 0 ≤ st'[j]! ∧ st'[j]!.toNat < n ∧ Al removed' st'[j]!.toNat ∧ Top p removed' st'[j]!.toNat := by
  obtain ⟨htn, htal, htop, hcn, hcal⟩ := stepH_basic H
  have hal' := stepH_al H
  intro j hj
  rw [hal']
  have htop' : ∀ v, Top p removed v → Top p removed' v := by
    intro v hv; rcases hv with h | h
    · exact Or.inl h
    · right; rw [hal']; exact fun h' => h h'.1
  rcases stepH_split H j hj with hj1 | ⟨i, hi, rfl⟩
  · rw [H.hst1 j hj1]
    obtain ⟨h0, h1, h2, h3⟩ := H.I.ent j (by omega)
    refine ⟨h0, h1, ⟨h2, fun e => ?_⟩, htop' _ h3⟩
    apply old_not_c H.I H.hS H.htj H.hcK j hj1
    rw [← e]; exact inK_self T h1 h2
  · rw [H.hst2 i hi]
    rcases new_top T A H.I.szrem htop H.hcK i hi with ⟨w, hw, e⟩ | ⟨hct, e⟩ <;> rw [e] <;>
      simp only [Int.toNat_natCast]
    · obtain ⟨hwn, hch, hwal⟩ := mem_akids.mp hw
      refine ⟨by omega, hwn, ⟨hwal, fun h => ?_⟩, Or.inr ?_⟩
      · have := child_depth T hch hwn; rw [h] at this; omega
      · rw [hal', hch.2]; exact fun h => h.2 rfl
    · exact ⟨by omega, htn, ⟨htal, Ne.symm hct⟩, htop' _ htop⟩

theorem step_cover (T : Rooted n 0 p d) (A : Adj n p head target)
    (H : StepH n p head target par dep removed st sp sd comp up lev t c pc dd par' dep' removed' st' sp' sd') :
    ∀ x < n, Al removed' x → ∃ j < st'.size, InK p n (Al removed') st'[j]!.toNat x := by
  obtain ⟨htn, htal, htop, hcn, hcal⟩ := stepH_basic H
  have hal' := stepH_al H
  intro x hx hxal
  rw [hal'] at hxal ⊢
  obtain ⟨j, hj, hK⟩ := H.I.cover x hx hxal.1
  by_cases hj0 : j = st.size - 1
  · subst hj0
    rw [H.htj] at hK; simp only [Int.toNat_natCast] at hK
    rcases inK_rm_cover T H.hcK hK hxal.2 with ⟨w, hw, hwx⟩ | ⟨hct, hx'⟩
    · obtain ⟨i, hi, e⟩ := stepH_new_mem H w ((mem_newTops T A H.I.szrem htop H.hcK w).mpr (Or.inl ⟨w, hw, rfl⟩))
      refine ⟨st.size - 1 + i, by have := H.hst; omega, ?_⟩
      rw [e]; simp only [Int.toNat_natCast]
      exact (inK_rm_child T (mem_akids.mp hw).2.1 (mem_akids.mp hw).1).mpr hwx
    · obtain ⟨i, hi, e⟩ := stepH_new_mem H t ((mem_newTops T A H.I.szrem htop H.hcK t).mpr (Or.inr ⟨hct, rfl⟩))
      refine ⟨st.size - 1 + i, by have := H.hst; omega, ?_⟩
      rw [e]; simpa using hx'
  · have hj1 : j < st.size - 1 := by omega
    refine ⟨j, by have := H.hst; omega, ?_⟩
    rw [H.hst1 j hj1]
    exact (old_same T H.I H.hS H.htj H.hcK j hj1 x).mpr hK

theorem step_uniq (T : Rooted n 0 p d) (A : Adj n p head target)
    (H : StepH n p head target par dep removed st sp sd comp up lev t c pc dd par' dep' removed' st' sp' sd') :
    ∀ j1 < st'.size, ∀ j2 < st'.size, ∀ x, InK p n (Al removed') st'[j1]!.toNat x →
      InK p n (Al removed') st'[j2]!.toNat x → j1 = j2 := by
  obtain ⟨htn, htal, htop, hcn, hcal⟩ := stepH_basic H
  have hal' := stepH_al H
  have hnd := newTops_nodup T A H.I.szrem H.hcK
  intro j1 hj1 j2 hj2 x h1 h2
  rw [hal'] at h1 h2
  -- an old entry and the popped component are disjoint
  have hold : ∀ j, j < st.size - 1 → InK p n (rm (Al removed) c) st'[j]!.toNat x → ¬ InK p n (Al removed) t x := by
    intro j hj h hK
    rw [H.hst1 j hj] at h
    have := H.I.uniq j (by omega) (st.size - 1) (by omega) x ((old_same T H.I H.hS H.htj H.hcK j hj x).mp h)
      (by rw [H.htj]; simpa using hK)
    omega
  have hnew : ∀ i, i < (NT).length → InK p n (rm (Al removed) c) st'[st.size - 1 + i]!.toNat x →
      InK p n (Al removed) t x := by
    intro i hi h
    rw [H.hst2 i hi] at h
    exact (new_sub T A H.I.szrem htop H.hcK i hi x h).1
  rcases stepH_split H j1 hj1 with a1 | ⟨i1, hi1, rfl⟩ <;> rcases stepH_split H j2 hj2 with a2 | ⟨i2, hi2, rfl⟩
  · rw [H.hst1 j1 a1] at h1; rw [H.hst1 j2 a2] at h2
    exact H.I.uniq j1 (by omega) j2 (by omega) x ((old_same T H.I H.hS H.htj H.hcK j1 a1 x).mp h1)
      ((old_same T H.I H.hS H.htj H.hcK j2 a2 x).mp h2)
  · exact absurd (hnew i2 hi2 h2) (hold j1 a1 h1)
  · exact absurd (hnew i1 hi1 h1) (hold j2 a2 h2)
  · -- two new entries: their tops agree
    rw [H.hst2 i1 hi1] at h1; rw [H.hst2 i2 hi2] at h2
    have heq : NT[i1]! = NT[i2]! := by
      rcases new_top T A H.I.szrem htop H.hcK i1 hi1 with ⟨w1, hw1, e1⟩ | ⟨hct1, e1⟩ <;>
        rcases new_top T A H.I.szrem htop H.hcK i2 hi2 with ⟨w2, hw2, e2⟩ | ⟨hct2, e2⟩ <;>
        rw [e1] at h1 ⊢ <;> rw [e2] at h2 ⊢ <;> simp only [Int.toNat_natCast] at h1 h2
      · have k1 := (inK_rm_child T (mem_akids.mp hw1).2.1 (mem_akids.mp hw1).1).mp h1
        have k2 := (inK_rm_child T (mem_akids.mp hw2).2.1 (mem_akids.mp hw2).1).mp h2
        rw [inK_kids_disjoint T hw1 hw2 k1 k2]
      · exact absurd h2 (inK_kid_not_top T H.hcK hw1 ((inK_rm_child T (mem_akids.mp hw1).2.1 (mem_akids.mp hw1).1).mp h1))
      · exact absurd h1 (inK_kid_not_top T H.hcK hw2 ((inK_rm_child T (mem_akids.mp hw2).2.1 (mem_akids.mp hw2).1).mp h2))
    rw [getElem!_pos NT i1 hi1, getElem!_pos NT i2 hi2] at heq
    have := (List.Nodup.getElem_inj_iff hnd).mp heq
    omega

theorem stepH_j0 (H : StepH n p head target par dep removed st sp sd comp up lev t c pc dd par' dep' removed' st' sp'
    sd') :
    ((pc = -1 ∧ dd = 0 ∧ st.size = 1 ∧ ∀ x < n, Al removed x) ∨
      (0 ≤ pc ∧ pc.toNat < n ∧ ¬ Al removed pc.toNat ∧ dd = dep[pc.toNat]! + 1 ∧
        2 * csz p n (Al removed) t ≤ compSz n comp pc.toNat ∧ ∀ x, InK p n (Al removed) t x → comp pc.toNat x)) ∧
    0 ≤ dd ∧ 2 ^ dd.toNat * csz p n (Al removed) t ≤ n ∧
    (∀ x, InK p n (Al removed) t x → lev x = dd.toNat) ∧ (∀ x, InK p n (Al removed) t x → up x = pc) := by
  have hj := H.hS
  have e := H.I.entp (st.size - 1) (by omega)
  have l := H.I.lvl (st.size - 1) (by omega)
  have lv := H.I.levx (st.size - 1) (by omega)
  have ua := H.I.upa (st.size - 1) (by omega)
  simp only [H.htj, H.hpj, H.hdj, Int.toNat_natCast] at e l lv ua
  exact ⟨e, l.1, l.2, lv, ua⟩

open Classical in
theorem compSz_compN (comp : Nat → Nat → Prop) (removed : Array Int) (t c y : Nat) :
    compSz n (compN comp p n removed t c) y = if y = c then csz p n (Al removed) t else compSz n comp y := by
  unfold compSz compN csz
  split <;> rfl

theorem step_entp (T : Rooted n 0 p d) (A : Adj n p head target)
    (H : StepH n p head target par dep removed st sp sd comp up lev t c pc dd par' dep' removed' st' sp' sd') :
    ∀ j < st'.size, (sp'[j]! = -1 ∧ sd'[j]! = 0 ∧ st'.size = 1 ∧ ∀ x < n, Al removed' x) ∨
      (0 ≤ sp'[j]! ∧ sp'[j]!.toNat < n ∧ ¬ Al removed' sp'[j]!.toNat ∧ sd'[j]! = dep'[sp'[j]!.toNat]! + 1 ∧
        2 * csz p n (Al removed') st'[j]!.toNat ≤ compSz n (compN comp p n removed t c) sp'[j]!.toNat ∧
        ∀ x, InK p n (Al removed') st'[j]!.toNat x → compN comp p n removed t c sp'[j]!.toNat x) := by
  obtain ⟨htn, htal, htop, hcn, hcal⟩ := stepH_basic H
  obtain ⟨hj0, hdd0, hlv0, -, -⟩ := stepH_j0 H
  have hal' := stepH_al H
  have hdsz : dep.size = n := H.I.szdep
  intro j hj
  rw [hal']
  right
  rcases stepH_split H j hj with hj1 | ⟨i, hi, rfl⟩
  · rw [H.hst1 j hj1, H.hsp1 j hj1, H.hsd1 j hj1]
    rcases H.I.entp j (by omega) with ⟨-, -, h1, -⟩ | ⟨h0, h1, h2, h3, h4, h5⟩
    · omega
    · have hne : sp[j]!.toNat ≠ c := fun e => h2 (e ▸ hcal)
      refine ⟨h0, h1, fun h => h2 h.1, ?_, ?_, fun x hx => ?_⟩
      · rw [H.hdep, getElemBang_set _ _ _ _ (by simp; omega), if_neg (by simpa using hne)]; exact h3
      · rw [compSz_compN, if_neg hne, old_csz T H.I H.hS H.htj H.hcK j hj1]; exact h4
      · simp only [compN, if_neg hne]
        exact h5 x ((old_same T H.I H.hS H.htj H.hcK j hj1 x).mp hx)
  · have hj' : st.size - 1 + i < st'.size := by have := H.hst; omega
    rw [H.hsp2 _ hj' (by omega), H.hsd2 _ hj' (by omega), H.hst2 i hi]
    simp only [Int.toNat_natCast]
    refine ⟨by omega, hcn, fun h => h.2 rfl, ?_, ?_, fun x hx => ?_⟩
    · rw [H.hdep, getElemBang_set _ _ _ _ (by simp; omega), if_pos (by simp)]
    · rw [compSz_compN, if_pos rfl]; exact new_half T A H.I.szrem htop H.hcK H.hc2 H.hmin i hi
    · simp only [compN, if_pos rfl]
      exact (new_sub T A H.I.szrem htop H.hcK i hi x hx).1

theorem step_lvl (T : Rooted n 0 p d) (A : Adj n p head target)
    (H : StepH n p head target par dep removed st sp sd comp up lev t c pc dd par' dep' removed' st' sp' sd') :
    ∀ j < st'.size, 0 ≤ sd'[j]! ∧ 2 ^ sd'[j]!.toNat * csz p n (Al removed') st'[j]!.toNat ≤ n := by
  obtain ⟨htn, htal, htop, hcn, hcal⟩ := stepH_basic H
  obtain ⟨hj0, hdd0, hlv0, -, -⟩ := stepH_j0 H
  have hal' := stepH_al H
  intro j hj
  rw [hal']
  rcases stepH_split H j hj with hj1 | ⟨i, hi, rfl⟩
  · rw [H.hst1 j hj1, H.hsd1 j hj1, old_csz T H.I H.hS H.htj H.hcK j hj1]
    exact H.I.lvl j (by omega)
  · have hj' : st.size - 1 + i < st'.size := by have := H.hst; omega
    rw [H.hsd2 _ hj' (by omega), H.hst2 i hi]
    have h2 := new_half T A H.I.szrem htop H.hcK H.hc2 H.hmin i hi
    refine ⟨by omega, ?_⟩
    rw [show (dd + 1).toNat = dd.toNat + 1 by omega, pow_succ]
    calc 2 ^ dd.toNat * 2 * csz p n (rm (Al removed) c) NT[i]!.toNat
        = 2 ^ dd.toNat * (2 * csz p n (rm (Al removed) c) NT[i]!.toNat) := by ring
      _ ≤ 2 ^ dd.toNat * csz p n (Al removed) t := Nat.mul_le_mul_left _ h2
      _ ≤ n := hlv0

theorem step_levx (T : Rooted n 0 p d) (A : Adj n p head target)
    (H : StepH n p head target par dep removed st sp sd comp up lev t c pc dd par' dep' removed' st' sp' sd') :
    ∀ j < st'.size, ∀ x, InK p n (Al removed') st'[j]!.toNat x → levN lev p n removed t c dd x = sd'[j]!.toNat := by
  obtain ⟨htn, htal, htop, hcn, hcal⟩ := stepH_basic H
  obtain ⟨hj0, hdd0, hlv0, hlev, -⟩ := stepH_j0 H
  have hal' := stepH_al H
  intro j hj x hx
  rw [hal'] at hx
  unfold levN
  rcases stepH_split H j hj with hj1 | ⟨i, hi, rfl⟩
  · rw [H.hst1 j hj1] at hx
    rw [H.hsd1 j hj1]
    have hx' := (old_same T H.I H.hS H.htj H.hcK j hj1 x).mp hx
    have hnK : ¬ InK p n (Al removed) t x := by
      intro hK
      have := H.I.uniq j (by omega) (st.size - 1) (by omega) x hx' (by rw [H.htj]; simpa using hK)
      omega
    rw [if_neg (fun h => hnK h.1)]
    exact H.I.levx j (by omega) x hx'
  · have hj' : st.size - 1 + i < st'.size := by have := H.hst; omega
    rw [H.hst2 i hi] at hx
    rw [H.hsd2 _ hj' (by omega), if_pos (new_sub T A H.I.szrem htop H.hcK i hi x hx)]
    omega

theorem step_up (T : Rooted n 0 p d) (A : Adj n p head target)
    (H : StepH n p head target par dep removed st sp sd comp up lev t c pc dd par' dep' removed' st' sp' sd') :
    (∀ x < n, ¬ Al removed' x → upN up p n removed t c x = par'[x]!) ∧
    (∀ j < st'.size, ∀ x, InK p n (Al removed') st'[j]!.toNat x → upN up p n removed t c x = sp'[j]!) ∧
    (∀ x < n, upN up p n removed t c x = -1 ∨ (0 ≤ upN up p n removed t c x ∧
      (upN up p n removed t c x).toNat < n ∧ ¬ Al removed' (upN up p n removed t c x).toNat)) := by
  obtain ⟨htn, htal, htop, hcn, hcal⟩ := stepH_basic H
  obtain ⟨hj0, hdd0, hlv0, hlev, hup⟩ := stepH_j0 H
  have hal' := stepH_al H
  have hpsz : par.size = n := H.I.szpar
  refine ⟨fun x hx hxr => ?_, fun j hj x hx => ?_, fun x hx => ?_⟩
  · rw [hal'] at hxr
    unfold upN
    rw [H.hpar, getElemBang_set _ _ _ _ (by simp; omega)]
    by_cases hxc : x = c
    · subst hxc
      rw [if_neg (fun h => h.2 rfl), if_pos (by simp)]
      exact hup x H.hcK
    · have hxr' : ¬ Al removed x := fun h => hxr ⟨h, hxc⟩
      rw [if_neg (fun h => hxr' (inK_al h.1)), if_neg (by simpa using hxc)]
      exact H.I.upr x hx hxr'
  · rw [hal'] at hx
    unfold upN
    rcases stepH_split H j hj with hj1 | ⟨i, hi, rfl⟩
    · rw [H.hst1 j hj1] at hx
      rw [H.hsp1 j hj1]
      have hx' := (old_same T H.I H.hS H.htj H.hcK j hj1 x).mp hx
      have hnK : ¬ InK p n (Al removed) t x := by
        intro hK
        have := H.I.uniq j (by omega) (st.size - 1) (by omega) x hx' (by rw [H.htj]; simpa using hK)
        omega
      rw [if_neg (fun h => hnK h.1)]
      exact H.I.upa j (by omega) x hx'
    · have hj' : st.size - 1 + i < st'.size := by have := H.hst; omega
      rw [H.hst2 i hi] at hx
      rw [H.hsp2 _ hj' (by omega), if_pos (new_sub T A H.I.szrem htop H.hcK i hi x hx)]
  · unfold upN
    rw [hal']
    split
    · right; simp only [Int.toNat_natCast]; exact ⟨by omega, hcn, fun h => h.2 rfl⟩
    · rcases H.I.upv x hx with h | ⟨h0, h1, h2⟩
      · left; exact h
      · right; exact ⟨h0, h1, fun h => h2 h.1⟩

theorem step_rem (T : Rooted n 0 p d) (A : Adj n p head target)
    (H : StepH n p head target par dep removed st sp sd comp up lev t c pc dd par' dep' removed' st' sp' sd') :
    ∀ c' < n, ¬ Al removed' c' → compN comp p n removed t c c' c' ∧
      (∃ tp, compN comp p n removed t c c' tp ∧ ∀ x, compN comp p n removed t c c' x → x < n ∧ Desc p tp x ∧
        (x ≠ tp → compN comp p n removed t c c' (p x))) ∧
      0 ≤ dep'[c']! ∧ 2 ^ dep'[c']!.toNat * compSz n (compN comp p n removed t c) c' ≤ n ∧
      ((par'[c']! = -1 ∧ dep'[c']! = 0) ∨ (0 ≤ par'[c']! ∧ par'[c']!.toNat < n ∧ ¬ Al removed' par'[c']!.toNat ∧
        dep'[c']! = dep'[par'[c']!.toNat]! + 1 ∧
        2 * compSz n (compN comp p n removed t c) c' ≤ compSz n (compN comp p n removed t c) par'[c']!.toNat)) := by
  obtain ⟨htn, htal, htop, hcn, hcal⟩ := stepH_basic H
  obtain ⟨hj0, hdd0, hlv0, hlev, hup⟩ := stepH_j0 H
  have hal' := stepH_al H
  have hpsz : par.size = n := H.I.szpar
  have hdsz : dep.size = n := H.I.szdep
  have hdep' : ∀ y < n, dep'[y]! = if y = c then dd else dep[y]! := by
    intro y hy; rw [H.hdep, getElemBang_set _ _ _ _ (by simp; omega)]; simp
  have hpar' : ∀ y < n, par'[y]! = if y = c then pc else par[y]! := by
    intro y hy; rw [H.hpar, getElemBang_set _ _ _ _ (by simp; omega)]; simp
  intro c' hc' hr
  rw [hal'] at hr ⊢
  by_cases hcc : c' = c
  · subst hcc
    simp only [compN, compSz_compN, hdep' c' hc', hpar' c' hc', ↓reduceIte]
    refine ⟨H.hcK, ⟨t, inK_self T htn htal, fun x hx => ⟨hx.1, hx.2.1, fun hxt => inK_parent T hx hxt⟩⟩, hdd0, hlv0, ?_⟩
    rcases hj0 with ⟨h1, h2, -, -⟩ | ⟨h0, h1, h2, h3, h4, -⟩
    · left; exact ⟨h1, h2⟩
    · right
      have hne : pc.toNat ≠ c' := fun e => h2 (e ▸ hcal)
      refine ⟨h0, h1, fun h => h2 h.1, ?_, ?_⟩
      · rw [hdep' _ h1, if_neg hne]; exact h3
      · rw [if_neg hne]; exact h4
  · have hr' : ¬ Al removed c' := fun h => hr ⟨h, hcc⟩
    obtain ⟨r1, ⟨tp, r2, r3⟩, r4, r5, r6⟩ := H.I.rem c' hc' hr'
    simp only [compN, if_neg hcc, compSz_compN, hdep' c' hc', hpar' c' hc']
    refine ⟨r1, ⟨tp, r2, r3⟩, r4, r5, ?_⟩
    rcases r6 with h | ⟨h0, h1, h2, h3, h4⟩
    · left; exact h
    · right
      have hne : par[c']!.toNat ≠ c := fun e => h2 (e ▸ hcal)
      refine ⟨h0, h1, fun h => h2 h.1, ?_, ?_⟩
      · rw [hdep' _ h1, if_neg hne]; exact h3
      · rw [if_neg hne]; exact h4

theorem step_root (T : Rooted n 0 p d) (A : Adj n p head target)
    (H : StepH n p head target par dep removed st sp sd comp up lev t c pc dd par' dep' removed' st' sp' sd') :
    (∀ c1 < n, ∀ c2 < n, ¬ Al removed' c1 → ¬ Al removed' c2 → par'[c1]! = -1 → par'[c2]! = -1 → c1 = c2) ∧
    ((∀ x < n, Al removed' x) ∨ ∃ r < n, ¬ Al removed' r ∧ par'[r]! = -1) := by
  obtain ⟨htn, htal, htop, hcn, hcal⟩ := stepH_basic H
  obtain ⟨hj0, hdd0, hlv0, hlev, hup⟩ := stepH_j0 H
  have hal' := stepH_al H
  have hpsz : par.size = n := H.I.szpar
  have hpar' : ∀ y < n, par'[y]! = if y = c then pc else par[y]! := by
    intro y hy; rw [H.hpar, getElemBang_set _ _ _ _ (by simp; omega)]; simp
  rw [hal']
  -- if `pc = -1`, nothing was removed before
  have hfirst : pc = -1 → ∀ x < n, Al removed x := by
    intro hpc
    rcases hj0 with ⟨-, -, -, h⟩ | ⟨h0, -⟩
    · exact h
    · omega
  refine ⟨fun c1 h1 c2 h2 r1 r2 e1 e2 => ?_, ?_⟩
  · rw [hpar' c1 h1] at e1; rw [hpar' c2 h2] at e2
    by_cases k1 : c1 = c <;> by_cases k2 : c2 = c
    · rw [k1, k2]
    · rw [if_pos k1] at e1
      exact absurd (hfirst e1 c2 h2) (fun h => r2 ⟨h, k2⟩)
    · rw [if_pos k2] at e2
      exact absurd (hfirst e2 c1 h1) (fun h => r1 ⟨h, k1⟩)
    · rw [if_neg k1] at e1; rw [if_neg k2] at e2
      exact H.I.root1 c1 h1 c2 h2 (fun h => r1 ⟨h, k1⟩) (fun h => r2 ⟨h, k2⟩) e1 e2
  · right
    rcases hj0 with ⟨h1, -, -, -⟩ | ⟨h0, h1, h2, -⟩
    · exact ⟨c, hcn, fun h => h.2 rfl, by rw [hpar' c hcn, if_pos rfl]; exact h1⟩
    · rcases H.I.hasroot with h | ⟨r, hr, hr1, hr2⟩
      · exact absurd (h _ h1) h2
      · have hne : r ≠ c := fun e => hr1 (e ▸ hcal)
        exact ⟨r, hr, fun h => hr1 h.1, by rw [hpar' r hr, if_neg hne]; exact hr2⟩

theorem step_chain (T : Rooted n 0 p d) (A : Adj n p head target)
    (H : StepH n p head target par dep removed st sp sd comp up lev t c pc dd par' dep' removed' st' sp' sd') :
    ∀ c' < n, ¬ Al removed' c' → ∀ x < n,
      (compN comp p n removed t c c' x ↔ ∃ k, (upF n (upN up p n removed t c))^[k] (x : Int) = c') := by
  obtain ⟨htn, htal, htop, hcn, hcal⟩ := stepH_basic H
  obtain ⟨hj0, hdd0, hlv0, hlev, hup⟩ := stepH_j0 H
  have hal' := stepH_al H
  set up' := upN up p n removed t c with hup'
  have hupv := H.I.upv
  have hagree : ∀ y < n, ¬ Al removed y → up' y = up y := by
    intro y hy hr; rw [hup']; unfold upN; rw [if_neg (fun h => hr (inK_al h.1))]
  have hstab := orbit_stable hupv hagree
  -- `pc` is stable
  have hpcS : pc < 0 ∨ n ≤ pc ∨ (0 ≤ pc ∧ pc < n ∧ ¬ Al removed pc.toNat) := by
    rcases hupv c hcn with h | ⟨h0, h1, h2⟩
    · left; rw [← hup c H.hcK]; omega
    · right; right; rw [← hup c H.hcK]; exact ⟨h0, by omega, h2⟩
  have hfx : ∀ y < n, upF n up y = up y := by intro y hy; unfold upF; rw [if_pos (by omega)]; simp
  have hfx' : ∀ y < n, upF n up' y = up' y := by intro y hy; unfold upF; rw [if_pos (by omega)]; simp
  -- orbits outside `K \ {c}` agree
  have caseA : ∀ x < n, ¬ (InK p n (Al removed) t x ∧ x ≠ c) → ∀ k, (upF n up')^[k] (x : Int) = (upF n up)^[k] x := by
    intro x hx hnK k
    cases k with
    | zero => rfl
    | succ k =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hfx' x hx, hfx x hx]
      have e : up' x = up x := by rw [hup']; unfold upN; rw [if_neg hnK]
      rw [e]
      apply (hstab k (up x) _).1
      rcases hupv x hx with h | ⟨h0, h1, h2⟩
      · left; omega
      · right; right; exact ⟨h0, by omega, h2⟩
  have caseB : ∀ x < n, InK p n (Al removed) t x ∧ x ≠ c →
      upF n up' x = c ∧ ∀ k, (upF n up')^[k + 2] (x : Int) = (upF n up)^[k + 1] x := by
    intro x hx hK
    have e1 : upF n up' x = c := by rw [hfx' x hx, hup']; unfold upN; rw [if_pos hK]
    refine ⟨e1, fun k => ?_⟩
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, e1, Function.iterate_succ_apply, hfx x hx,
      hup x hK.1]
    have e2 : upF n up' (c : Int) = pc := by
      rw [hfx' c hcn, hup']; unfold upN; rw [if_neg (fun h => h.2 rfl)]; exact hup c H.hcK
    rw [e2]
    exact (hstab k pc hpcS).1
  have hstabx : ∀ x < n, ¬ InK p n (Al removed) t x → ∀ k, (upF n up)^[k + 1] (x : Int) ≠ c := by
    intro x hx hnK k
    rw [Function.iterate_succ_apply, hfx x hx]
    apply iter_ne_of_stable hupv hcal hcn
    rcases hupv x hx with h | ⟨h0, h1, h2⟩
    · left; omega
    · right; right; exact ⟨h0, by omega, h2⟩
  intro c' hc' hr x hx
  rw [hal'] at hr
  by_cases hcc : c' = c
  · subst hcc
    simp only [compN, if_pos rfl]
    constructor
    · intro hK
      by_cases hxc : x = c'
      · exact ⟨0, by simp [hxc]⟩
      · exact ⟨1, by simpa using (caseB x hx ⟨hK, hxc⟩).1⟩
    · rintro ⟨k, hk⟩
      by_contra hnK
      have hxc : x ≠ c' := fun e => hnK (e ▸ H.hcK)
      rw [caseA x hx (fun h => hnK h.1) k] at hk
      cases k with
      | zero => exact hxc (by simpa using hk)
      | succ k => exact hstabx x hx hnK k hk
  · have hr' : ¬ Al removed c' := fun h => hr ⟨h, hcc⟩
    simp only [compN, if_neg hcc]
    rw [H.I.chain c' hc' hr' x hx]
    by_cases hK : InK p n (Al removed) t x ∧ x ≠ c
    · have hxc' : (x : Int) ≠ c' := by
        intro e; have : x = c' := by exact_mod_cast e
        exact hr' (this ▸ inK_al hK.1)
      obtain ⟨e1, e2⟩ := caseB x hx hK
      constructor
      · rintro ⟨k, hk⟩
        cases k with
        | zero => exact absurd hk hxc'
        | succ k => exact ⟨k + 2, by rw [e2 k]; exact hk⟩
      · rintro ⟨k, hk⟩
        cases k with
        | zero => exact absurd hk hxc'
        | succ k =>
          cases k with
          | zero => exact absurd (by simpa [e1] using hk) (fun h : (c : Int) = c' => hcc (by exact_mod_cast h.symm))
          | succ k => exact ⟨k + 1, by rw [← e2 k]; exact hk⟩
    · constructor
      · rintro ⟨k, hk⟩; exact ⟨k, by rw [caseA x hx hK k]; exact hk⟩
      · rintro ⟨k, hk⟩; exact ⟨k, by rw [← caseA x hx hK k]; exact hk⟩

theorem step_edge (T : Rooted n 0 p d) (A : Adj n p head target)
    (H : StepH n p head target par dep removed st sp sd comp up lev t c pc dd par' dep' removed' st' sp' sd') :
    ∀ x < n, x ≠ 0 → (¬ Al removed' x ∨ ¬ Al removed' (p x)) →
      (¬ Al removed' x ∧ compN comp p n removed t c x (p x)) ∨
      (¬ Al removed' (p x) ∧ compN comp p n removed t c (p x) x) := by
  obtain ⟨htn, htal, htop, hcn, hcal⟩ := stepH_basic H
  have hal' := stepH_al H
  intro x hx hx0 hor
  rw [hal'] at hor ⊢
  have hpx : p x < n := T.p_lt x hx
  by_cases hold : ¬ Al removed x ∨ ¬ Al removed (p x)
  · have hxc : ¬ Al removed x → x ≠ c := fun h e => h (e ▸ hcal)
    have hpc : ¬ Al removed (p x) → p x ≠ c := fun h e => h (e ▸ hcal)
    rcases H.I.edge x hx hx0 hold with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; exact ⟨fun h => h1 h.1, by simp only [compN, if_neg (hxc h1)]; exact h2⟩
    · right; exact ⟨fun h => h1 h.1, by simp only [compN, if_neg (hpc h1)]; exact h2⟩
  · push_neg at hold
    obtain ⟨ax, apx⟩ := hold
    rcases hor with h | h
    · -- `x = c`: its parent is alive, so `c ≠ t` and the parent is in the component
      have hxc : x = c := by by_contra hne; exact h ⟨ax, hne⟩
      subst hxc
      have hct : x ≠ t := by
        intro e; subst e
        rcases htop with h0 | hn
        · exact hx0 h0
        · exact hn apx
      left
      exact ⟨fun h => h.2 rfl, by simp only [compN, if_pos rfl]; exact inK_parent T H.hcK hct⟩
    · have hpc : p x = c := by by_contra hne; exact h ⟨apx, hne⟩
      right
      refine ⟨fun h => h.2 hpc, ?_⟩
      simp only [compN, if_pos hpc]
      exact inK_child T H.hcK ⟨hx0, hpc⟩ hx ax

theorem step_minv (T : Rooted n 0 p d) (A : Adj n p head target)
    (H : StepH n p head target par dep removed st sp sd comp up lev t c pc dd par' dep' removed' st' sp' sd') :
    MInv n p par' dep' removed' st' sp' sd' (compN comp p n removed t c) (upN up p n removed t c)
      (levN lev p n removed t c dd) := by
  have hcn : c < n := H.hcK.1
  have hrsz := H.I.szrem
  obtain ⟨u1, u2, u3⟩ := step_up T A H
  obtain ⟨r1, r2⟩ := step_root T A H
  refine ⟨by rw [H.hpar]; simp [H.I.szpar], by rw [H.hdep]; simp [H.I.szdep], by rw [H.hrem]; simp [hrsz],
    by rw [H.hsp], by rw [H.hsd], fun x hx => ?_, step_ent T A H, step_cover T A H, step_uniq T A H,
    step_entp T A H, step_lvl T A H, step_levx T A H, u1, u2, u3, step_rem T A H, r1, r2, step_chain T A H,
    step_edge T A H⟩
  rw [H.hrem, getElemBang_set _ _ _ _ (by simp; omega)]
  split
  · right; rfl
  · exact H.I.rv x hx

theorem sum_pointwise (l : List Nat) (f g h : Nat → Nat) (hp : ∀ x ∈ l, g x + h x ≤ f x) :
    (l.map g).sum + (l.map h).sum ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    have := hp a (by simp)
    have := ih (fun x hx => hp x (by simp [hx]))
    omega

theorem sum_ite_filter (l : List Nat) (P : Nat → Prop) [DecidablePred P] (a : Nat → Nat) :
    (l.map (fun x => if P x then a x else 0)).sum = ((l.filter (fun x => decide (P x))).map a).sum := by
  induction l with
  | nil => simp
  | cons b l ih =>
    by_cases hb : P b <;> simp [hb, ih]

theorem sum_range_single (n c e : Nat) (hc : c < n) :
    ((List.range n).map (fun x => if x = c then e else 0)).sum = e := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    by_cases h : c < n
    · rw [ih h]; simp; omega
    · have : c = n := by omega
      subst this
      have : ((List.range c).map (fun x => if x = c then e else 0)).sum = 0 := by
        apply List.sum_eq_zero; intro y hy
        simp only [List.mem_map, List.mem_range] at hy
        obtain ⟨x, hx, rfl⟩ := hy; rw [if_neg (by omega)]
      simp [this]

theorem sum_map_const' (l : List Nat) (k : Nat) : (l.map (fun _ => k)).sum = k * l.length := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]; ring

open Classical in
theorem step_pot (T : Rooted n 0 p d) (A : Adj n p head target)
    (H : StepH n p head target par dep removed st sp sd comp up lev t c pc dd par' dep' removed' st' sp' sd') :
    pot n n.log2 head removed' (levN lev p n removed t c dd) +
      (3 * csz p n (Al removed) t + degK p n head (Al removed) t + (2 + 4 * deg head c)) ≤
      pot n n.log2 head removed lev := by
  obtain ⟨htn, htal, htop, hcn, hcal⟩ := stepH_basic H
  obtain ⟨-, hdd0, hlv0, hlev, -⟩ := stepH_j0 H
  have hal' := stepH_al H
  have hcs := csz_pos T htn htal
  have hddL : dd.toNat ≤ n.log2 := by
    apply (Nat.le_log2 (by omega)).mpr
    calc 2 ^ dd.toNat = 2 ^ dd.toNat * 1 := by ring
      _ ≤ 2 ^ dd.toNat * csz p n (Al removed) t := Nat.mul_le_mul_left _ hcs
      _ ≤ n := hlv0
  have hsum : ((List.range n).map (fun x => (if InK p n (Al removed) t x then 3 + deg head x else 0) +
      (if x = c then 2 + 4 * deg head c else 0))).sum =
      3 * csz p n (Al removed) t + degK p n head (Al removed) t + (2 + 4 * deg head c) := by
    rw [List.sum_map_add, sum_ite_filter, sum_range_single n c _ hcn, List.sum_map_add]
    unfold csz degK
    rw [List.countP_eq_length_filter]
    simp only [sum_map_const']
  rw [← hsum]
  unfold pot
  apply sum_pointwise
  intro x hx
  have hxn : x < n := List.mem_range.mp hx
  rw [hal']
  unfold levN
  by_cases hK : InK p n (Al removed) t x
  · have hxal := inK_al hK
    rw [hlev x hK]
    by_cases hxc : x = c
    · subst hxc
      have h1 : ¬ rm (Al removed) x x := fun h => h.2 rfl
      simp only [h1, hK, hxal, if_true, if_false]
      rw [show n.log2 + 1 - dd.toNat = (n.log2 - dd.toNat) + 1 by omega]
      nlinarith
    · have h1 : rm (Al removed) c x := ⟨hxal, hxc⟩
      have h2 : InK p n (Al removed) t x ∧ x ≠ c := ⟨hK, hxc⟩
      simp only [h1, h2, hxc, hxal, if_true, if_false, true_and, ne_eq, not_false_eq_true, and_self]
      rw [show n.log2 + 1 - dd.toNat = (n.log2 + 1 - (dd.toNat + 1)) + 1 by omega]
      nlinarith
  · have hxc : x ≠ c := fun e => hK (e ▸ H.hcK)
    have hn2 : ¬ (InK p n (Al removed) t x ∧ x ≠ c) := fun h => hK h.1
    simp only [hn2, hK, hxc, if_false]
    by_cases ha : Al removed x
    · have h1 : rm (Al removed) c x := ⟨ha, hxc⟩
      simp only [h1, ha, if_true, false_and, if_false]; omega
    · have h1 : ¬ rm (Al removed) c x := fun h => ha h.1
      simp only [h1, ha, if_false, false_and]; omega

end StepLemmas

end Step

end Proofs.Cpp.CentroidDecomposition
