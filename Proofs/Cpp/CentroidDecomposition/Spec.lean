import Proofs.Cpp.CentroidDecomposition.Step
import Proofs.Cpp.CentroidDecomposition.Adj

open Std.Do Proofs.Cpp Proofs.Cpp.Gen Proofs.HldMath Proofs.CentroidMath

namespace Proofs.Cpp.CentroidDecomposition

open Classical in
/-- `find_spec` with the top given as an integer, as the caller passes it. -/
theorem find_spec' {n : Nat} {p d : Nat → Nat} (T : Rooted n 0 p d) (hn : n < 2 ^ 30) {head target : Array Int}
    (removed : Array Int) (t : Int) (bp sz que : Array Int) (A : Adj n p head target) (hrs : removed.size = n)
    (ht : 0 ≤ t ∧ t.toNat < n ∧ Al removed t.toNat ∧ Top p removed t.toNat) (hb : bp.size = n) (hs : sz.size = n)
    (hq : que.size = n) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.centroid_find t head target removed bp sz que
    ⦃⇓ r c => ⌜FindPost n p removed t.toNat r ∧
      c = t0 + 1 + 3 * csz p n (Al removed) t.toNat + degK p n head (Al removed) t.toNat⌝⦄ := by
  obtain ⟨k, rfl⟩ : ∃ k : Nat, t = k := ⟨t.toNat, by omega⟩
  simp only [Int.toNat_natCast] at ht ⊢
  exact find_spec T A removed hrs k ht.2.1 ht.2.2.1 ht.2.2.2 bp sz que hb hs hq hn t0

/-- The entries pushed while scanning the slots `l` of `c`, in the code's form. -/
def pushL (target rem : Array Int) (bpc t : Int) (l : List Int) : List Int :=
  (l.filter (fun e => decide (get rem (get target e) = 0))).map (fun e => if get target e = bpc then t else get target e)

theorem newTops_eq (head target removed : Array Int) (t c bpc : Int) :
    newTops head target removed t c bpc = pushL target (set removed c 1) bpc t (range (get head c) (get head (c + 1))) :=
  rfl

theorem pushL_append (target rem : Array Int) (bpc t : Int) (l : List Int) (e : Int) :
    pushL target rem bpc t (l ++ [e]) = pushL target rem bpc t l ++
      (if get rem (get target e) = 0 then [if get target e = bpc then t else get target e] else []) := by
  unfold pushL; rw [List.filter_append, List.map_append]
  by_cases h : get rem (get target e) = 0 <;> simp [h]

/-- The number of alive vertices. -/
def alive (n : Nat) (removed : Array Int) : Nat := (List.range n).countP (fun x => decide (removed[x]! = 0))

theorem alive_set {n : Nat} {removed : Array Int} (hrs : removed.size = n) {c : Nat} (hc : c < n)
    (hal : removed[c]! = 0) : alive n (set removed c 1) + 1 = alive n removed := by
  unfold alive
  have key : ∀ m, m ≤ n → (List.range m).countP (fun x => decide ((set removed c 1)[x]! = 0)) +
      (if c < m then 1 else 0) = (List.range m).countP (fun x => decide (removed[x]! = 0)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro hm
      rw [List.range_succ, List.countP_append, List.countP_append]
      have := ih (by omega)
      simp only [List.countP_cons, List.countP_nil]
      rw [getElemBang_set _ _ _ _ (by simp; omega)]
      by_cases hmc : m = c
      · subst hmc; simp [hal] at this ⊢; omega
      · simp only [Int.toNat_natCast, if_neg hmc]
        by_cases h : c < m
        · simp only [h, if_true, show c < m + 1 from by omega] at this ⊢; split_ifs <;> omega
        · simp only [h, if_false, show ¬ c < m + 1 from by omega] at this ⊢; split_ifs <;> omega
  have := key n (le_refl _)
  rw [if_pos hc] at this; exact this

theorem alive_le (n : Nat) (removed : Array Int) : alive n removed ≤ n := by
  unfold alive; have := List.countP_le_length (p := fun x => decide (removed[x]! = 0)) (l := List.range n)
  simpa using this

theorem sum_deg {n : Nat} {head : Array Int} (h0 : ∀ x, x ≤ n → 0 ≤ head[x]!)
    (mono : ∀ x, x < n → head[x]! ≤ head[x + 1]!) :
    ∀ k, k ≤ n → ((((List.range k).map (deg head)).sum : Nat) : Int) = head[k]! - head[0]! := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    intro hk
    rw [List.range_succ, List.map_append, List.sum_append]
    have := ih (by omega)
    have := mono k (by omega)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, deg]
    push_cast
    omega

theorem minv_init {n : Nat} {p d : Nat → Nat} (T : Rooted n 0 p d) {par dep removed : Array Int}
    (hpar : par.size = n) (hdep : dep.size = n) (hrem : removed.size = n) (h0 : ∀ x : Nat, removed[x]! = 0) :
    MInv n p par dep removed [(0 : Int)].toArray [(-1 : Int)].toArray [(0 : Int)].toArray (fun _ _ => False) (fun _ => -1) (fun _ => 0) := by
  have hn := T.root_lt
  have hal : ∀ x, Al removed x := h0
  have h1 : ∀ j, j < ([(0 : Int)].toArray : Array Int).size → j = 0 := by intro j hj; simp at hj; omega
  refine ⟨hpar, hdep, hrem, rfl, rfl, fun x _ => Or.inl (h0 x), fun j hj => ?_, fun x hx _ => ?_,
    fun j1 hj1 j2 hj2 _ _ _ => by rw [h1 j1 hj1, h1 j2 hj2], fun j hj => ?_, fun j hj => ?_, fun j hj x _ => ?_,
    fun x _ h => absurd (hal x) h, fun j hj x _ => ?_, fun x _ => Or.inl rfl, fun c _ h => absurd (hal c) h,
    fun c1 _ _ _ h => absurd (hal c1) h, Or.inl (fun x _ => hal x), fun c _ h => absurd (hal c) h,
    fun x _ _ h => by rcases h with h | h <;> exact absurd (hal _) h⟩
  · rw [h1 j hj]; simp only [List.getElem!_toArray, List.getElem!_cons_zero, Int.toNat_zero]
    exact ⟨le_refl _, hn, hal 0, Or.inl rfl⟩
  · refine ⟨0, by simp, ?_⟩
    simp only [List.getElem!_toArray, List.getElem!_cons_zero, Int.toNat_zero]
    exact ⟨hx, desc_root T hx, fun y _ _ => hal y⟩
  · rw [h1 j hj]; left; simp only [List.getElem!_toArray, List.getElem!_cons_zero]
    refine ⟨?_, ?_, ?_, fun x _ => hal x⟩ <;> simp
  · rw [h1 j hj]; simp only [List.getElem!_toArray, List.getElem!_cons_zero, Int.toNat_zero]
    simpa using csz_le (p := p) (n := n) (Al removed) 0
  · rw [h1 j hj]; simp
  · rw [h1 j hj]; simp

open Classical in
theorem pot_init {n : Nat} {head removed : Array Int} (h0 : ∀ x : Nat, removed[x]! = 0) (L : Nat) :
    pot n L head removed (fun _ => 0) = (L + 1) * (3 * n + ((List.range n).map (deg head)).sum) +
      (2 * n + 4 * ((List.range n).map (deg head)).sum) := by
  unfold pot
  have hal : ∀ x, Al removed x := h0
  simp only [hal, if_true, Nat.sub_zero]
  rw [List.sum_map_add]
  have key : ∀ l : List Nat, (l.map (fun x => (L + 1) * (3 + deg head x))).sum +
      (l.map (fun x => 2 + 4 * deg head x)).sum =
      (L + 1) * (3 * l.length + (l.map (deg head)).sum) + (2 * l.length + 4 * (l.map (deg head)).sum) := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; linarith
  simpa using key (List.range n)

/-- `c` is an ancestor of `x` (or `x` itself) in the centroid tree `par`. -/
def CDesc (n : Nat) (par : Array Int) (c x : Nat) : Prop := ∃ k, (upF n (fun v => par[v]!))^[k] (x : Int) = c

open Classical in
/-- The number of vertices below `c` in the centroid tree (`c` included). -/
noncomputable def cdSz (n : Nat) (par : Array Int) (c : Nat) : Nat :=
  (List.range n).countP (fun x => decide (CDesc n par c x))

/-- The result of `centroid_decomposition`: `par` is a tree on `0 .. n-1` with one root; the vertices below each `c`
form a connected part of the input tree (closed under the parent `p` except at its top `tp`); every child holds at most
half of its parent's vertices; `dep` is the depth, at most `log2 n`; and every input edge has one endpoint below the
other, so the children of `c` hold exactly the components of its part without `c`. -/
structure CDPost (n : Nat) (p : Nat → Nat) (par dep : Array Int) : Prop where
  szpar : par.size = n
  szdep : dep.size = n
  conn : ∀ c < n, CDesc n par c c ∧ ∃ tp, CDesc n par c tp ∧
    ∀ x, CDesc n par c x → x < n ∧ Desc p tp x ∧ (x ≠ tp → CDesc n par c (p x))
  depth : ∀ c < n, 0 ≤ dep[c]! ∧ dep[c]!.toNat ≤ n.log2 ∧ 2 ^ dep[c]!.toNat * cdSz n par c ≤ n
  parent : ∀ c < n, (par[c]! = -1 ∧ dep[c]! = 0) ∨ (0 ≤ par[c]! ∧ par[c]!.toNat < n ∧
    dep[c]! = dep[par[c]!.toNat]! + 1 ∧ 2 * cdSz n par c ≤ cdSz n par par[c]!.toNat)
  root : ∃ r < n, par[r]! = -1 ∧ ∀ c < n, par[c]! = -1 → c = r
  edge : ∀ x < n, x ≠ 0 → CDesc n par x (p x) ∨ CDesc n par (p x) x

theorem iter_out {n : Nat} (f : Nat → Int) (v : Int) (hv : ¬ (0 ≤ v ∧ v < n)) : ∀ k, (upF n f)^[k] v = v := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply]; unfold upF; rw [if_neg hv]; exact ih

open Classical in
theorem post_of_minv {n : Nat} {p d : Nat → Nat} (T : Rooted n 0 p d) {par dep removed st sp sd : Array Int}
    {comp : Nat → Nat → Prop} {up : Nat → Int} {lev : Nat → Nat}
    (I : MInv n p par dep removed st sp sd comp up lev) (h0 : st.size = 0) : CDPost n p par dep := by
  have hn := T.root_lt
  have hrem : ∀ x < n, ¬ Al removed x := by
    intro x hx ha
    obtain ⟨j, hj, -⟩ := I.cover x hx ha
    omega
  have hup : upF n up = upF n (fun v => par[v]!) := by
    funext v; unfold upF; split
    · exact I.upr _ (by omega) (hrem _ (by omega))
    · rfl
  have hcomp : ∀ c < n, ∀ x, comp c x ↔ CDesc n par c x := by
    intro c hc x
    by_cases hx : x < n
    · rw [I.chain c hc (hrem c hc) x hx, hup]; rfl
    · constructor
      · intro h
        obtain ⟨-, ⟨tp, -, htp⟩, -⟩ := I.rem c hc (hrem c hc)
        exact absurd (htp x h).1 hx
      · rintro ⟨k, hk⟩
        rw [iter_out _ _ (by omega)] at hk
        omega
  have hsz : ∀ c < n, compSz n comp c = cdSz n par c := by
    intro c hc; unfold compSz cdSz; apply List.countP_congr; intro x _; simp [hcomp c hc x]
  have hsz1 : ∀ c < n, 1 ≤ cdSz n par c := by
    intro c hc
    unfold cdSz
    apply List.countP_pos_iff.mpr
    exact ⟨c, List.mem_range.mpr hc, by simpa using (hcomp c hc c).mp (I.rem c hc (hrem c hc)).1⟩
  refine ⟨I.szpar, I.szdep, fun c hc => ?_, fun c hc => ?_, fun c hc => ?_, ?_, fun x hx hx0 => ?_⟩
  · obtain ⟨r1, ⟨tp, r2, r3⟩, -⟩ := I.rem c hc (hrem c hc)
    refine ⟨(hcomp c hc c).mp r1, tp, (hcomp c hc tp).mp r2, fun x hx => ?_⟩
    obtain ⟨a, b, e⟩ := r3 x ((hcomp c hc x).mpr hx)
    exact ⟨a, b, fun h => (hcomp c hc _).mp (e h)⟩
  · obtain ⟨-, -, r4, r5, -⟩ := I.rem c hc (hrem c hc)
    rw [hsz c hc] at r5
    have h1 := hsz1 c hc
    refine ⟨r4, (Nat.le_log2 (by omega)).mpr ?_, r5⟩
    calc 2 ^ dep[c]!.toNat = 2 ^ dep[c]!.toNat * 1 := by ring
      _ ≤ 2 ^ dep[c]!.toNat * cdSz n par c := Nat.mul_le_mul_left _ h1
      _ ≤ n := r5
  · obtain ⟨-, -, -, -, r6⟩ := I.rem c hc (hrem c hc)
    rcases r6 with h | ⟨a, b, -, e, f⟩
    · exact Or.inl h
    · rw [hsz c hc, hsz _ b] at f
      exact Or.inr ⟨a, b, e, f⟩
  · rcases I.hasroot with h | ⟨r, hr, -, hr1⟩
    · exact absurd (h 0 hn) (hrem 0 hn)
    · exact ⟨r, hr, hr1, fun c hc e => I.root1 c hc r hr (hrem c hc) (hrem r hr) e hr1⟩
  · have hpx := T.p_lt x hx
    rcases I.edge x hx hx0 (Or.inl (hrem x hx)) with ⟨-, h⟩ | ⟨-, h⟩
    · exact Or.inl ((hcomp x hx _).mp h)
    · exact Or.inr ((hcomp _ hpx _).mp h)

theorem arr_get {a : Array Int} {l1 l2 : List Int} (h : a.toList = l1 ++ l2) :
    a.size = l1.length + l2.length ∧ (∀ j < l1.length, a[j]! = l1[j]!) ∧
      (∀ i < l2.length, a[l1.length + i]! = l2[i]!) := by
  obtain ⟨l⟩ := a
  simp only at h
  subst h
  refine ⟨by simp, fun j hj => ?_, fun i hi => ?_⟩
  · rw [getElem!_pos (List.toArray (l1 ++ l2)) j (by simp; omega), getElem!_pos l1 j hj]
    simp [List.getElem_append_left hj]
  · rw [getElem!_pos (List.toArray (l1 ++ l2)) (l1.length + i) (by simp; omega), getElem!_pos l2 i hi]
    simp

theorem pop_get (a : Array Int) (j : Nat) (hj : j < a.size - 1) : a.pop[j]! = a[j]! := by
  rw [getElem!_pos a.pop j (by simp; omega), getElem!_pos a j (by omega)]
  simp

theorem pop_toList_length (a : Array Int) : a.pop.toList.length = a.size - 1 := by simp

theorem back_get (a : Array Int) : back a = a[a.size - 1]! := by
  unfold back; rw [Array.back!]

theorem main_step {n : Nat} {p d : Nat → Nat} (T : Rooted n 0 p d) {head target : Array Int}
    (A : Adj n p head target) {par dep removed st sp sd : Array Int} {comp : Nat → Nat → Prop} {up : Nat → Int}
    {lev : Nat → Nat} (I : MInv n p par dep removed st sp sd comp up lev) (hne : st.size ≠ 0)
    (r : Int × Array Int × Array Int × Array Int) (hF : FindPost n p removed (back st).toNat r)
    (st' sp' sd' : Array Int)
    (hst' : st'.toList = st.pop.toList ++ pushL target (set removed r.1 1) (get r.2.1 r.1) (back st)
      (range (get head r.1) (get head (r.1 + 1))))
    (hsp' : sp'.toList = sp.pop.toList ++ List.replicate (pushL target (set removed r.1 1) (get r.2.1 r.1) (back st)
      (range (get head r.1) (get head (r.1 + 1)))).length r.1)
    (hsd' : sd'.toList = sd.pop.toList ++ List.replicate (pushL target (set removed r.1 1) (get r.2.1 r.1) (back st)
      (range (get head r.1) (get head (r.1 + 1)))).length (back sd + 1)) :
    StepH n p head target par dep removed st sp sd comp up lev (back st).toNat r.1.toNat (back sp) (back sd)
      (set par r.1 (back sp)) (set dep r.1 (back sd)) (set removed r.1 1) st' sp' sd' := by
  obtain ⟨-, -, -, hc0, hcK, hc2, hmin, hbp⟩ := hF
  have hS : 0 < st.size := by omega
  have hent := I.ent (st.size - 1) (by omega)
  rw [← back_get] at hent
  have hc : ((r.1.toNat : Nat) : Int) = r.1 := by omega
  have ht : (((back st).toNat : Nat) : Int) = back st := by omega
  have hNT : newTops head target removed ((back st).toNat : Nat) (r.1.toNat : Nat)
      (if r.1.toNat = (back st).toNat then -1 else (p r.1.toNat : Int)) =
      pushL target (set removed r.1 1) (get r.2.1 r.1) (back st) (range (get head r.1) (get head (r.1 + 1))) := by
    rw [newTops_eq, hc, ht]
    congr 1
    unfold get; rw [hbp]
  rw [← hNT] at hst' hsp' hsd'
  obtain ⟨a1, a2, a3⟩ := arr_get hst'
  obtain ⟨b1, b2, b3⟩ := arr_get hsp'
  obtain ⟨c1, c2, c3⟩ := arr_get hsd'
  simp only [pop_toList_length, List.length_replicate] at a1 a2 a3 b1 b2 b3 c1 c2 c3
  have hsp := I.szsp
  have hsd := I.szsd
  rw [hsp] at b2 b3; rw [hsd] at c2 c3
  refine ⟨I, hS, by rw [← back_get]; exact ht.symm, by rw [back_get sp, hsp],
    by rw [back_get sd, hsd], hcK, hc2, hmin, by rw [hc], by rw [hc], by rw [hc], by rw [a1],
    fun j hj => ?_, fun i hi => ?_, by omega, fun j hj => ?_, fun j hj hj2 => ?_, by omega, fun j hj => ?_,
    fun j hj hj2 => ?_⟩
  · rw [a2 j (by omega)]
    rw [← pop_get st j hj, getElem!_pos st.pop.toList j (by simp; omega)]
    rw [getElem!_pos st.pop j (by simp; omega)]; simp
  · exact a3 i hi
  · rw [b2 j (by omega), ← pop_get sp j (by omega), getElem!_pos sp.pop.toList j (by simp; omega)]
    rw [getElem!_pos sp.pop j (by simp; omega)]; simp
  · have := b3 (j - (st.size - 1)) (by omega)
    rw [show st.size - 1 + (j - (st.size - 1)) = j by omega] at this
    rw [this, getElem!_pos _ _ (by rw [List.length_replicate]; omega), List.getElem_replicate]; omega
  · rw [c2 j (by omega), ← pop_get sd j (by omega), getElem!_pos sd.pop.toList j (by simp; omega)]
    rw [getElem!_pos sd.pop j (by simp; omega)]; simp
  · have := c3 (j - (st.size - 1)) (by omega)
    rw [show st.size - 1 + (j - (st.size - 1)) = j by omega] at this
    rw [this, getElem!_pos _ _ (by rw [List.length_replicate]; omega), List.getElem_replicate]

end Proofs.Cpp.CentroidDecomposition
