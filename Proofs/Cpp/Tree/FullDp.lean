import Proofs.Cpp.Tree.Ready
import Proofs.Math.TreeRerootDp

/-! # `Tree::full_tree_dp` (library/tree/tree.hpp): the recursive search

The function objects are calls of a commutative monoid `m` (`op`, `kop` steps) and of a map `su` (`sum_up`, `ksu`
steps). `dfs_spec`: `full_tree_dp_dfs(node, parent)` on a rooted presentation fills, for every vertex `x` of the
subtree of `node`, `dp[x] = D x` (the value of its subtree), `dp_sub[x]` (the values of its children),
`dp_sub_left[x]` / `dp_sub_right[x]` (the products of the first / last `j` children) and changes nothing else. The
work is counted by the potential `Phi` (the vertices whose `dp_sub_left` is not empty). -/

open Std.Do Proofs.Cpp Proofs.Cpp.Gen Proofs.TreeMetric

namespace Proofs.Cpp.Tree

section
variable {E M F G : Type} [Inhabited E] [Inhabited M] [Field "to" E Int] [Invoke1 G M M] [Invoke2 F M M M]

theorem op_wp (m : CMon M) (kop : Nat) (op : F)
    (hop : ∀ a b, Invoke2.call (A := M) (B := M) (R := M) op a b = fun s => some (m.op a b, s + kop))
    (o : F) (ho : o = op) (a b : M) {Q : PostCond M PS} :
    ⦃fun s => Q.1 (m.op a b) (s + kop)⦄ Invoke2.call (A := M) (B := M) (R := M) o a b ⦃Q⦄ := by
  subst ho
  apply Triple.iff.mpr
  intro s hs
  simp [wp, hop]
  exact hs

theorem su_wp (su : M → M) (ksu : Nat) (sg : G)
    (hsu : ∀ a, Invoke1.call (A := M) (R := M) sg a = fun s => some (su a, s + ksu))
    (o : G) (ho : o = sg) (a : M) {Q : PostCond M PS} :
    ⦃fun s => Q.1 (su a) (s + ksu)⦄ Invoke1.call (A := M) (R := M) o a ⦃Q⦄ := by
  subst ho
  apply Triple.iff.mpr
  intro s hs
  simp [wp, hsu]
  exact hs


abbrev DS (M : Type) := Array M × Array (Array M) × Array (Array M) × Array (Array M)

section Defs
variable (adj : Array (Array E)) (m : CMon M) (su : M → M) (n rt : Nat) (q dep : Nat → Nat)

noncomputable def Dv (x : Nat) : M := D' m su n rt q dep (heads adj) x
noncomputable def kv (x : Nat) : List M := (kids rt q (heads adj) x).map fun w => Dv adj m su n rt q dep w.toNat
noncomputable def lefts (x : Nat) : List M := (kv adj m su n rt q dep x).scanl m.op m.e
noncomputable def rights (x : Nat) : List M := (kv adj m su n rt q dep x).reverse.scanl m.op m.e

/-- The entries of `x` are final. -/
def FinX (st : DS M) (x : Nat) : Prop :=
  st.1[x]! = Dv adj m su n rt q dep x ∧ (st.2.1[x]!).toList = kv adj m su n rt q dep x ∧
    (st.2.2.1[x]!).toList = lefts adj m su n rt q dep x ∧ (st.2.2.2[x]!).toList = rights adj m su n rt q dep x

end Defs

/-- The entries of `x` are unchanged. -/
def SameX (st st' : DS M) (x : Nat) : Prop :=
  st'.1[x]! = st.1[x]! ∧ st'.2.1[x]! = st.2.1[x]! ∧ st'.2.2.1[x]! = st.2.2.1[x]! ∧ st'.2.2.2[x]! = st.2.2.2[x]!

def SizesN (n : Nat) (st : DS M) : Prop := st.1.size = n ∧ st.2.1.size = n ∧ st.2.2.1.size = n ∧ st.2.2.2.size = n

/-- The work of a vertex. -/
def Wc (adj : Array (Array E)) (kop ksu x : Nat) : Nat := 3 + ksu + 3 * (2 + kop) * (heads adj x).length

/-- The potential: the work of the vertices whose `dp_sub_left` is not empty. -/
def Phi (adj : Array (Array E)) (kop ksu n : Nat) (L : Array (Array M)) : Nat :=
  ((List.range n).map fun x => if (L[x]!).size = 0 then 0 else Wc adj kop ksu x).sum


/-- The postcondition of the search from `node`. -/
def DfsPost (adj : Array (Array E)) (m : CMon M) (su : M → M) (kop ksu n rt : Nat) (q dep : Nat → Nat) (node : Nat)
    (st0 : DS M) (t0 : Nat) (res : DS M) (c : Nat) : Prop :=
  SizesN n res ∧ (∀ x, x < n → Anc rt q node x → FinX adj m su n rt q dep res x) ∧
    (∀ x, x < n → ¬ Anc rt q node x → SameX st0 res x) ∧
    c + Phi adj kop ksu n st0.2.2.1 ≤ t0 + Phi adj kop ksu n res.2.2.1

/-- The children among the first entries `pref` of the row. -/
def kidsIn (par : Int) (pref : List E) : List Int :=
  (pref.map (Field.get (member := "to") (Value := Int))).filter fun w => decide (w ≠ par)

theorem kidsIn_append (par : Int) (pref : List E) (cur : E) :
    kidsIn par (pref ++ [cur]) = kidsIn par pref ++
      (if Field.get (member := "to") (Value := Int) cur ≠ par then [Field.get (member := "to") cur] else []) := by
  unfold kidsIn; simp only [List.map_append, List.map_cons, List.map_nil, List.filter_append]
  congr 1; simp only [List.filter_cons, List.filter_nil]; split <;> simp_all

theorem kidsIn_row (adj : Array (Array E)) (rt : Nat) (q : Nat → Nat) (node : Nat) :
    kidsIn (parI rt q node) (get adj (node : Int)).toList = kids rt q (heads adj) node := by
  simp [kidsIn, kids, heads, get_eq]

theorem sum_add_indicator (f : Nat → Nat) (a k : Nat) : ∀ n : Nat, a < n →
    ((List.range n).map fun x => f x + (if x = a then k else 0)).sum = ((List.range n).map f).sum + k := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro h
    rw [List.range_succ, List.map_append, List.map_append, List.sum_append, List.sum_append]
    by_cases han : a = n
    · subst han
      have : ∀ x ∈ List.range a, f x + (if x = a then k else 0) = f x := by
        intro x hx; simp at hx; simp [show x ≠ a by omega]
      rw [List.map_congr_left this]; simp; omega
    · rw [ih (by omega)]; simp [show n ≠ a from fun e => han e.symm]; omega

/-- The potential after `dp_sub_left[node]` becomes non-empty. -/
theorem Phi_node {adj : Array (Array E)} {kop ksu n : Nat} {L L' : Array (Array M)} {node : Nat} (hnode : node < n)
    (hsame : ∀ x : Nat, x ≠ node → L'[x]! = L[x]!) (h0 : (L[node]!).size = 0) (h1 : (L'[node]!).size ≠ 0) :
    Phi adj kop ksu n L' = Phi adj kop ksu n L + Wc adj kop ksu node := by
  unfold Phi
  rw [← sum_add_indicator _ node _ n hnode]
  congr 1
  apply List.map_congr_left
  intro x _
  by_cases hx : x = node
  · subst hx; simp [h0, h1]
  · simp [hx, hsame x hx]

theorem Phi_congr {adj : Array (Array E)} {kop ksu n : Nat} {L L' : Array (Array M)}
    (h : ∀ x : Nat, x < n → L'[x]! = L[x]!) : Phi adj kop ksu n L' = Phi adj kop ksu n L := by
  unfold Phi; congr 1; apply List.map_congr_left; intro x hx; simp at hx; rw [h x hx]

theorem same_trans {a b c : DS M} {x : Nat} (h1 : SameX a b x) (h2 : SameX b c x) : SameX a c x :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.trans h1.2.2.2⟩

theorem fin_same {adj : Array (Array E)} {m : CMon M} {su : M → M} {n rt : Nat} {q dep : Nat → Nat} {a b : DS M}
    {x : Nat} (h1 : FinX adj m su n rt q dep a x) (h2 : SameX a b x) : FinX adj m su n rt q dep b x := by
  obtain ⟨e1, e2, e3, e4⟩ := h2
  exact ⟨e1.trans h1.1, by rw [e2]; exact h1.2.1, by rw [e3]; exact h1.2.2.1, by rw [e4]; exact h1.2.2.2⟩

theorem bang_set_ne {α : Type} [Inhabited α] (A : Array α) (i : Nat) (v : α) (x : Nat) (h : x ≠ i) :
    (set A (i : Int) v)[x]! = A[x]! := by
  by_cases hi : i < A.size
  · rw [getElemBang_set _ _ _ _ (by simpa using hi)]; simp [h]
  · have : set A (i : Int) v = A := by simp [Proofs.Cpp.set, Array.setIfInBounds, hi]
    rw [this]

theorem bang_set_eq {α : Type} [Inhabited α] (A : Array α) (i : Nat) (v : α) (hi : i < A.size) :
    (set A (i : Int) v)[i]! = v := by
  rw [getElemBang_set _ _ _ _ (by simpa using hi)]; simp

theorem fold_snoc (m : CMon M) (l : List M) (x : M) : fold m (l ++ [x]) = m.op (fold m l) x := by
  rw [fold_append]; congr 1; simp [fold, m.e_op]

theorem scanl_last {α β : Type} (f : β → α → β) : ∀ (l : List α) (a : β), ∃ L, l.scanl f a = L ++ [l.foldl f a]
  | [], a => ⟨[], rfl⟩
  | x :: l, a => by
    obtain ⟨L, hL⟩ := scanl_last f l (f a x)
    exact ⟨a :: L, by simp [List.scanl_cons, hL]⟩

theorem scanl_snoc {α β : Type} (f : β → α → β) (l : List α) (a : β) (x : α) :
    (l ++ [x]).scanl f a = l.scanl f a ++ [f (l.foldl f a) x] := by
  induction l generalizing a with
  | nil => simp
  | cons y l ih => simp [List.scanl_cons, ih]

theorem dfs_spec (g : cp.Tree Int E) (m : CMon M) (su : M → M) (kop ksu : Nat) (op : F) (sg : G)
    (hop : ∀ a b, Invoke2.call (A := M) (B := M) (R := M) op a b = fun s => some (m.op a b, s + kop))
    (hsu : ∀ a, Invoke1.call (A := M) (R := M) sg a = fun s => some (su a, s + ksu))
    {n rt : Nat} {q dep : Nat → Nat} (T : RT n rt q dep) (HO : HeadsOk n rt q (heads g.adj))
    (hadj : g.adj.size = n) :
    ∀ (K node : Nat), node < n → n - dep node ≤ K → ∀ (fuel : Nat), K < fuel → ∀ (par : Int),
      par = parI rt q node → ∀ (st : DS M), SizesN n st →
      (∀ x, x < n → Anc rt q node x → st.2.1[x]! = #[] ∧ st.2.2.1[x]! = #[] ∧ st.2.2.2[x]! = #[]) →
      ∀ (t0 : Nat), ⦃fun c => ⌜c = t0⌝⦄
        cp.Tree.full_tree_dp_dfs_rec fuel g node par m.e op sg st.1 st.2.1 st.2.2.1 st.2.2.2
        ⦃⇓ r c => ⌜r.1 = op ∧ r.2.1 = sg ∧
          DfsPost g.adj m su kop ksu n rt q dep node st t0 r.2.2 c⌝⦄ := by
  have hO : ∀ (o : F) (a b : M) {Q : PostCond M PS}, o = op → _ :=
    fun o a b {Q} ho => op_wp (Q := Q) m kop op hop o ho a b
  have hS : ∀ (o : G) (a : M) {Q : PostCond M PS}, o = sg → _ :=
    fun o a {Q} ho => su_wp (Q := Q) su ksu sg hsu o ho a
  intro K
  induction K with
  | zero => intro node hn hK; have := depth_lt T hn; omega
  | succ K ih =>
    intro node hn hK fuel hfuel par hpar st hsz hfresh t0
    obtain ⟨fuel, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    mvcgen [cp.Tree.full_tree_dp_dfs_rec, hO, hS]
    case inv1 =>
      exact ⇓⟨xs, b⟩ c => ⌜b.1 = op ∧ b.2.1 = sg ∧ SizesN n b.2.2 ∧
        b.2.2.1[node]! = fold m ((kidsIn par xs.prefix).map fun w => Dv g.adj m su n rt q dep w.toNat) ∧
        (b.2.2.2.1[node]!).toList = (kidsIn par xs.prefix).map (fun w => Dv g.adj m su n rt q dep w.toNat) ∧
        b.2.2.2.2.1[node]! = st.2.2.1[node]! ∧ b.2.2.2.2.2[node]! = st.2.2.2[node]! ∧
        (∀ x, x < n → (∃ w ∈ kidsIn par xs.prefix, Anc rt q w.toNat x) → FinX g.adj m su n rt q dep b.2.2 x) ∧
        (∀ x, x < n → x ≠ node → (∀ w ∈ kidsIn par xs.prefix, ¬ Anc rt q w.toNat x) → SameX st b.2.2 x) ∧
        c + Phi g.adj kop ksu n st.2.2.1 ≤ t0 + Phi g.adj kop ksu n b.2.2.2.2.1 + 1 + (2 + kop) * xs.prefix.length⌝
    case inv2 =>
      rename_i r _ _ _ _ _ _ _ _ _ _ c1 hA _ _ _
      exact ⇓⟨xs, Lc⟩ c => ⌜Lc.size = n ∧
        (Lc[node]!).toList = ((kidsIn par ((get g.adj node).toList.take xs.prefix.length)).map
          fun w => Dv g.adj m su n rt q dep w.toNat).scanl m.op m.e ∧
        (∀ x : Nat, x ≠ node → Lc[x]! = r.2.2.2.2.1[x]!) ∧ c ≤ c1 + ksu + 2 + (2 + kop) * xs.prefix.length⌝
    case inv3 =>
      rename_i r _ _ _ _ _ _ _ _ _ _ c1 hA _ _ _ rB c2 hB
      exact ⇓⟨xs, Rc⟩ c => ⌜Rc.size = n ∧
        (Rc[node]!).toList = ((kidsIn par ((get g.adj node).toList.drop
          ((get g.adj node).size - xs.prefix.length))).reverse.map
          fun w => Dv g.adj m su n rt q dep w.toNat).scanl m.op m.e ∧
        (∀ x : Nat, x ≠ node → Rc[x]! = r.2.2.2.2.2[x]!) ∧ c ≤ c2 + (2 + kop) * xs.prefix.length⌝
    case vc4.a => rename_i hA; exact hA.2.1
    case vc5.a => rename_i hA _ _ _ _ _ _ _ _ _ _ _; exact hA.1
    case vc9.a => rename_i hA _ _ _ _ _ _ _ _ _ _ _ _ _ _; exact hA.1
    case vc3.succ.pre =>
      have hns := (hfresh node hn (anc_refl T node))
      obtain ⟨s1, s2, s3, s4⟩ := hsz
      have hnd : node < st.1.size := by omega
      simp +zetaDelta only
      refine ⟨trivial, trivial, ⟨by simp [s1], s2, s3, s4⟩, ?_, ?_, trivial, trivial, by simp [kidsIn], ?_, by simp; omega⟩
      · show (set st.1 node m.e)[node]! = _
        rw [getElemBang_set _ _ _ _ (by simpa using hnd)]; simp [kidsIn, fold]
      · simp [kidsIn, hns.1]
      · intro x hx hxn _
        refine ⟨?_, rfl, rfl, rfl⟩
        show (set st.1 node m.e)[x]! = st.1[x]!
        rw [getElemBang_set _ _ _ _ (by simpa using hnd)]; simp [hxn]
    case vc2.step.isFalse =>
      rename_i pref cur suff hsplit b _ _ _ _ _ _ _ _ _ _ c hinv hcond
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hinv
      have hk : kidsIn par (pref ++ [cur]) = kidsIn par pref := by
        rw [kidsIn_append]; simp at hcond; simp [hcond]
      simp +zetaDelta only
      refine ⟨h1, h2, h3, ?_, ?_, h6, h7, ?_, ?_, ?_⟩
      · rw [hk]; exact h4
      · rw [hk]; exact h5
      · rw [hk]; exact h8
      · rw [hk]; exact h9
      · simp only [List.length_append, List.length_singleton, Nat.mul_add, Nat.mul_one] at h10 ⊢; omega
    case vc1.step.isTrue =>
      rename_i pref cur suff hsplit b _ _ _ _ _ _ _ _ _ _ c hinv hcond
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hinv
      obtain ⟨w, hw⟩ : ∃ w, Field.get (member := "to") (Value := Int) cur = w := ⟨_, rfl⟩
      have hrow : heads g.adj node = ((get g.adj (node : Int)).toList.map (Field.get (member := "to"))) := by
        simp [heads, get_eq]
      have hkidsall : kidsIn par (pref ++ cur :: suff) = kids rt q (heads g.adj) node := by
        rw [← hsplit, hpar, kidsIn_row]
      have hcond' : w ≠ par := by rw [← hw]; simpa using hcond
      have hwk : w ∈ kids rt q (heads g.adj) node := by
        rw [← hkidsall]; unfold kidsIn; simp only [List.mem_filter, List.mem_map]
        exact ⟨⟨cur, by simp, hw⟩, by simpa using hcond'⟩
      have hnd : (kids rt q (heads g.adj) node).Nodup := (HO.nodup node hn).filter _
      have hwnotin : w ∉ kidsIn par pref := by
        intro hin
        rw [← hkidsall] at hnd
        have e : kidsIn par (pref ++ cur :: suff) = kidsIn par pref ++ w :: kidsIn par suff := by
          simp only [kidsIn, List.map_append, List.map_cons, List.filter_append, List.filter_cons, hw]
          rw [if_pos (by simpa using hcond')]
        rw [e] at hnd
        exact (List.nodup_append.1 hnd).2.2 w hin w (by simp) rfl
      have hpref_k : ∀ w' ∈ kidsIn par pref, w' ∈ kids rt q (heads g.adj) node := by
        intro w' hw'; rw [← hkidsall]; unfold kidsIn at hw' ⊢
        simp only [List.mem_filter, List.mem_map, List.map_append, List.mem_append] at hw' ⊢
        obtain ⟨⟨e, he, rfl⟩, h⟩ := hw'; exact ⟨Or.inl ⟨e, he, rfl⟩, h⟩
      obtain ⟨w0, wn, wr, wq⟩ := (kid_iff T HO hn w).1 hwk
      have hdw := (kid_dep T HO hn hwk).2
      have hwi : ((w.toNat : Nat) : Int) = w := by omega
      have hparw : (node : Int) = parI rt q w.toNat := by simp [parI, wr, wq]
      have hfr : ∀ x, x < n → Anc rt q w.toNat x →
          b.2.2.2.1[x]! = #[] ∧ b.2.2.2.2.1[x]! = #[] ∧ b.2.2.2.2.2[x]! = #[] := by
        intro x hx hax
        have hxn : x ≠ node := by intro e; subst e; exact kid_not_anc T HO hn hwk hax
        have hS := h9 x hx hxn (fun w' hw' ha' => kids_disjoint T HO hn (hpref_k w' hw') hwk
          (fun e => hwnotin (e ▸ hw')) hx ha' hax)
        obtain ⟨_, e2, e3, e4⟩ := hS
        obtain ⟨f1, f2, f3⟩ := hfresh x hx (kid_anc T HO hn hwk hax)
        exact ⟨e2.trans f1, e3.trans f2, e4.trans f3⟩
      simp +zetaDelta only
      rw [h1, h2, hw, ← hwi]
      refine (Triple.iff.mp (wp_of_triple (fun t => by
        have := ih w.toNat wn (by omega) fuel (by omega) (node : Int) hparw b.2.2 h3 hfr t; exact this))) (c + 1) ?_
      intro r c' ⟨hr1, hr2, hsz', hfin, hsame, htick⟩
      refine wp_at c' ?_
      mvcgen [hO]
      have hwne : w.toNat ≠ node := by intro e; rw [e] at hdw; omega
      have hkn : ¬ Anc rt q w.toNat node := kid_not_anc T HO hn hwk
      obtain ⟨s1, s2, s3, s4⟩ := hsame node hn hkn
      have hDw := (hfin w.toNat wn (anc_refl T _)).1
      obtain ⟨z1, z2, z3, z4⟩ := hsz'
      have hk' : kidsIn par (pref ++ [cur]) = kidsIn par pref ++ [w] := by
        rw [kidsIn_append, hw, if_pos hcond']
      have hSn : ∀ x : Nat, x ≠ node → SameX r.2.2
          (set r.2.2.1 (node : Int) (m.op (get r.2.2.1 (node : Int)) (get r.2.2.1 ((w.toNat : Nat) : Int))),
            set r.2.2.2.1 (node : Int) ((get r.2.2.2.1 (node : Int)).push
              (get (set r.2.2.1 (node : Int) (m.op (get r.2.2.1 (node : Int)) (get r.2.2.1 ((w.toNat : Nat) : Int))))
                ((w.toNat : Nat) : Int))), r.2.2.2.2.1, r.2.2.2.2.2) x := by
        intro x hx
        exact ⟨bang_set_ne _ _ _ _ hx, bang_set_ne _ _ _ _ hx, rfl, rfl⟩
      refine ⟨hr1, hr2, ⟨by simp [z1], by simp [z2], z3, z4⟩, ?_, ?_, by rw [s3, h6], by rw [s4, h7], ?_, ?_, ?_⟩
      · rw [bang_set_eq _ _ _ (by omega), get_natCast, get_natCast, s1, h4, hDw, hk', List.map_append,
          List.map_cons, List.map_nil, fold_snoc]
      · rw [bang_set_eq _ _ _ (by omega), get_natCast, get_natCast, bang_set_ne _ _ _ _ hwne, s2, hDw,
          Array.toList_push, h5, hk', List.map_append, List.map_cons, List.map_nil]
      · intro x hx ⟨w', hw', hax⟩
        rw [hk'] at hw'
        have hxn : x ≠ node := by
          intro e; subst e
          rcases List.mem_append.1 hw' with h | h
          · exact kid_not_anc T HO hn (hpref_k w' h) hax
          · simp at h; subst h; exact hkn hax
        refine fin_same ?_ (hSn x hxn)
        rcases List.mem_append.1 hw' with h | h
        · have hnw : ¬ Anc rt q w.toNat x := fun hwx =>
            kids_disjoint T HO hn (hpref_k w' h) hwk (fun e => hwnotin (e ▸ h)) hx hax hwx
          exact fin_same (h8 x hx ⟨w', h, hax⟩) (hsame x hx hnw)
        · simp at h; subst h; exact hfin x hx hax
      · intro x hx hxn hnot
        rw [hk'] at hnot
        have hnw : ¬ Anc rt q w.toNat x := hnot w (by simp)
        exact same_trans (same_trans (h9 x hx hxn (fun w' h' => hnot w' (List.mem_append_left _ h')))
          (hsame x hx hnw)) (hSn x hxn)
      · simp only [List.length_append, List.length_singleton, Nat.mul_add, Nat.mul_one] at h10 ⊢
        rename_i hc''
        omega
    case vc8.succ.post.success.pre =>
      rename_i rA _ _ _ _ _ _ _ _ _ _ c1 hA _ _ _
      obtain ⟨h1, h2, ⟨z1, z2, z3, z4⟩, h4, h5, h6, h7, h8, h9, h10⟩ := hA
      have hL0 : rA.2.2.2.2.1[node]! = #[] := by rw [h6]; exact (hfresh node hn (anc_refl T node)).2.1
      simp +zetaDelta only
      refine ⟨by simp [z3], ?_, fun x hx => bang_set_ne _ _ _ _ hx, by simp⟩
      rw [bang_set_eq _ _ _ (by omega), get_natCast, hL0]; simp [kidsIn]
    case vc6.step.isTrue =>
      rename_i rA _ _ _ _ _ _ _ _ _ _ c1 hA _ _ _ pref cur suff hsplit b c hinv hcond _
      obtain ⟨h1, h2, ⟨z1, z2, z3, z4⟩, h4, h5, h6, h7, h8, h9, h10⟩ := hA
      obtain ⟨y1, y2, y3, y4⟩ := hinv
      have hcur := range_cursor hsplit
      have hlt := range_prefix_length hsplit
      simp only [zero_add] at hcur
      simp only at y1 y2 y3 y4
      set row := (get g.adj (node : Int)).toList with hrow
      have hrl : row.length = (get g.adj (node : Int)).size := by simp [row]
      have hk : pref.length < row.length := by
        rw [hrl]; simp +zetaDelta [size] at hlt; rw [get_natCast]; omega
      set wE := (get g.adj (node : Int))[pref.length]! with hwEdef
      have hwE : row[pref.length]? = some wE := by
        rw [List.getElem?_eq_getElem hk]; simp only [row, Array.getElem_toList, wE]
        rw [getElem!_pos _ _ (by rw [← hrl]; exact hk)]
      have hget : get (get g.adj (node : Int)) cur = wE := by
        rw [get_eq, hcur]; simp only [Int.toNat_natCast, wE]
      obtain ⟨w, hw⟩ : ∃ w, Field.get (member := "to") (Value := Int) wE = w := ⟨_, rfl⟩
      have hcond' : w ≠ par := by
        rw [← hw, ← hget]; have := hcond; simp +zetaDelta only [decide_eq_true_eq] at this; exact this
      have htake : row.take (pref.length + 1) = row.take pref.length ++ [wE] := by
        rw [List.take_add_one, hwE]; rfl
      have hk' : kidsIn par (row.take (pref.length + 1)) = kidsIn par (row.take pref.length) ++ [w] := by
        rw [htake, kidsIn_append, hw, if_pos hcond']
      -- `w` is a child, final after the first loop
      have hwk : w ∈ kids rt q (heads g.adj) node := by
        rw [← kidsIn_row, ← hpar]; unfold kidsIn; simp only [List.mem_filter, List.mem_map]
        exact ⟨⟨wE, List.mem_of_getElem? hwE, hw⟩, by simpa using hcond'⟩
      obtain ⟨w0, wn, wr, wq⟩ := (kid_iff T HO hn w).1 hwk
      have hdw := (kid_dep T HO hn hwk).2
      have hwne : w.toNat ≠ node := by intro e; rw [e] at hdw; omega
      simp +zetaDelta only at h8
      have hfinw := (h8 w.toNat wn ⟨w, by rw [hpar, kidsIn_row]; exact hwk, anc_refl T _⟩).1
      have hdpw : get (set rA.2.2.1 (node : Int) (su (get rA.2.2.1 (node : Int)))) w = Dv g.adj m su n rt q dep w.toNat := by
        show (set rA.2.2.1 (node : Int) (su (get rA.2.2.1 (node : Int))))[w.toNat]! = _
        rw [bang_set_ne _ _ _ _ hwne, hfinw]
      obtain ⟨Lp, hLp⟩ := scanl_last m.op ((kidsIn par (row.take pref.length)).map
        fun w => Dv g.adj m su n rt q dep w.toNat) m.e
      have hback : back (get b (node : Int)) = fold m ((kidsIn par (row.take pref.length)).map
          fun w => Dv g.adj m su n rt q dep w.toNat) := by
        apply back_of_toList _ Lp; rw [get_natCast, y2, hLp]; rfl
      simp +zetaDelta only
      rw [hget, hw, hback, hdpw]
      refine ⟨by simp [y1], ?_, fun x hx => by rw [bang_set_ne _ _ _ _ hx]; exact y3 x hx, ?_⟩
      · rw [bang_set_eq _ _ _ (by omega), Array.toList_push, get_natCast, y2]
        simp only [List.length_append, List.length_singleton]
        rw [hk', List.map_append, List.map_cons, List.map_nil, scanl_snoc]; rfl
      · simp only [List.length_append, List.length_singleton, Nat.mul_add, Nat.mul_one] at y4 ⊢
        rename_i hcc
        omega
    case vc7.step.isFalse =>
      rename_i rA _ _ _ _ _ _ _ _ _ _ c1 hA _ _ _ pref cur suff hsplit b c hinv hcond
      obtain ⟨y1, y2, y3, y4⟩ := hinv
      have hcur := range_cursor hsplit
      have hlt := range_prefix_length hsplit
      simp only [zero_add] at hcur
      simp only at y1 y2 y3 y4
      set row := (get g.adj (node : Int)).toList with hrow
      have hrl : row.length = (get g.adj (node : Int)).size := by simp [row]
      have hk : pref.length < row.length := by
        rw [hrl]; simp +zetaDelta [size] at hlt; rw [get_natCast]; omega
      set wE := (get g.adj (node : Int))[pref.length]! with hwEdef
      have hwE : row[pref.length]? = some wE := by
        rw [List.getElem?_eq_getElem hk]; simp only [row, Array.getElem_toList, wE]
        rw [getElem!_pos _ _ (by rw [← hrl]; exact hk)]
      have hget : get (get g.adj (node : Int)) cur = wE := by
        rw [get_eq, hcur]; simp only [Int.toNat_natCast, wE]
      have hcond' : Field.get (member := "to") (Value := Int) wE = par := by
        rw [← hget]; have := hcond; simp +zetaDelta only [decide_eq_true_eq, not_not] at this; exact this
      have hk' : kidsIn par (row.take (pref.length + 1)) = kidsIn par (row.take pref.length) := by
        rw [List.take_add_one, hwE]; simp only [Option.toList_some]; rw [kidsIn_append, if_neg (by simpa using hcond')]
        simp
      refine ⟨y1, ?_, y3, by simp only [List.length_append, List.length_singleton, Nat.mul_add, Nat.mul_one] at y4 ⊢; omega⟩
      simp only [List.length_append, List.length_singleton]; rw [hk']; exact y2
    case vc12.succ.post.success.post.success.pre =>
      rename_i rA _ _ _ _ _ _ _ _ _ _ c1 hA _ _ _ rB c2 hB
      obtain ⟨h1, h2, ⟨z1, z2, z3, z4⟩, h4, h5, h6, h7, h8, h9, h10⟩ := hA
      have hR0 : rA.2.2.2.2.2[node]! = #[] := by rw [h7]; exact (hfresh node hn (anc_refl T node)).2.2
      simp +zetaDelta only
      refine ⟨by simp [z4], ?_, fun x hx => bang_set_ne _ _ _ _ hx, by simp⟩
      rw [bang_set_eq _ _ _ (by omega), get_natCast, hR0]
      have hd : (get g.adj (node : Int)).toList.drop (get g.adj (node : Int)).size = [] :=
        List.drop_eq_nil_of_le (by simp)
      have hk0 : kidsIn par ([] : List E) = [] := by simp [kidsIn]
      simp only [List.length_nil, Nat.sub_zero, hd, hk0]; simp
    case vc10.step.isTrue =>
      rename_i rA _ _ _ _ _ _ _ _ _ _ c1 hA _ _ _ rB c2 hB pref cur suff hsplit b c hinv hcond _
      obtain ⟨h1, h2, ⟨z1, z2, z3, z4⟩, h4, h5, h6, h7, h8, h9, h10⟩ := hA
      obtain ⟨y1, y2, y3, y4⟩ := hinv
      obtain ⟨hcur, hlt⟩ := rangeDown_cursor hsplit
      simp only at y1 y2 y3 y4
      set row := (get g.adj (node : Int)).toList with hrow
      have hrl : row.length = (get g.adj (node : Int)).size := by simp [row]
      set deg := (get g.adj (node : Int)).size with hdeg
      have hk : pref.length < deg := by simp +zetaDelta [size] at hlt; rw [get_natCast] at *; omega
      set j := deg - 1 - pref.length with hj
      have hcj : cur = (j : Int) := by simp +zetaDelta [size] at hcur; rw [get_natCast] at *; omega
      set wE := (get g.adj (node : Int))[j]! with hwEdef
      have hjl : j < row.length := by rw [hrl]; omega
      have hdrop : row.drop (deg - (pref.length + 1)) = wE :: row.drop (deg - pref.length) := by
        rw [show deg - (pref.length + 1) = j by omega, List.drop_eq_getElem_cons hjl,
          show deg - pref.length = j + 1 by omega]
        congr 1; simp only [row, Array.getElem_toList, wE]; rw [getElem!_pos _ _ (by omega)]
      have hget : get (get g.adj (node : Int)) cur = wE := by rw [get_eq, hcj]; simp [wE]
      obtain ⟨w, hw⟩ : ∃ w, Field.get (member := "to") (Value := Int) wE = w := ⟨_, rfl⟩
      have hcond' : w ≠ par := by
        rw [← hw, ← hget]; have := hcond; simp +zetaDelta only [decide_eq_true_eq] at this; exact this
      have hk' : kidsIn par (row.drop (deg - (pref.length + 1))) = w :: kidsIn par (row.drop (deg - pref.length)) := by
        rw [hdrop]; simp only [kidsIn, List.map_cons, List.filter_cons, hw]; rw [if_pos (by simpa using hcond')]
      have hwk : w ∈ kids rt q (heads g.adj) node := by
        rw [← kidsIn_row, ← hpar]; unfold kidsIn; simp only [List.mem_filter, List.mem_map]
        refine ⟨⟨wE, ?_, hw⟩, by simpa using hcond'⟩
        have : wE = row[j] := by
          simp only [wE, row, Array.getElem_toList]; rw [getElem!_pos _ _ (by omega)]
        rw [this]; exact List.getElem_mem _
      obtain ⟨w0, wn, wr, wq⟩ := (kid_iff T HO hn w).1 hwk
      have hdw := (kid_dep T HO hn hwk).2
      have hwne : w.toNat ≠ node := by intro e; rw [e] at hdw; omega
      simp +zetaDelta only at h8
      have hfinw := (h8 w.toNat wn ⟨w, by rw [hpar, kidsIn_row]; exact hwk, anc_refl T _⟩).1
      have hdpw : get (set rA.2.2.1 (node : Int) (su (get rA.2.2.1 (node : Int)))) w = Dv g.adj m su n rt q dep w.toNat := by
        show (set rA.2.2.1 (node : Int) (su (get rA.2.2.1 (node : Int))))[w.toNat]! = _
        rw [bang_set_ne _ _ _ _ hwne, hfinw]
      obtain ⟨Lp, hLp⟩ := scanl_last m.op ((kidsIn par (row.drop (deg - pref.length))).reverse.map
        fun w => Dv g.adj m su n rt q dep w.toNat) m.e
      have hback : back (get b (node : Int)) = fold m ((kidsIn par (row.drop (deg - pref.length))).reverse.map
          fun w => Dv g.adj m su n rt q dep w.toNat) := by
        apply back_of_toList _ Lp; rw [get_natCast, y2, hLp]; rfl
      simp +zetaDelta only
      rw [hget, hw, hback, hdpw]
      refine ⟨by simp [y1], ?_, fun x hx => by rw [bang_set_ne _ _ _ _ hx]; exact y3 x hx, ?_⟩
      · rw [bang_set_eq _ _ _ (by omega), Array.toList_push, get_natCast, y2]
        simp only [List.length_append, List.length_singleton]
        rw [hk', List.reverse_cons, List.map_append, List.map_cons, List.map_nil, scanl_snoc]; rfl
      · simp only [List.length_append, List.length_singleton, Nat.mul_add, Nat.mul_one] at y4 ⊢
        rename_i hcc
        omega
    case vc11.step.isFalse =>
      rename_i rA _ _ _ _ _ _ _ _ _ _ c1 hA _ _ _ rB c2 hB pref cur suff hsplit b c hinv hcond
      obtain ⟨y1, y2, y3, y4⟩ := hinv
      obtain ⟨hcur, hlt⟩ := rangeDown_cursor hsplit
      simp only at y1 y2 y3 y4
      set row := (get g.adj (node : Int)).toList with hrow
      have hrl : row.length = (get g.adj (node : Int)).size := by simp [row]
      set deg := (get g.adj (node : Int)).size with hdeg
      have hk : pref.length < deg := by simp +zetaDelta [size] at hlt; rw [get_natCast] at *; omega
      set j := deg - 1 - pref.length with hj
      have hcj : cur = (j : Int) := by simp +zetaDelta [size] at hcur; rw [get_natCast] at *; omega
      set wE := (get g.adj (node : Int))[j]! with hwEdef
      have hjl : j < row.length := by rw [hrl]; omega
      have hdrop : row.drop (deg - (pref.length + 1)) = wE :: row.drop (deg - pref.length) := by
        rw [show deg - (pref.length + 1) = j by omega, List.drop_eq_getElem_cons hjl,
          show deg - pref.length = j + 1 by omega]
        congr 1; simp only [row, Array.getElem_toList, wE]; rw [getElem!_pos _ _ (by omega)]
      have hget : get (get g.adj (node : Int)) cur = wE := by rw [get_eq, hcj]; simp [wE]
      have hcond' : Field.get (member := "to") (Value := Int) wE = par := by
        rw [← hget]; have := hcond; simp +zetaDelta only [decide_eq_true_eq, not_not] at this; exact this
      have hk' : kidsIn par (row.drop (deg - (pref.length + 1))) = kidsIn par (row.drop (deg - pref.length)) := by
        rw [hdrop]; simp only [kidsIn, List.map_cons, List.filter_cons, hcond']; simp
      refine ⟨y1, ?_, y3, by simp only [List.length_append, List.length_singleton, Nat.mul_add, Nat.mul_one] at y4 ⊢; omega⟩
      simp only [List.length_append, List.length_singleton]; rw [hk']; exact y2
    case vc13.succ.post.success.post.success.post.success =>
      rename_i rA _ _ _ _ _ _ _ _ _ _ c1 hA _ _ _ rB c2 hB rC c3 hC
      obtain ⟨h1, h2, ⟨z1, z2, z3, z4⟩, h4, h5, h6, h7, h8, h9, h10⟩ := hA
      obtain ⟨b1, b2, b3, b4⟩ := hB
      obtain ⟨d1, d2, d3, d4⟩ := hC
      simp +zetaDelta only at h4 h5 h8 h9 h10 b2 b4 d2 d4
      set row := (get g.adj (node : Int)).toList with hrow
      have hkall : kidsIn par row = kids rt q (heads g.adj) node := by rw [hpar, kidsIn_row]
      have hlen : (range 0 (size (get g.adj (node : Int)))).length = (get g.adj (node : Int)).size := by
        rw [range_length]; simp [size]
      have hlenD : (rangeDown 0 (size (get g.adj (node : Int)) - 1)).length = (get g.adj (node : Int)).size := by
        simp [rangeDown, size]
      rw [hlen] at b2 b4; rw [hlenD] at d2 d4
      have htake : row.take (get g.adj (node : Int)).size = row := List.take_of_length_le (by simp [row])
      have hdrop0 : row.drop ((get g.adj (node : Int)).size - (get g.adj (node : Int)).size) = row := by simp
      rw [htake, hkall] at b2; rw [hdrop0, hkall] at d2
      rw [hkall] at h4 h5 h8 h9
      have hlenrow : (get g.adj (node : Int)).toList.length = (heads g.adj node).length := by simp [heads, get_eq]
      have hL0 : rA.2.2.2.2.1[node]! = #[] := by rw [h6]; exact (hfresh node hn (anc_refl T node)).2.1
      simp +zetaDelta only
      refine ⟨h1, h2, ⟨by simp [z1], z2, b1, d1⟩, ?_, ?_, ?_⟩
      · intro x hx hax
        by_cases hxn : x = node
        · subst hxn
          refine ⟨?_, h5, b2, ?_⟩
          · rw [bang_set_eq _ _ _ (by omega), get_natCast, h4]
            unfold Dv; rw [D'_eq m su T HO hx]
          · show (rC[x]!).toList = _
            rw [d2]; simp [rights, kv, List.map_reverse]
        · obtain ⟨w, hwk, hwx⟩ := below_kid T HO hn hx hax hxn
          refine fin_same (h8 x hx ⟨w, hwk, hwx⟩) ⟨bang_set_ne _ _ _ _ hxn, rfl, b3 x hxn, d3 x hxn⟩
      · intro x hx hnot
        have hxn : x ≠ node := by intro e; subst e; exact hnot (anc_refl T x)
        have hS := h9 x hx hxn (fun w hw hwx => hnot (kid_anc T HO hn hw hwx))
        exact same_trans hS ⟨bang_set_ne _ _ _ _ hxn, rfl, b3 x hxn, d3 x hxn⟩
      · have hne : (rB[node]!).size ≠ 0 := by
          intro h; have := congrArg List.length b2; simp at this; rw [h] at this
          rw [Array.length_toList] at this; omega
        have hP := Phi_node (adj := g.adj) (kop := kop) (ksu := ksu) (L := rA.2.2.2.2.1) (L' := rB) hn
          (fun x hx => b3 x hx) (by rw [hL0]; rfl) hne
        rw [hP]
        unfold Wc
        rw [← hlenrow]
        simp only [Array.length_toList] at *
        rename_i hc3
        rw [Nat.mul_assoc]
        generalize (2 + kop) * (get g.adj (node : Int)).size = X at *
        omega
    all_goals (first | trivial | simp)
end

end Proofs.Cpp.Tree
