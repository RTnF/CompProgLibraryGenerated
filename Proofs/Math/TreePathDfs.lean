import Proofs.Math.TreeDfs
import Proofs.Math.TreeMetric

/-! # The depth-first search of `Tree::path` (library/tree/tree.hpp) on any graph

The state is the stack and `path_parent` (`-1` for an undiscovered vertex). `relaxQ` is one edge of the inner loop
(an undiscovered head gets the popped vertex as parent and is pushed). The invariant `QInv` holds after every edge
(`relaxQ_inv`) and every pop of a vertex other than the target (`popQ_inv`); a ghost depth `dg` decreases along the
parents. `G v` is the list of the heads of the edges out of `v`. -/

namespace Proofs.TreePathDfs

open Proofs.Cpp Proofs.TreeDfs

abbrev QSt := List Int × Array Int

def relaxQ (node : Int) (st : QSt) (w : Int) : QSt :=
  if decide (get st.2 w = -1) then (w :: st.1, set st.2 w node) else st

/-- The invariant of the search from `f` towards `t`: popped vertices `pl`, scanned edges `cl`, ghost depths `dg`. -/
structure QInv (n f t : Nat) (G : Nat → List Int) (cl : Nat → List Int) (st : QSt) (pl : List Nat) (dg : Nat → Nat) :
    Prop where
  sz : st.2.size = n
  pf : st.2[f]! = f
  disc : ∀ x, x < n → (st.2[x]! ≠ -1 ↔ (x ∈ pl ∨ (x : Int) ∈ st.1))
  plnd : pl.Nodup
  pllt : ∀ x ∈ pl, x < n
  stk : ∀ q ∈ st.1, 0 ≤ q ∧ q < n ∧ q.toNat ∉ pl
  stnd : st.1.Nodup
  tree : ∀ x, x < n → st.2[x]! ≠ -1 → x ≠ f →
    0 ≤ st.2[x]! ∧ st.2[x]!.toNat ∈ pl ∧ (x : Int) ∈ G st.2[x]!.toNat ∧ dg x = dg st.2[x]!.toNat + 1
  closed : ∀ x ∈ pl, ∀ w ∈ cl x, st.2[w.toNat]! ≠ -1
  tnot : t ∉ pl

variable {n f t : Nat} {G : Nat → List Int}

theorem relaxQ_inv {cl : Nat → List Int} {st : QSt} {pl : List Nat} {dg : Nat → Nat} {node : Nat}
    (hG : ∀ x, x < n → ∀ w ∈ G x, 0 ≤ w ∧ w < n) (I : QInv n f t G cl st pl dg) (hnode : node ∈ pl)
    {w : Int} (hw : w ∈ G node) :
    ∃ dg', QInv n f t G (fun x => if x = node then cl node ++ [w] else cl x) (relaxQ node st w) pl dg' := by
  have hnn := I.pllt node hnode
  obtain ⟨hw0, hwn⟩ := hG node hnn w hw
  set k := w.toNat with hk
  have hkn : k < n := by omega
  have hkw : (k : Int) = w := by omega
  have hks : k < st.2.size := by rw [I.sz]; exact hkn
  by_cases hv : st.2[k]! = -1
  · -- a new vertex: parent `node`, depth one more
    have hr : relaxQ node st w = (w :: st.1, set st.2 w node) := by
      unfold relaxQ; rw [if_pos]; simp [get_eq, ← hk, hv]
    rw [hr]
    have rP : ∀ x : Nat, (set st.2 w (node : Int))[x]! = if x = k then (node : Int) else st.2[x]! := by
      intro x; rw [bang_set _ _ _ _ (by rw [← hk]; exact hks)]
    have hkf : k ≠ f := by intro h; rw [h, I.pf] at hv; omega
    have hkpl : k ∉ pl := fun h => by have := (I.disc k hkn).2 (Or.inl h); exact this hv
    have hks' : w ∉ st.1 := fun h => by have := (I.disc k hkn).2 (Or.inr (by rw [hkw]; exact h)); exact this hv
    have hkn' : k ≠ node := fun h => hkpl (h ▸ hnode)
    have hmono : ∀ x : Nat, st.2[x]! ≠ -1 → (set st.2 w (node : Int))[x]! ≠ -1 := by
      intro x hx; rw [rP]; split
      · omega
      · exact hx
    refine ⟨fun x => if x = k then dg node + 1 else dg x,
      { sz := by rw [size_set]; exact I.sz
        pf := by simp only; rw [rP, if_neg (Ne.symm hkf)]; exact I.pf
        disc := ?_, plnd := I.plnd, pllt := I.pllt, stk := ?_, stnd := ?_, tree := ?_, closed := ?_
        tnot := I.tnot }⟩
    · intro x hx
      simp only [List.mem_cons]
      rw [rP]
      by_cases hxk : x = k
      · subst hxk; simp only [if_true]; constructor
        · intro _; exact Or.inr (Or.inl hkw)
        · intro _; omega
      · rw [if_neg hxk, I.disc x hx]
        constructor
        · rintro (h | h)
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
        · rintro (h | h | h)
          · exact Or.inl h
          · exact absurd (by omega) hxk
          · exact Or.inr h
    · intro q hq
      rcases List.mem_cons.1 hq with rfl | hq
      · exact ⟨hw0, hwn, hkpl⟩
      · exact I.stk q hq
    · exact List.nodup_cons.2 ⟨hks', I.stnd⟩
    · intro x hx hvx hxf
      simp only at hvx ⊢
      rw [rP] at hvx ⊢
      by_cases hxk : x = k
      · subst hxk
        simp only [if_true, Int.toNat_natCast]
        refine ⟨by omega, hnode, by rw [hkw]; exact hw, ?_⟩
        rw [if_neg (Ne.symm hkn')]
      · rw [if_neg hxk] at hvx ⊢
        obtain ⟨h1, h2, h3, h4⟩ := I.tree x hx hvx hxf
        have hpk : st.2[x]!.toNat ≠ k := fun h => hkpl (h ▸ h2)
        simp only [if_neg hxk, if_neg hpk]
        exact ⟨h1, h2, h3, h4⟩
    · intro x hx w' hw'
      by_cases hxn : x = node
      · subst hxn
        have h' : w' ∈ cl x ∨ w' = w := by simpa using hw'
        rcases h' with h' | h'
        · exact hmono _ (I.closed _ hx w' h')
        · subst h'; simp only; rw [rP, if_pos rfl]; omega
      · simp only [hxn, if_false] at hw'; exact hmono _ (I.closed x hx w' hw')
  · have hr : relaxQ node st w = st := by
      unfold relaxQ; rw [if_neg]; simp [get_eq, ← hk, hv]
    rw [hr]
    refine ⟨dg, { I with closed := ?_ }⟩
    intro x hx w' hw'
    by_cases hxn : x = node
    · subst hxn
      have h' : w' ∈ cl x ∨ w' = w := by simpa using hw'
      rcases h' with h' | h'
      · exact I.closed _ hx w' h'
      · subst h'; exact hv
    · simp only [hxn, if_false] at hw'; exact I.closed x hx w' hw'

theorem relaxQ_len (node : Int) (st : QSt) (w : Int) : (relaxQ node st w).1.length ≤ st.1.length + 1 := by
  unfold relaxQ; split <;> simp

theorem fold_relaxQ (hG : ∀ x, x < n → ∀ w ∈ G x, 0 ≤ w ∧ w < n) {node : Nat} :
    ∀ (es : List Int) (cl : Nat → List Int) (st : QSt) (pl : List Nat) (dg : Nat → Nat),
      (∀ w ∈ es, w ∈ G node) → QInv n f t G cl st pl dg → node ∈ pl →
      ∃ dg', QInv n f t G (fun x => if x = node then cl node ++ es else cl x) (es.foldl (relaxQ node) st) pl dg' ∧
        (es.foldl (relaxQ node) st).1.length ≤ st.1.length + es.length := by
  intro es
  induction es with
  | nil =>
    intro cl st pl dg _ I _
    refine ⟨dg, ?_, by simp⟩
    have : (fun x => if x = node then cl node ++ [] else cl x) = cl := by funext x; split <;> simp_all
    simp only [List.foldl_nil]; rw [this]; exact I
  | cons w es ih =>
    intro cl st pl dg hes I hnode
    obtain ⟨dg1, I1⟩ := relaxQ_inv hG I hnode (hes w List.mem_cons_self)
    obtain ⟨dg2, J, hL⟩ := ih _ _ _ _ (fun w' h => hes w' (List.mem_cons_of_mem _ h)) I1 hnode
    have hcl : (fun x => if x = node then (if node = node then cl node ++ [w] else cl node) ++ es
        else if x = node then cl node ++ [w] else cl x) = (fun x => if x = node then cl node ++ w :: es else cl x) := by
      funext x; split <;> simp_all
    rw [hcl] at J
    refine ⟨dg2, J, ?_⟩
    have := relaxQ_len (node : Int) st w
    rw [List.foldl_cons]; simp only [List.length_cons]; omega

/-- The pop of the top `q ≠ t` and the scan of its edges. -/
theorem popQ_inv (hG : ∀ x, x < n → ∀ w ∈ G x, 0 ≤ w ∧ w < n) {st : QSt} {pl : List Nat} {dg : Nat → Nat}
    {q : Int} {tail : List Int} (I : QInv n f t G G st pl dg) (hS : st.1 = q :: tail) (hqt : q ≠ t) :
    ∃ dg', QInv n f t G G ((G q.toNat).foldl (relaxQ q) (tail, st.2)) (pl ++ [q.toNat]) dg' ∧
      ((G q.toNat).foldl (relaxQ q) (tail, st.2)).1.length ≤ tail.length + (G q.toNat).length ∧
      q.toNat < n ∧ q.toNat ∉ pl := by
  have hq : q ∈ st.1 := by rw [hS]; exact List.mem_cons_self
  obtain ⟨hq0, hqn, hqpl⟩ := I.stk q hq
  have hnode : q.toNat < n := by omega
  have hqi : ((q.toNat : Nat) : Int) = q := by omega
  have hnd := I.stnd; rw [hS, List.nodup_cons] at hnd
  have I0 : QInv n f t G (fun x => if x = q.toNat then [] else G x) (tail, st.2) (pl ++ [q.toNat]) dg :=
    { sz := I.sz, pf := I.pf
      disc := by
        intro x hx
        rw [I.disc x hx, hS]
        simp only [List.mem_append, List.mem_singleton, List.mem_cons]
        constructor
        · rintro (h | h | h)
          · exact Or.inl (Or.inl h)
          · exact Or.inl (Or.inr (by omega))
          · exact Or.inr h
        · rintro ((h | h) | h)
          · exact Or.inl h
          · have h' : x = q.toNat := by simpa using h
            exact Or.inr (Or.inl (by rw [h', hqi]))
          · exact Or.inr (Or.inr h)
      plnd := List.nodup_append.2 ⟨I.plnd, List.nodup_singleton _, by
        intro a ha b hb; simp at hb; subst hb; intro h; subst h; exact hqpl ha⟩
      pllt := by
        intro x hx; rcases List.mem_append.1 hx with h | h
        · exact I.pllt x h
        · simp at h; rw [h]; exact hnode
      stk := by
        intro q' hq'
        obtain ⟨h1, h2, h3⟩ := I.stk q' (by rw [hS]; exact List.mem_cons_of_mem _ hq')
        refine ⟨h1, h2, ?_⟩
        simp only [List.mem_append, List.mem_singleton, not_or]
        exact ⟨h3, fun h => hnd.1 (by rw [show q = q' by omega]; exact hq')⟩
      stnd := hnd.2
      tree := fun x hx hv hxf => by
        obtain ⟨h1, h2, h3, h4⟩ := I.tree x hx hv hxf
        exact ⟨h1, List.mem_append_left _ h2, h3, h4⟩
      closed := by
        intro x hx w hw
        by_cases hxn : x = q.toNat
        · simp [hxn] at hw
        · simp only [hxn, if_false] at hw
          rcases List.mem_append.1 hx with h | h
          · exact I.closed x h w hw
          · simp at h; exact absurd h hxn
      tnot := by
        simp only [List.mem_append, List.mem_singleton, not_or]
        exact ⟨I.tnot, fun h => hqt (by rw [← hqi, h])⟩ }
  obtain ⟨dg', J, hL⟩ := fold_relaxQ hG (G q.toNat) _ _ _ _ (fun _ h => h) I0 (by simp)
  have hcl : (fun x => if x = q.toNat then (if q.toNat = q.toNat then [] else G q.toNat) ++ G q.toNat
      else if x = q.toNat then [] else G x) = G := by funext x; split <;> simp_all
  rw [hcl] at J
  have hfold : (G q.toNat).foldl (relaxQ q) (tail, st.2) = (G q.toNat).foldl (relaxQ (q.toNat : Int)) (tail, st.2) := by
    rw [hqi]
  rw [hfold]
  exact ⟨dg', J, by simpa using hL, hnode, hqpl⟩

/-- The search state before the loop. -/
theorem initQ (hf : f < n) (ht : t < n) :
    QInv n f t G G ([(f : Int)], set (replicate (n : Int) (-1)) (f : Int) (f : Int)) [] (fun _ => 0) := by
  have hsz : (replicate (n : Int) (-1 : Int)).size = n := by simp [replicate]
  have rP : ∀ x : Nat, (set (replicate (n : Int) (-1 : Int)) (f : Int) (f : Int))[x]! = if x = f then (f : Int) else
      (if x < n then -1 else 0) := by
    intro x; rw [bang_set _ _ _ _ (by rw [hsz]; simpa using hf)]
    simp only [Int.toNat_natCast, replicate, rep_bang]; split <;> rfl
  refine
    { sz := by rw [size_set, hsz]
      pf := by rw [rP, if_pos rfl]
      disc := ?_
      plnd := List.nodup_nil
      pllt := by simp
      stk := ?_
      stnd := List.nodup_singleton _
      tree := ?_
      closed := by simp
      tnot := by simp }
  · intro x hx; rw [rP]
    by_cases hxf : x = f
    · subst hxf; simp
    · simp [hxf, hx] <;> omega
  · intro q hq; simp at hq; subst hq; simp; omega
  · intro x hx hv hxf; rw [rP, if_neg hxf, if_pos hx] at hv; exact absurd rfl hv

/-- The measure of the outer loop. -/
def muQ (st : QSt) : Nat := 2 * st.2.count (-1) + st.1.length

theorem relaxQ_mu (node : Int) (st : QSt) (w : Int) (hw0 : 0 ≤ w) (hws : w.toNat < st.2.size) (hnode : 0 ≤ node) :
    muQ (relaxQ node st w) ≤ muQ st ∧ (relaxQ node st w).2.size = st.2.size := by
  unfold relaxQ
  split
  · rename_i hv
    have hv' : st.2[w.toNat]! = -1 := by have := of_decide_eq_true hv; simpa [get_eq] using this
    have hv'' : st.2[w.toNat] = -1 := by rw [getElem!_pos st.2 w.toNat hws] at hv'; exact hv'
    have hset : set st.2 w node = st.2.set w.toNat node hws := by
      simp only [Proofs.Cpp.set, Array.set!_eq_setIfInBounds, Array.setIfInBounds]; rw [dif_pos hws]
    have hpos : 0 < st.2.count (-1) := by rw [Array.count_pos_iff]; exact Array.mem_of_getElem hv''
    have hc := Array.count_set (xs := st.2) (a := node) (b := -1) hws
    rw [hv''] at hc
    have hne : (node == -1) = false := by simp; omega
    simp only [beq_self_eq_true, ite_true, hne, Bool.false_eq_true, ite_false] at hc
    refine ⟨?_, by simp⟩
    simp only [muQ, List.length_cons]; rw [hset, hc]; omega
  · exact ⟨le_refl _, rfl⟩

theorem fold_muQ (node : Int) (hnode : 0 ≤ node) {n : Nat} :
    ∀ (es : List Int) (st : QSt), st.2.size = n → (∀ w ∈ es, 0 ≤ w ∧ w < n) →
      muQ (es.foldl (relaxQ node) st) ≤ muQ st := by
  intro es
  induction es with
  | nil => intro st _ _; exact le_refl _
  | cons w es ih =>
    intro st hs he
    obtain ⟨he0, he1⟩ := he w List.mem_cons_self
    obtain ⟨m1, m2⟩ := relaxQ_mu node st w he0 (by omega) hnode
    rw [List.foldl_cons]
    exact le_trans (ih _ (by rw [m2, hs]) (fun e' h => he e' (List.mem_cons_of_mem _ h))) m1

theorem stack_lenQ {cl : Nat → List Int} {st : QSt} {pl : List Nat} {dg : Nat → Nat}
    (I : QInv n f t G cl st pl dg) : st.1.length ≤ n := by
  have hsub : st.1 ⊆ (List.range n).map (fun k : Nat => (k : Int)) := by
    intro x hx
    obtain ⟨h0, h1, _⟩ := I.stk x hx
    exact List.mem_map.2 ⟨x.toNat, List.mem_range.2 (by omega), by omega⟩
  have := List.Nodup.length_le_of_subset I.stnd hsub
  simpa using this

/-- With an empty stack the popped vertices are closed under the edges; a reachable target was popped. -/
theorem no_break {st : QSt} {pl : List Nat} {dg : Nat → Nat} (hf : f < n)
    (hG : ∀ x, x < n → ∀ w ∈ G x, 0 ≤ w ∧ w < n) (I : QInv n f t G G st pl dg) (hS : st.1 = [])
    (hreach : TreeMetric.Reach (fun x y => x < n ∧ (y : Int) ∈ G x) f t) : False := by
  have hvis : ∀ x, x < n → (st.2[x]! ≠ -1 ↔ x ∈ pl) := by
    intro x hx; rw [I.disc x hx, hS]; simp
  have hfpl : f ∈ pl := (hvis f hf).1 (by rw [I.pf]; omega)
  apply I.tnot
  suffices ∀ a b, TreeMetric.Reach (fun x y => x < n ∧ (y : Int) ∈ G x) a b → a ∈ pl → b ∈ pl from
    this f t hreach hfpl
  intro a b h
  induction h with
  | refl => exact id
  | @step x y z hab _ ih =>
    intro ha
    obtain ⟨hx, hy⟩ := hab
    have := I.closed x ha _ hy
    have hyn := hG x hx _ hy
    exact ih ((hvis _ (by omega)).1 (by simpa using this))

/-- Following `path_parent` from `i` until a vertex that is its own parent gives `L`. -/
inductive PChain (pp : Array Int) : Int → List Int → Prop
  | stop (i : Int) : get pp i = i → PChain pp i [i]
  | step (i : Int) (l : List Int) : get pp i ≠ i → PChain pp (get pp i) l → PChain pp i (i :: l)

theorem PChain.head {pp : Array Int} {i : Int} {L : List Int} (h : PChain pp i L) : ∃ l, L = i :: l := by
  cases h with
  | stop => exact ⟨[], rfl⟩
  | step _ l _ _ => exact ⟨l, rfl⟩

/-- The chain from a discovered vertex: it ends at `f`, its vertices are discovered, consecutive vertices are an
edge (from the parent) and the ghost depths decrease. -/
theorem chain_of_inv {cl : Nat → List Int} {st : QSt} {pl : List Nat} {dg : Nat → Nat} (hf : f < n)
    (I : QInv n f t G cl st pl dg) :
    ∀ (m : Nat) (x : Nat), x < n → st.2[x]! ≠ -1 → dg x = m →
      ∃ L : List Int, PChain st.2 x L ∧ L.getLast? = some (f : Int) ∧ (∀ y ∈ L, 0 ≤ y ∧ y < n ∧ dg y.toNat ≤ m) ∧
        L.Nodup ∧ List.IsChain (fun a b : Int => 0 ≤ b ∧ b < n ∧ a ∈ G b.toNat) L := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro x hx hv hm
    by_cases hxf : x = f
    · subst hxf
      refine ⟨[(x : Int)], PChain.stop _ (by rw [get_natCast, I.pf]), rfl, ?_, List.nodup_singleton _,
        List.isChain_singleton _⟩
      intro y hy; simp at hy; subst hy; simp; omega
    · obtain ⟨h0, hpl, harc, hdg⟩ := I.tree x hx hv hxf
      set y := st.2[x]!.toNat with hy
      have hyn : y < n := I.pllt _ hpl
      have hyv : st.2[y]! ≠ -1 := (I.disc y hyn).2 (Or.inl hpl)
      obtain ⟨L, hL, hlast, hall, hnd, hch⟩ := ih (dg y) (by omega) y hyn hyv rfl
      have hyi : (y : Int) = st.2[x]! := by omega
      have hne : get st.2 (x : Int) ≠ (x : Int) := by
        rw [get_natCast]; intro h
        have : y = x := by omega
        rw [this] at hdg; omega
      refine ⟨(x : Int) :: L, PChain.step _ _ hne (by rw [get_natCast, ← hyi]; exact hL), ?_, ?_, ?_, ?_⟩
      · obtain ⟨l, rfl⟩ := hL.head; simpa [List.getLast?_cons_cons] using hlast
      · intro z hz
        rcases List.mem_cons.1 hz with rfl | hz
        · simp; omega
        · have := hall z hz; exact ⟨this.1, this.2.1, by omega⟩
      · refine List.nodup_cons.2 ⟨fun hx' => ?_, hnd⟩
        have := hall _ hx'; simp at this; omega
      · obtain ⟨l, rfl⟩ := hL.head
        refine List.isChain_cons_cons.2 ⟨⟨by omega, by omega, ?_⟩, hch⟩
        simp only [Int.toNat_natCast]; exact harc

/-- The chain is determined by its start. -/
theorem PChain.unique {pp : Array Int} {i : Int} {L L' : List Int} (h : PChain pp i L) (h' : PChain pp i L') :
    L = L' := by
  induction h generalizing L' with
  | stop i hi => cases h' with
    | stop => rfl
    | step _ _ hne _ => exact absurd hi hne
  | step i l hne _ ih => cases h' with
    | stop _ hi => exact absurd hi hne
    | step _ l' _ h2 => rw [ih h2]

end Proofs.TreePathDfs
