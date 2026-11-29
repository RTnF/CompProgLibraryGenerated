import Proofs.Cpp.Lib.Basic
import Mathlib.Data.List.Nodup

/-! # The depth-first search of `Tree::build_depth` (library/tree/tree.hpp) on any graph

The state of the inner loop is `(parent_, depth_, cost_depth_, visited, stack)`; `build_depth(f)` writes the rows
`f` of the three tables. `relaxP` is one edge of the inner loop (an unvisited head is visited, its parent, depth and
cost depth are written and it is pushed). The invariant `BInv` holds after every edge (`relaxP_inv`) and, with the
farthest vertex found so far, after every iteration of the outer loop (`pop_inv`). At the end (empty stack) the
visited vertices are closed under the edges and every visited vertex other than `f` has a parent edge
(`BResult`). The graph is `G v`, the list of `(head, cost)` of the edges out of `v`. -/

namespace Proofs.TreeDfs

open Proofs.Cpp

abbrev BSt := Array (Array Int) × Array (Array Int) × Array (Array Int) × Array Bool × List (Int × Int × Int)

/-- One edge `e = (head, cost)` out of `node` (at depth `d`, cost depth `dc`), as in the inner loop. -/
def relaxP (f node d dc : Int) (st : BSt) (e : Int × Int) : BSt :=
  if (!get st.2.2.2.1 e.1) = true then
    (set st.1 f (set (get st.1 f) e.1 node), set st.2.1 f (set (get st.2.1 f) e.1 (d + 1)),
      set st.2.2.1 f (set (get st.2.2.1 f) e.1 (dc + e.2)), set st.2.2.2.1 e.1 true,
      (e.1, d + 1, dc + e.2) :: st.2.2.2.2)
  else st

section
variable {α : Type} [Inhabited α]

theorem bang_set' (a : Array α) (i : Int) (x : α) (k : Nat) (h : i.toNat < a.size) :
    (set a i x)[k]! = if k = i.toNat then x else a[k]! := getElemBang_set a i x k h

theorem get_set_self (a : Array α) (i : Int) (x : α) (hi : 0 ≤ i) (h : i.toNat < a.size) : get (set a i x) i = x := by
  rw [get_eq, bang_set' a i x i.toNat h, if_pos rfl]


end

theorem set_set_same {α : Type} (a : Array α) (i : Int) (x y : α) : set (set a i x) i y = set a i y := by
  unfold Proofs.Cpp.set; simp only [Array.set!_eq_setIfInBounds, Array.setIfInBounds_setIfInBounds]

section
variable {α : Type} [Inhabited α]
theorem bang_set (a : Array α) (i : Int) (x : α) (k : Nat) (h : i.toNat < a.size) :
    (set a i x)[k]! = if k = i.toNat then x else a[k]! := getElemBang_set a i x k h

end

/-- The rows: `P` parents, `Dp` depths, `Cd` cost depths, `V` visited, `S` stack. -/
def P (f : Nat) (st : BSt) : Array Int := get st.1 (f : Int)
def Dp (f : Nat) (st : BSt) : Array Int := get st.2.1 (f : Int)
def Cd (f : Nat) (st : BSt) : Array Int := get st.2.2.1 (f : Int)
def V (st : BSt) : Array Bool := st.2.2.2.1
def S (st : BSt) : List (Int × Int × Int) := st.2.2.2.2

/-- The termination measure of the outer loop: twice the unvisited vertices plus the stack. -/
def mu (st : BSt) : Nat := 2 * (V st).count false + (S st).length


/-- The invariant of the search from `f`: the popped vertices `pl`, the edges `cl x` of each popped vertex already
scanned (all of them except for the vertex being scanned). -/
structure BInv (n f : Nat) (G : Nat → List (Int × Int)) (p0 d0 c0 : Array (Array Int)) (cl : Nat → List (Int × Int))
    (st : BSt) (pl : List Nat) : Prop where
  rowP : st.1 = set p0 (f : Int) (P f st)
  rowD : st.2.1 = set d0 (f : Int) (Dp f st)
  rowC : st.2.2.1 = set c0 (f : Int) (Cd f st)
  szp : f < p0.size
  szd : f < d0.size
  szc : f < c0.size
  szP : (P f st).size = n
  szD : (Dp f st).size = n
  szC : (Cd f st).size = n
  szV : (V st).size = n
  vf : (V st)[f]! = true
  pf : (P f st)[f]! = f
  df : (Dp f st)[f]! = 0
  cf : (Cd f st)[f]! = 0
  vis : ∀ x, x < n → ((V st)[x]! = true ↔ (x ∈ pl ∨ ∃ q ∈ S st, q.1 = x))
  plnd : pl.Nodup
  pllt : ∀ x ∈ pl, x < n
  stk : ∀ q ∈ S st, 0 ≤ q.1 ∧ q.1 < n ∧ q.2.1 = (Dp f st)[q.1.toNat]! ∧ q.2.2 = (Cd f st)[q.1.toNat]! ∧
    q.1.toNat ∉ pl
  stnd : ((S st).map (·.1)).Nodup
  tree : ∀ x, x < n → (V st)[x]! = true → x ≠ f →
    0 ≤ (P f st)[x]! ∧ (P f st)[x]! < n ∧ (V st)[(P f st)[x]!.toNat]! = true ∧
    ∃ k, ((x : Int), k) ∈ G (P f st)[x]!.toNat ∧ (Dp f st)[x]! = (Dp f st)[(P f st)[x]!.toNat]! + 1 ∧
      (Cd f st)[x]! = (Cd f st)[(P f st)[x]!.toNat]! + k
  closed : ∀ x ∈ pl, ∀ e ∈ cl x, (V st)[e.1.toNat]! = true
  dnn : ∀ x, x < n → (V st)[x]! = true → 0 ≤ (Dp f st)[x]!

variable {n f : Nat} {G : Nat → List (Int × Int)} {p0 d0 c0 : Array (Array Int)}

/-- The heads of the edges are vertices. -/
def GraphOk (n : Nat) (G : Nat → List (Int × Int)) : Prop := ∀ x, x < n → ∀ e ∈ G x, 0 ≤ e.1 ∧ e.1 < n

theorem rows_of_set {a a0 : Array (Array Int)} (h : a = set a0 (f : Int) (get a (f : Int))) (hf : f < a0.size)
    (R : Array Int) : set a (f : Int) R = set a0 (f : Int) R := by
  rw [h, set_set_same]

theorem get_row_set {a : Array (Array Int)} (hf : f < a.size) (R : Array Int) : get (set a (f : Int) R) (f : Int) = R :=
  get_set_self a f R (by omega) (by simpa using hf)

/-- An edge of the scanned vertex keeps the invariant; the scanned edges of `node` grow by `e`. -/
theorem relaxP_inv {cl : Nat → List (Int × Int)} {st : BSt} {pl : List Nat} {node : Nat} {d dc : Int}
    (hG : GraphOk n G) (I : BInv n f G p0 d0 c0 cl st pl) (hnode : node ∈ pl)
    (hd : d = (Dp f st)[node]!) (hdc : dc = (Cd f st)[node]!) {e : Int × Int} (he : e ∈ G node) :
    BInv n f G p0 d0 c0 (fun x => if x = node then cl node ++ [e] else cl x) (relaxP f node d dc st e) pl := by
  have hnn := I.pllt node hnode
  obtain ⟨he0, hen⟩ := hG node hnn e he
  set w := e.1.toNat with hw
  have hwn : w < n := by omega
  have hwe : (w : Int) = e.1 := by omega
  by_cases hv : (V st)[w]! = true
  · -- already visited: nothing changes
    have hr : relaxP f node d dc st e = st := by
      unfold relaxP; rw [if_neg]; simp only [V] at hv; simp [Proofs.Cpp.get, ← hw, hv]
    rw [hr]
    refine { I with closed := ?_ }
    intro x hx e' he'
    by_cases hxn : x = node
    · subst hxn
      have he'' : e' ∈ cl x ∨ e' = e := by simpa using he'
      rcases he'' with he' | he'
      · exact I.closed _ hx e' he'
      · rw [he']; exact hv
    · simp only [hxn, ite_false] at he'; exact I.closed x hx e' he'
  · have hvf : (V st)[w]! = false := by simpa using hv
    have hr : relaxP f node d dc st e =
        (set st.1 f (set (get st.1 f) e.1 node), set st.2.1 f (set (get st.2.1 f) e.1 (d + 1)),
          set st.2.2.1 f (set (get st.2.2.1 f) e.1 (dc + e.2)), set st.2.2.2.1 e.1 true,
          (e.1, d + 1, dc + e.2) :: st.2.2.2.2) := by
      unfold relaxP; rw [if_pos]; simp only [V] at hvf; simp [Proofs.Cpp.get, ← hw, hvf]
    rw [hr]
    have hwf : w ≠ f := by intro h; rw [h, I.vf] at hvf; exact absurd hvf (by simp)
    have hwpl : w ∉ pl := fun h => by have := (I.vis w hwn).2 (Or.inl h); rw [hvf] at this; simp at this
    have hwS : ∀ q ∈ S st, q.1 ≠ e.1 := fun q hq h => by
      have := (I.vis w hwn).2 (Or.inr ⟨q, hq, by rw [h, hwe]⟩); rw [hvf] at this; simp at this
    have hwnode : w ≠ node := fun h => hwpl (h ▸ hnode)
    -- the new rows
    have sP : (P f st).size = n := I.szP
    have hPf : f < st.1.size := by rw [I.rowP, size_set]; exact I.szp
    have hDf : f < st.2.1.size := by rw [I.rowD, size_set]; exact I.szd
    have hCf : f < st.2.2.1.size := by rw [I.rowC, size_set]; exact I.szc
    have eP : P f (set st.1 f (set (get st.1 f) e.1 node), set st.2.1 f (set (get st.2.1 f) e.1 (d + 1)),
          set st.2.2.1 f (set (get st.2.2.1 f) e.1 (dc + e.2)), set st.2.2.2.1 e.1 true,
          (e.1, d + 1, dc + e.2) :: st.2.2.2.2) = set (P f st) e.1 node := by
      unfold P; exact get_row_set hPf _
    have eD : Dp f (set st.1 f (set (get st.1 f) e.1 node), set st.2.1 f (set (get st.2.1 f) e.1 (d + 1)),
          set st.2.2.1 f (set (get st.2.2.1 f) e.1 (dc + e.2)), set st.2.2.2.1 e.1 true,
          (e.1, d + 1, dc + e.2) :: st.2.2.2.2) = set (Dp f st) e.1 (d + 1) := by
      unfold Dp; exact get_row_set hDf _
    have eC : Cd f (set st.1 f (set (get st.1 f) e.1 node), set st.2.1 f (set (get st.2.1 f) e.1 (d + 1)),
          set st.2.2.1 f (set (get st.2.2.1 f) e.1 (dc + e.2)), set st.2.2.2.1 e.1 true,
          (e.1, d + 1, dc + e.2) :: st.2.2.2.2) = set (Cd f st) e.1 (dc + e.2) := by
      unfold Cd; exact get_row_set hCf _
    set st' : BSt := (set st.1 f (set (get st.1 f) e.1 node), set st.2.1 f (set (get st.2.1 f) e.1 (d + 1)),
          set st.2.2.1 f (set (get st.2.2.1 f) e.1 (dc + e.2)), set st.2.2.2.1 e.1 true,
          (e.1, d + 1, dc + e.2) :: st.2.2.2.2) with hst'
    have eV : V st' = set (V st) e.1 true := rfl
    have eS : S st' = (e.1, d + 1, dc + e.2) :: S st := rfl
    have hwP : w < (P f st).size := by omega
    have hwD : w < (Dp f st).size := by rw [I.szD]; omega
    have hwC : w < (Cd f st).size := by rw [I.szC]; omega
    have hwV : w < (V st).size := by rw [I.szV]; omega
    -- reading the new rows
    have rP : ∀ x : Nat, (P f st')[x]! = if x = w then (node : Int) else (P f st)[x]! := by
      intro x; rw [eP, bang_set _ _ _ _ hwP]
    have rD : ∀ x : Nat, (Dp f st')[x]! = if x = w then d + 1 else (Dp f st)[x]! := by
      intro x; rw [eD, bang_set _ _ _ _ hwD]
    have rC : ∀ x : Nat, (Cd f st')[x]! = if x = w then dc + e.2 else (Cd f st)[x]! := by
      intro x; rw [eC, bang_set _ _ _ _ hwC]
    have rV : ∀ x : Nat, (V st')[x]! = if x = w then true else (V st)[x]! := by
      intro x; rw [eV, bang_set _ _ _ _ hwV]
    have hVmono : ∀ x : Nat, (V st)[x]! = true → (V st')[x]! = true := by
      intro x hx; rw [rV]; split <;> simp_all
    refine
      { rowP := by show st'.1 = _; rw [eP]; exact rows_of_set I.rowP I.szp _
        rowD := by show st'.2.1 = _; rw [eD]; exact rows_of_set I.rowD I.szd _
        rowC := by show st'.2.2.1 = _; rw [eC]; exact rows_of_set I.rowC I.szc _
        szp := I.szp, szd := I.szd, szc := I.szc
        szP := by rw [eP, size_set]; exact I.szP
        szD := by rw [eD, size_set]; exact I.szD
        szC := by rw [eC, size_set]; exact I.szC
        szV := by rw [eV, size_set]; exact I.szV
        vf := hVmono f I.vf
        pf := by rw [rP, if_neg (Ne.symm hwf)]; exact I.pf
        df := by rw [rD, if_neg (Ne.symm hwf)]; exact I.df
        cf := by rw [rC, if_neg (Ne.symm hwf)]; exact I.cf
        vis := ?_, plnd := I.plnd, pllt := I.pllt
        stk := ?_, stnd := ?_, tree := ?_, closed := ?_, dnn := ?_ }
    · intro x hx
      rw [rV, eS]
      by_cases hxw : x = w
      · subst hxw; simp only [if_true, true_iff]; exact Or.inr ⟨_, List.mem_cons_self, hwe.symm⟩
      · rw [if_neg hxw, I.vis x hx]
        constructor
        · rintro (h | ⟨q, hq, h⟩)
          · exact Or.inl h
          · exact Or.inr ⟨q, List.mem_cons_of_mem _ hq, h⟩
        · rintro (h | ⟨q, hq, h⟩)
          · exact Or.inl h
          · rcases List.mem_cons.1 hq with rfl | hq
            · exact absurd (by simp only at h; omega) hxw
            · exact Or.inr ⟨q, hq, h⟩
    · intro q hq
      rw [eS] at hq
      rcases List.mem_cons.1 hq with rfl | hq
      · refine ⟨he0, hen, ?_, ?_, hwpl⟩
        · simp only; rw [rD, if_pos rfl]
        · simp only; rw [rC, if_pos rfl]
      · obtain ⟨h1, h2, h3, h4, h5⟩ := I.stk q hq
        have hqw : q.1.toNat ≠ w := by intro h; exact hwS q hq (by omega)
        exact ⟨h1, h2, by rw [rD, if_neg hqw]; exact h3, by rw [rC, if_neg hqw]; exact h4, h5⟩
    · rw [eS, List.map_cons, List.nodup_cons]
      refine ⟨?_, I.stnd⟩
      intro h; obtain ⟨q, hq, hq1⟩ := List.mem_map.1 h; exact hwS q hq hq1
    · intro x hx hvx hxf
      by_cases hxw : x = w
      · subst hxw
        rw [rP, if_pos rfl]
        have hnf : node < n := hnn
        refine ⟨by omega, by omega, ?_, ?_⟩
        · rw [rV]; simp only [Int.toNat_natCast]
          rw [if_neg (Ne.symm hwnode)]; exact (I.vis node hnf).2 (Or.inl hnode)
        · refine ⟨e.2, ?_, ?_, ?_⟩
          · simp only [Int.toNat_natCast]; rw [hwe]; exact he
          · simp only [Int.toNat_natCast]; rw [rD, rD, if_pos rfl, if_neg (Ne.symm hwnode), hd]
          · simp only [Int.toNat_natCast]; rw [rC, rC, if_pos rfl, if_neg (Ne.symm hwnode), hdc]
      · have hvx' : (V st)[x]! = true := by rw [rV, if_neg hxw] at hvx; exact hvx
        obtain ⟨h1, h2, h3, k, h4, h5, h6⟩ := I.tree x hx hvx' hxf
        have hpw : (P f st)[x]!.toNat ≠ w := by intro h; rw [h] at h3; rw [h3] at hvf; simp at hvf
        rw [rP, if_neg hxw]
        refine ⟨h1, h2, hVmono _ h3, k, h4, ?_, ?_⟩
        · rw [rD, rD, if_neg hxw, if_neg hpw]; exact h5
        · rw [rC, rC, if_neg hxw, if_neg hpw]; exact h6
    · intro x hx e' he'
      by_cases hxn : x = node
      · subst hxn
        have he'' : e' ∈ cl x ∨ e' = e := by simpa using he'
        rcases he'' with he' | he'
        · exact hVmono _ (I.closed _ hx e' he')
        · rw [he', rV, if_pos rfl]
      · simp only [hxn, ite_false] at he'; exact hVmono _ (I.closed x hx e' he')
    · intro x hx hvx
      rw [rD]
      by_cases hxw : x = w
      · rw [if_pos hxw, hd]
        have := I.dnn node hnn ((I.vis node hnn).2 (Or.inl hnode)); omega
      · rw [if_neg hxw]; rw [rV, if_neg hxw] at hvx; exact I.dnn x hx hvx

/-- The visited entries do not change. -/
theorem relaxP_keep {cl : Nat → List (Int × Int)} {st : BSt} {pl : List Nat} {node : Nat} {d dc : Int}
    (hG : GraphOk n G) (I : BInv n f G p0 d0 c0 cl st pl) (hnode : node ∈ pl) {e : Int × Int} (he : e ∈ G node)
    {x : Nat} (hx : (V st)[x]! = true) :
    (P f (relaxP f node d dc st e))[x]! = (P f st)[x]! ∧ (Dp f (relaxP f node d dc st e))[x]! = (Dp f st)[x]! ∧
      (Cd f (relaxP f node d dc st e))[x]! = (Cd f st)[x]! ∧ (V (relaxP f node d dc st e))[x]! = true ∧
      (relaxP f node d dc st e).2.2.2.2.length ≤ st.2.2.2.2.length + 1 := by
  have hnn := I.pllt node hnode
  obtain ⟨he0, hen⟩ := hG node hnn e he
  unfold relaxP
  split
  · rename_i hv
    have hvw : (V st)[e.1.toNat]! = false := by simpa [V, Proofs.Cpp.get] using hv
    have hxw : x ≠ e.1.toNat := by intro h; rw [h, hvw] at hx; simp at hx
    have hPf : f < st.1.size := by rw [I.rowP, size_set]; exact I.szp
    have hDf : f < st.2.1.size := by rw [I.rowD, size_set]; exact I.szd
    have hCf : f < st.2.2.1.size := by rw [I.rowC, size_set]; exact I.szc
    have h1 : e.1.toNat < (P f st).size := by rw [I.szP]; omega
    have h2 : e.1.toNat < (Dp f st).size := by rw [I.szD]; omega
    have h3 : e.1.toNat < (Cd f st).size := by rw [I.szC]; omega
    have h4 : e.1.toNat < (V st).size := by rw [I.szV]; omega
    refine ⟨?_, ?_, ?_, ?_, by simp⟩
    · simp only [P]; rw [get_row_set hPf, bang_set _ _ _ _ (by simpa [P] using h1), if_neg hxw]
    · simp only [Dp]; rw [get_row_set hDf, bang_set _ _ _ _ (by simpa [Dp] using h2), if_neg hxw]
    · simp only [Cd]; rw [get_row_set hCf, bang_set _ _ _ _ (by simpa [Cd] using h3), if_neg hxw]
    · simp only [V]; rw [bang_set _ _ _ _ (by simpa [V] using h4), if_neg hxw]; exact hx
  · exact ⟨rfl, rfl, rfl, hx, by omega⟩

/-- The scan of the edges `es` of `node`. -/
theorem fold_inv {node : Nat} {d dc : Int} (hG : GraphOk n G) :
    ∀ (es : List (Int × Int)) (cl : Nat → List (Int × Int)) (st : BSt) (pl : List Nat),
      (∀ e ∈ es, e ∈ G node) → BInv n f G p0 d0 c0 cl st pl → node ∈ pl →
      d = (Dp f st)[node]! → dc = (Cd f st)[node]! →
      BInv n f G p0 d0 c0 (fun x => if x = node then cl node ++ es else cl x) (es.foldl (relaxP f node d dc) st) pl ∧
      (∀ x : Nat, (V st)[x]! = true → (Cd f (es.foldl (relaxP f node d dc) st))[x]! = (Cd f st)[x]!) ∧
      (es.foldl (relaxP f node d dc) st).2.2.2.2.length ≤ st.2.2.2.2.length + es.length := by
  intro es
  induction es with
  | nil =>
    intro cl st pl _ I _ _ _
    refine ⟨?_, fun _ _ => rfl, by simp⟩
    have : (fun x => if x = node then cl node ++ [] else cl x) = cl := by
      funext x; split <;> simp_all
    simp only [List.foldl_nil]; rw [this]; exact I
  | cons e es ih =>
    intro cl st pl hes I hnode hd hdc
    have he := hes e List.mem_cons_self
    have I1 := relaxP_inv (d := d) (dc := dc) hG I hnode hd hdc he
    have hv := (I.vis node (I.pllt node hnode)).2 (Or.inl hnode)
    obtain ⟨_, kD, kC, _, kS⟩ := relaxP_keep (d := d) (dc := dc) hG I hnode he hv
    obtain ⟨J, hK, hL⟩ := ih _ _ _ (fun e' h => hes e' (List.mem_cons_of_mem _ h)) I1 hnode
      (by rw [kD]; exact hd) (by rw [kC]; exact hdc)
    have hcl : (fun x => if x = node then (if node = node then cl node ++ [e] else cl node) ++ es
        else if x = node then cl node ++ [e] else cl x) = (fun x => if x = node then cl node ++ e :: es else cl x) := by
      funext x; split <;> simp_all
    rw [hcl] at J
    refine ⟨J, ?_, ?_⟩
    · intro x hx
      obtain ⟨_, _, k3, k4, _⟩ := relaxP_keep (d := d) (dc := dc) hG I hnode he hx
      rw [List.foldl_cons, hK x k4, k3]
    · rw [List.foldl_cons]; simp only [List.length_cons]; omega

/-- The farthest popped vertex. -/
def MaxOk (f : Nat) (st : BSt) (pl : List Nat) (mc fa : Int) : Prop :=
  (∀ x ∈ pl, (Cd f st)[x]! ≤ mc) ∧
    ((pl = [] ∧ fa = -1 ∧ mc = -1 ∧ S st = [((f : Int), 0, 0)]) ∨
      (0 ≤ fa ∧ fa.toNat ∈ pl ∧ mc = (Cd f st)[fa.toNat]!))

/-- The pop of the top `(node, d, dc)` and the scan of its edges. -/
theorem pop_inv (hG : GraphOk n G) {st : BSt} {pl : List Nat} {mc fa : Int} {q : Int × Int × Int}
    {tail : List (Int × Int × Int)} (I : BInv n f G p0 d0 c0 G st pl) (hM : MaxOk f st pl mc fa)
    (hS : st.2.2.2.2 = q :: tail) :
    let node := q.1.toNat
    let mc' := if mc < q.2.2 then q.2.2 else mc
    let fa' := if mc < q.2.2 then q.1 else fa
    let r := (G node).foldl (relaxP f q.1 q.2.1 q.2.2) (st.1, st.2.1, st.2.2.1, st.2.2.2.1, tail)
    BInv n f G p0 d0 c0 G r (pl ++ [node]) ∧ MaxOk f r (pl ++ [node]) mc' fa' ∧
      r.2.2.2.2.length ≤ tail.length + (G node).length ∧ node < n ∧ node ∉ pl := by
  intro node mc' fa' r
  have hq : q ∈ S st := by simp [S, hS]
  obtain ⟨hq0, hqn, hqd, hqc, hqpl⟩ := I.stk q hq
  have hnode : node < n := by omega
  have hqi : (node : Int) = q.1 := by omega
  set st0 : BSt := (st.1, st.2.1, st.2.2.1, st.2.2.2.1, tail) with hst0
  have hSt : S st = q :: tail := hS
  have hnd := I.stnd; rw [hSt, List.map_cons, List.nodup_cons] at hnd
  have I0 : BInv n f G p0 d0 c0 (fun x => if x = node then [] else G x) st0 (pl ++ [node]) :=
    { rowP := I.rowP, rowD := I.rowD, rowC := I.rowC, szp := I.szp, szd := I.szd, szc := I.szc
      szP := I.szP, szD := I.szD, szC := I.szC, szV := I.szV, vf := I.vf, pf := I.pf, df := I.df, cf := I.cf
      vis := by
        intro x hx
        rw [show V st0 = V st from rfl, I.vis x hx, hSt]
        simp only [List.mem_append, List.mem_singleton, List.mem_cons, S, hst0]
        constructor
        · rintro (h | ⟨q', h1 | h1, h2⟩)
          · exact Or.inl (Or.inl h)
          · subst h1; exact Or.inl (Or.inr (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega))
          · exact Or.inr ⟨q', h1, h2⟩
        · rintro ((h | h) | ⟨q', h1, h2⟩)
          · exact Or.inl h
          · have h' : x = node := by simpa using h
            exact Or.inr ⟨q, Or.inl rfl, by rw [h']; exact hqi.symm⟩
          · exact Or.inr ⟨q', Or.inr h1, h2⟩
      plnd := List.nodup_append.2 ⟨I.plnd, List.nodup_singleton _, by
        intro a ha b hb; simp at hb; subst hb; intro h; subst h; exact hqpl ha⟩
      pllt := by
        intro x hx; rcases List.mem_append.1 hx with h | h
        · exact I.pllt x h
        · simp at h; rw [h]; exact hnode
      stk := by
        intro q' hq'
        obtain ⟨h1, h2, h3, h4, h5⟩ := I.stk q' (by rw [hSt]; exact List.mem_cons_of_mem _ hq')
        refine ⟨h1, h2, h3, h4, ?_⟩
        simp only [List.mem_append, List.mem_singleton, not_or]
        refine ⟨h5, ?_⟩
        intro h
        exact hnd.1 (List.mem_map.2 ⟨q', hq', by omega⟩)
      stnd := hnd.2
      tree := I.tree
      closed := by
        intro x hx e he
        by_cases hxn : x = node
        · simp [hxn] at he
        · simp only [hxn, if_false] at he
          rcases List.mem_append.1 hx with h | h
          · exact I.closed x h e he
          · simp at h; exact absurd h hxn
      dnn := I.dnn }
  have hnode' : node ∈ pl ++ [node] := by simp
  obtain ⟨J, hK, hL⟩ := fold_inv (node := node) (d := q.2.1) (dc := q.2.2) hG (G node) _ st0 _
    (fun _ h => h) I0 hnode' hqd hqc
  have hcl : (fun x => if x = node then (if node = node then [] else G node) ++ G node
      else if x = node then [] else G x) = G := by
    funext x; split <;> simp_all
  rw [hcl] at J
  have hr : r = (G node).foldl (relaxP f (node : Int) q.2.1 q.2.2) st0 := by rw [hqi]
  rw [← hr] at J hK hL
  refine ⟨J, ?_, hL, hnode, hqpl⟩
  -- the visited entries keep their cost depths
  have hkeep : ∀ x : Nat, (V st)[x]! = true → (Cd f r)[x]! = (Cd f st)[x]! := fun x hx => hK x hx
  have hvn : (V st)[node]! = true := (I.vis node hnode).2 (Or.inr ⟨q, hq, hqi.symm⟩)
  have hvpl : ∀ x ∈ pl, (V st)[x]! = true := fun x hx => (I.vis x (I.pllt x hx)).2 (Or.inl hx)
  obtain ⟨hM1, hM2⟩ := hM
  refine ⟨?_, ?_⟩
  · intro x hx
    rcases List.mem_append.1 hx with h | h
    · rw [hkeep x (hvpl x h)]
      have := hM1 x h
      show _ ≤ mc'
      simp only [mc']; split <;> omega
    · simp at h; subst h
      rw [hkeep _ hvn, ← hqc]
      show _ ≤ mc'
      simp only [mc']; split <;> omega
  · right
    simp only [mc', fa']
    split
    · refine ⟨hq0, by simp [node], ?_⟩
      rw [hkeep _ hvn, hqc]
    · rename_i hlt
      rcases hM2 with ⟨_, _, rfl, hS0⟩ | ⟨h1, h2, h3⟩
      · exfalso; apply hlt
        rw [hSt] at hS0
        have : q = ((f : Int), 0, 0) := (List.cons.inj hS0).1
        rw [this]; show (-1 : Int) < 0; decide
      · refine ⟨h1, List.mem_append_left _ h2, ?_⟩
        rw [hkeep _ (hvpl _ h2)]; exact h3

theorem rep_bang {α : Type} [Inhabited α] (n x : Nat) (v : α) :
    (Array.replicate n v)[x]! = if x < n then v else default := by
  by_cases h : x < n
  · simp [h]
  · simp [h]

/-- The state before the outer loop. -/
def initSt (nI : Int) (f : Nat) (p0 d0 c0 : Array (Array Int)) : BSt :=
  let p1 := set p0 (f : Int) (replicate nI 0)
  let d1 := set d0 (f : Int) (replicate nI 0)
  let c1 := set c0 (f : Int) (replicate nI (default : Int))
  (set p1 (f : Int) (set (get p1 (f : Int)) (f : Int) (f : Int)), set d1 (f : Int) (set (get d1 (f : Int)) (f : Int) 0),
    set c1 (f : Int) (set (get c1 (f : Int)) (f : Int) 0), set (replicate nI false) (f : Int) true,
    [((f : Int), 0, 0)])

theorem init_inv {nI : Int} (hnI : nI = n) (hf : f < n) (hp : f < p0.size) (hd : f < d0.size) (hc : f < c0.size) :
    BInv n f G p0 d0 c0 G (initSt nI f p0 d0 c0) [] ∧ MaxOk f (initSt nI f p0 d0 c0) [] (-1) (-1) ∧
      mu (initSt nI f p0 d0 c0) ≤ 2 * n + 1 := by
  subst hnI
  have hrep : ∀ {β : Type} [Inhabited β] (x : β), (replicate (n : Int) x).size = n := by
    intro β _ x; simp [replicate]
  have rowp : get (initSt n f p0 d0 c0).1 (f : Int) = set (replicate (n : Int) 0) (f : Int) (f : Int) := by
    simp only [initSt]; rw [get_row_set (by simpa using hp), get_row_set hp]
  have rowd : get (initSt n f p0 d0 c0).2.1 (f : Int) = set (replicate (n : Int) 0) (f : Int) 0 := by
    simp only [initSt]; rw [get_row_set (by simpa using hd), get_row_set hd]
  have rowc : get (initSt n f p0 d0 c0).2.2.1 (f : Int) = set (replicate (n : Int) (default : Int)) (f : Int) 0 := by
    simp only [initSt]; rw [get_row_set (by simpa using hc), get_row_set hc]
  have hfn : (f : Int).toNat < n := by simpa using hf
  have bp : ∀ x : Nat, (P f (initSt n f p0 d0 c0))[x]! = if x = f then (f : Int) else 0 := by
    intro x; simp only [P]; rw [rowp, bang_set _ _ _ _ (by rw [hrep]; exact hfn)]
    simp only [Int.toNat_natCast]; split
    · rfl
    · simp only [replicate, Int.toNat_natCast, rep_bang]; split <;> rfl
  have bd : ∀ x : Nat, (Dp f (initSt n f p0 d0 c0))[x]! = 0 := by
    intro x; simp only [Dp]; rw [rowd, bang_set _ _ _ _ (by rw [hrep]; exact hfn)]
    split
    · rfl
    · simp only [replicate, Int.toNat_natCast, rep_bang]; split <;> rfl
  have bc : ∀ x : Nat, (Cd f (initSt n f p0 d0 c0))[x]! = 0 := by
    intro x; simp only [Cd]; rw [rowc, bang_set _ _ _ _ (by rw [hrep]; exact hfn)]
    split
    · rfl
    · simp only [replicate, Int.toNat_natCast, rep_bang]; split <;> rfl
  have bv : ∀ x : Nat, (V (initSt n f p0 d0 c0))[x]! = decide (x = f) := by
    intro x; simp only [V, initSt]; rw [bang_set _ _ _ _ (by rw [hrep]; exact hfn)]
    simp only [Int.toNat_natCast]; split
    · simp_all
    · rename_i h; simp only [replicate, Int.toNat_natCast, rep_bang, h, decide_false]; split <;> rfl
  refine ⟨{ rowP := ?_, rowD := ?_, rowC := ?_, szp := hp, szd := hd, szc := hc
            szP := by simp only [P]; rw [rowp, size_set, hrep]
            szD := by simp only [Dp]; rw [rowd, size_set, hrep]
            szC := by simp only [Cd]; rw [rowc, size_set, hrep]
            szV := by simp only [V, initSt]; rw [size_set, hrep]
            vf := by rw [bv]; simp
            pf := by rw [bp]; simp
            df := bd f, cf := bc f
            vis := ?_, plnd := List.nodup_nil, pllt := by simp
            stk := ?_, stnd := by simp [S, initSt]
            tree := ?_, closed := by simp, dnn := fun x _ _ => by rw [bd] }, ?_, ?_⟩
  · simp only [P]; rw [rowp]; simp only [initSt]; rw [get_row_set hp, set_set_same]
  · simp only [Dp]; rw [rowd]; simp only [initSt]; rw [get_row_set hd, set_set_same]
  · simp only [Cd]; rw [rowc]; simp only [initSt]; rw [get_row_set hc, set_set_same]
  · intro x _; rw [bv]; simp [S, initSt]; omega
  · intro q hq; simp [S, initSt] at hq; subst hq; simp [bd, bc]; omega
  · intro x _ hv hxf; rw [bv] at hv; simp at hv; exact absurd hv hxf
  · refine ⟨by simp, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩
  · have hc := Array.count_le_size (a := false) (xs := V (initSt (n : Int) f p0 d0 c0))
    have hs : (V (initSt (n : Int) f p0 d0 c0)).size = n := by simp only [V, initSt]; rw [size_set, hrep]
    simp only [mu, S, initSt, List.length_singleton] at hc hs ⊢
    omega

/-- At the end of the search (empty stack): the popped vertices `pl` are the visited ones; they contain `f` and are
closed under the edges; every popped vertex other than `f` has a popped parent with an edge to it; `fa` is a popped
vertex of maximum cost depth `mc`. -/
theorem final_facts (hG : GraphOk n G) {st : BSt} {pl : List Nat} {mc fa : Int} (I : BInv n f G p0 d0 c0 G st pl)
    (hM : MaxOk f st pl mc fa) (hS : S st = []) (hf : f < n) :
    f ∈ pl ∧ (∀ x ∈ pl, ∀ e ∈ G x, e.1.toNat ∈ pl) ∧
    (∀ x ∈ pl, x ≠ f → 0 ≤ (P f st)[x]! ∧ (P f st)[x]!.toNat ∈ pl ∧
      ∃ k, ((x : Int), k) ∈ G (P f st)[x]!.toNat ∧ (Dp f st)[x]! = (Dp f st)[(P f st)[x]!.toNat]! + 1 ∧
        (Cd f st)[x]! = (Cd f st)[(P f st)[x]!.toNat]! + k) ∧
    0 ≤ fa ∧ fa.toNat ∈ pl ∧ mc = (Cd f st)[fa.toNat]! ∧ (∀ x ∈ pl, (Cd f st)[x]! ≤ mc) ∧
    (∀ x, x < n → ((V st)[x]! = true ↔ x ∈ pl)) ∧ (∀ x ∈ pl, 0 ≤ (Dp f st)[x]!) := by
  have hvis : ∀ x, x < n → ((V st)[x]! = true ↔ x ∈ pl) := by
    intro x hx; rw [I.vis x hx, hS]; simp
  have hfpl : f ∈ pl := (hvis f hf).1 I.vf
  refine ⟨hfpl, ?_, ?_, ?_⟩
  · intro x hx e he
    obtain ⟨h0, h1⟩ := hG x (I.pllt x hx) e he
    exact (hvis _ (by omega)).1 (I.closed x hx e he)
  · intro x hx hxf
    obtain ⟨h1, h2, h3, k, h4, h5, h6⟩ := I.tree x (I.pllt x hx) ((hvis x (I.pllt x hx)).2 hx) hxf
    exact ⟨h1, (hvis _ (by omega)).1 h3, k, h4, h5, h6⟩
  · obtain ⟨hM1, hM2⟩ := hM
    rcases hM2 with ⟨h, _⟩ | ⟨h1, h2, h3⟩
    · rw [h] at hfpl; simp at hfpl
    · exact ⟨h1, h2, h3, hM1, hvis, fun x hx => I.dnn x (I.pllt x hx) ((hvis x (I.pllt x hx)).2 hx)⟩

theorem count_set_false (a : Array Bool) (i : Int) (h1 : i.toNat < a.size) (hv : a[i.toNat]! = false) :
    (set a i true).count false + 1 = a.count false := by
  have hv' : a[i.toNat] = false := by rw [getElem!_pos a i.toNat h1] at hv; exact hv
  have hset : set a i true = a.set i.toNat true h1 := by
    simp only [Proofs.Cpp.set, Array.set!_eq_setIfInBounds, Array.setIfInBounds]; rw [dif_pos h1]
  have hpos : 0 < a.count false := by rw [Array.count_pos_iff]; exact Array.mem_of_getElem hv'
  rw [hset, Array.count_set h1, hv']; simp; omega

theorem relaxP_mu {f node d dc : Int} {st : BSt} {e : Int × Int} (h1 : e.1.toNat < (V st).size) :
    mu (relaxP f node d dc st e) ≤ mu st ∧ (V (relaxP f node d dc st e)).size = (V st).size := by
  unfold relaxP
  split
  · rename_i hv
    have hvw : (V st)[e.1.toNat]! = false := by simpa [V, Proofs.Cpp.get] using hv
    have hc := count_set_false (V st) e.1 h1 hvw
    simp only [mu, V, S, List.length_cons, size_set] at hc ⊢
    refine ⟨by omega, trivial⟩
  · exact ⟨le_refl _, rfl⟩

theorem fold_mu {f node d dc : Int} {n : Nat} :
    ∀ (es : List (Int × Int)) (st : BSt), (V st).size = n → (∀ e ∈ es, 0 ≤ e.1 ∧ e.1 < n) →
      mu (es.foldl (relaxP f node d dc) st) ≤ mu st := by
  intro es
  induction es with
  | nil => intro st _ _; exact le_refl _
  | cons e es ih =>
    intro st hs he
    obtain ⟨he0, he1⟩ := he e List.mem_cons_self
    obtain ⟨m1, m2⟩ := relaxP_mu (f := f) (node := node) (d := d) (dc := dc) (st := st) (e := e) (by omega)
    rw [List.foldl_cons]
    exact le_trans (ih _ (by rw [m2, hs]) (fun e' h => he e' (List.mem_cons_of_mem _ h))) m1

/-- The stack holds distinct vertices. -/
theorem stack_len {cl : Nat → List (Int × Int)} {st : BSt} {pl : List Nat}
    (I : BInv n f G p0 d0 c0 cl st pl) : (S st).length ≤ n := by
  have hsub : (S st).map (·.1) ⊆ (List.range n).map (fun k : Nat => (k : Int)) := by
    intro x hx
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
    obtain ⟨h0, h1, _⟩ := I.stk q hq
    exact List.mem_map.2 ⟨q.1.toNat, List.mem_range.2 (by omega), by omega⟩
  have := List.Nodup.length_le_of_subset I.stnd hsub
  simpa using this

end Proofs.TreeDfs
