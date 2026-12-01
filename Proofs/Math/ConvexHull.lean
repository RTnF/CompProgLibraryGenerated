import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Andrew's monotone chain on integer points (library/geometry/polygon.hpp, `convex_hull` with `strict`)

Points are pairs of integers. `cr u v` is the cross product, `lexPos v` says `v` points into the right half plane
(`x > 0`, or `x = 0` and `y > 0`). On such vectors `cr ≥ 0` is transitive (`cr_trans`, from the Plücker identity
`v.x (u × w) = (u × v) w.x + (v × w) u.x`), which drives the invariants of the chains. -/

namespace Proofs.ConvexHull

abbrev P := Int × Int

def sub (a b : P) : P := (a.1 - b.1, a.2 - b.2)

def cr (u v : P) : Int := u.1 * v.2 - u.2 * v.1

def lexPos (v : P) : Prop := 0 < v.1 ∨ (v.1 = 0 ∧ 0 < v.2)

/-- `v` points into the closed right half plane (`lexPos` or zero). -/
def lexNN (v : P) : Prop := lexPos v ∨ v = (0, 0)

theorem plucker (u v w : P) : v.1 * cr u w = cr u v * w.1 + cr v w * u.1 := by
  unfold cr; ring

theorem lexNN_fst (z : P) (hz : lexNN z) : 0 ≤ z.1 := by
  rcases hz with (h | ⟨h, _⟩) | h
  · omega
  · omega
  · rw [h]

theorem lexNN_vert (z : P) (hz : lexNN z) (h0 : z.1 = 0) : 0 ≤ z.2 := by
  rcases hz with (h | ⟨_, h⟩) | h
  · omega
  · omega
  · rw [h]

/-- `cr ≥ 0` is transitive through a right-half-plane middle vector. -/
theorem cr_trans (u v w : P) (hu : lexNN u) (hv : lexPos v) (hw : lexNN w) (h1 : 0 ≤ cr u v) (h2 : 0 ≤ cr v w) :
    0 ≤ cr u w := by
  have hp := plucker u v w
  have hu1 := lexNN_fst u hu
  have hw1 := lexNN_fst w hw
  rcases hv with hv | ⟨hv0, hvy⟩
  · have : 0 ≤ v.1 * cr u w := by rw [hp]; positivity
    by_contra hc
    push_neg at hc
    nlinarith
  · unfold cr at h2 ⊢
    rw [hv0] at h2
    have hw0 : w.1 = 0 := by nlinarith
    rw [hw0]
    have hw2 := lexNN_vert w hw hw0
    nlinarith

/-! ## The chain pass

A stack is a list with the top first. `popAll lim st x` removes the top while the stack has at least `lim` elements and
the top `a` (above `b`) does not turn left towards `x` (`cr (a - b) (x - a) ≤ 0`, the strict hull; `< 0` keeps
collinear points); `step` then pushes `x`. -/

def popCond (strict : Bool) (c : Int) : Bool := if strict then decide (c ≤ 0) else decide (c < 0)

def popAll (strict : Bool) (lim : Nat) : List P → P → List P
  | a :: b :: r, x =>
    if lim ≤ r.length + 2 ∧ popCond strict (cr (sub a b) (sub x a)) = true then popAll strict lim (b :: r) x
    else a :: b :: r
  | st, _ => st

def step (strict : Bool) (lim : Nat) (st : List P) (x : P) : List P := x :: popAll strict lim st x

/-- What `popAll` removes: a prefix `Z` of the stack. If something is removed, its last element `z` sat on `a'`
(the new top) and did not turn left towards `x`; if the new top is above another element and the guard allows,
it turns left. -/
theorem popAll_spec (strict : Bool) (lim : Nat) (st : List P) (x : P) :
    ∃ Z, st = Z ++ popAll strict lim st x ∧
      (∀ z a' rest, Z ≠ [] → Z.getLast? = some z → popAll strict lim st x = a' :: rest →
        popCond strict (cr (sub z a') (sub x z)) = true) ∧
      (∀ a' b' rest, popAll strict lim st x = a' :: b' :: rest → lim ≤ rest.length + 2 →
        popCond strict (cr (sub a' b') (sub x a')) = false) := by
  induction st with
  | nil => exact ⟨[], by simp [popAll], by simp, by simp [popAll]⟩
  | cons a r ih =>
    cases r with
    | nil => exact ⟨[], by simp [popAll], by simp, by simp [popAll]⟩
    | cons b r =>
      simp only [popAll]
      split
      · rename_i hc
        obtain ⟨Z, hZ, h1, h2⟩ := ih
        refine ⟨a :: Z, by rw [List.cons_append, ← hZ], ?_, h2⟩
        intro z a' rest _ hz hp
        cases Z with
        | nil =>
          simp only [List.getLast?_singleton, Option.some.injEq] at hz
          subst hz
          simp only [List.nil_append] at hZ
          rw [hp] at hZ
          simp only [List.cons.injEq] at hZ
          rw [← hZ.1]; exact hc.2
        | cons z0 Z' => exact h1 z a' rest (by simp) (by simpa [List.getLast?_cons] using hz) hp
      · rename_i hc
        refine ⟨[], by simp, by simp, ?_⟩
        intro a' b' rest hp hl
        simp only [List.cons.injEq] at hp
        obtain ⟨rfl, rfl, rfl⟩ := hp
        by_contra h
        exact hc ⟨hl, by simpa using h⟩

/-- The pass on a stack `T ++ rest` with the guard `rest.length + 2` never touches `rest`: it is the pass on `T`
with the guard 2. -/
theorem popAll_append (strict : Bool) (T rest : List P) (x : P) (hT : T ≠ []) :
    popAll strict (rest.length + 2) (T ++ rest) x = popAll strict 2 T x ++ rest := by
  induction T with
  | nil => exact absurd rfl hT
  | cons a r ih =>
    cases r with
    | nil =>
      cases rest with
      | nil => simp [popAll]
      | cons b r' => simp [popAll]
    | cons b r =>
      simp only [List.cons_append, popAll, List.length_append]
      have e1 : (rest.length + 2 ≤ r.length + rest.length + 2) = True := by simp
      have e2 : (2 ≤ r.length + 2) = True := by simp
      simp only [e1, e2, true_and]
      split
      · rw [← List.cons_append]; exact ih (by simp)
      · rfl

theorem step_append (strict : Bool) (T rest : List P) (x : P) (hT : T ≠ []) :
    step strict (rest.length + 2) (T ++ rest) x = step strict 2 T x ++ rest := by
  simp [step, popAll_append strict T rest x hT]

/-- The pass over `xs` on the stack `T ++ rest`. -/
theorem pass_append (strict : Bool) (xs : List P) (T rest : List P) (hT : T ≠ []) :
    xs.foldl (step strict (rest.length + 2)) (T ++ rest) = xs.foldl (step strict 2) T ++ rest := by
  induction xs generalizing T with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [step_append strict T rest x hT]
    exact ih _ (by simp [step])

/-! ## Chains (top first) -/

/-- Every three consecutive vertices turn left. -/
def Convex : List P → Prop
  | a :: b :: c :: r => 0 < cr (sub b c) (sub a b) ∧ Convex (b :: c :: r)
  | _ => True

/-- Every edge points into the right half plane. -/
def EdgesPos : List P → Prop
  | a :: b :: r => lexPos (sub a b) ∧ EdgesPos (b :: r)
  | _ => True

/-- `p` is on or left of every edge (from the lower vertex to the upper one). -/
def LeftOf (p : P) : List P → Prop
  | a :: b :: r => 0 ≤ cr (sub a b) (sub p b) ∧ LeftOf p (b :: r)
  | _ => True

/-- The lexicographic order. -/
def le (a b : P) : Prop := lexNN (sub b a)

theorem cr_shift (a b p : P) : cr (sub a b) (sub p b) = cr (sub a b) (sub p a) := by
  unfold cr sub; ring

theorem lexPos_nn (v : P) (h : lexPos v) : lexNN v := Or.inl h

/-- A point lexicographically after every vertex and left of the top edge is left of every edge of a convex chain. -/
theorem left_of_chain (x : P) : ∀ (a b : P) (r : List P), Convex (a :: b :: r) → EdgesPos (a :: b :: r) →
    (∀ v ∈ a :: b :: r, le v x) → 0 ≤ cr (sub a b) (sub x b) → LeftOf x (a :: b :: r) := by
  intro a b r
  induction r generalizing a b with
  | nil => intro _ _ _ h; exact ⟨h, trivial⟩
  | cons c r ih =>
    intro hc he hle h
    refine ⟨h, ih b c (hc.2) he.2 (fun v hv => hle v (List.mem_cons_of_mem _ hv)) ?_⟩
    rw [cr_shift]
    exact cr_trans (sub b c) (sub a b) (sub x b) (lexPos_nn _ he.2.1) he.1 (hle b (by simp))
      (le_of_lt hc.1) h

/-- New edge, points before the new top `a'`: they are left of the edge below `a'`, and the chain turns left at `a'`
towards `x`. -/
theorem new_edge_before (a' b' x p : P) (he : lexPos (sub a' b')) (hx : le a' x) (hp : le p a')
    (hleft : 0 ≤ cr (sub a' b') (sub p b')) (hturn : 0 < cr (sub a' b') (sub x a')) :
    0 ≤ cr (sub x a') (sub p a') := by
  have e1 : cr (sub x a') (sub p a') = cr (sub a' p) (sub x a') := by unfold cr sub; ring
  have e2 : cr (sub a' p) (sub a' b') = cr (sub a' b') (sub p b') := by unfold cr sub; ring
  rw [e1]
  exact cr_trans (sub a' p) (sub a' b') (sub x a') hp he hx (by rw [e2]; exact hleft) (le_of_lt hturn)

/-- New edge, points after the new top `a'`: they are left of the edge from `a'` to the last removed vertex `z`, which
did not turn left towards `x`. -/
theorem new_edge_after (a' z x p : P) (hz : lexPos (sub z a')) (hx : le a' x) (hp : le a' p)
    (hleft : 0 ≤ cr (sub z a') (sub p a')) (hpop : cr (sub z a') (sub x z) ≤ 0) :
    0 ≤ cr (sub x a') (sub p a') := by
  have e1 : cr (sub x a') (sub z a') = -cr (sub z a') (sub x z) := by unfold cr sub; ring
  exact cr_trans (sub x a') (sub z a') (sub p a') hx hz hp (by rw [e1]; linarith) hleft

theorem le_refl' (a : P) : le a a := Or.inr (by simp [sub])

theorem le_total' (a b : P) : le a b ∨ le b a := by
  unfold le lexNN lexPos sub
  rcases lt_trichotomy a.1 b.1 with h | h | h
  · left; left; left; simp; omega
  · rcases lt_trichotomy a.2 b.2 with h2 | h2 | h2
    · left; left; right; simp; omega
    · left; right; simp [Prod.ext_iff]; omega
    · right; left; right; simp; omega
  · right; left; left; simp; omega

theorem le_antisymm' (a b : P) (h1 : le a b) (h2 : le b a) : a = b := by
  unfold le lexNN lexPos sub at h1 h2
  simp only [Prod.ext_iff, Prod.mk.injEq] at h1 h2
  rcases h1 with (h | ⟨h, h'⟩) | ⟨h, h'⟩ <;> rcases h2 with (g | ⟨g, g'⟩) | ⟨g, g'⟩ <;>
    first | (exfalso; omega) | (exact Prod.ext (by omega) (by omega))

theorem le_trans' (a b c : P) (h1 : le a b) (h2 : le b c) : le a c := by
  unfold le lexNN lexPos sub at h1 h2 ⊢
  simp only [Prod.ext_iff, Prod.mk.injEq] at h1 h2 ⊢
  rcases h1 with (h | ⟨h, h'⟩) | ⟨h, h'⟩ <;> rcases h2 with (g | ⟨g, g'⟩) | ⟨g, g'⟩ <;> omega

theorem lexPos_of_le_ne (a b : P) (h : le a b) (hne : a ≠ b) : lexPos (sub b a) := by
  rcases h with h | h
  · exact h
  · exfalso; apply hne; simp [sub, Prod.ext_iff] at h; exact Prod.ext (by omega) (by omega)

theorem convex_suffix : ∀ (Z T : List P), Convex (Z ++ T) → Convex T
  | [], _, h => h
  | [_], [], _ => trivial
  | [_], [_], _ => trivial
  | [_], _ :: _ :: _, h => h.2
  | _ :: b :: Z, T, h => by
      apply convex_suffix (b :: Z) T
      match Z, T, h with
      | [], [], _ => trivial
      | [], _ :: _, h => exact h.2
      | _ :: _, _, h => exact h.2

theorem edges_suffix : ∀ (Z T : List P), EdgesPos (Z ++ T) → EdgesPos T
  | [], _, h => h
  | [_], [], _ => trivial
  | [_], _ :: _, h => h.2
  | _ :: b :: Z, T, h => edges_suffix (b :: Z) T h.2

theorem left_suffix (p : P) : ∀ (Z T : List P), LeftOf p (Z ++ T) → LeftOf p T
  | [], _, h => h
  | [_], [], _ => trivial
  | [_], _ :: _, h => h.2
  | _ :: b :: Z, T, h => left_suffix p (b :: Z) T h.2

/-- The edge between the last element `z` of `Z` and the next element `a`. -/
theorem left_adjacent (p : P) : ∀ (Z : List P) (z a : P) (r : List P), Z.getLast? = some z →
    LeftOf p (Z ++ a :: r) → 0 ≤ cr (sub z a) (sub p a)
  | [], _, _, _, h, _ => by simp at h
  | [z0], z, a, r, h, hl => by simp at h; subst h; exact hl.1
  | z0 :: b :: Z, z, a, r, h, hl => left_adjacent p (b :: Z) z a r (by simpa [List.getLast?_cons_cons] using h) hl.2

theorem edges_adjacent : ∀ (Z : List P) (z a : P) (r : List P), Z.getLast? = some z →
    EdgesPos (Z ++ a :: r) → lexPos (sub z a)
  | [], _, _, _, h, _ => by simp at h
  | [z0], z, a, r, h, hl => by simp at h; subst h; exact hl.1
  | z0 :: b :: Z, z, a, r, h, hl => edges_adjacent (b :: Z) z a r (by simpa [List.getLast?_cons_cons] using h) hl.2

theorem popAll_ne (strict : Bool) (lim : Nat) : ∀ (st : List P) (x : P), st ≠ [] → popAll strict lim st x ≠ []
  | [], _, h => absurd rfl h
  | [a], _, _ => by simp [popAll]
  | a :: b :: r, x, _ => by
      simp only [popAll]
      split
      · exact popAll_ne strict lim (b :: r) x (by simp)
      · simp

/-! ## The invariant of a pass (strict hull)

The active chain `T` (top first) rests on the start point `h`; `proc` are the points pushed so far (all after `h`).
The chain is convex with edges into the right half plane (or the degenerate `[h, h]` when every point so far is `h`),
its vertices are `h` or pushed points, every point so far is left of every edge, and the top is the largest. -/
def Inv (h : P) (proc T : List P) : Prop :=
  T ≠ [] ∧ T.getLast? = some h ∧ (∀ v ∈ T, v = h ∨ v ∈ proc) ∧ Convex T ∧
    (EdgesPos T ∨ (T = [h, h] ∧ ∀ p ∈ proc, p = h)) ∧ (∀ p, (p = h ∨ p ∈ proc) → LeftOf p T) ∧
    (∀ p, (p = h ∨ p ∈ proc) → le p T.head!) ∧ (∀ p ∈ proc, le h p)

theorem inv_start (h : P) : Inv h [] [h] := by
  refine ⟨by simp, by simp, by simp, trivial, Or.inl trivial, fun _ _ => trivial, ?_, by simp⟩
  intro p hp; simp at hp; subst hp; exact le_refl' _

theorem getLast_suffix (Z T : List P) (hT : T ≠ []) : (Z ++ T).getLast? = T.getLast? := by
  rw [List.getLast?_append]; cases h : T.getLast? with
  | none => simp_all [List.getLast?_eq_none_iff]
  | some v => simp

theorem inv_step (h x : P) (proc T : List P) (hinv : Inv h proc T) (hx : ∀ p, (p = h ∨ p ∈ proc) → le p x) :
    Inv h (proc ++ [x]) (step true 2 T x) := by
  obtain ⟨hne, hlast, hmem, hconv, hedge, hleft, htop, hh⟩ := hinv
  obtain ⟨Z, hZ, hpop, hstop⟩ := popAll_spec true 2 T x
  set T' := popAll true 2 T x with hT'
  have hne' : T' ≠ [] := popAll_ne true 2 T x hne
  have hlast' : T'.getLast? = some h := by rw [← hlast, hZ, getLast_suffix Z T' hne']
  have hmem' : ∀ v ∈ T', v = h ∨ v ∈ proc := fun v hv => hmem v (by rw [hZ]; exact List.mem_append_right _ hv)
  have hconv' : Convex T' := convex_suffix Z T' (by rw [← hZ]; exact hconv)
  have hleftT' : ∀ p, (p = h ∨ p ∈ proc) → LeftOf p T' := fun p hp => left_suffix p Z T' (by rw [← hZ]; exact hleft p hp)
  -- the degenerate chain [h, h] loses its top
  have hdeg : T = [h, h] → T' = [h] := by
    intro e; rw [hT', e]; simp [popAll, popCond, cr, sub]
  have hedge' : EdgesPos T' := by
    rcases hedge with he | ⟨e, _⟩
    · exact edges_suffix Z T' (by rw [← hZ]; exact he)
    · rw [hdeg e]; trivial
  have hold : ∀ p, (p = h ∨ p ∈ proc) → le h p := by
    intro p hp; rcases hp with rfl | hp; exact le_refl' _; exact hh p hp
  obtain ⟨a', rest', hT'eq⟩ : ∃ a' rest', T' = a' :: rest' := by
    cases e : T' with
    | nil => exact absurd e hne'
    | cons a r => exact ⟨a, r, rfl⟩
  have ha'old : a' = h ∨ a' ∈ proc := hmem' a' (by rw [hT'eq]; simp)
  have ha'x : le a' x := hx a' ha'old
  -- the left turn at the new top (when it is above another vertex)
  have hturn : ∀ b' r, rest' = b' :: r → 0 < cr (sub a' b') (sub x a') := by
    intro b' r e
    have := hstop a' b' r (by rw [hT'eq, e]) (by omega)
    simp only [popCond, if_true, decide_eq_false_iff_not, not_le] at this
    exact this
  have hstep : step true 2 T x = x :: a' :: rest' := by simp [step, ← hT', hT'eq]
  rw [hstep]
  refine ⟨by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the bottom is still h
    rw [List.getLast?_cons_cons]; rw [← hT'eq]; exact hlast'
  · intro v hv
    simp only [List.mem_cons] at hv
    rcases hv with rfl | hv
    · right; simp
    · rcases hmem' v (by rw [hT'eq]; exact List.mem_cons.2 hv) with e | e
      · left; exact e
      · right; exact List.mem_append_left _ e
  · -- convex
    cases rest' with
    | nil => trivial
    | cons b' r => exact ⟨hturn b' r rfl, by rw [hT'eq] at hconv'; exact hconv'⟩
  · -- edges, or the degenerate chain
    by_cases hxa : x = a'
    · subst hxa
      -- no vertex below: otherwise the top would have been removed
      cases rest' with
      | cons b' r => exact absurd (hturn b' r rfl) (by simp [cr, sub])
      | nil =>
        right
        have : x = h := by
          have := hlast'; rw [hT'eq] at this; simpa using this
        subst this
        refine ⟨rfl, fun p hp => ?_⟩
        rcases List.mem_append.1 hp with hp | hp
        · exact le_antisymm' p x (hx p (Or.inr hp)) (hh p hp)
        · simpa using hp
    · left
      exact ⟨lexPos_of_le_ne a' x ha'x (Ne.symm hxa), by rw [hT'eq] at hedge'; exact hedge'⟩
  · -- every point is left of every edge
    intro p hp
    have hpx : p = x ∨ (p = h ∨ p ∈ proc) := by
      rcases hp with rfl | hp
      · right; left; rfl
      · rcases List.mem_append.1 hp with hp | hp
        · right; right; exact hp
        · left; simpa using hp
    refine ⟨?_, ?_⟩
    · -- the new edge a' → x
      rcases hpx with rfl | hpold
      · exact le_of_eq (by unfold cr sub; ring)
      · rcases le_total' p a' with hpa | hap
        · by_cases e : p = a'
          · subst e; exact le_of_eq (by unfold cr sub; ring)
          · cases rest' with
            | nil =>
              exfalso
              have : a' = h := by have := hlast'; rw [hT'eq] at this; simpa using this
              subst this
              exact e (le_antisymm' p a' hpa (hold p hpold))
            | cons b' r =>
              have hl := hleftT' p hpold; rw [hT'eq] at hl
              have he := hedge'; rw [hT'eq] at he
              exact new_edge_before a' b' x p he.1 ha'x hpa hl.1 (hturn b' r rfl)
        · by_cases e : p = a'
          · subst e; exact le_of_eq (by unfold cr sub; ring)
          · -- something was removed: otherwise a' is the top, the largest point
            have hZne : Z ≠ [] := by
              intro hz; rw [hz, List.nil_append] at hZ
              have := htop p hpold; rw [hZ, hT'eq] at this
              exact e (le_antisymm' p a' this hap)
            obtain ⟨z, hz⟩ : ∃ z, Z.getLast? = some z := by
              cases hzz : Z.getLast? with
              | none => simp [List.getLast?_eq_none_iff] at hzz; exact absurd hzz hZne
              | some z => exact ⟨z, rfl⟩
            have hpz := hpop z a' rest' hZne hz hT'eq
            simp only [popCond, if_true, decide_eq_true_eq] at hpz
            have hTe : T = Z ++ a' :: rest' := by rw [hZ, hT'eq]
            have hl := hleft p hpold; rw [hTe] at hl
            rcases hedge with he | ⟨edeg, hall⟩
            · rw [hTe] at he
              exact new_edge_after a' z x p (edges_adjacent Z z a' rest' hz he) ha'x hap
                (left_adjacent p Z z a' rest' hz hl) hpz
            · -- degenerate: every point so far is h = a'
              exfalso
              have hp' : p = h := by rcases hpold with e' | e'; exact e'; exact hall p e'
              have ha' : a' = h := by
                have := hdeg edeg; rw [hT'eq] at this; simp at this; exact this.1
              exact e (hp'.trans ha'.symm)
    · -- the old edges below a'
      rcases hpx with rfl | hpold
      · cases rest' with
        | nil => trivial
        | cons b' r =>
          rw [hT'eq] at hconv' hedge'
          have hl := left_of_chain p a' b' r hconv' hedge'
            (fun v hv => hx v (hmem' v (by rw [hT'eq]; exact hv))) (by rw [cr_shift]; exact le_of_lt (hturn b' r rfl))
          exact hl
      · have := hleftT' p hpold; rw [hT'eq] at this; exact this
  · -- the top x is the largest
    intro p hp
    show le p x
    rcases hp with rfl | hp
    · exact hx _ (Or.inl rfl)
    · rcases List.mem_append.1 hp with hp | hp
      · exact hx p (Or.inr hp)
      · simp at hp; subst hp; exact le_refl' _
  · intro p hp
    rcases List.mem_append.1 hp with hp | hp
    · exact hh p hp
    · simp at hp; subst hp; exact hx _ (Or.inl rfl)

/-- The pass over points sorted after `h` keeps the invariant. -/
theorem inv_pass (h : P) : ∀ (xs proc T : List P), Inv h proc T → List.Pairwise le ((h :: proc) ++ xs) →
    Inv h (proc ++ xs) (xs.foldl (step true 2) T)
  | [], proc, T, hi, _ => by simpa using hi
  | x :: xs, proc, T, hi, hs => by
      simp only [List.foldl_cons]
      have hx : ∀ p, (p = h ∨ p ∈ proc) → le p x := by
        intro p hp
        have := List.pairwise_append.1 hs
        exact this.2.2 p (by rcases hp with rfl | hp; simp; simp [hp]) x (by simp)
      have := inv_pass h xs (proc ++ [x]) (step true 2 T x) (inv_step h x proc T hi hx)
        (by simpa [List.append_assoc] using hs)
      simpa [List.append_assoc] using this

/-! ## The whole algorithm -/

/-- The lower pass (all points, ascending) and the upper pass (all but the last, descending, never below the lower
chain), then the closed walk without its repeated start: `convex_hull(p, strict)` on sorted points. -/
def lowerStack (strict : Bool) (qs : List P) : List P := qs.foldl (step strict 2) []

def fullStack (strict : Bool) (qs : List P) : List P :=
  (qs.reverse.tail).foldl (step strict ((lowerStack strict qs).length + 1)) (lowerStack strict qs)

def hullList (strict : Bool) (qs : List P) : List P := (fullStack strict qs).reverse.dropLast

end Proofs.ConvexHull
