import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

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

/-- A left turn (`strict`) or a left turn or straight on. -/
def turn (strict : Bool) (c : Int) : Prop := if strict then 0 < c else 0 ≤ c

theorem turn_nonneg (strict : Bool) (c : Int) (h : turn strict c) : 0 ≤ c := by
  unfold turn at h; split at h <;> omega

/-- Every three consecutive vertices turn left (or, not strict, go straight on). -/
def Convex (strict : Bool) : List P → Prop
  | a :: b :: c :: r => turn strict (cr (sub b c) (sub a b)) ∧ Convex strict (b :: c :: r)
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
theorem left_of_chain (strict : Bool) (x : P) : ∀ (a b : P) (r : List P), Convex strict (a :: b :: r) → EdgesPos (a :: b :: r) →
    (∀ v ∈ a :: b :: r, le v x) → 0 ≤ cr (sub a b) (sub x b) → LeftOf x (a :: b :: r) := by
  intro a b r
  induction r generalizing a b with
  | nil => intro _ _ _ h; exact ⟨h, trivial⟩
  | cons c r ih =>
    intro hc he hle h
    refine ⟨h, ih b c (hc.2) he.2 (fun v hv => hle v (List.mem_cons_of_mem _ hv)) ?_⟩
    rw [cr_shift]
    exact cr_trans (sub b c) (sub a b) (sub x b) (lexPos_nn _ he.2.1) he.1 (hle b (by simp))
      (turn_nonneg strict _ hc.1) h

/-- New edge, points before the new top `a'`: they are left of the edge below `a'`, and the chain turns left at `a'`
towards `x`. -/
theorem new_edge_before (a' b' x p : P) (he : lexPos (sub a' b')) (hx : le a' x) (hp : le p a')
    (hleft : 0 ≤ cr (sub a' b') (sub p b')) (hturn : 0 ≤ cr (sub a' b') (sub x a')) :
    0 ≤ cr (sub x a') (sub p a') := by
  have e1 : cr (sub x a') (sub p a') = cr (sub a' p) (sub x a') := by unfold cr sub; ring
  have e2 : cr (sub a' p) (sub a' b') = cr (sub a' b') (sub p b') := by unfold cr sub; ring
  rw [e1]
  exact cr_trans (sub a' p) (sub a' b') (sub x a') hp he hx (by rw [e2]; exact hleft) hturn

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

theorem convex_suffix (strict : Bool) : ∀ (Z T : List P), Convex strict (Z ++ T) → Convex strict T
  | [], _, h => h
  | [_], [], _ => trivial
  | [_], [_], _ => trivial
  | [_], _ :: _ :: _, h => h.2
  | _ :: b :: Z, T, h => by
      apply convex_suffix strict (b :: Z) T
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
def Inv (strict : Bool) (h : P) (proc T : List P) : Prop :=
  T ≠ [] ∧ T.getLast? = some h ∧ (∀ v ∈ T, v = h ∨ v ∈ proc) ∧ Convex strict T ∧
    (EdgesPos T ∨ (strict = true ∧ T = [h, h] ∧ ∀ p ∈ proc, p = h)) ∧ (∀ p, (p = h ∨ p ∈ proc) → LeftOf p T) ∧
    (∀ p, (p = h ∨ p ∈ proc) → le p T.head!) ∧ (∀ p ∈ proc, le h p)

theorem inv_start (strict : Bool) (h : P) : Inv strict h [] [h] := by
  refine ⟨by simp, by simp, by simp, trivial, Or.inl trivial, fun _ _ => trivial, ?_, by simp⟩
  intro p hp; simp at hp; subst hp; exact le_refl' _

theorem getLast_suffix (Z T : List P) (hT : T ≠ []) : (Z ++ T).getLast? = T.getLast? := by
  rw [List.getLast?_append]; cases h : T.getLast? with
  | none => simp_all [List.getLast?_eq_none_iff]
  | some v => simp

theorem popCond_false (strict : Bool) (c : Int) (h : popCond strict c = false) : turn strict c := by
  unfold popCond turn at *; cases strict <;> simp_all

theorem popCond_true (strict : Bool) (c : Int) (h : popCond strict c = true) : c ≤ 0 := by
  unfold popCond at h; cases strict <;> simp_all <;> omega

theorem inv_step (strict : Bool) (h x : P) (proc T : List P) (hinv : Inv strict h proc T)
    (hx : ∀ p, (p = h ∨ p ∈ proc) → le p x) (hdist : strict = false → ∀ p, (p = h ∨ p ∈ proc) → p ≠ x) :
    Inv strict h (proc ++ [x]) (step strict 2 T x) := by
  obtain ⟨hne, hlast, hmem, hconv, hedge, hleft, htop, hh⟩ := hinv
  obtain ⟨Z, hZ, hpop, hstop⟩ := popAll_spec strict 2 T x
  set T' := popAll strict 2 T x with hT'
  have hne' : T' ≠ [] := popAll_ne strict 2 T x hne
  have hlast' : T'.getLast? = some h := by rw [← hlast, hZ, getLast_suffix Z T' hne']
  have hmem' : ∀ v ∈ T', v = h ∨ v ∈ proc := fun v hv => hmem v (by rw [hZ]; exact List.mem_append_right _ hv)
  have hconv' : Convex strict T' := convex_suffix strict Z T' (by rw [← hZ]; exact hconv)
  have hleftT' : ∀ p, (p = h ∨ p ∈ proc) → LeftOf p T' := fun p hp => left_suffix p Z T' (by rw [← hZ]; exact hleft p hp)
  -- the degenerate chain [h, h] loses its top
  have hdeg : strict = true → T = [h, h] → T' = [h] := by
    intro hs e; rw [hT', e, hs]; simp [popAll, popCond, cr, sub]
  have hedge' : EdgesPos T' := by
    rcases hedge with he | ⟨hs, e, _⟩
    · exact edges_suffix Z T' (by rw [← hZ]; exact he)
    · rw [hdeg hs e]; trivial
  have hold : ∀ p, (p = h ∨ p ∈ proc) → le h p := by
    intro p hp; rcases hp with rfl | hp; exact le_refl' _; exact hh p hp
  obtain ⟨a', rest', hT'eq⟩ : ∃ a' rest', T' = a' :: rest' := by
    cases e : T' with
    | nil => exact absurd e hne'
    | cons a r => exact ⟨a, r, rfl⟩
  have ha'old : a' = h ∨ a' ∈ proc := hmem' a' (by rw [hT'eq]; simp)
  have ha'x : le a' x := hx a' ha'old
  -- the left turn at the new top (when it is above another vertex)
  have hturn : ∀ b' r, rest' = b' :: r → turn strict (cr (sub a' b') (sub x a')) := by
    intro b' r e
    exact popCond_false strict _ (hstop a' b' r (by rw [hT'eq, e]) (by omega))
  have hstep : step strict 2 T x = x :: a' :: rest' := by simp [step, ← hT', hT'eq]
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
      cases hsb : strict with
      | false => exact absurd rfl (hdist hsb x ha'old)
      | true =>
      -- no vertex below: otherwise the top would have been removed
      cases rest' with
      | cons b' r => have := hturn b' r rfl; rw [hsb] at this; exact absurd this (by simp [turn, cr, sub])
      | nil =>
        right
        refine ⟨rfl, ?_⟩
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
              exact new_edge_before a' b' x p he.1 ha'x hpa hl.1 (turn_nonneg _ _ (hturn b' r rfl))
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
            have hpz := popCond_true strict _ (hpop z a' rest' hZne hz hT'eq)
            have hTe : T = Z ++ a' :: rest' := by rw [hZ, hT'eq]
            have hl := hleft p hpold; rw [hTe] at hl
            rcases hedge with he | ⟨hsd, edeg, hall⟩
            · rw [hTe] at he
              exact new_edge_after a' z x p (edges_adjacent Z z a' rest' hz he) ha'x hap
                (left_adjacent p Z z a' rest' hz hl) hpz
            · -- degenerate: every point so far is h = a'
              exfalso
              have hp' : p = h := by rcases hpold with e' | e'; exact e'; exact hall p e'
              have ha' : a' = h := by
                have := hdeg hsd edeg; rw [hT'eq] at this; simp at this; exact this.1
              exact e (hp'.trans ha'.symm)
    · -- the old edges below a'
      rcases hpx with rfl | hpold
      · cases rest' with
        | nil => trivial
        | cons b' r =>
          rw [hT'eq] at hconv' hedge'
          have hl := left_of_chain strict p a' b' r hconv' hedge'
            (fun v hv => hx v (hmem' v (by rw [hT'eq]; exact hv))) (by rw [cr_shift]; exact turn_nonneg _ _ (hturn b' r rfl))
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
theorem inv_pass (strict : Bool) (h : P) : ∀ (xs proc T : List P), Inv strict h proc T →
    List.Pairwise le ((h :: proc) ++ xs) → (strict = false → List.Pairwise (· ≠ ·) ((h :: proc) ++ xs)) →
    Inv strict h (proc ++ xs) (xs.foldl (step strict 2) T)
  | [], proc, T, hi, _, _ => by simpa using hi
  | x :: xs, proc, T, hi, hs, hd => by
      simp only [List.foldl_cons]
      have hx : ∀ p, (p = h ∨ p ∈ proc) → le p x := by
        intro p hp
        have := List.pairwise_append.1 hs
        exact this.2.2 p (by rcases hp with rfl | hp; simp; simp [hp]) x (by simp)
      have hdist : strict = false → ∀ p, (p = h ∨ p ∈ proc) → p ≠ x := by
        intro hsf p hp
        have := List.pairwise_append.1 (hd hsf)
        exact this.2.2 p (by rcases hp with rfl | hp; simp; simp [hp]) x (by simp)
      have := inv_pass strict h xs (proc ++ [x]) (step strict 2 T x) (inv_step strict h x proc T hi hx hdist)
        (by simpa [List.append_assoc] using hs) (fun hsf => by simpa [List.append_assoc] using hd hsf)
      simpa [List.append_assoc] using this

/-! ## The whole algorithm -/

/-- The lower pass (all points, ascending) and the upper pass (all but the last, descending, never below the lower
chain), then the closed walk without its repeated start: `convex_hull(p, strict)` on sorted points. -/
def lowerStack (strict : Bool) (qs : List P) : List P := qs.foldl (step strict 2) []

def fullStack (strict : Bool) (qs : List P) : List P :=
  (qs.reverse.tail).foldl (step strict ((lowerStack strict qs).length + 1)) (lowerStack strict qs)

def hullList (strict : Bool) (qs : List P) : List P := (fullStack strict qs).reverse.dropLast

/-! ## Reflection through the origin -/

def neg (v : P) : P := (-v.1, -v.2)

theorem cr_neg (u v : P) : cr (neg u) (neg v) = cr u v := by unfold cr neg; ring

theorem sub_neg (a b : P) : sub (neg a) (neg b) = neg (sub a b) := by
  unfold sub neg; ext <;> simp <;> ring

theorem le_neg (a b : P) : le (neg a) (neg b) ↔ le b a := by
  unfold le lexNN lexPos sub neg
  simp only [Prod.ext_iff, Prod.mk.injEq]
  constructor <;> intro h <;> rcases h with (h | ⟨h, h'⟩) | ⟨h, h'⟩ <;> omega

theorem popAll_neg (strict : Bool) (lim : Nat) : ∀ (st : List P) (x : P),
    popAll strict lim (st.map neg) (neg x) = (popAll strict lim st x).map neg
  | [], _ => by simp [popAll]
  | [a], _ => by simp [popAll]
  | a :: b :: r, x => by
      simp only [List.map_cons, popAll, sub_neg, cr_neg, List.length_map]
      split
      · rw [← List.map_cons]; exact popAll_neg strict lim (b :: r) x
      · simp

theorem pass_neg (strict : Bool) (lim : Nat) : ∀ (xs st : List P),
    (xs.map neg).foldl (step strict lim) (st.map neg) = (xs.foldl (step strict lim) st).map neg
  | [], _ => by simp
  | x :: xs, st => by
      simp only [List.map_cons, List.foldl_cons]
      rw [show step strict lim (st.map neg) (neg x) = (step strict lim st x).map neg by
        simp [step, popAll_neg]]
      exact pass_neg strict lim xs _

theorem convex_neg (strict : Bool) : ∀ T : List P, Convex strict (T.map neg) ↔ Convex strict T
  | [] => by simp [Convex]
  | [_] => by simp [Convex]
  | [_, _] => by simp [Convex]
  | a :: b :: c :: r => by
      simp only [List.map_cons, Convex, sub_neg, cr_neg]
      rw [← List.map_cons, ← List.map_cons, convex_neg strict (b :: c :: r)]

theorem left_neg (p : P) : ∀ T : List P, LeftOf (neg p) (T.map neg) ↔ LeftOf p T
  | [] => by simp [LeftOf]
  | [_] => by simp [LeftOf]
  | a :: b :: r => by
      simp only [List.map_cons, LeftOf, sub_neg, cr_neg]
      rw [← List.map_cons, left_neg p (b :: r)]

theorem neg_neg' (v : P) : neg (neg v) = v := by unfold neg; simp

/-! ## The junctions -/

/-- Opposite directions with every point on the left of both: the points are on the line. -/
theorem opposite_zero (x y w : P) (hx : lexPos x) (hy : lexPos (neg y)) (hxy : cr x y = 0)
    (h1 : 0 ≤ cr x w) (h2 : 0 ≤ cr y w) : cr x w = 0 := by
  unfold lexPos at hx hy
  unfold neg at hy
  unfold cr at *
  simp only at hy
  have ex : (x.1 * y.2 - x.2 * y.1) * w.1 = (w.1 * y.2 - w.2 * y.1) * x.1 + (x.1 * w.2 - x.2 * w.1) * y.1 := by ring
  have ey : (x.1 * y.2 - x.2 * y.1) * w.2 = (w.1 * y.2 - w.2 * y.1) * x.2 + (x.1 * w.2 - x.2 * w.1) * y.2 := by ring
  rw [hxy] at ex ey
  rcases hx with hx | ⟨hx0, hx2⟩
  · rcases hy with hy | ⟨hy0, hy2⟩
    · nlinarith
    · exfalso; rw [show y.1 = 0 by omega] at hxy; nlinarith
  · rw [hx0] at hxy ex ey ⊢
    have hy1 : y.1 = 0 := by nlinarith
    rcases hy with hy | ⟨_, hy2⟩
    · omega
    · rw [hy1] at h2
      rw [hx0] at h1
      have w1a : w.1 ≤ 0 := by
        by_contra hc; push_neg at hc; nlinarith
      have w1b : 0 ≤ w.1 := by
        by_contra hc; push_neg at hc; nlinarith
      have : w.1 = 0 := by omega
      rw [this]; ring

/-- Points on a line through `o` in a nonzero direction `x`: every three are collinear. -/
theorem collinear_of_line (x o a b c : P) (hx : x ≠ (0, 0)) (ha : cr x (sub a o) = 0) (hb : cr x (sub b o) = 0)
    (hc : cr x (sub c o) = 0) : cr (sub b a) (sub c a) = 0 := by
  unfold cr sub at *
  simp only at *
  have h1 : x.1 * ((b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)) = 0 := by
    linear_combination (b.1 - a.1) * (hc - ha) - (c.1 - a.1) * (hb - ha)
  have h2 : x.2 * ((b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)) = 0 := by
    linear_combination (b.2 - a.2) * (hc - ha) - (c.2 - a.2) * (hb - ha)
  by_cases hx1 : x.1 = 0
  · have hx2 : x.2 ≠ 0 := by intro h; apply hx; exact Prod.ext hx1 h
    rcases mul_eq_zero.1 h2 with h | h
    · exact absurd h hx2
    · exact h
  · rcases mul_eq_zero.1 h1 with h | h
    · exact absurd h hx1
    · exact h

theorem lexPos_ne (x : P) (h : lexPos x) : x ≠ (0, 0) := by
  intro e; subst e; unfold lexPos at h; simp at h

/-- The junction turn: strict unless every point is on one line. -/
theorem junction (pts : List P) (o x y : P) (hx : lexPos x) (hy : lexPos (neg y))
    (hleft : ∀ p ∈ pts, 0 ≤ cr x (sub p o) ∧ 0 ≤ cr y (sub p o)) (hxy0 : 0 ≤ cr x y)
    (hnc : ∃ a ∈ pts, ∃ b ∈ pts, ∃ c ∈ pts, cr (sub b a) (sub c a) ≠ 0) : 0 < cr x y := by
  rcases lt_or_eq_of_le hxy0 with h | h
  · exact h
  · exfalso
    obtain ⟨a, ha, b, hb, c, hc, hne⟩ := hnc
    apply hne
    have line := fun p (hp : p ∈ pts) => opposite_zero x y (sub p o) hx hy h.symm (hleft p hp).1 (hleft p hp).2
    exact collinear_of_line x o a b c (lexPos_ne x hx) (line a ha) (line b hb) (line c hc)

/-! ## List facts about the passes -/

theorem pass_snoc (strict : Bool) (lim : Nat) (xs : List P) (y : P) (st : List P) :
    (xs ++ [y]).foldl (step strict lim) st = step strict lim (xs.foldl (step strict lim) st) y := by
  simp [List.foldl_append]

theorem pass_head (strict : Bool) (lim : Nat) (xs st : List P) (h : xs ≠ []) :
    (xs.foldl (step strict lim) st).head? = xs.getLast? := by
  rw [← List.dropLast_concat_getLast h, pass_snoc]
  simp [step]

theorem pass_ne (strict : Bool) (lim : Nat) : ∀ (xs st : List P), st ≠ [] → xs.foldl (step strict lim) st ≠ []
  | [], _, h => h
  | x :: xs, st, _ => pass_ne strict lim xs _ (by simp [step])

theorem pass_two (strict : Bool) (lim : Nat) (xs st : List P) (hx : xs ≠ []) (hs : st ≠ []) :
    2 ≤ (xs.foldl (step strict lim) st).length := by
  rw [← List.dropLast_concat_getLast hx, pass_snoc]
  have := popAll_ne strict lim _ (xs.getLast hx) (pass_ne strict lim xs.dropLast st hs)
  simp only [step, List.length_cons]
  have : 1 ≤ (popAll strict lim (List.foldl (step strict lim) st xs.dropLast) (xs.getLast hx)).length := by
    cases e : popAll strict lim (List.foldl (step strict lim) st xs.dropLast) (xs.getLast hx) with
    | nil => exact absurd e this
    | cons _ _ => simp
  omega

theorem edges_last : ∀ (Z : List P) (c h : P), EdgesPos (Z ++ [c, h]) → lexPos (sub c h)
  | [], c, h, he => he.1
  | [_], c, h, he => he.2.1
  | _ :: b :: Z, c, h, he => edges_last (b :: Z) c h he.2

theorem left_last (p : P) : ∀ (Z : List P) (c h : P), LeftOf p (Z ++ [c, h]) → 0 ≤ cr (sub c h) (sub p h)
  | [], c, h, hl => hl.1
  | [_], c, h, hl => hl.2.1
  | _ :: b :: Z, c, h, hl => left_last p (b :: Z) c h hl.2

/-- A list of length at least two ends with its last two elements. -/
theorem split_last (T : List P) (h : 2 ≤ T.length) :
    T = T.take (T.length - 2) ++ [T[T.length - 2]!, T[T.length - 1]!] := by
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    by_cases hi : i < T.length - 2
    · rw [List.getElem_append_left (by simp; omega)]; simp
    · rw [List.getElem_append_right (by simp; omega)]
      have : i - (T.take (T.length - 2)).length = i - (T.length - 2) := by simp [show T.length - 2 ≤ T.length by omega]
      simp only [this]
      rcases (show i = T.length - 2 ∨ i = T.length - 1 by omega) with rfl | rfl
      · simp [getElem!_pos T (T.length - 2) (by omega)]
      · simp [show T.length - 1 - (T.length - 2) = 1 by omega, getElem!_pos T (T.length - 1) (by omega)]

/-- Opposite edge directions at a common point with every point left of both: parallel only if all points are on
one line. -/
theorem junction_zero (pts : List P) (o x y : P) (hx : lexPos x) (hy : lexPos (neg y))
    (hleft : ∀ p ∈ pts, 0 ≤ cr x (sub p o) ∧ 0 ≤ cr y (sub p o)) (hxy : cr x y = 0) :
    ∀ a ∈ pts, ∀ b ∈ pts, ∀ c ∈ pts, cr (sub b a) (sub c a) = 0 := by
  intro a ha b hb c hc
  have line := fun p (hp : p ∈ pts) => opposite_zero x y (sub p o) hx hy hxy (hleft p hp).1 (hleft p hp).2
  exact collinear_of_line x o a b c (lexPos_ne x hx) (line a ha) (line b hb) (line c hc)

theorem neg_inj' (a b : P) (h : neg a = neg b) : a = b := by
  have := congrArg neg h; rwa [neg_neg', neg_neg'] at this

theorem lowerStack_cons (strict : Bool) (q0 : P) (rest : List P) :
    lowerStack strict (q0 :: rest) = rest.foldl (step strict 2) [q0] := by
  simp [lowerStack, step, popAll]

/-- `H` is the convex hull of `pts`, as the strict `convex_hull` returns it: the lower chain `L` and the upper chain `U`
(top first) meet at their ends, `H` lists `L` bottom up and then `U` bottom up without the repeated ends; both chains are
convex, their vertices are points of `pts`, every point is on or left of every edge, and unless all points are on one
line the walk also turns left at both meeting points. -/
def HullOf (strict : Bool) (pts H : List P) : Prop :=
  ∃ L U : List P, H = L.reverse.dropLast ++ U.reverse.dropLast ∧ 2 ≤ L.length ∧ 2 ≤ U.length ∧
    L.head? = U.getLast? ∧ L.getLast? = U.head? ∧ Convex strict L ∧ Convex strict U ∧ (∀ v ∈ L ++ U, v ∈ pts) ∧
    (∀ p ∈ pts, LeftOf p L ∧ LeftOf p U) ∧
    ((strict = false ∨ ∃ a ∈ pts, ∃ b ∈ pts, ∃ c ∈ pts, cr (sub b a) (sub c a) ≠ 0) →
      turn strict (cr (sub L[0]! L[1]!) (sub U[U.length - 2]! L[0]!)) ∧
      turn strict (cr (sub U[0]! U[1]!) (sub L[L.length - 2]! U[0]!)))

/-- **Correctness of the strict monotone chain.** For points sorted lexicographically (at least two), the hull is the
lower chain `L` (from the last point down to the first, top first) and the upper chain `U` (from the first point down
to the last), each without its final vertex. Both chains are convex, their vertices are input points, every input point
is on or left of every edge, and unless all points are collinear the hull also turns left at both junctions. -/
theorem hull_correct (strict : Bool) (qs : List P) (hs : List.Pairwise le qs) (hd : strict = false → qs.Nodup)
    (hn : 2 ≤ qs.length) :
    ∃ L U : List P, hullList strict qs = L.reverse.dropLast ++ U.reverse.dropLast ∧
      L.head? = qs.getLast? ∧ L.getLast? = qs.head? ∧ U.head? = qs.head? ∧ U.getLast? = qs.getLast? ∧
      2 ≤ L.length ∧ 2 ≤ U.length ∧ Convex strict L ∧ Convex strict U ∧ (∀ v ∈ L ++ U, v ∈ qs) ∧
      (∀ p ∈ qs, LeftOf p L ∧ LeftOf p U) ∧
      ((strict = false ∨ ∃ a ∈ qs, ∃ b ∈ qs, ∃ c ∈ qs, cr (sub b a) (sub c a) ≠ 0) →
        turn strict (cr (sub L[0]! L[1]!) (sub U[U.length - 2]! L[0]!)) ∧
        turn strict (cr (sub U[0]! U[1]!) (sub L[L.length - 2]! U[0]!))) := by
  obtain ⟨q0, rest, rfl⟩ : ∃ q0 rest, qs = q0 :: rest := by
    cases qs with
    | nil => simp at hn
    | cons a r => exact ⟨a, r, rfl⟩
  have hrest : rest ≠ [] := by intro h; subst h; simp at hn
  set qL := (q0 :: rest).getLast (by simp) with hqL
  -- the lower chain
  set L := lowerStack strict (q0 :: rest) with hLdef
  have hL : L = rest.foldl (step strict 2) [q0] := lowerStack_cons strict q0 rest
  have hinvL : Inv strict q0 rest L := by
    have := inv_pass strict q0 rest [] [q0] (inv_start strict q0) (by simpa using hs)
      (fun hsf => by rw [List.singleton_append]; exact hd hsf)
    simpa [hL] using this
  obtain ⟨hLne, hLlast, hLmem, hLconv, hLedge, hLleft, _, _⟩ := hinvL
  have hLhead : L.head? = some qL := by
    rw [hL, pass_head strict 2 rest [q0] hrest, hqL, List.getLast_cons hrest, List.getLast?_eq_some_getLast hrest]
  have hL2 : 2 ≤ L.length := by rw [hL]; exact pass_two strict 2 rest [q0] hrest (by simp)
  obtain ⟨Lt, hLt⟩ : ∃ Lt, L = qL :: Lt := by
    cases e : L with
    | nil => exact absurd e hLne
    | cons a r => rw [e] at hLhead; simp at hLhead; exact ⟨r, by rw [hLhead]⟩
  -- the upper chain
  set xs := (q0 :: rest).reverse.tail with hxs
  have hrev : (q0 :: rest).reverse = qL :: xs := by
    rw [hxs, hqL]
    cases e : (q0 :: rest).reverse with
    | nil => simp at e
    | cons a r =>
      simp only [List.tail_cons, List.cons.injEq, and_true]
      have := congrArg List.head? e
      rw [List.head?_reverse] at this
      simp [List.getLast?_eq_getLast] at this
      exact this.symm
  have hxsne : xs ≠ [] := by
    intro h; rw [h] at hrev
    have hlen := congrArg List.length hrev
    simp at hlen
    exact hrest hlen
  have hxslast : xs.getLast? = some q0 := by
    have := congrArg List.getLast? hrev
    rw [List.getLast?_reverse] at this
    obtain ⟨b, xs', hb⟩ : ∃ b xs', xs = b :: xs' := by
      cases e : xs with
      | nil => exact absurd e hxsne
      | cons b r => exact ⟨b, r, rfl⟩
    rw [hb] at this ⊢
    simp only [List.head?_cons, List.getLast?_cons_cons] at this
    exact this.symm
  set U := xs.foldl (step strict 2) [qL] with hUdef
  have hfull : fullStack strict (q0 :: rest) = U ++ Lt := by
    unfold fullStack
    rw [← hLdef, hLt, ← hxs]
    have := pass_append strict xs [qL] Lt (by simp)
    simpa [show Lt.length + 2 = (qL :: Lt).length + 1 by simp] using this
  have hpw : List.Pairwise le (neg qL :: xs.map neg) := by
    have h1 : List.Pairwise (fun a b => le b a) ((q0 :: rest).reverse) := List.pairwise_reverse.2 hs
    rw [hrev] at h1
    have h2 := (List.pairwise_map (f := neg) (R := le)).2 (h1.imp (fun {a b} h => (le_neg a b).2 h))
    simpa using h2
  have hpd : strict = false → List.Pairwise (· ≠ ·) (neg qL :: xs.map neg) := by
    intro hsf
    have h1 : List.Pairwise (· ≠ ·) ((q0 :: rest).reverse) :=
      List.pairwise_reverse.2 ((hd hsf).imp (fun h => Ne.symm h))
    rw [hrev] at h1
    have h2 : List.Pairwise (· ≠ ·) ((qL :: xs).map neg) :=
      List.pairwise_map.2 (h1.imp (fun {a b} h e => h (neg_inj' a b e)))
    simpa using h2
  have hinvU : Inv strict (neg qL) (xs.map neg) (U.map neg) := by
    have := inv_pass strict (neg qL) (xs.map neg) [] [neg qL] (inv_start strict _) (by simpa using hpw)
      (fun hsf => by rw [List.singleton_append]; exact hpd hsf)
    rw [show [neg qL] = [qL].map neg by simp, pass_neg] at this
    simpa using this
  obtain ⟨hUne, hUlast, hUmem, hUconv, hUedge, hUleft, _, _⟩ := hinvU
  have hUne' : U ≠ [] := by intro h; rw [h] at hUne; simp at hUne
  have hU2 : 2 ≤ U.length := pass_two strict 2 xs [qL] hxsne (by simp)
  have hUhead : U.head? = some q0 := by rw [hUdef, pass_head strict 2 xs [qL] hxsne, hxslast]
  have hUlast' : U.getLast? = some qL := by
    rw [List.getLast?_map] at hUlast
    cases e : U.getLast? with
    | none => rw [e] at hUlast; simp at hUlast
    | some v => rw [e] at hUlast; simp at hUlast; rw [neg_inj' v qL hUlast]
  have hmemqs : ∀ v, v = qL ∨ v ∈ xs → v ∈ q0 :: rest := by
    intro v hv
    have : v ∈ (q0 :: rest).reverse := by rw [hrev]; rcases hv with rfl | hv; simp; simp [hv]
    exact List.mem_reverse.1 this
  have hqsmem : ∀ p ∈ q0 :: rest, p = qL ∨ p ∈ xs := by
    intro p hp
    have : p ∈ (q0 :: rest).reverse := List.mem_reverse.2 hp
    rw [hrev] at this; exact List.mem_cons.1 this
  have hUleft' : ∀ p ∈ q0 :: rest, LeftOf p U := by
    intro p hp
    rw [← left_neg]
    apply hUleft
    rcases hqsmem p hp with rfl | h
    · left; rfl
    · right; exact List.mem_map_of_mem h
  refine ⟨L, U, ?_, ?_, ?_, ?_, ?_, hL2, hU2, hLconv, (convex_neg strict U).1 hUconv, ?_, ?_, ?_⟩
  · unfold hullList
    rw [hfull, hLt, List.reverse_append, List.dropLast_append_of_ne_nil (by simp [hUne'])]
    simp
  · rw [hLhead, List.getLast?_eq_some_getLast (by simp)]
  · rw [hLlast]; rfl
  · rw [hUhead]; rfl
  · rw [hUlast', List.getLast?_eq_some_getLast (by simp)]
  · intro v hv
    rcases List.mem_append.1 hv with hv | hv
    · rcases hLmem v hv with rfl | h
      · simp
      · simp [h]
    · have : neg v ∈ U.map neg := List.mem_map_of_mem hv
      rcases hUmem _ this with h | h
      · exact hmemqs v (Or.inl (neg_inj' v qL h))
      · obtain ⟨w, hw, hwv⟩ := List.mem_map.1 h
        exact hmemqs v (Or.inr (by rw [← neg_inj' w v hwv]; exact hw))
  · intro p hp
    exact ⟨hLleft p (List.mem_cons.1 hp), hUleft' p hp⟩
  · intro hcase
    have hmemL : ∀ v ∈ L, v ∈ q0 :: rest := by
      intro v hv; rcases hLmem v hv with rfl | h; simp; simp [h]
    have hmemU : ∀ v ∈ U, v ∈ q0 :: rest := by
      intro v hv
      have : neg v ∈ U.map neg := List.mem_map_of_mem hv
      rcases hUmem _ this with h | h
      · exact hmemqs v (Or.inl (neg_inj' v qL h))
      · obtain ⟨w, hw, hwv⟩ := List.mem_map.1 h
        exact hmemqs v (Or.inr (by rw [← neg_inj' w v hwv]; exact hw))
    have hULast : U[U.length - 1]! = qL := by
      rw [List.getLast?_eq_getElem?] at hUlast'
      rw [getElem!_pos U (U.length - 1) (by omega)]
      rw [List.getElem?_eq_getElem (by omega)] at hUlast'
      simpa using hUlast'
    have hLLast : L[L.length - 1]! = q0 := by
      rw [List.getLast?_eq_getElem?] at hLlast
      rw [getElem!_pos L (L.length - 1) (by omega)]
      rw [List.getElem?_eq_getElem (by omega)] at hLlast
      simpa using hLlast
    have hsplitU := split_last U hU2
    have hsplitL := split_last L hL2
    rw [hULast] at hsplitU
    rw [hLLast] at hsplitL
    obtain ⟨b, Lr, hLb⟩ : ∃ b Lr, Lt = b :: Lr := by
      cases e : Lt with
      | nil => rw [hLt, e] at hL2; simp at hL2
      | cons b r => exact ⟨b, r, rfl⟩
    obtain ⟨u, Ur, hUu⟩ : ∃ u Ur, U = q0 :: u :: Ur := by
      cases e : U with
      | nil => exact absurd e hUne'
      | cons a r =>
        rw [e] at hUhead; simp at hUhead; subst hUhead
        cases r with
        | nil => rw [e] at hU2; simp at hU2
        | cons u r' => exact ⟨u, r', rfl⟩
    have hL0 : L[0]! = qL := by rw [hLt]; rfl
    have hL1 : L[1]! = b := by rw [hLt, hLb]; rfl
    have hU0 : U[0]! = q0 := by rw [hUu]; rfl
    have hU1 : U[1]! = u := by rw [hUu]; rfl
    rw [hL0, hL1, hU0, hU1]
    set c := U[U.length - 2]! with hc
    set w := L[L.length - 2]! with hw
    have hcq : c ∈ q0 :: rest := hmemU c (by rw [hsplitU]; simp)
    have hwq : w ∈ q0 :: rest := hmemL w (by rw [hsplitL]; simp)
    -- every point is left of the four edges at the junctions
    have hleft1 : ∀ p ∈ q0 :: rest, 0 ≤ cr (sub qL b) (sub p qL) ∧ 0 ≤ cr (sub c qL) (sub p qL) := by
      intro p hp
      refine ⟨?_, ?_⟩
      · have := (hLleft p (List.mem_cons.1 hp)); rw [hLt, hLb] at this; rw [← cr_shift]; exact this.1
      · have := hUleft' p hp; rw [hsplitU] at this; exact left_last p _ _ _ this
    have hleft2 : ∀ p ∈ q0 :: rest, 0 ≤ cr (sub w q0) (sub p q0) ∧ 0 ≤ cr (sub q0 u) (sub p q0) := by
      intro p hp
      refine ⟨?_, ?_⟩
      · have := (hLleft p (List.mem_cons.1 hp)); rw [hsplitL] at this; exact left_last p _ _ _ this
      · have := hUleft' p hp; rw [hUu] at this; rw [← cr_shift]; exact this.1
    have hxy0 : 0 ≤ cr (sub qL b) (sub c qL) := (hleft1 c hcq).1
    have hyx0 : 0 ≤ cr (sub q0 u) (sub w q0) := (hleft2 w hwq).2
    cases hst : strict with
    | false => simp only [turn]; exact ⟨hxy0, hyx0⟩
    | true =>
    have hnc : ∃ a ∈ q0 :: rest, ∃ b ∈ q0 :: rest, ∃ c ∈ q0 :: rest, cr (sub b a) (sub c a) ≠ 0 := by
      rcases hcase with h | h
      · rw [hst] at h; exact absurd h (by simp)
      · exact h
    simp only [turn, if_true]
    -- all points equal would make every triple collinear
    have alleq : ∀ c0 : P, ¬ (∀ p ∈ q0 :: rest, p = c0) := by
      intro c0 hall
      obtain ⟨a, ha, b, hb, c, hc, hne⟩ := hnc
      rw [hall a ha, hall b hb, hall c hc] at hne
      exact hne (by unfold cr sub; ring)
    have hLe : EdgesPos L := by
      rcases hLedge with h | ⟨_, _, hall⟩
      · exact h
      · exfalso; apply alleq q0; intro p hp
        rcases List.mem_cons.1 hp with h | h; exact h; exact hall p h
    have hUe : EdgesPos (U.map neg) := by
      rcases hUedge with h | ⟨_, _, hall⟩
      · exact h
      · exfalso; apply alleq qL; intro p hp
        rcases hqsmem p hp with h | h
        · exact h
        · exact neg_inj' p qL (hall (neg p) (List.mem_map_of_mem h))
    obtain ⟨a0, ha0, b0, hb0, c0, hc0, hne0⟩ := hnc
    constructor
    · -- the turn at the last point: lower edge b → qL, upper edge qL → c
      have hx : lexPos (sub qL b) := by have := hLe; rw [hLt, hLb] at this; exact this.1
      have hy : lexPos (neg (sub c qL)) := by
        have := hUe; rw [hsplitU, List.map_append] at this
        have := edges_last _ _ _ this; rwa [sub_neg] at this
      rcases lt_or_eq_of_le hxy0 with h | h
      · exact h
      · exact absurd (junction_zero _ qL _ _ hx hy hleft1 h.symm a0 ha0 b0 hb0 c0 hc0) hne0
    · -- the turn at the first point: upper edge u → q0, lower edge q0 → w
      have hx : lexPos (sub w q0) := by
        have := hLe; rw [hsplitL] at this; exact edges_last _ _ _ this
      have hy : lexPos (neg (sub q0 u)) := by
        have := hUe; rw [hUu] at this; have := this.1; rwa [sub_neg] at this
      rcases lt_or_eq_of_le hyx0 with h | h
      · exact h
      · have hxy : cr (sub w q0) (sub q0 u) = 0 := by
          have : cr (sub w q0) (sub q0 u) = -cr (sub q0 u) (sub w q0) := by unfold cr; ring
          rw [this, ← h]; simp
        exact absurd (junction_zero _ q0 _ _ hx hy hleft2 hxy a0 ha0 b0 hb0 c0 hc0) hne0

theorem hull_of (strict : Bool) (qs pts : List P) (hs : List.Pairwise le qs) (hd : strict = false → qs.Nodup)
    (hn : 2 ≤ qs.length) (hp : qs.Perm pts) :
    HullOf strict pts (hullList strict qs) := by
  obtain ⟨L, U, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hull_correct strict qs hs hd hn
  have hmem : ∀ v, v ∈ qs ↔ v ∈ pts := fun v => hp.mem_iff
  refine ⟨L, U, h1, h6, h7, by rw [h2, h5], by rw [h3, h4], h8, h9, fun v hv => (hmem v).1 (h10 v hv),
    fun p hpp => h11 p ((hmem p).2 hpp), fun hnc => h12 ?_⟩
  rcases hnc with h | ⟨a, ha, b, hb, c, hc, hne⟩
  · exact Or.inl h
  · exact Or.inr ⟨a, (hmem a).2 ha, b, (hmem b).2 hb, c, (hmem c).2 hc, hne⟩

end Proofs.ConvexHull
