import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # The triangles of a graph (the mathematics of `cp::enumerate_triangles`)

The edge `e < m` joins `f e` and `t e`. Every edge is an arc to the vertex of the larger degree (`Lt`), `L m u` are the ends
of the arcs of `u` (at most `sqrt (2 m)`, `length_L`), and `tris` are the triples of the algorithm. `tris_nodup`,
`mem_tris`: their sets of vertices are the triangles, each once. -/

open scoped BigOperators

namespace Proofs.Math.Triangles

variable (f t : Nat → Nat) (m : Nat)

/-- The degree in the first `k` edges. -/
def deg : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, v => deg k v + (if f k = v then 1 else 0) + if t k = v then 1 else 0

/-- The order of the vertices by the degrees. -/
def Lt (a b : Nat) : Prop := deg f t m a < deg f t m b ∨ (deg f t m a = deg f t m b ∧ a < b)

instance (a b : Nat) : Decidable (Lt f t m a b) := by unfold Lt; infer_instance

def src (e : Nat) : Nat := if Lt f t m (f e) (t e) then f e else t e

def dst (e : Nat) : Nat := if Lt f t m (f e) (t e) then t e else f e

/-- The ends of the arcs of `u` in the first `k` edges. -/
def L : Nat → Nat → List Nat
  | 0, _ => []
  | k + 1, u => L k u ++ if src f t m k = u then [dst f t m k] else []

/-- The triples with the first two vertices `u`, `v`. -/
def third (u v : Nat) : List (Nat × Nat × Nat) :=
  ((L f t m m v).filter fun w => decide (w ∈ L f t m m u)).map fun w => (u, v, w)

def second (u : Nat) : List (Nat × Nat × Nat) := (L f t m m u).flatMap (third f t m u)

def tris : Nat → List (Nat × Nat × Nat)
  | 0 => []
  | k + 1 => tris k ++ second f t m k

/-- The set of the vertices of a triple. -/
def key (x : Nat × Nat × Nat) : Finset Nat := {x.1, x.2.1, x.2.2}

def Adj (a b : Nat) : Prop := ∃ e < m, (f e = a ∧ t e = b) ∨ (f e = b ∧ t e = a)

/-- The set of three vertices adjacent to each other. -/
def Triangle (S : Finset Nat) : Prop := ∃ a b c, Adj f t m a b ∧ Adj f t m b c ∧ Adj f t m a c ∧ S = {a, b, c}

/-- A simple graph on `0, ..., n - 1`. -/
structure Simple (n : Nat) : Prop where
  lt : ∀ e < m, f e < n ∧ t e < n
  ne : ∀ e < m, f e ≠ t e
  inj : ∀ e < m, ∀ e' < m, (f e = f e' ∧ t e = t e') ∨ (f e = t e' ∧ t e = f e') → e = e'

variable {f t m} {n : Nat}

theorem Lt.asymm {a b : Nat} (h : Lt f t m a b) : ¬ Lt f t m b a := by unfold Lt at *; omega

theorem Lt.total {a b : Nat} (h : a ≠ b) : Lt f t m a b ∨ Lt f t m b a := by unfold Lt; omega

theorem Lt.trans {a b c : Nat} (h : Lt f t m a b) (h' : Lt f t m b c) : Lt f t m a c := by unfold Lt at *; omega

theorem ends (e : Nat) : (src f t m e = f e ∧ dst f t m e = t e) ∨ (src f t m e = t e ∧ dst f t m e = f e) := by
  unfold src dst; split
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

theorem src_lt (h : Simple f t m n) {e : Nat} (he : e < m) : Lt f t m (src f t m e) (dst f t m e) := by
  unfold src dst; split
  · assumption
  · exact (Lt.total (h.ne e he)).resolve_left (by assumption)

theorem mem_Lk {k u v : Nat} : v ∈ L f t m k u ↔ ∃ e < k, src f t m e = u ∧ dst f t m e = v := by
  induction k with
  | zero => simp [L]
  | succ k ih =>
    simp only [L, List.mem_append, ih]
    constructor
    · rintro (⟨e, he, h⟩ | h)
      · exact ⟨e, by omega, h⟩
      · split at h
        · rename_i c
          rw [List.mem_singleton] at h
          exact ⟨k, by omega, c, h.symm⟩
        · simp at h
    · rintro ⟨e, he, h1, h2⟩
      by_cases c : e = k
      · subst c; right; rw [ite_eq_left h1]; simp [h2]
      · exact Or.inl ⟨e, by omega, h1, h2⟩

theorem mem_L (h : Simple f t m n) {u v : Nat} : v ∈ L f t m m u ↔ Adj f t m u v ∧ Lt f t m u v := by
  rw [mem_Lk]
  constructor
  · rintro ⟨e, he, rfl, rfl⟩
    refine ⟨⟨e, he, ?_⟩, src_lt h he⟩
    rcases ends (f := f) (t := t) (m := m) e with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] <;> simp
  · rintro ⟨⟨e, he, hc⟩, hl⟩
    refine ⟨e, he, ?_⟩
    have hs := src_lt h he
    rcases ends (f := f) (t := t) (m := m) e with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] at hs ⊢ <;>
      rcases hc with ⟨c, d⟩ | ⟨c, d⟩ <;> rw [c, d] at hs ⊢ <;>
      first | exact ⟨rfl, rfl⟩ | exact absurd hl hs.asymm

theorem nodup_Lk (h : Simple f t m n) {k u : Nat} (hk : k ≤ m) : (L f t m k u).Nodup := by
  induction k with
  | zero => simp [L]
  | succ k ih =>
    simp only [L]
    split
    · rename_i c
      rw [List.nodup_append]
      refine ⟨ih (by omega), by simp, fun x hx y hy e => ?_⟩
      rw [List.mem_singleton] at hy
      obtain ⟨e', he', h1, h2⟩ := mem_Lk.mp hx
      have hd : dst f t m e' = dst f t m k := by rw [h2, e, hy]
      have hs : src f t m e' = src f t m k := by rw [h1, c]
      have : e' = k := by
        apply h.inj e' (by omega) k (by omega)
        rcases ends (f := f) (t := t) (m := m) e' with ⟨a, b⟩ | ⟨a, b⟩ <;>
          rcases ends (f := f) (t := t) (m := m) k with ⟨a', b'⟩ | ⟨a', b'⟩ <;>
          rw [a, a'] at hs <;> rw [b, b'] at hd <;> simp [hs, hd]
      omega
    · simpa using ih (by omega)

theorem adj_lt (h : Simple f t m n) {a b : Nat} (hab : Adj f t m a b) : a < n ∧ b < n := by
  obtain ⟨e, he, hc⟩ := hab
  have := h.lt e he
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

theorem adj_ne (h : Simple f t m n) {a b : Nat} (hab : Adj f t m a b) : a ≠ b := by
  obtain ⟨e, he, hc⟩ := hab
  have := h.ne e he
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

theorem Adj.symm {a b : Nat} (h : Adj f t m a b) : Adj f t m b a := by
  obtain ⟨e, he, hc⟩ := h; exact ⟨e, he, hc.symm⟩

/-! ## The triples -/

theorem mem_trisk {k a b c : Nat} : (a, b, c) ∈ tris f t m k ↔
    a < k ∧ b ∈ L f t m m a ∧ c ∈ L f t m m b ∧ c ∈ L f t m m a := by
  induction k with
  | zero => simp [tris]
  | succ k ih =>
    simp only [tris, List.mem_append, ih, second, third, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq,
      Prod.mk.injEq]
    constructor
    · rintro (⟨h1, h⟩ | ⟨v, hv, w, hw, rfl, rfl, rfl⟩)
      · exact ⟨by omega, h⟩
      · exact ⟨by omega, hv, hw⟩
    · rintro ⟨h1, h2, h3⟩
      by_cases e : a = k
      · subst e; exact Or.inr ⟨b, h2, c, h3, rfl, rfl, rfl⟩
      · exact Or.inl ⟨by omega, h2, h3⟩

theorem nodup_trisk (h : Simple f t m n) (k : Nat) : (tris f t m k).Nodup := by
  induction k with
  | zero => simp [tris]
  | succ k ih =>
    simp only [tris]
    rw [List.nodup_append]
    refine ⟨ih, ?_, fun x hx y hy e => ?_⟩
    · unfold second
      have hL := nodup_Lk h (Nat.le_refl m) (u := k)
      generalize hl : L f t m m k = l at hL
      clear hl
      induction l with
      | nil => simp
      | cons v l ihl =>
        rw [List.flatMap_cons, List.nodup_append]
        obtain ⟨g1, g2⟩ := List.nodup_cons.mp hL
        refine ⟨?_, ihl g2, fun x hx y hy e => ?_⟩
        · unfold third
          exact (List.Nodup.filter _ (nodup_Lk h (Nat.le_refl m))).map fun a b e => by simpa using e
        · obtain ⟨w, hw, hy⟩ := List.mem_flatMap.mp hy
          unfold third at hx hy
          obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
          obtain ⟨q, _, rfl⟩ := List.mem_map.mp hy
          simp only [Prod.mk.injEq] at e
          exact g1 (e.2.1 ▸ hw)
    · obtain ⟨a, b, c⟩ := x
      subst e
      have h1 := (mem_trisk.mp hx).1
      unfold second third at hy
      obtain ⟨v, _, hy⟩ := List.mem_flatMap.mp hy
      obtain ⟨w, _, hy⟩ := List.mem_map.mp hy
      simp only [Prod.mk.injEq] at hy
      omega

/-- **No triangle appears twice.** -/
theorem tris_nodup (h : Simple f t m n) (k : Nat) : ((tris f t m k).map key).Nodup := by
  refine List.Nodup.map_on (fun x hx y hy e => ?_) (nodup_trisk h k)
  obtain ⟨a, b, c⟩ := x
  obtain ⟨a', b', c'⟩ := y
  obtain ⟨_, h1, h2, _⟩ := mem_trisk.mp hx
  obtain ⟨_, g1, g2, _⟩ := mem_trisk.mp hy
  have h1 := ((mem_L h).mp h1).2
  have h2 := ((mem_L h).mp h2).2
  have g1 := ((mem_L h).mp g1).2
  have g2 := ((mem_L h).mp g2).2
  have h3 := h1.trans h2
  have g3 := g1.trans g2
  have ma : a ∈ key (a', b', c') := by rw [← e]; simp [key]
  have mb : b ∈ key (a', b', c') := by rw [← e]; simp [key]
  have mc : c ∈ key (a', b', c') := by rw [← e]; simp [key]
  simp only [key, Finset.mem_insert, Finset.mem_singleton] at ma mb mc
  unfold Lt at *
  rcases ma with rfl | rfl | rfl <;> rcases mb with rfl | rfl | rfl <;> rcases mc with rfl | rfl | rfl <;>
    first | rfl | (exfalso; omega)

/-- **All the triangles appear.** -/
theorem mem_tris (h : Simple f t m n) (S : Finset Nat) : S ∈ (tris f t m n).map key ↔ Triangle f t m S := by
  rw [List.mem_map]
  constructor
  · rintro ⟨⟨a, b, c⟩, hx, rfl⟩
    obtain ⟨_, h1, h2, h3⟩ := mem_trisk.mp hx
    exact ⟨a, b, c, ((mem_L h).mp h1).1, ((mem_L h).mp h2).1, ((mem_L h).mp h3).1, rfl⟩
  · rintro ⟨a, b, c, h1, h2, h3, rfl⟩
    have key' : ∀ a b c, Adj f t m a b → Adj f t m b c → Adj f t m a c → Lt f t m a b → Lt f t m b c →
        (a, b, c) ∈ tris f t m n := fun a b c h1 h2 h3 l1 l2 =>
      mem_trisk.mpr ⟨(adj_lt h h1).1, (mem_L h).mpr ⟨h1, l1⟩, (mem_L h).mpr ⟨h2, l2⟩, (mem_L h).mpr ⟨h3, l1.trans l2⟩⟩
    rcases Lt.total (f := f) (t := t) (m := m) (adj_ne h h1) with l1 | l1 <;>
      rcases Lt.total (f := f) (t := t) (m := m) (adj_ne h h2) with l2 | l2 <;>
      rcases Lt.total (f := f) (t := t) (m := m) (adj_ne h h3) with l3 | l3
    · exact ⟨_, key' a b c h1 h2 h3 l1 l2, rfl⟩
    · exact absurd (l1.trans l2) l3.asymm
    · exact ⟨_, key' a c b h3 h2.symm h1 l3 l2, by ext x; simp [key]; tauto⟩
    · exact ⟨_, key' c a b h3.symm h1 h2.symm l3 l1, by ext x; simp [key]; tauto⟩
    · exact ⟨_, key' b a c h1.symm h3 h2 l1 l3, by ext x; simp [key]; tauto⟩
    · exact ⟨_, key' b c a h2 h3.symm h1.symm l2 l3, by ext x; simp [key]; tauto⟩
    · exact absurd (l2.trans l1) l3.asymm
    · exact ⟨_, key' c b a h2.symm h1.symm h3.symm l2 l1, by ext x; simp [key]; tauto⟩

/-! ## The cost -/

theorem sum_deg (h : Simple f t m n) {k : Nat} (hk : k ≤ m) : ∑ v ∈ Finset.range n, deg f t k v = 2 * k := by
  induction k with
  | zero => simp [deg]
  | succ k ih =>
    have := h.lt k (by omega)
    simp only [deg, Finset.sum_add_distrib, ih (by omega), Finset.sum_ite_eq, Finset.mem_range, this.1, this.2, ite_true]
    omega

theorem length_le_deg {k u : Nat} : (L f t m k u).length ≤ deg f t k u := by
  induction k with
  | zero => simp [L]
  | succ k ih =>
    simp only [L, List.length_append, deg]
    have : (if src f t m k = u then [dst f t m k] else []).length ≤ (if f k = u then 1 else 0) + if t k = u then 1 else 0 := by
      split
      · rename_i c
        rcases ends (f := f) (t := t) (m := m) k with ⟨a, _⟩ | ⟨a, _⟩ <;> rw [a] at c <;> simp [c]
      · simp
    omega

/-- At most `sqrt (2 m)` arcs leave a vertex. -/
theorem length_L (h : Simple f t m n) (u : Nat) : (L f t m m u).length ≤ Nat.sqrt (2 * m) := by
  rw [Nat.le_sqrt]
  have h1 : ∀ w ∈ (L f t m m u).toFinset, (L f t m m u).length ≤ deg f t m w := fun w hw => by
    have hl := ((mem_L h).mp (List.mem_toFinset.mp hw)).2
    have := length_le_deg (f := f) (t := t) (m := m) (k := m) (u := u)
    unfold Lt at hl; omega
  have h2 := Finset.card_nsmul_le_sum _ _ _ h1
  rw [List.toFinset_card_of_nodup (nodup_Lk h (Nat.le_refl m))] at h2
  have h3 : ∑ w ∈ (L f t m m u).toFinset, deg f t m w ≤ ∑ w ∈ Finset.range n, deg f t m w :=
    Finset.sum_le_sum_of_subset fun w hw => Finset.mem_range.mpr (adj_lt h ((mem_L h).mp (List.mem_toFinset.mp hw)).1).2
  rw [sum_deg h (Nat.le_refl m)] at h3
  exact (by simpa using h2 : _ ≤ _).trans h3

theorem sum_L (h : Simple f t m n) {k : Nat} (hk : k ≤ m) : ∑ u ∈ Finset.range n, (L f t m k u).length = k := by
  induction k with
  | zero => simp [L]
  | succ k ih =>
    have hs : src f t m k < n := by
      have := h.lt k (by omega)
      rcases ends (f := f) (t := t) (m := m) k with ⟨a, _⟩ | ⟨a, _⟩ <;> omega
    have e : ∀ u, (L f t m (k + 1) u).length = (L f t m k u).length + if src f t m k = u then 1 else 0 := fun u => by
      simp only [L, List.length_append]; split <;> simp
    simp only [e, Finset.sum_add_distrib, ih (by omega), Finset.sum_ite_eq, Finset.mem_range, hs, ite_true]

/-- The steps for the vertices before `k`. -/
def steps (f t : Nat → Nat) (m : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => steps f t m k + (1 + 2 * (L f t m m k).length + 5 * ((L f t m m k).map fun v => (L f t m m v).length).sum)

theorem steps_le (h : Simple f t m n) : steps f t m n ≤ n + 2 * m + 5 * (m * Nat.sqrt (2 * m)) := by
  have hs : ∀ u, ((L f t m m u).map fun v => (L f t m m v).length).sum ≤ (L f t m m u).length * Nat.sqrt (2 * m) := fun u => by
    generalize L f t m m u = l
    induction l with
    | nil => simp
    | cons v l ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have := length_L h v
      rw [Nat.add_mul]; omega
  have key : ∀ k, steps f t m k ≤ k + 2 * (∑ u ∈ Finset.range k, (L f t m m u).length) +
      5 * ((∑ u ∈ Finset.range k, (L f t m m u).length) * Nat.sqrt (2 * m)) := fun k => by
    induction k with
    | zero => simp [steps]
    | succ k ih =>
      simp only [steps]
      rw [Finset.sum_range_succ, Nat.add_mul]
      have := hs k
      omega
  have := key n
  rwa [sum_L h (Nat.le_refl m)] at this

end Proofs.Math.Triangles
