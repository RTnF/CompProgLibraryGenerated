import Proofs.Cpp.Gen.Hungarian
import Proofs.Math.HungarianMath
import Proofs.Cpp.Lib.Basic

/-! # `hungarian` (library/graph/hungarian.hpp)

`Opt` (`Proofs/Math/HungarianMath.lean`): the returned columns are different and the cost is the least. The steps are
proved for `T := Int`. -/

open Std.Do Proofs.Cpp Proofs.Cpp.Gen Proofs.Math.Hun

namespace Proofs.Cpp.Hungarian

/-- The elements of an array. -/
abbrev rd (x : Array Int) (j : Nat) : Int := x[j]!

/-- The cost of the row `k` in the column `j`. -/
abbrev cst (a : Array (Array Int)) (k j : Nat) : Int := a[k]![j]!

theorem rd_set {x : Array Int} {i : Int} {y : Int} (h : i.toNat < x.size) (k : Nat) :
    rd (set x i y) k = if k = i.toNat then y else rd x k := getElemBang_set x i y k h

theorem mval {a : Array (Array Int)} {n m : Nat} (hn : a.size = n) (hm : ∀ k < n, a[k]!.size = m) (h0 : n = 0 → m = 0) :
    (if decide (size a = 0) = true then (0 : Int) else size (get a 0)) = (m : Int) := by
  have hs : size a = (n : Int) := congrArg Nat.cast hn
  by_cases h : n = 0
  · have : size a = 0 := by rw [hs, h]; rfl
    rw [h0 h]; simp [this]
  · have : ¬ size a = 0 := by rw [hs]; omega
    have e := hm 0 (by omega)
    simp only [this, decide_false, Bool.false_eq_true, if_false]
    show ((a[0]!.size : Nat) : Int) = m
    rw [e]

/-- The outer loop. -/
structure OI (a : Array (Array Int)) (n m i : Nat) (u v row : Array Int) : Prop where
  su : u.size = n
  sv : v.size = m
  sr : row.size = m
  pot : Pot m (cst a) i (rd u) (rd v) (rd row)

theorem oi_init (a : Array (Array Int)) (n m : Nat) :
    OI a n m 0 (Cpp.replicate (n : Int) default) (Cpp.replicate (m : Int) default) (Cpp.replicate (m : Int) (-1)) := by
  have h1 : ∀ j < m, rd (Cpp.replicate (m : Int) default) j = 0 := fun j hj => by
    simp [replicate, hj]
  have h2 : ∀ j < m, rd (Cpp.replicate (m : Int) (-1)) j = -1 := fun j hj => by
    simp [replicate, hj]
  refine ⟨by simp [replicate], by simp [replicate], by simp [replicate], ⟨fun k hk => by omega, fun j hj => ?_,
    fun j hj _ => h1 j hj, fun j hj h => ?_, fun j hj h => ?_, fun j hj _ _ h => ?_, fun k hk => by omega⟩⟩
  · rw [h1 j hj]
  all_goals (rw [h2 j hj] at h; omega)

/-- The search loop. -/
structure WI (a : Array (Array Int)) (m i : Nat) (u v row d prev used : Array Int) (S : List Nat) : Prop where
  sd : d.size = m
  sp : prev.size = m
  ss : used.size = m
  dij : Dij m (cst a) i (rd u) (rd v) (rd row) (rd d) (rd prev) S
  us : ∀ j < m, rd used j = if j ∈ S then 1 else 0

theorem wi_init {a : Array (Array Int)} {m i : Nat} {u v row d : Array Int} (hs : d.size = m)
    (hd : ∀ j < m, rd d j = cst a i j - rd v j) :
    WI a m i u v row d (Cpp.replicate (m : Int) (-1)) (Cpp.replicate (m : Int) 0) [] :=
  ⟨hs, by simp [replicate], by simp [replicate], dij_init hd (fun j hj => by simp [replicate, hj]),
    fun j hj => by simp [replicate, hj]⟩

/-- The choice of the next column. -/
def Sel (d used : Array Int) (jj : Nat) (c : Int) : Prop :=
  (c < 0 ∧ ∀ j < jj, rd used j ≠ 0) ∨
    (0 ≤ c ∧ c.toNat < jj ∧ rd used c.toNat = 0 ∧ ∀ j < jj, rd used j = 0 → rd d c.toNat ≤ rd d j)

theorem sel_step {d used : Array Int} {jj : Nat} {c : Int} (h : Sel d used jj c) (hu : rd used jj = 0)
    (hd : c < 0 ∨ rd d jj < rd d c.toNat) : Sel d used (jj + 1) (jj : Int) := by
  refine Or.inr ⟨by omega, by omega, by rwa [Int.toNat_natCast], fun j hj hj0 => ?_⟩
  rw [Int.toNat_natCast]
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
  · rcases h with ⟨_, h⟩ | ⟨h1, _, _, h⟩
    · exact absurd hj0 (h j hj)
    · have := h j hj hj0
      rcases hd with hd | hd <;> omega
  · exact le_refl _

theorem sel_skip {d used : Array Int} {jj : Nat} {c : Int} (h : Sel d used jj c)
    (hs : rd used jj = 0 → 0 ≤ c ∧ rd d c.toNat ≤ rd d jj) : Sel d used (jj + 1) c := by
  rcases h with ⟨h1, h⟩ | ⟨h1, h2, h3, h⟩
  · refine Or.inl ⟨h1, fun j hj => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · exact h j hj
    · intro e; have := hs e; omega
  · refine Or.inr ⟨h1, by omega, h3, fun j hj hj0 => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · exact h j hj hj0
    · exact (hs hj0).2

theorem sel_done {a : Array (Array Int)} {n m i : Nat} {u v row d prev used : Array Int} {S : List Nat} {c : Int}
    (hO : OI a n m i u v row) (hi : i < m) (hW : WI a m i u v row d prev used S) (h : Sel d used m c) :
    0 ≤ c ∧ c.toNat < m ∧ c.toNat ∉ S ∧ ∀ j < m, j ∉ S → rd d c.toNat ≤ rd d j := by
  have hu : ∀ j < m, rd used j = 0 ↔ j ∉ S := fun j hj => by
    rw [hW.us j hj]; split <;> simp_all
  rcases h with ⟨_, h⟩ | ⟨h1, h2, h3, h⟩
  · obtain ⟨j, hj, hjs⟩ := dij_free hO.pot hW.dij hi
    exact absurd ((hu j hj).mpr hjs) (h j hj)
  · exact ⟨h1, h2, (hu _ h2).mp h3, fun j hj hjs => h j hj ((hu j hj).mpr hjs)⟩

/-- The relaxation from the row of the column `c`. `used` already contains `c`. -/
def Rel (a : Array (Array Int)) (m : Nat) (u v d0 prev0 used : Array Int) (c k jj : Nat) (d prev : Array Int) : Prop :=
  d.size = m ∧ prev.size = m ∧ ∀ j < m,
    (j < jj ∧ rd used j = 0 ∧ rd d0 c + cst a k j - rd u k - rd v j < rd d0 j ∧
      rd d j = rd d0 c + cst a k j - rd u k - rd v j ∧ rd prev j = c) ∨
    ((jj ≤ j ∨ rd used j ≠ 0 ∨ rd d0 j ≤ rd d0 c + cst a k j - rd u k - rd v j) ∧ rd d j = rd d0 j ∧
      rd prev j = rd prev0 j)

theorem rel_c {a : Array (Array Int)} {m c k jj : Nat} {u v d0 prev0 used d prev : Array Int}
    (h : Rel a m u v d0 prev0 used c k jj d prev) (hc : c < m) (hu : rd used c ≠ 0) : rd d c = rd d0 c := by
  rcases h.2.2 c hc with ⟨_, g, _⟩ | ⟨_, g, _⟩
  · exact absurd g hu
  · exact g

theorem rel_step {a : Array (Array Int)} {m c k jj : Nat} {u v d0 prev0 used d prev : Array Int}
    (h : Rel a m u v d0 prev0 used c k jj d prev) (hc : c < m) (hu : rd used c ≠ 0) (hj : jj < m) (h0 : rd used jj = 0)
    (hx : rd d c + cst a k jj - rd u k - rd v jj < rd d jj) :
    Rel a m u v d0 prev0 used c k (jj + 1) (set d (jj : Int) (rd d c + cst a k jj - rd u k - rd v jj))
      (set prev (jj : Int) (c : Int)) := by
  have hdc := rel_c h hc hu
  obtain ⟨h1, h2, h3⟩ := h
  rw [hdc] at hx ⊢
  refine ⟨by simp [h1], by simp [h2], fun j hjm => ?_⟩
  rw [rd_set (by rw [Int.toNat_natCast]; omega), rd_set (by rw [Int.toNat_natCast]; omega), Int.toNat_natCast]
  by_cases e : j = jj
  · subst e
    rw [if_pos rfl, if_pos rfl]
    rcases h3 j hjm with ⟨g, _⟩ | ⟨_, g, _⟩
    · omega
    · exact Or.inl ⟨by omega, h0, by omega, rfl, rfl⟩
  · rw [if_neg e, if_neg e]
    rcases h3 j hjm with ⟨g1, g⟩ | ⟨g1, g⟩
    · exact Or.inl ⟨by omega, g⟩
    · exact Or.inr ⟨by omega, g⟩

theorem rel_skip {a : Array (Array Int)} {m c k jj : Nat} {u v d0 prev0 used d prev : Array Int}
    (h : Rel a m u v d0 prev0 used c k jj d prev) (hc : c < m) (hu : rd used c ≠ 0)
    (hx : rd used jj = 0 → rd d jj ≤ rd d c + cst a k jj - rd u k - rd v jj) :
    Rel a m u v d0 prev0 used c k (jj + 1) d prev := by
  have hdc := rel_c h hc hu
  obtain ⟨h1, h2, h3⟩ := h
  rw [hdc] at hx
  refine ⟨h1, h2, fun j hjm => ?_⟩
  rcases h3 j hjm with ⟨g1, g⟩ | ⟨g1, g2, g3⟩
  · exact Or.inl ⟨by omega, g⟩
  · refine Or.inr ⟨?_, g2, g3⟩
    by_cases e : j = jj
    · subst e
      by_cases h0 : rd used j = 0
      · have := hx h0; right; right; omega
      · exact Or.inr (Or.inl h0)
    · omega

theorem wi_step {a : Array (Array Int)} {n m i : Nat} {u v row d prev used d' prev' : Array Int} {S : List Nat} {c : Int}
    (hO : OI a n m i u v row) (hW : WI a m i u v row d prev used S)
    (hc : 0 ≤ c ∧ c.toNat < m ∧ c.toNat ∉ S ∧ ∀ j < m, j ∉ S → rd d c.toNat ≤ rd d j) (hr : ¬ get row c < 0)
    (hR : Rel a m u v d prev (set used c 1) c.toNat (get row c).toNat m d' prev') :
    WI a m i u v row d' prev' (set used c 1) (c.toNat :: S) := by
  have hus : ∀ j < m, rd (set used c 1) j = if j ∈ c.toNat :: S then 1 else 0 := fun j hj => by
    rw [rd_set (by rw [hW.ss]; exact hc.2.1), hW.us j hj]
    simp only [List.mem_cons]
    by_cases e : j = c.toNat <;> simp [e]
  refine ⟨hR.1, hR.2.1, by simp [hW.ss], dij_step hO.pot hW.dij hc.2.1 hc.2.2.1 hc.2.2.2 ?_ (fun j hj => ?_), hus⟩
  · have : get row c = rd row c.toNat := rfl
    omega
  · rcases hR.2.2 j hj with ⟨_, g1, g2⟩ | ⟨g1, g2⟩
    · refine Or.inl ⟨fun hx => ?_, g2⟩
      rw [hus j hj, if_pos hx] at g1; omega
    · refine Or.inr ⟨?_, g2⟩
      rcases g1 with g | g | g
      · omega
      · left
        by_contra hx
        rw [hus j hj, if_neg hx] at g; omega
      · exact Or.inr g

theorem count_dec {used : Array Int} {c : Int} (h : c.toNat < used.size) (h0 : rd used c.toNat = 0) :
    (set used c 1).toList.count 0 < used.toList.count 0 := by
  have e : (set used c 1).toList = used.toList.set c.toNat 1 := by simp [set]
  have h0' : used.toList[c.toNat]'(by simpa using h) = 0 := by
    have : used[c.toNat]'h = 0 := by rw [← getElem!_pos used c.toNat h]; exact h0
    simpa using this
  have hp : 0 < used.toList.count 0 := List.count_pos_iff.mpr (h0' ▸ List.getElem_mem _)
  rw [e, List.count_set (by simpa using h), h0']
  simp only [if_true, beq_self_eq_true]
  have : ((1 : Int) == 0) = false := rfl
  simp only [this, Bool.false_eq_true, if_false]
  omega

/-- The update of the potentials. -/
def Upd (m n : Nat) (row d used u v : Array Int) (e : Int) (jj : Nat) (u' v' : Array Int) : Prop :=
  u'.size = n ∧ v'.size = m ∧ (∀ j < m, rd v' j = if j < jj ∧ rd used j = 1 then rd v j - (e - rd d j) else rd v j) ∧
    (∀ j < jj, rd used j = 1 → rd u' (rd row j).toNat = rd u (rd row j).toNat + (e - rd d j)) ∧
    ∀ k < n, (∀ j < jj, rd used j = 1 → (rd row j).toNat ≠ k) → rd u' k = rd u k

theorem upd_init {a : Array (Array Int)} {n m i : Nat} {u v row d used : Array Int} {e : Int}
    (hO : OI a n m i u v row) : Upd m n row d used u v e 0 u v :=
  ⟨hO.su, hO.sv, fun j hj => by simp, fun j hj => by omega, fun k hk _ => rfl⟩

theorem upd_step {a : Array (Array Int)} {n m i jj : Nat} {u v row d prev used u' v' : Array Int} {S : List Nat} {e : Int}
    (hO : OI a n m i u v row) (hin : i < n) (hW : WI a m i u v row d prev used S)
    (h : Upd m n row d used u v e jj u' v') (hj : jj < m) (hu : rd used jj = 1) :
    Upd m n row d used u v e (jj + 1) (set u' (rd row jj) (rd u' (rd row jj).toNat + (e - rd d jj)))
      (set v' (jj : Int) (rd v' jj - (e - rd d jj))) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hS : ∀ j < m, rd used j = 1 → 0 ≤ rd row j := fun j hj hu => by
    rw [hW.us j hj] at hu
    by_cases hs : j ∈ S
    · exact (hW.dij.mem j hs).2
    · rw [if_neg hs] at hu; omega
  have hlt := hO.pot.lt jj hj (hS jj hj hu)
  have hne : ∀ j < jj, rd used j = 1 → (rd row j).toNat ≠ (rd row jj).toNat := fun j hj2 hu2 he => by
    have p1 := hS j (by omega) hu2
    have p2 := hS jj hj hu
    have := hO.pot.inj j (by omega) jj hj p1 (by omega)
    omega
  have hold := h5 (rd row jj).toNat (by omega) hne
  have hs1 : (rd row jj).toNat < u'.size := by omega
  refine ⟨by simp [h1], by simp [h2], fun j hjm => ?_, fun j hjj hu2 => ?_, fun k hk hh => ?_⟩
  · rw [rd_set (by rw [Int.toNat_natCast]; omega), Int.toNat_natCast, h3 j hjm, h3 jj hj]
    by_cases e1 : j = jj
    · subst e1
      rw [if_pos rfl, if_neg (by omega), if_pos ⟨by omega, hu⟩]
    · rw [if_neg e1]
      by_cases e2 : j < jj ∧ rd used j = 1
      · rw [if_pos e2, if_pos ⟨by omega, e2.2⟩]
      · rw [if_neg e2, if_neg (fun hx => e2 ⟨by omega, hx.2⟩)]
  · rw [rd_set hs1]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hjj with hjj | rfl
    · rw [if_neg (hne j hjj hu2)]; exact h4 j hjj hu2
    · rw [if_pos rfl, hold]
  · rw [rd_set hs1, if_neg (fun he => hh jj (by omega) hu he.symm)]
    exact h5 k hk (fun j hj2 => hh j (by omega))

theorem upd_skip {n m jj : Nat} {u v row d used u' v' : Array Int} {e : Int} (h : Upd m n row d used u v e jj u' v')
    (hu : rd used jj ≠ 1) : Upd m n row d used u v e (jj + 1) u' v' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hx : ∀ j, j < jj + 1 → rd used j = 1 → j < jj := fun j h1 h2 => by
    rcases Nat.lt_succ_iff_lt_or_eq.mp h1 with h | rfl
    · exact h
    · exact absurd h2 hu
  refine ⟨h1, h2, fun j hj => ?_, fun j hj hu2 => h4 j (hx j hj hu2) hu2,
    fun k hk hh => h5 k hk (fun j hj => hh j (by omega))⟩
  rw [h3 j hj]
  by_cases e2 : j < jj ∧ rd used j = 1
  · rw [if_pos e2, if_pos ⟨by omega, e2.2⟩]
  · rw [if_neg e2, if_neg (fun hy => e2 ⟨hx j hy.1 hy.2, hy.2⟩)]

theorem upd_done {a : Array (Array Int)} {n m i : Nat} {u v row d prev used u' v' : Array Int} {S : List Nat} {c : Int}
    (hO : OI a n m i u v row) (hin : i < n) (hW : WI a m i u v row d prev used S)
    (hc : 0 ≤ c ∧ c.toNat < m ∧ c.toNat ∉ S ∧ ∀ j < m, j ∉ S → rd d c.toNat ≤ rd d j) (hr : get row c < 0)
    (h : Upd m n row d used u v (get d c) m u' v') :
    (set u' (i : Int) (get d c)).size = n ∧ v'.size = m ∧
      Aug m (cst a) i (rd (set u' (i : Int) (get d c))) (rd v') (rd row) (rd prev) S c.toNat := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hu1 : ∀ j < m, rd used j = 1 ↔ j ∈ S := fun j hj => by
    rw [hW.us j hj]; split <;> simp_all
  have hset : ∀ k, rd (set u' (i : Int) (get d c)) k = if k = i then get d c else rd u' k := fun k => by
    rw [rd_set (by rw [Int.toNat_natCast]; omega), Int.toNat_natCast]
  refine ⟨by simp [h1], h2, aug_init hO.pot hW.dij hc.2.1 hc.2.2.1 hc.2.2.2 hr (fun j hj => ?_) (fun s hs => ?_)
    (by rw [hset, if_pos rfl]; rfl) (fun k hk hh => ?_)⟩
  · rw [h3 j hj]
    by_cases hs : j ∈ S
    · rw [if_pos hs, if_pos ⟨hj, (hu1 j hj).mpr hs⟩]; rfl
    · rw [if_neg hs, if_neg (fun hx => hs ((hu1 j hj).mp hx.2))]
  · have hm := hW.dij.mem s hs
    have := hO.pot.lt s hm.1 hm.2
    rw [hset, if_neg (by omega), h4 s hm.1 ((hu1 s hm.1).mpr hs)]; rfl
  · rw [hset, if_neg (by omega)]
    exact h5 k (by omega) (fun j hj hu => hh j ((hu1 j hj).mp hu))

/-- The path that is still to be shifted is at most `L` long. -/
def Sh (a : Array (Array Int)) (m i : Nat) (u v prev row : Array Int) (c : Int) (L : Nat) : Prop :=
  row.size = m ∧ 0 ≤ c ∧ ∃ S, Aug m (cst a) i (rd u) (rd v) (rd row) (rd prev) S c.toNat ∧ S.length ≤ L

theorem sh_step {a : Array (Array Int)} {m i L : Nat} {u v prev row : Array Int} {c : Int}
    (h : Sh a m i u v prev row c L) (hp : 0 ≤ get prev c) :
    1 ≤ L ∧ Sh a m i u v prev (set row c (get row (get prev c))) (get prev c) (L - 1) := by
  obtain ⟨h1, h2, S, hA, hL⟩ := h
  obtain ⟨s, hs, e, ht⟩ := aug_prev hA hp
  have e : get prev c = (s : Int) := e
  have hrs : get row (get prev c) = rd row s := by rw [e]; rfl
  obtain ⟨T, hT, hA'⟩ := aug_step hA hs ht (row' := rd (set row c (get row (get prev c))))
    (by rw [rd_set (by rw [h1]; exact hA.hc), if_pos rfl, hrs])
    (fun j hj hjc => by rw [rd_set (by rw [h1]; exact hA.hc), if_neg hjc])
  refine ⟨by omega, by simp [h1], hp, T, ?_, by omega⟩
  rw [e, Int.toNat_natCast]; rw [e] at hA'; exact hA'

open Classical in
/-- The length of the rest of the path, a measure for the loop. -/
noncomputable def shm (a : Array (Array Int)) (m i : Nat) (u v prev row : Array Int) (c : Int) : Nat :=
  if h : ∃ L, Sh a m i u v prev row c L then Nat.find h else 0

open Classical in
theorem shm_le {a : Array (Array Int)} {m i L : Nat} {u v prev row : Array Int} {c : Int}
    (h : Sh a m i u v prev row c L) : shm a m i u v prev row c ≤ L := by
  unfold shm
  rw [dif_pos ⟨L, h⟩]
  exact Nat.find_min' _ h

open Classical in
theorem shm_dec {a : Array (Array Int)} {m i L : Nat} {u v prev row : Array Int} {c : Int}
    (h : Sh a m i u v prev row c L) (hp : 0 ≤ get prev c) :
    shm a m i u v prev (set row c (get row (get prev c))) (get prev c) < shm a m i u v prev row c := by
  have hs : Sh a m i u v prev row c (shm a m i u v prev row c) := by
    unfold shm
    rw [dif_pos ⟨L, h⟩]
    exact Nat.find_spec (⟨L, h⟩ : ∃ L, Sh a m i u v prev row c L)
  have h1 := sh_step hs hp
  have := shm_le h1.2
  omega

theorem sh_done {a : Array (Array Int)} {n m i L : Nat} {u v prev row : Array Int} {c : Int}
    (hu : u.size = n) (hv : v.size = m) (h : Sh a m i u v prev row c L) (hp : ¬ 0 ≤ get prev c) :
    OI a n m (i + 1) u v (set row c (i : Int)) := by
  obtain ⟨h1, h2, S, hA, hL⟩ := h
  refine ⟨hu, hv, by simp [h1], aug_done hA ?_ ?_ ?_⟩
  · have : get prev c = rd prev c.toNat := rfl
    omega
  · rw [rd_set (by rw [h1]; exact hA.hc), if_pos rfl]
  · intro j hj hjc
    rw [rd_set (by rw [h1]; exact hA.hc), if_neg hjc]

/-- The last loop. -/
def Fin_ (a : Array (Array Int)) (n : Nat) (row : Array Int) (jj : Nat) (cost : Int) (to_ : Array Int) : Prop :=
  to_.size = n ∧ (∀ j < jj, 0 ≤ rd row j → rd to_ (rd row j).toNat = j) ∧
    cost = ∑ j ∈ Finset.range jj, if 0 ≤ rd row j then cst a (rd row j).toNat j else 0

theorem fin_init (a : Array (Array Int)) (n : Nat) (row : Array Int) :
    Fin_ a n row 0 0 (Cpp.replicate (n : Int) 0) := ⟨by simp [replicate], fun j hj => by omega, by simp⟩

theorem fin_step {a : Array (Array Int)} {n m jj : Nat} {u v row to_ : Array Int} {cost : Int}
    (hO : OI a n m n u v row) (hj : jj < m) (h : Fin_ a n row jj cost to_) (hr : 0 ≤ rd row jj) :
    Fin_ a n row (jj + 1) (cost + cst a (rd row jj).toNat jj) (set to_ (rd row jj) (jj : Int)) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hlt := hO.pot.lt jj hj hr
  refine ⟨by simp [h1], fun j hjj hr2 => ?_, ?_⟩
  · rw [rd_set (by omega)]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hjj with hjj | rfl
    · rw [if_neg, h2 j hjj hr2]
      intro e
      have := hO.pot.inj j (by omega) jj hj hr2 (by omega)
      omega
    · rw [if_pos rfl]
  · rw [Finset.sum_range_succ, ← h3, if_pos hr]

theorem fin_skip {a : Array (Array Int)} {n jj : Nat} {row to_ : Array Int} {cost : Int}
    (h : Fin_ a n row jj cost to_) (hr : ¬ 0 ≤ rd row jj) : Fin_ a n row (jj + 1) cost to_ := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, fun j hjj hr2 => ?_, ?_⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hjj with hjj | rfl
    · exact h2 j hjj hr2
    · exact absurd hr2 hr
  · rw [Finset.sum_range_succ, ← h3, if_neg hr, add_zero]

theorem fin_done {a : Array (Array Int)} {n m : Nat} {u v row to_ : Array Int} {cost : Int}
    (hO : OI a n m n u v row) (h : Fin_ a n row m cost to_) :
    to_.size = n ∧ (∀ k < n, 0 ≤ rd to_ k) ∧ Opt n m (cst a) (fun k => (rd to_ k).toNat) cost := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, fun k hk => ?_, ?_⟩
  · obtain ⟨j, hj, e⟩ := hO.pot.cov k hk
    have := h2 j hj (by omega)
    rw [e, Int.toNat_natCast] at this
    omega
  · rw [h3]
    exact opt_done hO.pot (fun j hj hr => by rw [h2 j hj hr, Int.toNat_natCast])

/-- The bound on the steps for one row. -/
def rowCost (n m : Nat) : Nat := 3 + 6 * m + n * (2 + 2 * m)

theorem hungarian_spec (a : Array (Array Int)) (n m : Nat) (hn : a.size = n) (hm : ∀ k < n, a[k]!.size = m)
    (h0 : n = 0 → m = 0) (hnm : n ≤ m) (hb : m < 2 ^ 31) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.hungarian (T := Int) a
    ⦃⇓ r c => ⌜r.2.size = n ∧ (∀ k < n, 0 ≤ r.2[k]!) ∧ Opt n m (cst a) (fun k => (r.2[k]!).toNat) r.1 ∧
      c ≤ t0 + 1 + 2 * n + 3 * m + n * rowCost n m⌝⦄ := by
  have hmv := mval hn hm h0
  mvcgen [cp.hungarian]
  case inv1 =>
    exact ⇓⟨xs, p⟩ c => ⌜OI a n m xs.prefix.length p.1 p.2.1 p.2.2 ∧
      c ≤ t0 + 1 + n + 2 * m + xs.prefix.length * rowCost n m⌝
  case inv2 =>
    rename_i pref cur suff hr b u ss v row s1 hI d
    exact ⇓⟨xs, d⟩ c => ⌜d.size = m ∧ (∀ j < xs.prefix.length, rd d j = cst a pref.length j - rd v j) ∧
      c = s1 + 1 + m + xs.prefix.length⌝
  case vc3.inv =>
    rename_i pref cur suff hr b u ss v row s1 hI d r s2 h2 prev used c
    exact ⟨fun p t => ⌜∃ S, WI a m pref.length u v row p.1 p.2.1 p.2.2.1 S ∧ t = s2 + 2 * m + S.length * (1 + 2 * m)⌝,
      fun p t => ⌜∃ S, WI a m pref.length u v row p.1 p.2.1 p.2.2.1 S ∧
        (0 ≤ p.2.2.2 ∧ p.2.2.2.toNat < m ∧ p.2.2.2.toNat ∉ S ∧ ∀ j < m, j ∉ S → rd p.1 p.2.2.2.toNat ≤ rd p.1 j) ∧
        get row p.2.2.2 < 0 ∧ t = s2 + 2 * m + S.length * (1 + 2 * m) + 1 + m⌝,
      fun p => p.2.2.1.toList.count 0⟩
  case inv3 =>
    rename_i b d ss1 prev ss2 used c s hI htt c2
    exact ⇓⟨xs, c⟩ t => ⌜Sel d used xs.prefix.length c ∧ t = s + 1 + xs.prefix.length⌝
  case inv4 =>
    rename_i u ss v row s1 hI d r s2 h2 prev used c b d ss1 prev ss2 used c s hI htt c2 r hr0 used2 k s3 h3
    exact ⇓⟨xs, p⟩ t => ⌜Rel a m u v d prev used2 r.toNat (get row r).toNat xs.prefix.length p.1 p.2 ∧
      t = s3 + xs.prefix.length⌝
  case inv5 =>
    rename_i u ss v row s1 hI d0 r2 s2 h2 prev0 used0 c0 r d ss1 prev ss2 used c e s hD
    exact ⇓⟨xs, p⟩ t => ⌜Upd m n row d used u v e xs.prefix.length p.1 p.2 ∧ t = s + xs.prefix.length⌝
  case vc19.inv =>
    rename_i pref cur suff hr b u ss v row s1 hI d0 r2 s2 h2 prev0 used0 c0 r d ss1 prev ss2 used c e s hD p u1 v1 u2 s5 h5
    exact ⟨fun q t => ⌜∃ L, Sh a m pref.length u2 v1 prev q.1 q.2 L ∧ t + L ≤ s5 + n⌝,
      fun q t => ⌜∃ L, Sh a m pref.length u2 v1 prev q.1 q.2 L ∧ ¬ 0 ≤ get prev q.2 ∧ t + L ≤ s5 + n + 1⌝,
      fun q => shm a m pref.length u2 v1 prev q.1 q.2⟩
  case inv6 =>
    rename_i p ss1 row1 s hI to_
    exact ⇓⟨xs, q⟩ t => ⌜Fin_ a n row1 xs.prefix.length q.1 q.2 ∧ t = s + n + xs.prefix.length⌝
  case vc1.step =>
    rename_i s0 hs0 N M hck U V RW pref cur suff hr b u ss v row s1 hI d0 jp jc js hjr d s2 h2 d2
    have hM : M = (m : Int) := hmv
    have hN : N = (n : Int) := congrArg Nat.cast hn
    obtain ⟨hcur, hin⟩ : cur = (pref.length : Int) ∧ pref.length < n := by
      have e := range_cursor hr
      have l := range_prefix_length hr
      rw [hN] at l
      exact ⟨by simpa using e, by simpa using l⟩
    have hO : OI a n m pref.length u v row := hI.1
    have hcost : s1 ≤ t0 + 1 + n + 2 * m + pref.length * rowCost n m := hI.2
    obtain ⟨hj, hjm⟩ : jc = (jp.length : Int) ∧ jp.length < m := by
      have e := range_cursor hjr
      have l := range_prefix_length hjr
      rw [hM] at l
      exact ⟨by simpa using e, by simpa using l⟩
    obtain ⟨g1, g2, g3⟩ := h2
    simp only [SPred.down_pure, List.length_append, List.length_singleton] at g2 g3 ⊢
    have ed : d2 = set d (jp.length : Int) (cst a pref.length jp.length - rd v jp.length) := by
      simp only [d2, hj, hcur]; rfl
    rw [ed]
    refine ⟨by simp [g1], fun j hj2 => ?_, by omega⟩
    rw [rd_set (by rw [Int.toNat_natCast]; omega), Int.toNat_natCast]
    by_cases e : j = jp.length
    · rw [if_pos e, e]
    · rw [if_neg e]; exact g2 j (by omega)
  case vc2.step.pre =>
    rename_i s0 hs0 N M hck U V RW pref cur suff hr b u ss v row s1 hI d0
    have hM : M = (m : Int) := hmv
    have hN : N = (n : Int) := congrArg Nat.cast hn
    obtain ⟨hcur, hin⟩ : cur = (pref.length : Int) ∧ pref.length < n := by
      have e := range_cursor hr
      have l := range_prefix_length hr
      rw [hN] at l
      exact ⟨by simpa using e, by simpa using l⟩
    have hO : OI a n m pref.length u v row := hI.1
    have hcost : s1 ≤ t0 + 1 + n + 2 * m + pref.length * rowCost n m := hI.2
    refine ⟨by simp only [d0, hM]; simp [replicate], fun j hj => absurd hj (by simp), ?_⟩
    simp only [List.length_nil]; omega
  case vc5.step.isTrue =>
    rename_i s0 hs0 N M hck U V RW pref cur suff hr b u ss v row s1 hI d0 r2 s2 h2 prev0 used0 c0 wb d ss1 prev ss2 used c s hW htt c2 jp jc js hjr c3 s3 h3 hcd
    have hM : M = (m : Int) := hmv
    have hN : N = (n : Int) := congrArg Nat.cast hn
    obtain ⟨hcur, hin⟩ : cur = (pref.length : Int) ∧ pref.length < n := by
      have e := range_cursor hr
      have l := range_prefix_length hr
      rw [hN] at l
      exact ⟨by simpa using e, by simpa using l⟩
    have hO : OI a n m pref.length u v row := hI.1
    have hcost : s1 ≤ t0 + 1 + n + 2 * m + pref.length * rowCost n m := hI.2
    obtain ⟨hj, hjm⟩ : jc = (jp.length : Int) ∧ jp.length < m := by
      have e := range_cursor hjr
      have l := range_prefix_length hjr
      rw [hM] at l
      exact ⟨by simpa using e, by simpa using l⟩
    obtain ⟨g1, g2⟩ := h3
    simp only [SPred.down_pure, List.length_append, List.length_singleton] at g1 g2 ⊢
    subst hj
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hcd
    exact ⟨sel_step g1 hcd.1 hcd.2, by omega⟩
  case vc6.step.isFalse =>
    rename_i s0 hs0 N M hck U V RW pref cur suff hr b u ss v row s1 hI d0 r2 s2 h2 prev0 used0 c0 wb d ss1 prev ss2 used c s hW htt c2 jp jc js hjr c3 s3 h3 hcd
    have hM : M = (m : Int) := hmv
    have hN : N = (n : Int) := congrArg Nat.cast hn
    obtain ⟨hcur, hin⟩ : cur = (pref.length : Int) ∧ pref.length < n := by
      have e := range_cursor hr
      have l := range_prefix_length hr
      rw [hN] at l
      exact ⟨by simpa using e, by simpa using l⟩
    have hO : OI a n m pref.length u v row := hI.1
    have hcost : s1 ≤ t0 + 1 + n + 2 * m + pref.length * rowCost n m := hI.2
    obtain ⟨hj, hjm⟩ : jc = (jp.length : Int) ∧ jp.length < m := by
      have e := range_cursor hjr
      have l := range_prefix_length hjr
      rw [hM] at l
      exact ⟨by simpa using e, by simpa using l⟩
    obtain ⟨g1, g2⟩ := h3
    simp only [SPred.down_pure, List.length_append, List.length_singleton] at g1 g2 ⊢
    subst hj
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hcd
    refine ⟨sel_skip g1 (fun hu => ?_), by omega⟩
    by_contra hx
    refine hcd ⟨hu, ?_⟩
    by_cases h : c3 < 0
    · exact Or.inl h
    · refine Or.inr ?_
      show rd d jp.length < rd d c3.toNat
      omega
  case vc7.step.isFalse.pre =>
    refine ⟨Or.inl ⟨by decide, fun j hj => absurd hj (by simp)⟩, by simp⟩
  case vc8.step.isFalse.post.success.isTrue =>
    rename_i s0 hs0 N M hck U V RW pref cur suff hr b u ss v row s1 hI d0 r2 s2 h2 prev0 used0 c0 wb d ss1 prev ss2 used c s hW htt c2 r hneg s3 h3
    have hM : M = (m : Int) := hmv
    have hN : N = (n : Int) := congrArg Nat.cast hn
    obtain ⟨hcur, hin⟩ : cur = (pref.length : Int) ∧ pref.length < n := by
      have e := range_cursor hr
      have l := range_prefix_length hr
      rw [hN] at l
      exact ⟨by simpa using e, by simpa using l⟩
    have hO : OI a n m pref.length u v row := hI.1
    have hcost : s1 ≤ t0 + 1 + n + 2 * m + pref.length * rowCost n m := hI.2
    have hlen : (range 0 M).length = m := by rw [hM]; simp
    obtain ⟨S, g1, g2⟩ := hW
    have h3 : Sel d used (range 0 M).length r ∧ s3 = s + 1 + (range 0 M).length := h3
    rw [hlen] at h3
    rw [decide_eq_true_eq] at hneg
    exact ⟨S, g1, sel_done hO (by omega) g1 h3.1, hneg, by omega⟩
  case vc9.step.isTrue =>
    rename_i s0 hs0 N M hck U V RW pref cur suff hr b u ss v row s1 hI d0 r2 s2 h2 prev0 used0 c0 wb d ss1 prev ss2 used c s hW htt c2 r hneg used2 k s3 h3 jp jc js hjr pb d3 prev3 s4 h4 x hcd d4 prev4
    have hM : M = (m : Int) := hmv
    have hN : N = (n : Int) := congrArg Nat.cast hn
    obtain ⟨hcur, hin⟩ : cur = (pref.length : Int) ∧ pref.length < n := by
      have e := range_cursor hr
      have l := range_prefix_length hr
      rw [hN] at l
      exact ⟨by simpa using e, by simpa using l⟩
    have hO : OI a n m pref.length u v row := hI.1
    have hcost : s1 ≤ t0 + 1 + n + 2 * m + pref.length * rowCost n m := hI.2
    obtain ⟨hj, hjm⟩ : jc = (jp.length : Int) ∧ jp.length < m := by
      have e := range_cursor hjr
      have l := range_prefix_length hjr
      rw [hM] at l
      exact ⟨by simpa using e, by simpa using l⟩
    have hlen : (range 0 M).length = m := by rw [hM]; simp
    obtain ⟨S, g1, g2⟩ := hW
    have h3 : Sel d used (range 0 M).length r ∧ s3 = s + 1 + (range 0 M).length := h3
    rw [hlen] at h3
    rw [decide_eq_true_eq] at hneg
    have hc := sel_done hO (by omega) g1 h3.1
    have hu1 : rd used2 r.toNat ≠ 0 := by
      show rd (set used r 1) r.toNat ≠ 0
      rw [rd_set (by rw [g1.ss]; exact hc.2.1), if_pos rfl]; decide
    obtain ⟨f1, f2⟩ := h4
    simp only [SPred.down_pure, List.length_append, List.length_singleton] at f1 f2 ⊢
    subst hj
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcd
    have := rel_step f1 hc.2.1 hu1 hjm hcd.1 hcd.2
    rw [Int.toNat_of_nonneg hc.1] at this
    exact ⟨this, by omega⟩
  case vc10.step.isFalse =>
    rename_i s0 hs0 N M hck U V RW pref cur suff hr b u ss v row s1 hI d0 r2 s2 h2 prev0 used0 c0 wb d ss1 prev ss2 used c s hW htt c2 r hneg used2 k s3 h3 jp jc js hjr pb d3 prev3 s4 h4 x hcd
    have hM : M = (m : Int) := hmv
    have hN : N = (n : Int) := congrArg Nat.cast hn
    obtain ⟨hcur, hin⟩ : cur = (pref.length : Int) ∧ pref.length < n := by
      have e := range_cursor hr
      have l := range_prefix_length hr
      rw [hN] at l
      exact ⟨by simpa using e, by simpa using l⟩
    have hO : OI a n m pref.length u v row := hI.1
    have hcost : s1 ≤ t0 + 1 + n + 2 * m + pref.length * rowCost n m := hI.2
    obtain ⟨hj, hjm⟩ : jc = (jp.length : Int) ∧ jp.length < m := by
      have e := range_cursor hjr
      have l := range_prefix_length hjr
      rw [hM] at l
      exact ⟨by simpa using e, by simpa using l⟩
    have hlen : (range 0 M).length = m := by rw [hM]; simp
    obtain ⟨S, g1, g2⟩ := hW
    have h3 : Sel d used (range 0 M).length r ∧ s3 = s + 1 + (range 0 M).length := h3
    rw [hlen] at h3
    rw [decide_eq_true_eq] at hneg
    have hc := sel_done hO (by omega) g1 h3.1
    have hu1 : rd used2 r.toNat ≠ 0 := by
      show rd (set used r 1) r.toNat ≠ 0
      rw [rd_set (by rw [g1.ss]; exact hc.2.1), if_pos rfl]; decide
    obtain ⟨f1, f2⟩ := h4
    simp only [SPred.down_pure, List.length_append, List.length_singleton] at f1 f2 ⊢
    subst hj
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcd
    refine ⟨rel_skip f1 hc.2.1 hu1 (fun hu => ?_), by omega⟩
    by_contra hx
    exact hcd ⟨hu, by
      show rd d3 r.toNat + cst a (get row r).toNat jp.length - rd u (get row r).toNat - rd v jp.length < rd d3 jp.length
      omega⟩
  case vc11.step.isFalse.post.success.isFalse.pre =>
    rename_i s0 hs0 N M hck U V RW pref cur suff hr b u ss v row s1 hI d0 r2 s2 h2 prev0 used0 c0 wb d ss1 prev ss2 used c s hW htt c2 r hneg used2 k s3 h3
    have hM : M = (m : Int) := hmv
    have hN : N = (n : Int) := congrArg Nat.cast hn
    obtain ⟨hcur, hin⟩ : cur = (pref.length : Int) ∧ pref.length < n := by
      have e := range_cursor hr
      have l := range_prefix_length hr
      rw [hN] at l
      exact ⟨by simpa using e, by simpa using l⟩
    have hO : OI a n m pref.length u v row := hI.1
    have hcost : s1 ≤ t0 + 1 + n + 2 * m + pref.length * rowCost n m := hI.2
    obtain ⟨S, g1, g2⟩ := hW
    exact ⟨⟨g1.sd, g1.sp, fun j hj => Or.inr ⟨Or.inl (by simp), rfl, rfl⟩⟩, by simp⟩
  case vc12.step.isFalse.post.success.isFalse.post.success =>
    rename_i s0 hs0 N M hck U V RW pref cur suff hr b u ss v row s1 hI d0 r2 s2 h2 prev0 used0 c0 wb d ss1 prev ss2 used c s hW htt c2 r hneg used2 k s3 h3 p4 d4 prev4 s4 h4
    have hM : M = (m : Int) := hmv
    have hN : N = (n : Int) := congrArg Nat.cast hn
    obtain ⟨hcur, hin⟩ : cur = (pref.length : Int) ∧ pref.length < n := by
      have e := range_cursor hr
      have l := range_prefix_length hr
      rw [hN] at l
      exact ⟨by simpa using e, by simpa using l⟩
    have hO : OI a n m pref.length u v row := hI.1
    have hcost : s1 ≤ t0 + 1 + n + 2 * m + pref.length * rowCost n m := hI.2
    have hlen : (range 0 M).length = m := by rw [hM]; simp
    obtain ⟨S, g1, g2⟩ := hW
    have h3 : Sel d used (range 0 M).length r ∧ s3 = s + 1 + (range 0 M).length := h3
    rw [hlen] at h3
    rw [decide_eq_true_eq] at hneg
    have hc := sel_done hO (by omega) g1 h3.1
    have hu1 : rd used2 r.toNat ≠ 0 := by
      show rd (set used r 1) r.toNat ≠ 0
      rw [rd_set (by rw [g1.ss]; exact hc.2.1), if_pos rfl]; decide
    have h4 : Rel a m u v d prev used2 r.toNat (get row r).toNat (range 0 M).length d4 prev4 ∧
      s4 = s3 + (range 0 M).length := h4
    rw [hlen] at h4
    refine ⟨⟨r.toNat :: S, wi_step hO g1 hc hneg h4.1, ?_⟩, ?_⟩
    · rw [List.length_cons, Nat.add_mul]; omega
    · refine count_dec (by rw [g1.ss]; exact hc.2.1) ?_
      rw [g1.us _ hc.2.1, if_neg hc.2.2.1]
  case vc15.step.post.success.pre =>
    rename_i s0 hs0 N M hck U V RW pref cur suff hr b u ss v row s1 hI d0 r2 s2 h2 prev0 used0 c0
    have hM : M = (m : Int) := hmv
    have hN : N = (n : Int) := congrArg Nat.cast hn
    obtain ⟨hcur, hin⟩ : cur = (pref.length : Int) ∧ pref.length < n := by
      have e := range_cursor hr
      have l := range_prefix_length hr
      rw [hN] at l
      exact ⟨by simpa using e, by simpa using l⟩
    have hO : OI a n m pref.length u v row := hI.1
    have hcost : s1 ≤ t0 + 1 + n + 2 * m + pref.length * rowCost n m := hI.2
    have hlen : (range 0 M).length = m := by rw [hM]; simp
    have h2 : r2.size = m ∧ (∀ j < (range 0 M).length, rd r2 j = cst a pref.length j - rd v j) ∧
      s2 = s1 + 1 + m + (range 0 M).length := h2
    rw [hlen] at h2
    have hw := wi_init (a := a) (u := u) (row := row) h2.1 h2.2.1
    rw [← hM] at hw
    refine ⟨⟨[], hw, by simp only [List.length_nil]; omega⟩, ?_⟩
    have : (used0.toList.count 0) ≤ used0.toList.length := List.count_le_length
    have e : used0.toList.length = m := by rw [Array.length_toList]; exact hw.ss
    show used0.toList.count 0 < 2 ^ 64
    omega
  case vc16.step.isTrue =>
    rename_i s0 hs0 N M hck U V RW pref cur suff hr b u ss v row s1 hI d0 r2 s2 h2 prev0 used0 c0 dr d ss1 prev ss2 used c e s hD jp jc js hjr pb u1 v1 s5 h5 hu u2 v2
    have hM : M = (m : Int) := hmv
    have hN : N = (n : Int) := congrArg Nat.cast hn
    obtain ⟨hcur, hin⟩ : cur = (pref.length : Int) ∧ pref.length < n := by
      have e := range_cursor hr
      have l := range_prefix_length hr
      rw [hN] at l
      exact ⟨by simpa using e, by simpa using l⟩
    have hO : OI a n m pref.length u v row := hI.1
    have hcost : s1 ≤ t0 + 1 + n + 2 * m + pref.length * rowCost n m := hI.2
    obtain ⟨hj, hjm⟩ : jc = (jp.length : Int) ∧ jp.length < m := by
      have e := range_cursor hjr
      have l := range_prefix_length hjr
      rw [hM] at l
      exact ⟨by simpa using e, by simpa using l⟩
    obtain ⟨S, g1, gc, gr, gt⟩ := hD
    obtain ⟨f1, f2⟩ := h5
    simp only [SPred.down_pure, List.length_append, List.length_singleton] at f1 f2 ⊢
    subst hj
    rw [decide_eq_true_eq] at hu
    exact ⟨upd_step hO hin g1 f1 hjm hu, by omega⟩
  case vc17.step.isFalse =>
    rename_i s0 hs0 N M hck U V RW pref cur suff hr b u ss v row s1 hI d0 r2 s2 h2 prev0 used0 c0 dr d ss1 prev ss2 used c e s hD jp jc js hjr pb u1 v1 s5 h5 hu
    have hM : M = (m : Int) := hmv
    have hN : N = (n : Int) := congrArg Nat.cast hn
    obtain ⟨hcur, hin⟩ : cur = (pref.length : Int) ∧ pref.length < n := by
      have e := range_cursor hr
      have l := range_prefix_length hr
      rw [hN] at l
      exact ⟨by simpa using e, by simpa using l⟩
    have hO : OI a n m pref.length u v row := hI.1
    have hcost : s1 ≤ t0 + 1 + n + 2 * m + pref.length * rowCost n m := hI.2
    obtain ⟨hj, hjm⟩ : jc = (jp.length : Int) ∧ jp.length < m := by
      have e := range_cursor hjr
      have l := range_prefix_length hjr
      rw [hM] at l
      exact ⟨by simpa using e, by simpa using l⟩
    obtain ⟨S, g1, gc, gr, gt⟩ := hD
    obtain ⟨f1, f2⟩ := h5
    simp only [SPred.down_pure, List.length_append, List.length_singleton] at f1 f2 ⊢
    subst hj
    rw [decide_eq_true_eq] at hu
    exact ⟨upd_skip f1 hu, by omega⟩
  case vc18.step.post.success.post.success.pre =>
    rename_i s0 hs0 N M hck U V RW pref cur suff hr b u ss v row s1 hI d0 r2 s2 h2 prev0 used0 c0 dr d ss1 prev ss2 used c e s hD
    have hM : M = (m : Int) := hmv
    have hN : N = (n : Int) := congrArg Nat.cast hn
    obtain ⟨hcur, hin⟩ : cur = (pref.length : Int) ∧ pref.length < n := by
      have e := range_cursor hr
      have l := range_prefix_length hr
      rw [hN] at l
      exact ⟨by simpa using e, by simpa using l⟩
    have hO : OI a n m pref.length u v row := hI.1
    have hcost : s1 ≤ t0 + 1 + n + 2 * m + pref.length * rowCost n m := hI.2
    exact ⟨upd_init hO, by simp⟩
  case vc20.step.isTrue =>
    rename_i s0 hs0 N M hck U V RW pref cur suff hr b u ss v row s1 hI d0 r2 s2 h2 prev0 used0 c0 dr d ss1 prev ss2 used c e s hD p u1 v1 u2 s5 h5 q row2 c2 s6 hS hp
    have hM : M = (m : Int) := hmv
    have hN : N = (n : Int) := congrArg Nat.cast hn
    obtain ⟨hcur, hin⟩ : cur = (pref.length : Int) ∧ pref.length < n := by
      have e := range_cursor hr
      have l := range_prefix_length hr
      rw [hN] at l
      exact ⟨by simpa using e, by simpa using l⟩
    have hO : OI a n m pref.length u v row := hI.1
    have hcost : s1 ≤ t0 + 1 + n + 2 * m + pref.length * rowCost n m := hI.2
    obtain ⟨L, f1, f2⟩ := hS
    have hp : ¬ 0 ≤ get prev c2 := by simpa using hp
    exact ⟨L, f1, hp, by omega⟩
  case vc21.step.isFalse =>
    rename_i s0 hs0 N M hck U V RW pref cur suff hr b u ss v row s1 hI d0 r2 s2 h2 prev0 used0 c0 dr d ss1 prev ss2 used c e s hD p u1 v1 u2 s5 h5 q row2 c2 s6 hS hp row3 c3
    have hM : M = (m : Int) := hmv
    have hN : N = (n : Int) := congrArg Nat.cast hn
    obtain ⟨hcur, hin⟩ : cur = (pref.length : Int) ∧ pref.length < n := by
      have e := range_cursor hr
      have l := range_prefix_length hr
      rw [hN] at l
      exact ⟨by simpa using e, by simpa using l⟩
    have hO : OI a n m pref.length u v row := hI.1
    have hcost : s1 ≤ t0 + 1 + n + 2 * m + pref.length * rowCost n m := hI.2
    obtain ⟨L, f1, f2⟩ := hS
    have hp : 0 ≤ get prev c2 := by simpa using hp
    have := sh_step f1 hp
    exact ⟨⟨L - 1, this.2, by omega⟩, shm_dec f1 hp⟩
  case vc22.step.post.success.post.success.post.success.pre =>
    rename_i s0 hs0 N M hck U V RW pref cur suff hr b u ss v row s1 hI d0 r2 s2 h2 prev0 used0 c0 dr d ss1 prev ss2 used c e s hD p u1 v1 u2 s5 h5
    have hM : M = (m : Int) := hmv
    have hN : N = (n : Int) := congrArg Nat.cast hn
    obtain ⟨hcur, hin⟩ : cur = (pref.length : Int) ∧ pref.length < n := by
      have e := range_cursor hr
      have l := range_prefix_length hr
      rw [hN] at l
      exact ⟨by simpa using e, by simpa using l⟩
    have hO : OI a n m pref.length u v row := hI.1
    have hcost : s1 ≤ t0 + 1 + n + 2 * m + pref.length * rowCost n m := hI.2
    have hlen : (range 0 M).length = m := by rw [hM]; simp
    obtain ⟨S, g1, gc, gr, gt⟩ := hD
    have h5 : Upd m n row d used u v e (range 0 M).length u1 v1 ∧ s5 = s + (range 0 M).length := h5
    rw [hlen] at h5
    have hd := upd_done hO hin g1 gc gr h5.1
    rw [← hcur] at hd
    have hsh : Sh a m pref.length u2 v1 prev row c S.length := ⟨hO.sr, gc.1, S, hd.2.2, le_refl _⟩
    have hl := dij_len hO.pot g1.dij
    refine ⟨⟨S.length, hsh, by omega⟩, ?_⟩
    have := shm_le hsh
    show shm a m pref.length u2 v1 prev row c < 2 ^ 64
    omega
  case vc23.step.post.success.post.success.post.success.post.success =>
    rename_i s0 hs0 N M hck U V RW pref cur suff hr b u ss v row s1 hI d0 r2 s2 h2 prev0 used0 c0 dr d ss1 prev ss2 used c e s hD p u1 v1 u2 s5 h5 q row2 c2 row3 s6 hS
    have hM : M = (m : Int) := hmv
    have hN : N = (n : Int) := congrArg Nat.cast hn
    obtain ⟨hcur, hin⟩ : cur = (pref.length : Int) ∧ pref.length < n := by
      have e := range_cursor hr
      have l := range_prefix_length hr
      rw [hN] at l
      exact ⟨by simpa using e, by simpa using l⟩
    have hO : OI a n m pref.length u v row := hI.1
    have hcost : s1 ≤ t0 + 1 + n + 2 * m + pref.length * rowCost n m := hI.2
    have hlen : (range 0 M).length = m := by rw [hM]; simp
    obtain ⟨S, g1, gc, gr, gt⟩ := hD
    have h2 : r2.size = m ∧ (∀ j < (range 0 M).length, rd r2 j = cst a pref.length j - rd v j) ∧
      s2 = s1 + 1 + m + (range 0 M).length := h2
    have h5 : Upd m n row d used u v e (range 0 M).length u1 v1 ∧ s5 = s + (range 0 M).length := h5
    rw [hlen] at h5 h2
    have hd := upd_done hO hin g1 gc gr h5.1
    rw [← hcur] at hd
    have hl := dij_len hO.pot g1.dij
    obtain ⟨L, f1, f2, f3⟩ := hS
    have hres := sh_done hd.1 hd.2.1 f1 f2
    rw [← hcur] at hres
    simp only [SPred.down_pure, List.length_append, List.length_singleton]
    refine ⟨hres, ?_⟩
    have hmul : S.length * (1 + 2 * m) ≤ n * (1 + 2 * m) := Nat.mul_le_mul_right _ (by omega)
    have e1 : (pref.length + 1) * rowCost n m = pref.length * rowCost n m + rowCost n m := by ring
    have e2 : rowCost n m = 3 + 6 * m + (n + n * (1 + 2 * m)) := by unfold rowCost; ring
    omega
  case vc26.isTrue.pre =>
    rename_i s0 hs0 N M hck U V RW
    have hM : M = (m : Int) := hmv
    have hN : N = (n : Int) := congrArg Nat.cast hn
    have := oi_init a n m
    rw [← hM, ← hN] at this
    refine ⟨this, ?_⟩
    simp only [List.length_nil]; omega
  case vc27.step.isTrue =>
    rename_i s0 hs0 N M hck U V RW p ss0 row s hI to_ jp jc js hjr pb cost to1 s4 h4 hrj to2 cost2
    have hM : M = (m : Int) := hmv
    have hN : N = (n : Int) := congrArg Nat.cast hn
    have hI : OI a n m (range 0 N).length p.1 p.2.1 row ∧ s ≤ t0 + 1 + n + 2 * m + (range 0 N).length * rowCost n m := hI
    rw [show (range 0 N).length = n by rw [hN]; simp] at hI
    obtain ⟨hj, hjm⟩ : jc = (jp.length : Int) ∧ jp.length < m := by
      have e := range_cursor hjr
      have l := range_prefix_length hjr
      rw [hM] at l
      exact ⟨by simpa using e, by simpa using l⟩
    obtain ⟨f1, f2⟩ := h4
    simp only [SPred.down_pure, List.length_append, List.length_singleton] at f1 f2 ⊢
    subst hj
    rw [decide_eq_true_eq] at hrj
    have hrj' :  0 ≤ rd row jp.length := hrj
    exact ⟨fin_step hI.1 hjm f1 hrj', by omega⟩
  case vc28.step.isFalse =>
    rename_i s0 hs0 N M hck U V RW p ss0 row s hI to_ jp jc js hjr pb cost to1 s4 h4 hrj
    have hM : M = (m : Int) := hmv
    have hN : N = (n : Int) := congrArg Nat.cast hn
    have hI : OI a n m (range 0 N).length p.1 p.2.1 row ∧ s ≤ t0 + 1 + n + 2 * m + (range 0 N).length * rowCost n m := hI
    rw [show (range 0 N).length = n by rw [hN]; simp] at hI
    obtain ⟨hj, hjm⟩ : jc = (jp.length : Int) ∧ jp.length < m := by
      have e := range_cursor hjr
      have l := range_prefix_length hjr
      rw [hM] at l
      exact ⟨by simpa using e, by simpa using l⟩
    obtain ⟨f1, f2⟩ := h4
    simp only [SPred.down_pure, List.length_append, List.length_singleton] at f1 f2 ⊢
    subst hj
    rw [decide_eq_true_eq] at hrj
    have hrj' : ¬ 0 ≤ rd row jp.length := hrj
    exact ⟨fin_skip f1 hrj', by omega⟩
  case vc29.isTrue.post.success.pre =>
    rename_i s0 hs0 N M hck U V RW p ss0 row s hI to_ 
    have hM : M = (m : Int) := hmv
    have hN : N = (n : Int) := congrArg Nat.cast hn
    have := fin_init a n row
    rw [← hN] at this
    exact ⟨this, by simp only [List.length_nil]; omega⟩
  case vc30.isTrue.post.success.post.success =>
    rename_i s0 hs0 N M hck U V RW p ss0 row s hI to_ q cost to1 s4 h4
    have hM : M = (m : Int) := hmv
    have hN : N = (n : Int) := congrArg Nat.cast hn
    have hI : OI a n m (range 0 N).length p.1 p.2.1 row ∧ s ≤ t0 + 1 + n + 2 * m + (range 0 N).length * rowCost n m := hI
    rw [show (range 0 N).length = n by rw [hN]; simp] at hI
    have h4 : Fin_ a n row (range 0 M).length cost to1 ∧ s4 = s + n + (range 0 M).length := h4
    rw [show (range 0 M).length = m by rw [hM]; simp] at h4
    obtain ⟨g1, g2, g3⟩ := fin_done hI.1 h4.1
    exact ⟨g1, g2, g3, by omega⟩
  case vc33.isFalse =>
    rename_i s0 hs0 N M hck
    have hM : M = (m : Int) := hmv
    have hN : N = (n : Int) := congrArg Nat.cast hn
    rw [decide_eq_true_eq] at hck
    omega
  all_goals simp

end Proofs.Cpp.Hungarian
