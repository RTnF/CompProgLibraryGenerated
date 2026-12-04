import Proofs.Cpp.Gen.BinaryTrie
import Proofs.Cpp.Lib.Basic

/-! # `BinaryTrie` (library/set/binary_trie.hpp)

The state invariant `TInv B S st pre`: node `v` stands for the prefix `pre v` (depth, top bits) of `B`-bit values,
the nodes form a tree from the root `0`, `cnt[v]` counts the elements of the multiset `S` with that prefix, and absent
children have no elements below them. `insert`/`erase` walk the path of `x` adjusting the counts (creating nodes on
the way for `insert`); `count`, `min_xor` and `kth` walk down reading the counts. Every operation takes `O(B)` steps. -/

namespace Proofs.TrieMath

/-- The top `d` bits of a `B`-bit value. -/
def pfx (B d x : Nat) : Nat := x / 2 ^ (B - d)

theorem pfx_succ {B d : Nat} (x : Nat) (h : d < B) :
    pfx B (d + 1) x = 2 * pfx B d x + (if x.testBit (B - d - 1) then 1 else 0) := by
  unfold pfx
  have e : B - d = (B - (d + 1)) + 1 := by omega
  rw [show B - d - 1 = B - (d + 1) by omega, e, Nat.pow_succ, ← Nat.div_div_eq_div_mul, Nat.testBit_eq_decide_div_mod_eq]
  generalize x / 2 ^ (B - (d + 1)) = y
  by_cases hy : y % 2 = 1 <;> simp [hy] <;> omega

theorem pfx_zero {B x : Nat} (h : x < 2 ^ B) : pfx B 0 x = 0 := by
  unfold pfx; simpa using Nat.div_eq_of_lt h

theorem pfx_top (B x : Nat) : pfx B B x = x := by simp [pfx]

theorem bit_u64 (x : UInt64) (b : Int) (h0 : 0 ≤ b) (h : b < 64) :
    (decide (((x >>> (UInt64.ofInt b)) &&& (1 : UInt64)) ≠ (0 : UInt64))) = x.toNat.testBit b.toNat := by
  have hb : (UInt64.ofInt b).toNat = b.toNat := by
    simp only [UInt64.ofInt, UInt64.toNat_ofNat']
    rw [Int.emod_eq_of_lt h0 (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [Nat.testBit_eq_decide_div_mod_eq]
  congr 1
  apply propext
  rw [ne_eq, ← UInt64.toNat_inj, UInt64.toNat_and, UInt64.toNat_shiftRight, hb]
  simp only [UInt64.toNat_ofNat, UInt64.toNat_zero]
  rw [Nat.mod_eq_of_lt (by omega : b.toNat < 64), Nat.shiftRight_eq_div_pow]
  rw [show (1 : Nat) % 2 ^ 64 = 1 by decide, show (0 : Nat) % 2 ^ 64 = 0 by decide, Nat.and_one_is_mod]
  omega

theorem or_bit_u64 (r : UInt64) (b : Int) (h0 : 0 ≤ b) (h : b < 64) (hr : r.toNat % 2 ^ (b.toNat + 1) = 0) :
    (r ||| ((1 : UInt64) <<< (UInt64.ofInt b))).toNat = r.toNat + 2 ^ b.toNat := by
  have hb : (UInt64.ofInt b).toNat = b.toNat := by
    simp only [UInt64.ofInt, UInt64.toNat_ofNat']
    rw [Int.emod_eq_of_lt h0 (by omega), Nat.mod_eq_of_lt (by omega)]
  have h1 : ((1 : UInt64) <<< (UInt64.ofInt b)).toNat = 2 ^ b.toNat := by
    rw [UInt64.toNat_shiftLeft, hb, Nat.mod_eq_of_lt (by omega : b.toNat < 64)]
    simp only [UInt64.toNat_one, Nat.one_shiftLeft]
    exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))
  rw [UInt64.toNat_or, h1]
  obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hr
  rw [hq, ← Nat.two_pow_add_eq_or_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))]

end Proofs.TrieMath




open Std.Do Proofs.Cpp Proofs.Cpp.Gen Proofs.TrieMath

namespace Proofs.Cpp.BinaryTrie

/-- Child `j` (0 or 1) of node `v`, `-1` when absent. -/
def ch (c0 c1 : Array Int) (j v : Nat) : Int := if j = 0 then c0[v]! else c1[v]!

/-- The node structure: node `v` stands for the prefix `pre v = (depth, bits)`; the nodes form a tree from the root
`0` (each prefix at most once, every other node is a child). -/
structure Shape (B : Nat) (c0 c1 : Array Int) (pre : Nat → Nat × Nat) : Prop where
  sz : c1.size = c0.size
  pos : 1 ≤ c0.size
  root : pre 0 = (0, 0)
  depth : ∀ v < c0.size, (pre v).1 ≤ B
  inj : ∀ u < c0.size, ∀ v < c0.size, pre u = pre v → u = v
  child : ∀ v < c0.size, ∀ j < 2, ch c0 c1 j v = -1 ∨ (0 < ch c0 c1 j v ∧ ch c0 c1 j v < c0.size ∧ (pre v).1 < B ∧
    pre (ch c0 c1 j v).toNat = ((pre v).1 + 1, 2 * (pre v).2 + j))
  parent : ∀ u < c0.size, u ≠ 0 → ∃ v < c0.size, ∃ j < 2, ch c0 c1 j v = u

/-- The number of elements of `S` with the prefix `q` of depth `d`. -/
def cntP (B : Nat) (S : List Nat) (q : Nat × Nat) : Nat := S.countP (fun x => pfx B q.1 x = q.2)

structure TInv (B : Nat) (S : List Nat) (st : cp.BinaryTrie (B : Int)) (pre : Nat → Nat × Nat) : Prop where
  shape : Shape B st.c0_ st.c1_ pre
  szc : st.cnt_.size = st.c0_.size
  cnt : ∀ v < st.c0_.size, st.cnt_[v]! = (cntP B S (pre v) : Int)
  absent : ∀ v < st.c0_.size, ∀ j < 2, (pre v).1 < B → ch st.c0_ st.c1_ j v = -1 →
    cntP B S ((pre v).1 + 1, 2 * (pre v).2 + j) = 0
  bound : ∀ x ∈ S, x < 2 ^ B
  hB : B ≤ 63

theorem Shape.depth0 {B : Nat} {c0 c1 : Array Int} {pre : Nat → Nat × Nat} (h : Shape B c0 c1 pre) {u : Nat}
    (hu : u < c0.size) (hd : (pre u).1 = 0) : u = 0 := by
  by_cases hne : u = 0
  · exact hne
  exfalso
  obtain ⟨v, hv, j, hj, e⟩ := h.parent u hu hne
  rcases h.child v hv j hj with h1 | ⟨_, _, _, h2⟩
  · omega
  · rw [e] at h2; simp only [Int.toNat_natCast] at h2; rw [h2] at hd; simp at hd

theorem Shape.fresh {B : Nat} {c0 c1 : Array Int} {pre : Nat → Nat × Nat} (h : Shape B c0 c1 pre) {v j : Nat}
    (hv : v < c0.size) (hj : j < 2) (habs : ch c0 c1 j v = -1) :
    ∀ u < c0.size, pre u ≠ ((pre v).1 + 1, 2 * (pre v).2 + j) := by
  intro u hu e
  have hu0 : u ≠ 0 := by intro h0; rw [h0, h.root] at e; simp at e
  obtain ⟨v', hv', j', hj', e'⟩ := h.parent u hu hu0
  rcases h.child v' hv' j' hj' with h1 | ⟨_, _, _, h2⟩
  · omega
  · rw [e'] at h2; simp only [Int.toNat_natCast] at h2
    rw [h2] at e
    simp only [Prod.mk.injEq] at e
    obtain ⟨e1, e2⟩ := e
    have ej : j' = j := by omega
    have ep : pre v' = pre v := Prod.ext (by omega) (by omega)
    have := h.inj v' hv' v hv ep
    subst this; subst ej
    rw [habs] at e'; omega

theorem pfx_parent {B d : Nat} (y q j : Nat) (h : d < B) (hj : j < 2) (e : pfx B (d + 1) y = 2 * q + j) :
    pfx B d y = q := by
  rw [pfx_succ y h] at e; split at e <;> omega

theorem cntP_child_zero {B d : Nat} (S : List Nat) (q j : Nat) (h : d < B) (hj : j < 2) (h0 : cntP B S (d, q) = 0) :
    cntP B S (d + 1, 2 * q + j) = 0 := by
  unfold cntP at *
  rw [List.countP_eq_zero] at *
  intro y hy e
  exact h0 y hy (by simpa using pfx_parent y q j h hj (by simpa using e))

/-- The prefix of `x` one level down. -/
def bitN (B d x : Nat) : Nat := if x.testBit (B - d - 1) then 1 else 0

theorem bitN_lt (B d x : Nat) : bitN B d x < 2 := by unfold bitN; split <;> omega

theorem pfx_bit {B d : Nat} (x : Nat) (h : d < B) : pfx B (d + 1) x = 2 * pfx B d x + bitN B d x := pfx_succ x h

/-- The insertion loop at depth `d`, standing at node `v` (the prefix of `x` of depth `d`): the counts on the path
down to `v` already include `x`. -/
structure LInv (B : Nat) (S : List Nat) (x d : Nat) (c0 c1 cnt : Array Int) (v : Nat) (pre : Nat → Nat × Nat) :
    Prop where
  shape : Shape B c0 c1 pre
  szc : cnt.size = c0.size
  hv : v < c0.size
  prev : pre v = (d, pfx B d x)
  hd : d ≤ B
  cnt : ∀ u < c0.size, cnt[u]! = (cntP B S (pre u) : Int) +
    (if (pre u).1 ≤ d ∧ (pre u).2 = pfx B (pre u).1 x then 1 else 0)
  absent : ∀ u < c0.size, ∀ j < 2, (pre u).1 < B → ch c0 c1 j u = -1 →
    cntP B S ((pre u).1 + 1, 2 * (pre u).2 + j) = 0 ∧ ((pre u).1 < d → 2 * (pre u).2 + j ≠ pfx B ((pre u).1 + 1) x)

theorem step_old {B : Nat} {S : List Nat} {x d : Nat} {c0 c1 cnt : Array Int} {v : Nat} {pre : Nat → Nat × Nat}
    (hL : LInv B S x d c0 c1 cnt v pre) (hdB : d < B) (hc : ch c0 c1 (bitN B d x) v ≠ -1) :
    let c := ch c0 c1 (bitN B d x) v
    0 ≤ c ∧ LInv B S x (d + 1) c0 c1 (set cnt c (cnt[c.toNat]! + 1)) c.toNat pre := by
  intro c
  have hj := bitN_lt B d x
  rcases hL.shape.child v hL.hv _ hj with h1 | ⟨hc0, hcN, -, hpc⟩
  · exact absurd h1 hc
  rw [hL.prev, ← pfx_bit x hdB] at hpc
  have hcs : c.toNat < cnt.size := by rw [hL.szc]; omega
  have hcN' : c.toNat < c0.size := by omega
  refine ⟨by omega, ⟨hL.shape, by simp [set, hL.szc], by omega, hpc, by omega, fun u hu => ?_, fun u hu j' hj' hdu habs => ?_⟩⟩
  · rw [getElemBang_set _ _ _ _ hcs]
    by_cases e : u = c.toNat
    · subst e; rw [if_pos rfl, hL.cnt _ hcN', hpc]; simp
    · rw [if_neg e, hL.cnt u hu]
      congr 1
      by_cases hdu : (pre u).1 = d + 1 ∧ (pre u).2 = pfx B (d + 1) x
      · exact absurd (hL.shape.inj u hu _ hcN' (by rw [hpc]; exact Prod.ext hdu.1 hdu.2)) e
      · by_cases h2 : (pre u).1 ≤ d
        · simp [h2, show (pre u).1 ≤ d + 1 by omega]
        · have : ¬((pre u).1 ≤ d + 1 ∧ (pre u).2 = pfx B (pre u).1 x) := by
            rintro ⟨h3, h4⟩; exact hdu ⟨by omega, by rw [h4, show (pre u).1 = d + 1 by omega]⟩
          simp [h2, this]
  · obtain ⟨a1, a2⟩ := hL.absent u hu j' hj' hdu habs
    refine ⟨a1, fun hlt => ?_⟩
    by_cases hlt' : (pre u).1 < d
    · exact a2 hlt'
    · intro e
      have hdu' : (pre u).1 = d := by omega
      rw [hdu', pfx_bit x hdB] at e
      have ej : j' = bitN B d x := by have := bitN_lt B d x; omega
      have ep : (pre u).2 = pfx B d x := by omega
      have := hL.shape.inj u hu v hL.hv (by rw [hL.prev]; exact Prod.ext hdu' ep)
      subst this; subst ej
      exact hc habs

theorem step_new {B : Nat} {S : List Nat} {x d : Nat} {c0 c1 cnt : Array Int} {v : Nat} {pre : Nat → Nat × Nat}
    (hL : LInv B S x d c0 c1 cnt v pre) (hdB : d < B) (habs : ch c0 c1 (bitN B d x) v = -1)
    (c0' c1' : Array Int) (hs0 : c0'.size = c0.size + 1) (hs1 : c1'.size = c0.size + 1)
    (hch : ∀ j' u, j' < 2 → u < c0.size + 1 → ch c0' c1' j' u =
      if u = v ∧ j' = bitN B d x then (c0.size : Int) else if u < c0.size then ch c0 c1 j' u else -1) :
    LInv B S x (d + 1) c0' c1'
      (set (cnt.push 0) (c0.size : Int) ((cnt.push 0)[c0.size]! + 1)) c0.size
      (fun u => if u = c0.size then (d + 1, pfx B (d + 1) x) else pre u) := by
  have hj := bitN_lt B d x
  have hN := hL.shape.pos
  have hvN : v ≠ c0.size := by have := hL.hv; omega
  have hfresh := hL.shape.fresh hL.hv hj habs
  rw [hL.prev, ← pfx_bit x hdB] at hfresh
  have hpush : ∀ u, u < c0.size + 1 → (set (cnt.push 0) (c0.size : Int) ((cnt.push 0)[c0.size]! + 1))[u]! =
      if u = c0.size then 1 else cnt[u]! := by
    intro u hu
    rw [getElemBang_set _ _ _ _ (by simp [hL.szc])]
    simp only [Int.toNat_natCast, getElemBang_push, hL.szc]
    by_cases e : u = c0.size
    · simp [e]
    · simp [e, show u < c0.size by omega]
  have hcz : cntP B S (d + 1, pfx B (d + 1) x) = 0 := by
    have := (hL.absent v hL.hv _ hj (by rw [hL.prev]; omega) habs).1
    rw [hL.prev] at this; rw [pfx_bit x hdB]; exact this
  refine ⟨⟨by omega, by omega, ?_, ?_, ?_, ?_, ?_⟩, by simp [set, hL.szc, hs0], by omega, by simp, by omega, ?_, ?_⟩
  · simp only [show (0 : Nat) ≠ c0.size by omega, if_false]; exact hL.shape.root
  · intro u hu; rw [hs0] at hu
    by_cases e : u = c0.size
    · simp [e]; omega
    · simp only [e, if_false]; exact hL.shape.depth u (by omega)
  · intro u hu w hw ep; rw [hs0] at hu hw
    by_cases e1 : u = c0.size <;> by_cases e2 : w = c0.size
    · omega
    · simp only [e1, e2, if_true, if_false] at ep; exact absurd ep.symm (hfresh w (by omega))
    · simp only [e1, e2, if_true, if_false] at ep; exact absurd ep (hfresh u (by omega))
    · simp only [e1, e2, if_false] at ep; exact hL.shape.inj u (by omega) w (by omega) ep
  · intro u hu j' hj'; rw [hs0] at hu
    rw [hch j' u hj' hu]
    by_cases e : u = v ∧ j' = bitN B d x
    · obtain ⟨rfl, rfl⟩ := e
      simp only [and_self, if_true, hvN, if_false, Int.toNat_natCast]
      right; refine ⟨by omega, by rw [hs0]; omega, by rw [hL.prev]; exact hdB, ?_⟩
      rw [hL.prev, pfx_bit x hdB]
    · simp only [e, if_false]
      by_cases hu' : u = c0.size
      · simp [hu']
      · simp only [show u < c0.size by omega, if_true, hu', if_false]
        rcases hL.shape.child u (by omega) j' hj' with h1 | ⟨h1, h2, h3, h4⟩
        · exact Or.inl h1
        · right; refine ⟨h1, by rw [hs0]; omega, h3, ?_⟩
          rw [if_neg (show (ch c0 c1 j' u).toNat ≠ c0.size by omega)]; exact h4
  · intro u hu hu0; rw [hs0] at hu
    by_cases e : u = c0.size
    · have := hL.hv
      refine ⟨v, by rw [hs0]; omega, bitN B d x, hj, ?_⟩
      rw [hch _ v hj (by omega)]; simp [e]
    · obtain ⟨w, hw, j', hj', hwu⟩ := hL.shape.parent u (by omega) hu0
      refine ⟨w, by rw [hs0]; omega, j', hj', ?_⟩
      rw [hch _ w hj' (by omega)]
      by_cases e2 : w = v ∧ j' = bitN B d x
      · obtain ⟨rfl, rfl⟩ := e2; rw [habs] at hwu; omega
      · simp only [e2, if_false, hw, if_true]; exact hwu
  · intro u hu; rw [hs0] at hu
    rw [hpush u (by omega)]
    by_cases e : u = c0.size
    · simp only [e, if_true, hcz]; simp
    · simp only [e, if_false]
      rw [hL.cnt u (by omega)]
      congr 1
      by_cases h2 : (pre u).1 ≤ d
      · simp [h2, show (pre u).1 ≤ d + 1 by omega]
      · have : ¬((pre u).1 ≤ d + 1 ∧ (pre u).2 = pfx B (pre u).1 x) := by
          rintro ⟨h3, h4⟩
          exact hfresh u (by omega) (Prod.ext (by simp; omega) (by simp; rw [h4, show (pre u).1 = d + 1 by omega]))
        simp [h2, this]
  · intro u hu j' hj' hdu habs'; rw [hs0] at hu
    rw [hch j' u hj' hu] at habs'
    by_cases e : u = c0.size
    · subst e
      simp only [if_true] at hdu ⊢
      refine ⟨cntP_child_zero S _ j' hdu hj' hcz, fun h => by omega⟩
    · simp only [e, if_false] at hdu ⊢
      by_cases e2 : u = v ∧ j' = bitN B d x
      · simp only [e2, and_self, if_true] at habs'; omega
      · simp only [e2, if_false, show u < c0.size by omega, if_true] at habs'
        obtain ⟨a1, a2⟩ := hL.absent u (by omega) j' hj' hdu habs'
        refine ⟨a1, fun hlt => ?_⟩
        by_cases hlt' : (pre u).1 < d
        · exact a2 hlt'
        · intro eq
          have hdu' : (pre u).1 = d := by omega
          rw [hdu', pfx_bit x hdB] at eq
          have ej : j' = bitN B d x := by omega
          have ep : (pre u).2 = pfx B d x := by omega
          have := hL.shape.inj u (by omega) v hL.hv (by rw [hL.prev]; exact Prod.ext hdu' ep)
          exact e2 ⟨this, ej⟩

theorem linv_start {B : Nat} {S : List Nat} {st : cp.BinaryTrie (B : Int)} {pre : Nat → Nat × Nat}
    (hI : TInv B S st pre) {x : Nat} (hx : x < 2 ^ B) :
    LInv B S x 0 st.c0_ st.c1_ (set st.cnt_ 0 (st.cnt_[0]! + 1)) 0 pre := by
  have hN := hI.shape.pos
  refine ⟨hI.shape, by simp [set, hI.szc], hN, by rw [hI.shape.root, pfx_zero hx], le_refl _ |>.trans (Nat.zero_le _),
    fun u hu => ?_, fun u hu j hj hdu habs => ⟨hI.absent u hu j hj hdu habs, fun h => by omega⟩⟩
  rw [getElemBang_set _ _ _ _ (by simp [hI.szc]; omega)]
  by_cases e : u = 0
  · subst e; simp only [Int.toNat_zero, if_true, hI.cnt 0 hN, hI.shape.root, pfx_zero hx]; simp
  · have : ¬((pre u).1 ≤ 0 ∧ (pre u).2 = pfx B (pre u).1 x) := by
      rintro ⟨h1, -⟩; exact e (hI.shape.depth0 hu (by omega))
    simp only [Int.toNat_zero, e, if_false, this, hI.cnt u hu]; simp

theorem cntP_append (B : Nat) (S : List Nat) (x : Nat) (q : Nat × Nat) :
    cntP B (S ++ [x]) q = cntP B S q + (if pfx B q.1 x = q.2 then 1 else 0) := by
  unfold cntP; rw [List.countP_append]; simp

theorem linv_finish {B : Nat} {S : List Nat} {x : Nat} {c0 c1 cnt : Array Int} {v : Nat} {pre : Nat → Nat × Nat}
    (hL : LInv B S x B c0 c1 cnt v pre) (hb : ∀ y ∈ S, y < 2 ^ B) (hx : x < 2 ^ B) (hB : B ≤ 63) :
    TInv B (S ++ [x]) ⟨c0, c1, cnt⟩ pre := by
  refine ⟨hL.shape, hL.szc, fun u hu => ?_, fun u hu j hj hdu habs => ?_, ?_, hB⟩
  · simp only
    rw [hL.cnt u hu, cntP_append]
    have := hL.shape.depth u hu
    by_cases h : pfx B (pre u).1 x = (pre u).2
    · simp [h, this]
    · have : ¬((pre u).1 ≤ B ∧ (pre u).2 = pfx B (pre u).1 x) := fun h' => h h'.2.symm
      simp [h, this]
  · simp only at habs ⊢
    obtain ⟨a1, a2⟩ := hL.absent u hu j hj hdu habs
    rw [cntP_append, a1]
    have := a2 hdu
    simp only; rw [if_neg (fun e => this e.symm)]
  · intro y hy
    rcases List.mem_append.mp hy with h | h
    · exact hb y h
    · simp at h; omega

theorem ch_new {c0 c1 : Array Int} (hsz : c1.size = c0.size) {v : Nat} (hv : v < c0.size) (bit : Bool) :
    let N : Int := c0.size
    let c0' := if bit then c0.push (-1) else set (c0.push (-1)) v N
    let c1' := if bit then set (c1.push (-1)) v N else c1.push (-1)
    c0'.size = c0.size + 1 ∧ c1'.size = c0.size + 1 ∧
    ∀ j' u, j' < 2 → u < c0.size + 1 → ch c0' c1' j' u =
      if u = v ∧ j' = (if bit then 1 else 0) then N else if u < c0.size then ch c0 c1 j' u else -1 := by
  intro N c0' c1'
  refine ⟨by cases bit <;> simp [c0', set], by cases bit <;> simp [c1', set, hsz], fun j' u hj hu => ?_⟩
  have hv0 : (v : Int).toNat < (c0.push (-1)).size := by simp; omega
  have hv1 : (v : Int).toNat < (c1.push (-1)).size := by simp; omega
  simp only [ch, c0', c1', N]
  cases bit <;> rcases (show j' = 0 ∨ j' = 1 by omega) with rfl | rfl <;>
    simp only [Bool.false_eq_true, if_true, if_false, getElemBang_set _ _ _ _ hv0, getElemBang_set _ _ _ _ hv1,
      getElemBang_push, Int.toNat_natCast, hsz, and_true, and_false] <;> split_ifs <;> first | rfl | omega | simp_all

theorem cntP_erase (B : Nat) {S : List Nat} {x : Nat} (hx : x ∈ S) (q : Nat × Nat) :
    cntP B S q = cntP B (S.erase x) q + (if pfx B q.1 x = q.2 then 1 else 0) := by
  unfold cntP
  rw [(List.perm_cons_erase hx).countP_eq, List.countP_cons]
  simp

theorem cntP_pos {B : Nat} {S : List Nat} {x : Nat} (hx : x ∈ S) (d : Nat) : 0 < cntP B S (d, pfx B d x) := by
  unfold cntP; exact List.countP_pos_iff.mpr ⟨x, hx, by simp⟩

/-- The erase loop at depth `d`, at node `v` (the prefix of `x`): the counts on the path down to `v` already
exclude one copy of `x`. -/
structure ELInv (B : Nat) (S : List Nat) (x d : Nat) (c0 c1 cnt : Array Int) (v : Nat) (pre : Nat → Nat × Nat) :
    Prop where
  shape : Shape B c0 c1 pre
  szc : cnt.size = c0.size
  hv : v < c0.size
  prev : pre v = (d, pfx B d x)
  hd : d ≤ B
  cnt : ∀ u < c0.size, cnt[u]! + (if (pre u).1 ≤ d ∧ (pre u).2 = pfx B (pre u).1 x then 1 else 0) =
    (cntP B S (pre u) : Int)
  absent : ∀ u < c0.size, ∀ j < 2, (pre u).1 < B → ch c0 c1 j u = -1 →
    cntP B S ((pre u).1 + 1, 2 * (pre u).2 + j) = 0
  mem : x ∈ S

theorem elinv_start {B : Nat} {S : List Nat} {st : cp.BinaryTrie (B : Int)} {pre : Nat → Nat × Nat}
    (hI : TInv B S st pre) {x : Nat} (hx : x ∈ S) :
    ELInv B S x 0 st.c0_ st.c1_ (set st.cnt_ 0 (st.cnt_[0]! - 1)) 0 pre := by
  have hN := hI.shape.pos
  have hxB := hI.bound x hx
  refine ⟨hI.shape, by simp [set, hI.szc], hN, by rw [hI.shape.root, pfx_zero hxB], Nat.zero_le _,
    fun u hu => ?_, hI.absent, hx⟩
  rw [getElemBang_set _ _ _ _ (by simp [hI.szc]; omega)]
  by_cases e : u = 0
  · subst e; simp only [Int.toNat_zero, if_true, hI.cnt 0 hN, hI.shape.root, pfx_zero hxB]; simp
  · have : ¬((pre u).1 ≤ 0 ∧ (pre u).2 = pfx B (pre u).1 x) := by
      rintro ⟨h1, -⟩; exact e (hI.shape.depth0 hu (by omega))
    simp only [Int.toNat_zero, e, if_false, this, hI.cnt u hu]; simp

theorem estep {B : Nat} {S : List Nat} {x d : Nat} {c0 c1 cnt : Array Int} {v : Nat} {pre : Nat → Nat × Nat}
    (hL : ELInv B S x d c0 c1 cnt v pre) (hdB : d < B) :
    let c := ch c0 c1 (bitN B d x) v
    0 ≤ c ∧ ELInv B S x (d + 1) c0 c1 (set cnt c (cnt[c.toNat]! - 1)) c.toNat pre := by
  intro c
  have hj := bitN_lt B d x
  have hc : c ≠ -1 := by
    intro h
    have h1 := hL.absent v hL.hv _ hj (by rw [hL.prev]; exact hdB) h
    simp only [hL.prev] at h1; rw [← pfx_bit x hdB] at h1
    have h2 := cntP_pos (B := B) hL.mem (d + 1); omega
  rcases hL.shape.child v hL.hv _ hj with h1 | ⟨hc0, hcN, -, hpc⟩
  · exact absurd h1 hc
  rw [hL.prev, ← pfx_bit x hdB] at hpc
  have hcs : c.toNat < cnt.size := by rw [hL.szc]; omega
  have hcN' : c.toNat < c0.size := by omega
  refine ⟨by omega, ⟨hL.shape, by simp [set, hL.szc], hcN', hpc, by omega, fun u hu => ?_, hL.absent, hL.mem⟩⟩
  rw [getElemBang_set _ _ _ _ hcs]
  by_cases e : u = c.toNat
  · subst e; rw [if_pos rfl, ← hL.cnt _ hcN', hpc]; simp
  · rw [if_neg e, ← hL.cnt u hu]
    congr 1
    by_cases hdu : (pre u).1 = d + 1 ∧ (pre u).2 = pfx B (d + 1) x
    · exact absurd (hL.shape.inj u hu _ hcN' (by rw [hpc]; exact Prod.ext hdu.1 hdu.2)) e
    · by_cases h2 : (pre u).1 ≤ d
      · simp [h2, show (pre u).1 ≤ d + 1 by omega]
      · have : ¬((pre u).1 ≤ d + 1 ∧ (pre u).2 = pfx B (pre u).1 x) := by
          rintro ⟨h3, h4⟩; exact hdu ⟨by omega, by rw [h4, show (pre u).1 = d + 1 by omega]⟩
        simp [h2, this]

theorem elinv_finish {B : Nat} {S : List Nat} {x : Nat} {c0 c1 cnt : Array Int} {v : Nat} {pre : Nat → Nat × Nat}
    (hL : ELInv B S x B c0 c1 cnt v pre) (hb : ∀ y ∈ S, y < 2 ^ B) (hB : B ≤ 63) :
    TInv B (S.erase x) ⟨c0, c1, cnt⟩ pre := by
  refine ⟨hL.shape, hL.szc, fun u hu => ?_, fun u hu j hj hdu habs => ?_,
    fun y hy => hb y (List.mem_of_mem_erase hy), hB⟩
  · simp only
    have h := hL.cnt u hu
    rw [cntP_erase B hL.mem] at h
    have := hL.shape.depth u hu
    by_cases h' : pfx B (pre u).1 x = (pre u).2
    · simp [h', this] at h; omega
    · have : ¬((pre u).1 ≤ B ∧ (pre u).2 = pfx B (pre u).1 x) := fun h'' => h' h''.2.symm
      simp [h', this] at h; omega
  · have := hL.absent u hu j hj hdu habs
    rw [cntP_erase B hL.mem] at this; omega

/-- A read-only step from node `v` (prefix `q` of depth `d < B`) to child `j`. -/
theorem rstep {B : Nat} {S : List Nat} {st : cp.BinaryTrie (B : Int)} {pre : Nat → Nat × Nat}
    (hI : TInv B S st pre) {v d q j : Nat} (hv : v < st.c0_.size) (hp : pre v = (d, q)) (hd : d < B) (hj : j < 2) :
    (ch st.c0_ st.c1_ j v = -1 → cntP B S (d + 1, 2 * q + j) = 0) ∧
    (ch st.c0_ st.c1_ j v ≠ -1 → 0 < ch st.c0_ st.c1_ j v ∧ ch st.c0_ st.c1_ j v < st.c0_.size ∧
      pre (ch st.c0_ st.c1_ j v).toNat = (d + 1, 2 * q + j)) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := hI.absent v hv j hj (by rw [hp]; exact hd) h; rw [hp] at this; exact this
  · rcases hI.shape.child v hv j hj with h1 | ⟨h1, h2, -, h4⟩
    · exact absurd h1 h
    · rw [hp] at h4; exact ⟨h1, h2, h4⟩

theorem count_top (B : Nat) (S : List Nat) (x : Nat) : cntP B S (B, x) = S.count x := by
  unfold cntP; rw [List.count_eq_countP]; congr 1; funext y; by_cases h : y = x <;> simp [pfx_top, h]

theorem count_zero {B : Nat} {S : List Nat} {x d : Nat} (h : cntP B S (d, pfx B d x) = 0) : S.count x = 0 := by
  unfold cntP at h; rw [List.countP_eq_zero] at h
  exact List.count_eq_zero.mpr (fun hx => h x hx (by simp))

theorem rangeDown_cursor {a b cur : Int} {pref suff : List Int} (h : rangeDown a b = pref ++ cur :: suff) :
    cur = b - pref.length ∧ pref.length < (b - a + 1).toNat := by
  have hl : pref.length < (rangeDown a b).length := by rw [h]; simp
  have e := congrArg (fun l => l[pref.length]?) h
  simp only [List.getElem?_append_right (Nat.le_refl pref.length), Nat.sub_self, List.getElem?_cons_zero] at e
  simp only [rangeDown, List.length_map, List.length_range] at e hl
  rw [List.getElem?_map, List.getElem?_range hl] at e
  simp at e
  exact ⟨by omega, hl⟩

/-- The bit tested at loop position `cur` (= `B - 1 - d`) and the child it selects. -/
theorem bit_step {B : Nat} (hB : B ≤ 63) (x : UInt64) {cur : Int} {pref suff : List Int}
    (hr : rangeDown 0 ((B : Int) - 1) = pref ++ cur :: suff) (c0 c1 : Array Int) (v : Int) (hv : 0 ≤ v) :
    pref.length < B ∧
    (decide (((x >>> (UInt64.ofInt cur)) &&& (1 : UInt64)) ≠ (0 : UInt64))) = x.toNat.testBit (B - pref.length - 1) ∧
    (if x.toNat.testBit (B - pref.length - 1) = true then get c1 v else get c0 v) =
      ch c0 c1 (bitN B pref.length x.toNat) v.toNat ∧
    ((x.toNat.testBit (B - pref.length - 1) = true) ↔ bitN B pref.length x.toNat = 1) ∧
    cur = (B : Int) - 1 - pref.length := by
  obtain ⟨hc, hl⟩ := rangeDown_cursor hr
  have hl' : pref.length < B := by omega
  refine ⟨hl', ?_, ?_, ?_, by omega⟩
  · rw [bit_u64 x cur (by omega) (by omega)]; congr 1; omega
  · unfold ch bitN get; split <;> simp_all
  · unfold bitN; split <;> simp_all

theorem insert_spec (B : Nat) (S : List Nat) (st : cp.BinaryTrie (B : Int)) (pre : Nat → Nat × Nat)
    (hI : TInv B S st pre) (x : UInt64) (hx : x.toNat < 2 ^ B) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.BinaryTrie.insert st x
    ⦃⇓ r c => ⌜(∃ pre', TInv B (S ++ [x.toNat]) r pre') ∧ c ≤ t0 + 1 + 4 * B⌝⦄ := by
  mvcgen [cp.BinaryTrie.insert]
  case inv1 =>
    exact ⇓⟨xs, z⟩ c => ⌜0 ≤ z.2.2.2 ∧ (∃ pre', LInv B S x.toNat xs.prefix.length z.1 z.2.1 z.2.2.1 z.2.2.2.toNat pre') ∧
      c ≤ t0 + 1 + 4 * xs.prefix.length⌝
  case vc1.step.isTrue.isTrue =>
    rename_i s0 h0 c00 c10 cn0 cn1 pref cur suff hr b C0 S1 C1 S2 CN v s hinv bit nx jp hneg N C0' C1' CN' hbit C1'' CN''
    simp only [C0, S1, C1, S2, CN, v] at hinv
    obtain ⟨hv0, ⟨pre', hL⟩, hc⟩ := hinv
    obtain ⟨hlt, hb1, hb2, hb3, hcur⟩ := bit_step hI.hB x hr b.1 b.2.1 b.2.2.2 hv0
    simp only [bit, hb1] at hbit
    simp only [nx, bit, hb1, C0, C1, S1, S2, v] at hneg; rw [hb2] at hneg
    have habs : ch b.1 b.2.1 (bitN B pref.length x.toNat) b.2.2.2.toNat = -1 := by
      rcases hL.shape.child _ hL.hv _ (bitN_lt _ _ _) with h | ⟨h, -⟩
      · exact h
      · simp at hneg; omega
    obtain ⟨hs0, hs1, hch⟩ := ch_new hL.shape.sz hL.hv true
    have key := step_new hL (by omega) habs _ _ hs0 hs1 (by
      intro j' u hj' hu; rw [hch j' u hj' hu]; simp only [if_true, hb3.mp hbit])
    simp only [C1'', CN'', CN', C1', C0', N, C0, C1, CN, v, size, get] at key ⊢
    have ev : ((b.2.2.2.toNat : Nat) : Int) = b.2.2.2 := by omega
    rw [ev] at key
    refine ⟨by omega, ⟨_, by simpa using key⟩, by simp; omega⟩
  case vc2.step.isTrue.isFalse =>
    rename_i s0 h0 c00 c10 cn0 cn1 pref cur suff hr b C0 S1 C1 S2 CN v s hinv bit nx jp hneg N C0' C1' CN' hbit C0'' CN''
    simp only [C0, S1, C1, S2, CN, v] at hinv
    obtain ⟨hv0, ⟨pre', hL⟩, hc⟩ := hinv
    obtain ⟨hlt, hb1, hb2, hb3, hcur⟩ := bit_step hI.hB x hr b.1 b.2.1 b.2.2.2 hv0
    simp only [bit, hb1] at hbit
    simp only [nx, bit, hb1, C0, C1, S1, S2, v] at hneg; rw [hb2] at hneg
    have habs : ch b.1 b.2.1 (bitN B pref.length x.toNat) b.2.2.2.toNat = -1 := by
      rcases hL.shape.child _ hL.hv _ (bitN_lt _ _ _) with h | ⟨h, -⟩
      · exact h
      · simp at hneg; omega
    obtain ⟨hs0, hs1, hch⟩ := ch_new hL.shape.sz hL.hv false
    have key := step_new hL (by omega) habs _ _ hs0 hs1 (by
      intro j' u hj' hu; rw [hch j' u hj' hu]; simp only [Bool.false_eq_true, if_false]; congr 2; simp only [bitN] at hb3 ⊢; split <;> simp_all)
    simp only [C0'', CN'', CN', C1', C0', N, C0, C1, CN, v, size, get] at key ⊢
    have ev : ((b.2.2.2.toNat : Nat) : Int) = b.2.2.2 := by omega
    rw [ev] at key
    refine ⟨by omega, ⟨_, by simpa using key⟩, by simp; omega⟩
  case vc3.step.isFalse =>
    rename_i s0 h0 c00 c10 cn0 cn1 pref cur suff hr b C0 S1 C1 S2 CN v s hinv bit nx jp hpos CN'
    simp only [C0, S1, C1, S2, CN, v] at hinv
    obtain ⟨hv0, ⟨pre', hL⟩, hc⟩ := hinv
    obtain ⟨hlt, hb1, hb2, hb3, hcur⟩ := bit_step hI.hB x hr b.1 b.2.1 b.2.2.2 hv0
    simp only [CN', CN, nx, bit, hb1, C0, C1, S1, S2, v] at hpos ⊢; rw [hb2] at hpos ⊢
    have hne : ch b.1 b.2.1 (bitN B pref.length x.toNat) b.2.2.2.toNat ≠ -1 := by simp at hpos; omega
    obtain ⟨h0', key⟩ := step_old hL (by omega) hne
    simp only [get] at key ⊢
    refine ⟨h0', ⟨_, by simpa using key⟩, by simp; omega⟩
  case vc4.pre =>
    rename_i s0 h0 c00 c10 cn0 cn1
    simp only [c00, c10, cn1, cn0, get]
    exact ⟨le_refl _, ⟨pre, by simpa using linv_start hI hx⟩, by simp; omega⟩
  case vc5.post.success =>
    rename_i s0 h0 c00 c10 cn0 cn1 r C0 S1 C1 S2 CN s hinv
    obtain ⟨hv0, ⟨pre', hL⟩, hc⟩ := hinv
    have hlen : (rangeDown 0 ((B : Int) - 1)).length = B := by simp [rangeDown]
    simp only [hlen] at hL hc
    refine ⟨⟨pre', linv_finish hL hI.bound hx hI.hB⟩, by omega⟩
  all_goals simp

theorem erase_spec (B : Nat) (S : List Nat) (st : cp.BinaryTrie (B : Int)) (pre : Nat → Nat × Nat)
    (hI : TInv B S st pre) (x : UInt64) (hx : x.toNat ∈ S) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.BinaryTrie.erase st x
    ⦃⇓ r c => ⌜(∃ pre', TInv B (S.erase x.toNat) r pre') ∧ c ≤ t0 + 1 + B⌝⦄ := by
  mvcgen [cp.BinaryTrie.erase]
  case inv1 =>
    exact ⇓⟨xs, z⟩ c => ⌜0 ≤ z.2 ∧ ELInv B S x.toNat xs.prefix.length st.c0_ st.c1_ z.1 z.2.toNat pre ∧
      c ≤ t0 + 1 + xs.prefix.length⌝
  case vc1.step =>
    rename_i s0 h0 c00 c10 cn0 cn1 pref cur suff hr b CN v s hinv bit v' CN'
    simp only [CN, v] at hinv
    obtain ⟨hv0, hL, hc⟩ := hinv
    obtain ⟨hlt, hb1, hb2, hb3, hcur⟩ := bit_step hI.hB x hr st.c0_ st.c1_ b.2 hv0
    simp only [CN', v', CN, v, bit, hb1, c00, c10] at ⊢; rw [hb2]
    obtain ⟨h0', key⟩ := estep hL (by omega)
    simp only [get] at key ⊢
    refine ⟨h0', by simpa using key, by simp; omega⟩
  case vc2.pre =>
    rename_i s0 h0 c00 c10 cn0 cn1
    simp only [c00, c10, cn1, cn0, get]
    exact ⟨le_refl _, by simpa using elinv_start hI hx, by simp; omega⟩
  case vc3.post.success =>
    rename_i s0 h0 c00 c10 cn0 cn1 r CN s hinv
    obtain ⟨hv0, hL, hc⟩ := hinv
    have hlen : (rangeDown 0 ((B : Int) - 1)).length = B := by simp [rangeDown]
    simp only [hlen] at hL hc
    exact ⟨⟨pre, elinv_finish hL hI.bound hI.hB⟩, by omega⟩
  all_goals simp

theorem count_spec (B : Nat) (S : List Nat) (st : cp.BinaryTrie (B : Int)) (pre : Nat → Nat × Nat)
    (hI : TInv B S st pre) (x : UInt64) (hx : x.toNat < 2 ^ B) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.BinaryTrie.count st x
    ⦃⇓ r c => ⌜r = (S.count x.toNat : Int) ∧ c ≤ t0 + 1 + B⌝⦄ := by
  mvcgen [cp.BinaryTrie.count]
  case inv1 =>
    exact ⇓⟨xs, z⟩ c => ⌜((z.1 = none ∧ 0 ≤ z.2 ∧ z.2.toNat < st.c0_.size ∧
      pre z.2.toNat = (xs.prefix.length, pfx B xs.prefix.length x.toNat)) ∨ (z.1 = some 0 ∧ S.count x.toNat = 0 ∧ xs.suffix = [])) ∧
      c ≤ t0 + 1 + xs.prefix.length⌝
  case vc1.step.isTrue =>
    rename_i s0 h0 c00 c10 cn0 pref cur suff hr b v s hinv bit v' hneg
    obtain ⟨⟨hnone, hv0, hvN, hp⟩ | ⟨hsome, -, hsuf⟩, hc⟩ := hinv
    · obtain ⟨hlt, hb1, hb2, hb3, hcur⟩ := bit_step hI.hB x hr st.c0_ st.c1_ b.2 hv0
      simp only [v', bit, hb1, c00, c10, v] at hneg; rw [hb2] at hneg
      have hch : ch st.c0_ st.c1_ (bitN B pref.length x.toNat) b.2.toNat = -1 := by
        by_contra hne
        have := ((rstep hI hvN hp hlt (bitN_lt _ _ _)).2 hne).1
        simp at hneg; omega
      have := (rstep hI hvN hp hlt (bitN_lt _ _ _)).1 hch
      rw [← pfx_bit _ hlt] at this
      have hlen : (rangeDown 0 ((B : Int) - 1)).length = B := by simp [rangeDown]
      have hc' : s ≤ t0 + 1 + pref.length := hc
      exact ⟨Or.inr ⟨rfl, count_zero this, rfl⟩, by simp only [hlen]; omega⟩
    · simp at hsuf
  case vc2.step.isFalse =>
    rename_i s0 h0 c00 c10 cn0 pref cur suff hr b v s hinv bit v' hneg
    obtain ⟨⟨hnone, hv0, hvN, hp⟩ | ⟨hsome, -, hsuf⟩, hc⟩ := hinv
    · obtain ⟨hlt, hb1, hb2, hb3, hcur⟩ := bit_step hI.hB x hr st.c0_ st.c1_ b.2 hv0
      simp only [v', bit, hb1, c00, c10, v] at hneg ⊢; rw [hb2] at hneg ⊢
      have hne : ch st.c0_ st.c1_ (bitN B pref.length x.toNat) b.2.toNat ≠ -1 := by simp at hneg; omega
      obtain ⟨h1, h2, h3⟩ := (rstep hI hvN hp hlt (bitN_lt _ _ _)).2 hne
      rw [← pfx_bit _ hlt] at h3
      have hc' : s ≤ t0 + 1 + pref.length := hc
      refine ⟨Or.inl ⟨by simp, by omega, by omega, by simpa using h3⟩, by simp; omega⟩
    · simp at hsuf
  case vc3.pre =>
    have := hI.shape.pos
    exact ⟨Or.inl ⟨rfl, le_refl _, by simp; omega, by simp [hI.shape.root, pfx_zero hx]⟩, by simp; omega⟩
  case vc4.post.success.h_1 =>
    rename_i s0 h0 c00 c10 cn0 r rr v a hx' s hinv
    obtain ⟨⟨hnone, -⟩ | ⟨hsome, hz, -⟩, hc⟩ := hinv
    · have : r.1 = some a := hx'; rw [this] at hnone; simp at hnone
    · have : r.1 = some a := hx'; rw [this] at hsome; simp at hsome
      have hlen : (rangeDown 0 ((B : Int) - 1)).length = B := by simp [rangeDown]
      simp only [hlen] at hc
      exact ⟨by rw [hsome, hz]; simp, by omega⟩
  case vc5.post.success.h_2 =>
    rename_i s0 h0 c00 c10 cn0 r rr v hx' s hinv
    obtain ⟨⟨hnone, hv0, hvN, hp⟩ | ⟨hsome, hz, -⟩, hc⟩ := hinv
    · have hlen : (rangeDown 0 ((B : Int) - 1)).length = B := by simp [rangeDown]
      simp only [hlen, pfx_top] at hp hc
      simp only [cn0, v, get]
      rw [hI.cnt _ hvN, hp, count_top]
      exact ⟨rfl, by omega⟩
    · have : r.1 = none := hx'; rw [this] at hsome; simp at hsome
  all_goals simp

theorem xor_bit (a b β γ : Nat) (h1 : β < 2) (h2 : γ < 2) :
    (2 * a + β) ^^^ (2 * b + γ) = 2 * (a ^^^ b) + (β ^^^ γ) := by
  apply Nat.eq_of_testBit_eq; intro i
  cases i with
  | zero => simp [Nat.testBit_zero]
  | succ i =>
    rw [Nat.testBit_succ, Nat.testBit_succ, ← Nat.testBit_succ, ← Nat.testBit_succ (2 * (a ^^^ b) + (β ^^^ γ)),
      Nat.testBit_xor, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
    have e1 : (2 * a + β) / 2 = a := by omega
    have e2 : (2 * b + γ) / 2 = b := by omega
    have hx : β ^^^ γ < 2 := by
      rcases (show β = 0 ∨ β = 1 by omega) with rfl | rfl <;> rcases (show γ = 0 ∨ γ = 1 by omega) with rfl | rfl <;> decide
    have e3 : (2 * (a ^^^ b) + (β ^^^ γ)) / 2 = a ^^^ b := by omega
    rw [e1, e2, e3, Nat.testBit_xor]

theorem xor_inj {a b c : Nat} (h : a ^^^ b = a ^^^ c) : b = c := by
  have := congrArg (a ^^^ ·) h
  simpa [← Nat.xor_assoc] using this

theorem cntP_split {B d : Nat} (S : List Nat) (p : Nat) (h : d < B) :
    cntP B S (d, p) = cntP B S (d + 1, 2 * p) + cntP B S (d + 1, 2 * p + 1) := by
  unfold cntP
  simp only
  induction S with
  | nil => simp
  | cons y S ih =>
    simp only [List.countP_cons, ih]
    have := pfx_bit y h
    have := bitN_lt B d y
    by_cases e : pfx B d y = p
    · simp [e]; split_ifs <;> omega
    · have h1 : ¬(pfx B (d + 1) y = 2 * p) := by omega
      have h2 : ¬(pfx B (d + 1) y = 2 * p + 1) := by omega
      simp [e, h1, h2]

theorem cntP_nonneg_cnt {B : Nat} {S : List Nat} {st : cp.BinaryTrie (B : Int)} {pre : Nat → Nat × Nat}
    (hI : TInv B S st pre) {u : Nat} (hu : u < st.c0_.size) : 0 ≤ st.cnt_[u]! := by
  rw [hI.cnt u hu]; omega

/-- The `min_xor` descent at depth `d`, at node `v` with prefix `p`: `r` holds the top `d` bits of the answer,
which are optimal. -/
structure MInv (B : Nat) (S : List Nat) (x d : Nat) (st : cp.BinaryTrie (B : Int)) (pre : Nat → Nat × Nat)
    (v p r : Nat) : Prop where
  hv : v < st.c0_.size
  prev : pre v = (d, p)
  pos : 0 < cntP B S (d, p)
  hr : r = (pfx B d x ^^^ p) * 2 ^ (B - d)
  opt : ∀ y ∈ S, pfx B d x ^^^ p ≤ pfx B d x ^^^ pfx B d y
  hd : d ≤ B

theorem mstep {B : Nat} {S : List Nat} {x d : Nat} {st : cp.BinaryTrie (B : Int)} {pre : Nat → Nat × Nat}
    (hI : TInv B S st pre) {v p r : Nat} (hM : MInv B S x d st pre v p r) (hdB : d < B) :
    (0 ≤ ch st.c0_ st.c1_ (bitN B d x) v ∧ 0 < st.cnt_[(ch st.c0_ st.c1_ (bitN B d x) v).toNat]! → MInv B S x (d + 1) st pre (ch st.c0_ st.c1_ (bitN B d x) v).toNat (2 * p + (bitN B d x)) r) ∧
    (¬(0 ≤ ch st.c0_ st.c1_ (bitN B d x) v ∧ 0 < st.cnt_[(ch st.c0_ st.c1_ (bitN B d x) v).toNat]!) → 0 ≤ ch st.c0_ st.c1_ (1 - bitN B d x) v ∧
      MInv B S x (d + 1) st pre (ch st.c0_ st.c1_ (1 - bitN B d x) v).toNat (2 * p + (1 - (bitN B d x))) (r + 2 ^ (B - d - 1))) := by
  have hβ := bitN_lt B d x
  have hpow : 2 ^ (B - d) = 2 * 2 ^ (B - d - 1) := by
    have e : 2 ^ (B - d) = 2 ^ (B - d - 1 + 1) := by congr 1; omega
    rw [e, Nat.pow_succ]; omega
  have hX := pfx_bit x hdB
  have hrs := rstep hI hM.hv hM.prev hdB hβ
  have hro := rstep hI hM.hv hM.prev hdB (show 1 - (bitN B d x) < 2 by omega)
  refine ⟨fun ⟨h0, hc⟩ => ?_, fun hn => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hrs.2 (by omega)
    have h2' : (ch st.c0_ st.c1_ (bitN B d x) v).toNat < st.c0_.size := by omega
    refine ⟨h2', h3, ?_, ?_, fun y hy => ?_, by omega⟩
    · have := hI.cnt _ h2'; rw [h3] at this; omega
    · rw [hM.hr, hX, xor_bit _ _ _ _ hβ hβ, Nat.xor_self, hpow, show B - (d + 1) = B - d - 1 by omega]
      simp only [Nat.add_zero]; rw [Nat.mul_left_comm, Nat.mul_assoc]
    · rw [hX, pfx_bit y hdB, xor_bit _ _ _ _ hβ hβ, xor_bit _ _ _ _ hβ (bitN_lt B d y), Nat.xor_self]
      have := hM.opt y hy; omega
  · have hz : cntP B S (d + 1, 2 * p + (bitN B d x)) = 0 := by
      by_cases hs : ch st.c0_ st.c1_ (bitN B d x) v = -1
      · exact hrs.1 hs
      · obtain ⟨h1, h2, h3⟩ := hrs.2 hs
        have := hI.cnt _ (by omega : (ch st.c0_ st.c1_ (bitN B d x) v).toNat < st.c0_.size); rw [h3] at this
        have : ¬ (0 < st.cnt_[(ch st.c0_ st.c1_ (bitN B d x) v).toNat]!) := fun h => hn ⟨by omega, h⟩
        omega
    have hsplit := cntP_split S p hdB
    have hpos' : 0 < cntP B S (d + 1, 2 * p + (1 - (bitN B d x))) := by
      have := hM.pos
      rcases (show (bitN B d x) = 0 ∨ (bitN B d x) = 1 by omega) with e | e
      · rw [e, show 2 * p + 0 = 2 * p by omega] at hz; rw [e, show 2 * p + (1 - 0) = 2 * p + 1 by omega]; omega
      · rw [e] at hz; rw [e, show 2 * p + (1 - 1) = 2 * p by omega]; omega
    have hne : ch st.c0_ st.c1_ (1 - bitN B d x) v ≠ -1 := fun h => by have := hro.1 h; omega
    obtain ⟨h1, h2, h3⟩ := hro.2 hne
    refine ⟨by omega, by omega, h3, hpos', ?_, fun y hy => ?_, by omega⟩
    · rw [hM.hr, hX, xor_bit _ _ _ _ hβ (by omega), hpow]
      have : (bitN B d x) ^^^ (1 - (bitN B d x)) = 1 := by rcases (show (bitN B d x) = 0 ∨ (bitN B d x) = 1 by omega) with e | e <;> rw [e] <;> decide
      rw [this, show B - (d + 1) = B - d - 1 by omega, Nat.add_mul, Nat.mul_assoc, Nat.one_mul,
        Nat.mul_left_comm (pfx B d x ^^^ p) 2]
    · have hγ := bitN_lt B d y
      rw [hX, pfx_bit y hdB, xor_bit _ _ _ _ hβ (by omega), xor_bit _ _ _ _ hβ hγ]
      have : (bitN B d x) ^^^ (1 - (bitN B d x)) = 1 := by rcases (show (bitN B d x) = 0 ∨ (bitN B d x) = 1 by omega) with e | e <;> rw [e] <;> decide
      rw [this]
      have ho := hM.opt y hy
      rcases Nat.lt_or_ge (pfx B d x ^^^ p) (pfx B d x ^^^ pfx B d y) with hlt | hge
      · omega
      · have hY : pfx B d y = p := (xor_inj (a := pfx B d x) (by omega)).symm
        have hgb : bitN B d y ≠ (bitN B d x) := by
          intro e
          have : 0 < cntP B S (d + 1, 2 * p + (bitN B d x)) := by
            unfold cntP; exact List.countP_pos_iff.mpr ⟨y, hy, by simp [pfx_bit y hdB, hY, e]⟩
          omega
        have : (bitN B d x) ^^^ bitN B d y = 1 := by
          rcases (show (bitN B d x) = 0 ∨ (bitN B d x) = 1 by omega) with e | e <;> rcases (show bitN B d y = 0 ∨ bitN B d y = 1 by omega)
            with e2 | e2 <;> rw [e, e2] <;> first | decide | omega
        rw [this, hY]

theorem other_eq (c0 c1 : Array Int) (v : Int) (B d x : Nat) :
    (if x.testBit (B - d - 1) = true then get c0 v else get c1 v) = ch c0 c1 (1 - bitN B d x) v.toNat := by
  unfold ch bitN get; split <;> simp_all

theorem cntP_root {B : Nat} {S : List Nat} (hb : ∀ y ∈ S, y < 2 ^ B) (hS : S ≠ []) : 0 < cntP B S (0, 0) := by
  obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil S hS
  unfold cntP; exact List.countP_pos_iff.mpr ⟨y, hy, by simp [pfx_zero (hb y hy)]⟩

theorem min_xor_spec (B : Nat) (S : List Nat) (st : cp.BinaryTrie (B : Int)) (pre : Nat → Nat × Nat)
    (hI : TInv B S st pre) (hS : S ≠ []) (x : UInt64) (hx : x.toNat < 2 ^ B) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.BinaryTrie.min_xor st x
    ⦃⇓ r c => ⌜(∃ y ∈ S, r.toNat = x.toNat ^^^ y) ∧ (∀ y ∈ S, r.toNat ≤ x.toNat ^^^ y) ∧ c ≤ t0 + 1 + B⌝⦄ := by
  mvcgen [cp.BinaryTrie.min_xor]
  case inv1 =>
    exact ⇓⟨xs, z⟩ c => ⌜0 ≤ z.1 ∧ (∃ p, MInv B S x.toNat xs.prefix.length st pre z.1.toNat p z.2.toNat) ∧
      c ≤ t0 + 1 + xs.prefix.length⌝
  case vc1.step.isTrue =>
    rename_i s0 h0 c00 c10 cn0 pref cur suff hr b v res s hinv bit same other hcond
    obtain ⟨hv0, ⟨p, hM⟩, hc⟩ := hinv
    replace hM : MInv B S x.toNat pref.length st pre b.1.toNat p b.2.toNat := hM
    obtain ⟨hlt, hb1, hb2, hb3, hcur⟩ := bit_step hI.hB x hr st.c0_ st.c1_ b.1 hv0
    simp only [same, bit, hb1, c00, c10, cn0, v] at hcond ⊢; rw [hb2] at hcond ⊢
    simp only [Bool.and_eq_true, ge_iff_le, gt_iff_lt, decide_eq_true_eq, get] at hcond
    have hc' : s ≤ t0 + 1 + pref.length := hc
    refine ⟨by omega, ⟨_, by simpa using (mstep hI hM hlt).1 ⟨by omega, hcond.2⟩⟩, by simp; omega⟩
  case vc2.step.isFalse =>
    rename_i s0 h0 c00 c10 cn0 pref cur suff hr b v res s hinv bit same other hcond res'
    obtain ⟨hv0, ⟨p, hM⟩, hc⟩ := hinv
    replace hM : MInv B S x.toNat pref.length st pre b.1.toNat p b.2.toNat := hM
    obtain ⟨hlt, hb1, hb2, hb3, hcur⟩ := bit_step hI.hB x hr st.c0_ st.c1_ b.1 hv0
    simp only [same, other, res', bit, hb1, c00, c10, cn0, v, res] at hcond ⊢; rw [hb2] at hcond
    rw [other_eq]
    simp only [Bool.and_eq_true, ge_iff_le, gt_iff_lt, decide_eq_true_eq, get] at hcond
    have hc' : s ≤ t0 + 1 + pref.length := hc
    obtain ⟨h0', key⟩ := (mstep hI hM hlt).2 hcond
    have hcurN : cur.toNat = B - pref.length - 1 := by omega
    have hB63 := hI.hB
    have hor := or_bit_u64 b.2 cur (by omega) (by omega) (by
      rw [hM.hr, hcurN, show B - pref.length - 1 + 1 = B - pref.length by omega]; exact Nat.mul_mod_left _ _)
    rw [hcurN] at hor
    refine ⟨h0', ⟨_, by rw [hor]; simpa using key⟩, by simp; omega⟩
  case vc3.pre =>
    refine ⟨le_refl _, ⟨0, ⟨by have := hI.shape.pos; simp; omega, by simpa using hI.shape.root, cntP_root hI.bound hS,
      by simp [pfx_zero hx], fun y hy => by simp [pfx_zero hx, pfx_zero (hI.bound y hy)], Nat.zero_le _⟩⟩, by simp; omega⟩
  case vc4.post.success =>
    rename_i s0 h0 c00 c10 cn0 r res s hinv
    obtain ⟨hv0, ⟨p, hM⟩, hc⟩ := hinv
    have hlen : (rangeDown 0 ((B : Int) - 1)).length = B := by simp [rangeDown]
    simp only [hlen] at hM hc
    have hpos := hM.pos
    unfold cntP at hpos
    obtain ⟨y, hy, hpy⟩ := List.countP_pos_iff.mp hpos
    simp only [pfx_top, decide_eq_true_eq] at hpy
    have hr := hM.hr
    simp only [pfx_top, Nat.sub_self, Nat.pow_zero, Nat.mul_one] at hr
    refine ⟨⟨y, hy, by rw [hr, hpy]⟩, fun z hz => ?_, by omega⟩
    have := hM.opt z hz
    simp only [pfx_top] at this
    rw [hr]; exact this
  all_goals simp

/-- The number of elements whose prefix of depth `d` is below `p`. -/
def ltP (B : Nat) (S : List Nat) (d p : Nat) : Nat := S.countP (fun y => pfx B d y < p)

theorem ltP_left {B d : Nat} (S : List Nat) (p : Nat) (h : d < B) : ltP B S (d + 1) (2 * p) = ltP B S d p := by
  unfold ltP; congr 1; funext y
  have := pfx_bit y h; have := bitN_lt B d y
  apply decide_eq_decide.mpr; omega

theorem ltP_right {B d : Nat} (S : List Nat) (p : Nat) (h : d < B) :
    ltP B S (d + 1) (2 * p + 1) = ltP B S d p + cntP B S (d + 1, 2 * p) := by
  unfold ltP cntP; simp only
  induction S with
  | nil => simp
  | cons y S ih =>
    simp only [List.countP_cons, ih, decide_eq_true_eq]
    have := pfx_bit y h; have := bitN_lt B d y
    split_ifs <;> omega

theorem cntP_root_len {B : Nat} {S : List Nat} (hb : ∀ y ∈ S, y < 2 ^ B) : cntP B S (0, 0) = S.length := by
  unfold cntP; rw [List.countP_eq_length]; intro y hy; simp [pfx_zero (hb y hy)]

theorem ltP_le_top (B : Nat) (S : List Nat) (r : Nat) :
    S.countP (fun y => y ≤ r) = ltP B S B r + cntP B S (B, r) := by
  unfold ltP cntP; simp only [pfx_top]
  induction S with
  | nil => simp
  | cons y S ih =>
    simp only [List.countP_cons, ih]
    by_cases e1 : y < r
    · have : ¬ y = r := by omega
      have : y ≤ r := by omega
      simp [*]; omega
    · by_cases e2 : y = r
      · simp [*]; omega
      · have : ¬ y ≤ r := by omega
        simp [*]

/-- The `kth` descent at depth `d`, at node `v` with prefix `p`: `k = k' + ltP d p`, `k' < cntP (d, p)`, `r` holds
the top `d` bits. -/
structure KInv (B : Nat) (S : List Nat) (k d : Nat) (st : cp.BinaryTrie (B : Int)) (pre : Nat → Nat × Nat)
    (v p k' r : Nat) : Prop where
  hv : v < st.c0_.size
  prev : pre v = (d, p)
  lt : k' < cntP B S (d, p)
  hk : k = k' + ltP B S d p
  hr : r = p * 2 ^ (B - d)
  hd : d ≤ B

theorem kstep {B : Nat} {S : List Nat} {k d : Nat} {st : cp.BinaryTrie (B : Int)} {pre : Nat → Nat × Nat}
    (hI : TInv B S st pre) {v p k' r : Nat} (hK : KInv B S k d st pre v p k' r) (hdB : d < B) :
    let z := ch st.c0_ st.c1_ 0 v
    let cz : Int := if 0 ≤ z then st.cnt_[z.toNat]! else 0
    cz = cntP B S (d + 1, 2 * p) ∧
    ((k' : Int) < cz → 0 ≤ z ∧ KInv B S k (d + 1) st pre z.toNat (2 * p) k' r) ∧
    (¬ (k' : Int) < cz → 0 ≤ ch st.c0_ st.c1_ 1 v ∧
      KInv B S k (d + 1) st pre (ch st.c0_ st.c1_ 1 v).toNat (2 * p + 1) (k' - cntP B S (d + 1, 2 * p))
        (r + 2 ^ (B - d - 1))) := by
  intro z cz
  have hpow : 2 ^ (B - d) = 2 * 2 ^ (B - d - 1) := by
    have e : 2 ^ (B - d) = 2 ^ (B - d - 1 + 1) := by congr 1; omega
    rw [e, Nat.pow_succ]; omega
  have h0 := rstep hI hK.hv hK.prev hdB (show 0 < 2 by omega)
  have h1 := rstep hI hK.hv hK.prev hdB (show 1 < 2 by omega)
  simp only [Nat.add_zero] at h0
  have hcz : cz = cntP B S (d + 1, 2 * p) := by
    simp only [cz]
    by_cases hz : z = -1
    · rw [if_neg (by omega)]; have := h0.1 hz; omega
    · obtain ⟨a1, a2, a3⟩ := h0.2 hz
      rw [if_pos (by omega), hI.cnt _ (by omega), a3]
  have hsplit := cntP_split S p hdB
  refine ⟨hcz, fun hlt => ?_, fun hge => ?_⟩
  · have hz : z ≠ -1 := fun h => by have := h0.1 h; omega
    obtain ⟨a1, a2, a3⟩ := h0.2 hz
    refine ⟨by omega, ⟨by omega, a3, by omega, by rw [ltP_left S p hdB]; exact hK.hk, ?_, by omega⟩⟩
    rw [hK.hr, hpow, show B - (d + 1) = B - d - 1 by omega, Nat.mul_left_comm, Nat.mul_assoc]
  · have hlt := hK.lt
    have hne : ch st.c0_ st.c1_ 1 v ≠ -1 := fun h => by have := h1.1 h; omega
    obtain ⟨a1, a2, a3⟩ := h1.2 hne
    refine ⟨by omega, ⟨by omega, a3, by omega, by rw [ltP_right S p hdB, hK.hk]; omega, ?_, by omega⟩⟩
    rw [hK.hr, hpow, show B - (d + 1) = B - d - 1 by omega, Nat.add_mul, Nat.one_mul, Nat.mul_left_comm,
      Nat.mul_assoc]

theorem kth_spec (B : Nat) (S : List Nat) (st : cp.BinaryTrie (B : Int)) (pre : Nat → Nat × Nat)
    (hI : TInv B S st pre) (k : Nat) (hk : k < S.length) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.BinaryTrie.kth st k
    ⦃⇓ r c => ⌜S.countP (fun y => y < r.toNat) ≤ k ∧ k < S.countP (fun y => y ≤ r.toNat) ∧ c ≤ t0 + 1 + B⌝⦄ := by
  mvcgen [cp.BinaryTrie.kth]
  case inv1 =>
    exact ⇓⟨xs, z⟩ c => ⌜0 ≤ z.1 ∧ 0 ≤ z.2.1 ∧
      (∃ p, KInv B S k xs.prefix.length st pre z.2.1.toNat p z.1.toNat z.2.2.toNat) ∧ c ≤ t0 + 1 + xs.prefix.length⌝
  case vc1.step.isTrue =>
    rename_i s0 h0 c00 c10 cn0 k0 pref cur suff hr b kk S1 v res s hinv z cz hlt
    obtain ⟨hk0, hv0, ⟨p, hK⟩, hc⟩ := hinv
    replace hK : KInv B S k pref.length st pre b.2.1.toNat p b.1.toNat b.2.2.toNat := hK
    obtain ⟨hlt', -, -, -, hcur⟩ := bit_step hI.hB 0 hr st.c0_ st.c1_ b.2.1 hv0
    obtain ⟨hcz, kl, -⟩ := kstep hI hK hlt'
    have ez : z = ch st.c0_ st.c1_ 0 b.2.1.toNat := by simp [z, c00, ch, get, v, S1]
    have ecz : cz = (if 0 ≤ ch st.c0_ st.c1_ 0 b.2.1.toNat then st.cnt_[(ch st.c0_ st.c1_ 0 b.2.1.toNat).toNat]! else 0) := by
      simp only [cz, ez, cn0, get, ge_iff_le, decide_eq_true_eq]
    simp only [decide_eq_true_eq] at hlt
    rw [ecz] at hlt
    have hkk : kk = b.1 := rfl
    obtain ⟨hz0, key⟩ := kl (by rw [show ((b.1.toNat : Nat) : Int) = b.1 by omega]; exact hlt)
    have hc' : s ≤ t0 + 1 + pref.length := hc
    rw [ez]
    refine ⟨by omega, hz0, ⟨_, by simpa using key⟩, by simp; omega⟩
  case vc2.step.isFalse =>
    rename_i s0 h0 c00 c10 cn0 k0 pref cur suff hr b kk S1 v res s hinv z cz hlt k' v' res'
    obtain ⟨hk0, hv0, ⟨p, hK⟩, hc⟩ := hinv
    replace hK : KInv B S k pref.length st pre b.2.1.toNat p b.1.toNat b.2.2.toNat := hK
    obtain ⟨hlt', -, -, -, hcur⟩ := bit_step hI.hB 0 hr st.c0_ st.c1_ b.2.1 hv0
    obtain ⟨hcz, -, kr⟩ := kstep hI hK hlt'
    have ez : z = ch st.c0_ st.c1_ 0 b.2.1.toNat := by simp [z, c00, ch, get, v, S1]
    have ecz : cz = (if 0 ≤ ch st.c0_ st.c1_ 0 b.2.1.toNat then st.cnt_[(ch st.c0_ st.c1_ 0 b.2.1.toNat).toNat]! else 0) := by
      simp only [cz, ez, cn0, get, ge_iff_le, decide_eq_true_eq]
    simp only [decide_eq_true_eq] at hlt
    rw [ecz] at hlt
    obtain ⟨h10, key⟩ := kr (by rw [show ((b.1.toNat : Nat) : Int) = b.1 by omega]; exact hlt)
    have hc' : s ≤ t0 + 1 + pref.length := hc
    have ev' : v' = ch st.c0_ st.c1_ 1 b.2.1.toNat := by simp [v', c10, ch, get, v, S1]
    have hcurN : cur.toNat = B - pref.length - 1 := by omega
    have hB63 := hI.hB
    have hor := or_bit_u64 b.2.2 cur (by omega) (by omega) (by
      rw [hK.hr, hcurN, show B - pref.length - 1 + 1 = B - pref.length by omega]; exact Nat.mul_mod_left _ _)
    rw [hcurN] at hor
    have ek' : k' = b.1 - cz := rfl
    rw [ecz, hcz] at ek'
    have hlt2 := hK.lt
    have hsplit := cntP_split S p hlt'
    refine ⟨by omega, by rw [ev']; exact h10, ⟨2 * p + 1, ?_⟩, by simp; omega⟩
    have e1 : k'.toNat = b.1.toNat - cntP B S (pref.length + 1, 2 * p) := by
      rw [ek']; have : (cntP B S (pref.length + 1, 2 * p) : Int) ≤ b.1 := by
        have : ¬ (b.1 < (cntP B S (pref.length + 1, 2 * p) : Int)) := by rw [← hcz]; exact hlt
        omega
      omega
    simp only [List.length_append, List.length_singleton]
    rw [ev', e1, show res' = b.2.2 ||| 1 <<< UInt64.ofInt cur from rfl, hor]
    exact key
  case vc3.pre =>
    rename_i s0 h0 c00 c10 cn0 k0
    have hN := hI.shape.pos
    simp only [k0, List.length_nil, Int.toNat_natCast, Int.toNat_zero]
    refine ⟨by omega, le_refl _, ⟨0, ⟨by omega, hI.shape.root,
      by rw [cntP_root_len hI.bound]; exact hk, by simp [ltP], by simp, Nat.zero_le _⟩⟩, by omega⟩
  case vc4.post.success =>
    rename_i s0 h0 c00 c10 cn0 k0 r S1 res s hinv
    obtain ⟨hk0, hv0, ⟨p, hK⟩, hc⟩ := hinv
    have hlen : (rangeDown 0 ((B : Int) - 1)).length = B := by simp [rangeDown]
    simp only [hlen] at hK hc
    have hr := hK.hr
    simp only [Nat.sub_self, Nat.pow_zero, Nat.mul_one] at hr
    have hle := ltP_le_top B S p
    have hlt := hK.lt
    have hkk := hK.hk
    have hltp : S.countP (fun y => y < p) = ltP B S B p := by simp [ltP, pfx_top]
    rw [hr]
    refine ⟨by omega, by omega, by omega⟩
  all_goals simp

theorem init_spec (B : Nat) (hB : B ≤ 63) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.BinaryTrie.init (B := (B : Int))
    ⦃⇓ r c => ⌜(∃ pre, TInv B [] r pre) ∧ c = t0 + 4⌝⦄ := by
  mvcgen [cp.BinaryTrie.init]
  rename_i s0 h0 A C D
  simp only [A, C, D, replicate]
  refine ⟨⟨fun _ => (0, 0), ?_⟩, by simp; omega⟩
  have hch : ∀ j v, v < 1 → ch (Array.replicate (1 : Int).toNat (-1 : Int)) (Array.replicate (1 : Int).toNat (-1 : Int)) j v = -1 := by
    intro j v hv
    have : v = 0 := by omega
    subst this; unfold ch; split <;> rfl
  refine ⟨⟨by simp, by simp, rfl, fun v hv => by simp, fun u hu w hw _ => by simp at hu hw; omega,
    fun v hv j hj => Or.inl (hch j v (by simpa using hv)), fun u hu hu0 => by simp at hu; omega⟩, by simp,
    fun v hv => ?_, fun v hv j hj _ _ => by simp [cntP], fun y hy => by simp at hy, hB⟩
  simp at hv; subst hv; simp [cntP]

theorem size_spec (B : Nat) (S : List Nat) (st : cp.BinaryTrie (B : Int)) (pre : Nat → Nat × Nat)
    (hI : TInv B S st pre) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.BinaryTrie.size_ st
    ⦃⇓ r c => ⌜r = (S.length : Int) ∧ c = t0 + 1⌝⦄ := by
  mvcgen [cp.BinaryTrie.size_]
  rename_i s0 h0 cn0
  simp only [cn0, get, Int.toNat_zero]
  rw [hI.cnt 0 hI.shape.pos, hI.shape.root]
  unfold cntP; rw [List.countP_eq_length.mpr (fun y hy => by simp [pfx_zero (hI.bound y hy)])]
  exact ⟨rfl, by omega⟩

end Proofs.Cpp.BinaryTrie
