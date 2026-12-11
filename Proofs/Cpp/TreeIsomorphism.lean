import Proofs.Cpp.Gen.TreeIsomorphism
import Proofs.Math.TreeIsoMath
import Proofs.Cpp.OfflineDynamicConnectivity
import Proofs.Cpp.MinimumArborescence
import Proofs.Cpp.SortUtil

/-! # `tree_isomorphism` (library/tree/tree_isomorphism.hpp)

`tree_isomorphism_spec`: the numbers of two vertices are equal exactly when their subtrees are isomorphic (`Iso`,
`Proofs/Math/TreeIsoMath.lean`), in `O(n log n)` steps. `Trie` and `Path` describe `SequenceNumbers`, `Core` and `St` the
state of the main loop. -/

open Std.Do Proofs.Cpp Proofs.Cpp.Gen Proofs.Math.TreeIso
open Proofs.Cpp.MinimumArborescence (rget rset rrep size_nat)
open Proofs.Cpp.EulerianTrail (range_at)
open Proofs.Cpp.OfflineDynamicConnectivity (found_iff put_spec push_get)

namespace Proofs.Cpp.TreeIsomorphism

/-! ## The trie -/

structure Trie (K : Int) (st : cp.SequenceNumbers) : Prop where
  nn : st.n_ = K
  sorted : st.next_.Pairwise (fun p q => p.1 < q.1)
  vals : ∀ p ∈ st.next_, 1 ≤ p.2 ∧ p.2 ≤ (st.next_.length : Int)
  inj : ∀ p ∈ st.next_, ∀ q ∈ st.next_, p.2 = q.2 → p = q

/-- The sequence `l` has the number `s`. -/
inductive Path (K : Int) (m : List (Int × Int)) : List Int → Int → Prop
  | nil : Path K m [] 0
  | snoc (l : List Int) (s x s' : Int) : Path K m l s → 0 ≤ x → x < K → (s * K + x, s') ∈ m → Path K m (l ++ [x]) s'

variable {K : Int} {st : cp.SequenceNumbers}

theorem Path.mono {m m' : List (Int × Int)} {l : List Int} {s : Int} (h : Path K m l s) (hm : ∀ p ∈ m, p ∈ m') :
    Path K m' l s := by
  induction h with
  | nil => exact .nil
  | snoc l s x s' _ h1 h2 h3 ih => exact .snoc l s x s' ih h1 h2 (hm _ h3)

theorem key_eq {a b x y : Int} (hx : 0 ≤ x) (hx' : x < K) (hy : 0 ≤ y) (hy' : y < K) (h : a * K + x = b * K + y) :
    a = b ∧ x = y := by
  have h1 : (a * K + x) % K = x := by rw [Int.add_comm, Int.add_mul_emod_self_right]; exact Int.emod_eq_of_lt hx hx'
  have h2 : (b * K + y) % K = y := by rw [Int.add_comm, Int.add_mul_emod_self_right]; exact Int.emod_eq_of_lt hy hy'
  have hxy : x = y := by rw [← h1, h, h2]
  refine ⟨?_, hxy⟩
  subst hxy
  exact Int.eq_of_mul_eq_mul_right (by omega : K ≠ 0) (by omega)

theorem Path.inj (hT : Trie K st) {l l' : List Int} {s : Int} (h : Path K st.next_ l s) (h' : Path K st.next_ l' s) :
    l = l' := by
  induction h generalizing l' with
  | nil =>
    cases h' with
    | nil => rfl
    | snoc l s x s' _ _ _ h => have := (hT.vals _ h).1; simp at this
  | snoc l s x s' _ h1 h2 h3 ih =>
    cases h' with
    | nil => have := (hT.vals _ h3).1; simp at this
    | snoc l2 s2 x2 _ p2 g1 g2 g3 =>
      have e := congrArg Prod.fst (hT.inj _ h3 _ g3 rfl)
      obtain ⟨e1, e2⟩ := key_eq h1 h2 g1 g2 e
      subst e1; subst e2
      rw [ih p2]

theorem Path.last {m : List (Int × Int)} {L : List Int} {s' : Int} (h : Path K m L s') :
    (L = [] ∧ s' = 0) ∨ ∃ l s x, L = l ++ [x] ∧ Path K m l s ∧ (s * K + x, s') ∈ m := by
  cases h with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | snoc l s x _ h _ _ hm => exact Or.inr ⟨l, s, x, rfl, h, hm⟩

theorem Trie.fn (hT : Trie K st) {k a b : Int} (ha : (k, a) ∈ st.next_) (hb : (k, b) ∈ st.next_) : a = b := by
  obtain ⟨i, hi, ei⟩ := List.getElem_of_mem ha
  obtain ⟨j, hj, ej⟩ := List.getElem_of_mem hb
  have hp := List.pairwise_iff_getElem.mp hT.sorted
  rcases Nat.lt_trichotomy i j with c | c | c
  · have := hp i j hi hj c; rw [ei, ej] at this; exact absurd this (lt_irrefl _)
  · subst c; rw [ei] at ej; exact congrArg Prod.snd ej
  · have := hp j i hj hi c; rw [ei, ej] at this; exact absurd this (lt_irrefl _)

theorem Path.det (hT : Trie K st) {l : List Int} {s s' : Int} (h : Path K st.next_ l s) (h' : Path K st.next_ l s') :
    s = s' := by
  induction h generalizing s' with
  | nil =>
    rcases h'.last with ⟨_, e⟩ | ⟨l, s, x, e, _⟩
    · exact e.symm
    · simp at e
  | snoc l s x s1 _ h1 h2 h3 ih =>
    rcases h'.last with ⟨e, _⟩ | ⟨l2, s2, x2, e, p2, g⟩
    · simp at e
    · obtain ⟨e1, e2⟩ := List.append_inj' e rfl
      subst e1
      have e2 : x = x2 := by simpa using e2
      subst e2
      rw [← ih p2] at g
      exact hT.fn h3 g

theorem signed {k : Nat} (h : k < 2 ^ 31) : Cpp.toSigned 32 (UInt64.ofNat k).toNat = (k : Int) := by
  have : (UInt64.ofNat k).toNat = k := UInt64.toNat_ofNat_of_lt' (by show k < 2 ^ 64; omega)
  rw [this]
  simp only [Cpp.toSigned]
  omega

theorem append_spec (hT : Trie K st) (hl : st.next_.length + 1 < 2 ^ 31) (s x : Int) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.SequenceNumbers.append st s x
    ⦃⇓ r c => ⌜Trie K r.2 ∧ (∀ p ∈ st.next_, p ∈ r.2.next_) ∧ (s * K + x, r.1) ∈ r.2.next_ ∧
      r.2.next_.length ≤ st.next_.length + 1 ∧ c ≤ t0 + 3 + 2 * Nat.log2 (st.next_.length + 1)⌝⦄ := by
  have hsg := signed (k := st.next_.length) (by omega)
  have hK := hT.nn
  subst hK
  mvcgen [cp.SequenceNumbers.append, omapLower, omapSet]
  case vc1.isTrue =>
    rename_i s0 h0 n_ nx key r0 r1 jp hc r2
    have hm := (found_iff hT.sorted rfl).1 hc
    exact ⟨hT, fun p hp => hp, hm, by show nx.length ≤ nx.length + 1; omega, by
      show s0 + 1 + (1 + Nat.log2 (st.next_.length + 1)) ≤ _; omega⟩
  case vc2.isFalse =>
    rename_i s0 h0 n_ nx key r0 r1 jp hc
    have hk := (found_iff hT.sorted rfl).2 hc
    have hr : r1 = (st.next_.length : Int) + 1 := by show toSigned 32 _ + 1 = _; rw [hsg]
    obtain ⟨p1, p2, p3⟩ := put_spec (v := r1) hT.sorted hk
    refine ⟨⟨rfl, p1, fun p hp => ?_, fun p hp q hq e => ?_⟩, fun p hp => (p2 p).mpr (Or.inr hp), (p2 _).mpr (Or.inl rfl),
      le_of_eq p3, ?_⟩
    · show 1 ≤ p.2 ∧ p.2 ≤ ((omapPut _ _ _ _).length : Int)
      rw [p3]
      rcases (p2 p).mp hp with rfl | hp
      · show 1 ≤ r1 ∧ r1 ≤ _; omega
      · have := hT.vals p hp; omega
    · rcases (p2 p).mp hp with rfl | hp <;> rcases (p2 q).mp hq with rfl | hq
      · rfl
      · have := (hT.vals q hq).2
        have e : r1 = q.2 := e
        omega
      · have := (hT.vals p hp).2
        have e : p.2 = r1 := e
        omega
      · exact hT.inj p hp q hq e
    · show s0 + 1 + (1 + Nat.log2 (st.next_.length + 1)) + (1 + Nat.log2 (st.next_.length + 1)) ≤ _
      omega

theorem number_spec (hT : Trie K st) (seq : Array Int) (hx : ∀ x ∈ seq.toList, 0 ≤ x ∧ x < K)
    (hl : st.next_.length + seq.size + 1 < 2 ^ 31) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.SequenceNumbers.number st seq
    ⦃⇓ r c => ⌜Trie K r.2 ∧ (∀ p ∈ st.next_, p ∈ r.2.next_) ∧ Path K r.2.next_ seq.toList r.1 ∧
      r.2.next_.length ≤ st.next_.length + seq.size ∧
      c ≤ t0 + 1 + seq.size * (4 + 2 * Nat.log2 (st.next_.length + seq.size + 1))⌝⦄ := by
  have hA := fun (a : cp.SequenceNumbers) (s x : Int) (h : Trie K a) (h1 : a.next_.length + 1 < 2 ^ 31) => append_spec h h1 s x
  have hL : ∀ k, k + 1 ≤ st.next_.length + seq.size + 1 → Nat.log2 (k + 1) ≤ Nat.log2 (st.next_.length + seq.size + 1) :=
    fun k h => Proofs.Cpp.FenwickTree.log2_mono1 _ _ h
  have hpos : ∀ {pref suff : List Int} {cur : Int}, seq.toList = pref ++ cur :: suff → pref.length < seq.size ∧ 0 ≤ cur ∧ cur < K :=
    fun {pref suff cur} h => ⟨by rw [← Array.length_toList, h]; simp, hx cur (by rw [h]; simp)⟩
  mvcgen [cp.SequenceNumbers.number, hA]
  case inv1 =>
    exact ⇓⟨xs, n_, nx, s⟩ c => ⌜Trie K ⟨n_, nx⟩ ∧ (∀ p ∈ st.next_, p ∈ nx) ∧ Path K nx xs.prefix s ∧
      nx.length ≤ st.next_.length + xs.prefix.length ∧
      c ≤ t0 + 1 + xs.prefix.length * (4 + 2 * Nat.log2 (st.next_.length + seq.size + 1))⌝
  case vc1.h =>
    rename_i s0 h0 n0 nx0 pref cur suff hr b n_ bs nx s s1 hI
    exact hI.1
  case vc2.h1 =>
    rename_i s0 h0 n0 nx0 pref cur suff hr b n_ bs nx s s1 hI
    have := (hpos hr).1
    have h4 : nx.length ≤ st.next_.length + pref.length := hI.2.2.2.1
    omega
  case vc3.step.post.success =>
    rename_i s0 h0 n0 nx0 pref cur suff hr b n_ bs nx s s1 hI r n2 nx2 s' s2 hq
    obtain ⟨h1, h2, h3, h4, h5⟩ := hI
    obtain ⟨q1, q2, q3, q4, q5⟩ := hq
    obtain ⟨a1, a2, a3⟩ := hpos hr
    have h4 : nx.length ≤ st.next_.length + pref.length := h4
    have q4 : nx2.length ≤ nx.length + 1 := q4
    have q5 : s2 ≤ s1 + 1 + 3 + 2 * Nat.log2 (nx.length + 1) := q5
    have hl := hL nx.length (by omega)
    have h5 : s1 ≤ t0 + 1 + pref.length * (4 + 2 * Nat.log2 (st.next_.length + seq.size + 1)) := h5
    refine ⟨q1, fun p hp => q2 p (h2 p hp), ?_, ?_, ?_⟩
    · exact .snoc pref s cur s' (Path.mono h3 q2) a2 a3 q3
    · simp only [List.length_append, List.length_singleton]
      show nx2.length ≤ _
      omega
    · simp only [List.length_append, List.length_singleton]
      rw [Nat.add_mul, Nat.one_mul]; omega
  case vc4.pre =>
    rename_i s0 h0 n0 nx0
    exact ⟨hT, fun p hp => hp, .nil, by show st.next_.length ≤ _; simp, by simp; omega⟩
  case vc5.post.success =>
    rename_i s0 h0 n0 nx0 r n_ bs nx s s1 hI
    obtain ⟨h1, h2, h3, h4, h5⟩ := hI
    exact ⟨h1, h2, h3, h4, h5⟩
  all_goals exact ExceptConds.entails_false

theorem init_spec (k : Int) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.SequenceNumbers.init k
    ⦃⇓ r c => ⌜Trie k r ∧ r.next_.length = 0 ∧ c = t0 + 1⌝⦄ := by
  mvcgen [cp.SequenceNumbers.init]
  rename_i s0 h0 nx
  exact ⟨⟨rfl, List.Pairwise.nil, fun p hp => absurd hp (by show p ∉ ([] : List (Int × Int)); simp),
    fun p hp => absurd hp (by show p ∉ ([] : List (Int × Int)); simp)⟩, rfl, by omega⟩

variable {parent : Array Int} {n : Nat}

def par (parent : Array Int) (u : Nat) : Int := parent[u]!

/-! ## The numbered vertices -/

def nm (num : Array Int) (u : Nat) : Int := num[u]!

/-- The vertices of `T` have their numbers. -/
structure Core (parent : Array Int) (n : Nat) (T : Finset Nat) (rest : Array Int) (below : Array (Array Int))
    (num : Array Int) (m : List (Int × Int)) : Prop where
  rs : rest.size = n
  re : ∀ v < n, rest[v]! = ((kids n (par parent) v \ T).card : Int)
  bs : below.size = n
  be : ∀ v < n, v ∉ T → ((below[v]!.toList : List Int) : Multiset Int) = (kids n (par parent) v ∩ T).val.map (nm num)
  ns : num.size = n
  nb : ∀ v < n, 0 ≤ num[v]! ∧ num[v]! ≤ n
  nu : ∀ v < n, v ∈ T → kids n (par parent) v ⊆ T ∧ ∃ w : List Int, w.Pairwise (· ≤ ·) ∧
    ((w : List Int) : Multiset Int) = (kids n (par parent) v).val.map (nm num) ∧ Path ((n + 1 : Nat) : Int) m w num[v]!

theorem kids_insert_sdiff {T : Finset Nat} {v u : Nat} (hv : v < n) (hvT : v ∉ T) :
    ((kids n (par parent) u \ insert v T).card : Int) =
      (kids n (par parent) u \ T).card - if par parent v = (u : Int) then 1 else 0 := by
  have h1 : kids n (par parent) u \ insert v T = (kids n (par parent) u \ T).erase v := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
  rw [h1]
  split
  · rename_i c
    have hm : v ∈ kids n (par parent) u \ T := Finset.mem_sdiff.mpr ⟨mem_kids.mpr ⟨hv, c⟩, hvT⟩
    have := Finset.card_erase_add_one hm
    omega
  · rename_i c
    rw [Finset.erase_eq_of_notMem fun hm => c (mem_kids.mp (Finset.mem_sdiff.mp hm).1).2]
    omega

theorem kids_insert_inter {T : Finset Nat} {v u : Nat} (hv : v < n) (hvT : v ∉ T) {N N' : Nat → Int}
    (hN : ∀ x ∈ T, N' x = N x) :
    (kids n (par parent) u ∩ insert v T).val.map N' = (if par parent v = (u : Int) then (fun m => N' v ::ₘ m) else id)
      ((kids n (par parent) u ∩ T).val.map N) := by
  have hmap : (kids n (par parent) u ∩ T).val.map N = (kids n (par parent) u ∩ T).val.map N' :=
    Multiset.map_congr rfl fun x hx => (hN x (Finset.mem_inter.mp (Finset.mem_val.mp hx)).2).symm
  rw [hmap]
  split
  · rename_i c
    have h1 : kids n (par parent) u ∩ insert v T = insert v (kids n (par parent) u ∩ T) := by
      ext x; simp only [Finset.mem_inter, Finset.mem_insert]
      constructor
      · rintro ⟨a, rfl | b⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨a, b⟩
      · rintro (rfl | ⟨a, b⟩)
        · exact ⟨mem_kids.mpr ⟨hv, c⟩, Or.inl rfl⟩
        · exact ⟨a, Or.inr b⟩
    rw [h1, Finset.insert_val_of_notMem (fun h => hvT (Finset.mem_inter.mp h).2), Multiset.map_cons]
  · rename_i c
    have h1 : kids n (par parent) u ∩ insert v T = kids n (par parent) u ∩ T := by
      ext x; simp only [Finset.mem_inter, Finset.mem_insert]
      constructor
      · rintro ⟨a, rfl | b⟩
        · exact absurd (mem_kids.mp a).2 c
        · exact ⟨a, b⟩
      · rintro ⟨a, b⟩; exact ⟨a, Or.inr b⟩
    rw [h1]; rfl

/-- The numbering of a vertex whose children have numbers. `rest'` and `below'` differ only at the parent. -/
theorem core_step {T : Finset Nat} {rest rest' num : Array Int} {below below' : Array (Array Int)} {m m' : List (Int × Int)}
    {v : Nat} {w : List Int} {s : Int}
    (hC : Core parent n T rest below num m) (hv : v < n) (hvT : v ∉ T) (h0 : rest[v]! = 0)
    (hw : w.Pairwise (· ≤ ·)) (hwp : w.Perm below[v]!.toList) (hP : Path ((n + 1 : Nat) : Int) m' w s)
    (hm : ∀ p ∈ m, p ∈ m') (hs0 : 0 ≤ s) (hsn : s ≤ n)
    (hrs : rest'.size = n) (hbs : below'.size = n)
    (hre : ∀ u < n, rest'[u]! = rest[u]! - if par parent v = (u : Int) then 1 else 0)
    (hbe : ∀ u < n, ((below'[u]!.toList : List Int) : Multiset Int) =
      (if par parent v = (u : Int) then (fun x => s ::ₘ x) else id) ((below[u]!.toList : List Int) : Multiset Int)) :
    Core parent n (insert v T) rest' below' (set num (v : Int) s) m' := by
  have hnum : ∀ u, (set num (v : Int) s)[u]! = if u = v then s else num[u]! := fun u => rset (by rw [hC.ns]; exact hv) u
  have hN : ∀ x ∈ T, nm (set num (v : Int) s) x = nm num x := fun x hx => by
    unfold nm; rw [hnum, ite_eq_right (fun e : x = v => hvT (e ▸ hx))]
  have hNv : nm (set num (v : Int) s) v = s := by unfold nm; rw [hnum, ite_eq_left rfl]
  have hk : kids n (par parent) v ⊆ T := by
    have := hC.re v hv
    rw [h0] at this
    have : (kids n (par parent) v \ T).card = 0 := by omega
    rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at this
    exact this
  have hmap : ∀ u, kids n (par parent) u ⊆ T → (kids n (par parent) u).val.map (nm (set num (v : Int) s)) =
      (kids n (par parent) u).val.map (nm num) := fun u hu => Multiset.map_congr rfl fun x hx => hN x (hu hx)
  refine ⟨hrs, fun u hu => ?_, hbs, fun u hu huT => ?_, by simp [hC.ns], fun u hu => ?_, fun u hu huT => ?_⟩
  · rw [hre u hu, hC.re u hu, kids_insert_sdiff hv hvT]
  · rw [hbe u hu, kids_insert_inter hv hvT hN, hNv, hC.be u hu (fun c => huT (Finset.mem_insert_of_mem c))]
  · rw [hnum]
    split
    · exact ⟨hs0, hsn⟩
    · exact hC.nb u hu
  · by_cases e : u = v
    · subst e
      refine ⟨hk.trans (Finset.subset_insert _ _), w, hw, ?_, by rw [hnum, ite_eq_left rfl]; exact hP⟩
      rw [hmap u hk, Multiset.coe_eq_coe.mpr hwp, hC.be u hu hvT, Finset.inter_eq_left.mpr hk]
    · obtain ⟨g1, w', g2, g3, g4⟩ := hC.nu u hu ((Finset.mem_insert.mp huT).resolve_left e)
      refine ⟨g1.trans (Finset.subset_insert _ _), w', g2, by rw [hmap u g1]; exact g3, ?_⟩
      rw [hnum, ite_eq_right e]; exact g4.mono hm

/-- When all the vertices have numbers. -/
theorem core_end {T : Finset Nat} {rest num : Array Int} {below : Array (Array Int)} {st : cp.SequenceNumbers}
    (hC : Core parent n T rest below num st.next_) (hT : Trie ((n + 1 : Nat) : Int) st) (hall : ∀ v < n, v ∈ T) :
    ∀ u < n, ∀ v < n, (nm num u = nm num v ↔ (kids n (par parent) u).val.map (nm num) = (kids n (par parent) v).val.map (nm num)) := by
  intro u hu v hv
  obtain ⟨-, w, a1, a2, a3⟩ := hC.nu u hu (hall u hu)
  obtain ⟨-, x, b1, b2, b3⟩ := hC.nu v hv (hall v hv)
  rw [← a2, ← b2]
  constructor
  · intro e
    have e : num[u]! = num[v]! := e
    rw [e] at a3
    rw [a3.inj hT b3]
  · intro e
    have e := (Multiset.coe_eq_coe.mp e).eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2) a1 b1
    subst e
    exact a3.det hT b3

/-! ## The order -/

/-- The first `k` vertices of the order. -/
def fst (order : List Int) (k : Nat) : Finset Nat := ((order.take k).map Int.toNat).toFinset

theorem mem_fst {l : List Int} {k v : Nat} (hl : ∀ x ∈ l, 0 ≤ x ∧ x < (n : Int)) : v ∈ fst l k ↔ (v : Int) ∈ l.take k := by
  unfold fst
  rw [List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have := hl x (List.mem_of_mem_take hx)
    rwa [Int.toNat_of_nonneg this.1]
  · intro h; exact ⟨_, h, rfl⟩

theorem fst_succ {l : List Int} {k v : Nat} (hk : k < l.length) (hv : l[k] = (v : Int)) : fst l (k + 1) = insert v (fst l k) := by
  unfold fst
  rw [← List.take_append_getElem hk, hv, List.map_append, List.toFinset_append]
  ext x; simp

theorem fst_notMem {l : List Int} {k v : Nat} (hn : l.Nodup) (hl : ∀ x ∈ l, 0 ≤ x ∧ x < (n : Int)) (hk : k < l.length)
    (hv : l[k] = (v : Int)) : v ∉ fst l k := by
  rw [mem_fst hl, ← hv]
  intro h
  have h2 : (l.take k ++ [l[k]]).Nodup := by rw [List.take_append_getElem hk]; exact hn.sublist (List.take_sublist _ _)
  rw [List.nodup_append] at h2
  exact h2.2.2 _ h _ (by simp) rfl

theorem fst_push {l : List Int} {k : Nat} (hk : k ≤ l.length) (x : Int) : fst (l ++ [x]) k = fst l k := by
  unfold fst; rw [List.take_append_of_le_length hk]

theorem length_le {l : List Int} (hn : l.Nodup) (hl : ∀ x ∈ l, 0 ≤ x ∧ x < (n : Int)) : l.length ≤ n := by
  have h : (l.map Int.toNat).Nodup := hn.map_on (fun x hx y hy e => by have := hl x hx; have := hl y hy; omega)
  rw [← List.length_map (f := Int.toNat), ← List.toFinset_card_of_nodup h]
  refine (Finset.card_le_card (t := Finset.range n) fun x hx => ?_).trans (by simp)
  rw [List.mem_toFinset, List.mem_map] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  have := hl y hy
  rw [Finset.mem_range]; omega

/-- The number of the children of the vertices of `T`. -/
def ks (parent : Array Int) (n : Nat) (T : Finset Nat) : Nat := ∑ v ∈ T, (kids n (par parent) v).card

/-- The state of the loop. -/
structure St (parent : Array Int) (n k : Nat) (rest order : Array Int) (st : cp.SequenceNumbers) (below : Array (Array Int))
    (num : Array Int) : Prop where
  kl : k ≤ order.size
  nd : order.toList.Nodup
  rg : ∀ x ∈ order.toList, 0 ≤ x ∧ x < (n : Int)
  od : ∀ v < n, ((v : Int) ∈ order.toList ↔ rest[v]! = 0)
  co : Core parent n (fst order.toList k) rest below num st.next_
  tr : Trie ((n + 1 : Nat) : Int) st
  ln : st.next_.length ≤ ks parent n (fst order.toList k)

variable {k : Nat} {rest order num : Array Int} {below : Array (Array Int)}

theorem ks_le (T : Finset Nat) : ks parent n T ≤ n := sum_kids T

/-- The vertex of the step. -/
theorem St.vert (h : St parent n k rest order st below num) (hk : k < order.size) :
    ∃ v : Nat, get order (k : Int) = (v : Int) ∧ v < n ∧ v ∉ fst order.toList k ∧ rest[v]! = 0 ∧
      fst order.toList (k + 1) = insert v (fst order.toList k) ∧ below[v]!.size = (kids n (par parent) v).card ∧
      (∀ x ∈ below[v]!.toList, 0 ≤ x ∧ x < ((n + 1 : Nat) : Int)) ∧
      ks parent n (insert v (fst order.toList k)) = ks parent n (fst order.toList k) + (kids n (par parent) v).card := by
  have hk' : k < order.toList.length := by simpa using hk
  have hr := h.rg order.toList[k] (List.getElem_mem hk')
  obtain ⟨v, hv⟩ := Int.eq_ofNat_of_zero_le hr.1
  have hvn : v < n := by omega
  have hvT := fst_notMem h.nd h.rg hk' hv
  have h0 : rest[v]! = 0 := (h.od v hvn).mp (by rw [← hv]; exact List.getElem_mem hk')
  have hsub : kids n (par parent) v ⊆ fst order.toList k := by
    have := h.co.re v hvn
    rw [h0] at this
    have : (kids n (par parent) v \ fst order.toList k).card = 0 := by omega
    rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at this
    exact this
  have hb := h.co.be v hvn hvT
  rw [Finset.inter_eq_left.mpr hsub] at hb
  refine ⟨v, ?_, hvn, hvT, h0, fst_succ hk' hv, ?_, fun x hx => ?_, ?_⟩
  · rw [rget, getElem!_pos order k hk, ← hv]; simp
  · have := congrArg Multiset.card hb
    simpa using this
  · have hx : x ∈ ((below[v]!.toList : List Int) : Multiset Int) := hx
    rw [hb, Multiset.mem_map] at hx
    obtain ⟨u, hu, rfl⟩ := hx
    have := h.co.nb u (mem_kids.mp hu).1
    unfold nm
    push_cast; omega
  · unfold ks
    rw [Finset.sum_insert hvT, Nat.add_comm]

/-- The step of the loop. -/
theorem St.step (hS : St parent n k rest order st below num) (hk : k < order.size)
    {v : Nat} (hv : get order (k : Int) = (v : Int)) {st' : cp.SequenceNumbers} {s : Int} {w : Array Int}
    (hw : w = Cpp.sort below[v]!) (hT : Trie ((n + 1 : Nat) : Int) st') (hm : ∀ p ∈ st.next_, p ∈ st'.next_)
    (hP : Path ((n + 1 : Nat) : Int) st'.next_ w.toList s) (hlen : st'.next_.length ≤ st.next_.length + w.size)
    {rest' order' : Array Int} {below' : Array (Array Int)}
    (hcase : (get parent (v : Int) < 0 ∧ rest' = rest ∧ below' = below ∧ order' = order) ∨
      ∃ p : Nat, get parent (v : Int) = (p : Int) ∧ p < n ∧ rest' = set rest (p : Int) (get rest (p : Int) - 1) ∧
        below' = set below (p : Int) ((get below (p : Int)).push s) ∧
        ((get rest' (p : Int) = 0 ∧ order' = order.push (p : Int)) ∨ (get rest' (p : Int) ≠ 0 ∧ order' = order))) :
    St parent n (k + 1) rest' order' st' below' (set num (v : Int) s) := by
  obtain ⟨v', e, hvn, hvT, h0, hf, hsz, hrg, hks⟩ := hS.vert hk
  have : v' = v := by omega
  subst this
  have hws : w.size = (kids n (par parent) v').card := by
    rw [hw, ← hsz, ← Array.length_toList, (Proofs.Cpp.SortUtil.sort_perm _).length_eq, Array.length_toList]
  have hlen2 : st'.next_.length ≤ ks parent n (insert v' (fst order.toList k)) := by
    rw [hks]; have := hS.ln; omega
  have hsb : 0 ≤ s ∧ s ≤ n := by
    rcases hP.last with ⟨_, rfl⟩ | ⟨_, _, _, _, _, hmem⟩
    · omega
    · have h1 := hT.vals _ hmem
      have := ks_le (parent := parent) (n := n) (insert v' (fst order.toList k))
      dsimp only at h1
      omega
  have hpv : par parent v' = get parent (v' : Int) := by unfold par; rw [rget]
  have hk' : k ≤ order.toList.length := by simpa using hS.kl
  have step := fun (rest' : Array Int) (below' : Array (Array Int)) => core_step (rest' := rest') (below' := below') (w := w.toList) (s := s) hS.co hvn hvT h0
    (by rw [hw]; exact Proofs.Cpp.SortUtil.sort_sorted _) (by rw [hw]; exact Proofs.Cpp.SortUtil.sort_perm _) hP hm hsb.1 hsb.2
  rcases hcase with ⟨c, rfl, rfl, rfl⟩ | ⟨p, c, hp, e1, e2, c2⟩
  · have hno : ∀ u : Nat, ¬ par parent v' = (u : Int) := fun u e => by omega
    refine ⟨by omega, hS.nd, hS.rg, hS.od, ?_, hT, by rw [hf]; exact hlen2⟩
    rw [hf]
    exact step _ _ hS.co.rs hS.co.bs (fun u _ => by rw [ite_eq_right (hno u)]; omega) (fun u _ => by rw [ite_eq_right (hno u)]; rfl)
  · have hpar : ∀ u : Nat, par parent v' = (u : Int) ↔ u = p := fun u => by rw [hpv, c]; omega
    have hr' : ∀ u : Nat, rest'[u]! = rest[u]! - if par parent v' = (u : Int) then 1 else 0 := fun u => by
      rw [e1, rset (by rw [hS.co.rs]; exact hp), rget]
      by_cases d : u = p
      · rw [ite_eq_left d, ite_eq_left ((hpar u).mpr d), d]
      · rw [ite_eq_right d, ite_eq_right (fun h => d ((hpar u).mp h))]; omega
    have hcore : Core parent n (fst order.toList (k + 1)) rest' below' (set num (v' : Int) s) st'.next_ := by
      rw [hf]
      refine step _ _ (by rw [e1]; simp [hS.co.rs]) (by rw [e2]; simp [hS.co.bs]) (fun u _ => hr' u) fun u hu => ?_
      rw [e2, push_get (by rw [hS.co.bs]; exact hp)]
      by_cases d : u = p
      · rw [ite_eq_left d, ite_eq_left ((hpar u).mpr d), d, Array.toList_push]
        exact (Multiset.coe_eq_coe.mpr (List.perm_append_singleton _ _)).trans (Multiset.cons_coe _ _).symm
      · rw [ite_eq_right d, ite_eq_right (fun h => d ((hpar u).mp h))]; rfl
    have hmem : v' ∈ kids n (par parent) p := mem_kids.mpr ⟨hvn, (hpar p).mpr rfl⟩
    have hrp : rest[p]! ≠ 0 := fun e => by
      have h1 := hS.co.re p hp
      rw [e] at h1
      have h2 : (kids n (par parent) p \ fst order.toList k).card = 0 := by omega
      rw [Finset.card_eq_zero] at h2
      have : v' ∈ kids n (par parent) p \ fst order.toList k := Finset.mem_sdiff.mpr ⟨hmem, hvT⟩
      rw [h2] at this; simp at this
    have hpo : (p : Int) ∉ order.toList := fun h => hrp ((hS.od p hp).mp h)
    have hother : ∀ u, u ≠ p → rest'[u]! = rest[u]! := fun u d => by
      rw [hr', ite_eq_right (fun h => d ((hpar u).mp h))]; omega
    rcases c2 with ⟨c2, rfl⟩ | ⟨c2, rfl⟩ <;> rw [rget] at c2
    · refine ⟨by rw [Array.size_push]; omega, ?_, fun x hx => ?_, fun u hu => ?_, ?_, hT, ?_⟩
      · rw [Array.toList_push, List.nodup_append]
        exact ⟨hS.nd, by simp, fun a ha b hb e => by
          rw [List.mem_singleton] at hb; subst hb; subst e; exact hpo ha⟩
      · rw [Array.toList_push, List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hS.rg x hx
        · omega
      · rw [Array.toList_push, List.mem_append, List.mem_singleton]
        by_cases d : u = p
        · subst d; simp [c2]
        · rw [hother u d, hS.od u hu]
          constructor
          · rintro (a | a)
            · exact a
            · exact absurd (by omega) d
          · exact Or.inl
      · rw [Array.toList_push, fst_push (by simp; omega)]; exact hcore
      · rw [Array.toList_push, fst_push (by simp; omega), hf]; exact hlen2
    · refine ⟨by omega, hS.nd, hS.rg, fun u hu => ?_, hcore, hT, by rw [hf]; exact hlen2⟩
      by_cases d : u = p
      · subst d; simp [c2, hpo]
      · rw [hother u d, hS.od u hu]

/-- At the end all the vertices are numbered. -/
theorem St.all {h : Nat → Nat} (hh : Height n (par parent) h) (hS : St parent n order.size rest order st below num) :
    ∀ v < n, v ∈ fst order.toList order.size := by
  have hfull : ∀ v, v ∈ fst order.toList order.size ↔ (v : Int) ∈ order.toList := fun v => by
    rw [mem_fst hS.rg, ← Array.length_toList, List.take_length]
  intro v hv
  induction hd : h v using Nat.strong_induction_on generalizing v with
  | _ d ih =>
    rw [hfull, hS.od v hv, hS.co.re v hv]
    have : kids n (par parent) v \ fst order.toList order.size = ∅ := by
      rw [Finset.sdiff_eq_empty_iff_subset]
      intro c hc
      obtain ⟨h1, h2⟩ := mem_kids.mp hc
      exact ih (h c) (hd ▸ hh c v h1 h2) c h1 rfl
    rw [this]; rfl

/-! ## The main function -/

theorem kids_succ (k v : Nat) : ((kids (k + 1) (par parent) v).card : Int) =
    (kids k (par parent) v).card + if par parent k = (v : Int) then 1 else 0 := by
  unfold kids
  rw [Finset.range_add_one, Finset.filter_insert]
  split
  · rw [Finset.card_insert_of_notMem (by simp)]; push_cast; rfl
  · simp

/-- The state of the loop, with the cost. -/
def LI (parent : Array Int) (n C : Nat) (rest order : Array Int) (st : cp.SequenceNumbers) (below : Array (Array Int))
    (num : Array Int) (i : Int) (c : Nat) : Prop :=
  ∃ k : Nat, i = (k : Int) ∧ St parent n k rest order st below num ∧
    c ≤ C + 4 * k + ks parent n (fst order.toList k) * (6 + 3 * Nat.log2 (n + 1))

theorem li_vert {C c : Nat} {i : Int} (h : LI parent n C rest order st below num i c) (hi : i < size order)
    (hn : n + 1 < 2 ^ 31) :
    Trie ((n + 1 : Nat) : Int) st ∧ (∀ x ∈ (Cpp.sort (get below (get order i))).toList, 0 ≤ x ∧ x < ((n + 1 : Nat) : Int)) ∧
      st.next_.length + (Cpp.sort (get below (get order i))).size + 1 < 2 ^ 31 := by
  obtain ⟨k, rfl, hS, hc⟩ := h
  have hk : k < order.size := by unfold size at hi; omega
  obtain ⟨v, e, hv, -, -, -, hsz, hrg, hks⟩ := hS.vert hk
  have hg : get below (get order (k : Int)) = below[v]! := by rw [e, get_eq, Int.toNat_natCast]
  rw [hg]
  refine ⟨hS.tr, fun x hx => hrg x ((Proofs.Cpp.SortUtil.sort_perm _).mem_iff.mp hx), ?_⟩
  have h1 : (Cpp.sort below[v]!).size = (kids n (par parent) v).card := by
    rw [← hsz, ← Array.length_toList, (Proofs.Cpp.SortUtil.sort_perm _).length_eq, Array.length_toList]
  have := ks_le (parent := parent) (n := n) (insert v (fst order.toList k))
  have := hS.ln
  omega

theorem li_step (hp : ∀ u < n, par parent u < n) {C c c' : Nat} {i : Int}
    (hL : LI parent n C rest order st below num i c) (hi : i < size order) {r : Int × cp.SequenceNumbers}
    (hq : Trie ((n + 1 : Nat) : Int) r.2 ∧ (∀ p ∈ st.next_, p ∈ r.2.next_) ∧
      Path ((n + 1 : Nat) : Int) r.2.next_ (Cpp.sort (get below (get order i))).toList r.1 ∧
      r.2.next_.length ≤ st.next_.length + (Cpp.sort (get below (get order i))).size ∧
      c' ≤ c + 1 + (get below (get order i)).size + sortCost (get below (get order i)).size + 1 +
        (Cpp.sort (get below (get order i))).size *
          (4 + 2 * Nat.log2 (st.next_.length + (Cpp.sort (get below (get order i))).size + 1)))
    {rest' order' : Array Int} {below' : Array (Array Int)} {p : Int} (hpe : p = get parent (get order i)) {c2 : Nat}
    (hc2 : c2 ≤ c' + 2)
    (hcase : (p < 0 ∧ rest' = rest ∧ below' = below ∧ order' = order) ∨
      (0 ≤ p ∧ rest' = set rest p (get rest p - 1) ∧
        below' = set below p ((get below p).push (get (set num (get order i) r.1) (get order i))) ∧
        ((get rest' p = 0 ∧ order' = order.push p) ∨ (get rest' p ≠ 0 ∧ order' = order)))) :
    LI parent n C rest' order' r.2 below' (set num (get order i) r.1) (i + 1) c2 ∧
      ((n : Int) - (i + 1)).toNat < ((n : Int) - i).toNat := by
  obtain ⟨k, rfl, hS, hc⟩ := hL
  have hk : k < order.size := by unfold size at hi; omega
  have hkn : order.size ≤ n := by rw [← Array.length_toList]; exact length_le hS.nd hS.rg
  obtain ⟨v, e, hv, hvT, -, hf, hsz, hrg, hks⟩ := hS.vert hk
  have hg : get below (get order (k : Int)) = below[v]! := by rw [e, get_eq, Int.toNat_natCast]
  rw [hg] at hq
  rw [e] at hcase hpe ⊢
  obtain ⟨q1, q2, q3, q4, q5⟩ := hq
  have h1 : (Cpp.sort below[v]!).size = below[v]!.size := by
    rw [← Array.length_toList, (Proofs.Cpp.SortUtil.sort_perm _).length_eq, Array.length_toList]
  have hsn : get (set num (v : Int) r.1) (v : Int) = r.1 := by
    rw [rget, rset (by rw [hS.co.ns]; exact hv), ite_eq_left rfl]
  have hpn := hp v hv
  have hpg : par parent v = p := by rw [hpe, rget]; rfl
  rw [hsn] at hcase
  have hS' := hS.step hk e rfl q1 q2 q3 q4 (rest' := rest') (order' := order') (below' := below') (by
    rw [← hpe]
    rcases hcase with c | ⟨c0, c1, c2, c3⟩
    · exact Or.inl c
    · obtain ⟨p', rfl⟩ := Int.eq_ofNat_of_zero_le c0
      exact Or.inr ⟨p', rfl, by omega, c1, c2, c3⟩)
  refine ⟨⟨k + 1, by push_cast; rfl, hS', ?_⟩, by omega⟩
  have hft : fst order'.toList (k + 1) = insert v (fst order.toList k) := by
    rw [← hf]
    have : order' = order ∨ order' = order.push p := by tauto
    rcases this with rfl | rfl
    · rfl
    · rw [Array.toList_push, fst_push (by simp; omega)]
  rw [hft, hks]
  have hln := hS.ln
  have hle := ks_le (parent := parent) (n := n) (insert v (fst order.toList k))
  rw [h1, hsz] at q5
  rw [hks] at hle
  generalize (kids n (par parent) v).card = z at *
  have l1 : Nat.log2 (st.next_.length + z + 1) ≤ Nat.log2 (n + 1) := Proofs.Cpp.FenwickTree.log2_mono1 _ _ (by omega)
  have l2 : sortCost z ≤ z * (Nat.log2 (n + 1) + 1) := by
    unfold sortCost
    refine Nat.mul_le_mul_left _ (Nat.add_le_add_right ?_ 1)
    rcases Nat.eq_zero_or_pos z with rfl | hz
    · simp
    · exact Proofs.Cpp.FenwickTree.log2_mono1 z (n + 1) (by omega)
  have l3 : z * (4 + 2 * Nat.log2 (st.next_.length + z + 1)) ≤ z * (4 + 2 * Nat.log2 (n + 1)) :=
    Nat.mul_le_mul_left _ (by omega)
  generalize Nat.log2 (n + 1) = L at *
  generalize z * (4 + 2 * Nat.log2 (st.next_.length + z + 1)) = y at *
  nlinarith

/-- **Correctness and cost.** The numbers are equal exactly when the subtrees are isomorphic. -/
theorem tree_isomorphism_spec (hs : parent.size = n) (hn : n + 1 < 2 ^ 31) (hp : ∀ u < n, par parent u < n)
    (hf : ∃ h, Height n (par parent) h) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.tree_isomorphism parent
    ⦃⇓ r c => ⌜r.size = n ∧ (∀ u < n, ∀ v < n, (r[u]! = r[v]! ↔ Iso n (par parent) u v)) ∧
      c ≤ t0 + 3 + 17 * n + 3 * n * Nat.log2 (n + 1)⌝⦄ := by
  obtain ⟨h, hh⟩ := hf
  have hz : size parent = (n : Int) := size_nat hs
  have hpo : ∀ {pref suff : List Int} {cur : Int}, range 0 (size parent) = pref ++ cur :: suff →
      cur = (pref.length : Int) ∧ pref.length < n := fun {pref suff cur} e => by
    rw [hz] at e
    have := range_at e
    simpa using this
  have hN := fun (a : cp.SequenceNumbers) (q : Array Int) (h : Trie ((n + 1 : Nat) : Int) a) (hx : ∀ x ∈ q.toList, 0 ≤ x ∧ x < ((n + 1 : Nat) : Int)) hl => number_spec h q hx hl
  mvcgen [cp.tree_isomorphism, hN, init_spec]
  case inv1 =>
    rename_i s0 h0 n0 rest0
    exact ⇓⟨xs, rest⟩ c => ⌜rest.size = n ∧ (∀ v < n, rest[v]! = ((kids xs.prefix.length (par parent) v).card : Int)) ∧
      c ≤ t0 + 1 + n + xs.prefix.length⌝
  case inv2 =>
    rename_i s0 h0 n0 rest0 rest order0 s1 h1
    exact ⇓⟨xs, order⟩ c => ⌜order.toList.Nodup ∧ (∀ x ∈ order.toList, 0 ≤ x ∧ x < (xs.prefix.length : Int)) ∧
      (∀ v < n, ((v : Int) ∈ order.toList ↔ v < xs.prefix.length ∧ rest[v]! = 0)) ∧
      c ≤ t0 + 1 + 2 * n + 2 * xs.prefix.length⌝
  case vc1.step.isTrue =>
    rename_i s0 h0 n0 rest0 pref cur suff hr b s1 hI hc rest'
    obtain ⟨a1, a2, a3⟩ := hI
    have a3 : s1 ≤ t0 + 1 + n + pref.length := a3
    obtain ⟨rfl, hk⟩ := hpo hr
    have hc := of_decide_eq_true hc
    have hpk := hp _ hk
    have he : get parent (pref.length : Int) = par parent pref.length := rget
    rw [he] at hc
    obtain ⟨p, e⟩ := Int.eq_ofNat_of_zero_le hc
    rw [e] at hpk
    refine ⟨by simp [rest', a1], fun v hv => ?_, by simp only [List.length_append, List.length_singleton]; omega⟩
    simp only [List.length_append, List.length_singleton]
    rw [kids_succ, ← a2 v hv]
    show (set b (get parent (pref.length : Int)) (get b (get parent (pref.length : Int)) + 1))[v]! = _
    rw [he, e, rset (by rw [a1]; omega), rget]
    by_cases d : v = p
    · rw [ite_eq_left d, ite_eq_left (by omega), d]
    · rw [ite_eq_right d, ite_eq_right (by omega)]; omega
  case vc2.step.isFalse =>
    rename_i s0 h0 n0 rest0 pref cur suff hr b s1 hI hc
    obtain ⟨a1, a2, a3⟩ := hI
    have a3 : s1 ≤ t0 + 1 + n + pref.length := a3
    obtain ⟨rfl, hk⟩ := hpo hr
    have hc : ¬ get parent (pref.length : Int) ≥ 0 := fun d => hc (decide_eq_true d)
    have he : get parent (pref.length : Int) = par parent pref.length := rget
    rw [he] at hc
    refine ⟨a1, fun v hv => ?_, by simp only [List.length_append, List.length_singleton]; omega⟩
    simp only [List.length_append, List.length_singleton]
    rw [kids_succ, ← a2 v hv, ite_eq_right (by omega)]; omega
  case vc3.pre =>
    rename_i s0 h0 n0 rest0
    have e0 : n0 = (n : Int) := hz
    refine ⟨by simp [rest0, e0, replicate], fun v hv => ?_, by simp; omega⟩
    show (replicate n0 0)[v]! = _
    rw [e0, rrep hv]; simp [kids]
  case vc4.step.isTrue =>
    rename_i s0 h0 n0 rest0 rest order0 s1 h1 pref cur suff hr b s2 hI hc order'
    obtain ⟨a1, a2, a3, a4⟩ := hI
    have a4 : s2 ≤ t0 + 1 + 2 * n + 2 * pref.length := a4
    obtain ⟨rfl, hk⟩ := hpo hr
    have hc := of_decide_eq_true hc
    rw [rget] at hc
    refine ⟨?_, fun x hx => ?_, fun v hv => ?_, by simp only [List.length_append, List.length_singleton]; omega⟩
    · show (b.push _).toList.Nodup
      rw [Array.toList_push, List.nodup_append]
      exact ⟨a1, by simp, fun a ha y hy e => by
        rw [List.mem_singleton] at hy
        have := a2 a ha
        dsimp only at this
        omega⟩
    · have hx : x ∈ (b.push _).toList := hx
      rw [Array.toList_push, List.mem_append, List.mem_singleton] at hx
      simp only [List.length_append, List.length_singleton]
      rcases hx with hx | rfl
      · have := a2 x hx; dsimp only at this; omega
      · omega
    · show (v : Int) ∈ (b.push _).toList ↔ _
      rw [Array.toList_push, List.mem_append, List.mem_singleton, a3 v hv]
      simp only [List.length_append, List.length_singleton]
      constructor
      · rintro (⟨d1, d2⟩ | d)
        · exact ⟨by omega, d2⟩
        · have : v = pref.length := by omega
          subst this; exact ⟨by omega, hc⟩
      · rintro ⟨d1, d2⟩
        by_cases d : v = pref.length
        · exact Or.inr (by omega)
        · exact Or.inl ⟨by omega, d2⟩
  case vc5.step.isFalse =>
    rename_i s0 h0 n0 rest0 rest order0 s1 h1 pref cur suff hr b s2 hI hc
    obtain ⟨a1, a2, a3, a4⟩ := hI
    have a4 : s2 ≤ t0 + 1 + 2 * n + 2 * pref.length := a4
    obtain ⟨rfl, hk⟩ := hpo hr
    have hc : ¬ get rest (pref.length : Int) = 0 := fun d => hc (decide_eq_true d)
    rw [rget] at hc
    refine ⟨a1, fun x hx => ?_, fun v hv => ?_, by simp only [List.length_append, List.length_singleton]; omega⟩
    · have := a2 x hx; dsimp only at this
      simp only [List.length_append, List.length_singleton]; omega
    · rw [a3 v hv]
      simp only [List.length_append, List.length_singleton]
      constructor
      · rintro ⟨d1, d2⟩; exact ⟨by omega, d2⟩
      · rintro ⟨d1, d2⟩
        by_cases d : v = pref.length
        · subst d; exact absurd d2 hc
        · exact ⟨by omega, d2⟩
  case vc6.post.success.pre =>
    rename_i s0 h0 n0 rest0 rest order0 s1 h1
    obtain ⟨a1, a2, a3⟩ := h1
    have e0 : n0.toNat = n := by show (size parent).toNat = n; rw [hz]; simp
    simp only [range_length, Int.sub_zero, e0] at a3
    exact ⟨by simp [order0], by simp [order0], by simp [order0], by simp; omega⟩
  case vc7.inv =>
    rename_i s0 h0 n0 rest0 rest order0 s1 h1 order s2 h2 num0 s3 h3 below0 nums
    exact ⟨fun q c => ⌜LI parent n (t0 + 2 + 6 * n) q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2 c⌝,
      fun q c => ⌜LI parent n (t0 + 3 + 6 * n) q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2 c ∧
        ¬ q.2.2.2.2.2 < size q.2.1⌝,
      fun q => ((n : Int) - q.2.2.2.2.2).toNat⟩
  case vc8.step.isTrue =>
    rename_i s0 h0 n0 rest0 rest1 order0 s1 h1 order1 s2 h2 nums0 s3 h3 below0 num0 b rest b2 order b3 nums b4 below b5 num i s4 hI hc
    obtain ⟨k, a1, a2, a3⟩ := hI
    refine ⟨⟨k, a1, a2, (Nat.add_le_add_right a3 1).trans ?_⟩, by simpa using hc⟩
    show _ ≤ t0 + 3 + 6 * n + 4 * k + ks parent n (fst b.2.1.toList k) * _
    omega
  case vc9.h =>
    rename_i s0 h0 n0 rest0 rest1 order0 s1 h1 order1 s2 h2 nums0 s3 h3 below0 num0 b rest b2 order b3 nums b4 below b5 num i s4 hI hc v t5 seq
    exact (li_vert hI (by simpa using hc) hn).1
  case vc10.hx =>
    rename_i s0 h0 n0 rest0 rest1 order0 s1 h1 order1 s2 h2 nums0 s3 h3 below0 num0 b rest b2 order b3 nums b4 below b5 num i s4 hI hc v t5 seq
    exact (li_vert hI (by simpa using hc) hn).2.1
  case vc11.hl =>
    rename_i s0 h0 n0 rest0 rest1 order0 s1 h1 order1 s2 h2 nums0 s3 h3 below0 num0 b rest b2 order b3 nums b4 below b5 num i s4 hI hc v t5 seq
    exact (li_vert hI (by simpa using hc) hn).2.2
  case vc12.step.isFalse.post.success.isTrue.isTrue =>
    rename_i s0 h0 n0 rest0 rest1 order0 s1 h1 order1 s2 h2 nums0 s3 h3 below0 num0 b rest b2 order b3 nums b4 below b5 num i s4 hI hc v t5 seq r nums' num' p jp hp0 s5 hq below' rest' hr0 order' i'
    exact li_step hp hI (by simpa using hc) hq rfl (c2 := s5 + 1 + 1) (le_refl _)
      (Or.inr ⟨of_decide_eq_true hp0, rfl, rfl, Or.inl ⟨of_decide_eq_true hr0, rfl⟩⟩)
  case vc13.step.isFalse.post.success.isTrue.isFalse =>
    rename_i s0 h0 n0 rest0 rest1 order0 s1 h1 order1 s2 h2 nums0 s3 h3 below0 num0 b rest b2 order b3 nums b4 below b5 num i s4 hI hc v t5 seq r nums' num' p jp hp0 s5 hq below' rest' hr0 i'
    exact li_step hp hI (by simpa using hc) hq rfl (c2 := s5 + 1) (by omega)
      (Or.inr ⟨of_decide_eq_true hp0, rfl, rfl, Or.inr ⟨fun d => hr0 (decide_eq_true d), rfl⟩⟩)
  case vc14.step.isFalse.post.success.isFalse =>
    rename_i s0 h0 n0 rest0 rest1 order0 s1 h1 order1 s2 h2 nums0 s3 h3 below0 num0 b rest b2 order b3 nums b4 below b5 num i s4 hI hc v t5 seq r nums' num' p jp hp0 i' s5 hq
    have hp0 : ¬ p ≥ 0 := fun d => hp0 (decide_eq_true d)
    exact li_step hp hI (by simpa using hc) hq rfl (c2 := s5) (by omega) (Or.inl ⟨lt_of_not_ge hp0, rfl, rfl, rfl⟩)
  case vc15.post.success.post.success.post.success.pre =>
    rename_i s0 h0 n0 rest0 rest order0 s1 h1 order s2 h2 nums s3 h3 below0 num0
    have en : n0 = (n : Int) := hz
    have e0 : n0.toNat = n := by rw [en]; simp
    obtain ⟨a1, a2, a3⟩ := h1
    obtain ⟨b1, b2, b3, b4⟩ := h2
    simp only [range_length, Int.sub_zero, e0] at a2 a3 b2 b3 b4
    obtain ⟨c1, c2, c3⟩ := h3
    rw [en] at c1
    refine ⟨⟨0, rfl, ⟨by omega, b1, b2, fun v hv => ?_, ⟨a1, fun v hv => ?_, ?_, fun v hv _ => ?_, ?_, fun v hv => ?_, fun v hv hm => ?_⟩,
      by exact_mod_cast c1, by dsimp only; omega⟩, ?_⟩, ?_⟩
    · rw [b3 v hv]; simp [hv]
    · rw [a2 v hv]; simp [fst]
    · simp [below0, en, replicate]
    · have : below0[v]! = ([] : List Int).toArray := by show (replicate n0 (([] : List Int).toArray))[v]! = _; rw [en]; simp [replicate, hv]
      dsimp only
      rw [this]; simp [fst]
    · simp [num0, en, replicate]
    · have : num0[v]! = 0 := by show (replicate n0 (0 : Int))[v]! = _; rw [en, rrep hv]
      dsimp only
      rw [this]; omega
    · simp [fst] at hm
    · dsimp only; omega
    · show ((n : Int) - 0).toNat < 2 ^ 64
      omega
  case vc16.post.success.post.success.post.success.post.success =>
    rename_i s0 h0 n0 rest0 rest1 order0 s1 h1 order1 s2 h2 nums0 s3 h3 below0 num0 b b2 b3 b4 b5 num s4 hI
    obtain ⟨⟨k, a1, a2, a3⟩, a4⟩ := hI
    have hk : k = b.2.1.size := by
      have := a2.kl
      rw [a1] at a4
      have a4 : ¬ (k : Int) < (b.2.1.size : Int) := a4
      omega
    subst hk
    have hks := ks_le (parent := parent) (n := n) (fst b.2.1.toList b.2.1.size)
    have hkl : b.2.1.size ≤ n := by rw [← Array.length_toList]; exact length_le a2.nd a2.rg
    have hns : num.size = n := a2.co.ns
    refine ⟨hns, num_iff hh (core_end a2.co a2.tr (a2.all hh)), ?_⟩
    rw [hns]
    have hm := Nat.mul_le_mul_right (6 + 3 * Nat.log2 (n + 1)) hks
    have a3 : s4 ≤ t0 + 3 + 6 * n + 4 * b.2.1.size + ks parent n (fst b.2.1.toList b.2.1.size) * (6 + 3 * Nat.log2 (n + 1)) := a3
    nlinarith
  all_goals exact ExceptConds.entails_false

end Proofs.Cpp.TreeIsomorphism
