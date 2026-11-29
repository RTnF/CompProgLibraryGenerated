import Proofs.Cpp.SuffixArray.InitialLeft
import Proofs.Cpp.SuffixArray.SeededTypes
import Proofs.Cpp.SuffixArray.Layout

open Proofs.Cpp Proofs.Cpp.Gen Std.Do

namespace Proofs.Cpp.SuffixArray

structure InitialSeeds (text seeds : Array Int) : Prop where
  member : ∀ q, q < seeds.size → LMS text (seedAt seeds q)
  complete : ∀ i, LMS text i → ∃ q < seeds.size, seedAt seeds q = i
  ordered : ∀ q r, q < r → r < seeds.size → get text (seedAt seeds r) = get text (seedAt seeds q) →
    KeyLT text false (seedAt seeds r) (seedAt seeds q)

theorem InitialSeeds.bounds {text seeds : Array Int} (h : InitialSeeds text seeds)
    (q : Nat) (hq : q < seeds.size) : 0 ≤ seedAt seeds q ∧ seedAt seeds q < size text :=
  ⟨le_of_lt (h.member q hq).1, (h.member q hq).2.1⟩

theorem InitialSeeds.injective {text seeds : Array Int} (h : InitialSeeds text seeds)
    (q r : Nat) (hq : q < seeds.size) (hr : r < seeds.size) (he : seedAt seeds q = seedAt seeds r) : q = r := by
  rcases lt_trichotomy q r with hlt | e | hgt
  · have hc := h.ordered q r hlt hr (by rw [he])
    rw [he] at hc
    exact (hc.asymm hc).elim
  · exact e
  · have hc := h.ordered r q hgt hq (by rw [he])
    rw [he] at hc
    exact (hc.asymm hc).elim

private theorem seed_same_color_reverse {text boundaries seeds : Array Int} {q r : Nat}
    (hqr : q < r) (hc : seedColor text seeds q = seedColor text seeds r) :
    seedDest text boundaries seeds r < seedDest text boundaries seeds q := by
  have h := seedCount_mono text seeds (seedColor text seeds r) (show q + 1 ≤ r by omega)
  dsimp only at h
  rw [seedCount_succ, hc] at h
  simp only [ite_true] at h
  simp only [seedDest, hc]
  omega

private theorem seed_interval {text boundaries seeds : Array Int} {upper : Int}
    (h : InitialSeeds text seeds) (hb : Bounded text upper)
    (hs : Boundaries text boundaries upper (upper + 1)) {q : Nat} (hq : q < seeds.size) :
    splitBucket text (get text (seedAt seeds q)) ≤ seedDest text boundaries seeds q ∧
      seedDest text boundaries seeds q < below text text.size (get text (seedAt seeds q) + 1) := by
  have hplan := seed_plan hb hs h.bounds h.injective
  have hlo := seed_after_split hs hb h.bounds h.injective (fun p hp => (h.member p hp).2.2.2) hq
  let c := seedColor text seeds q
  have h0 : 0 ≤ c := (hplan.inBucket q hq).1
  have h1 : c < upper + 2 := by have hi := (hplan.inBucket q hq).2; rwa [hs.1] at hi
  have he : get boundaries c = below text text.size c := by
    rw [hs.2 c h0 h1, ite_eq_left (by omega)]
  have hhi : seedDest text boundaries seeds q < below text text.size c := by
    change get boundaries c - seedCount text seeds q c - 1 < _
    rw [he]
    have hcount : 0 ≤ seedCount text seeds q c := by unfold seedCount; omega
    omega
  have hchar : c - 1 = get text (seedAt seeds q) := by dsimp [c, seedColor]; omega
  exact ⟨by rwa [show seedColor text seeds q - 1 = _ from hchar] at hlo, hhi⟩

private theorem seed_oracle_class {text boundaries seeds : Array Int} {upper : Int}
    (h : InitialSeeds text seeds) (hb : Bounded text upper)
    (hs : Boundaries text boundaries upper (upper + 1))
    (input : HasSentinel text) {q : Nat} (hq : q < seeds.size) :
    let j := seedDest text boundaries seeds q
    IsS text (get (initialOracle text) j) ∧ get text (get (initialOracle text) j) = get text (seedAt seeds q) := by
  let j := seedDest text boundaries seeds q
  let c := get text (seedAt seeds q)
  have ⟨hj0, hjn⟩ := (seed_plan hb hs h.bounds h.injective).destBound q hq
  have hsplit := seed_interval h hb hs hq
  have hbefore := initialOracle_beforeS input c j hj0 hjn
  have hband := initialOracle_in_bucket_prefix input (c + 1) j hj0 hjn
  have hnot : ¬ beforeS text c (get (initialOracle text) j) := fun e => (not_lt_of_ge hsplit.1) (hbefore.mpr e)
  have hlt := hband.mp hsplit.2
  have he : get text (get (initialOracle text) j) = c := by
    by_contra! hh
    have hh' : get text (get (initialOracle text) j) < c := by omega
    exact hnot (Or.inl hh')
  exact ⟨by by_contra hn; exact hnot (Or.inr ⟨he, hn⟩), he⟩

noncomputable def initialOverlayEntry (text initial : Array Int) (j : Fin text.size) : Int := by
  classical
  let x := get (initialOracle text) (j.val : Int)
  exact if IsS text x then get initial (j.val : Int) else x

noncomputable def initialOverlay (text initial : Array Int) : Array Int :=
  Array.ofFn (initialOverlayEntry text initial)

@[simp] theorem initialOverlay_size (text initial : Array Int) :
    size (initialOverlay text initial) = size text := by
  simp [initialOverlay, size]

private theorem overlay_L {text initial : Array Int} {j : Int} (h0 : 0 ≤ j) (hn : j < size text)
    (hL : ¬ IsS text (get (initialOracle text) j)) :
    get (initialOverlay text initial) j = get (initialOracle text) j := by
  have hj : j.toNat < (initialOverlay text initial).size := by simp [initialOverlay]; unfold size at hn; omega
  have he : (j.toNat : Int) = j := by omega
  rw [get_eq, getElem!_pos (initialOverlay text initial) j.toNat hj]
  have hread := Array.getElem_ofFn (f := initialOverlayEntry text initial) (i := j.toNat)
    (show j.toNat < (Array.ofFn (initialOverlayEntry text initial)).size from hj)
  refine hread.trans ?_
  unfold initialOverlayEntry
  dsimp only
  rw [he, ite_eq_right hL]

private theorem overlay_S {text initial : Array Int} {j : Int} (h0 : 0 ≤ j) (hn : j < size text)
    (hS : IsS text (get (initialOracle text) j)) :
    get (initialOverlay text initial) j = get initial j := by
  have hj : j.toNat < (initialOverlay text initial).size := by simp [initialOverlay]; unfold size at hn; omega
  have he : (j.toNat : Int) = j := by omega
  rw [get_eq, getElem!_pos (initialOverlay text initial) j.toNat hj]
  have hread := Array.getElem_ofFn (f := initialOverlayEntry text initial) (i := j.toNat)
    (show j.toNat < (Array.ofFn (initialOverlayEntry text initial)).size from hj)
  refine hread.trans ?_
  unfold initialOverlayEntry
  dsimp only
  rw [he, ite_eq_left hS]

theorem initial_overlay_layout {text boundaries seeds initial : Array Int} {upper : Int}
    (h : InitialSeeds text seeds) (hb : Bounded text upper)
    (hs : Boundaries text boundaries upper (upper + 1))
    (input : HasSentinel text)
    (hseed : Seeded text boundaries seeds initial seeds.size) :
    InitialLeftLayout text initial (initialOverlay text initial) := by
  let expected := initialOverlay text initial
  have hv := initialOracle_valid input
  have hplan := seed_plan hb hs h.bounds h.injective
  have hclass (q : Nat) (hq : q < seeds.size) := seed_oracle_class h hb hs input hq
  have hplaced (q : Nat) (hq : q < seeds.size) :
      get expected (seedDest text boundaries seeds q) = seedAt seeds q := by
    obtain ⟨hj0, hjn⟩ := hplan.destBound q hq
    rw [overlay_S hj0 hjn (hclass q hq).1, hseed.placed q hq]
  have hlast (j : Int) (hj : 0 ≤ j) (hjn : j < size text)
      (hlast : get (initialOracle text) j = size text - 1) :
      get expected j = get (initialOracle text) j := by
    obtain ⟨q, hq, he⟩ := h.complete _ (last_lms text input.length input.positive input.last)
    let k := seedDest text boundaries seeds q
    obtain ⟨hk, hkn⟩ := hplan.destBound q hq
    have hc := (hclass q hq).2
    change get text (get (initialOracle text) k) = get text (seedAt seeds q) at hc
    rw [he, input.last] at hc
    have hsk := hv.in_bounds k hk hkn
    have hklast : get (initialOracle text) k = size text - 1 := by
      by_contra! he'
      have := input.positive _ hsk.1 (by omega)
      omega
    have hkj := hv.injective k j hk hkn hj hjn (hklast.trans hlast.symm)
    rw [← hkj, hplaced q hq, he, hklast]
  have origin (j : Int) (hj : 0 ≤ j) (hjn : j < size text) :
      (¬ IsS text (get (initialOracle text) j) ∧ get expected j = get (initialOracle text) j) ∨
      (∃ q < seeds.size, seedDest text boundaries seeds q = j ∧ get expected j = seedAt seeds q) ∨
      get expected j = -1 := by
    by_cases hS : IsS text (get (initialOracle text) j)
    · rw [overlay_S hj hjn hS]
      by_cases hex : ∃ q < seeds.size, seedDest text boundaries seeds q = j
      · obtain ⟨q, hq, he⟩ := hex
        exact Or.inr (Or.inl ⟨q, hq, he, he ▸ hseed.placed q hq⟩)
      · exact Or.inr (Or.inr (hseed.blank j hj hjn (fun q hq he => hex ⟨q, hq, he⟩)))
    · exact Or.inl ⟨hS, overlay_L hj hjn hS⟩
  have classify (j : Int) (hj : 0 ≤ j) (hjn : j < size text) (he : 0 ≤ get expected j) :
      0 ≤ get expected j ∧ get expected j < size text ∧
      get text (get expected j) = get text (get (initialOracle text) j) := by
    rcases origin j hj hjn with ⟨_, e⟩ | ⟨q, hq, hpos, e⟩ | e
    · rw [e]
      exact ⟨(hv.in_bounds j hj hjn).1, (hv.in_bounds j hj hjn).2, rfl⟩
    · rw [e, ← hpos, (hclass q hq).2]
      exact ⟨(h.bounds q hq).1, (h.bounds q hq).2, rfl⟩
    · omega
  refine ⟨hseed.length, ⟨initialOverlay_size _ _, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro j hj hjn he
    exact he.elim (overlay_L hj hjn) (hlast j hj hjn)
  · intro j hj hjn
    change -1 ≤ get expected j ∧ get expected j < size text
    by_cases he : 0 ≤ get expected j
    · exact ⟨by omega, (classify j hj hjn he).2.1⟩
    · rcases origin j hj hjn with ⟨_, e⟩ | ⟨q, hq, _, e⟩ | e
      · have := (hv.in_bounds j hj hjn).1; omega
      · have := (h.bounds q hq).1; omega
      · have : 0 < size text := by omega
        omega
  · intro x hx hxn hL
    have hx0 : 0 ≤ x + 1 := by omega
    have hx1 : x + 1 < size text := by omega
    by_cases hS : IsS text (x + 1)
    · have hlms : LMS text (x + 1) := ⟨by omega, hx1, by rwa [add_sub_cancel_right], hS⟩
      obtain ⟨q, hq, he⟩ := h.complete _ hlms
      have hd := hplan.destBound q hq
      exact ⟨_, hd.1, hd.2, (hplaced q hq).trans he⟩
    · obtain ⟨j, hj, hjn, he⟩ := hv.surjective _ hx0 hx1
      exact ⟨j, hj, hjn, (overlay_L hj hjn (by rwa [he])).trans he⟩
  · intro j k hj hjk hkn hjnon hknon
    change 0 ≤ get expected j at hjnon
    change 0 ≤ get expected k at hknon
    change KeyLT text false (get expected j) (get expected k)
    have hjn : j < size text := by omega
    have hk : 0 ≤ k := by omega
    obtain ⟨j0, jn, jc⟩ := classify j hj hjn hjnon
    obtain ⟨k0, kn, kc⟩ := classify k hk hkn hknon
    have horder := hv.sorted j k hj hjk hkn
    have hord := key_head_mono input.length (hv.in_bounds j hj hjn).2 (hv.in_bounds k hk hkn).2
      input.positive input.last horder
    have hle := hord.1
    rw [← jc, ← kc] at hle
    by_cases hlt : get text (get expected j) < get text (get expected k)
    · exact key_head_lt input.length jn kn input.positive input.last (typedSymbol_lt.mpr (Or.inl hlt))
    have hsame : get text (get expected j) = get text (get expected k) := by omega
    rcases origin j hj hjn with ⟨jl, je⟩ | ⟨q, hq, qj, je⟩ | je <;>
      rcases origin k hk hkn with ⟨kl, ke⟩ | ⟨r, hr, rk, ke⟩ | ke <;> try omega
    · rw [je, ke]
      unfold KeyLT
      rw [key_L_agree input (hv.in_bounds j hj hjn).2 jl, key_L_agree input (hv.in_bounds k hk hkn).2 kl]
      exact horder
    · have hL : ¬ IsS text (get expected j) := by rwa [je]
      have hS : IsS text (get expected k) := by rw [ke]; exact (h.member r hr).2.2.2
      exact key_head_lt input.length jn kn input.positive input.last (typedSymbol_lt.mpr (Or.inr ⟨hsame, hL, hS⟩))
    · have hc := jc.symm.trans (hsame.trans kc)
      exact (kl (hord.2 hc (qj ▸ (hclass q hq).1))).elim
    · have hc : seedColor text seeds q = seedColor text seeds r := by
        unfold seedColor
        rw [je, ke] at hsame
        rw [hsame]
      have hrq : r < q := by
        by_contra! hh
        rcases lt_or_eq_of_le hh with hlt | rfl
        · have hh' := seed_same_color_reverse (boundaries := boundaries) hlt hc
          omega
        · omega
      rw [je, ke]
      exact h.ordered r q hrq hq (by unfold seedColor at hc; omega)
  · intro j hj hjn he
    have hL : ¬ IsS text (get (initialOracle text) j) := fun hS => he (overlay_S hj hjn hS).symm
    exact ⟨hL, overlay_L hj hjn hL⟩

theorem initial_induction_spec (text boundaries seeds : Array Int) (type : Array Bool) (upper : Int)
    (h : InitialSeeds text seeds) (ht : Types text type 0) (hb : Bounded text upper)
    (hs : Boundaries text boundaries upper (upper + 1))
    (input : HasSentinel text) (t : Nat) :
    ⦃fun c => ⌜c = t⌝⦄ cp.suffix_array_detail.induce text type boundaries seeds
    ⦃⇓ sa c => ⌜sa = initialOracle text ∧ c = t + 4 + 5 * text.size + seeds.size + 3 * boundaries.size⌝⦄ := by
  obtain ⟨initial, t1, hrun1, hseed, ht1⟩ :=
    run_of_triple (seeds_spec text boundaries seeds hb hs h.bounds h.injective (t + 1))
  have hlayout := initial_overlay_layout h hb hs input hseed
  obtain ⟨mid, t2, hrun2, hmid, ht2⟩ :=
    run_of_triple (initial_induce_l_spec text boundaries initial (initialOverlay text initial) type upper ht hb hs input hlayout t1)
  obtain ⟨sa, t3, hrun3, hsa, ht3⟩ :=
    run_of_triple (initial_induce_s_spec text boundaries mid type upper ht hb hs input (hmid.symm ▸ hlayout.result) t2)
  apply triple_of_run sa (t3 + sa.size)
  · simp [cp.suffix_array_detail.induce, tick, tickN, StateT.run_bind, hrun1, hrun2, hrun3]
  · subst sa
    have hsize := (initialOracle_valid input).length
    unfold size at hsize
    exact ⟨rfl, by omega⟩

theorem initial_seeds_from_layout {text seeds ids : Array Int} {type : Array Bool}
    (input : HasSentinel text) (ht : Types text type 0)
    (h : LmsPositions type seeds ids (range 1 (size type))) :
    InitialSeeds text seeds := by
  have value (q : Nat) (hq : q < seeds.size) :
      seedAt seeds q = get seeds ((seeds.size - 1 - q : Nat) : Int) := by
    unfold seedAt size
    rw [show (seeds.size : Int) - 1 - (q : Int) = ((seeds.size - 1 - q : Nat) : Int) by omega]
  have member (q : Nat) (hq : q < seeds.size) : LMS text (seedAt seeds q) := by
    rw [value q hq]
    apply (lms_membership ht h _).mp
    have hi : seeds.size - 1 - q < seeds.size := by omega
    have hi' : seeds.size - 1 - q < seeds.toList.length := by simpa using hi
    simpa [get, getElem!_pos, hi] using (List.getElem_mem (l := seeds.toList) hi')
  refine ⟨member, ?_, ?_⟩
  · intro i hi
    obtain ⟨n, hn, he⟩ := List.getElem_of_mem ((lms_membership ht h i).mpr hi)
    have hn' : n < seeds.size := by simpa using hn
    let q := seeds.size - 1 - n
    have hq : q < seeds.size := by dsimp [q]; omega
    refine ⟨q, hq, ?_⟩
    rw [value q hq, show seeds.size - 1 - q = n by dsimp [q]; omega]
    simpa [get, getElem!_pos, hn'] using he
  · intro q r hqr hr hc
    have hq : q < seeds.size := by omega
    apply key_compare_lms_seeds input.length (member r hr) (member q hq) input.positive input.last hc
    rw [value q hq, value r hr]
    exact lms_strict h _ _ (by omega) (by omega)

end Proofs.Cpp.SuffixArray
