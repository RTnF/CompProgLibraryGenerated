import Proofs.Cpp.Gen.AhoCorasick
import Proofs.Cpp.AhoCorasickLink

open Std.Do Proofs.Cpp Proofs.Cpp.Gen Proofs.AhoCorasickMath

namespace Proofs.Cpp.AhoCorasick

/-- Total symbol count of the first patterns. -/
def total (l : List (Array Int)) : Nat := (l.map Array.size).sum

theorem total_append (l : List (Array Int)) (p : Array Int) : total (l ++ [p]) = total l + p.size := by
  simp [total]

theorem tinv_root (σ : Nat) (a : cp.AhoCorasick) (hs : a.sigma = σ) (ho : a.order.size = 0) :
    TInv σ [] ⟨a.sigma, a.base, [Array.replicate σ (-1)].toArray, ([0] : List Int).toArray, a.order, ([] : List Int).toArray⟩ (fun _ => []) := by
  refine ⟨hs, ⟨rfl, ?_, ⟨by simp, rfl, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩, ho, rfl, fun j hj => absurd hj (by simp)⟩
  · intro v hv
    have : v = 0 := by simp at hv; omega
    subst this; simp
  · intro u hu v hv _
    simp at hu hv; omega
  · intro v hv c hc
    have : v = 0 := by simp at hv; omega
    subst this
    left; simp [getElem!_pos, hc]
  · intro v hv c hc u hu e
    simp at e
  · intro w
    unfold Trie TriePrefix
    constructor
    · rintro ⟨v, _, rfl⟩; exact Or.inl rfl
    · rintro (rfl | ⟨word, hw, _⟩)
      · exact ⟨0, by simp, rfl⟩
      · simp at hw
  · intro v hv
    have : v = 0 := by simp at hv; omega
    subst this; rfl
  · intro v _ x hx
    simp at hx

theorem build_spec (σ : Nat) (a : cp.AhoCorasick) (patterns : Array (Array Int))
    (hs : a.sigma = σ) (hn : a.next.size = 0) (hf : a.fail.size = 0) (ho : a.order.size = 0)
    (hno : a.node_of.size = 0)
    (sym : ∀ p ∈ patterns.toList, ∀ c ∈ p.toList, 0 ≤ c ∧ c < σ)
    (room : total patterns.toList + 2 < fuel) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.AhoCorasick.build a patterns
    ⦃⇓ r c => ⌜(∃ lab, Ready r σ (patterns.toList.map Array.toList) lab) ∧ r.sigma = a.sigma ∧ r.base = a.base ∧
      c ≤ t0 + 6 + 3 * σ + 3 * patterns.size + total patterns.toList * (σ + 3) +
        (1 + total patterns.toList) * (2 * σ + 2)⌝⦄ := by
  have e0 : a.next = ([] : List (Array Int)).toArray := Array.eq_empty_of_size_eq_zero hn
  have f0 : a.fail = ([] : List Int).toArray := Array.eq_empty_of_size_eq_zero hf
  have n0 : a.node_of = ([] : List Int).toArray := Array.eq_empty_of_size_eq_zero hno
  mvcgen [cp.AhoCorasick.build]
  case inv1 =>
    exact ⇓⟨xs, sg, bs, nx, fl, od, no⟩ c => ⌜(∃ lab, TInv σ (xs.prefix.map Array.toList) ⟨sg, bs, nx, fl, od, no⟩ lab) ∧
      sg = a.sigma ∧ bs = a.base ∧ nx.size ≤ 1 + total xs.prefix ∧
      c ≤ t0 + 3 + σ + 3 * xs.prefix.length + total xs.prefix * (σ + 3)⌝
  case vc1.step =>
    rename_i s0 h0 sg0 bs0 nx0 fl0 od0 no0 nx1 fl1 pref cur suff hcur b _ _ _ _ _ _ _ _ _ _ s hinv
    rcases b with ⟨sg, bs, nx, fl, od, no⟩
    simp +zetaDelta only [Prod.fst, Prod.snd] at *
    obtain ⟨⟨lab, hT⟩, hsg, hbs, hsz, hc⟩ := hinv
    have hp : ∀ c ∈ cur.toList, 0 ≤ c ∧ c < σ := sym cur (by rw [hcur]; simp)
    refine (Triple.iff.mp (wp_of_triple (fun t => add_spec σ _ (⟨sg, bs, nx, fl, od, no⟩ : cp.AhoCorasick) lab hT
      cur hp t))) (s + 1) ?_
    intro r c hr
    simp only [WP.pure]
    obtain ⟨⟨lab', hT'⟩, e1, e2, e3⟩ := hr
    have hσ := hT'.sigma
    simp only [List.map_append, List.map_cons, List.map_nil, List.length_append, List.length_singleton,
      total_append] at *
    refine ⟨⟨lab', hT'⟩, by rw [hσ, ← hsg, ← hT.sigma], by rw [e1, hbs], by omega, ?_⟩
    rw [Nat.add_mul]
    omega
  case vc2.pre =>
    rename_i s0 h0 sg0 bs0 nx0 fl0 od0 no0 nx1 fl1
    refine ⟨⟨fun _ => [], ?_⟩, rfl, rfl, by simp [nx1, nx0, e0, total], by simp [total]; omega⟩
    have := tinv_root σ a hs ho
    simp only [List.map_nil]
    have er : nx1 = [Array.replicate σ (-1)].toArray := by simp [nx1, nx0, e0, replicate, sg0, hs]
    have ef : fl1 = ([0] : List Int).toArray := by simp [fl1, fl0, f0]
    rw [er, ef]
    simpa [no0, n0] using this
  case vc3.post.success =>
    rename_i s0 h0 sg0 bs0 nx0 fl0 od0 no0 nx1 fl1 b _ _ _ _ _ _ _ _ _ _ s hinv
    rcases b with ⟨sg, bs, nx, fl, od, no⟩
    simp +zetaDelta only [Prod.fst, Prod.snd] at *
    obtain ⟨⟨lab, hT⟩, hsg, hbs, hsz, hc⟩ := hinv
    have hN : (⟨sg, bs, nx, fl, od, no⟩ : cp.AhoCorasick).next.size + 1 < fuel := by simp only; omega
    refine (Triple.iff.mp (wp_of_triple (fun t => link_spec (⟨sg, bs, nx, fl, od, no⟩ : cp.AhoCorasick) hT hN t)))
      s ?_
    intro r c hr
    obtain ⟨hR, e1, e2, hc2⟩ := hr
    simp only [Array.length_toList] at *
    have hK : nx.size * (2 * σ + 2) ≤ (1 + total patterns.toList) * (2 * σ + 2) := Nat.mul_le_mul_right _ hsz
    exact ⟨⟨lab, hR⟩, by rw [e1, hsg], by rw [e2, hbs], by omega⟩
  all_goals simp

theorem signed_size32 (s : Array Int) (h : s.size < 2 ^ 31) :
    toSigned 32 (UInt64.ofInt (size s)).toNat = s.size := by
  rw [size, UInt64.ofInt, Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]
  have h64 : s.size < UInt64.size := by
    change s.size < 2 ^ 64
    omega
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt h64]
  rw [toSigned, Nat.mod_eq_of_lt (by omega : s.size < 2 ^ 32)]
  simp only [show s.size < 2 ^ (32 - 1) from h, ↓reduceIte]

theorem signed_size64 (s : Array Int) (h : s.size < 2 ^ 31) :
    toSigned 64 (UInt64.ofInt (size s)).toNat = s.size := by
  rw [size, UInt64.ofInt, Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]
  have h64 : s.size < UInt64.size := by
    change s.size < 2 ^ 64
    omega
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt h64]
  rw [toSigned, Nat.mod_eq_of_lt (by omega : s.size < 2 ^ 64)]
  simp only [show s.size < 2 ^ (64 - 1) by omega, ↓reduceIte]

theorem symbols_spec (s : Array Int) (base : Int) (hs : s.size < 2 ^ 31) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.AhoCorasick.symbols s base
    ⦃⇓ r c => ⌜r.toList = s.toList.map (· - base) ∧ c = t0 + 1 + 3 * s.size⌝⦄ := by
  have e32 := signed_size32 s hs
  have e64 := signed_size64 s hs
  mvcgen [cp.AhoCorasick.symbols]
  case inv1 =>
    exact ⇓⟨xs, r⟩ c => ⌜r.size = s.size ∧ (∀ k < xs.prefix.length, r[k]! = s[k]! - base) ∧
      c = t0 + 1 + s.size + xs.prefix.length⌝
  case vc1.step =>
    rename_i st0 hst n0 t1 pref cur suff hcur r sb hinv r'
    obtain ⟨hsz, hval, hc⟩ := hinv
    simp only at hval hc
    have e1 := range_cursor hcur
    have e2 := range_prefix_length hcur
    rw [e32] at e2
    have hk : pref.length < s.size := by omega
    have hcn : cur.toNat = pref.length := by omega
    refine ⟨by simp [r', hsz], ?_, by simp only [List.length_append, List.length_singleton]; omega⟩
    intro k hk'
    simp only [List.length_append, List.length_singleton] at hk'
    rw [getElemBang_set _ _ _ _ (by rw [hcn, hsz]; exact hk), hcn]
    by_cases ek : k = pref.length
    · subst ek; simp [get_eq, hcn]
    · rw [if_neg ek]; exact hval k (by omega)
  case vc2.pre =>
    rename_i st0 hst n0 t1
    have en : n0 = (s.size : Int) := e64
    refine ⟨by simp [t1, replicate, en], fun k hk => absurd hk (by simp), by simp only [List.length_nil, en, Int.toNat_natCast]; omega⟩
  case vc3.post.success =>
    rename_i st0 hst n0 t1 r sb hinv
    obtain ⟨hsz, hval, hc⟩ := hinv
    have hl : (range 0 (toSigned 32 (UInt64.ofInt (size s)).toNat)).length = s.size := by
      rw [range_length, e32]; simp
    rw [hl] at hval hc
    refine ⟨?_, by omega⟩
    apply List.ext_getElem
    · simp [hsz]
    · intro k h1 h2
      have := hval k (by simpa [hsz] using h1)
      simp only [Array.getElem_toList, List.getElem_map]
      rw [getElem!_pos r k (by simpa using h1), getElem!_pos s k (by simpa using h2)] at this
      exact this
  all_goals simp

theorem occurrences_map {f : Int → Int} (hf : Function.Injective f) (p text : List Int) :
    occurrences (p.map f) (text.map f) = occurrences p text := by
  unfold occurrences
  simp only [List.length_map, ← List.map_take, List.suffix_map_iff_of_injective hf]

theorem init_int_vec_spec (sigma : Int) (patterns : Array (Array Int)) (hσ : 0 ≤ sigma)
    (sym : ∀ p ∈ patterns.toList, ∀ c ∈ p.toList, 0 ≤ c ∧ c < sigma)
    (room : total patterns.toList + 2 < fuel) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.AhoCorasick.init_int_vec sigma patterns
    ⦃⇓ r c => ⌜(∃ lab, Ready r sigma.toNat (patterns.toList.map Array.toList) lab) ∧ r.sigma = sigma ∧ r.base = 0 ∧
      c ≤ t0 + 7 + 3 * sigma.toNat + 3 * patterns.size + total patterns.toList * (sigma.toNat + 3) +
        (1 + total patterns.toList) * (2 * sigma.toNat + 2)⌝⦄ := by
  have sym' : ∀ p ∈ patterns.toList, ∀ c ∈ p.toList, 0 ≤ c ∧ c < (sigma.toNat : Int) := by
    intro p hp c hc; have := sym p hp c hc; omega
  mvcgen [cp.AhoCorasick.init_int_vec]
  rename_i st0 hst nx fl od no
  refine (Triple.iff.mp (wp_of_triple (fun t => build_spec sigma.toNat
    (⟨sigma, 0, nx, fl, od, no⟩ : cp.AhoCorasick) patterns (by simp; omega) rfl rfl rfl rfl sym' room t))) (st0 + 1) ?_
  intro r c hr
  obtain ⟨hR, e1, e2, hc⟩ := hr
  exact ⟨hR, e1, e2, by omega⟩

theorem init_vec_int_int_spec (patterns : Array (Array Int)) (base sigma : Int) (hσ : 0 ≤ sigma)
    (len : ∀ s ∈ patterns.toList, s.size < 2 ^ 31)
    (sym : ∀ s ∈ patterns.toList, ∀ c ∈ s.toList, 0 ≤ c - base ∧ c - base < sigma)
    (room : total patterns.toList + 2 < fuel) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.AhoCorasick.init_vec_int_int patterns base sigma
    ⦃⇓ r c => ⌜(∃ lab, Ready r sigma.toNat (patterns.toList.map (fun s => s.toList.map (· - base))) lab) ∧
      r.sigma = sigma ∧ r.base = base ∧
      c ≤ t0 + 7 + 3 * sigma.toNat + 6 * patterns.size + 3 * total patterns.toList +
        total patterns.toList * (sigma.toNat + 3) + (1 + total patterns.toList) * (2 * sigma.toNat + 2)⌝⦄ := by
  mvcgen [cp.AhoCorasick.init_vec_int_int]
  case inv1 =>
    exact ⇓⟨xs, p⟩ c => ⌜p.toList.map Array.toList = xs.prefix.map (fun s => s.toList.map (· - base)) ∧
      total p.toList = total xs.prefix ∧ p.size = xs.prefix.length ∧
      c ≤ t0 + 1 + 3 * xs.prefix.length + 3 * total xs.prefix⌝
  case vc1.step =>
    rename_i st0 hst nx fl od no p0 pref cur suff hcur b sb hinv
    obtain ⟨hmap, htot, hsz, hc⟩ := hinv
    simp only at hmap htot hsz hc
    have hl := len cur (by rw [hcur]; simp)
    refine (Triple.iff.mp (wp_of_triple (fun t => symbols_spec cur base hl t))) (sb + 1) ?_
    intro r c hr
    obtain ⟨er, hc2⟩ := hr
    have hrs : r.size = cur.size := by
      have := congrArg List.length er; simpa using this
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [List.map_append, er, ← hmap]
    · simp only [Array.toList_push, total_append, htot, hrs]
    · simp [hsz]
    · simp only [List.length_append, List.length_singleton, total_append]; omega
  case vc2.pre =>
    exact ⟨rfl, rfl, rfl, by simp [total]; omega⟩
  case vc3.post.success =>
    rename_i st0 hst nx fl od no p0 p sb hinv
    obtain ⟨hmap, htot, hsz, hc⟩ := hinv
    simp only at hmap htot hsz hc
    have sym' : ∀ q ∈ p.toList, ∀ c ∈ q.toList, 0 ≤ c ∧ c < (sigma.toNat : Int) := by
      intro q hq c hc
      have hq' : q.toList ∈ p.toList.map Array.toList := List.mem_map_of_mem hq
      rw [hmap] at hq'
      obtain ⟨s', hs', e⟩ := List.mem_map.mp hq'
      rw [← e] at hc
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
      have := sym s' hs' x hx; omega
    have room' : total p.toList + 2 < fuel := by rw [htot]; exact room
    refine (Triple.iff.mp (wp_of_triple (fun t => build_spec sigma.toNat
      (⟨sigma, base, nx, fl, od, no⟩ : cp.AhoCorasick) p (by simp; omega) rfl rfl rfl rfl sym' room' t))) sb ?_
    intro r c hr
    obtain ⟨⟨lab, hR⟩, e1, e2, hc2⟩ := hr
    rw [hmap, htot, hsz] at *
    simp only [Array.length_toList] at hc
    exact ⟨⟨lab, hR⟩, e1, e2, by simp only [Array.length_toList] at *; omega⟩
  all_goals simp

theorem count_all_string_spec (a : cp.AhoCorasick) (σ : Nat) (P : List (List Int)) (lab : Nat → List Int)
    (h : Ready a σ P lab) (text : Array Int) (hl : text.size < 2 ^ 31)
    (ht : ∀ c ∈ text.toList, 0 ≤ c - a.base ∧ c - a.base < σ) (t0 : Nat) :
    ⦃fun c => ⌜c = t0⌝⦄ cp.AhoCorasick.count_all_string a text
    ⦃⇓ r c => ⌜r.size = P.length ∧
      (∀ j < P.length, r[j]! = (occurrences P[j]! (text.toList.map (· - a.base)) : Int)) ∧
      c = t0 + 2 + 2 * a.next.size + 4 * text.size + 3 * P.length⌝⦄ := by
  mvcgen [cp.AhoCorasick.count_all_string]
  rename_i st0 hst sg bs nx fl od no
  refine (Triple.iff.mp (wp_of_triple (fun t => symbols_spec text a.base hl t))) (st0 + 1) ?_
  intro r c hr
  obtain ⟨er, hc⟩ := hr
  have hrs : r.size = text.size := by
    have := congrArg List.length er; simpa using this
  have hr' : ∀ x ∈ r.toList, 0 ≤ x ∧ x < σ := by
    rw [er]; intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact ht y hy
  refine (Triple.iff.mp (wp_of_triple (fun t => count_all_spec (⟨sg, bs, nx, fl, od, no⟩ :
    cp.AhoCorasick) σ P lab h r hr' t))) c ?_
  intro res c2 hres
  obtain ⟨e1, e2, e3⟩ := hres
  refine ⟨e1, fun j hj => by rw [e2 j hj, er], ?_⟩
  have enx : nx.size = a.next.size := rfl
  simp only at e3
  omega

/-- Subtracting `base` from every symbol does not change the occurrence counts. -/
theorem shifted_occurrences (base : Int) (p text : List Int) :
    occurrences (p.map (· - base)) (text.map (· - base)) = occurrences p text :=
  occurrences_map (fun x y h => by omega) p text

namespace Spec

alias init_int_vec := init_int_vec_spec
alias init_vec_int_int := init_vec_int_int_spec
alias count_all := count_all_spec
alias count_all_string := count_all_string_spec
alias shifted := shifted_occurrences

end Spec

end Proofs.Cpp.AhoCorasick
