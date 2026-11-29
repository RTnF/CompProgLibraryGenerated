import Proofs.Cpp.SuffixArray.Endpoint
import Proofs.Cpp.SuffixArray.Names
import Proofs.Cpp.SuffixArray.RecursionBudget

open Proofs.Cpp Proofs.Cpp.Gen Proofs.Cpp.CommonPrefix Std.Do

namespace Proofs.Cpp.SuffixArray

theorem LmsOrder.length {s lms order : Array Int} (h : LmsOrder s lms order) :
    order.size = lms.size := by simpa using h.perm.length_eq

theorem LmsOrder.nodup {s lms order : Array Int} (h : LmsOrder s lms order) :
    order.toList.Nodup :=
  h.sorted.imp (fun h e => by subst e; exact h.asymm h)

theorem LmsOrder.mem {s lms order ids : Array Int} {type : Array Bool}
    (h : LmsOrder s lms order) (ht : Types s type 0)
    (hl : LmsPositions type lms ids (range 1 (size type)))
    {q : Int} (hq : 0 ≤ q) (hqn : q < size lms) :
    LMS s (get order q) := by
  have hb : q.toNat < order.size := by rw [h.length]; unfold size at hqn; omega
  have hm : get order q ∈ order.toList := by
    change order[q.toNat]! ∈ order.toList
    rw [getElem!_pos order _ hb]
    exact List.getElem_mem (l := order.toList) (by simpa using hb)
  exact (lms_membership ht hl _).mp (h.perm.mem_iff.mp hm)

noncomputable def nameKeys (text order : Array Int) : Array (List Int) :=
  order.map (lmsChunk text)

theorem nameKeys_get (text order : Array Int) {q : Nat} (hq : q < order.size) :
    (nameKeys text order)[q]! = lmsChunk text (get order (q : Int)) := by
  have h : q < (nameKeys text order).size := by simpa [nameKeys] using hq
  simp [nameKeys, get, getElem!_pos, hq, h]

def visitedSpans (order ids lms : Array Int) (p : Nat) : Int :=
  ((order.toList.take (p-1)).map (fun i => lmsSpan lms (get ids i).toNat)).sum

theorem visitedSpans_step (order ids lms : Array Int) {p : Nat}
    (hp : 0 < p) (hb : p ≤ order.size) :
    visitedSpans order ids lms (p+1) =
      visitedSpans order ids lms p + lmsSpan lms (get ids (get order ((p-1 : Nat) : Int))).toNat := by
  have h : p-1 < order.toList.length := by simp; omega
  have hb' : p-1 < order.size := by omega
  unfold visitedSpans
  rw [show p+1-1 = (p-1)+1 by omega, List.take_succ_eq_append_getElem h]
  simp [get, getElem!_pos, hb']

theorem visitedSpans_le {s order ids lms : Array Int} {type : Array Bool}
    (h : LmsOrder s lms order) (ht : Types s type 0)
    (hl : LmsPositions type lms ids (range 1 (size type))) (p : Nat) :
    visitedSpans order ids lms p ≤ size s := by
  let id := fun i => (get ids i).toNat
  have he : lms.toList.map id = List.range lms.size := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      have hb : i < lms.size := by simpa using hj
      have he := (lms_position_id ht hl hb).2
      simpa [id, get, getElem!_pos, hb] using congrArg Int.toNat he
  have hp : (order.toList.map id).Perm (List.range lms.size) := he ▸ h.perm.map id
  have hcost := naming_prefix_budget ht hl hp (p-1)
  simpa [visitedSpans, id, List.map_take, List.map_map, Function.comp_def] using hcost

theorem endOf_sub (lms : Array Int) {id : Int} (h : 0 ≤ id) :
    endOf lms id - get lms id = lmsSpan lms id.toNat := by
  have hc : (id.toNat : Int) = id := by omega
  have hs : ((id.toNat + 1 : Nat) : Int) = id+1 := by omega
  have hb : (id.toNat + 1 < lms.size) ↔ id + 1 < size lms := by unfold size; omega
  simp [endOf, lmsSpan, hb, hc, hs]
  split <;> simp

theorem naming_comparison {text order ids lms : Array Int} {type : Array Bool}
    (input : HasSentinel text) (h : LmsOrder text lms order) (ht : Types text type 0)
    (hl : LmsPositions type lms ids (range 1 (size type))) {q : Int}
    (hq : 0 < q) (hqn : q < size lms) (c : Nat) :
    ⦃fun t => ⌜t = c⌝⦄
      cp.suffix_array_detail.equal_lms text lms ids (get order (q-1)) (get order q)
    ⦃⇓ eq t => ⌜(eq = true ↔ lmsChunk text (get order (q-1)) = lmsChunk text (get order q)) ∧
      (t : Int) ≤ c + 5 + lmsSpan lms (get ids (get order (q-1))).toNat⌝⦄ := by
  let a := get order (q-1)
  let b := get order q
  let i := get ids a
  let j := get ids b
  have ha : LMS text a := h.mem ht hl (by omega) (by omega)
  have hb : LMS text b := h.mem ht hl (by omega) hqn
  obtain ⟨hi, hin, hia⟩ := get_lms_id ht hl ha
  obtain ⟨hj, hjn, hjb⟩ := get_lms_id ht hl hb
  have hie := endOf_eq_blockEnd input ht hl hi hin
  have hje := endOf_eq_blockEnd input ht hl hj hjn
  rw [hia] at hie
  rw [hjb] at hje
  have hs := endOf_sub lms hi
  rw [hia] at hs
  obtain ⟨hae, ham, _, _⟩ := lms_block_end input ha
  obtain ⟨hbe, hbm, _, _⟩ := lms_block_end input hb
  obtain ⟨eq, t, hrun, heq, hc⟩ := run_of_triple
    (same_lms_spec text (a := a) (b := b) (ae := endOf lms i) (be := endOf lms j)
      (le_of_lt ha.1) (hie.symm ▸ hae) (hie.symm ▸ ham.2.1)
      (le_of_lt hb.1) (hje.symm ▸ hbe) (hje.symm ▸ hbm.2.1) (c+1+1+1))
  apply triple_of_run eq t
  · change (cp.suffix_array_detail.equal_lms text lms ids a b).run c = _
    simp [cp.suffix_array_detail.equal_lms, tick, StateT.run_bind, lms_end_run, i, j, hrun]
  · have hae' : a ≤ endOf lms i := hie.symm ▸ hae
    have hz : 0 ≤ endOf lms i - a := by omega
    change endOf lms i - a = lmsSpan lms i.toNat at hs
    change (eq = true ↔ _) ∧ (t : Int) ≤ (c : Int) + 5 + lmsSpan lms i.toNat
    rw [hie, hje, lms_chunk_eq input ha hb] at heq
    exact ⟨heq, by omega⟩

def nameBudget (order ids lms : Array Int) (t p : Nat) : Int :=
  (t : Int) + 1 + lms.size + 6 * p + visitedSpans order ids lms p

theorem naming_distinct_id {text order ids lms : Array Int} {type : Array Bool}
    (h : LmsOrder text lms order) (ht : Types text type 0)
    (hl : LmsPositions type lms ids (range 1 (size type)))
    {p q : Nat} (hpq : p < q) (hqn : q < lms.size) :
    get ids (get order (p : Int)) ≠ get ids (get order (q : Int)) := by
  have hpb : p < order.size := by rw [h.length]; omega
  have hqb : q < order.size := by rwa [h.length]
  have he := List.pairwise_iff_getElem.mp h.sorted p q (by simpa using hpb) (by simpa using hqb) hpq
  have he' : KeyLT text true (get order (p : Int)) (get order (q : Int)) := by
    simpa [get, getElem!_pos, hpb, hqb] using he
  have hp := (get_lms_id ht hl (h.mem ht hl (q := (p : Int)) (by omega) (by unfold size; omega))).2.2
  have hq := (get_lms_id ht hl (h.mem ht hl (q := (q : Int)) (by omega) (by unfold size; omega))).2.2
  intro eq
  rw [eq, hq] at hp
  rw [hp] at he'
  exact he'.asymm he'

theorem name_lms_spec {text order lms ids : Array Int} {type : Array Bool}
    (input : HasSentinel text) (h : LmsOrder text lms order) (ht : Types text type 0)
    (hl : LmsPositions type lms ids (range 1 (size type))) (name : Int) (t : Nat) :
    ⦃fun c => ⌜c = t⌝⦄ cp.suffix_array_detail.name_lms text order lms ids name
    ⦃⇓ result c => ⌜result.1.size = lms.size ∧
      (∀ q : Nat, q < lms.size →
        get result.1 (get ids (get order (q : Int))) = (labelAt (nameKeys text order) q : Int)) ∧
      result.2 = (labelAt (nameKeys text order) (lms.size-1) : Int) ∧
      (c : Int) ≤ (t : Int) + 1 + 8 * lms.size + size text⌝⦄ := by
  let K := nameKeys text order
  have hEqual (q : Int) {Q : PostCond Bool PS} :
      ⦃fun c => ⌜0 < q ∧ q < size lms ∧ ∀ (b : Bool) (clock : Nat),
        ((b = true ↔ lmsChunk text (get order (q-1)) = lmsChunk text (get order q)) ∧
        (clock : Int) ≤ (c : Int) + 5 + lmsSpan lms (get ids (get order (q-1))).toNat) →
        (Q.1 b clock).down⌝⦄
      cp.suffix_array_detail.equal_lms text lms ids (get order (q-1)) (get order q) ⦃Q⦄ := by
    apply Triple.iff.mpr
    intro c hc
    exact (Triple.iff.mp (wp_of_triple (naming_comparison input h ht hl hc.1 hc.2.1))) c hc.2.2
  have hlen : (range 0 (size lms)).length = lms.size := by simp [size]
  have hset {r : Array Int} (hr : r.size = lms.size) {p : Nat} (hp : p < lms.size)
      (hn : ∀ q : Nat, q < p → get r (get ids (get order (q : Int))) = (labelAt K q : Int)) :
      ∀ q : Nat, q < p+1 →
        get (set r (get ids (get order (p : Int))) (labelAt K p : Int))
          (get ids (get order (q : Int))) = (labelAt K q : Int) := by
    have hpm := h.mem ht hl (q := (p : Int)) (by omega) (by unfold size; omega)
    obtain ⟨hpi, hpin, _⟩ := get_lms_id ht hl hpm
    intro q hq
    by_cases he : q = p
    · subst q
      exact get_set_at hpi (by simpa [size, hr] using hpin)
    · have hm := h.mem ht hl (q := (q : Int)) (by omega) (by unfold size; omega)
      rw [get_set_other hpi (by simpa [size, hr] using hpin)
        (get_lms_id ht hl hm).1 (naming_distinct_id h ht hl (by omega) hp)]
      exact hn q (by omega)
  mvcgen [cp.suffix_array_detail.name_lms, hEqual]
  case inv1 =>
    exact ⇓⟨xs, nm, r⟩ c => ⌜r.size = lms.size ∧
      (∀ q : Nat, q < xs.prefix.length →
        get r (get ids (get order (q : Int))) = (labelAt K q : Int)) ∧
      nm = (labelAt K (xs.prefix.length-1) : Int) ∧
      (c : Int) ≤ nameBudget order ids lms t xs.prefix.length⌝
  all_goals simp +zetaDelta [hlen] at *
  case vc1.step.isTrue =>
    rename_i pref cur suff cursor state _ _ c hinv _ _ _ _ hcur
    have hq : cur = (pref.length : Int) := by simpa using range_cursor cursor
    have hp : pref.length < lms.size := by
      have hc := range_prefix_length cursor
      change pref.length < (size lms - 0).toNat at hc
      simpa [size] using hc
    have hp0 : 0 < pref.length := by omega
    have hqo : pref.length < order.size := by rwa [h.length]
    have hprev : pref.length - 1 < order.size := by omega
    have hprior : ((pref.length - 1 : Nat) : Int) = cur - 1 := by omega
    have hnext : pref.length - 1 + 1 = pref.length := by omega
    have hlabels := label_succ (nameKeys text order) (pref.length-1)
    rw [nameKeys_get text order hprev, hnext, nameKeys_get text order hqo, hprior, ← hq] at hlabels
    have hcost := visitedSpans_step order ids lms hp0 (by omega : pref.length ≤ order.size)
    rw [hprior] at hcost
    have hs := lmsSpan_nonneg hl (get ids (get order (cur-1))).toNat
    have hbudget := hinv.2.2.2
    have he {nm : Int} {clock : Nat} (hnm : nm = (labelAt (nameKeys text order) pref.length : Int))
        (ht' : (clock : Int) ≤ (c : Int) + 1 + 5 + lmsSpan lms (get ids (get order (cur-1))).toNat) :
        state.2.size = lms.size ∧
          (∀ q < pref.length + 1, get (set state.2 (get ids (get order cur)) nm)
              (get ids order[q]!) = (labelAt (nameKeys text order) q : Int)) ∧
          nm = (labelAt (nameKeys text order) pref.length : Int) ∧
          (clock : Int) ≤ nameBudget order ids lms t (pref.length + 1) := by
      refine ⟨hinv.1, ?_, hnm, ?_⟩
      · rw [hnm, hq]
        exact hset hinv.1 hp hinv.2.1
      · unfold nameBudget at hbudget ⊢
        rw [hcost]
        omega
    refine ⟨hcur, by unfold size; omega, ?_, ?_⟩
    · intro clock hne hclock
      refine he ?_ hclock
      rw [hinv.2.2.1, hlabels, ite_eq_right hne]
      omega
    · intro clock heq hclock
      refine he ?_ hclock
      rw [hinv.2.2.1, hlabels, ite_eq_left heq]
      simp
  case vc2.step.isFalse =>
    rename_i pref cur suff cursor state _ _ c hinv _ _ _ _ hcur
    have hq : cur = (pref.length : Int) := by simpa using range_cursor cursor
    have hp : pref.length < lms.size := by
      have hc := range_prefix_length cursor
      change pref.length < (size lms - 0).toNat at hc
      simpa [size] using hc
    have hp0 : pref.length = 0 := by omega
    have hn : state.1 = (labelAt (nameKeys text order) pref.length : Int) := by
      rw [hinv.2.2.1, hp0]
    refine ⟨hinv.1, ?_, hn, ?_⟩
    · rw [hn, hq]
      exact hset hinv.1 hp hinv.2.1
    · have hc := hinv.2.2.2
      rw [hp0] at hc ⊢
      simp [nameBudget, visitedSpans] at hc ⊢
      omega
  case vc3.pre =>
    simp [replicate, size, nameBudget, visitedSpans, labelAt]
    omega
  case vc4.post.success =>
    rename_i _ _ _ _ r _ c hinv
    have hc := hinv.2.2.2
    have hb := visitedSpans_le h ht hl lms.size
    unfold nameBudget at hc
    exact ⟨hinv.1, hinv.2.1, hinv.2.2.1, by omega⟩
end Proofs.Cpp.SuffixArray
