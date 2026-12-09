/-! Aho-Corasick: suffix laws of the longest trie suffix and failure links, the labelled trie, and the
accumulation of visit counts through the failure tree. -/

namespace Proofs.AhoCorasickMath

def PrefixClosed {α : Type} (trie : List α → Prop) : Prop :=
  ∀ {xs ys}, xs <+: ys → trie ys → trie xs

def Longest {α : Type} (trie : List α → Prop) (text state : List α) : Prop :=
  trie state ∧ state <:+ text ∧ ∀ p, trie p → p <:+ text → p.length ≤ state.length

def Failure {α : Type} (trie : List α → Prop) (state link : List α) : Prop :=
  trie link ∧ link <:+ state ∧ link.length < state.length ∧
    ∀ p, trie p → p <:+ state → p.length < state.length → p.length ≤ link.length

theorem suffix_snoc {α : Type} {xs text : List α} {c : α}
    (h : xs <:+ text ++ [c]) (hn : xs ≠ []) :
    ∃ rest, xs = rest ++ [c] ∧ rest <:+ text := by
  obtain ⟨front, eq⟩ := h
  cases hx : xs.getLast? with
  | none => exact (hn (List.getLast?_eq_none_iff.mp hx)).elim
  | some last =>
    obtain ⟨rest, rfl⟩ := List.getLast?_eq_some_iff.mp hx
    have hc : last = c := List.singleton_suffix_append_singleton_iff.mp <|
      (List.suffix_append rest [last]).trans ⟨front, eq⟩
    subst last
    exact ⟨rest, rfl, List.suffix_append_self_iff.mp ⟨front, eq⟩⟩

theorem longest_unique {α : Type} {trie : List α → Prop} {text a b : List α}
    (ha : Longest trie text a) (hb : Longest trie text b) : a = b := by
  have le := hb.2.2 a ha.1 ha.2.1
  have ge := ha.2.2 b hb.1 hb.2.1
  exact (List.suffix_of_suffix_length_le ha.2.1 hb.2.1 le).eq_of_length (Nat.le_antisymm le ge)

/-- After reading a symbol, only the longest suffix already in the trie is needed. -/
theorem advance_suffix {α : Type} {trie : List α → Prop} {text state p : List α} {c : α}
    (closed : PrefixClosed trie) (best : Longest trie text state) (hp : trie p) :
    p <:+ text ++ [c] ↔ p <:+ state ++ [c] := by
  constructor
  · intro h
    by_cases hn : p = []
    · simp [hn]
    · obtain ⟨rest, rfl, suffix⟩ := suffix_snoc h hn
      have hr : trie rest := closed (List.prefix_append rest [c]) hp
      have hs := List.suffix_of_suffix_length_le suffix best.2.1 (best.2.2 rest hr suffix)
      exact List.suffix_append_self_iff.mpr hs
  · intro h
    exact h.trans (List.suffix_append_self_iff.mpr best.2.1)

/-- The child's failure target is found by taking the incoming symbol from the parent's failure state. -/
theorem failure_candidates {α : Type} {trie : List α → Prop} {parent link p : List α} {c : α}
    (closed : PrefixClosed trie) (failure : Failure trie parent link) (hp : trie p) :
    (p <:+ parent ++ [c] ∧ p.length < (parent ++ [c]).length) ↔
      p <:+ link ++ [c] := by
  constructor
  · rintro ⟨h, short⟩
    by_cases hn : p = []
    · simp [hn]
    · obtain ⟨rest, rfl, suffix⟩ := suffix_snoc h hn
      have hr : trie rest := closed (List.prefix_append rest [c]) hp
      have hl : rest.length < parent.length := by simpa using short
      have hs := List.suffix_of_suffix_length_le suffix failure.2.1 (failure.2.2.2 rest hr suffix hl)
      exact List.suffix_append_self_iff.mpr hs
  · intro h
    have le := h.length_le
    have lt := failure.2.2.1
    simp only [List.length_append, List.length_singleton] at le ⊢
    exact ⟨h.trans (List.suffix_append_self_iff.mpr failure.2.1), by omega⟩

theorem failure_child {α : Type} {trie : List α → Prop} {parent link childLink : List α} {c : α}
    (closed : PrefixClosed trie) (failure : Failure trie parent link)
    (transition : Longest trie (link ++ [c]) childLink) : Failure trie (parent ++ [c]) childLink := by
  have sufficient := (failure_candidates closed failure transition.1).mpr transition.2.1
  exact ⟨transition.1, sufficient.1, sufficient.2, fun p hp h hshort =>
    transition.2.2 p hp ((failure_candidates closed failure hp).mp ⟨h, hshort⟩)⟩

def TriePrefix {α : Type} (patterns : List (List α)) (p : List α) : Prop :=
  p = [] ∨ ∃ word ∈ patterns, p <+: word

theorem triePrefix_closed {α : Type} (patterns : List (List α)) :
    PrefixClosed (TriePrefix patterns) := by
  intro xs ys suffix hp
  rcases hp with rfl | ⟨word, mem, pre⟩
  · exact Or.inl (by simpa using suffix)
  · exact Or.inr ⟨word, mem, suffix.trans pre⟩

theorem failure_outputs {α : Type} {trie : List α → Prop} {state link p : List α}
    (failure : Failure trie state link) (hp : trie p) :
    p <:+ state ↔ p = state ∨ p <:+ link := by
  constructor
  · intro h
    by_cases same : p.length = state.length
    · exact Or.inl (h.eq_of_length same)
    · have le := h.length_le
      have hlt : p.length < state.length := by omega
      exact Or.inr (List.suffix_of_suffix_length_le h failure.2.1 (failure.2.2.2 p hp h hlt))
  · rintro (rfl | h)
    · exact ⟨[], by simp⟩
    · exact h.trans failure.2.1

theorem longest_append {α : Type} {trie : List α → Prop} {text state next : List α} {c : α}
    (closed : PrefixClosed trie) (best : Longest trie text state)
    (trans : Longest trie (state ++ [c]) next) :
    Longest trie (text ++ [c]) next := by
  refine ⟨trans.1, (advance_suffix closed best trans.1).mpr trans.2.1, ?_⟩
  intro p hp h
  exact trans.2.2 p hp ((advance_suffix closed best hp).mp h)

theorem scan_spec {α : Type} {trie : List α → Prop} (closed : PrefixClosed trie)
    (step : List α → α → List α)
    (valid : ∀ state c, trie state → Longest trie (state ++ [c]) (step state c))
    (text : List α) {previous state : List α} (best : Longest trie previous state) :
    Longest trie (previous ++ text) (text.foldl step state) := by
  induction text generalizing previous state with
  | nil => simpa using best
  | cons c cs ih =>
    have next := longest_append closed best (valid state c best.1)
    simpa only [List.foldl_cons, List.append_assoc, List.singleton_append] using ih next

/-- Testing terminal states on the failure chain yields exactly the matching patterns. -/
theorem output_at_position {α : Type} {trie : List α → Prop} {text state p : List α}
    (best : Longest trie text state) (hp : trie p) :
    p <:+ text ↔ p <:+ state := by
  constructor
  · intro h
    exact List.suffix_of_suffix_length_le h best.2.1 (best.2.2 p hp h)
  · intro h
    exact h.trans best.2.1

theorem root_longest {α : Type} {trie : List α → Prop} (root : trie []) :
    Longest trie [] [] :=
  ⟨root, List.nil_suffix, fun p _ suffix => by simpa using suffix.length_le⟩

theorem child_transition {α : Type} {trie : List α → Prop} {state : List α} {c : α}
    (child : trie (state ++ [c])) : Longest trie (state ++ [c]) (state ++ [c]) :=
  ⟨child, ⟨[], by simp⟩, fun p _ suffix => suffix.length_le⟩

theorem missing_child_transition {α : Type} {trie : List α → Prop}
    {parent link next : List α} {c : α} (closed : PrefixClosed trie)
    (failure : Failure trie parent link) (missing : ¬ trie (parent ++ [c]))
    (fallback : Longest trie (link ++ [c]) next) :
    Longest trie (parent ++ [c]) next := by
  refine ⟨fallback.1, ((failure_candidates closed failure fallback.1).mpr fallback.2.1).1, ?_⟩
  intro p hp suffix
  have le := suffix.length_le
  have neq : p.length ≠ (parent ++ [c]).length :=
    fun h => missing (suffix.eq_of_length h ▸ hp)
  exact fallback.2.2 p hp ((failure_candidates closed failure hp).mp ⟨suffix, by omega⟩)

theorem missing_root_transition {α : Type} {trie : List α → Prop} {c : α}
    (root : trie []) (missing : ¬ trie [c]) : Longest trie [c] [] := by
  refine ⟨root, List.nil_suffix, ?_⟩
  intro p hp suffix
  have le := suffix.length_le
  have hn : p.length ≠ 1 := by
    intro h
    exact missing (suffix.eq_of_length (by simpa using h) ▸ hp)
  simp only [List.length_singleton] at le
  simp only [List.length_nil]
  omega


/-! Counting occurrences through the failure tree: the states of the scan, and the accumulation of visit
counts in the reverse BFS order. -/


/-- The labelled automaton: nodes `0..N-1` with distinct labels, root `0` labelled `[]`. -/
structure Nodes (N : Nat) (lab : Nat → List Int) : Prop where
  pos : 0 < N
  root : lab 0 = []
  inj : ∀ u < N, ∀ v < N, lab u = lab v → u = v

def Trie (N : Nat) (lab : Nat → List Int) (w : List Int) : Prop := ∃ v < N, lab v = w

/-- `f` is the failure function: every non-root node links to the longest proper trie suffix. -/
def FailOk (N : Nat) (lab : Nat → List Int) (f : Nat → Nat) : Prop :=
  ∀ u < N, u ≠ 0 → f u < N ∧ Failure (Trie N lab) (lab u) (lab (f u))

/-- `ord` lists the nodes once each, root first, in non-decreasing label length. -/
structure OrderOk (N : Nat) (lab : Nat → List Int) (ord : Nat → Nat) : Prop where
  lt : ∀ q < N, ord q < N
  onto : ∀ t < N, ∃ q < N, ord q = t
  inj : ∀ p < N, ∀ q < N, ord p = ord q → p = q
  first : ord 0 = 0
  sorted : ∀ p q, p ≤ q → q < N → (lab (ord p)).length ≤ (lab (ord q)).length

theorem nonroot_of_long {N : Nat} {lab : Nat → List Int} (h : Nodes N lab) {x : Nat}
    (hx : lab x ≠ []) : x ≠ 0 := by
  rintro rfl; exact hx h.root

/-- Below a proper trie suffix `u` of `x`, the failure chain from `x` passes through a child of `u`. -/
theorem chain_child {N : Nat} {lab : Nat → List Int} {f : Nat → Nat} (h : Nodes N lab) (hf : FailOk N lab f) :
    ∀ (n x : Nat), (lab x).length ≤ n → x < N → ∀ u < N, lab u <:+ lab x → (lab u).length < (lab x).length →
      ∃ t < N, t ≠ 0 ∧ f t = u ∧ lab t <:+ lab x := by
  intro n
  induction n with
  | zero => intro x hn _ u _ _ hl; omega
  | succ n ih =>
    intro x hn hx u hu hs hl
    have x0 : x ≠ 0 := nonroot_of_long h (by intro e; rw [e] at hl; simp at hl)
    obtain ⟨hfx, fl⟩ := hf x hx x0
    have hle := fl.2.2.2 (lab u) ⟨u, hu, rfl⟩ hs hl
    have hsuf : lab u <:+ lab (f x) := List.suffix_of_suffix_length_le hs fl.2.1 hle
    by_cases e : (lab u).length = (lab (f x)).length
    · have := h.inj u hu (f x) hfx (hsuf.eq_of_length e)
      exact ⟨x, hx, x0, this.symm, List.suffix_refl _⟩
    · obtain ⟨t, ht, t0, eq, ts⟩ := ih (f x) (by have := fl.2.2.1; omega) hfx u hu hsuf (by omega)
      exact ⟨t, ht, t0, eq, ts.trans fl.2.1⟩

/-- Two children of the same node that are both suffixes of one word coincide. -/
theorem children_unique {N : Nat} {lab : Nat → List Int} {f : Nat → Nat} (h : Nodes N lab) (hf : FailOk N lab f)
    {t₁ t₂ : Nat} {w : List Int} (h₁ : t₁ < N) (h₂ : t₂ < N) (n₁ : t₁ ≠ 0) (n₂ : t₂ ≠ 0) (same : f t₁ = f t₂)
    (s₁ : lab t₁ <:+ w) (s₂ : lab t₂ <:+ w) : t₁ = t₂ := by
  have key : ∀ a b, a < N → b < N → a ≠ 0 → b ≠ 0 → f a = f b → lab a <:+ w → lab b <:+ w →
      (lab a).length ≤ (lab b).length → a = b := by
    intro a b ha hb na nb fab sa sb le
    have ab : lab a <:+ lab b := List.suffix_of_suffix_length_le sa sb le
    by_cases e : (lab a).length = (lab b).length
    · exact h.inj a ha b hb (ab.eq_of_length e)
    · obtain ⟨-, fa⟩ := hf a ha na
      obtain ⟨-, fb⟩ := hf b hb nb
      have := fb.2.2.2 (lab a) ⟨a, ha, rfl⟩ ab (by omega)
      rw [← fab] at this
      have := fa.2.2.1
      omega
  rcases Nat.le_total (lab t₁).length (lab t₂).length with le | le
  · exact key t₁ t₂ h₁ h₂ n₁ n₂ same s₁ s₂ le
  · exact (key t₂ t₁ h₂ h₁ n₂ n₁ same.symm s₂ s₁ le).symm

/-- The accumulation predicate after the positions `i..N-1` of the order have been pushed to their parents. -/
def Below (N : Nat) (lab : Nat → List Int) (f ord : Nat → Nat) (i s x : Nat) : Prop :=
  x = s ∨ ∃ q, i ≤ q ∧ q < N ∧ ord q ≠ 0 ∧ f (ord q) = s ∧ lab (ord q) <:+ lab x

noncomputable instance (N : Nat) (lab : Nat → List Int) (f ord : Nat → Nat) (i s x : Nat) :
    Decidable (Below N lab f ord i s x) := by unfold Below; exact Classical.propDecidable _

theorem below_iff {N : Nat} {lab : Nat → List Int} {f ord : Nat → Nat} (h : Nodes N lab) (hf : FailOk N lab f)
    (ho : OrderOk N lab ord) {i : Nat} (hi : i < N) {x : Nat} (hx : x < N) :
    Below N lab f ord (i + 1) (ord i) x ↔ lab (ord i) <:+ lab x := by
  constructor
  · rintro (rfl | ⟨q, -, hq, q0, fq, sq⟩)
    · exact List.suffix_refl _
    · obtain ⟨-, fl⟩ := hf (ord q) (ho.lt q hq) q0
      rw [fq] at fl
      exact fl.2.1.trans sq
  · intro s
    by_cases e : (lab (ord i)).length = (lab x).length
    · exact Or.inl (h.inj x hx (ord i) (ho.lt i hi) (s.eq_of_length e).symm)
    · obtain ⟨t, ht, t0, ft, ts⟩ := chain_child h hf _ x (Nat.le_refl _) hx (ord i) (ho.lt i hi) s
        (by have := s.length_le; omega)
      obtain ⟨q, hq, rfl⟩ := ho.onto t ht
      refine Or.inr ⟨q, ?_, hq, t0, ft, ts⟩
      apply Classical.byContradiction; intro hlt
      have := ho.sorted q i (by omega) hi
      obtain ⟨-, fl⟩ := hf (ord q) ht t0
      rw [ft] at fl
      have := fl.2.2.1
      omega

theorem below_root {N : Nat} {lab : Nat → List Int} {f ord : Nat → Nat} (h : Nodes N lab) (hf : FailOk N lab f)
    (ho : OrderOk N lab ord) {s x : Nat} (hs : s < N) (hx : x < N) :
    Below N lab f ord 1 s x ↔ lab s <:+ lab x := by
  constructor
  · rintro (rfl | ⟨q, -, hq, q0, fq, sq⟩)
    · exact List.suffix_refl _
    · obtain ⟨-, fl⟩ := hf (ord q) (ho.lt q hq) q0
      rw [fq] at fl
      exact fl.2.1.trans sq
  · intro sx
    by_cases e : (lab s).length = (lab x).length
    · exact Or.inl (h.inj x hx s hs (sx.eq_of_length e).symm)
    · obtain ⟨t, ht, t0, ft, ts⟩ := chain_child h hf _ x (Nat.le_refl _) hx s hs sx (by have := sx.length_le; omega)
      obtain ⟨q, hq, rfl⟩ := ho.onto t ht
      refine Or.inr ⟨q, ?_, hq, t0, ft, ts⟩
      apply Classical.byContradiction; intro q0'
      have : q = 0 := by omega
      exact t0 (by rw [this, ho.first])

/-- Pushing position `i` to its parent: the count of the parent gains exactly the words below `ord i`. -/
theorem below_step {N : Nat} {lab : Nat → List Int} {f ord : Nat → Nat} (h : Nodes N lab) (hf : FailOk N lab f)
    (ho : OrderOk N lab ord) {i : Nat} (hi0 : 0 < i) (hi : i < N) {s x : Nat} (hx : x < N) :
    Below N lab f ord i s x ↔
      (Below N lab f ord (i + 1) s x ∨ (s = f (ord i) ∧ Below N lab f ord (i + 1) (ord i) x)) := by
  have u0 : ord i ≠ 0 := fun e => by
    have := ho.inj i hi 0 h.pos (by rw [e, ho.first]); omega
  constructor
  · rintro (rfl | ⟨q, hq1, hq, q0, fq, sq⟩)
    · exact Or.inl (Or.inl rfl)
    · by_cases e : q = i
      · subst e
        exact Or.inr ⟨fq.symm, (below_iff h hf ho hi hx).mpr sq⟩
      · exact Or.inl (Or.inr ⟨q, by omega, hq, q0, fq, sq⟩)
  · rintro (b | ⟨rfl, b⟩)
    · rcases b with rfl | ⟨q, hq1, hq, q0, fq, sq⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨q, by omega, hq, q0, fq, sq⟩
    · exact Or.inr ⟨i, (Nat.le_refl _), hi, u0, rfl, (below_iff h hf ho hi hx).mp b⟩

/-- The two parts of `below_step` are disjoint. -/
theorem below_disjoint {N : Nat} {lab : Nat → List Int} {f ord : Nat → Nat} (h : Nodes N lab)
    (hf : FailOk N lab f) (ho : OrderOk N lab ord) {i : Nat} (hi0 : 0 < i) (hi : i < N) {x : Nat} (hx : x < N) :
    ¬ (Below N lab f ord (i + 1) (f (ord i)) x ∧ Below N lab f ord (i + 1) (ord i) x) := by
  have u0 : ord i ≠ 0 := fun e => by
    have := ho.inj i hi 0 h.pos (by rw [e, ho.first]); omega
  obtain ⟨hfu, fl⟩ := hf (ord i) (ho.lt i hi) u0
  rintro ⟨b₁, b₂⟩
  have su := (below_iff h hf ho hi hx).mp b₂
  rcases b₁ with rfl | ⟨q, hq1, hq, q0, fq, sq⟩
  · have := su.length_le; have := fl.2.2.1; omega
  · have := children_unique h hf (ho.lt q hq) (ho.lt i hi) q0 u0 fq sq su
    have := ho.inj q hq i hi this
    omega

theorem countP_or_disjoint {α : Type} (l : List α) (p q : α → Prop) [DecidablePred p] [DecidablePred q]
    (d : ∀ a ∈ l, ¬ (p a ∧ q a)) :
    l.countP (fun a => decide (p a ∨ q a)) = l.countP (fun a => decide (p a)) + l.countP (fun a => decide (q a)) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have da := d a (by simp)
    have ih' := ih (fun b hb => d b (by simp [hb]))
    simp only [List.countP_cons, ih']
    by_cases pa : p a <;> by_cases qa : q a <;> simp_all <;> omega

end Proofs.AhoCorasickMath
