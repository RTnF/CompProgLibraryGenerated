import Mathlib.Data.List.Lex
import Mathlib.Data.List.Rotate
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring

/-! # Lyndon words and rotations (the mathematics of `cp::lyndon_factorization`)

`g` is the sequence. `Duval i k d`: the state of Duval's algorithm, `g [i, k + d)` is a power of the Lyndon word
`g [i, i + d)` and a proper prefix of it. `Fact s ws`: `ws` is the Lyndon factorization of `s`. `IsMinRot s r`: the least
rotation of `s` starts at `r`. -/

namespace Proofs.Math.Lyndon

variable {T : Type} [LinearOrder T]

/-- A Lyndon word is less than all its proper suffixes. -/
def Lyndon (w : List T) : Prop := w ≠ [] ∧ ∀ r, 0 < r → r < w.length → w < w.drop r

/-- The Lyndon factorization. -/
structure Fact (s : List T) (ws : List (List T)) : Prop where
  eq : ws.flatten = s
  ly : ∀ w ∈ ws, Lyndon w
  dec : ws.Pairwise (fun a b => b ≤ a)

/-- The start positions of the words, from `p`. -/
def starts : Nat → List (List T) → List Int
  | _, [] => []
  | p, w :: ws => (p : Int) :: starts (p + w.length) ws

theorem starts_snoc (ws : List (List T)) (w : List T) : ∀ p : Nat,
    starts p (ws ++ [w]) = starts p ws ++ [((p + ws.flatten.length : Nat) : Int)] := by
  induction ws with
  | nil => intro p; simp [starts]
  | cons v ws ih =>
    intro p
    simp only [List.cons_append, starts, ih, List.flatten_cons, List.length_append]
    simp [Nat.add_assoc]

theorem lt_of_mismatch [Inhabited T] : ∀ (y : Nat) (l l' : List T), y < l.length → y < l'.length →
    (∀ x < y, l[x]! = l'[x]!) → l[y]! < l'[y]! → l < l' := by
  intro y
  induction y with
  | zero =>
    intro l l' h h' _ hl
    cases l with
    | nil => simp at h
    | cons a l =>
      cases l' with
      | nil => simp at h'
      | cons b l' => exact List.Lex.rel (by simpa using hl)
  | succ y ih =>
    intro l l' h h' he hl
    cases l with
    | nil => simp at h
    | cons a l =>
      cases l' with
      | nil => simp at h'
      | cons b l' =>
        have e : a = b := by simpa using he 0 (by omega)
        subst e
        exact List.Lex.cons (ih l l' (by simpa using h) (by simpa using h')
          (fun x hx => by simpa using he (x + 1) (by omega)) (by simpa using hl))

theorem prefix_le (l t : List T) : l ≤ l ++ t := by
  refine le_of_not_gt fun h => ?_
  induction l with
  | nil => cases h
  | cons a l ih =>
    cases h with
    | cons h => exact ih h
    | rel h => exact lt_irrefl _ h

/-! ## Duval's algorithm -/

/-- The word `g [i, i + d)` is less than its proper suffixes, with a mismatch in the word. -/
def LynI (g : Nat → T) (i d : Nat) : Prop :=
  ∀ r, 0 < r → r < d → ∃ y, r + y < d ∧ (∀ x < y, g (i + x) = g (i + r + x)) ∧ g (i + y) < g (i + r + y)

structure Duval (g : Nat → T) (i k d : Nat) : Prop where
  ik : i ≤ k
  d0 : 0 < d
  per : ∀ x, i ≤ x → x < k → g x = g (x + d)
  ly : LynI g i d

variable {g : Nat → T} {i k d : Nat}

theorem Duval.init (g : Nat → T) (i : Nat) : Duval g i i 1 :=
  ⟨Nat.le_refl i, Nat.one_pos, fun x h1 h2 => by omega, fun r h1 h2 => by omega⟩

theorem Duval.eq (h : Duval g i k d) (he : g k = g (k + d)) : Duval g i (k + 1) d :=
  ⟨by have := h.ik; omega, h.d0, fun x h1 h2 => by
    by_cases c : x = k
    · rw [c, he]
    · exact h.per x h1 (by omega), h.ly⟩

/-- The period. -/
theorem Duval.mod (h : Duval g i k d) (x : Nat) (hx : i + x < k + d) : g (i + x) = g (i + x % d) := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    have := h.d0
    by_cases c : x < d
    · rw [Nat.mod_eq_of_lt c]
    · have h1 := h.per (i + (x - d)) (by omega) (by omega)
      rw [show i + (x - d) + d = i + x by omega] at h1
      rw [← h1, ih (x - d) (by omega) (by omega), Nat.mod_eq_sub_mod (by omega : d ≤ x)]

theorem Duval.last (h : Duval g i k d) : g k = g (i + (k + d - i) % d) := by
  have := h.ik
  have := h.d0
  have e := h.mod (k - i) (by omega)
  rw [show i + (k - i) = k by omega] at e
  rw [e, show k + d - i = k - i + d by omega, Nat.add_mod_right]

theorem Duval.grow (h : Duval g i k d) (hl : g k < g (k + d)) : Duval g i i (k + d + 1 - i) := by
  have hik := h.ik
  have hd := h.d0
  refine ⟨Nat.le_refl i, by omega, fun x h1 h2 => by omega, fun r h1 h2 => ?_⟩
  have hlast := h.last
  obtain ⟨N, hN⟩ : ∃ N, N = k + d - i := ⟨_, rfl⟩
  rw [← hN] at hlast
  have hm : r % d < d := Nat.mod_lt _ hd
  have hdm := Nat.div_add_mod r d
  by_cases c : r % d = 0
  · refine ⟨N - r, by omega, fun x hx => ?_, ?_⟩
    · rw [h.mod x (by omega), show i + r + x = i + (r + x) by omega, h.mod (r + x) (by omega)]
      rw [Nat.add_mod r x, c, Nat.zero_add, Nat.mod_mod]
    · rw [show i + r + (N - r) = k + d by omega, h.mod (N - r) (by omega)]
      have : (N - r) % d = N % d := by
        conv_rhs => rw [show N = (N - r) + r by omega, Nat.add_mod, c, Nat.add_zero, Nat.mod_mod]
      rw [this, ← hlast]; exact hl
  · obtain ⟨y, y1, y2, y3⟩ := h.ly (r % d) (by omega) hm
    have hmod : ∀ x, x ≤ y → (r + x) % d = r % d + x := fun x hx => by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (show x < d by omega), Nat.mod_eq_of_lt (by omega)]
    by_cases c2 : r + y < N
    · refine ⟨y, by omega, fun x hx => ?_, ?_⟩
      · rw [y2 x hx, show i + r + x = i + (r + x) by omega, h.mod (r + x) (by omega), hmod x (by omega), Nat.add_assoc]
      · rw [show i + r + y = i + (r + y) by omega, h.mod (r + y) (by omega), hmod y (by omega), ← Nat.add_assoc]
        exact y3
    · refine ⟨N - r, by omega, fun x hx => ?_, ?_⟩
      · rw [y2 x (by omega), show i + r + x = i + (r + x) by omega, h.mod (r + x) (by omega), hmod x (by omega), Nat.add_assoc]
      · rw [show i + r + (N - r) = k + d by omega]
        have e1 : N % d = r % d + (N - r) := by
          rw [← hmod (N - r) (by omega)]; congr 1; omega
        have e2 : g (i + (N - r)) ≤ g (i + r % d + (N - r)) := by
          by_cases c3 : N - r = y
          · rw [c3]; exact le_of_lt y3
          · exact le_of_eq (y2 _ (by omega))
        refine lt_of_le_of_lt e2 ?_
        rw [Nat.add_assoc, ← e1, ← hlast]; exact hl

/-! ## The words -/

/-- The word `[i, i + d)`. -/
def word (s : List T) (i d : Nat) : List T := (s.drop i).take d

theorem word_length (s : List T) (i d : Nat) (h : i + d ≤ s.length) : (word s i d).length = d := by
  unfold word; simp; omega

theorem word_get [Inhabited T] (s : List T) (i d x : Nat) (h : i + d ≤ s.length) (hx : x < d) : (word s i d)[x]! = s[i + x]! := by
  rw [getElem!_pos _ x (by rw [word_length s i d h]; exact hx), getElem!_pos s (i + x) (by omega)]
  simp [word]

theorem take_word (s : List T) (i d : Nat) : s.take i ++ word s i d = s.take (i + d) := by
  unfold word; rw [List.take_add]

theorem word_ext [Inhabited T] (s : List T) (i j d : Nat) (hi : i + d ≤ s.length) (hj : j + d ≤ s.length)
    (h : ∀ x < d, s[i + x]! = s[j + x]!) : word s i d = word s j d := by
  apply List.ext_getElem
  · rw [word_length s i d hi, word_length s j d hj]
  · intro x h1 h2
    have hx : x < d := by rwa [word_length s i d hi] at h1
    have := h x hx
    rw [← word_get s i d x hi hx, ← word_get s j d x hj hx, getElem!_pos _ x h1, getElem!_pos _ x h2] at this
    exact this

theorem Duval.lyndon [Inhabited T] {s : List T} (h : Duval (fun x => s[x]!) i k d) (hn : k + d ≤ s.length) : Lyndon (word s i d) := by
  have hik := h.ik
  have hd := h.d0
  have hl := word_length s i d (by omega)
  refine ⟨fun e => by rw [e] at hl; simp at hl; omega, fun r h1 h2 => ?_⟩
  rw [hl] at h2
  obtain ⟨y, y1, y2, y3⟩ := h.ly r h1 h2
  have e : ∀ x, r + x < d → ((word s i d).drop r)[x]! = s[i + r + x]! := fun x hx => by
    rw [getElem!_pos _ x (by rw [List.length_drop, hl]; omega), List.getElem_drop]
    rw [← getElem!_pos (word s i d) (r + x) (by rw [hl]; exact hx), word_get s i d (r + x) (by omega) hx, Nat.add_assoc]
  refine lt_of_mismatch y _ _ (by rw [hl]; omega) (by rw [List.length_drop, hl]; omega) (fun x hx => ?_) ?_
  · rw [e x (by omega), word_get s i d x (by omega) (by omega)]; exact y2 x hx
  · rw [e y y1, word_get s i d y (by omega) (by omega)]; exact y3

/-- The copies of the word. -/
theorem Duval.copy [Inhabited T] {s : List T} (h : Duval (fun x => s[x]!) i k d) (hn : k + d ≤ s.length) (a : Nat)
    (ha : i + a * d ≤ k) : word s (i + a * d) d = word s i d := by
  have hd := h.d0
  refine word_ext s _ _ d (by omega) (by have := h.ik; omega) fun x hx => ?_
  have := h.mod (a * d + x) (by omega)
  rw [show a * d + x = x + d * a by rw [Nat.mul_comm, Nat.add_comm], Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx] at this
  rw [← this]
  show s[_]! = s[_]!
  congr 1; rw [Nat.mul_comm d a]; omega

/-- The next words are at most the word. -/
theorem Duval.bound [Inhabited T] {s : List T} (h : Duval (fun x => s[x]!) i k d) (hn : k + d ≤ s.length)
    (he : k + d = s.length ∨ s[k + d]! < s[k]!) (a : Nat) (ha : k < i + a * d) (ha' : i + a * d ≤ k + d) (z : Nat) :
    word s (i + a * d) z ≤ word s i d := by
  have hd := h.d0
  have hik := h.ik
  have hl := word_length s i d (by omega)
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = k + d - (i + a * d) := ⟨_, rfl⟩
  have hρd : ρ < d := by omega
  have hmod : (k + d - i) % d = ρ := by
    rw [show k + d - i = ρ + d * a by rw [Nat.mul_comm d a]; omega, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hρd]
  have hlast := h.last
  rw [hmod] at hlast
  have hper : ∀ x < ρ, s[i + a * d + x]! = s[i + x]! := fun x hx => by
    have := h.mod (a * d + x) (by omega)
    rw [show a * d + x = x + d * a by rw [Nat.mul_comm, Nat.add_comm], Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : x < d)] at this
    rw [← this]
    show s[_]! = s[_]!
    congr 1; rw [Nat.mul_comm d a]; omega
  have short : ∀ z ≤ ρ, word s (i + a * d) z ≤ word s i d := fun z hz => by
    have e : word s (i + a * d) z = word s i z := word_ext s _ _ z (by omega) (by omega) fun x hx => hper x (by omega)
    have e2 : word s i d = word s i z ++ (word s i d).drop z := by
      conv_lhs => rw [← List.take_append_drop z (word s i d)]
      congr 1
      unfold word; rw [List.take_take, Nat.min_eq_left (by omega)]
    rw [e, e2]; exact prefix_le _ _
  by_cases c : z ≤ ρ
  · exact short z c
  · rcases he with he | he
    · have : word s (i + a * d) z = word s (i + a * d) ρ := by
        unfold word
        rw [List.take_of_length_le (by simp; omega), List.take_of_length_le (by simp; omega)]
      rw [this]; exact short ρ (Nat.le_refl _)
    · by_cases hc : k + d < s.length
      · refine le_of_lt (lt_of_mismatch ρ _ _ (by unfold word; simp; omega) (by omega) (fun x hx => ?_) ?_)
        · rw [word_get s i d x (by omega) (by omega), ← hper x hx]
          rw [getElem!_pos _ x (by unfold word; simp; omega), getElem!_pos s (i + a * d + x) (by omega)]
          simp [word]
        · rw [word_get s i d ρ (by omega) (by omega)]
          rw [getElem!_pos _ ρ (by unfold word; simp; omega)]
          have e1 : (word s (i + a * d) z)[ρ]'(by unfold word; simp; omega) = s[k + d]! := by
            rw [getElem!_pos s (k + d) hc]
            simp only [word, List.getElem_take, List.getElem_drop]
            congr 1; omega
          rw [e1]
          have hlast : s[k]! = s[i + ρ]! := hlast
          rw [← hlast]; exact he
      · have : word s (i + a * d) z = word s (i + a * d) ρ := by
          unfold word
          rw [List.take_of_length_le (by simp; omega), List.take_of_length_le (by simp; omega)]
        rw [this]; exact short ρ (Nat.le_refl _)

/-- The state of the factorization: the words of the first `i` elements, and the following words are not greater. -/
structure Part (s : List T) (i : Nat) (ws : List (List T)) : Prop where
  ft : Fact (s.take i) ws
  nx : ∀ w ∈ ws, ∀ z, word s i z ≤ w

theorem Part.init (s : List T) : Part s 0 [] := ⟨⟨by simp, by simp, List.Pairwise.nil⟩, by simp⟩

/-- The words of the last copies. -/
theorem Part.step [Inhabited T] {s : List T} {ws : List (List T)} (h : Part s i ws) (hD : Duval (fun x => s[x]!) i k d)
    (hn : k + d ≤ s.length) (he : k + d = s.length ∨ s[k + d]! < s[k]!) (a : Nat) (ha : k < i + a * d) (ha' : i + a * d ≤ k + d) :
    Part s (i + a * d) (ws ++ List.replicate a (word s i d)) := by
  have hf : ∀ a, i + a * d ≤ k + d → (List.replicate a (word s i d)).flatten = word s i (a * d) := fun a => by
    induction a with
    | zero => intro _; simp [word]
    | succ a ih =>
      intro h'
      rw [Nat.add_mul, Nat.one_mul] at h' ⊢
      rw [List.replicate_succ', List.flatten_append, ih (by omega)]
      have := hD.copy hn a (by omega)
      rw [← this]
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
      unfold word
      rw [List.take_add, List.drop_drop]
  refine ⟨⟨?_, fun w hw => ?_, ?_⟩, fun w hw z => ?_⟩
  · rw [List.flatten_append, h.ft.eq, hf a ha', take_word]
  · rcases List.mem_append.mp hw with hw | hw
    · exact h.ft.ly w hw
    · rw [List.eq_of_mem_replicate hw]; exact hD.lyndon hn
  · rw [List.pairwise_append]
    refine ⟨h.ft.dec, List.pairwise_replicate.mpr (Or.inr (le_refl _)), fun x hx y hy => ?_⟩
    rw [List.eq_of_mem_replicate hy]; exact h.nx x hx d
  · have hb := hD.bound hn he a ha ha' z
    rcases List.mem_append.mp hw with hw | hw
    · exact hb.trans (h.nx w hw d)
    · rw [List.eq_of_mem_replicate hw]; exact hb

/-! ## The least rotation -/

/-- The least rotation of `s` starts at `r`, and `r` is the first such start. -/
def IsMinRot (s : List T) (r : Nat) : Prop :=
  r < s.length ∧ (∀ p, p < s.length → s.rotate r ≤ s.rotate p) ∧ ∀ p < r, s.rotate r < s.rotate p

/-- There is a smaller rotation. -/
def Dead (s : List T) (q : Nat) : Prop := ∃ p, s.rotate p < s.rotate q

theorem rot_lt [Inhabited T] {s : List T} {p q y : Nat} (hy : y < s.length) (h : ∀ x < y, s[(p + x) % s.length]! = s[(q + x) % s.length]!)
    (hl : s[(p + y) % s.length]! < s[(q + y) % s.length]!) : s.rotate p < s.rotate q := by
  have e : ∀ p x, x < s.length → (s.rotate p)[x]! = s[(p + x) % s.length]! := fun p x hx => by
    rw [getElem!_pos _ x (by simpa using hx), List.getElem_rotate, getElem!_pos s _ (Nat.mod_lt _ (by omega))]
    simp [Nat.add_comm]
  refine lt_of_mismatch y _ _ (by simpa using hy) (by simpa using hy) (fun x hx => ?_) ?_
  · rw [e p x (by omega), e q x (by omega)]; exact h x hx
  · rw [e p y hy, e q y hy]; exact hl

theorem dead_of [Inhabited T] {s : List T} {i j k t : Nat} (hk : k < s.length) (h : ∀ x < k, s[(i + x) % s.length]! = s[(j + x) % s.length]!)
    (hl : s[(i + k) % s.length]! < s[(j + k) % s.length]!) (ht : t ≤ k) : Dead s (j + t) :=
  ⟨i + t, rot_lt (y := k - t) (by omega) (fun x hx => by rw [Nat.add_assoc, Nat.add_assoc]; exact h (t + x) (by omega))
    (by rw [show i + t + (k - t) = i + k by omega, show j + t + (k - t) = j + k by omega]; exact hl)⟩

theorem rot_eq [Inhabited T] {s : List T} {p q : Nat} (h : ∀ x < s.length, s[(p + x) % s.length]! = s[(q + x) % s.length]!) :
    s.rotate p = s.rotate q := by
  apply List.ext_getElem
  · simp
  · intro x h1 h2
    have hx : x < s.length := by simpa using h1
    have := h x hx
    rw [getElem!_pos s _ (Nat.mod_lt _ (by omega)), getElem!_pos s _ (Nat.mod_lt _ (by omega))] at this
    rw [List.getElem_rotate, List.getElem_rotate]
    simpa [Nat.add_comm] using this

/-- The state: the starts before `b` are out, except `a`. -/
theorem min_rot [Inhabited T] {s : List T} {a b : Nat} (hab : a < b) (ha : a < s.length) (hd : ∀ p < b, p ≠ a → p < s.length → Dead s p)
    (he : s.length ≤ b ∨ ∀ x < s.length, s[(a + x) % s.length]! = s[(b + x) % s.length]!) : IsMinRot s a := by
  classical
  have hex : ∃ q, q < s.length ∧ ¬ Dead s q := by
    obtain ⟨q, hq, hm⟩ := Finset.exists_min_image (Finset.range s.length) (fun q => s.rotate q) ⟨a, Finset.mem_range.mpr ha⟩
    refine ⟨q, Finset.mem_range.mp hq, fun ⟨p, hp⟩ => ?_⟩
    have := hm (p % s.length) (Finset.mem_range.mpr (Nat.mod_lt _ (by omega)))
    rw [List.rotate_mod] at this
    exact absurd hp (not_lt.mpr this)
  obtain ⟨q, ⟨hq, hqd⟩, hmin⟩ : ∃ q, (q < s.length ∧ ¬ Dead s q) ∧ ∀ p < q, ¬ (p < s.length ∧ ¬ Dead s p) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun p hp => Nat.find_min hex hp⟩
  have hqa : q = a := by
    by_contra hne
    by_cases c : q < b
    · exact hqd (hd q c hne hq)
    · rcases he with he | he
      · omega
      · have e : s.rotate (q - (b - a)) = s.rotate q := by
          have := congrArg (fun l => l.rotate (q - b)) (rot_eq he)
          simp only [List.rotate_rotate] at this
          rw [show a + (q - b) = q - (b - a) by omega, show b + (q - b) = q by omega] at this
          exact this
        refine hmin (q - (b - a)) (by omega) ⟨by omega, fun ⟨p, hp⟩ => hqd ⟨p, ?_⟩⟩
        rw [e] at hp; exact hp
  subst hqa
  have hle : ∀ p, s.rotate q ≤ s.rotate p := fun p => not_lt.mp fun h => hqd ⟨p, h⟩
  refine ⟨hq, fun p _ => hle p, fun p hp => ?_⟩
  obtain ⟨p', hp'⟩ := hd p (by omega) (by omega) (by omega)
  exact lt_of_le_of_lt (hle p') hp'

/-- The state of the search: the starts `i` and `j` agree in `k` elements, the others before the greater are out. -/
structure RInv (s : List T) (i j k : Nat) [Inhabited T] : Prop where
  ne : i ≠ j
  mn : min i j < s.length
  dd : ∀ p < max i j, p ≠ min i j → p < s.length → Dead s p
  eq : ∀ x < k, s[(i + x) % s.length]! = s[(j + x) % s.length]!

theorem RInv.symm [Inhabited T] {s : List T} {i j k : Nat} (h : RInv s i j k) : RInv s j i k :=
  ⟨h.ne.symm, by rw [Nat.min_comm]; exact h.mn, by rw [Nat.min_comm, Nat.max_comm]; exact h.dd, fun x hx => (h.eq x hx).symm⟩

theorem RInv.skip [Inhabited T] {s : List T} {i j k : Nat} (h : RInv s i j k) (hi : i < s.length) (hk : k < s.length)
    (hl : s[(i + k) % s.length]! < s[(j + k) % s.length]!) {j' : Nat}
    (hj : (j' = j + k + 1 ∧ j' ≠ i) ∨ (j + k + 1 = i ∧ j' = i + 1)) : RInv s i j' 0 := by
  refine ⟨by omega, by omega, fun p h1 h2 h3 => ?_, fun x hx => by omega⟩
  by_cases c : j ≤ p ∧ p ≤ j + k
  · obtain ⟨t, rfl⟩ : ∃ t, p = j + t := ⟨p - j, by omega⟩
    exact dead_of hk h.eq hl (by omega)
  · exact h.dd p (by omega) (by omega) h3

theorem RInv.end [Inhabited T] {s : List T} {i j k : Nat} (h : RInv s i j k) (he : s.length ≤ i ∨ s.length ≤ j ∨ s.length ≤ k) :
    IsMinRot s (min i j) := by
  have hne := h.ne
  have hmn := h.mn
  refine min_rot (b := max i j) (by omega) h.mn h.dd ?_
  by_cases c : s.length ≤ max i j
  · exact Or.inl c
  · refine Or.inr fun x hx => ?_
    have e := h.eq x (by omega)
    rcases Nat.le_total i j with c | c
    · rw [Nat.min_eq_left c, Nat.max_eq_right c]; exact e
    · rw [Nat.min_eq_right c, Nat.max_eq_left c]; exact e.symm

theorem flatten_replicate_length (a : Nat) (w : List T) : (List.replicate a w).flatten.length = a * w.length := by
  induction a with
  | zero => simp
  | succ a ih => rw [List.replicate_succ, List.flatten_cons, List.length_append, ih, Nat.add_mul]; omega

end Proofs.Math.Lyndon
