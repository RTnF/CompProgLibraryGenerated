import Proofs.Cpp.Tree.Init

/-! # Parent arrays that are trees (`Tree(root, parent)`, `Tree(parent)`)

`PTree n par root`: every vertex other than `root` has a parent `par[i]` among the vertices, `root` has none
(`par[root]` is `root` or outside `0 .. n-1`), and the parents have a depth function (no cycles). Then the rows built
by the constructors describe this rooted tree with unit costs (`ptree_rows`). -/

open Proofs.Cpp Proofs.TreeMetric

namespace Proofs.Cpp.Tree

/-- A rooted tree given by a parent array. -/
def PTree (n : Nat) (par : Array Int) (root : Nat) (d : Nat → Nat) : Prop :=
  root < n ∧ ((par[root]! = root) ∨ par[root]! < 0 ∨ n ≤ par[root]!) ∧
    (∀ i, i < n → i ≠ root → 0 ≤ par[i]! ∧ par[i]! < n) ∧
    d root = 0 ∧ ∀ i, i < n → i ≠ root → d i = d (par[i]!.toNat) + 1

theorem ptree_rt {n : Nat} {par : Array Int} {root : Nat} {d : Nat → Nat} (h : PTree n par root d) :
    RT n root (fun i => (par[i]!).toNat) d where
  root_lt := h.1
  root_d := h.2.2.2.1
  par_lt := fun i hi hr => by have := h.2.2.1 i hi hr; omega
  par_d := h.2.2.2.2

theorem hasPar_iff {n : Nat} {par : Array Int} {root : Nat} {d : Nat → Nat} (h : PTree n par root d) {i : Nat}
    (hi : i < n) : hasPar par n i ↔ i ≠ root := by
  obtain ⟨hr, hroot, hpar, hd0, hd⟩ := h
  constructor
  · intro hp hir; subst hir
    rcases hroot with e | e | e
    · exact hp.1 e.symm
    · have := hp.2.1; omega
    · have := hp.2.2; omega
  · intro hir
    obtain ⟨h0, h1⟩ := hpar i hi hir
    refine ⟨fun e => ?_, h0, h1⟩
    have := hd i hi hir
    rw [show (par[i]!).toNat = i by omega] at this; omega

theorem mem_rowsP (par : Array Int) (n : Nat) : ∀ (K v : Nat) (e : Int × Int), e ∈ rowsP par n K v ↔
    ∃ k, k < K ∧ hasPar par n k ∧ (((par[k]!).toNat = v ∧ e = ((k : Int), 1)) ∨ (k = v ∧ e = (par[k]!, 1))) := by
  intro K
  induction K with
  | zero => intro v e; simp [rowsP]
  | succ K ih =>
    intro v e
    simp only [rowsP, List.mem_append, ih]
    constructor
    · rintro (⟨k, hk, hp, h⟩ | h)
      · exact ⟨k, by omega, hp, h⟩
      · split at h
        · rename_i hp
          simp only [List.mem_append] at h
          rcases h with h | h
          · split at h
            · simp at h; exact ⟨K, by omega, hp, Or.inl ⟨by assumption, h⟩⟩
            · simp at h
          · split at h
            · simp at h; exact ⟨K, by omega, hp, Or.inr ⟨by assumption, h⟩⟩
            · simp at h
        · simp at h
    · rintro ⟨k, hk, hp, h⟩
      by_cases hkK : k < K
      · exact Or.inl ⟨k, hkK, hp, h⟩
      · have : k = K := by omega
        subst this
        right
        rw [if_pos hp]
        simp only [List.mem_append]
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left; rw [if_pos h1]; simp [h2]
        · right; rw [if_pos h1]; simp [h2]

/-- The rows of a parent array of a rooted tree describe that tree (unit costs). -/
theorem ptree_rows {n : Nat} {par : Array Int} {root : Nat} {d : Nat → Nat} (h : PTree n par root d) :
    TreeG n (rowsP par n n) root (fun i => (par[i]!).toNat) d (fun _ => 1) := by
  have T := ptree_rt h
  obtain ⟨hr, hroot, hpar, hd0, hd⟩ := h
  refine { rt := T, arcs := ?_, full := ?_, nodup := ?_ }
  · intro v hv e he
    obtain ⟨k, hk, hp, hx⟩ := (mem_rowsP par n n v e).1 he
    have hkr : k ≠ root := (hasPar_iff ⟨hr, hroot, hpar, hd0, hd⟩ hk).1 hp
    rcases hx with ⟨h1, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨by simp, ⟨hv, by simpa using hk, Or.inl ⟨by simpa using hkr, by simpa using h1⟩⟩, ?_⟩
      unfold wt; split <;> rfl
    · have := hpar k hk hkr
      refine ⟨this.1, ⟨hv, by omega, Or.inr ⟨hkr, rfl⟩⟩, ?_⟩
      unfold wt; split <;> rfl
  · intro v w ⟨hv, hw, hadj⟩
    rcases hadj with ⟨hwr, hpw⟩ | ⟨hvr, hwv⟩
    · refine ⟨1, (mem_rowsP par n n v _).2 ⟨w, hw, (hasPar_iff ⟨hr, hroot, hpar, hd0, hd⟩ hw).2 hwr,
        Or.inl ⟨hpw, rfl⟩⟩⟩
    · have := hpar v hv hvr
      refine ⟨1, (mem_rowsP par n n v _).2 ⟨v, hv, (hasPar_iff ⟨hr, hroot, hpar, hd0, hd⟩ hv).2 hvr,
        Or.inr ⟨rfl, ?_⟩⟩⟩
      rw [hwv]; simp; omega
  · intro v hv
    have H : PTree n par root d := ⟨hr, hroot, hpar, hd0, hd⟩
    -- two vertices are not each other's parents, and no vertex is its own parent
    have no2 : ∀ i j, i < n → j < n → i ≠ root → j ≠ root → (par[i]!).toNat = j → (par[j]!).toNat = i → False := by
      intro i j hi hj hir hjr h1 h2
      have := hd i hi hir; have := hd j hj hjr; rw [h1] at *; rw [h2] at *; omega
    have no1 : ∀ i, i < n → i ≠ root → (par[i]!).toNat ≠ i := by
      intro i hi hir h; have := hd i hi hir; rw [h] at this; omega
    suffices ∀ K, K ≤ n → ((rowsP par n K v).map (·.1)).Nodup from this n le_rfl
    intro K
    induction K with
    | zero => intro _; simp [rowsP]
    | succ K ih =>
      intro hK
      have hold := ih (by omega)
      have mem_old : ∀ x : Int, x ∈ (rowsP par n K v).map (·.1) →
          ∃ k, k < K ∧ hasPar par n k ∧ (((par[k]!).toNat = v ∧ x = k) ∨ (k = v ∧ x = par[k]!)) := by
        intro x hx
        obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
        obtain ⟨k, hk, hp, h⟩ := (mem_rowsP par n K v e).1 he
        refine ⟨k, hk, hp, ?_⟩
        rcases h with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
        · exact Or.inl ⟨h1, rfl⟩
        · exact Or.inr ⟨h1, rfl⟩
      simp only [rowsP, List.map_append]
      by_cases hp : hasPar par n K
      · have hKr : K ≠ root := (hasPar_iff H (by omega)).1 hp
        have hpK := hpar K (by omega) hKr
        rw [if_pos hp]
        by_cases h1 : (par[K]!).toNat = v <;> by_cases h2 : K = v
        · exact absurd (h1.trans h2.symm) (no1 K (by omega) hKr)
        · rw [if_pos h1, if_neg h2]
          refine List.nodup_append.2 ⟨hold, List.nodup_singleton _, ?_⟩
          intro a ha b hb hab; simp at hb; subst hb
          obtain ⟨k, hk, hpk, hx⟩ := mem_old a ha
          rcases hx with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
          · omega
          · have hkr : k ≠ root := (hasPar_iff H (by omega)).1 hpk
            exact no2 k K (by omega) (by omega) hkr hKr (by omega) h1
        · rw [if_neg h1, if_pos h2]
          subst h2
          refine List.nodup_append.2 ⟨hold, List.nodup_singleton _, ?_⟩
          intro a ha b hb hab; simp at hb; subst hb
          obtain ⟨k, hk, hpk, hx⟩ := mem_old a ha
          rcases hx with ⟨h3, rfl⟩ | ⟨rfl, _⟩
          · have hkr : k ≠ root := (hasPar_iff H (by omega)).1 hpk
            exact no2 k K (by omega) (by omega) hkr hKr h3 (by omega)
          · omega
        · rw [if_neg h1, if_neg h2]; simpa using hold
      · rw [if_neg hp]; simpa using hold

end Proofs.Cpp.Tree
