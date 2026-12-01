import Proofs.Cpp.Prelude

/-! # `std::sort(v.begin(), v.end(), comp)` with a function as the comparator

https://en.cppreference.com/w/cpp/algorithm/sort: a permutation of `v` sorted by the strict weak order `comp`, with
O(n log n) comparisons; the order of equivalent elements is unspecified (the model keeps it: a stable merge sort), and
a comparator that is not a strict weak order is undefined behaviour (the proofs assume one). The comparator is a
translated function; the model counts one tick per comparison (`sortCost`), which bounds the work for comparators of
constant cost, and uses the comparator's result (`runBool`). -/

namespace Proofs.Cpp

/-- The result of a translated comparator (`false` if it does not return). -/
def runBool (x : M Bool) : Bool :=
  match x.run 0 with
  | some (b, _) => b
  | none => false

def sortByM {α : Type} (comp : α → α → M Bool) (v : Array α) : M (Array α) := do
  tickN (sortCost v.size)
  pure (v.toList.mergeSort (fun a b => !runBool (comp b a))).toArray

open Std.Do in
theorem sortByM_spec {α : Type} (comp : α → α → M Bool) (v : Array α) (t : Nat) :
    ⦃fun k => ⌜k = t⌝⦄ sortByM comp v
    ⦃⇓ r k => ⌜r = (v.toList.mergeSort (fun a b => !runBool (comp b a))).toArray ∧ k = t + sortCost v.size⌝⦄ := by
  mvcgen [sortByM]
  simp_all

end Proofs.Cpp
