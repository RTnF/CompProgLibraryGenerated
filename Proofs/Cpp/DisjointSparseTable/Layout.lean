import Proofs.Cpp.Gen.DisjointSparseTable
import Proofs.Cpp.DisjointSparseTable.Math
import Proofs.Cpp.SegmentTree

open Std.Do Proofs.Cpp Proofs.Cpp.Gen Proofs.Cpp.SegmentTreeMath DisjointSparseTableMath

namespace Proofs.Cpp.DisjointSparseTable

variable {M : Type} [Inhabited M]

def atIndex (v : Array M) (i : Nat) : M := v[i]!

structure CorrectRow (m : Mon M) (v row : Array M) (half : Nat) : Prop where
  length : row.size = v.size
  contents : ∀ i, i < v.size → row[i]! = rowValue m (atIndex v) v.size half i

structure Valid (m : Mon M) (v : Array M) (table : cp.DisjointSparseTable M) : Prop where
  size : table.n = v.size
  values : table.values = v
  levels : table.table.size = bitWidth (v.size - 1)
  rows : ∀ k, k < table.table.size → CorrectRow m v table.table[k]! (2 ^ k)
  fits : v.size ≤ 2147483647

end Proofs.Cpp.DisjointSparseTable
