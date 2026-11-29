import Proofs.Cpp.GraphListEdge

/-! # `Edge<T>` as the edge type of `Tree<Cost, E>` (library/tree/tree.hpp)

`Tree` constructs its edges with the fixed arguments `(from, to, cost)` and `(from, to)`; the translation passes
them as the tuples `(from, to, cost, ())` and `(from, to, ())` (docs/translation.md). The field and state instances
are the ones of `ListGraph` (`Proofs/Cpp/GraphListEdge.lean`). -/

namespace Proofs.Cpp
open Proofs.Cpp.Gen

instance {T : Type} : Construct (cp.Edge T) (Int × Int × T × Unit) where
  make a st := cp.Edge.init_int_int_T a.1 a.2.1 a.2.2.1 st

end Proofs.Cpp
