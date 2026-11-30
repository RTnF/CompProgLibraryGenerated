import Proofs.Cpp.Gen.Tree
import Proofs.Cpp.Tree.Edge
import Proofs.Cpp.Tree.FullDp

/-! # `Tree<Cost, E>` (library/tree/tree.hpp)

The public theorems, one per member function (the proofs are in `Proofs/Cpp/Tree/`). The state invariant is
`Good g n`; the tree precondition is `TreeG n (gr g.adj) r p d c` (the rows present a tree, rooted at some `r`, with
edge costs `c`); after `build_ancestor()` the state is `Ready`. -/

namespace Proofs.Cpp.Tree.Spec

-- constructors: the rows of the edges / of the parent array, a good state
alias init_edges := Proofs.Cpp.Tree.init_edges_spec
alias init_unit_edges := Proofs.Cpp.Tree.init_unit_spec
alias init_parent := Proofs.Cpp.Tree.init_parent_spec
alias init_parent_find_root := Proofs.Cpp.Tree.init_parent_root_spec
-- a parent array of a rooted tree gives rows presenting that tree
alias parent_rows_tree := Proofs.Cpp.Tree.ptree_rows
-- getters
alias op_index := Proofs.Cpp.Tree.op_index_spec
alias depth := Proofs.Cpp.Tree.depth_spec
alias cost_depth := Proofs.Cpp.Tree.cost_depth_spec
-- searches on a tree
alias diameter := Proofs.Cpp.Tree.diameter_tree
alias height := Proofs.Cpp.Tree.height_tree
alias path := Proofs.Cpp.Tree.path_tree
-- binary lifting
alias build_ancestor := Proofs.Cpp.Tree.build_ancestor_ready
alias ancestor := Proofs.Cpp.Tree.ancestor_tree
alias lowest_common_ancestor := Proofs.Cpp.Tree.lca_tree
alias distance := Proofs.Cpp.Tree.distance_tree
-- rerooting DP
alias full_tree_dp := Proofs.Cpp.Tree.full_tree_dp_tree

end Proofs.Cpp.Tree.Spec
