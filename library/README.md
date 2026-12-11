# 公開ライブラリ

`experiments/library/cpp/` に合わせて分野別に配置する。各部品の `.hpp` と `.toml` は同じディレクトリに置き、TOML の `source` は `library/` からの相対パスで指定する。部品名・C++ API・依存名はディレクトリ移動で変更しない。

| ディレクトリ | 部品 |
| --- | --- |
| `algebraic_structure/` | `group`, `monoid`, `monoid_lazy` |
| `array/` | `cumulative_sum`, `doubling`, `element_count`, `inversion_count`, `lcs`, `lis`, `min_plus_convolution`, `mo_order`, `nearest_smaller`, `search_util`, `sequence_treap`, `sliding_window`, `slope_trick`, `sort_util`, `vector2d_sum`, `vector_fill`, `vector_max`, `vector_min`, `vector_sum`, `wavelet_matrix` |
| `fps/` | `bitwise_convolution`, `convolution`, `formal_power_series`, `lagrange_interpolation`, `linear_recurrence`, `subset_convolution`, `subset_sum` |
| `geometry/` | `closest_pair`, `line`, `point`, `polygon`, `rectangle_union_area`, `vector` |
| `graph/` | `bellman_ford`, `bfs01`, `biconnected_components`, `bipartite_matching`, `chromatic_number`, `csr_build`, `dijkstra`, `enumerate_triangles`, `eulerian_trail`, `floyd_warshall`, `global_min_cut`, `hungarian`, `kruskal`, `lowlink`, `max_independent_set`, `minimum_arborescence`, `offline_dynamic_connectivity`, `prim`, `scc`, `steiner_tree`, `topological_sort`, `two_sat` |
| `interval/` | `interval`, `interval_set`, `interval_union` |
| `modint/` | `combination`, `dynamic_modint`, `mod61`, `modint` |
| `number/` | `extrema`, `gauss`, `ratio`, `square_matrix`, `xor_basis` |
| `number_theory/` | `bit_width_u64`, `countr_zero`, `crt`, `discrete_log`, `divisor_transform`, `divisors_trial`, `enumerate_quotients`, `euler_phi`, `find_primitive_root`, `floor_sum`, `floor_sum_unsigned`, `gcd_u64`, `inv_gcd`, `iroot`, `is_prime`, `mod_sqrt`, `pow_mod`, `safe_mod`, `sieve`, `stern_brocot_search` |
| `random/` | `xorshift` |
| `segment_tree/` | `fenwick_tree`, `fenwick_tree_2d`, `li_chao_tree`, `persistent_segment_tree`, `segtree_sum` |
| `set/` | `binary_trie` |
| `string/` | `aho_corasick`, `lcp_array`, `lyndon_factorization`, `manacher`, `prefix_function`, `rolling_hash`, `run_length`, `suffix_array`, `z_algorithm` |
| `tree/` | `auxiliary_tree`, `centroid_decomposition`, `hld`, `tree_ancestor`, `tree_arc_costs`, `tree_arcs`, `tree_distance`, `tree_edges`, `tree_find_root`, `tree_full_dp`, `tree_height`, `tree_isomorphism`, `tree_lca_same_depth`, `tree_order`, `tree_path`, `tree_root` |
| `union_find/` | `rollback_union_find`, `union_find`, `weighted_union_find` |

利用例: `#include "library/segment_tree/fenwick_tree.hpp"`。リポジトリルートを include path に指定する。テンプレートを先行includeする検査は、現在も `experiments/library/cpp/template/small_template.hpp` を使う。テンプレート自身の原本検証は継続中。

部品名を指定するコマンドは従来どおり使える。

```sh
python3 tools/public.py
python3 tools/public.py --include-check enumerate_quotients --output /tmp/enumerate-quotients-included.cpp
python3 tools/check_public.py --timeout-seconds 7200
```

登録は下位ディレクトリも走査し、同じ部品名の重複・未登録ファイル・依存循環を拒否する。ヘッダ配布ZIPもディレクトリ構造を保持する。検証範囲は各TOMLの `spec`、原本移植の残件は [進捗](../docs/agent/handoff.md) と [原本台帳](../docs/verification_inventory.json) を参照する。
