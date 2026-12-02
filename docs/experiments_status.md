# experiments/ の検証状況（手書きの台帳）

`experiments/library/cpp`（48 ヘッダー）と `experiments/library3/cpp`（20 ヘッダー、旧版）の各ヘッダーが、`library/` のどの公開部品に対応するか、何が残っているかを記録する。`docs/verification_inventory.json` は原本の hash・依存・宣言と、確認できた範囲の status/evidence を記録する。未確認の宣言を pending のまま残し、部分的な本体証明をクラス全体の完了に引き上げない。この表は公開側との対応と残作業を補足する。公開部品は `python3 tools/check_public.py` で全件検証される（C++ テスト、テンプレートを先に include したテスト、生成モデルの照合、Lean の証明）。

凡例: 済 = 公開部品あり（元の機能を、書き換えた形で証明）。一部 = 公開部品はあるが元の機能の一部。未 = 公開部品なし（理由を書く）。

## experiments/library/cpp

| 元ヘッダー | 状況 | 公開部品／残りの理由 |
| --- | --- | --- |
| algebraic_structure/group.hpp | 済（新方式、公開・CI 確認済、2026-12-02 の全件 gate と CI で再確認） | 原本3クラスとqualified opを維持。全23入口の生成・値/停止/定数仕事量、群の法則・論理セル上界を証明。単体cpp/10型bridge、公開全体監査・全56部品gate成功。浮動小数（float/double/long double）の各演算の丸め誤差と法則からのずれも証明（2026-12-02） |
| algebraic_structure/monoid.hpp | 済（新方式、公開・CI 確認済、2026-12-02 の全件 gate と CI で再確認） | `monoid`。Mul/Max/Min全3クラス、public x・値/default/e・hidden/qualified opと元のstd::int64_t既定型・任意Tを保持。純粋モデルの結合則・範囲条件付き単位元・停止・O(1)仕事量/追加領域、型ごとの数値traitsと機械翻訳を用意。旧専用証明を撤去し共有補題とテスト参照を分離。浮動小数のMulの丸め誤差・結合のずれと、無限大を含むMax/Minの単位元を証明（2026-12-02）。全56部品・313検査と固定仕様・Lean再生126module・独立kernel44069宣言が成功。実|
| algebraic_structure/monoid_lazy.hpp | 済（新方式、公開・CI 確認済、2026-12-02 の全件 gate と CI で再確認） | 元の4ファミリー・汎用 `apply<M>` と旧公開の平坦な API を維持。構築・更新・合成の値と停止を生成モデルで検証 |
| array/cumulative_sum.hpp | 済（整数型の具体化セット `long long`・`int`。2026-11-11、他の整数型・浮動小数の `T` はC++回帰のみでLeanは基盤整備後） | `cumulative_sum`（クラス `CumulativeSum<T>` と `CumulativeSum2D<T>`）。変換器は同じテンプレート本体位置の型probeを具体化の型の論理和にまとめ、`int` 具体化を生成。`int` 版の全定理（構成子・`sum` 2種ずつ、資源上界を含む）を `long long` 版と同じ形で証明 |
| array/doubling.hpp | 済 | `doubling`, `bit_width_u64`。2026-11-10に「元のソースからの変更」を文書化し、元の関数の逐語コピーとの差分テストを追加 |
| array/element_count.hpp | 済（具体化 `std::vector<long long>`・`std::vector<int>`。2026-11-11、他のコンテナ・要素型はC++回帰のみ） | `element_count`（元の `const T &v` と戻り値 `vector<pair<value_type, int>>` のまま。元は要素型に `T` を使う不具合で標準コンテナに具体化できなかったため `typename T::value_type` に修正、`docs/agent/fixes.md`）。結果の `pair` の vector は 2 行の入れ子 vector として変換（`pair<long long, int>` は広い型の行）。連の値と長さ・`v` の不変・線形の時間と追加領域を証明（`docs/element_count.md`）。以前の置き換え `run_length`（呼び出し側の 2 本の vector に書く形）は `search_util` の `counts`・`char_count` の分として残る |
| array/search_util.hpp | 済（2026-11-12、新方式。任意の `T`） | `search_util`（`count`、`counts`、`lower_bound_index`）。`run_length` も `counts` と同じ集計を別の形で持つ |
| array/sort_util.hpp | 済（新方式、2026-11-23） | `sort_util`（元の `inv_perm`・`arg_sort`・`inv_arg_sort`・`compress` 2 種をそのまま。追加の `sort_vector`・`dedup_vector`）。安定ソートの順序（`stable_index_sort`）、逆置換、座標圧縮の値と計算量を証明 |
| fps/convolution.hpp | 済（新方式、2026-12-01） | `library/fps/convolution.hpp`（`pow_mod_constexpr`・`primitive_root_constexpr`・`primitive_root`・`countr_zero_constexpr`・`fft_info`・`butterfly`・`butterfly_inv`・`convolution_naive`・`convolution_fft`・`convolution`（rvalue 版と `<mod, T>` 版）・`convolution_ll` の全関数。`mint = cp::ModInt<m>`（`m` は `2^31` 未満の素数）で値・停止・計算量を証明し、`convolution<mod, T>` は任意の `T`。`countr_zero_constexpr` の `1 << 31` の未定義動作を修正（`docs/agent/fixes.md`）。`docs/convolution.md`） |
| geometry/line.hpp, polygon.hpp, vector.hpp | 済（新方式、2026-12-02。`long double` の丸め誤差も証明） | `library/geometry/{vector,line,polygon}.hpp`（部品 `vector`・`line`・`polygon`。`Vec2<T>` 全メンバー・`sign`・`Line<T>`・3種の交差・`find_point`・`convex_hull`（strict/非strict）・`area`・`in_polygon`）。任意の `T` で計算式、`long long` で `sign`=符号・辞書式比較・凸包の正しさ（`HullOf`）と `O(n log n)`、厳密な有理数で交点・靴紐公式・交差数。`long double` は演算ごとの最近接丸め（ハードウェアと一致）でモデル化し、各関数の誤差上界、`sign` の判定の一致条件、整数座標の `convex_hull` の厳密な正しさ、`area` の累積誤差を証明（任意の座標で判定に余裕があれば凸包が厳密に正しいことも証明。余裕のない入力では丸めが凸性を崩しうるのはアルゴリズムの性質）。非strictの凸包は相異なる点が前提（`docs/experiments_findings.md`）。`docs/geometry_*.md` |
| graph/bellman_ford.hpp | 済（新方式、2026-11-25） | `library/graph/graph_list.hpp` の `ListGraph::bellman_ford`（元の本体のまま）。到達不能は `UNREACHABLE`、負閉路から届く頂点は `NEGATIVE_CYCLE`、それ以外は最短距離で親の連鎖が最短路であること、停止と `O(n(n+m))` の手数を証明（`Cost = long long`、`docs/graph_list.md`）。旧部品 `bellman_ford`（辺の平行配列）は残している |
| graph/dijkstra.hpp | 済（新方式、2026-11-25） | `library/graph/graph_list.hpp` の `ListGraph::dijkstra`（元の本体のまま、`priority_queue` の遅延削除。`Cost v` を `int v` にした）。距離が全歩道の費用以下で、有限なら親の連鎖が費用 = 距離の歩道であること、停止と `O((n+m) log(n+m))` の手数を証明（`Cost = long long`、`docs/graph_list.md`）。旧部品 `dijkstra`（CSR 配列・O(n²)）は残している |
| graph/edge.hpp | 済（新方式、2026-11-25） | `library/graph/edge.hpp`（元の `Edge<T>` をそのまま: 構築子 2 種・公開フィールド・具体化ごとの番号のカウンタ `next_id`・`operator<<`）。構築した値とカウンタの更新を任意の `T` で証明（`docs/edge.md`）。`operator<<` は方針により C++ テストのみ |
| graph/edge_flow.hpp | 済（新方式、2026-11-25） | `library/graph/edge_flow.hpp`（元の `FlowEdge<T>` をそのまま: 構築子 3 種・公開フィールド・具体化ごとの番号のカウンタ・`operator<<`）。構築した値（容量は `max(cap, 0)`）とカウンタの更新を任意の `T` で証明（`docs/edge_flow.md`）。`operator<<` は C++ テストのみ |
| graph/find_cycle.hpp | 移植・公開済（CI 確認済） | `library/graph/graph_list.hpp` の `ListGraph::find_cycle_directed()`。再帰 DFS の停止と線形の手数・追加領域を証明し、元の辺型の単純閉路、または閉路が存在しないときの空配列を確認。既存の CSR 自由関数も登録済み |
| graph/graph_list.hpp | 済（新方式、2026-11-25） | `library/graph/graph_list.hpp`（元の `ListGraph<Cost, E>` のクラス本体: 静的定数 2 つ・構築子 2 種・`operator[]`・`add_node`・可変長引数の `add_edge`/`add_bidirectional_edge`・`reset_shortest`・`distance` 2 種・`shortest_path`・`operator<<`、表は `std::unordered_map`）。辺の追加（`E = Edge<T>`）、表の読み出し、親をたどる経路の復元と停止・手数を証明（`docs/graph_list.md`）。原本で別ヘッダに定義されるアルゴリズムのメンバーは、各ヘッダの移植でこのクラスに加える。旧部品 `csr_build`（辺リストから CSR 配列）は残している |
| graph/graph_flow.hpp | 移植・公開済（CI 確認済） | `library/graph/graph_flow.hpp`。生成モデルで最大流・最小費用流・傾き列の結果、停止、時間と追加領域、既定辺の挿入時の残余構造保存を検証。原本の自己ループ、流量0、費用の到達判定を修正。テンプレート先行 include、ASan/UBSan 全探索、`int`・`long long` の生成モデル差分が成功。入出力は方針により C++ テストで検査。詳細は `docs/graph_flow.md` |
| graph/graph_matrix.hpp, warshall_floyd.hpp | 済（新方式、2026-11-25） | `library/graph/graph_matrix.hpp`（元の `MatrixGraph<Cost>` を 1 クラスに: `UNREACHABLE`・構築子・`add_edge`・`warshall_floyd`・`distance`・`get_shortest_path`・`has_negative_cycle`・`operator<<`）。親の初期化の不具合を修正（`docs/agent/fixes.md`）。距離が最短の歩道の重みであること（負の閉路がないとき）、負閉路の判定、経路復元が止まり最短の歩道を返すこと、計算量を証明（`Cost = long long`、`docs/graph_matrix.md`）。`operator<<` は方針により C++ テストのみ。旧部品 `floyd_warshall`（距離だけの関数）は残している |
| graph/topological_sort.hpp | 移植・公開済（CI 確認済） | `ListGraph::topological_sort()` のスタック版と `ListGraph::topological_sort_minimum()` の最小ヒープ版を保持。完全な順序の有無、辞書順最小性、停止、時間と追加領域を証明。既存の CSR 自由関数も登録済み |
| graph/lowlink.hpp | 移植・公開済（CI 確認済） | `library/graph/graph_list.hpp` の `ListGraph::lowlink()`。再帰 DFS の生成モデルについて、平行辺・自己ループを含む無向グラフで橋と関節点の2配列を重複なく昇順で返すことと、停止・手数の上界を証明した。原本の平行辺の誤判定を修正し、辺を1本ずつ除く ASan/UBSan 回帰を原本と公開版に実行した。旧 CSR 部品も登録されている |
| graph/prim.hpp | 済（新方式、2026-11-25） | `library/graph/graph_list.hpp` の `ListGraph::prim`（元の本体、ラムダ `span` を非公開メンバー `prim_span` に、`Cost v` を `int v` に）。無向グラフで返り値が最小全域森の重みであること、`O((n+m) log(n+m))` の手数を証明（`Cost = long long`、`docs/graph_list.md`）。旧部品 `prim`（CSR 配列・O(n²)）は残している |
| interval/interval.hpp | 済 | `interval`。原本の既定 `operator<=>` を使用し、等値と辞書式順序を Lean で検証。`constexpr` と入出力演算子も元のまま（入出力は証明の対象外で C++ テストのみ、2026-12-02） |
| interval/interval_union.hpp | 済（新方式） | `interval_union`（元の `interval_union_inclusive` の本体のまま。244b2ec。`docs/interval_union.md`） |
| modint/dynamic_modint.hpp | 済（新方式、公開・CI 確認済、2026-12-02 の全件 gate と CI で再確認） | `dynamic_modint` に元のクラスAPI、静的な法、負指数、入出力、両階乗表、二項係数を復元。動的版の二項係数は `cp::dynamic_modint::C`。ローカル全件gate済み |
| modint/modint.hpp | 済（新方式、公開・CI 確認済、2026-12-02 の全件 gate と CI で再確認） | `modint`へ元のクラス全API、型template、負指数、IO、mint/mint17、fac/C/initとMAX_FAC=20000003を復元。新方式の生成と一般証明、公開C++/include・差分検査が成功。全件gate・独立kernel成功|
| number/ratio.hpp | 済（新方式、公開・CI 確認済、2026-12-02 の全件 gate と CI で再確認） | 作業ツリーで `Ratio<T>` 全APIへ復元。全28入口の対応点検、全件gate・公開全体監査成功 |
| number/square_matrix.hpp | 済（新方式、2026-11-23） | `square_matrix`（元の `SquareMatrix<T, n>` をそのまま: `O`・`I`・`operator[]`・`+=`/`-=`/`*=`・二項と単項の演算子・`==`/`!=`・`pow`）。成分の値、積（`mulF`）、環での `pow` が行列の冪であることと計算量を証明 |
| number_theory/enumerate_quotients.hpp | 済 | `enumerate_quotients`。2026-11-10に「元のソースからの変更」を文書化し、元の関数の逐語コピーとの差分テスト（n≤3000全件・n<2^44の乱択）を追加 |
| number_theory/is_prime.hpp | 済 | `library/number_theory/is_prime.hpp`（`mul_mod_u64`・`pow_mod_u64`・`mr_base`・`mr_witness`・`is_prime`）。`__uint128_t` は 2 倍法で置き換えた。素数は常に `true`（無条件）、`true` なら素数は仮説 `MRWitnessSet`（公表済みの計算。未証明）の下で証明 |
| number_theory/factorize.hpp | 済（新方式） | 2026-11-22: `library/number_theory/factorize.hpp`（`factorize`・`factorize_count`・`divisors` を元の型と同じ結果で公開。ラムダを関数 `factorize_f`・`factorize_rho`・`divisors_dfs` に、`in::factorize` を `factorize_unsorted` にした）。積・昇順・連長圧縮・約数の正しさ（素数性と約数の完全性は `is_prime` と同じ前提 `MRWitnessSet` のもと）と `O(n)` 時間を証明。前提 `n >= 1`（`docs/experiments_findings.md`）。変更点は `docs/factorize.md` |
| number_theory/floor_sum.hpp | 済 | `floor_sum`, `floor_sum_unsigned`, `safe_mod`。2026-11-10に「元のソースからの変更」を文書化（元ヘッダーと同一の生成モデルを毎回照合） |
| random/xorshift.hpp | 済 | `xorshift` |
| segment_tree/binary_indexed_tree.hpp | 済 | `fenwick_tree`（クラス。構築子 3 種、`sum(r)`、`sum(l, r)`、`add`。`T` はテンプレートのまま、検証した具体化は `long long`） |
| segment_tree/segment_tree.hpp | 済（新方式、2026-11-19） | `segment_tree`（クラス `SegmentTree<M>` 全体: 構築子3種・`set`・`get`・`product`・`product_all`・`search_prod_right`・`search_prod_left`。元の本体のまま、任意のモノイド `M` と任意の述語について結果・停止・計算量を証明。`docs/segment_tree.md`）。`segtree_sum` は同じ原本から和だけを切り出した旧部品で、整理は未了 |
| segment_tree/lazy_segment_tree.hpp | 済（新方式、2026-11-20） | `lazy_segment_tree`（クラス `LazySegmentTree<M, F>` 全体: 構築子3種・`set`・`get`・`product`・`product_all`・`update(idx, f)`・`update(l, r, f)`・`search_prod_right`/`left`。元の任意のモノイドと作用のオブジェクトの木のまま。`M`・`F` は汎用の `Act` で証明し、差分テストは `monoid_lazy` の `RangeAddRangeSum`・`RangeSetRangeSum`。`docs/lazy_segment_tree.md`） |
| segment_tree/segment_tree_beats*.hpp | 済（新方式） | 2026-11-21: `segment_tree_beats.hpp` を新方式で再公開した（`library/segment_tree/segment_tree_beats.hpp`）。API・型・入力範囲は元のままで、構築子だけを同じ値を作る再帰 `_build` に書き換えた（`docs/segment_tree_beats.md`）。構築と 6 操作を `Proofs/Cpp/SegmentTreeBeats.lean` で証明（各操作 `O(n)`。償却 `O(log^2 n)` は未証明）。2026-11-21: `segment_tree_beats_sum.hpp` も同じ形で公開（`library/segment_tree/segment_tree_beats_sum.hpp`、区間和 `calc_sum` を含む全 API、`docs/segment_tree_beats_sum.md`） |
| set/set.hpp | 移植・AVL 版公開済（CI 確認済） | `library/set/tree_set.hpp`。重複・不在削除・節点の寿命・コピーを修正。非 const 比較とコピーのキー型を維持。部分木サイズ付き AVL 木で順位・k番目・上下検索を追加。生成モデルで挿入・削除後の平衡、各問い合わせの正しさ、最悪時対数手数を証明 |
| set/multiset.hpp | 移植・公開済（CI 確認済） | `library/set/tree_multiset.hpp`。treap の個数、順位、列挙の親キー、閉区間の出力、コピーとムーブを保持。生成モデルの仕様をLeanで証明し、3型の差分と原本のサニタイザ回帰を確認。詳細は `docs/tree_multiset.md` |
| string/char_count.hpp | 済（新方式、2026-11-23） | `library/string/char_count.hpp`（元の `char_count(const string &)` の本体のまま）。結果が `rle s` に等しいことと `3n+2` 手以下を `Proofs/Cpp/CharCount.lean` で証明（前提 `s.size() < 2^31`）。任意コンテナ版は `element_count` |
| string/rolling_hash.hpp | 済（新方式、公開・CI 確認済、2026-12-02 の全件 gate と CI で再確認） | `rolling_hash` に両クラス、全基数、文字列・整数列の公開操作を復元。旧公開 `cp::RollingHash<T>` を維持。ローカル全件検証済み |
| tree/tree.hpp | 済（新方式、2026-11-30） | `library/tree/tree.hpp`（クラス `Tree<Cost, E>` 全体: 構築子4種・`operator[]`・`diameter`・`height`・`path`・`build_ancestor`・`ancestor`・`lowest_common_ancestor`・`distance`・`depth`・`cost_depth`・`full_tree_dp`。木の上で各結果と計算量を証明し、`full_tree_dp` は任意の可換モノイドと任意の `sum_up` について根に依存しない意味づけまで示した。`docs/tree.md`）。旧来の部分移植（`tree_root`・`tree_ancestor`・`tree_path`・`tree_full_dp` など）は別部品として残る |
| template/small_template.hpp | 対象外 | テンプレート（マクロ・`using`・入出力の設定）で、ライブラリではない。公開部品のテストはこれを先に include して使えることを確かめる（AGENTS.md） |
| union_find/disjoint_set_union.hpp, union_find.hpp | 済（新方式、2026-11-23） | `library/union_find/union_find.hpp`（2 ファイルは同一。元の `UnionFind` そのまま: フィールド `_ps`/`_num_groups`/`_n`、全メソッドで再帰の経路圧縮をする `root`、大きさによる結合）。`root_rec` を燃料の帰納法で、圧縮が根・根の値・各要素の根を保つこと（`Comp`）、`unite`/`same`/`size`/`num_groups`/構成子の仕様を `Proofs/Cpp/UnionFind.lean` で証明。償却の逆アッカーマン上界は主張しない |

## experiments/library3/cpp（旧版）

`library3` は `library` の旧版で、同じ名前の機能を持つ。`library` 側の公開部品と重複する場合は、命名規則を含めて `library/` を優先する（AGENTS.md 方針）。`Group`, `Monoid`, `CumulativeSum`, `SortUtil`, `BellmanFord`, `Dijkstra`, `GraphL`, `GraphM`, `Lowlink`, `Prim`, `TopologicalSort`, `UnionFind`, `WarshallFloyd`, `ModInt`, `Factorize`, `IsPrime`, `SegmentTree` は上の表の同名ヘッダーと同じ状況。`Mapping`（アフィン写像など）は `library/algebraic_structure/group.hpp` と一部対応するが、下表のAPI/型の差が未解消。`Geometry/Point` は整数の点で象限を `int8_t` に持つ（`int8_t` は生成器の型表に無く、象限による `operator<` の比較も未対応）ため未。

### library3 の対応表（2026-10-12 時点で全ファイルを確認）

| library3 のファイル | 対応 | 状況 |
| --- | --- | --- |
| AlgebraicStructure/Group.hpp | `library/algebraic_structure/group_library3.hpp`（部品 `group_library3`、`cp::library3::GroupSum`・`GroupAffine`） | 済（新方式、2026-12-02）。元の public field・`e().x - x` の `inv` のまま、名前空間 `cp::library3`。任意の `T` で値、可換環で `GroupSum` の群の法則、体で `GroupAffine` の合成・群の法則。`docs/group_library3.md` |
| AlgebraicStructure/Mapping.hpp（`Affine<T>`） | `library/algebraic_structure/mapping_library3.hpp`（部品 `mapping_library3`） | 済（新方式、2026-12-02）。`ide`・`apply<U>`・`compose`・`inv` を元のまま。任意の `T`・`U` で値、環で `apply = a x + b`、体で合成の法則と逆元。`docs/mapping_library3.md` |
| AlgebraicStructure/Monoid.hpp | `library/algebraic_structure/monoid_library3.hpp`（部品 `monoid_library3`） | 済（新方式、2026-12-02）。元の public field のまま。任意の `T` で値、可換環でモノイドの法則。`docs/monoid_library3.md` |
| Array/CumulativeSum.hpp | `library/array/cumulative_sum.hpp` | 統合済み（`CumulativeSum2D` を含む）。原本との無作為比較 `tests/test_library3_rest_original.py`で一致を確認（2026-12-02。旧版の番兵 `max()`/`min()` は新版で `max() >> 2`/`min() >> 2`、旧版の負閉路での溢れは `docs/experiments_findings.md`） |
| Array/SortUtil.hpp | `library/array/sort_util.hpp`, `search_util.hpp` | 統合済み（`arg_sort` 系も 2026-11-23 に公開）。原本との無作為比較 `tests/test_library3_rest_original.py`で一致を確認（2026-12-02。旧版の番兵 `max()`/`min()` は新版で `max() >> 2`/`min() >> 2`、旧版の負閉路での溢れは `docs/experiments_findings.md`） |
| Geometry/Point.hpp | `library/geometry/point.hpp`（部品 `point`） | 済（新方式、2026-12-02）。`Point<T>` 全メンバー・`operator<`・`Point3`。任意の `T` で値、`long long` で `operator<` が強い全順序（偏角順、半直線上は辞書式）。`docs/geometry_point.md` |
| Graph/BellmanFord.hpp | `library/graph/graph_list.hpp` の `ListGraph::bellman_ford` | 統合済み（library3 の `GraphL::bellmanFord` と同じ本体。名前は library の命名規則。負閉路から届く頂点の印・親の連鎖・手数を証明）。原本との無作為比較 `tests/test_library3_rest_original.py`で一致を確認（2026-12-02。旧版の番兵 `max()`/`min()` は新版で `max() >> 2`/`min() >> 2`、旧版の負閉路での溢れは `docs/experiments_findings.md`） |
| Graph/Dijkstra.hpp | `library/graph/graph_list.hpp` の `ListGraph::dijkstra` | 統合済み（library3 の `GraphL::dijkstra` と同じ `priority_queue` の遅延削除版、親あり）。原本との無作為比較 `tests/test_library3_rest_original.py`で一致を確認（2026-12-02） |
| Graph/TopologicalSort.hpp | `library/graph/graph_list.hpp` の `ListGraph::topological_sort`・`topological_sort_minimum` | 統合済み（辞書順最小版を含む）。原本との無作為比較 `tests/test_library3_rest_original.py`で一致を確認（2026-12-02） |
| Graph/GraphM.hpp, WarshallFloyd.hpp | `library/graph/graph_matrix.hpp` | 統合済み（旧版の `GraphM`。名前が `addEdge`/`warshallFloyd`/`getDist`/`getShortestPath`/`hasNegativeCycle` で、`UNREACHABLE` がクラス内初期化。機能は `MatrixGraph` と同じで、親の初期化の不具合も同じ）。原本との無作為比較 `tests/test_library3_rest_original.py`で一致を確認（2026-12-02） |
| Graph/UnionFind.hpp | `library/union_find/disjoint_set.hpp` | 公開済み（CI 確認済み）。暗黙構築、`unite`、`same`、`root`、`size`、`getNum` を維持。生成モデルで成分の代表と要素数、経路圧縮、停止と最悪時対数手数を証明。原本と公開版を同じ独立モデルで検査。 |
| Graph/GraphL.hpp, Lowlink.hpp, Prim.hpp | `library/graph/graph_list.hpp`（`ListGraph`・`Edge`、`lowlink`・`prim`） | 統合済み（`addEdge` などは library の命名 `add_edge`。`lowlink` は原本の平行辺の誤判定を修正済み、`docs/agent/fixes.md`）。原本との無作為比較 `tests/test_library3_rest_original.py`で一致を確認（2026-12-02） |
| ModInt/ModInt.hpp | `library/modint/modint.hpp` | 統合済み（新版を採用。`get`・`set`（符号付き/なし）・`++`/`--`・四則・負指数の `pow`・`inv`・`==`/`!=`・入出力は新版にもあり証明済み）。原本との無作為比較 `tests/test_library3_rest_original.py`で一致を確認（2026-12-02） |
| NumberTheory/Factorize.hpp, IsPrime.hpp | `library/number_theory/factorize.hpp`・`is_prime.hpp` | 統合済み（同じ Pollard の rho と Miller–Rabin。`__uint128_t` は 2 倍法、`isPrime` は `is_prime`）。原本との無作為比較 `tests/test_library3_rest_original.py`で一致を確認（2026-12-02） |
| SegmentTree/SegmentTree.hpp | `library/segment_tree/segment_tree.hpp` | 統合済み（任意のモノイドの `SegmentTree<M>`、2026-11-19）。原本との無作為比較 `tests/test_library3_rest_original.py`で一致を確認（2026-12-02） |
| Template/*（MMTemplate.cpp, Template.cpp, SmallTemplate.hpp） | 対象外 | テンプレート（マクロ・`using`）で、ライブラリではない。`tests/` はこの中の `small_template.hpp` を先に include する |
| Verify/*.test.cpp, VerifyIgnored/, VerifyManually/ | 対象外 | 外部のジャッジの問題を使う確認用で、テストはコンテストサイトと通信しない規則（AGENTS.md）により公開側のテストには使わない。対応する手元のテストは `tests/*.cpp` |

## 共通の変換器について

公開部品はすべて共通の変換器 `verifier/nested_ir.py`（`lower_source`/`emit_lean`）で C++ から Lean のモデルを生成する。部品ごとの TOML の `bridge = "verifier/nested_bridge.py"` は、その共通変換器へ入る入口の名前であり、特定の部品に特化していない（`merge_sort` と `associative_array` の専用ブリッジは削除した）。


## 規則違反の一覧（AGENTS.md の「クラスとしてまとめる」「元の汎用性を保つ」）

次の部品は現在、規則に違反している。解消するまでこの表を残し、直したら行を消す。解消済み: `monoid_lazy`（型パラメータ）、`fenwick_tree`（旧 `fenwick*`）、`union_find`（旧 `uf_*` のファイル分割を解消し、経路圧縮と別カウンタを復元）、`cumulative_sum`（旧 `prefix_sums` を統合し `CumulativeSum2D` を持つ）、`group`（旧 `affine` を統合し `GroupAffine` を持つ）、`monoid`、`interval`、`vector_sum`/`vector_min`/`vector_max`/`vector_fill`/`mat_mul`/`floyd_warshall`/`compress`/`segtree_sum`（型パラメータ）、`extrema`（型パラメータを元のまま残し、`long long` の具体化を検証する）。

### 1. 同じクラスなのにファイルを分けている、またはクラスにしていない

なし（2026-12-02 に確認）。元のヘッダーごとにクラスの部品が 1 つある: `modint`・`dynamic_modint`（`modint/*.hpp`）、`rolling_hash`（基数表とヘルパーは同じファイルの `cp::rh_in`）、`sort_util`・`search_util`・`element_count`（`array/` の 3 つのヘッダー）。`mod61`・`pow_mod` は元のクラスを分けたものでなく、追加の補助部品として残す（公開 API の削除は依頼されていない）。

### 2. 元の汎用性を狭めている変更

- （解消済み 2026-12-02）旧`library3`の`Group`/`Mapping`/`Monoid`の元のAPI（public field、`ide`/`compose`、`apply<U>`、`e().x - x`）を `cp::library3` の部品 `group_library3`・`mapping_library3`・`monoid_library3` として元のまま検証・公開した。

- 型 `T` を `long long` に固定: なし（`run_length`・`bellman_ford`・`dijkstra` も 2026-10-12 にテンプレート化済み。`monoid_lazy` もテンプレート化済み。入れ子の構造体の平らな形は下の「構造を変えている」に残る）。
- 機能を落としている、または構造を変えている: なし。解消済み（2026-12-02）: `interval`（元の `constexpr` と入出力演算子を復元）、 `Tree`（`tree.hpp` がクラス全体を公開、`tree_root` などの CSR 版は追加の部品）、`bellman_ford`・`dijkstra`（`ListGraph` のメンバーとして元の本体・`NEGATIVE_CYCLE`・`priority_queue` のまま公開、CSR 版は追加の部品）、`floyd_warshall`（`MatrixGraph` が負の辺と親を持つ）、`mat_mul`（`square_matrix` がクラス全体）、`segtree_sum`（`segment_tree` が任意のモノイドのクラス全体）、`monoid_lazy`（証明は任意の `T` で、元の入れ子 API を公開）。
- （解消済み 2026-11-19）`segment_tree`: 元の `SegmentTree<M>` のクラス全体（構築子 3 種・`set`・`get`・`product`・`product_all`・`search_prod_right`・`search_prod_left`、任意のモノイド `M`）を新方式で公開した。

- （解消済み 2026-11-11）入力範囲を狭めていた `segment_tree_beats` の公開版（`4*n` を `8*n+8` に変え、長さと子添字を32-bit intのまま計算）は公開を取り下げた。新方式で再公開するときは元の範囲を保つ。

### 3. 変換器の拡張（実装済み）と残り

実装済み（`verifier/ast_stream.py`、`class_lowering.py`、`class_split.py`、`vector_stl.py`、`clang_ast.py`）:

- `vector` をフィールドに持つクラス: フィールドを引数にしたメソッド。書き換えないスカラーのフィールドは値渡し。構成子は、スカラーのフィールドをメンバー初期化子の値を持つ局所変数にし、`vector` のフィールドは標準の構築子の契約に任せ、本体の文を関数にする。同名メソッドは引数の個数で区別する。
- クラステンプレート: 明示的な具体化（`template class X<long long>;`）を検証する。関数テンプレートも明示的な具体化を普通の関数として検証し、`op`のような元のhidden friendも、型だけのwitnessで本文を具体化して検証できる。namespaceテンプレートと併存する場合はモデル名の衝突を区別する。
- 静的メンバー関数、`std::numeric_limits<整数型>::min()/max()/lowest()`、`const` へ修飾変換された `this` でのメソッド呼び出し。

残り:

1. 可変scalar fieldは共通NProgram/Context経路で参照として生成・実行でき、UF候補の全5method、正常状態・資源・両constructorへの接続を持つ。公開UFは旧経路のままであり、別カウンタ/全methodの経路圧縮/元入力範囲への切替が残る。これは現行共通変換器が参照fieldを扱えないという意味ではない。
2. 元の入れ子class・メンバー関数template（`monoid_lazy` の元の形）、入れ子vectorを使う全旧APIへの適用、`std::string`、`std::set`/`map`、再帰、`double` の扱い。入れ子vectorの一部操作は共通Nested経路で対応済みだが、元API全体の検証とは区別する。


## 2026-10-15: GroupAffine::applyの参照APIを復元

公開group.hppのapplyは元のconst T&から値渡しへ変わっていた。コピーが観測できるTで挙動が変わるため、元の署名へ戻した。共通生成モデルとaffine_apply_correctは3つの読み取り専用参照へ更新し、別名を含む状態保存/結果/定数費用を扱う。C++では署名とコピー回数も確認する。公開部品数は増えておらず、他の未完了API/汎用性違反/各アルゴリズムの残作業は引き続き対象である。


UnionFindの元API/別カウンタ/全メソッド経路圧縮を保つ候補を `experiments/verification/data_structure/union_find.hpp` に追加した。詳細は [union_find_experiment.md](union_find_experiment.md)。元実装との全配列・カウンタ一致と共通生成NProgramの有限照合、経路圧縮の一般仕様/再帰との一致を確認する。候補root/same/size/unite/num_groupsは混合fieldのprepareからcallFuel/finishまで一般証明し、sizeの実成分要素数、uniteの2圧縮/union-by-size結合/同根保存/別counter1cell更新と最終Valid、num_groupsの根数と各要素の一意な成分代表へ接続した。構成子の確保・field初期化の処理は一般callerのprepareから全入力の実行と初期Validまで接続した。callerへのfield移行と一時領域解放を含む構成子専用constructFuelも一般証明した。prepareから構成子stageまでの正確なframe（旧buffer/capacity/limit/epoch、新bufferと権限の追加）は一般証明した。旧objectのscope条件下でfinish後までの全既存buffer/tag/epochと新buffer metadataの保存も一般証明した。任意の正常な取得済み参照の読取り保存と、旧ownerのgrant/read結果同値も一般証明した。構成子からVOKWF/初期Validと保存_nを読むnum_groupsへの接続も一般証明した。残るroot/same/size/uniteと連続呼出しを含む全クラスの前提接続、資源上界、対数高さ/償却解析、元API全体の監査は未完了であり、公開版の違反はまだ解消済みとしない。

UnionFindのroot後もVOKWF/型付きbuffer/全scalarCellを保持し、圧縮後stateへ2回目のrootを渡す一般証明を追加した。size/same/unite後の同様の再構成と全クラスの任意長連続呼出し・計算量等は未完了。

UnionFindのsame/size/unite/num_groups終了後もVOKWF/型付きbufferを返す一般証明を追加した。same/size/getterは全scalarCell保存、uniteはcounterと同cell別名の更新・別cell保持を扱う。全クラスの任意長呼出し列と計算量・元API等の残る義務は未完了。

UnionFindの両構成子から全5メソッドのクラス不変条件を成立・保存し、任意の有限な有効メソッド列が実生成プログラムで終了して配列長と不変条件を保つ一般証明を追加した。元callerのscalar/vector別名や資源・copy/move等の残る義務があり、公開版の違反と全experiments目標は未解消。

UnionFindの到達状態について、初期/圧縮/union-by-sizeで2^rank≤成分サイズと根rank0を保存し、任意有限メソッド列でrank≤log2(n)を導く証明を追加した。root単体のwork増分上界も導いた。償却解析と全メソッド列・構成子を含む時間/追加領域、copy/move等は未完了。

UnionFindの全5methodについてwork増分≤182log2(n)+405を導き、任意の有限な有効列m操作で開始work+m*(182log2(n)+405)以下を一般証明した。構成子終了後を基準とする実行モデル上界であり、構成子・追加領域・償却解析・copy/move等は未完了。

UnionFindの実構成子を含むwork上界を追加した。サイズ指定はn+引数nodes+30、その後m操作を含めn+引数nodes+30+m*(182log2(n)+405)、defaultは12+m*405の増分上界。追加領域・償却解析・copy/move等と全experiments目標は未完了。


- 構成子の追加領域に向け、`CppConstructorPeak`でscalar/fill/空確保の実step peakと、k scalar fieldsの復元live量+2k・finishの正確なpeak式を追加。過去peak、caller baseline、vector capacityを保持する。全stage/全method列のspace上界は未完了であり、work証明からspaceや償却を推定しない。


- `CppScalarComponents`と`UfConstructionPeak`で実生成構成子bodyのscalar単独/全体peakを合成。sizedはscalar定数7/全体10、defaultは5/6、memory/bindings各+2、base保存、正確なframeを証明。配列capacityを各scalar stepへ重複加算しない。prepare前callerからfinishまで、全method列のspace上界とcopy/move等は未完了。


- `UfConstructorSpace`で両構成子の引数評価→stage→移行/退役→field復元の領域を合成。実construct成功・Strong・workに加え、scalar live増分4、nested live増分n+1/default1、caller過去peakと予約束縛/式nodes/新capacityを含むpeak上界を証明。method列全体のspace、償却α、copy/move等と他分野の検証は未完了。


- 全NExpr/Container評価のstate/root権限保存と、実Frame.write/NStmt.writeで全bufferのowner/capacity/limit/epoch/長さ保存を追加。入れ子vectorと既存readonly参照の更新値・stale参照拒否を検査。UF全bodyの制御/scope/finishへの接続、操作列space・copy/move等は未完了。


- 全式評価のscope保存、scalar/write primitiveのheader/root権限/scope/返却種別保存、旧ownerが対象scopeにない場合の実retire/leave保存を追加。UF全5methodの生成bodyが対象fragmentであることを確認。制御構造runFuelへの合成と全method/列の効果・space等は未完了。


- `CppNoResizeRun`で制御全体、`CppCallFrame`で実prepare/body/finish/callのmetadata保存を接続。UF全5methodと任意の終了実列へ適用し、Strong/workが構成する任意有限有効列にも接続。構成子前からの総workと最終常駐領域増分（scalar4/nested n+1または1）、全buffer Signature、bindings/slots/scope/baseline/memory長とgrant検証結果保存を証明。一様peak・任意read/headerOwner/resolve・他owner値・償却α・copy/move等と残り全分野は未完了。


- `CppReferenceHeaders`でCallEffects下の既存read成功保存、両側wellFormed下で任意Referenceの成功/失敗同値を証明。UF全5method/実有限列へ接続し、Strong/workが構成する任意有限有効列へも接続。値の同一性、構成子で新登録されるgrantへの失敗同値、headerOwner/resolve、他owner値、一様peak/償却α/copy/move等は別義務。


- `CppHeaderAliases`と`UfReceiverAliases`で両側wellFormed下のnested buffer全lookup、headerOwner完全一致、resolveの成功/拒否とbinding/Signature保存を証明し、UF全5method・任意有限有効列のStrong/workへ接続。整数値の同一性、他owner値、一様peak、償却α、copy/move等と残り全分野は未完了。


- `CppExprPrefix`で全成功式のslots/binding prefixとrelease後frame完全復元、`CppFixedWrite`でlocal 0固定rootの実writeが他ownerの全buffer lookupを保存することを証明。scalar primitiveもTarget/frameを保存。binding index≠owner、一時nested child binding、readonly拒否を回帰検査。制御/call/UF有限履歴への値保存、一様peak、償却α、copy/moveと残り全分野は未完了。


- `CppFixedScope/CppFixedRun`でfresh scope終了の全lookup保存、固定local0書込みの制御全体（sequence/branch/while/scope/break）のTarget/binding/slots/他owner値保存を証明。UF全5生成bodyの分類とnested readを含む実loop/早期return/break/zero loopを回帰検査。成功runFuelの効果であり、終了の構成とcall/UF有限履歴への接続は別義務。一様peak、償却α、copy/moveと残り全分野も未完了。


- `CppPrepareTarget/CppFixedCall/UfReceiverValues`で先頭vector引数の実prepareからcallee local0 ownerを導き、実scalar finishと固定root制御効果を全UF method・任意有限履歴へ接続。他owner全buffer lookupを保存し、両側wellFormed下の他owner Reference.readの値/拒否Option全体も保存。Strong/workが構成する終了結果へ接続済み。nested read値引数、binding4≠owner2、UF混在12操作を検査。一様peak/償却α/copy/moveと残り全分野は未完了。


- `CppCallUnique`でfuel非依存の実call結果一意性、`VecWriteScalarPeak`で過去outerピークを混ぜない一般vector callのscalarピーク境界を証明。`UfRootScalarPeak`で実root bodyの終了構成と任意fuel成功へ接続。outer履歴1億の回帰検査でscalar値の不変と境界を確認。他4method、prepare上界と有限列の一様ピーク合成、tight storage/outer peak、償却α/copy/moveと残り全分野は未完了。


- `UfSame/Size/Unite/CounterScalarPeak`で残り4methodのscalar専用境界を実prepare/bodyへ適用し、任意fuel成功へ接続。`UfReceiverScalarPeak`で全5OperationをRepresents/有効入力とStrong/workが構成する終了結果へ統合。outer履歴1億の全5操作でscalar境界とmemory/storage結果を検査。init.scalarPeakのmethod prepare上界、有限列の一様scalar/outer/storage peak、償却α/copy/moveと残り全分野は未完了。


- `UfMethodPreparePeak`で1/2/3値式の実method prepareのscalar component上界を証明。`UfUniformScalarPeak`で全5methodと任意有限有効列の終了/Strong/workへ接続し、scalar peak≤max 開始scalarPeak (開始liveS+開始vector binding数+112)を証明。操作回数に依存せず、任意の成功fuel列にも結果一意性で適用。36操作と空列、outer履歴1億を回帰検査。tight storage/outer peak、償却α/copy/moveと残り全分野は未完了。


- `CppWritePeak/CppStoragePeak/CppCallStoragePeak/UfUniformStoragePeak`でwrite/fresh退役のstorageピーク等式を実制御/call/UF有限履歴へ接続。storage peak≤max 開始storagePeak (開始liveSpace+1-開始baseSpace)を操作回数非依存に証明。同じ終了/Strong/work/metadata結果で既存一様scalar境界も保持。nested control、base>liveでの飽和減算、混在24操作と空列を検査。outer履歴を含む総合、一様peakの構成子接続、償却α/copy/moveと残り全分野は未完了。


- `CppPeakComponents/CppEvalPeak/CppStmtPeak`でscalar/storageピーク単調性と履歴を分離したouter上界の関係Growsを、全成功Container/NExprとscalar/write primitiveへ証明。17種の成功式、nested一時binding解放、短絡、過去outerピーク1億・scalarピーク1億を検査。制御/scope/call/UF有限履歴へのouter接続、構成子からの総合、償却α/copy/moveと残り全分野は未完了。


- `CppPeakScope/CppPeakRun/CppPreparePeak/CppCallPeak/UfUniformPeak`でouter履歴を分離したGrowsを全NoResize制御、全対応引数型の実prepare/scalar call、UF全5method/有限履歴へ接続。Strong/workが構成する同じoutにscalar/storage境界と操作回数非依存のouter全体上界を証明。nested複数vector引数、scope/loop/return/break、履歴1億、混在24操作を検査。構成子前からの総合、償却α/copy/moveと残り全分野は未完了。


- `UfConstructorSpace`の構成子証明をcomponent版と既存statement wrapperへ統合し重複を解消。`UfConstructedPeak`で両構成子前から任意有限有効列までの終了/Strong/work/metadata・常駐領域とscalar/storage/outerの一様境界を接続。scalarはn/m非依存、storageは最終常駐領域+1、scalarは最終liveS+開始vector bindings+引数nodes+113で各開始peakとのmaxを取るモデル境界。n=0/1/17、default、alias/baseline/履歴、混在列と抽象INT_MAXを検査。償却α/copy/move/元汎用APIと残り全分野は未完了。


### UF特殊メンバー基礎（2026-10-18）

CppVectorCopyの新buffer/flatストアの一般コピー証明と、元・候補の全4暗黙特殊メンバー有限照合を追加。クラス全体のcopy/move生成・意味対応、償却α、公開版の既存違反は未解消。詳細はvector_copy_contract.md。全experiments検証は未完了。


### scalar vectorコピーのFrame基盤（2026-10-18）

root/childから新rootへのコピーとFrame延長・旧参照保存、新参照の取得と書込み分離、nested headerを重ねない領域境界を証明した。copy/move全クラス生成、UF Strongへの接続、償却αと公開版の違反は未完了。


### UFコピーの状態不変条件（2026-10-18）

新vector+scalar2セルの状態モデルで、コピー直後の元・先Strong、任意有効列のコピー先終了/Strongとwork境界を証明した。暗黙C++ AST生成・意味対応、操作列後の元receiver保持、copy全体のscalar/outer境界、代入/move/償却αと公開版違反は未完了。詳細はunion_find_copy.md。


### UFコピー先操作列後の元receiver/alias（2026-10-18）

copyReceiver状態モデルで、任意有効操作列の終了後の元・先Strong、全旧成功scalarCell/vector参照保存とworkを一般証明した。暗黙C++ copy ASTの生成・意味保存、copy全体のscalar/outer境界、代入/move/償却αと公開版違反は未完了。


### UFコピー前から操作列までの領域（2026-10-18）

copyReceiver状態モデルのコピー前から任意有効列までの全3peak/常駐領域を、両Strong・参照保存・workと同じoutへ接続した。暗黙C++ copy ASTの生成・意味対応、代入/move/償却αと公開版違反・他分野は未完了。


### 暗黙クラスcopy ASTの宣言監査（2026-10-18）

原UFと一般形のvector+scalar classを、元ヘッダー変更・アクセス制御無効化なしで実体化し、source/field/標準copy宣言identityと順序を監査する経路を追加。coverageはmember_identity_only。共通Lean生成・UF状態モデルとの意味保存、代入/move/償却αと公開版違反・他分野は未完了。


### 共通class copy評価器（2026-10-18）

CppClassCopyの宣言順profile評価器とUfClassCopyBridgeの任意state/Layout・失敗を含むwhole state同値を追加。const元とコピー先権限を分離し、n/countとvector長不一致も保持する。監査計画から直接評価器のprofile/copyを生成しUF bridgeへ接続。fieldとslotの対応/call siteは未完了で、暗黙copyのC++検証完了や公開昇格とは扱わない。代入/move/償却α、公開版違反と他分野も引き続き未完了。


旧UnionFindのquoted small_template.hpp→bits/stdc++.hのpristine include profileを固定Clangの同時JSON reportから再現。原sourceの暗黙copy監査とLean生成をUF bridgeへ接続した。これは当該copy profileの進捗で、copy call site/move/代入/クラス全検証の完了ではない。


### コピー元式と一時参照（2026-10-18）

CppFrameCopyの純定義を低層coreへ分離し、コピー元の式を評価してrow temporaryをreleaseした後にfresh owner/bindingを追加するCppCopyStatementモデルと一般補題を追加した。実終了/Extends/旧成功read・scalarCell保持と、source評価を含むnextからの正確なwork/storage資源を扱う。flat scalar vectorの通常NStmt新caseとAST生成を追加。クラスfield-slot・const instance viewとクラス全体のscope退去統合は未完了。クラスcopy全体や全experimentsの完了とはしない。

### 同一TUのclass field-slotと構成子export（2026-10-18）

暗黙copyの宣言監査と明示構成子stageを同じTUのFieldDecl ID/型/順序/permissionで結び付け、実slotからconstructFuelのexport引数を生成する経路を追加。UFの既存入口との全状態同値と、const/mutable/bool・shadowing local・初期化補助呼出しをLean/C++ UBSanで確認する。コピー先const profileはmutableを区別する。クラスcopy call site、一般の構築先const view、assignment/move、UF償却αと公開版違反・他分野は未完了。

### member copyの通常命令列（2026-10-19）

監査済みprofileからvector copyと宣言順scalar初期化の通常命令列を生成するバックエンドを追加。初期source検証からの正常終了、旧成功参照保持、結果配置、workと3peakの一般補題を型検査した。直接評価器との資源差を明示し、不正なfuture source slotを拒否する。class caller ASTと全method呼出し境界の統合、assignment/move、UF償却α、公開版違反と他分野は未完了。


### メソッド呼出し境界とcaller制御（2026-10-19）

既存NProgramのprepare/finishを通してscalar/bool結果をcallerのreadonly localへ保存するadapterと、列/scope/分岐/ループを組み合わせる制御層を追加。全5 UFメソッドの任意の許された有限列について、実終了、receiver不変条件、サイズ・回答数・追加slot数の保持を一般化した。実C++混在列とのUBSan照合とearly return/一時寿命を検査する。新caller AST frontend、一般const構築view、class return、copy/move代入/move、全caller資源、UF償却α、公開版違反と他分野は未完了。全件検査の確定結果はhandoff参照。


### 同一TUのclass reference caller（2026-10-19）

元record/標準roots/未展開free callerを同じdumpから収集し、FieldDecl/MethodDecl identity・型・const/mutableからCallerProgramと外部receiver呼出しを生成する経路を追加。入口scalar fieldsも参照として保持し、各methodの値引数は呼出し時に読む。UF全5methodは既存programとの定義上の一致、混在CPP callerはnative UBSanと照合する。const/mutableの別名receiver、同一arity overload、for incrementのtemporary scopeも検査する。class localの構築/copy、call condition/複合式、class return/assignment/move、一般const構築view、全caller資源と従来の未完了事項は残る。全experiments検証完了ではない。


### caller内のimplicit class copy（2026-10-19）

同じrecordの監査済みimplicit constructor signatureと元objectのDeclRef identityからlocal copyを生成し、vector+scalar fieldsを宣言順に追加する経路を追加。sourceの直前の変更、const/mutable、local同名shadow、block退去と旧参照保持を生成Lean/native UBSanで照合する。通常local構築を持つ未対応callerは黙って除外せず明示拒否する。class localの通常構築、move/assignment、class return、一般const構築view、全caller資源、UF償却α・公開版違反・他分野は残る。最新の確定all結果はhandoff参照。


### constructorのtyped export views（2026-10-20）

構築中の初期化権限とexport後のconst/mutableを分け、fresh field bindingsのviewだけを制限するモデルと一般補題を追加。scalar cell/slot/address、物理frame state/root flags、work/3peak、元callerの既存binding参照を通常exportとの関係で保つ。同じclass metadataからexportViewFuelを生成し、mutable int/bool、declared const vector/scalar、型/件数/権限拒否を生成Lean/native UBSanで検査する。通常local構築のcaller AST接続、move/assignment、class return、全caller資源と従来未完了事項は残る。全experiments検証の達成ではない。


### 通常class local構築とvoid methodのcaller接続（2026-10-20）

同じTUの元constructor ID/signature・FieldDecl・実slotを使い、default/sized/const localをconstructor-view helperへ接続。entry receiverなし/未使用の構築も黙って省かない。constructor内部のthis-methodは初期化済みfieldsへ対応し、void methodは独立call boundaryで更新を保って続行する。UF全5method、copy、scope/break、const/mutable int/bool、参照引数、overloadを生成Lean/native UBSanで照合する。implicit default、constructor内部calleeのearly return、bare void return、vector/class return、move/assignment、複合call、全caller資源と従来の未完了事項は残る。


### bare void returnとvoid caller（2026-10-20）

NStmt末尾のretUnitとunit/some unitのfinishを追加し、void/constructorのReturnStmt子なしを型に応じて生成する。void free callerはunit result kindで実行し、値なしreturnをscalarへ偽装しない。local退去と元vector/scalar aliasの更新、constructor fields exportを生成Lean/native UBSanで照合する。公開1778theorem statementsは維持、依存閉包19変更/retUnit1追加は旧scratchとの実比較と意味レビューを行う。constructor内callee early return、move/assignment、vector/class return、複合call、全caller資源など従来の未完了事項は残る。


### 構築子・外部methodの既定引数（2026-10-20）

同じTUの元parameter initializerを使い、構築子と外部receiver methodの省略引数を既存の純scalar/reference引数規則へ接続する。展開された既定式のnode identity/構造、整数変換方針、明示指定時の非評価を検査し、省略時の副作用は拒否する。内部this-callのinliner、任意の副作用/global object、implicit default/delegation、move/assignment、class/vector return、全caller資源、UF償却αと既存の公開版違反・他分野は未完了。全件検査の確定結果はhandoffを参照する。


### UnionFindの履歴rank（2026-10-20）

元のsize値から求める根のlog2 rankと、親方向への厳密増加を別のghost不変条件として保持する証明を追加。経路圧縮、サイズによるswap付き結合、生成済み全5method、両構築子からの任意の有効な有限操作列へ接続する。実state/数学的不変条件や実終了の既存条件を維持する。これは償却αの証明に向けた不変条件であり、rank分布・potential・実仕事量の償却対応は未証明。詳細はdocs/union_find_history.md、確定した検査結果はhandoffを参照する。公開版違反と他分野を含む全experiments目標は未達。


### UnionFindの成分内rank分布（2026-10-20）

実際のsize結合履歴から、成分size s・閾値t=2^k・rank≥kの個数cについて、s<tならc=0、t≤sならc*t+t≤2*sを保つ証明を追加。圧縮・サイズswap付き結合・生成全5method・両構築子からの任意の有効な有限列へ接続する。点ごとのHistoryのみでは不足する反例も検査する。全成分の集約、level/index potential、実走査/書込み/仕事量の償却対応は未完了。詳細はdocs/union_find_population.md、確定検査結果はhandoff参照。全旧ライブラリの検証完了ではない。


### UnionFindの全体のrank分布（2026-10-20）

Valid forestの全成分がrange nの重複なしの分割になること、成分サイズ/filtered countの和を証明し、rank≥kの全node数cに対するc*2^k≤2*nを導く。生成全5method・両構築子からの任意の有効な有限列へ接続し、既存Represents/HistoryWithPopulationを維持する。全体上界をconstructorの入力前提に置かない。level/index potential・実走査/書込み/仕事量・償却αは未完了。詳細はdocs/union_find_global_population.md、確定検査結果はhandoff参照。他分野と公開版違反を含む全experiments目標は未達。


### UnionFindのnode potential基礎（2026-10-20）

実size結合でのrank増加高々1、標準2引数Ackermann再帰と固定引数/対角逆関数の比較、非根nodeのlevel/indexとpotentialを追加。各圧縮node（rank0含む）の非増加を実Compressed関係へ接続し、実生成root callの終了とRepresentsを保持する。全forest potential・結合時の増加・探索例外node数・実2-pass仕事量・列全体の償却時間は未完了。詳細はdocs/union_find_potential.md、確定検査結果はhandoff参照。公開版違反、caller資源、他分野を含む全experiments目標は未達。


### UnionFindの全forest potential（2026-10-20）

根alpha*rank・非根nodePotentialの全node和を定義し、初期値0、圧縮の非増加、実size結合の増加高々alpha(n)を証明。全5method・任意の有効な有限列・両構築子に接続し、potential増加をunite呼出し数*alpha(n)で抑える。これは仕事量ではなくpotentialの上界。深さ3の8-node木のモデル/native UBSan、他root/参照保持、2-node結合のpotential増加例を検査する。例外node数・実2-pass仕事量・償却時間は未証明。詳細はdocs/union_find_forest_potential.md、確定結果はhandoff参照。公開版違反、caller資源、他分野の義務は未完了。

### UnionFind rootの実仕事量の償却上界（2026-10-20）

親リンク列の一意性/正確なdepthから生成rootの仕事量を91*経路長+142で抑え、level/indexの経路課金と全forestのpotentialへ結び付けた。root_amortizedは実終了・Represents・Historyを保ち、仕事量+91*更新後potential≤旧仕事量+91*旧potential+324*(alpha(n)+1)を示す。rank0/根/小さいnも含む。全5method・任意操作列の仕事量、caller資源、公開版違反、他分野は未完了。詳細はdocs/union_find_path_amortized.md、確定検査結果はhandoffを参照する。

### UnionFind全5methodと操作列の実仕事量の償却上界（2026-10-20）

生成済みsame/uniteの2回の探索に、それぞれ圧縮前後のValidから導いた正確なdepthを適用した。全5methodを統一し、任意の有効なm操作についてWout+91*Φout≤Win+91*Φin+769*m*(alpha(n)+1)、両構築子を含めたO(n+m*(alpha(n)+1))の仕事量上界を証明。サイズswap/同根/実count更新、実結果のRepresents、履歴rankを維持する。深さ3から長さ1になる2回探索、全5method、n=0/1をモデル/native UBSanで検査。候補C++/旧定理は変更しない。任意callerへの全資源接続、copy/move等、公開版違反、他分野は残るため全experiments目標は未達。詳細はdocs/union_find_method_amortized.md、確定検査結果はhandoffを参照する。

### vectorコピー代入の寿命基盤（2026-10-20）

UF等の暗黙コピー代入に向け、自己代入・容量再利用・再確保のflat storeモデルを追加。生き残る先頭参照を保ち、縮小で破棄した末尾参照が再拡張で復活しない要素寿命世代を証明した。元/他bufferの参照保存と資源式を接続し、固定GCCのint/long longをASan/UBSanで照合。既存Frame/NState、暗黙class operator=のAST生成/意味対応、scalar代入とmoveへの接続は残る。全experiments目標は未達。詳細はdocs/vector_copy_assignment.md。

### コピー代入のFrame接続（2026-10-20）

TrackedFrame/refで要素寿命を保持し、既存のresolve/grant/object/commitにコピー代入を接続。実終了/wellFormed・型/権限・元/他参照保存、成功した任意コピー代入列での無効参照の非復活、無効参照からの書込み拒否、nested liveSpace/baselineによる資源式を証明。親reserve後のimmutable grantと古いchild binding拒否、縮小再拡張をモデル/native ASan/UBSanで検査。NState/NProgramと暗黙class operator=の生成/意味対応、scalar宣言順代入、move/他分野/公開版違反は残る。詳細はdocs/frame_copy_assignment.md。

### クラスコピー代入評価器とNState/ghost対応（2026-10-20）

CppClassAssignでvector代入→宣言順scalar読書き→代入先ObjectRef返却を評価する。scalar部分は既存NStmt.assign/Command/runFuelに一致し、初期の型/権限条件から終了を導く。frameのデータ射影が世代に依存しないことと、任意の世代での実成功への持上げ、クラス代入列での旧無効参照の非復活を証明。slots/scalar memory長/binding保持、正確なモデル仕事量、定数scalar一時領域のpeak境界を確認し、GCC/ASan/UBSanで照合。暗黙operator=のAST監査・生成・実caller境界、混在寿命操作列、move/公開版違反/他分野は残る。詳細はdocs/class_assignment.md。

### 暗黙class copy operator=のAST監査/profile生成（2026-10-21）

class_assign.pyで使用済みの暗黙copy operator=を同一TUに実体化し、this/source/FieldDecl、標準vector copy assignment callee、宣言順scalar load/write、*this戻り値を監査してCppClassAssign profile/呼出しを生成。候補UF生成profileと既存profile、任意stateの評価器呼出しを照合し、変異/特殊化/別TU/source改変の拒否、mixed型とcopy ctor非依存、旧copy-onlyを検査。caller field slot/layoutと実代入式の生成・意味対応は残り、class assignment全体の完了とは扱わない。詳細はdocs/class_assignment_audit.md。


### scope破棄・返却moveと暗黙destructor監査（2026-10-22）

[scope破棄](move_destroy.md)、[所有vector返却](move_return.md)、[暗黙destructorの宣言監査](class_destroy.md)を登録した。逆構築順、元要素grantと返却先の寿命、正常入力からの終了、所有/型/範囲不変条件とwork/peakの上界をモデル上で確認する。destructor監査は元FieldDecl逆順と同一TUの標準vector destructorを確認するmember_identity_only段階で、元caller/body/returnの一般生成接続は残る。176登録checksの全件検査と独立kernel検査は成功した（詳細はhandoff）。公開UFの経路圧縮・別カウンタ・入力範囲の違反は解消しておらず、表のUF状況も「一部」に修正した。全experiments検証は未完了。


### class move代入評価器と監査Profile生成（2026-10-22）

[Class move代入](class_move_assignment.md)にContext上のvector move→逐次scalar代入→target参照返却を登録した。元入力からの終了、全Optionのscalar評価器一致、heap不変条件・非復活、metadataとwork/live/heapPeak/scalarPeak/合成peakを証明する。元implicit operator=の監査から型/順序のProfileと実呼出しを生成し、UFとmixed型境界値をLean/native ASan/UBSanで照合した。177登録checksの全件検査と独立kernelは成功した。元callerのFieldDecl→ObjectRef slot、実代入式、move構築/返却/destructorと通常method bodyの生成接続は残り、公開UFの既存違反と全experiments目標は未解消である。

### 非resize結果のpayload戻し込みと全Frame/Context射影（2026-10-22）

[非resize結果の戻し込み](move_restore.md)を登録した。実runFuel後のvector payload・scalar更新・counterを同じallocation/header/grant/世代へ戻し、正常な形状・型・所有条件からの成功、保持/非復活、再射影したFrame/Context全体と実afterの一致を一般証明する。178登録checksの全件検査と独立kernelは成功した。終状態のshape一致だけでは途中resize不存在を証明せず、Allowed等の実行列側の証拠を要求する。実callFuel/finishからの条件導出とscalar返却、元caller AST生成、割当/resize/nested/異種vectorと任意混在寿命列は未接続。公開UFの既存違反と他旧ライブラリの未検証は残る。

### scalar call結果のContext接続と旧UF move後method（2026-10-22）

[scalar call戻し込み](move_call_restore.md)は実call finishからの型・metadata・形状保持と全状態/返却値の対応を登録した。旧UF candidateのclass move後5method、sameの正常条件からの終了証明との接続、旧grant/世代と失効参照、元C++ candidateのnative ASan/UBSanを確認した。179登録checksの全件検査と独立kernelは成功した。source caller生成とghost履歴を除く物理call準備領域は未接続であり、公開UFの既存違反と全experiments検証は未完了。

### Context-native call準備と正常finish・資源式（2026-10-22）

[Contextで準備するcall](move_prepared_call.md)を登録した。参照履歴を予約量に含めず、実bodyからのwellFormed保持、正常な返却/memory条件からのfinish構成、全状態戻し込みとfinishのwork/peak式を証明する。旧UF move後sameに一般定理を適用し、grant履歴2/200件で準備memory14と結果/counter一致を有限確認した。180登録checksの全件検査と独立kernelは成功した。各methodのbody証明と全資源、元caller生成、公開UFの相違と他旧ライブラリは未完了。

### callee binding整理と旧UF rootのContext正常call（2026-10-22）

[callee binding整理](move_call_bindings.md)と[旧UF rootの正常call証明](union_find_compact_root.md)を登録した。元Forest/型/範囲・QS/FWから実bodyとcallの停止、返却rootと圧縮payload、workとbaselineを差し引くscalar/heap/合成peak上界を導く。body/finish/restore成功を入力仮定にしない。move後UFに一般定理を適用し、binding解決・alias・旧grant更新・失効保持も検査した。181登録checksの全件検査と独立kernelは成功した。元callerのAST/prepare/QS/FW生成、他methodと償却・任意混在列、公開UFの既存相違と他旧ライブラリは未完了。

### 元same/sizeのContext正常callとscalar memory保持（2026-10-22）

[query証明](union_find_compact_queries.md)にsame/sizeの実body・call停止、圧縮payload、Connected判定、workとbaselineを差し引くpeak上界を登録した。sizeは元クラスのValidからcomponent要素数との一致とValid保持も導く。一般finishのmemory対応を強め、root/same/sizeの_n/countを含むcaller scalar memory保持をpostへ明記した。182登録checksの全件検査と独立kernelは成功した。unite/count、償却/任意混在列、元caller AST/prepare/QS/FW生成、公開UFの既存相違と他旧ライブラリは残る。

### 元unite/num_groupsのContext正常call（2026-10-22）

[統合とカウンタの証明](union_find_compact_mutation_count.md)にunite/num_groupsの実body/call停止、更新payload/Valid、counterだけのupdatedMemory更新と保持、workとbaselineを差し引くpeak上界を登録した。getterはForest/Weights/Validやn=vector長を要求せず、moved-from/空vectorとi32全範囲を保つ。183登録checksの全件検査と独立kernelは成功した。候補5methodの個別callは揃ったが、元callerのAST/FieldDecl/ObjectRef/prepare/QS/FW生成、償却/任意混在列、公開UF相違と他旧ライブラリのverifyは未完了。

### FieldDeclからのContext method receiver生成（2026-10-22）

[receiver生成](context_method_receiver.md)を登録した。同一TUの宣言ID/順序/型/参照mode/権限を照合し、ObjectRefからContext callへ引数を生成する。元UF全5programのcanonical modelとの一致、一般転送、mixed型とfield/external mutable-ref aliasのLean/native照合、対象外profile/body・変異・source改変拒否を確認した。184登録checksの全件検査と独立kernelは成功した。元free caller ASTと評価順、正常状態からprepare/QS/FWの自動構成、旧backendのalias条件、償却/混在列、公開UF相違と他旧ライブラリは残る。

### receiver引数からのprepare/compact/QS構成（2026-10-22）

[receiver配置証明](move_receiver_layout.md)を登録した。元header/参照権限・counter cellと型妥当な値列から実prepareSavedの成功とmemory/bindings/slotsを構成し、実resolve結果からprepareArgumentsへ接続する。prepared view/slotsから実compact成功とQSも構成する。元UF全5methodへの適用、readonly/moved-from scalar保持、不正型/値域/権限拒否を検査した。185登録checksの全件検査と独立kernelは成功した。UF固有fields/FWの一般構成、元ObjectRef/引数評価からの正常call・償却接続、任意混在寿命列、公開UF相違と他旧ライブラリは未完了。

### 元UF receiverのfields/QS/FW構成（2026-10-23）

[元receiverのfields/QS/FW構成](union_find_receiver_layout.md)を登録した。実resolve結果と元header/readable/所有関係・allocation妥当性から実prepare/compact成功と正確なfields/QS/FWを構成する。全5methodへの一般定理適用、rootの正常終了/圧縮とmoved-from空vectorのgetter正常終了・元count返却、readonly権限を確認した。186登録checksの全件検査と独立kernelは成功した。元ObjectRef/式評価からの一般resolve構成と正常call/償却への接続、caller全体・任意混在寿命列、公開UF相違と他旧ライブラリは未完了。

### pure式と元fieldから実receiver引数評価を構成（2026-10-23）

[pure receiver引数評価](move_receiver_resolve.md)を登録した。任意長の同一Ty pure scalar式列の型/denote条件と元field cellから実resolve成功と型付きsaved列を構成する。全5methodのresolve、算術式を含むrootのresolve→prepare→compact→QS/FW→正常call/圧縮、moved-from field保持、unsigned wrapとsigned overflow拒否を確認した。187登録checksの全件検査と独立kernelは成功した。元ObjectRef/field slotからの一般条件構成、生成wrapper/任意caller/副作用・評価順、償却/任意混在寿命列、公開UF相違と他旧ライブラリは未完了。

### 元ObjectRef配置と生成receiver評価定理（2026-10-23）

[元ObjectRefのfield配置と生成評価定理](move_object_receiver.md)を登録した。slot/binding/memoryからscalarCellとcapture/resolveを構成し、同一TU schemaに基づく全methodのarguments_of_fieldsと、対応する構造のresolve_of_receiverへ接続する。元UF全5method、moved-from元field保持、別名classとmode/型/権限変異を検査し、既存mixed/alias/native検査も維持した。188登録checksの全件検査と独立kernelは成功した。元callerからObjectRef/正常配置を導く一般接続、生成wrapperの正常call/償却/任意混在寿命列、構築/返却/破棄、公開UF相違と他旧ライブラリは未完了。

### 元ObjectRefからのroot/getter正常call合成（2026-10-23）

[元ObjectRefからの正常call](union_find_object_call.md)を登録した。元Receiver/heap・式の条件から共通prepareと正確なQS/FWを構成し、rootの停止/圧縮/Forestとgetterの元count返却、既存work/peak/memory/payload postを一般に導く。再生成したsource wrapperへ転送し、moved-from getterも確認した。189登録checksの全件検査と独立kernelは成功した。same/size/uniteのこの経路への合成、元callerからObjectRef/正常配置を導く一般接続、償却/任意混在寿命列、構築/返却/破棄、公開UF相違と他旧ライブラリは未完了。

### 元ObjectRef経路で全5methodの正常callを合成（2026-10-23）

[same/size/uniteのObjectRef正常call](union_find_object_methods.md)を登録した。共通prepareから各正常callを構成し、Connected/Weights/component cardinality/Valid・countAfter/updatedMemoryと既存work/peak/memory/payload postを維持する。生成source wrapperへの転送と、初期Validから作った別成分状態のcounter2→1・他scalar不変を一般postから確認した。190登録checksの全件検査と独立kernelは成功した。元callerからObjectRef/正常配置を構成・保持する経路、償却/任意混在寿命列、構築/返却/破棄、公開UF相違と他旧ライブラリは未完了。

### 成功callの配置/heap条件と次getterへの接続（2026-10-23）

[呼び出し後の配置・heap条件保持](move_call_layout.md)を登録した。実成功したcompact Context callのrestoreから元slot/binding/header/view/長さ/baseline等を保持し、型妥当性・所有/readable/scope条件を結果へ引き継ぐ。更新memoryから同じObjectRefのReceiverを構成し、別成分unite→getterの両正常終了・返却1・memory保持を一般定理で確認した。191登録checksの全件検査と独立kernelは成功した。結果payload/UF Validの次状態対応、元caller/constructorからの正常配置、償却/任意混在寿命列、公開UF相違と他旧ライブラリは未完了。

### 実currentBuffer/payloadと次UF callの接続（2026-10-23）

[実currentBufferとpayloadの対応](move_call_payload.md)を登録した。元header/現在bufferと結果projectのlookup/itemsから実結果dataを構成し、uniteのpayload/UF Validを同じObjectRefへ引き継いで次rootまで正常終了を確認した。空headerのpayload/容量0と旧target grant失効保持も検査した。192登録checksの全件検査と独立kernelは成功した。全5methodを束ねた状態不変条件とその保持、元caller/constructorの正常配置、償却/任意混在寿命列、公開UF相違と他旧ライブラリは未完了。

### 通常UF状態と任意長メソッド列

[通常UF状態の全5method保持](union_find_object_state.md)と[任意長メソッド列](union_find_object_trace.md)を登録した。元ObjectRef・実currentBuffer/fields/UF Valid/heap条件を各call後に保持し、初期Stateと元の添字条件から任意有限列の正常終了、結果列、最終State、各stepの返却意味と実preparedからの仕事量上界を導く。193件と194件の登録checksの全件検査と独立kernelは成功した。元caller/constructorからの初期State、準備費用を含めた列全体の資源合成/償却、寿命操作との混在、評価順/副作用、公開UF相違解消と他旧ライブラリは未完了。

### 引数評価・準備を含むUF列全体の仕事量

[一般引数評価/準備費用](move_argument_work.md)と[元ObjectRef UF列の仕事量](union_find_object_trace_work.md)を登録した。実引数の純粋式node数・参照費用・callee準備費用を合成し、各callで7+2*arityをbodyWorkへ加え、中間Stateと実Stepを持つChargesで列全体の上界を導く。元の正常終了/返却意味/State保持を維持する。196登録checksの全件検査と独立kernelは成功した。各中間rankに依存する和であり、log/α償却・列全体のpeak、元caller/constructorからの初期State、寿命操作との混在、公開UF相違解消と他旧ライブラリは未完了。

### 実成功fuel列へのUF証明転送

[compact Context呼び出しの成功一意性](move_call_unique.md)と[実ObjectRef呼び出し列への証明転送](union_find_object_trace_actual.md)を登録した。fuel追加時の成功保持と異なるfuel成功結果の一意性から、供給された実callに対応するStep、実scriptの結果State/History/Charges/work上界を構成する。元の正常終了の存在構成は維持し、moved-from弱getterも一般一意性で扱う。197登録checksの全件検査と独立kernelは成功した。列全体のheap/全peak・償却、元caller/constructorからの初期State、寿命操作との混在、公開UF相違解消と他旧ライブラリは未完了。

### UF列の一定ヒープ上界

[元ObjectRef UF列のheap peak](union_find_object_heap_peak.md)を登録した。元header/allocationのHeadersLiveを明示し、実prepare/compact/FWと物理生存量を照合してmax(初期heap peak,初期liveSpace+1-baseSpace)の上界を得る。実restoreの生存量/基準量/Header対応保持から任意長列へ合成し、新測定基準での追加heap≤1と正常終了/意味/仕事量も同時構成する。198登録checksの全件検査と独立kernelは成功した。スタックを含む全peak・償却、元caller/constructorからの初期State/HeadersLive、寿命操作との混在、公開UF相違解消と他旧ライブラリは未完了。

### 全5methodのscalar/過去の全体peakの分離

[一般compact scalar実行とroot](compact_scalar_peak.md)、[全5methodの実scalar上界](union_find_object_scalar_peak.md)を登録した。PRWのlocals/needとsoundWの独立SPB、実prepare/compact/body/finish/restoreを合成し、過去の全体peakをscalar上界へ含めずに評価する。全5methodの返却型と意味を保持し、過去の全体peak1000000を保ったままroot scalar≤91、各methodの共通scalar≤111とEffectを確認した。200登録checksの全件検査と独立kernelは成功した。元caller量によるprepared評価、列全体の一定scalar/全peak、初期State/constructor、償却、寿命混在、公開UF相違と他旧ライブラリは未完了。

### 引数評価・準備を含む任意長UF列の一定scalar上界

[実引数評価/準備のscalar量](move_argument_peak.md)と[列全体の一定scalar上界](union_find_object_uniform_scalar_peak.md)を登録した。元memoryまでにbaseline条件を狭めずraw footprintを評価し、全5methodの実preparedを元caller量へ戻す。Layout保持から操作数に依存しないscalar予算を合成し、正常終了/全History/Charges/work/heapと同時構成する。基準量9が元memory長4を超えるStateでも任意列を検査した。202登録checksの全件検査と独立kernelは成功した。全体peakの一定上界、初期State/constructor、償却、寿命混在、公開UF相違と他旧ライブラリは残る。

### UF任意長列の意味・仕事量・全体peakの同時保証

[実callの全体peak合成](move_call_outer.md)と[UF列全体の全体peak](union_find_object_total_peak.md)を登録した。pure resolve/prepareのscalar単調性/heap保持、本体component単調性と実finish/restoreから、全体peak≤max(初期全体peak,一定scalar予算+一定heap予算)を導く。新測定ではmax(bindings数+5,slots数+101)+1の抽象追加領域上界となり、任意有限列の意味/workとscalar107/heap1/全体108を同時に検査した。204登録checksの全件検査と独立kernelは成功した。元caller/constructor初期State/HeadersLive、rank/償却、寿命混在、公開UF相違と他旧ライブラリは未完了。

### 公開 UnionFind の const API を保つ切替準備（2026-10-25）

公開切替用 fixture の通常 5 method は既存候補の生成 NProgram と同一であり、元の圧縮 API と公開済みの const query overload を併存させる。`Proofs/UfReadCursor.lean` は追加 scalar bindings を保つ読み取り専用の根探索の一般証明を提供する。実 const helper 本体・query 内ループとの AST 生成対応と native 境界は `tests/test_uf_read_cursor.py` で確認する。詳細は [追加フィールドを保つ読み取り専用の根探索](union_find_read_cursor.md)。公開ヘッダーの違反解消や const query 全体の Context 呼出し証明はまだ完了しておらず、棚卸しの完了フラグは変更しない。

### 公開切替候補の const query 本体（2026-10-25）

`Proofs/UfReadInline.lean` / `UfReadQueries.lean` は const helper の引数捕捉と展開、same/size/num_groups の guard から最終 return までを一般証明する。元 memory/bindings/配列を保持し、rank に関する仕事量と本体 need の上界を示す。正規 AST 生成モデルへの適用・境界は `tests/test_uf_read_queries.py`、条件と限界は [const query 本体](union_find_read_queries.md) を参照する。元 Context prepare/finish と caller の 3peak への接続・公開ヘッダー切替は未完了で、棚卸しの完了フラグは変更しない。

### const query の readonly 元receiverからの実呼出し（2026-10-25）

`Proofs/CppMoveReceiverPermissions.lean` / `UfReadPrograms.lean` / `UfReadBody.lean` / `UfReadCall.lean` は、readonly 元field/view/headerから実prepare・compact・本体・finish/restoreと返却/対象配列保持を構成し、prepared基準のworkとinitialを含む3peak上界を保証する。const3program全体/引数写像のAST対応、一般定理のreadonly具体例への適用、moved-fromの実getterは `tests/test_uf_read_call.py` で確認する。[条件・計数と残件](union_find_read_call.md)を参照。caller-only資源への合成、全payload/寿命、公開切替・他旧APIは未完了。棚卸し完了flagは変更しない。


### const 呼出しの caller-only 資源式と意味・owner の接続（2026-10-25）

`UfReadPrepareBudget.lean` は引数評価・prepare を含む全仕事量と、元callerだけの3peak上界を構成する。scalarBudgetから履歴totalPeakを外し、vector長/heap量をscalar上界へ混ぜず、scalarLive+式nodes+caller slot数+49の保守的上界を得る。sizeの成分要素数、sameのConnectedとの同値、保持ownerが元buffer.ownerと一致することも明示した。詳細は [readonly実呼出し](union_find_read_call.md)。全payload/寿命・公開切替・他旧API/全experimentsは未完了、棚卸し完了flagは変更しない。


### readonly UF の全 payload・参照保持（2026-10-25）

`Proofs/UfReadValues.lean` は元receiver条件からconst3callを構成し、全ownerのbuffer/全既存reference read/元memoryとLayout/receiver値を保持する。異なるlive scopeの別mutable UF、有効/古いepochの参照、readonly size後の別UF uniteも `tests/test_uf_read_call.py` で確認する。詳細は [全payload・参照の保持](union_find_read_values.md)。scope終了/copy export/長い操作列・公開切替・他旧API/全experimentsは未完了、棚卸し完了flagは変更しない。


### 公開UFの構成子とメソッドを同じソースから生成（2026-10-25）

`context_class_ir` は切替fixtureの両構成子/export/copy profileと全メソッド/receiver写像を一括生成し、既存の通常5/const3programと両構成子・copy profileへの一致を検査する。途中source差替えや未対応のresizeメソッドを拒否する。詳細は [クラス生成経路](context_class_converter.md)。公開backend/モデルの切替、元実装との差解消、任意寿命・他旧ライブラリの検証は未完了で、棚卸し完了flagは変更しない。


### 公開切替候補の実source wrapperと構成子export（2026-10-25）

`Proofs/Generated/UnionFindPublicCompat.lean` は厳密な宣言範囲を検査した同じfixtureから生成し、`UfPublicSource.lean` が通常5/const3methodの実wrapperと両constructor exportへ元の全成功・意味・保持・work/3peak証明を接続する。readonly queryは有効UF不変条件とhistorical rankから下降rankを構成し、実size/same callのworkを16 log2 n /32 log2 nに関するcaller基準式で抑える。[条件と残件](union_find_public_source.md)を参照する。公開header/TOML/一次proofの切替、implicit copy/move・scope・任意寿命混在と他の旧ライブラリは未完了で、棚卸し完了flagは変更しない。


### copy結果のContext exportと元/先receiver保持（2026-10-25）

`UfCopyContext` は元readonly receiverからmutable/const先の実copyClassとContext exportを構成し、_num_groups/_nを独立に保つ。`UfCopyContextPreserve` は元field/receiver/Stateを保持し、empty headerのghost owner変更もitems等の保持で扱う。`UfCopyNewState` は有効な元UFからコピー先の可変Stateを構成する。work n+4、scalar増分4、常駐heap n+1/一時peak n+2と3peakを示す。`UfCopyReadReady`/`UfCopyCounterCall` は任意の先権限についてcopy後const getterの正常終了・元counter返却・合計work≤元+配列長+14とgetterによる保持/資源条件を構成する。`UfCopyReadQueries` はcopy後const size/sameの正常終了・意味・合計workと保持/資源条件、および有効UF/Historyからの対数系を示す。[条件・検査・未完了事項](union_find_copy_context.md)を参照する。任意caller/assignment/move/scope/寿命混在・公開切替・他旧ライブラリは未完了で、棚卸し完了flagは変更しない。


### 順序生成から全方位木DPへの前提の接続（2026-10-31）

`TreeOrderToDp` は `tree_order_correct` の順序の性質を `TS` へつなぐ。辺の親子分類と逆辺を別途要求し、TOだけでは不十分であることを三角形の反例で検査する。実C++でも生成した順序を全方位DPへ渡して比較する。一般の方針型Pや元Treeクラス全体の検証完了には引き上げない。


## 2026-10-31: Beats の容量条件と復帰検査の結果

Beatsの登録済み条件付き定理は、実スタック256に対しLensがnode容量Lを要求するため、n≥32の実構築状態へ適用できない。[詳細と未解決事項](segment_tree_beats.md)のとおり、節点/スタック容量を分離して解消する。構築とchmin本体の一般化草案は直接Lean検査を通したが、正本への登録・公開Callと残る操作への接続は未完了。

全59部品の復帰ゲートBは、227登録checks、C++/生成モデル照合、Lean build、49923宣言監査、183変更moduleのLean kernel replayを通過した後、独立nanodaがSIGABRTで終了した（実handle30374、終了1）。全件成功とは扱わない。独立検証の失敗時にもstdout/stderrを保存し、終了状態と厳密な成功メッセージを検査する修正を加え、失敗/不正メッセージ/正常終了の回帰検査を通した。全experiments目標は未達。


## 2026-11-01: Beats容量分離の構築とchmin本体

[容量分離補助証明](segment_tree_beats.md)としてBeatsCapCtor/BeatsCapChminを登録した。一般のnについて中点分割木の高さとS=256の予算を示し、S≥34の構築と、chminの実生成メソッド・表現保存へ接続する。旧Lensでは扱えないn=32/L=264/S=256の実長さから構築後の表現を導く回帰例が成功した。公開Call・他操作・独立カーネル監査への接続は未完了であり、元クラス全体と全experimentsの完了には数えない。


## 2026-11-01: Beats全6操作と公開Callの容量分離

BeatsCapCtor/Chmin/Update1/Update2/Update3/Calcの6補助moduleを登録し、構築と全6操作の生成本体・意味保存・公開CallへL/Sを分離した条件を接続した。公開側はProofs.BeatsSeparate名前空間へ追加し、旧定理を保持する。全体build1742対象、n=32/L=264/S=256の構築と公開BFreshSの回帰検査が成功した。公開仕様は2419→2461roots、6090→6141閉包で既存変更0/削除0。共有829modules/228checks/103docs、公開59部品。C++source変更なし。独立監査と全件検査、実allocationからcallerの初期表現を構成する証明は未完了。


## 2026-11-01: 確保を含むBeats構築段階とヘルパー展開

[構築段階でのメソッド呼出し](constructor_stage_methods.md)を追加した。共通AST変換器が構築済みフィールド局所変数をthis呼出しへ渡し、同一宣言IDのメソッドを展開する。可変scalar参照がフィールドを別名参照する際に古い値を捕捉する不具合も修正し、モデル/Cpp/UBSanの回帰例で確認した。

実Beatsの15本のvector確保を含むProofs/Generated/BeatsConstructionStage.leanを登録し、実ソースからの全文生成一致・型検査、確保順/型/スタック256、本体のvectorスロット置換による既存モデルとの構文一致を検査した。新規5検査、UF構築3検査、constructor layout1検査、Context methods6検査が成功した。確保から初期表現を構成する一般証明、評価器の置換の意味保存、クラスexport/寿命と確保費用は未完了。公開仕様2461/6141は変更なし。共有830Lean modules/229checks/104docs、公開59部品。


## 2026-11-01: Beats構築のスロット置換補題

[スロット置換](beats_slot_cycle.md)を登録し、先頭16スロットの循環置換と逆置換、vector/scalarの読取り、型付きscalarCell/envOfの対応、既存の格納内容/権限/仕事量/peak/slot数の保存を示した。CppSlotRenameは任意添字写像の式変換とscalar補助評価・nodes/scalarOnly保存を扱う。状態付き評価器では課金とlocal/literal/variableまでであり、配列size/read、複合式、命令列/ループ、実確保からの前提構成は未完了。元の4*nから8*n+8へのintサイズ変更による入力範囲縮小も違反一覧へ追加した。巨大入力を実確保した検査ではない。


## 2026-11-01: 元のサイズ範囲へ戻すBeats構築候補

[構築候補](beats_wide_candidate.md)をexperimentsへ追加した。12本の確保長と構成子内の子添字2個を64-bit化し、操作側は変更しない。元の4*n<2^31の範囲で実木の全子添字がINT_MAX未満であること、走査/確保の境界、表現の下界をmin L INT_MAXへ縮めることをBeatsIndexHeightで証明した。通常/ASan/UBSan・巨大確保なしの算術境界・候補のstage/body型検査の3検査が成功し、構成子以外の全生成関数は公開版と完全一致した。公開ヘッダー/構築実行証明への切替は未完了で、入力範囲の違反を解消済みとはしない。共有833Lean modules/230checks/106docs、公開59部品、公開仕様2461/6141は不変。

BeatsWideExecを追加し、実候補の64-bit子添字式の補助評価・wrapしないこと・確保長内の境界を元のサイズ範囲で証明した。実ソースからの2式とのrfl一致とINT_MAX超の境界例を含む候補3testsが成功した。ループ全体の構築証明と公開版切替は残る。共有834Lean modules/230checks/106docs。

同moduleで、実入力vectorの長さから12本の確保長式を評価するvden_wide_countも証明した。元の最大サイズで長さ2^32を得る境界例と12式の生成一致を含む候補3testsが成功した。vector確保自体の成功・費用と構築後の表現保存は未完了。

続いて16補助modulesを追加し、最初の走査whileをpexecM上で停止まで接続した。49命令を13補題に分け、CtInv・ValidOK・node/stack別の容量を保ち、残りd回に対する仕事量d*20620+20、storage work d*12を示す。配列長L<2^31の仮定を4*n<2^31へ置き換えた。新modulesは証明器の資源上限を変更せずbuild成功し、実候補のwhile全体とのrfl一致を含む3testsも成功した。後半の集約処理・実確保・caller/export/寿命・公開版切替は残る。共有850Lean modules/230checks/106docs、公開仕様2461/6141は不変。

BeatsWideCtorExecで前後のループと本体初期化を合成し、候補の構築本体の正常終了・意味・容量・BRepSと仕事量/need/storage workの上界を示した。内部節点の子添字<4*nをrngOf_indexから導き、後半へmin L INT_MAXを渡すため、L<2^31は不要になった。実候補の構築本体全文とのrfl一致、初期配列を記号的に作る任意の元サイズ範囲の構築例とn=2^28の例を含む3testsが成功した。巨大確保の実測ではない。実確保・Frame/caller/runFuel/export/寿命・公開版切替と独立監査は残る。共有851Lean modules/230checks/106docs。

BeatsSlotEvalでContainer/NExprの全構文の状態付き評価をスロット置換へ接続した。成功・失敗の両方と、Frame/参照binding/仕事量/peakを含む状態全体を扱う。異なるvectorからの複合size/read、短絡、範囲外失敗、row binding追加の実評価を含む新1testが成功した。命令run/制御フローrunFuel、実確保、class export/寿命は残る。共有852Lean modules/231checks/106docs。

BeatsSlotStmtで末尾への宣言追加、代入、配列書込みのrunを接続した。writable/型変換失敗、右辺先行順、実配列更新、一時binding解放も含める。scopeのleaveについては、任意の戻り値と失敗も含む状態置換の対応を示した。宣言/代入/実配列更新/row参照解放/正常・異常なscope終了を含む2testsが成功した。命令列/制御フローrunFuel、vector確保とFrame/初期表現、class export/寿命は残る。共有853Lean modules/231checks/106docs。

BeatsSlotRunでCoreStmt/CoreCommand範囲のrunFuelへ接続した。任意のfuelで状態全体・return/break・fault/exhaustedが対応し、後続処理の16slots条件を保つ。実wide構築本体がこの範囲に入ることと、15確保後の実stage全文が命令置換と一致することも確認した。vector確保・変更の他命令とinvokeScalarはこの意味保存の対象外。slot回帰3tests、候補3testsが成功した。実確保からのFrame/初期表現・全体資源、class export/寿命、公開版切替と独立監査は残る。共有854Lean modules/231checks/106docs。

BeatsAllocationで実15確保を合成し、正しいcaller表現からrunFuel 16の正常終了、owner/binding/slotの15増加、各fieldのFlat実Frame表現とwritable binding、入力vector保持を証明した。実sourceの確保部分全文とrfl一致し、空入力/長さ3の15配列を実評価する新1testと候補3testsが成功した。本体の旧FWMとのbinding順の差、BFreshS/CVecsへの合成、確保を含む全体資源、class export/寿命、公開版切替と独立監査は残る。共有855Lean modules/232checks/106docs。

BeatsAllocationLayoutで15確保後のcapacity/limit/epochを含む正確なbuffer配置と旧bufferの全metadata保持、保存処理の仕事量12*(8*n+8)+783を示した。15fieldのVOKGとbuffer条件は実配置から導き、新しいlimitを仮定していない。scope/baseのcaller条件の引継ぎ、入力を含むCVecsと本体合成、全体work/peakは残る。確保回帰2testsが成功した。共有856Lean modules/232checks/106docs。

追跡していた旧公開new0単独の独立nanoda検査は、12450.545秒後にSIGABRT（-6）/stack overflowで失敗した。実20457の終了1を回収しstdout/stderrを保存した。全件gate成功ではなく、失敗する依存宣言・式の分割と改善が必要である。スタック上限は増やしていない。

BeatsAllocationLayoutのprefix_conditionsで、scopeのstrict条件とscalar領域のbase条件を確保前から実15確保後へ引き継いだ。prefix_argumentsは初期callerの条件だけから正常終了・正確なbuffer配置/保存処理の仕事量・15fieldと入力vectorのVOKGを導く。入力の権限を保ち、確保後の条件や成功を仮定しない。正本buildと確保回帰2testsが成功した。CVecs全体の合成、binding順、本体・全体work/peak・class寿命・公開版切替・独立検証は未完了。共有856Lean modules/232checks/106docs。

BeatsAllocationArgsで、実prefixの結果をCVecsの全条件へまとめた。slot/binding/owner/scopeのoffsetを分け、初期配列とVVAの一致、node容量8*n+8/stack256のBFreshSも証明した。入力は構築用のreadonly参照でmaximum権限を保ち、元bufferの標準sizeLimit契約だけを初期条件に要求する。8*n+8<2^31は不要。正本buildと確保回帰3tests（offsetの差、全配列の内容、巨大確保なしのn=2^28境界を含む）が成功した。readonly prepare・binding表・本体合成・全体資源・class寿命・公開版切替・独立監査は未完了。共有857Lean modules/232checks/106docs、固定仕様2461roots/6141閉包は不変。

BeatsWideCallで、WideCtorCmdを16vector引数のNProgramとして明示的にprepare/callFuelへ接続した。実prepareのfield→入力のbinding表とFWM、元storage/権限の保持を示し、元の4*n<2^31で正常終了・BRepS・caller復元・scalar/storage仕事量を導く。allocated_callは実15確保とこの正規化呼出しを合成する。候補のインラインstageへ追加のprepare/finishがあるとは扱わず、scope/scalar prefix/binding表/資源を含む対応は残件とする。正本buildと確保回帰4testsが成功した。全体資源・class寿命・公開版切替・独立検証も未完了。共有858Lean modules/232checks/106docs、固定仕様は不変。

BeatsBindingCycleでbinding表と保存済み参照の番号を同時に置換し、Frameのresolve/elementRef/grant/read/write/commit/addBindingを正常・失敗の両方で対応させた。NStateのscalar読取り/vector resolve/仕事量と逆変換も証明した。MultiVecOwnedSoundは同じscopeで確保したrootを扱うmv.sc≤sc+1で既存と同じRunsTo/QpostMを導く。元のsoundM/FWM/固定仕様は保持する。正本2modulesのbuildとslot/binding/scope回帰5testsが成功した。式・命令列・scope/release全体のview対応とインラインstage合成、全体資源、class寿命、公開版切替・独立監査は未完了。共有860Lean modules/232checks/106docs。

BeatsBindingExprでbinding viewの対応をContainer/NExpr全構文へ合成した。rowのbinding追加、型変換・targetCast、算術・除算/剰余・短絡、size/readを扱い、Option全体と結果NState全体を対応させる。初期16bindingsの条件はbindings長の単調性で後続へ引き継ぐ。正本buildとslot/binding/scope回帰6testsが成功した。命令run/runFuel、scope/release全体とインラインstage、全体資源・class寿命・公開版切替・独立監査は未完了。共有861Lean modules/232checks/106docs、固定仕様は不変。

BeatsBindingStmtでbinding viewとrelease/declared/enter、scalar宣言・代入・配列書込みのrun、任意の戻り値のleaveを接続した。rowの右辺・target双方の一時binding、実書込みと元の長さへの解放、vector返却時の所有権移譲、scope復元失敗を扱う。正本buildとslot/binding/scope回帰7testsが成功した。check/return等の残るprimitiveと制御全体runFuel、初期Frame/FWM/QS、インライン構築全体、全体資源・class寿命・公開版切替・独立監査は未完了。共有862Lean modules/232checks/106docs、固定仕様は不変。

BeatsBindingRunでCoreStmt/CoreCommand範囲の全primitiveと制御runFuelをbinding viewへ接続した。実成功後の16bindings条件を保ち、任意fuelのOutcome全体（正常終了・fault・exhausted・return/break）を対応させる。BeatsWideCall.inline_body_viewはslot位置とbindingの両置換を実wide構築本体へ合成し、余分なprepare/finishを挿入しない。初期Frame/FWM/QS、数学的本体証明と実stage全体、全体資源・class寿命・公開版切替・独立監査は未完了。共有863Lean modules/232checks/106docs、固定仕様は不変。

BeatsInlineFrame/Execで、準備済み1vector入力から実15確保・view後のFWM/QS・数学的本体を合成し、候補のstage全文の正常終了・BRepS・全16bufferの最終内容まで接続した。stage全文は実候補の生成ASTとrfl一致する。元の4*n<2^31、n≥1、従来のInRangeを使い、8*n+8<2^31は要求しない。本体scalar仕事量、確保込みstorage仕事量、確保後の状態を基準としたpeak上界も示した。正本2modulesと確保5tests/候補3tests（通常/ASan/UBSan・元サイズ境界・全文生成一致）が成功した。元callerからのreadonly prepare、確保中scalar仕事量/peakを含む閉じた全体資源、class寿命、公開版切替・独立監査は未完了。共有865Lean modules/232checks/106docs、固定仕様は不変。

BeatsInputPrepareでroot入力の実prepareを元callerへ接続した。任意のcaller slot/binding/owner番号と可変/readonly両参照を許し、calleeのreadonly参照・元最大権限・storage・memory prefixを保持してRealizes/Input/Entryとstrict/base条件を導く。実prepareからstage正常終了・BRepS・field/input内容を合成し、prepareのscalar work増分3も証明した。正本buildと確保/構築回帰6testsが成功した。nested rowのchild header入力は現Flat/FWMのroot tag条件のため未検証で、利用形態を削って完了扱いにしない。全体資源・class寿命・公開版切替・独立監査も残る。共有866Lean modules/232checks/106docs、固定仕様は不変。

BeatsAllocationResourcesで実15確保のscalar仕事量増分≤319、常駐領域/storage仕事量増分=12*(8*n+8)+783、scalar/storage/全体peakを初期状態から導いた。stage全体の仕事量は初期work+181824*n+1308、root入力のprepare込みでは元caller.work+181824*n+1311以下。peakも実確保後の未知状態に依存しない線形上界へ合成した。抽象仕事量/cell領域であり実測や検証器資源の増加ではない。row入力、class export/finish/copy/move/寿命、公開版切替・独立監査は未完了。共有867Lean modules/232checks/106docs、固定仕様は不変。

Beatsの構築終了処理はCppConstructorRoots/MultiFinishとBeatsConstructorFieldsで、実field slotsから15vector/2scalarを捕捉してcallerへ移譲するところまで接続した。BeatsConstructCall.constructは元callerのroot grantから実prepare→wide構築stage→exportの成功、BRepS、全15fieldと元入力のModelsを導く。初期prefix長さ/型/scopeは実prepareから自動導出し、可変/readonly入力を保持する。総資源はexportを含む形には未合成で、全caller領域保持・receiver操作・child header入力・converterの複数vector bundle・copy/move/destruction・公開版切替と独立監査/全137旧ライブラリは未完了。詳細は[候補doc](beats_wide_candidate.md)と[引き継ぎ](agent/handoff.md)。

BeatsConstructCall.construct_full/ExportLayoutで、構築後のmemory・bindings・slots・scope・scalar baseline・field権限とlookupを結果に含めた。BeatsConstructReceiverは全15fieldの実resolveとpayload、元callerで有効だった任意scalar参照（別名・readonlyを含む）の保持を導く。6操作へのbuffer契約/strict等の全条件、全無関係vector保持、export込み資源、child header入力、converter/寿命/公開切替/独立監査は残る。

CppConstructorRetirementでroot移譲後のbuffer全体保持とscope破棄後のcontextを一般証明し、Beatsの最終FWMのValid/limit/owner/smallとscopeをexport後まで引き継いだ。BeatsConstructReceiver.construct_readyは元callerから構築成功、BRepS、既存6操作のBVecsを導く。scalar引数・各Safe条件・実method call/更新後receiverの接続、総資源、child header入力・converter・全寿命・公開切替・独立監査は継続中。

BeatsReceiverCallsで返却inf/nを実scalar slotから読み、6操作の生成NProgramへ渡す定理を追加。物理容量L<2^31を要求せず、元4*n範囲から操作用下界だけmin L INT_MAXへ縮め、従来Safe等の前提下で成功・query/更新意味・BRepS・ScalarPostMBを引き継ぐ。構築後の同一状態へ6操作を続けるtraceはC++/UBSanと照合する。一般の更新後receiver/任意長操作列、Safe導出、class converter/寿命/総資源/公開切替/独立監査は未完了。

2026-11-02: CppCallUnitFrameとBeatsReceiverRestoreで、unit/scalar戻りの操作後metadata、INF/nの実読取りと新BVecsを復元した。6拡張定理は従来の意味/BRepS/ScalarPostMBを残して次receiver条件を返す。一般receiverからchmin出力をcalc_maxの入力へ渡す例を型検査する。各Safeの導出、任意長操作列/総資源、全無関係vector内容保持、child header入力・converter/寿命/公開切替/独立監査は継続中。


2026-11-08: 元Set/Sum・Add/Sumのrecord返却applyを、同一TUの異なるreceiver/result recordとして共通class-copy経路へ接続した。receiverは元fieldへの参照、RangeSum引数は全field値snapshotとし、前置更新後に全x/sizeを返す。const/noexceptを保持し、member pointer型のcompiler照合で別familyの同名record取り違えを拒否する。元ソースを変更せず、負size・noop時の未選択乗算・overflow・alias・const/readonly・不正slotと引数不変を有限LLのLean roots/native/UBSanで確認する。登録回帰と実行結果は[引き継ぎ](agent/handoff.md)を参照。applyの任意入力/任意caller一般定理、任意T/M・厳密object identity/lifetime、公開API復元、原本全体/全137は未完了。


2026-11-08: Set/Sum・Add/Sumの元applyの本体について、任意prefixとreceiver位置、型付きv/x/sizeの一般定理を登録回帰へ追加。元の負sizeを許し、Setのnoopは未選択乗算の表現可能性を要求しない。コピー内の更新を含め全PSとprefix保持、結果・停止・IR work/needを示す。任意callerのmixed prepare→body→全field export、任意T/M・厳密identity/lifetime・公開API復元と原本全体/全137は未完了。最新結果は[引き継ぎ](agent/handoff.md)を参照。


2026-11-08: 利用者による `tree/tree.hpp` のLCA降順開始段を `ancestor_.size()-1` とする修正を確認し、旧4頂点の範囲外を登録負例にした。TreeLcaMathの全行降下・添字範囲・同一頂点を含む最初の合流点3 rootsと既存公開LCA caller定理の固定kernel5277宣言、元classの全小木/境界形状/任意root・全頂点対のC++20/UBSan/境界検査が成功。元class全体の生成/寿命・公開API復元・singleton build_ancestorの境界等は未完了のままとする。結果は[引き継ぎ](agent/handoff.md)を参照。


2026-11-08: 元monoid_lazyのSet/Sum・Add/Sum applyを任意callerのmixed準備→本体→全field object返却へ接続し、旧scalar/vectorの値と参照・readonly/alias入力・const結果・scope/storage work保持とIR総仕事量Add≤24/Set≤25・peakを示す。元の負sizeを許し、Setのnoop時に不要な乗算条件を課さない。登録回帰の結果は[引き継ぎ](agent/handoff.md)を参照。任意T/M・member template apply・厳密identity/lifetime・公開API復元・原本全体/全137は未完了。


2026-11-08: 元MaxMin両系統の `apply<M>` も、明示具体化した元pattern/同一TUのrecord宣言IDとmember pointer型を照合し、全field object返却へ接続。Setの `noop ? x : v` は選ばれたimplicit copy/値構築だけを実行し、コピーを値構築子で作り直さない。新3testsで元Add/Set×Max/Minと2fieldのcopy対constructor・未選択overflow・const結果、native/UBSanと不正要求の拒否が成功。任意入力/caller一般定理、任意T/M・厳密identity/lifetime・公開API全体の復元と原本全体/全137は未完了。既存回帰と最新検査は[引き継ぎ](agent/handoff.md)参照。

2026-11-17: `experiments/library/cpp/modint/modint.hpp` の全APIを公開ヘッダへ復元し、新方式へ登録を切り替えた。公開member/friendの27宣言は型・constexprを含め原本と一致する。全件gateと独立カーネル検査が成功した。push後のCIと配布更新は未確認。旧ModInt固有の6証明moduleは除去し、他の旧部品が使う汎用補題だけをLegacyScalarPrepareへ残した。
