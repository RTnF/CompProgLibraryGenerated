# Tree

`library/tree/tree.hpp` の `cp::Tree<Cost, E>` は根付き木の基本操作をまとめたクラスで、原本は `experiments/library/cpp/tree/tree.hpp`。隣接リスト `adj`（`E` は `to` と `cost` を持つ辺、既定は `cp::Edge<Cost>`）と、始点ごとの探索結果（親・深さ・費用の深さ・最遠点・その距離）を遅延して持つ。

| 呼び出し | 結果 | 時間 |
| --- | --- | --- |
| `Tree(root, from, to, cost)` | `n = from.size() + 1` 頂点、辺 `from[i]–to[i]`（費用 `cost[i]`）の木。`root` からの探索を作る | `O(n)` |
| `Tree(root, from, to)` | 同じで費用はすべて1 | `O(n)` |
| `Tree(root, parent)` | `parent[i]`（`i` 自身または範囲外なら根側の辺なし）から辺を張る | `O(n)` |
| `Tree(parent)` | `parent[i] == i` か負の頂点を根にして同じ構築をする | `O(n)` |
| `operator[](i)` | 頂点 `i` の辺のリスト | `O(1)` |
| `diameter()` | 直径の両端と長さ `(u, v, cost)`。二重掃引 | `O(n)` |
| `height()` | 各頂点から最も遠い頂点までの距離 | `O(n)` |
| `path(from, to)` | `from` から `to` までの頂点列（両端を含む） | `O(n)` |
| `build_ancestor()` | ダブリング表を作る（`max(n-1, 1)` 段） | `O(n log n)` |
| `ancestor(v, i)` | `v` から根の方向へ `i` 回進んだ頂点 | `O(log n)` |
| `lowest_common_ancestor(u, v)` | 最小共通祖先 | `O(log n)` |
| `distance(u, v)` | 2頂点の距離（辺の費用の和） | `O(log n)` |
| `depth(v)` / `cost_depth(v)` | 根からの辺の数／費用の和 | `O(1)` |
| `full_tree_dp(e, op, sum_up)` | 全方位木 DP。各頂点を根にしたときの DP 値の列 | `O(n)` 回の `op`・`sum_up` |

前提: 頂点数 `n ≥ 1`、頂点引数は `0 ≤ v < n`、`ancestor` の `i` は `0 ≤ i < n`。構築子の辺（または親配列）は木を表す。`diameter`・`height` は辺の費用が非負。`ancestor`・`lowest_common_ancestor`・`distance` は `build_ancestor()` の後に呼び、`n < 2^30` とする。`full_tree_dp` の `op` は単位元 `e` をもつ可換モノイドの演算、`sum_up` は任意の写像、`n < 2^62`。入力と途中の値（費用の和を含む）は型の範囲に収まる。

`full_tree_dp` の結果: 辺 `p → y` について `V(p, y) = sum_up(⊕{ V(y, z) | z は y の隣接頂点, z ≠ p })`（辺を除いたときの `y` 側の成分の値を `y` から見たもの）を満たす `V` は木の上でただ一つで、頂点 `x` の結果は `sum_up(⊕{ V(x, y) | y は x の隣接頂点 })`。根の選び方に依存しない。

## 検証

C++ ソースを生成モデル `Proofs/Cpp/Gen/Tree.lean` に翻訳し、`Proofs/Cpp/Tree/` で証明した。公開定理は `Proofs/Cpp/Tree.lean`（`Proofs.Cpp.Tree.Spec.*`、メンバー関数ごとに1つ）。

- 状態の不変条件 `Good`（表の大きさ、行の範囲、作った探索の正しさ）を構築子4種と各操作が保つ。構築子は辺リストまたは親配列の行 `rowsE`/`rowsP` を作る。親配列が根付き木を表すなら行は木を表す（`parent_rows_tree`）。
- `build_depth`（非公開）は任意のグラフで到達頂点・親・深さ・費用の深さ・最遠点を作り、木では全頂点を訪問し、費用の深さが距離、深さが辺の数になる。
- `diameter`: 返す長さが2頂点の距離で、すべての2頂点の距離以上（Gromov 積による二重掃引の正しさ）。`height`: 各頂点の値が最大距離。
- `path`: 任意のグラフで到達可能な `to` への単純歩道、木ではただ一つの単純歩道。
- `build_ancestor` の後の状態 `Ready` のもとで、`ancestor` は親の `i` 回反復、`lowest_common_ancestor` は根付き表現の LCA、`distance` は木の距離。
- `full_tree_dp`: 再帰（`full_tree_dp_dfs`）が部分木の値と左右の累積積を作り、幅優先の部分が各頂点の結果を作る。上の一意な `V` による意味づけを `Proofs/Math/TreeRerootDp.lean` で示した。手数は `4 + (12 + kop + 2 ksu) n + (8 + 5 kop + ksu) m`（`kop`・`ksu` は `op`・`sum_up` 1回の手数、`m` は行の辺の総数）。
- 手数はすべて上の時間のオーダーの式で抑えた。C++ では原本との比較（`tests/test_tree_original.py`）、全頂点の総当たり（`tests/tree.cpp`）、生成モデルとの差分（`tests/diff/tree.py`）を確かめる。`operator<<` は証明対象外。

## 元のソースからの変更

- `cost_depth_` を `Cost` の表にした（原本は `int` で、`Cost = long long` の費用の和が切り詰められていた。`docs/agent/fixes.md`）。
- `build_ancestor` の段数を `max(n - 1, 1)` にした（原本は1頂点の木で `doubling` の `assert(kmax > 0)` に失敗していた。`docs/agent/fixes.md`）。
- 訪問の印を `basic_string<bool>` から `std::vector<bool>` に、`full_tree_dp` の再帰ラムダを非公開メンバー `full_tree_dp_dfs` にした（結果は同じ）。
- 名前空間 `cp` に置き、`std::` を修飾した。API・テンプレート引数・構築子・機能はすべて元のまま。
