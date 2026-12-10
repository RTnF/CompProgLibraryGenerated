# steiner_tree（最小シュタイナー木）

`library/graph/steiner_tree.hpp` の `cp::steiner_tree` は、無向グラフの端子をすべて結ぶ辺の集合の最小の重みを Dreyfus–Wagner 法で求める。元のソース（`experiments/`）にはなく、ライブラリの拡充として追加した。

## 使い方

`steiner_tree(n, from, to, cost, terminals)`: `n` 頂点のグラフで、辺 `e` は `from[e]` と `to[e]` を結び、重みは `cost[e]` である（自己ループと多重辺を許す）。`terminals` の頂点（重複を許す）をすべて連結にする辺の集合の最小の重みを `std::optional<T>` で返す。結べなければ `std::nullopt`。端子がなければ 0 を返す。

前提: `0 <= from[e], to[e], terminals[i] < n`、`cost[e] >= 0`、端子は 30 個以下、`2 (1 + cost の和)` が `T` に収まる。`T` は整数型。計算量（`k` は端子の数、`m` は辺の数）: 時間 `O(3^k n + 2^k (n + m) log(n + m))`、追加領域 `O(2^k n + m)`。

補助関数 `seeded_dijkstra(adj, d, inf)` は、各頂点の初期値 `d` から始める Dijkstra 法で、`d[v] + (v から x への道の重み)` の最小を各 `x` について返す。

## 実装

最後の端子を根とし、残りの端子の集合 `s` と頂点 `v` について、`v` と `s` の端子を結ぶ最小の重み `dp[s][v]` を `s` の小さい順に求める。`v` での `s` の2分割（`u >= s - u` の `u` だけを試す）の和の最小をとってから、辺に沿った移動を `seeded_dijkstra` で行う。到達できないことは `inf = 1 + (cost の和)` で表す。

## 検証（新方式、`docs/translation.md`）

`verifier/lean_translate.py` がヘッダから `Proofs/Cpp/Gen/SteinerTree.lean` を生成する。`Proofs/Math/SteinerMath.lean` と `Proofs/Cpp/SteinerTree.lean` で、`T` を整数として次を証明する。

- `steiner_tree_spec`: 結果は `Opt` を満たす。値 `w` を返すときは、端子をすべて連結にして重みの和がちょうど `w` の辺の集合があり、端子を連結にするどの辺の集合の重みも `w` 以上である。`nullopt` を返すときは、端子を連結にする辺の集合はない。手数は `3^(k-1) (n + 1) + 2^(k-1) (k + n + 4 + (n + 2m)(2 log2(n + 2m) + 8)) + 2n + 3m + 3` 以下。
- `seeded_dijkstra_spec`: 結果は初期値以下で、どの辺でも改善できず、各値は初期値から辺をたどって得られる。

証明の要点:

- 下界（`Proofs.Math.Steiner.lower`）: 端子と `v` を連結にする辺の集合 `F` について、`dp[s][v]` が `F` の重み以下であることを `F` の辺の数の帰納法で示す。`v` に接続する辺を1本除き、`v` からまだ届く端子と届かない端子に分ける。木であることは使わない。
- 部分集合の列挙 `u ↦ (u - 1) & s` が部分集合を大きい順に漏れなく訪れること（`le_pred`）と、その個数の総和が `3^k` であること（`sum_cnt`）を、2進表記の帰納法で示す。

差分テスト（`tests/diff/steiner_tree.py`）と C++ のテスト（`tests/steiner_tree.cpp`、辺の部分集合の全探索との比較）で翻訳と実装を確かめる。

## 元のソースからの変更

- 元のソースはない（新規）。
