# global_min_cut（全域最小カット）

`library/graph/global_min_cut.hpp` の `cp::global_min_cut` は、重みが非負の無向グラフの頂点を空でない2組に分けるとき、2組の間の辺の重みの和の最小値と、その分け方を Stoer-Wagner 法で求める。元のソース（`experiments/`）にはなく、ライブラリの拡充として追加した。

## 使い方

`global_min_cut(n, from, to, cost)`: `n` 頂点の無向グラフで、辺 `e` は `from[e]` と `to[e]` を結び、重みは `cost[e]` である（自己ループと多重辺を許す。自己ループは結果に影響しない）。最小値 `total` と分け方を `std::pair<T, std::vector<int>>` の `{total, side}` で返す。`side[x]` は頂点 `x` の属する組で、0 か 1。グラフが連結でなければ `total` は 0。

前提: `n >= 2`、`0 <= from[e], to[e] < n`、`cost[e] >= 0`、`cost` の和が `T` に収まる。`T` は整数型。計算量（`m` は辺の数）: 時間 `O(n^3 + m)`、追加領域 `O(n^2)`。

## 実装

頂点の組を、これまでに選んだ組との間の重みの和が最大のものから順に並べる（`adjacency_order`）。最後の組 `t` とそれ以外との間の重みの和（`last_weight`）が、最後の2組 `s`、`t` を分ける分け方の最小値なので、これを候補とし、`t` を `s` に合併する。これを `n - 1` 回繰り返す。

補助関数は、重みの行列 `weight_matrix`、並べ方 `adjacency_order`、最後の組の重み `last_weight`、分け方 `group_side`、行列の合併 `merge_vertices`、組の合併 `merge_groups` に分かれている。

## 検証（新方式、`docs/translation.md`）

`verifier/lean_translate.py` がヘッダから `Proofs/Cpp/Gen/GlobalMinCut.lean` を生成する。`Proofs/Math/MinCutMath.lean` と `Proofs/Cpp/GlobalMinCut.lean` で、`T` を整数として次を証明する。

- `global_min_cut_spec`: 結果は `Opt` を満たす。`side` は 0 と 1 からなり、どちらの組も空でない。`total` は2組の間の辺の重みの和であり、どの分け方の重みの和も `total` 以上である。手数は `2 + 5n + n^2 + m + (n - 1)(2n^2 + 14n + 5)` 以下。

証明の要点:

- 1回の並べ替え（`Proofs.Math.MinCut.cut_of_phase`）: 最後の2頂点を分けるどの分け方の重みも、最後の頂点とそれ以外との間の重みの和以上である。並べた頂点の数の帰納法で示す（`phase`）。
- 合併（`mcut_merge`、`st_merge`）: 合併した組を分けない分け方の重みは、合併の前後で変わらない。
- 各回の後、合併した組のどれかを分ける分け方の重みは、すべてその時点の最小値以上である（`phase_cover`）。最後は組が1つなので、すべての分け方についていえる。

差分テスト（`tests/diff/global_min_cut.py`）と C++ のテスト（`tests/global_min_cut.cpp`、分け方の全探索との比較）で翻訳と実装を確かめる。

## 元のソースからの変更

- 元のソースはない（新規）。
