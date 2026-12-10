# minimum_arborescence（最小有向全域木）

`library/graph/minimum_arborescence.hpp` の `cp::minimum_arborescence` は、有向グラフの根から全頂点に到達できる有向木のうち、辺の重みの和が最小のものを Chu-Liu/Edmonds 法で求める。元のソース（`experiments/`）にはなく、ライブラリの拡充として追加した。

## 使い方

`minimum_arborescence(n, r, from, to, cost)`: `n` 頂点の有向グラフで、辺 `e` は `from[e]` から `to[e]` へ向かい、重みは `cost[e]` である（負の重み、自己ループ、多重辺を許す）。根 `r` から全頂点に到達できる有向木の重みの最小値 `total` と使う辺を `std::optional<std::pair<T, std::vector<int>>>` の `{total, into}` で返す。`into[v]` は頂点 `v` に入る辺の番号で、`into[r]` は -1。到達できない頂点があれば `std::nullopt`。

前提: `0 <= r < n`、`0 <= from[e], to[e] < n`、`2 max|cost[e]|` と `n max|cost[e]|` が `T` に収まる。`T` は整数型。計算量（`m` は辺の数）: 時間 `O(n (n + m))`、追加領域 `O(n^2 + m)`。有向木があるときは `m >= n - 1` なので、時間は `O(n m)` である。

## 実装

各節点（縮約した頂点の組）に入る最小の辺を選ぶ。選んだ辺が閉路を作らなければそれが答えである。閉路ができたら、各節点に入る辺の重みから選んだ辺の重みを引き、閉路を1つの節点に縮約して繰り返す。最後に縮約を逆順に戻す。縮約した節点に入る辺が、それが入る閉路上の節点の辺に置き換わり、閉路の残りの節点は選んだ辺を保つ。

補助関数は、節点に入る最小の辺 `entering_edges`、すべての節点に辺があるかの判定 `all_entered`、辺の始点の節点 `node_parents`、閉路の検出 `cycle_vertex`、重みの更新 `reduced_weights`、縮約 `contract_cycle`、復元 `expand_cycle` に分かれている。

## 検証（新方式、`docs/translation.md`）

`verifier/lean_translate.py` がヘッダから `Proofs/Cpp/Gen/MinimumArborescence.lean` を生成する。`Proofs/Math/ArborescenceMath.lean` と `Proofs/Cpp/MinimumArborescence.lean` で、`T` を整数として次を証明する。

- `minimum_arborescence_spec`: 結果は `Opt` を満たす。`{total, into}` を返すときは、`into` は根 `r` の有向木（`r` 以外の各頂点に入る辺を1本ずつ持ち、どの頂点からも親をたどって `r` に着く）で、`total` はその重みの和であり、どの有向木の重みも `total` 以上である。`nullopt` を返すときは、有向木はない。手数は `40 (n + 1)(n + m + 1)` 以下。

証明の要点:

- 下界（`Proofs.Math.Arborescence.lower`）: どの有向木も各節点に外から入る辺を持つので（`cross`）、重みの和は、選んだ辺の重みの和と、更新後の重みでの和を足したもの以上である。
- 達成（`unwind`）: 縮約後の最適な辺から復元した辺は、縮約前の各節点から根に着き、重みの和は縮約後の値に選んだ辺の重みの和を足したものになる。
- 縮約のたびに節点が減るので（`merge_card`）、縮約は `n` 回以下である。

差分テスト（`tests/diff/minimum_arborescence.py`）と C++ のテスト（`tests/minimum_arborescence.cpp`、辺の部分集合の全探索との比較）で翻訳と実装を確かめる。

## 元のソースからの変更

- 元のソースはない（新規）。
