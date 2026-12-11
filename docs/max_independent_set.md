# max_independent_set（最大独立集合）

`library/graph/max_independent_set.hpp` の `cp::max_independent_set` は、無向グラフの、どの2頂点も隣り合わない頂点集合（独立集合）のうち最大のものを求める。元のソース（`experiments/`）にはなく、ライブラリの拡充として追加した。

## 使い方

`max_independent_set(n, from, to)`: 頂点は `0, ..., n - 1`、辺 `e` は `from[e]` と `to[e]` を結ぶ。最大独立集合の頂点を番号の小さい順に `std::vector<int>` で返す。多重辺があってもよい。最大クリークは補グラフに対して使えば求まる。

前提: `0 <= n <= 62`、`0 <= from[e], to[e] < n`、`from[e] != to[e]`。計算量（`m` は辺の数）: 時間 `O(1.381^n n + m)`、追加領域 `O(n^2)` 以下。時間は最悪の場合の上界であり、上界どおりの場合 `n = 40` で呼び出しが約 `10^6` 回になる。

## 実装

頂点集合を整数のビットで表し、残りの頂点集合 `rem` について再帰する（`independent_subset`）。

- 残りの中の次数が 1 以下の頂点があれば、その頂点を選ぶ（分岐しない）。
- なければ、次数が最大の頂点を選ぶ場合と選ばない場合に分ける。

## 検証（新方式、`docs/translation.md`）

`verifier/lean_translate.py` がヘッダから `Proofs/Cpp/Gen/MaxIndependentSet.lean` を生成する。`Proofs/Math/MaxIndependentMath.lean` と `Proofs/Cpp/MaxIndependentSet.lean` で次を証明する。

- `max_independent_set_spec`: 結果は `IsMax` を満たす。頂点の番号は昇順で `0` 以上 `n` 未満、どの辺の両端も同時には含まれず、どの独立集合の大きさも結果の大きさ以下である。手数は `(k + 1) 1000^n <= 3 * 1381^n` を満たす `k` によって `1 + 4n + m + (3n + 10)k` 以下に収まる。すなわち `O(1.381^n n + m)` である。

証明の要点:

- `opt_low`、`opt_branch`: 分岐の正しさ。
- `calls`: 呼び出しの回数の上界。次数 3 以上の分岐では、残りの頂点が 1 個と 4 個以上減る（`calls_three`）。
- どの頂点の次数も 2 のとき（いくつかの閉路）は、選ばない場合の次の呼び出しが必ず次数 1 の頂点を選ぶ（`low_erase`）ので、両方とも 3 個以上減る（`calls_two`）。
- `calls_le`: 以上から `calls k` が `3 * 1.381^k` 未満であること。

差分テスト（`tests/diff/max_independent_set.py`）と C++ のテスト（`tests/max_independent_set.cpp`、全部の集合の探索との比較）で翻訳と実装を確かめる。

## 元のソースからの変更

- 元のソースはない（新規）。
