# kruskal（最小全域森）

`library/graph/kruskal.hpp` を include して `cp::kruskal(n, edges)` を呼ぶ。元のソース（`experiments/`）にはなく、ライブラリの拡充として追加した。依存部品は `union_find/disjoint_set.hpp`（`cp::DisjointSet`）。

## kruskal

- 引数: 頂点数 `n`、辺のリスト `edges`（`std::vector<std::tuple<int, int, T>>`、`edges[i] = (u, v, cost)` は `u` と `v` を結ぶ無向辺）。自己ループ・多重辺・負のコストを許す。
- 戻り値: `(合計コスト, 選んだ辺の添字)`。選んだ辺は最小コストの全域森（連結なら全域木）で、選んだ順（コストの昇順、同じコストは添字の昇順）に並ぶ。
- 例: `n = 5`、`edges = {(0,1,4), (1,2,2), (0,2,3), (2,3,5), (3,3,-1)}` → `(10, {1, 2, 3})`。

条件と計算量:

- 前提: `0 ≤ n < 2^31`、各 `u, v` は `[0, n)`、辺数は `2^31` 未満、合計が `T` に収まる。`T` は全順序の加法的な型（`int`、`long long` など）。
- 時間: `O(m log m + m log n)`（ソートと、union by size・経路圧縮の DisjointSet）。追加領域 `O(n + m)`。

## 実装

`(cost, 添字)` の組をソートし、順に見て、両端が DisjointSet で別の成分なら結合して選ぶ。

## 検証（新方式、`docs/translation.md`）

`verifier/lean_translate.py` がヘッダから `Proofs/Cpp/Gen/Kruskal.lean` を生成する（依存部品の非テンプレートクラス `DisjointSet` の呼び出しは、その部品のモデルを呼ぶ）。

- `Proofs/Math/KruskalMath.lean`（グラフの議論、`T` は全順序の加法モノイド）:
  - 連結性 `Conn`、森 `Forest`（各辺が、それまでの辺で連結でない2頂点を結ぶ）、成分数 `comps`。
  - 森の辺数は `n - 成分数`（`forest_length`）、辺を足すと成分が1つ減る（`comps_snoc`）。
  - 閾値ごとの本数の比較から和の比較（`sum_le_of_count`）。
  - 閉路性質（各辺が、そのコスト以下の選んだ辺で両端を結ばれる）と森であることから最小全域森（`msf_of_cycle`、`IsMSF`: 全域森で、どの全域森よりコストの和が大きくない）。
- `Proofs/Cpp/Kruskal.lean`:
  - `kruskal_spec`: 選んだ添字は非負で、`IsMSF`、合計は選んだ辺のコストの和。手数は `2 + n + 2m + sortCost m + m (8 + 4 log2 n)` 以下。
  - ループ不変条件 `Inv`: DisjointSet の根が一致 ⇔ 選んだ辺で連結、選んだ辺は森、処理済みの各辺は閉路性質を満たす。DisjointSet の操作は既存の `same_cardinal`・`unite_cardinal` を使う。

差分テスト（`tests/diff/kruskal.py`、`T = long long`）と C++ のテスト（`tests/kruskal.cpp`、全部分集合の総当たりとの比較）で翻訳と実装を確かめる。

## 元のソースからの変更

- 元のソースはない（新規）。
