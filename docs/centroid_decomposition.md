# centroid_decomposition（重心分解）

`library/tree/centroid_decomposition.hpp` は木の重心分解のヘッダーである。元のソース（`experiments/`）にはなく、ライブラリの拡充として追加した。依存部品は `csr_build`。

## centroid_decomposition

`cp::centroid_decomposition(int n, const std::vector<std::pair<int, int>> &edges)` は `(par, dep)`（どちらも `std::vector<int>`、長さ `n`）を返す。

- `par[v]`: 重心木での `v` の親。根では `-1`。
- `dep[v]`: 重心木での `v` の深さ。根では 0。

`comp(v)` を重心木で `v` 以下にある頂点の集合（`v` を含む）とすると、次が成り立つ。

- 重心木の根はちょうど 1 つ。`par[v] ≠ -1` なら `dep[v] = dep[par[v]] + 1`。
- `comp(v)` は元の木で連結。
- 半減: 子 `u` について `2 |comp(u)| ≤ |comp(v)|`。
- 深さ: `2^dep[v] · |comp(v)| ≤ n`。特に `dep[v] ≤ log2 n`。
- 元の木のすべての辺 `(x, y)` について、`x ∈ comp(y)` または `y ∈ comp(x)`。したがって `v` の子の `comp` は、`comp(v)` から `v` を除いた連結成分にちょうど一致する。

例: パス `0 - 1 - 2 - 3 - 4` なら、`2` が根になり、`par = {1, 2, -1, 4, 2}`、`dep = {2, 1, 0, 2, 1}`（重心の選び方は下の規則による）。

前提: 辺が `0 .. n-1` 上の木をなす（`1 ≤ n`、`edges.size() = n - 1`、連結）。辺の向きと順序は任意。`n < 2^30`。

計算量: 時間 O(n log n)、追加領域 O(n)。

## centroid_find

`cp::centroid_find(t, head, target, removed, bp, sz, que)` は 1 段の処理で、公開宣言に含める。

- `removed[v] == 0` の頂点のうち、除去済みの頂点を通らずに `t` から到達できるものを成分 `K` とする。
- `t` は `K` の最上点であることを前提とする（0 を根とする木で、`t = 0` または `t` の親が除去済み）。
- `K` を BFS で `que[0 .. |K|)` に並べ、`bp` に BFS の親（`bp[t] = -1`）、`sz` に部分木の大きさを書く。
- 返り値は `K` の重心 `c`: `2 sz[c] ≥ |K|` を満たす頂点のうち `sz[c]` が最小のもの（同点なら BFS 順で先）。
- 時間: O(|K| + K の次数の和)。

## 実装

辺から両向きの `from`/`to` を作り、`csr_build` で CSR 配列にする。再帰の代わりに明示的なスタック `(st, sp, sd)`（成分の最上点、重心木の親、深さ）を使う。

1. `(0, -1, 0)` を積む。
2. スタックから 1 つ取り出し、`centroid_find` で重心 `c` を求める。
3. `par[c]`、`dep[c]` を書き、`removed[c] = 1` とする。
4. `c` の生きている隣接頂点 `w` ごとに、新しい成分の最上点を積む。`w` が `c` の BFS の親なら上側の成分なので最上点は `t`、そうでなければ `w` 自身。

各頂点は、それを含む成分の BFS に深さごとに 1 回ずつ現れ、深さは `log2 n` 以下なので、全体は O(n log n) になる。

## 検証（新方式、`docs/translation.md`）

`verifier/lean_translate.py` がヘッダから `Proofs/Cpp/Gen/CentroidDecomposition.lean` を生成する。

- `Proofs/Math/CentroidMath.lean`: 0 を根とする木（`Rooted`）上で、生きている頂点 `al` が作る最上点 `t` の成分 `InK p n al t x` と、その大きさ `csz`。頂点 `c` を除いた後の成分は、`c` の生きている子の成分と、`c ≠ t` なら `t` の成分に分かれる（`inK_rm_cover`、`csz_rm_child`、`csz_rm_top`）。
- `Proofs/Cpp/CentroidDecomposition/Find.lean`: `find_spec`。CSR 配列が木の隣接を表す（`Adj`）とき、`centroid_find` は `K` の重心を返す。返り値は `csz t ≤ 2 csz c` を満たし、その中で `csz c` が最小。手数は `1 + 3|K| + (K の次数の和)`。
- `Proofs/Cpp/CentroidDecomposition/Step.lean`: 主ループの不変条件 `MInv` と、1 回の反復で不変条件が保たれること（`step_minv`）。
  - スタックの項目は生きている頂点を成分に分割する。
  - 除去済みの各頂点 `c` は、自分の成分（重心木の親をたどって `c` に至る頂点）を持ち、その成分は連結。
  - 親の成分の半分以下で、`2^dep · |comp| ≤ n`。
  - ポテンシャル `pot`（生きている頂点ごとに `(log2 n + 1 - 深さ)(3 + 次数) + 2 + 4 次数`）が、各反復の手数以上に減る（`step_pot`）。
- `Proofs/Cpp/CentroidDecomposition/Adj.lean`: 前提 `TreeEdges`（0 を根とする木 `(p, d)` があり、入力の辺が `{c, p c}`（`1 ≤ c < n`）と一対一に対応する）から、`csr_build` の結果が `Adj` を満たすこと（`adj_of_csr`）。
- `Proofs/Cpp/CentroidDecomposition.lean`: `centroid_decomposition_spec`。結果は `CDPost`（上の性質すべて。`comp` は `par` をたどる関係 `CDesc` で表す）を満たし、手数は `20 (n + m)(log2 n + 2)` 以下（`m = edges.size()`）。

差分テスト（`tests/diff/centroid_decomposition.py`）と C++ のテスト（`tests/centroid_decomposition.cpp`）で、翻訳と実装を確かめる。

- 差分テスト: 12 頂点以下の木（パス、星、乱択）。辺の向きと順序を乱択にする。
- C++ のテスト: 80 頂点以下の乱択の木で、上の性質（根の一意性、深さ、半減、連結、辺の性質）をすべて素朴に確かめる。20 万頂点のパス、星、乱択の木で深さの上限。

## 元のソースからの変更

- 元のソースはない（新規）。
