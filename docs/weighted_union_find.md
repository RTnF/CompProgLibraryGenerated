# weighted_union_find（重み付き Union-Find）

`library/union_find/weighted_union_find.hpp` のクラス `cp::WeightedUnionFind<T>` は、差の制約 `pot[b] − pot[a] = w` を管理する Union-Find である。元のソース（`experiments/`）にはなく、ライブラリの拡充として追加した。

## WeightedUnionFind

- `WeightedUnionFind<T>(n)`: 頂点 `0 .. n-1`、制約なし。
- `unite(a, b, w)`: 制約 `pot[b] − pot[a] = w` を加える。既に受け入れた制約と矛盾するなら何もせず `false` を返す。
- `same(a, b)`: 受け入れた制約で `a` と `b` がつながっているか。
- `diff(a, b)`: つながっているとき `pot[b] − pot[a]`（制約を満たすどの解でも同じ値）。
- `size(a)`: `a` とつながっている頂点の数。`root(a)`: 代表元。`weight(a)`: `pot[a] − pot[root(a)]`。

条件と計算量:

- `T` は加法群（`int`、`long long` など）。
- 前提: `0 ≤ n < 2^31`、頂点は `[0, n)`、ポテンシャルが `T` に収まる。
- 計算量: 各操作 `O(log n)`（union by size と経路圧縮）。

## 実装

親の配列（根では成分の大きさの符号を反転したもの）と、親とのポテンシャルの差を持つ。`root` は再帰を使わず 2 回走査する。1 回目で根と根までの差の和を求め、2 回目で経路上の各頂点を根に直接つなぎ、差を根との差に書き換える。

## 検証（新方式、`docs/translation.md`）

`verifier/lean_translate.py` がヘッダから `Proofs/Cpp/Gen/WeightedUnionFind.lean` を生成する。

- `Proofs/Math/WufMath.lean`:
  - 制約の列 `C`、解 `Sat f C`、制約による連結 `Conn`。
  - 連結成分の中では差がすべての解で等しい（`determined`）。制約を加えたときの連結（`Conn.snoc_iff`）。
- `Proofs/Cpp/WeightedUnionFind.lean`:
  - 状態の不変条件 `VS n C sz pot`: 大きさの証明書のある森（DisjointSet の `SizeCertificate`・`ExactSizes` を再利用）、`diff` が `pot` と整合、`pot` は `C` の解、根が等しい ⇔ `C` で連結。
  - `root_spec`・`root_vs`: 経路圧縮後も同じ `pot` で整合する。手数は `3 + 2 log2 n` 以下。
  - `weight_vs`、`same_vs`（⇔ `Conn C a b`）、`diff_vs`（連結なら `pot b − pot a`、`determined` により任意の解の差）、`size_vs`（連結な頂点の数）。
  - `unite_vs`: `true` ⇔ 連結でないか差が `w`。`true` なら制約を加えた `VS`、`false` なら状態は不変。
    - 根の連結では、小さい成分のポテンシャルを一律にずらす（`link_vs`）。
  - `init_vs`: 制約のない初期状態。

差分テスト（`tests/diff/weighted_union_find.py`）と C++ のテスト（`tests/weighted_union_find.cpp`、総当たりのポテンシャル計算との比較）で翻訳と実装を確かめる。

## 元のソースからの変更

- 元のソースはない（新規）。
