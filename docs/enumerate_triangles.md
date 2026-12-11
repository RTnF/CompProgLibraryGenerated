# enumerate_triangles（三角形の列挙）

`library/graph/enumerate_triangles.hpp` の `cp::enumerate_triangles` は、単純無向グラフの三角形（3頂点が互いに隣接する組）を全部列挙する。元のソース（`experiments/`）にはなく、ライブラリの拡充として追加した。

## 使い方

`enumerate_triangles(n, from, to)`: 頂点は `0, ..., n - 1`、辺 `e` は `from[e]` と `to[e]` を結ぶ。三角形1個につき3頂点の `std::vector<int>` を1個作り、その列を返す。同じ三角形は1回だけ現れる。3頂点の順序と、三角形の順序は定めない。

前提: `0 <= from[e], to[e] < n`、自己ループと多重辺がない。計算量（`m` は辺の数）: 時間 `O(n + m√m)`、追加領域は結果を除いて `O(n + m)`。三角形の個数も `O(m√m)` である。

個数だけが必要な場合も結果の列を作るので、`m` が大きく三角形が多いグラフではメモリに注意する。

## 実装

各辺を、次数の小さい頂点から大きい頂点へ向ける（次数が等しければ番号の順）。すると1頂点から出る辺は `√(2m)` 本以下になる。各頂点 `u` について、`u` から出る辺の先に印を付け、`u → v → w` とたどって `w` に印があれば三角形とする。

## 検証（新方式、`docs/translation.md`）

`verifier/lean_translate.py` がヘッダから `Proofs/Cpp/Gen/EnumerateTriangles.lean` を生成する。`Proofs/Math/TriMath.lean` と `Proofs/Cpp/EnumerateTriangles.lean` で次を証明する。

- `enumerate_triangles_spec`: 結果の各要素は3頂点の列で、その頂点集合は重複なく、`Triangle`（互いに隣接する3頂点の集合）の全体と一致する。手数は `1 + 5n + 7m + 10 m √(2m)` 以下である。

証明の要点:

- `tris_nodup`: 辺の向きが頂点の全順序に従うので、三角形の3頂点の並びは1通りに決まる。
- `mem_tris`: どの三角形も、3頂点を順序に従って並べると列挙に現れる。
- `length_L`: 1頂点から出る辺の本数は `√(2m)` 以下である。辺の先の頂点の次数はどれもその本数以上で、次数の和は `2m` だからである。

差分テスト（`tests/diff/enumerate_triangles.py`）と C++ のテスト（`tests/enumerate_triangles.cpp`、全部の3頂点の組の探索との比較）で翻訳と実装を確かめる。

## 元のソースからの変更

- 元のソースはない（新規）。
