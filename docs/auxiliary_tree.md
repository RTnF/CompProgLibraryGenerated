# auxiliary_tree（補助木）

`library/tree/auxiliary_tree.hpp` の `cp::auxiliary_tree` は、木の頂点の部分集合から補助木（virtual tree）を作る。元のソース（`experiments/`）にはなく、ライブラリの拡充として追加した。

## 使い方

`auxiliary_tree(h, vs)`

- `h`: 木の `cp::HLD`（[hld](hld.md)）。根もこれで決まる。
- `vs`: 頂点の列。重複があってもよく、順序は問わない。
- 戻り値 `(vertices, parents)`
  - `vertices`: `vs` を含み、最小共通祖先で閉じた最小の頂点集合。行きがけ順（`h.pos` の昇順）に並ぶ。`vs` が空なら空、そうでなければ `2|vs| - 1` 個以下。
  - `parents[i]`: `vertices[i]` の真の祖先のうち `vertices` に含まれる最も近いものの、`vertices` での添字。`vertices[0]` は全頂点の祖先で、`parents[0] = -1`。つねに `parents[i] < i` なので、添字の降順に見れば子が親より先に処理できる。

前提: `vs` の要素は木の頂点、`2|vs| < 2^31`（と `HLD` の前提）。計算量: `k = |vs|` として `O(k (log k + log n))`。木の大きさに比例する処理はない。

## 実装

頂点を位置（`h.pos`）に直して整列し、重複を除く。隣り合う頂点の最小共通祖先を加えて、もう一度整列して重複を除く。これで集合が閉じる。`i > 0` の親は、`vertices[i - 1]` と `vertices[i]` の最小共通祖先である。

## 検証（新方式、`docs/translation.md`）

`verifier/lean_translate.py` がヘッダから `Proofs/Cpp/Gen/AuxiliaryTree.lean` を生成する。`Proofs/Cpp/AuxiliaryTree.lean` の `auxiliary_tree_spec` は、次の `AuxTree` と手数の上界を証明する。前提は根付き木（`Rooted`）と、`HLD` の構築が保証する `Valid`（`Hld.init_spec`）である。

- `contains`・`closed`・`minimal`: `vertices` は `vs` を含み、最小共通祖先で閉じ、そのような集合のなかで最小である。
- `preorder`・`size_le`・`first`: 行きがけ順で重複がなく、`2k - 1` 個以下で、先頭は全頂点の祖先である。
- `parent0`・`parent`: `parents[j]` は最も近い真の祖先の添字である（先頭は `-1`）。
- 手数は `2 + k (28 + 5 log2(2k) + 6 log2 n)` 以下。

証明の要点:

- `three`: 行きがけ順で `u`、`m`、`w` の順に並ぶとき、`u` と `w` の最小共通祖先は、`u` と `m` か `m` と `w` の最小共通祖先である。したがって、どの 2 頂点の最小共通祖先も、ある隣り合う 2 頂点のものになる（`consecutive`）。
- `inS_closed`: `vs` と、隣り合う頂点の最小共通祖先を合わせた集合は閉じている。

差分テスト（`tests/diff/auxiliary_tree.py`）と C++ のテスト（`tests/auxiliary_tree.cpp`、総当たりの閉包・親との比較と、20 万頂点のパス）で翻訳と実装を確かめる。

## 元のソースからの変更

- 元のソースはない（新規）。
