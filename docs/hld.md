# hld（重軽分解）

`library/tree/hld.hpp` のクラス `cp::HLD` は根付き木の重軽分解である。元のソース（`experiments/`）にはなく、ライブラリの拡充として追加した。

## HLD

- `HLD(g, root)`: `g` は頂点 `0 .. n-1` の木の隣接リスト（各辺を両方向に載せる）、`root` は根。
- `pos(v)`: 頂点の位置（`0 .. n-1` の順列）。重い子を先に訪れる DFS の前順序で、各部分木と各重いパスが連続した区間になる。
- `order()`: 各位置の頂点（`pos` の逆）。
- `path(u, v)`: `u`–`v` パス上の頂点の位置を、`O(log n)` 個の半開区間 `[l, r)` で返す。
- `lca(u, v)`: 最小共通祖先。
- `subtree(v)`: `v` の部分木の位置の区間 `[pos(v), pos(v) + 部分木の大きさ)`。

条件と計算量:

- 前提: `g` は木（連結で辺が `n - 1` 本）、`1 ≤ n < 2^30`、`root` と問い合わせの頂点は `[0, n)`。
- 計算量: 構築 `O(n)`、`pos`・`order`・`subtree` は `O(1)`、`lca` と `path` は `O(log n)`。`path` の区間は `2 log2 n + 1` 個以下。

## 実装

BFS で親と深さを求める。逆 BFS 順で部分木の大きさと重い子（大きさ最大の子）を求める。BFS 順に、重い子へ `pos(v) + 1`、残りの子へ `g[v]` の順に続くブロックを割り当てる。この割り当ては重い子を先に訪れる DFS の前順序と同じで、明示的なスタックを使わない。`lca` と `path` は、head の深い方を head の親へ上げることを繰り返す。

## 検証（新方式、`docs/translation.md`）

`verifier/lean_translate.py` がヘッダから `Proofs/Cpp/Gen/Hld.lean` を生成する。

- `Proofs/Math/HldMath.lean`: 親関数 `p` と深さ `d` による根付き木（`Rooted`）。祖先 `anc`、子孫 `Desc`、部分木の大きさ `sz` と漸化式 `sz_succ` を扱う。
  - `block`・`positions`: 「親の位置 + 1 + 先に訪れた兄弟の大きさの和」で決まる位置は順列で、各部分木はちょうど区間 `[pos v, pos v + sz v)` に写る。
- `Proofs/Cpp/Hld.lean`:
  - 前提 `TreeAdj`: `g[v]` は `v` の子をちょうど1回ずつと、高々親を含む。
  - `init_spec`: 構築後のフィールドが `Valid` を満たす。内容は親、深さ、大きさ、重い子、head の関係、位置の全単射と部分木の区間、重い子の位置が親 + 1、`order` が逆写像。手数は `2 + 12n + 2 Σ|g[v]|` 以下。
    - ループ不変条件は `BfsInv`（BFS）、`SizeInv`（大きさと重い子）、`PosInv`・`PosIn`（位置）。
  - `pos_spec`、`order_spec`、`subtree_spec`（`Desc v w ⇔ l ≤ pos w < r`）。
  - `lca_spec`: 結果は最小共通祖先（`IsLca`）。手数は `2 + 2 log2 n` 以下。
    - 1 回の移動で共通祖先の集合は変わらない（`lca_step`）。
    - 軽い辺を上ると部分木の大きさが 2 倍を超える（`jump_double`）。
  - `path_spec`: 頂点 `w` がパス上（`OnPath`）⇔ `pos w` がいずれかの区間に入る。区間は `2 log2 n + 1` 個以下で、手数は `4 + 6 log2 n` 以下。
    - 1 回の移動でパスは「head から現在の頂点までの連鎖」と残りに分かれる（`onPath_step`）。
    - 連鎖上では位置が 1 ずつ増える（`chain`、`seg_iff`）。

差分テスト（`tests/diff/hld.py`）と C++ のテスト（`tests/hld.cpp`、総当たりの LCA・パス・部分木との比較、区間の個数）で翻訳と実装を確かめる。

## 元のソースからの変更

- 元のソースはない（新規）。
