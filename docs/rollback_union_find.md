# rollback_union_find（巻き戻し可能な Union-Find）

`library/union_find/rollback_union_find.hpp` の `cp::RollbackUnionFind` は、直近の併合を取り消せる Union-Find である。元のソース（`experiments/`）にはなく、ライブラリの拡充として追加した。

## 使い方

| 操作 | 内容 | 計算量 |
| --- | --- | --- |
| `RollbackUnionFind(n)` | `n` 頂点、辺なし | O(n) |
| `unite(a, b)` | `a` と `b` の連結成分を併合する。すでに同じ成分なら何も変えずに `false` を返す | O(log n) |
| `same(a, b)` | 同じ連結成分か | O(log n) |
| `root(a)` | 成分の代表の頂点 | O(log n) |
| `size(a)` | 成分の頂点数 | O(log n) |
| `snapshot()` | 現在有効な併合の回数（`true` を返した `unite` のうち、取り消していないもの） | O(1) |
| `rollback(s)` | `snapshot()` が `s` だった時点の状態に戻す | O(1 + 取り消す併合の回数) |

```cpp
cp::RollbackUnionFind uf(4);
uf.unite(0, 1);
int s = uf.snapshot();
uf.unite(1, 2);
uf.same(0, 2);   // true
uf.rollback(s);
uf.same(0, 2);   // false（0 と 1 は連結のまま）
```

前提:

- `0 ≤ n < 2^31`、頂点は `0` 以上 `n` 未満。
- `rollback(s)` は `0 ≤ s ≤ snapshot()`。より新しい時点へは進めない。

`false` を返した `unite` は `snapshot()` を変えない。追加領域は O(n)。

## 実装

経路圧縮をせず、サイズの大きい根に小さい根をつなぐ。木の高さは log2 n 以下になる。併合のたびに、つながれた根とその元の値をスタックに積み、`rollback` で新しい順に元へ戻す。

## 検証（新方式、`docs/translation.md`）

`verifier/lean_translate.py` がヘッダから `Proofs/Cpp/Gen/RollbackUnionFind.lean` を生成する。`Proofs/Cpp/RollbackUnionFind.lean` で次を証明する。

状態は、有効な併合の列 `E`（新しい順）で表す（`Hist n E st`）。`Linked E x y` は、`E` を辺とするグラフで `x` と `y` が連結であること（`linked_iff`: `E` が生成する同値関係と一致する）。

- `init_spec`: 構築直後は `E = []`。
- `unite_spec`: `true` を返すのは `a` と `b` が連結でないときで、そのとき `E` の先頭に `(a, b)` が加わる。`false` なら `E` は変わらない。
- `same_spec`・`size_spec`・`root_spec`: 結果は `Linked E` による連結の判定、成分の頂点数、成分の代表。
- `snapshot_spec`: 結果は `E` の長さ。
- `rollback_spec`: `E` の新しいほうから取り除き、長さを `s` にした列の状態になる。つまり `snapshot()` が `s` だった時点の連結関係に一致する。手数は `2 + 取り消す回数`。
- `root` を使う操作の手数は、`log2 n` の定数倍と定数の和以下。

差分テスト（`tests/diff/rollback_union_find.py`）と C++ のテスト（`tests/rollback_union_find.cpp`）で、翻訳と実装を確かめる。

- 差分テスト: 9 頂点以下の乱択の操作列。
- C++ のテスト: 12 頂点以下の乱択の操作列を、有効な辺から素朴に求めた連結成分と比べる。`2^18` 頂点の併合と巻き戻し。

## 元のソースからの変更

- 元のソースはない（新規）。
