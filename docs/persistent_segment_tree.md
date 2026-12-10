# persistent_segment_tree（永続セグメント木）

`library/segment_tree/persistent_segment_tree.hpp` の `cp::PersistentSegmentTree<M>` は、過去のすべての版を読み書きできるセグメント木。元のソース（`experiments/`）にはなく、ライブラリの拡充として追加した。

## 使い方

```cpp
cp::PersistentSegmentTree<M> st(v);   // 版 0 は v
int a = st.set(0, i, x);              // 版 0 の v[i] を x に変えた新しい版の番号
M s = st.product(a, l, r);            // 版 a の op(v[l], ..., v[r-1])
M y = st.get(0, i);                   // 版 0 の v[i]（set の影響を受けない）
```

| 操作 | 結果 | 時間 |
|---|---|---|
| `PersistentSegmentTree<M>(n)` | 版 0 は `n` 個の `M::e()` | O(n) |
| `PersistentSegmentTree<M>(v)` | 版 0 は `v` | O(n) |
| `versions()` | 版の個数。版の番号は `0` から `versions() - 1` | O(1) |
| `set(ver, i, x)` | 版 `ver` の `i` 番目を `x` にした新しい版を作り、その番号を返す | O(log n) |
| `get(ver, i)` | 版 `ver` の `i` 番目 | O(log n) |
| `product(ver, l, r)` | 版 `ver` の `[l, r)` の積（`l == r` なら `M::e()`） | O(log n) |

## 前提

- `M` はモノイド。`segment_tree.md` と同じく、静的メンバー `M::e()` と、引数依存の名前探索で見つかる `op(M, M)` を持つ（例: `algebraic_structure/monoid.hpp`）。可換でなくてよい。
- `0 ≤ ver < versions()`、`0 ≤ i < n`、`0 ≤ l ≤ r ≤ n`。
- `n ≤ 2^29`。`h` を `n ≤ 2^h` となる最小の整数として、節点の総数 `2 * 2^h + (set の回数) * (h + 1)` が `2^31` 未満。
- 領域: 構築で O(n)、`set` 1 回につき `h + 1` 個の節点（O(log n)）。

## 実装

版ごとに根の番号を持つ。`set` は根から葉までの経路の節点だけを新しく作り、経路から外れた子は元の版と共有する。節点は配列の末尾に追加するだけで、書き換えない。

## 検証（新方式、`docs/translation.md`）

`verifier/lean_translate.py` がヘッダから `Proofs/Cpp/Gen/PersistentSegmentTree.lean` を生成する。

`Valid m st N vs` は「`st` が持つ版は、長さ `N` の列の並び `vs`」を表す。各版の根は高さ `h` の木（`Rep`）で、葉の値がその版の列と一致し、内部の節点は子の積を持つ。

- `init_vec_spec`・`init_int_spec`: 構築した木の版は 1 つで、`v`（または `n` 個の `e`）。
- `set_spec`: 返す番号は呼び出し前の版の個数。版の並びは `vs ++ [vs[ver].set i x]` になる（過去の版は変わらない）。節点は `h + 1` 個増える。
- `get_spec`・`product_spec`: 版 `ver` の値と区間積。木は変わらない。
- `versions_spec`: 版の個数。
- `height`: `h = 0` または `2^h < 2N`。手数は `h` の 1 次式なので O(log n)。

差分テスト（`tests/diff/persistent_segment_tree.py`）と C++ のテスト（`tests/persistent_segment_tree.cpp`）で、翻訳と実装を確かめる。C++ のテストでは、すべての版を配列のまま持つ実装と比べる。可換でないモノイド（文字列の連結）も使う。

## 元のソースからの変更

- 元のソースはない（新規）。
