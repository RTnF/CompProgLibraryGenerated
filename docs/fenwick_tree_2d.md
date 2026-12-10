# fenwick_tree_2d（2 次元 Fenwick 木）

`library/segment_tree/fenwick_tree_2d.hpp` の `cp::FenwickTree2D<T>` は、`h` 行 `w` 列の表 `A` への 1 点加算と、長方形の和を扱う。元のソース（`experiments/`）にはなく、ライブラリの拡充として追加した。

| メンバー | 内容 | 時間 |
| --- | --- | --- |
| `FenwickTree2D(int h, int w)` | すべて 0 の表 | O(h w) |
| `FenwickTree2D(const std::vector<std::vector<T>> &a)` | 表 `a`（各行の長さは等しい） | O(h w) |
| `sum(int i, int j)` | `[0, i) × [0, j)` の和 | O(log h log w) |
| `sum(int i1, int j1, int i2, int j2)` | `[i1, i2) × [j1, j2)` の和 | O(log h log w) |
| `add(int i, int j, T x)` | `A[i][j] += x` | O(log h log w) |

4 引数の `sum` の引数の順は `CumulativeSum2D` と同じ（左上、右下）である。

前提: `0 <= h, w < 2^31 - 2`。`sum` は `0 <= i1 <= i2 <= h`、`0 <= j1 <= j2 <= w`、`add` は `0 <= i < h`、`0 <= j < w`。`T` は可換群で、`T()` と `T(0)` は零元（2 引数の `sum` と `add` だけなら引き算は要らない）。`T` が整数型なら途中の和が `T` に収まること。追加領域は O((h + 1)(w + 1))。

## 実装

行についての Fenwick 木で、節点 `k`（1 始まり）は行 `[k - lowbit(k), k)` の和を 1 行とみなした `FenwickTree<T>` である。表からの構築では、行を親の節点へ順に足し込んでから、各節点の行の `FenwickTree` を作る。

## 検証（新方式、`docs/translation.md`）

`verifier/lean_translate.py` がヘッダから `Proofs/Cpp/Gen/FenwickTree2d.lean` を生成する。`Proofs/Cpp/FenwickTree2d.lean` で、表 `A : Nat → Nat → T` を表すこと `Rep t h w A` のもとで、次を任意の可換加法モノイド `T`（4 引数の `sum` は可換群）について証明する。

- `init_int_spec`・`init_vec_spec`: 構成子は零の表・`A i j = a[i][j]` を表す（前者は `T()` が 0 であることを仮定）。手数は `O((h + 1)(w + 1))`。
- `sum_spec`・`sum_rect_spec`: 結果は長方形の和の定義 `rect`。手数は `O((log h + 1)(log w + 1))`。
- `add_spec`: `A i j += x` の後の表を表す。手数は `O((log h + 1)(log w + 1))`。

証明の要点: 行（`Nat → T`）も可換モノイドなので、1 次元の Fenwick 木の補題（`seg`、`Covers`、`build_step`）を行を要素として使える。

差分テスト（`tests/diff/fenwick_tree_2d.py`）と C++ のテスト（`tests/fenwick_tree_2d.cpp`、定義どおりの計算との比較）で翻訳と実装を確かめる。

## 元のソースからの変更

- 元のソースはない（新規）。
