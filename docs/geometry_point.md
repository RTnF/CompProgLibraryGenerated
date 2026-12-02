# point（偏角ソート用の点）

`library/geometry/point.hpp` の `cp::Point<T>`（既定 `T = long long`）と `cp::Point3<T>` で、原本は `experiments/library3/cpp/Geometry/Point.hpp`。`Point` は座標と象限を持ち、`operator<` で偏角の順に並べる（Library Checker の Sort Points by Argument の形）。

| 呼び出し | 結果 | 時間 |
| --- | --- | --- |
| `Point()` / `Point(x, y)` | `(0, 0)` / `(x, y)` と、その象限 | `O(1)` |
| `p.setX(x)` / `p.setY(y)` | 座標を変え、象限を付け直す | `O(1)` |
| `p.setQuadrant()` | `quadrant` を座標の象限にする: `x < 0, y < 0` は 0、`x ≥ 0, y < 0` は 1、`x ≥ 0, y ≥ 0`（原点を含む）は 2、`x < 0, y ≥ 0` は 3 | `O(1)` |
| `a < b` | 象限が違えば象限の小さい方、同じなら外積 `a.x b.y - b.x a.y` が 0 でなければ正（`b` が `a` の反時計回り）か、0 なら `x`、次に `y` の小さい方 | `O(1)` |
| `os << p` | `x y` を出力 | `O(1)` |
| `Point3(x, y, z)` | 3 次元の点（フィールドのみ） | `O(1)` |

象限の番号の順は偏角 `(-π, π]` の順（原点と正の x 軸は偏角 0）なので、`std::sort` は点を偏角の順に、同じ半直線上の点を `(x, y)` の辞書式順に並べる。

前提: 入力と途中の値（外積）が `T` の範囲に収まる。`quadrant` を直接書き換えたときは `setQuadrant()` を呼ぶ（`x`・`y` を直接書き換えたときも同じ。原本と同じ）。

## 検証

生成モデル `Proofs/Cpp/Gen/Point.lean`、証明 `Proofs/Cpp/Geometry/Point.lean`、公開定理 `Proofs/Cpp/Point.lean`（`Proofs.Cpp.Point.Spec.*`）。

- 任意の `T` で、構築子・setter・`setQuadrant` が座標と象限 `quadVal x y` を、`operator<` が上の式を返し、定数手で終わることを示した。
- `long long`（`Int`）では、象限が座標の象限に等しい点（構築子・setter の結果はすべてそう）の上で `operator<` が強い全順序であることを示した: 非反射（`lt_irrefl`）、推移（`lt_trans`）、相異なる点で全順序（`lt_total`）、非対称（`lt_asymm`）。推移律は、同じ象限で正になる一次関数 `f`（象限ごとに `±x ± y`）と Plücker の恒等式 `f(b)·cross(a,c) = cross(a,b)·f(c) + cross(b,c)·f(a)` による。`std::sort` の比較関数の要件（狭義の弱順序）を満たす。
- C++ では、格子上の全組・全3つ組での順序の性質と偏角の参照順序との一致、ランダムな点の整列（`tests/geometry_point.cpp`）、原本との比較（`tests/test_point_original.py`）、生成モデルとの差分（`tests/diff/geometry_point.py`）を確かめる。`operator<<` は入出力なので証明の対象外（`unverified_functions`）。

## 元のソースからの変更

- 名前空間 `cp` に置き、`int8_t` を `std::int8_t`、`ostream` を `std::ostream` と書き、`<cstdint>`・`<ostream>` を include した。既定の型 `ll` を `long long` と書いた（同じ型）。API・フィールド・機能は元のまま。
