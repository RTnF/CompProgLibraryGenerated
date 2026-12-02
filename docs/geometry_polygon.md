# polygon（凸包・面積・点の内外判定）

`library/geometry/polygon.hpp` の `convex_hull`、`area`、`in_polygon` と型エイリアス `Polygon<T>`・`Points<T>`（`std::vector<Vec2<T>>`）で、原本は `experiments/library/cpp/geometry/polygon.hpp`。依存部品は `vector`、`line`。

| 呼び出し | 結果 | 時間 |
| --- | --- | --- |
| `convex_hull(p, strict = true)` | `p` を `compare_x` の順（整数では辞書式順）に並べ替え、Andrew の単調鎖で凸包の頂点を反時計回りに返す。`strict` なら同一直線上の点を除き、`!strict` なら境界上の点を残す。`n ≤ 2` は `p` をそのまま返す | `O(n log n)` |
| `area(s)` | `-(Σ (y_{i+1} + y_i)(x_{i+1} - x_i)) / 2`（添字は `n` を法とする）。反時計回りなら正の面積（靴紐公式）。`T` が整数なら `long double` で計算して切り捨て | `O(n)` |
| `in_polygon(p, poly)` | `p` から下へ延ばした半直線と辺（x の範囲を `EPS` だけ左へずらす）の交差数の偶奇 | `O(n)` |

前提: 入力と途中の値が `T` の範囲に収まり、`n < 2^31`。`convex_hull(p, false)` は点が相異なる（同じ点が2回以上あると内部の点が残る。`docs/experiments_findings.md`）。

## 検証

生成モデル `Proofs/Cpp/Gen/Polygon.lean`、証明 `Proofs/Cpp/Geometry/{Polygon,Hull}.lean` と `Proofs/Math/ConvexHull.lean`、公開定理 `Proofs/Cpp/Polygon.lean`（`Proofs.Cpp.Polygon.Spec.*`）。

- `convex_hull`（`long long` の点）: 生成モデルが純粋な単調鎖 `hullList`（下側の鎖のあと、下側の鎖より下へは戻らない上側の鎖）を計算し（`convex_hull_chain`、任意の `T`）、結果が点集合の凸包 `HullOf` であることを示した（`convex_hull`）: 下側の鎖と上側の鎖は端で接し、どちらも凸（`strict` では真に左へ曲がり、`!strict` では左へ曲がるか直進）、頂点は入力の点、すべての入力点がすべての辺の左側か辺上にあり、`strict` で全点が一直線上でなければ接続点でも真に左へ曲がる。鍵は右半平面のベクトルでの外積の推移律（Plücker の恒等式）。手数は `sortCost n + 60 n + 20`。比較関数つきの `std::sort` は 1 比較を 1 手と数える（`Proofs/Cpp/Lib/SortBy.lean`）。
- `area`: 任意の `T` で上の式（の `T` への変換）を返し、厳密な有理数では靴紐公式 `½ Σ cross(s_i, s_{i+1})` に等しい（`area_shoelace`）。
- `in_polygon`: 任意の `T` で交差数の偶奇を返す（`in_polygon`。整数の `T` では傾きの割り算が切り捨て）。
- `long double`: `convex_hull` は座標が絶対値 `2^30` 以下の整数なら全演算が厳密で、結果は整数点の凸包（`convex_hull_ld`）。任意の `T` で、点の整数点への写像と、その下で C++ の向きの判定が整数の判定に一致する点の条件を与えれば単調鎖を計算する（`convex_hull_generic`）。`area` は累積の丸めを含め、`((1 + 2^-64)^(n+1) - 1)·½Σ|t_i|`（`area_err`）と各項の誤差上界の和の半分以内で厳密な靴紐公式の値に一致する（`area_ld_err`）。`in_polygon` は各辺の判定の余裕（x の差と `±EPS`、辺の高さと `p.y`）が誤差上界を超えるとき厳密な値の偶奇と一致する（`in_polygon_ld`）。任意の座標でも、入力の 3 点の向きの判定と x の比較がすべて余裕を持つとき（厳密な外積が 0 か `EPS` を超え、丸めの誤差上界より `±EPS` から離れている。`HullMargins`）、結果は入力の点の凸包（座標の公分母を掛けた整数点で述べる、`convex_hull_ld_margin`）。余裕のない入力では丸めた向きの判定が凸性を崩しうる（アルゴリズムの性質で、どの証明でも保証できない）。`long long` の `convex_hull` は外積と比較がすべて厳密なので完全に証明済み。
- C++ では総当たりの凸包・靴紐公式・交差数（`tests/geometry_polygon.cpp`）、原本との比較、生成モデルとの差分（`tests/diff/geometry_polygon.py`）を確かめる。

## 元のソースからの変更

- `in_polygon` の `Line{poly[i], poly[j]}`（クラステンプレートの実引数推論）を `Line<T>{poly[i], poly[j]}` と書いた（同じ型）。
- 名前空間 `cp` に置き、`std::` を修飾した。API・機能・`strict` の既定値は元のまま。
