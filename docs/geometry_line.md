# line（直線・線分の交差）

`library/geometry/line.hpp` の `cp::Line<T>` と交差の関数で、原本は `experiments/library/cpp/geometry/line.hpp`。依存部品は `vector`。

| 呼び出し | 結果 | 時間 |
| --- | --- | --- |
| `Line(p, q)` | `p` と `q` を通る直線（`p != q` を assert） | `O(1)` |
| `vector_intersection(l, m)` | 方向の外積の `sign` が 0（平行）なら `nullopt`、それ以外は `l.p + s (l.q - l.p) = m.p + u (m.q - m.p)` を満たす `(s, u)` | `O(1)` |
| `line_intersection(l, m)` | 2直線の交点 `l.p + s (l.q - l.p)` | `O(1)` |
| `segment_intersection(l, m)` | `0 ≤ s, u ≤ 1` のときだけその交点 | `O(1)` |
| `find_point(l, x)` | 直線上の x 座標 `x` の点の y 座標（垂直でないことを assert） | `O(1)` |

前提: 入力と途中の値が `T` の範囲に収まる。`T` が整数なら割り算は C++ の切り捨て（幾何的な意味は浮動小数で使う）。

## 検証

生成モデル `Proofs/Cpp/Gen/Line.lean`、証明 `Proofs/Cpp/Geometry/Line.lean`、公開定理 `Proofs/Cpp/Line.lean`（`Proofs.Cpp.Line.Spec.*`）。

- 任意の `T` で各関数が C++ の式（Cramer の公式と同じ計算）を返すことを示した（整数の `T` では切り捨ての割り算）。
- 厳密な有理数では、外積が 0 でなければ返す `(s, u)` が実際に共有点の媒介変数で（`params_meet`）、`line_intersection` の点が両方の直線上にあり（`meet_on_both`）、`find_point` の点が直線上にある（`find_point_on_line`）。`long double`（丸めあり）では、平行判定が厳密な判定と一致し（方向の外積が `±EPS` から誤差上界より離れているとき、`parallel_ld`）、計算した `(s, u)`・交点・`find_point` の値が厳密な値を伝播した誤差上界の範囲で追う（`vector_intersection_ld`・`line_intersection_ld`・`find_point_ld`。除数の誤差がその厳密な値より小さいとき）。
- C++ では `long double` の厳密な値と `long long` の式（`tests/geometry_line.cpp`）、原本との比較、生成モデルとの差分（`tests/diff/geometry_line.py`）を確かめる。

## 元のソースからの変更

- 名前空間 `cp` に置き、`std::` を修飾した。API・機能は元のまま。
