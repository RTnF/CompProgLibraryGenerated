# vector（2次元ベクトル）

`library/geometry/vector.hpp` の `cp::Vec2<T>`（既定 `T = long double`）と `cp::sign` は平面のベクトル演算と許容誤差つきの符号で、原本は `experiments/library/cpp/geometry/vector.hpp`。`cp::EPS = 1e-12L`。

| 呼び出し | 結果 | 時間 |
| --- | --- | --- |
| `sign(x)` | `x` を `long double` にして `EPS` より大きければ 1、`-EPS` より小さければ -1、それ以外は 0 | `O(1)` |
| `Vec2()` / `Vec2(x, y)` | `(0, 0)` / `(x, y)` | `O(1)` |
| `a + b`, `a - b`, `a * k`, `a / k` | 成分ごとの演算 | `O(1)` |
| `a * b`, `a / b` | 複素数としての積・商（`b ≠ 0`） | `O(1)` |
| `a == b`, `a != b` | 両成分の差の `sign` が 0 か | `O(1)` |
| `a.arg_zone()` | 方向の区分 `-3 … 4`（偏角 `(-π, π]` の順。原点と正の x 軸は 0） | `O(1)` |
| `Vec2::cross(a, b)` | 外積 `a.x b.y - a.y b.x` | `O(1)` |
| `Vec2::compare_arg(a, b)` | 区分が小さい、または同じ区分で `b` が `a` から反時計回り（`sign(cross) > 0`） | `O(1)` |
| `Vec2::compare_x(a, b)` | `x` の差の `sign` が 0 なら `a.y < b.y`、それ以外は `a.x < b.x` | `O(1)` |

前提: 入力と途中の値が `T` の範囲に収まる。`a / k` と `a / b` は 0 で割らない。

## 検証

C++ ソースを生成モデル `Proofs/Cpp/Gen/Vector.lean` に翻訳し、`Proofs/Cpp/Geometry/Vector.lean` で証明した。公開定理は `Proofs/Cpp/Vector.lean`（`Proofs.Cpp.Vector.Spec.*`）。

- 各関数が表の式を返すことを任意の `T` で示した。`T = long long`（`Int`）では `sign` が符号そのもの（`sign_int`）、`==` が等しさ（`op_eq_int`）、`compare_x` が辞書式順序（`compare_x_int`）。
- `long double` は演算ごとに 64 ビットの仮数へ最近接丸めする（`roundLD`、`Proofs/Cpp/Lib/Real.lean`。相対誤差 `2^-64` 以下を `round_err` で、`2^64` 未満の整数は丸めで変わらないことを `round_int` で証明。`EPS` も最も近い `long double`、`eps_bounds`）。生成モデルの丸めはハードウェアの値と一致することを確かめた。`T = long double`（`LD`）では、各演算の結果が同じ式の厳密な値を誤差上界の範囲で追うこと（`*_ld`: `Tracks`、上界は式に沿って伝播。`cross_ld_err` は `3·2^-64(|a.x b.y| + |a.y b.x|)`）、`sign` を通した判定（`==`・`compare_arg`・`compare_x`）が厳密な値の判定と一致すること（厳密な値が `±EPS` から誤差上界より離れているとき、`sign_of_approx`）を証明した。指数の範囲（溢れ・非正規化数がないこと）は前提。
- C++ では式と全区分の総当たり（`tests/geometry_vector.cpp`）、原本との比較（`tests/test_geometry_original.py`）、生成モデルとの差分（`tests/diff/geometry_vector.py`）を確かめる。

## 元のソースからの変更

- 演算子 `*`、`/`、`==`、`!=` に `const` を付けた（const のオブジェクトでも呼べる。結果は同じ）。
- `arg_zone` の表を `static int q[3][3]` から `static constexpr int q[3][3]` にした（書き換えないので同じ）。
- `EPS` をテンプレートの大域定数でなく `cp::EPS` として定義した（値は同じ `1e-12L`）。名前空間 `cp` に置いた。
