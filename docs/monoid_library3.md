# monoid_library3（旧版の積モノイド）

`library/algebraic_structure/monoid_library3.hpp` の `cp::library3::MonoidMul<T>` で、原本は `experiments/library3/cpp/AlgebraicStructure/Monoid.hpp`（旧版）。新版は `library/algebraic_structure/monoid.hpp` の `cp::MonoidMul`（既定の型と隠れた friend の暗黙変換を持つ）。

| 呼び出し | 結果 | 時間 |
| --- | --- | --- |
| `MonoidMul(x)` / `MonoidMul()` | `x` / `e()`（`1`） | `O(1)` |
| `MonoidMul::e()` | `1` | `O(1)` |
| `op(a, b)` | `a.x * b.x` | `O(1)` |

前提: 入力と途中の値が `T` の範囲に収まる。

## 検証

生成モデル `Proofs/Cpp/Gen/MonoidLibrary3.lean`、証明 `Proofs/Cpp/Library3/Monoid.lean`、公開定理 `Proofs/Cpp/MonoidLibrary3.lean`。任意の `T` で表の値を定数手で返し、可換環で `op` が結合的で `e` が単位元。C++ では値と法則（`tests/monoid_library3.cpp`）、原本との比較（`tests/test_library3_original.py`）、生成モデルとの差分（`tests/diff/monoid_library3.py`）を確かめる。

浮動小数（`Flt p`）では `op` が厳密な積の相対 `2^-p` 以内（`op_float`）。

## 元のソースからの変更

- 名前空間 `cp::library3` に置いた。API・フィールド・式は元のまま。
