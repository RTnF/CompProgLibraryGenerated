# group_library3（旧版の群）

`library/algebraic_structure/group_library3.hpp` の `cp::library3::GroupSum<T>`・`cp::library3::GroupAffine<T>` で、原本は `experiments/library3/cpp/AlgebraicStructure/Group.hpp`（旧版）。新版は `library/algebraic_structure/group.hpp`（`cp::GroupSum` など。アクセサ `x()` と単項マイナスの `inv`）で、旧版は public field と `e().x - x` の `inv` を持つので、同じ名前のまま名前空間 `cp::library3` に置いた。

| 呼び出し | 結果 | 時間 |
| --- | --- | --- |
| `GroupSum(x)` / `GroupSum()` | `x` / `e()`（`0`） | `O(1)` |
| `GroupSum::e()` | `0` | `O(1)` |
| `op(a, b)` | `a.x + b.x` | `O(1)` |
| `a.inv()` | `e().x - a.x` | `O(1)` |
| `GroupAffine(a, b)` / `GroupAffine()` | `x ↦ a x + b` / `e()`（`(1, 0)`） | `O(1)` |
| `op(p, q)` | `(p.a q.a, p.b q.a + q.b)`（先に `p`、次に `q`） | `O(1)` |
| `p.inv()` | `(1 / p.a, -p.b / p.a)`（`p.a ≠ 0`） | `O(1)` |

前提: 入力と途中の値が `T` の範囲に収まる。`GroupAffine::inv` は `a ≠ 0`（整数の `T` では割り算が切り捨てで、逆元になるのは `a = ±1` のとき）。

## 検証

生成モデル `Proofs/Cpp/Gen/GroupLibrary3.lean`（Lean の名前空間 `Proofs.Cpp.Gen.library3`）、証明 `Proofs/Cpp/Library3/Group.lean`、公開定理 `Proofs/Cpp/GroupLibrary3.lean`。

- 任意の `T` で各関数が表の値を定数手で返す。
- 可換環（`long long` を `Int` として）で `GroupSum` が群（結合律・単位元・逆元）、体で `GroupAffine` の `op` が写像の合成で、結合律・単位元 `e`、`a ≠ 0` での逆元 `inv`。
- C++ では表の値と群の法則（`tests/group_library3.cpp`）、原本との比較（`tests/test_library3_original.py`）、生成モデルとの差分（`tests/diff/group_library3.py`）を確かめる。

- 浮動小数（`Flt p`: float 24・double 53・long double 64 ビットの仮数、演算ごとの最近接丸め）では、各演算が厳密な値の相対 `2^-p` 以内（`sum_op_float`・`sum_inv_float`・`affine_op_float`・`affine_inv_float`）。浮動小数は体でないので群の法則そのものは主張しない。

## 元のソースからの変更

- 名前空間 `cp::library3` に置いた（新版と同じクラス名なので）。API・フィールド・式は元のまま。
