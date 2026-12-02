# mapping_library3（旧版のアフィン写像）

`library/algebraic_structure/mapping_library3.hpp` の `cp::library3::Affine<T>` で、原本は `experiments/library3/cpp/AlgebraicStructure/Mapping.hpp`（旧版）。写像 `X → X` は合成で変換モノイドをなす（恒等写像 `ide`、適用 `apply`、合成 `compose`）。新版では `library/algebraic_structure/group.hpp` の `GroupAffine` が同じ写像を `e`・`op`・`apply(const T &)` で持つ。

| 呼び出し | 結果 | 時間 |
| --- | --- | --- |
| `Affine(a, b)` / `Affine()` | `x ↦ a x + b` / `ide()`（`(1, 0)`） | `O(1)` |
| `Affine::ide()` | `(1, 0)` | `O(1)` |
| `f.apply<U>(x)` | `a * x + b`（`T` と `U` の通常の算術変換、結果を `U` に変換） | `O(1)` |
| `compose(p, q)` | `(p.a q.a, p.b q.a + q.b)`（先に `p`、次に `q`） | `O(1)` |
| `f.inv()` | `(1 / a, -b / a)`（`a ≠ 0`） | `O(1)` |

前提: 入力と途中の値が型の範囲に収まる。`inv` は `a ≠ 0`。

## 検証

生成モデル `Proofs/Cpp/Gen/MappingLibrary3.lean`、証明 `Proofs/Cpp/Library3/Mapping.lean`、公開定理 `Proofs/Cpp/MappingLibrary3.lean`。

- 任意の `T`（`apply` は任意の `U`。インスタンスの積・和・変換 `Cpp.MulResult`・`Cpp.AddResult`・`Cpp.Conv`）で各関数が表の値を定数手で返す。`T = U` が可換環なら `apply` は `a x + b`（`apply_ring`）。
- 体で `apply (compose p q) x = apply q (apply p x)`、`compose` の結合律、単位元 `ide`、`a ≠ 0` での逆元 `inv`（`affine_laws`）。
- C++ では表の値と法則（`tests/mapping_library3.cpp`）、原本との比較（`tests/test_library3_original.py`）、生成モデルとの差分（`tests/diff/mapping_library3.py`）を確かめる。

- 浮動小数（`Flt p`）では、`apply` が `a x + b` の 2 回の丸めの誤差上界以内（`apply_float`）、`compose` の各成分も同様（`compose_float`）。

## 元のソースからの変更

- 名前空間 `cp::library3` に置いた。API・メンバー関数テンプレート `apply<U>`・式は元のまま。
