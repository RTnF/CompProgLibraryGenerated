# lagrange_interpolation（ラグランジュ補間）

`library/fps/lagrange_interpolation.hpp` は、`f(0), …, f(n - 1)` から次数 `n` 未満の多項式 `f` の `f(x)` を求める関数である。素数を法とする剰余で計算する。元のソース（`experiments/`）にはなく、ライブラリの拡充として追加した。

## lagrange_interpolation

`cp::lagrange_interpolation(const std::vector<mint> &y, mint x)` は、`0 ≤ i < n` で `f(i) = y[i]` を満たす次数 `n` 未満のただ 1 つの多項式 `f` の `f(x)` を返す。`n = 0` なら `0` を返す。

例: `y = {0, 1, 5, 14}`（`Σ_{k ≤ i} k²`）、`x = 100` なら `338350`。

条件と計算量:

- `mint` は素数 `p` を法とする剰余類の型（`cp::ModInt<p>`）。整数からの構築、`+`、`-`、`*`、`/` を使う。
- 前提: `n = |y| < p`、`n < 2^30`。`x` は任意の値でよい（`0 ≤ x < n` でもよい）。
- 計算量: 時間 O(n + log p)（除算は `Combination` の構築での 1 回）、追加領域 O(n)。

## 実装

`f(x) = Σ_i y[i] Π_{j ≠ i} (x - j) / (i - j)` を計算する。

- 分子: `x - j` の前からの積 `pre[i] = Π_{j < i} (x - j)` と後ろからの積 `suf[i] = Π_{i ≤ j < n} (x - j)` を使う。
- 分母: `Π_{j ≠ i} (i - j) = (-1)^{n-1-i} i! (n-1-i)!` なので、`Combination<mint>(n)` の `inv_fact` を掛け、`n - 1 - i` が奇数なら引く。

## 検証（新方式、`docs/translation.md`）

`verifier/lean_translate.py` がヘッダから `Proofs/Cpp/Gen/LagrangeInterpolation.lean` を生成する（`Combination` の生成モデルを import する）。

- `Proofs/Math/LagrangeMath.lean`（体 `F` 上）:
  - `basis n i x = Π_{j < n, j ≠ i} (x - j) / (i - j)`、`lagVal n y x = Σ_{i < n} y i · basis n i x`（ラグランジュ補間の定義どおりの式）。
  - `basis_eq`: 前後の積と階乗による表示。どの体でも成り立ち、仮定はいらない。
  - `lagVal_eq_eval`: `1 ≤ k < n` で `(k : F) ≠ 0`（節点 `0, …, n - 1` が相異なる）なら、次数 `n` 未満で `f(i) = y i`（`i < n`）を満たす任意の多項式 `f : F[X]` について `lagVal n y x = f.eval x`。
  - Mathlib の `Mathlib.LinearAlgebra.Lagrange` は監査済みのモジュール（`verification/mathlib_audit_modules.txt`）の閉包に入っていない。このため、ラグランジュ多項式 `lagPoly` を自前で作り、監査済みの `Mathlib.Algebra.Polynomial.Roots` の一意性（`eq_of_natDegree_lt_card_of_eval_eq`）で特徴付けた。
- `Proofs/Cpp/LagrangeInterpolation.lean`: `mint` について一般に証明する。
  - 仮定 `Rep V z`: `z : mint → F` が `Combination.Rep`（`*`・`1`・`0`・キャスト・`1 / a`）を満たし、正しく表された値 `V` の上で `+`・`-` を保つ。積・`0`・キャストは `V` を満たす。
  - `lagrange_interpolation_spec`: `V x` と `1 ≤ k ≤ n` で `(k : F) ≠ 0` の下で、`z r = lagVal n (z ∘ y) (z x)`。手数は `6 + 12n` 以下（`mint` の演算は 1 手）。
  - `lagrange_interpolation_eval`: 同じ前提の下で、次数 `n` 未満で `f(i) = z y[i]` を満たす任意の `f : F[X]` について `z r = f.eval (z x)`。
  - `rep_modint`: `mint = cp::ModInt<p>`（`p` 素数）で、`V` を `x < p`、`z` を `ZMod p` への剰余写像とすると `Rep` が成り立つ。`n < p` なら `Combination.hchar_modint` で標数の仮定も成り立つ。

差分テスト（`tests/diff/lagrange_interpolation.py`、`mint = cp::ModInt<998244353>`）と C++ のテスト（`tests/lagrange_interpolation.cpp`）で、翻訳と実装を確かめる。

- 差分テスト: `n ≤ 30` の乱択の値。節点の内側と外側の `x` で評価する。
- C++ のテスト: 次数 `n` 未満の乱択の多項式の値から補間し、ホーナー法の値と比べる。法は `998244353`、`10^9 + 7`、`7`（`n ≤ 6`）、`2`（`n ≤ 1`）。`n = 0`、`n = 200000`。

## 元のソースからの変更

- 元のソースはない（新規）。
