# gauss（掃き出し法）

`library/number/gauss.hpp` の関数 `cp::determinant`・`cp::matrix_rank`・`cp::linear_solve` は、体 `T`（素数を法とする `ModInt` など）の行列に対する掃き出し法である。元のソース（`experiments/`）にはなく、ライブラリの拡充として追加した。

## 関数

- `determinant(a)`: `n × n` 行列 `a` の行列式。
- `matrix_rank(a)`: `n × m` 行列 `a` の階数。
- `linear_solve(a, b)`: `a x = b` の解の 1 つ（自由変数は 0）。解がなければ空のベクトル。

条件と計算量:

- `T` は体（`0` でない `x` に `1 / x` が逆元）。前提: `a` の各行の長さが等しい（`m`）、`b.size() == a.size()`、`n, m < 2^31`。
- `n = 0` のとき列数は分からないので `m = 0` として扱う（`linear_solve` は空を返す）。`m = 0` では解は空のベクトルなので、空の戻り値は解なしと区別できない。
- 計算量: `determinant` は `O(n^3)`、`matrix_rank`・`linear_solve` は `O(n m min(n, m))`（証明した手数の上界は `O(n m^2 + m^2)` の形）。

## 実装

`determinant` は列ごとに 0 でないピボットを探して行を交換し（符号を反転）、下の行から消去する。`linear_solve` は簡約階段形を作る。ピボット行を `1` に正規化し、他のすべての行からその列を消す。最後に、ピボットのない行の右辺が `0` でなければ解なし、そうでなければピボット列にその行の右辺を置く。`matrix_rank` は同じ消去を右辺 `0` で行い、ピボット数を返す。

## 検証（新方式、`docs/translation.md`）

`verifier/lean_translate.py` がヘッダから `Proofs/Cpp/Gen/Gauss.lean` を生成する。`T` から体 `F` への単射 `z` が演算を保つこと（`Rep`）を前提に、Mathlib の行列で証明する。

- `Proofs/Math/GaussMath.lean`: ブロック三角行列の行列式、行交換・行の加算と行列式、行基本変形と連立方程式の解の集合。
- `Proofs/Cpp/Gauss.lean`:
  - `determinant_spec`: 戻り値は `Matrix.det`（処理済みの列は三角 `BT`、符号と対角成分の積を `OInv` で保つ）。
  - `linear_solve_spec`: 戻り値は長さ `m` の解か、空で解なし（解の集合 `SolEq` と簡約階段形 `Ech` を保ち、`sol_ok`・`nosol`）。
  - `matrix_rank_spec`: 戻り値は `Matrix.rank`（右辺 0 の消去で核が保たれ `ker_eq`、階数・退化次数の定理で階数が等しく、簡約階段形の階数はピボット数 `rank_rref`）。
  - 手数: `determinant` は `1 + n((n+1)^2 + 3)` 以下、`linear_solve` は `2 + m(n+2)(m+3) + 2n + m` 以下、`matrix_rank` は `2 + n + m(n+2)(m+3)` 以下。

差分テスト（`tests/diff/gauss.py`、`T = ModInt<998244353>`）と C++ のテスト（`tests/gauss.cpp`、`GF(7)` 上の総当たり: 置換による行列式、行空間の大きさによる階数、全探索による可解性）で翻訳と実装を確かめる。

## 元のソースからの変更

- 元のソースはない（新規）。
