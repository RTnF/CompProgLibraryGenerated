# combination

`library/modint/combination.hpp` は素数を法とする二項係数のクラス `cp::Combination<mint>` である。元のソース（`experiments/`）にはなく、ライブラリの拡充として追加した。`modint.hpp` の `C`（固定の大域表）と違い、大きさを実行時に指定する。

## Combination

- `Combination<mint>(N)`: `0 ≤ n ≤ N` の `n!` と `1/n!` を前計算する。
- `fact(n)`、`inv_fact(n)`（`0 ≤ n ≤ N`）。
- `C(n, k) = n! / (k! (n - k)!)`、`P(n, k) = n! / (n - k)!`。`k < 0`、`k > n`、`n < 0` なら `0`。
- `H(n, k)`: `n` 種類から重複を許して `k` 個選ぶ組合せの数。`n = k = 0` なら `1`、それ以外は `C(n + k - 1, k)`。

条件と計算量:

- `mint` は素数 `p > N` を法とする剰余類の型（`cp::ModInt<p>`）。整数からの構築、`*`、`/` を使う。
- 前提: `0 ≤ N < p`、`N < 2^31 - 1`。`C`・`P` の `n`、`H` の `n + k - 1` は `N` 以下。
- 計算量: 構築 O(N + log p)、各問い合わせ O(1)。

## 実装

`fact[i] = fact[i - 1] · i` を前から計算する。`inv[N] = 1 / fact[N]` の 1 回だけ逆元を求め、`inv[i - 1] = inv[i] · i` を後ろから計算する。

## 検証（新方式、`docs/translation.md`）

`verifier/lean_translate.py` がヘッダから `Proofs/Cpp/Gen/Combination.lean` を生成する。

- `Proofs/Math/CombMath.lean`: 標数が `N` より大きい体で `n! ≠ 0`。`n! / (k! (n - k)!) = C(n, k)`、`n! / (n - k)! = n^{\underline k}`。
- `Proofs/Cpp/Combination.lean`: `mint` について一般に証明する。`mint` から体 `F` への写像 `z` が `*`・`1`・`0`・整数のキャストを保ち、`1 / a` が非零の `a` の逆元になること（`Rep`）を仮定する。
  - `init_spec`: 表は `Valid`（`z fact[i] = i!`、`z inv[i] = (i!)⁻¹`）。手数は `3 + 4N` 以下（`mint` の演算は 1 手。`cp::ModInt` の除算 1 回の O(log p) は `modint` 側の証明）。
  - `fact_spec`、`inv_fact_spec`、`C_spec`（範囲内で `z = C(n, k)`、範囲外で `0`）、`P_spec`（`descFactorial`）、`H_spec`。
- `Proofs/Cpp/CombinationModInt.lean`: `mint = cp::ModInt<p>`（`p` 素数）で `z` を `ZMod p` への剰余写像とすると `Rep` が成り立つ（`rep_modint`、除算は `7 + bitWidth (p - 2)` 手）。`p > N` なら標数の仮定も成り立つ（`hchar_modint`）。

差分テスト（`tests/diff/combination.py`、`mint = cp::ModInt<998244353>`）と C++ のテスト（`tests/combination.cpp`、パスカルの三角形・下降階乗との比較、別の素数の法）で翻訳と実装を確かめる。

## 元のソースからの変更

- 元のソースはない（新規）。
