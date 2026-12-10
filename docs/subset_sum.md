# subset_sum（部分和の個数）

`library/fps/subset_sum.hpp` の `cp::subset_sum` は、和がちょうど `t` になる部分集合の個数を `t = 0, 1, ..., s` のすべてについて求める。形式的冪級数の指数（`formal_power_series.hpp`）を使う。元のソース（`experiments/`）にはなく、ライブラリの拡充として追加した。

## 使い方

```cpp
using mint = cp::ModInt<998244353>;
std::vector<int> w = {1, 2, 2, 5};
auto r = cp::subset_sum<mint>(w, 5);  // r[t]: 和が t の部分集合の個数 mod 998244353
```

`subset_sum<mint>(w, s)`: 戻り値は長さ `s + 1` の列。部分集合は添字で区別する（同じ重みでも別のものと数える）。空集合も数えるので `r[0] = 1` である。`s` より大きい重みがあってもよい。

- 前提: `w[i] ≥ 1`、`s ≥ 0`。`mint = cp::ModInt<m>` で、`m` は `2^31` 未満の奇素数。`s + 1` を 2 冪に切り上げた値を `N` として、`m - 1` が `2N` で割り切れる。`m = 998244353` なら `s < 2^22`。
- 計算量: 時間 O(|w| + s log s)、追加領域 O(s)。原始根の計算を除く（C++ ではコンパイル時に行う）。

## 実装

求めるものは `∏ (1 + x^{w_i})` の係数である。その対数の微分 `Σ_i (w_i x^{w_i - 1} - w_i x^{2 w_i - 1} + w_i x^{3 w_i - 1} - ...)` を、重みごとの個数を使って調和級数の手数で求め、積分してから `fps_exp` で元に戻す。

## 検証（新方式、`docs/translation.md`）

`verifier/lean_translate.py` がヘッダから `Proofs/Cpp/Gen/SubsetSum.lean` を生成する（`fps_exp` などの生成モデルを import する）。

- `Proofs/Math/SubsetSumMath.lean`: `count w N t` は、添字 `0, ..., N - 1` の部分集合で和が `t` のものの個数（定義）。`coeff_gen`（積の係数は `count`）、`gen_deriv`（対数の微分）、`exp_gen`（その微分をもつ級数の指数の係数は `count`。`FpsMath.exp_unique` を使う）。
- `Proofs/Cpp/SubsetSum.lean` の `subset_sum_spec`: 結果は長さ `s + 1` で、各 `t ≤ s` の値は `count` を `m` で割った余り。手数は `|w| + (K + 7)(s + 1) + ce m K` 以下（`s + 1 ≤ 2^K`。`ce` は `fps_exp` の手数の上界）。固定した法について O(|w| + s log s)。

差分テスト（`tests/diff/subset_sum.py`）と C++ のテスト（`tests/subset_sum.cpp`、O(|w| s) の動的計画法や二項係数との比較）で翻訳と実装を確かめる。

## 元のソースからの変更

- 元のソースはない（新規）。
