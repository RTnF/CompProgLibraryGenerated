# formal_power_series（形式的冪級数の inv / log / exp）

`library/fps/formal_power_series.hpp` は、素数を法とする形式的冪級数の逆数、対数、指数を `x^n` を法として求める。ニュートン法と NTT の畳み込み（`convolution.hpp`）を使う。元のソース（`experiments/`）にはなく、ライブラリの拡充として追加した。

## 使い方

```cpp
using mint = cp::ModInt<998244353>;
std::vector<mint> f = ...;         // f[0] + f[1] x + f[2] x^2 + ...
auto a = cp::fps_inv(f, n);        // 1 / f  mod x^n（f[0] != 0）
auto b = cp::fps_log(f, n);        // log f  mod x^n（f[0] == 1）
auto c = cp::fps_exp(f, n);        // exp f  mod x^n（f[0] == 0）
```

結果は長さ `n` の列である。`f` の長さは `n` と違ってもよい。足りない係数は 0 とみなし、`n` 以上の係数は無視する。

- 前提: `mint = cp::ModInt<m>` で、`m` は `2^31` 未満の奇素数。`f` は空でなく、`n ≥ 1`。`n` を 2 冪に切り上げた値を `N` として、`m - 1` が `2N` で割り切れる。`m = 998244353` なら `n ≤ 2^22`。
- 計算量: 時間 O(n log n)、追加領域 O(n)。原始根の計算を除く（C++ ではコンパイル時に行う）。

## 実装

- `fps_inv`: `f g ≡ 1 (mod x^l)` から `g ← g (2 - f g)` で `mod x^{2l}` の逆数を得る。
- `fps_log`: `f' / f` を積分する。`1 / i` は `m = (m / i) i + m % i` から順に求める。
- `fps_exp`: `g ≡ exp f (mod x^l)` から `g ← g (1 + f - log g)` で `mod x^{2l}` の指数を得る。`log` は毎回計算する。

## 検証（新方式、`docs/translation.md`）

`verifier/lean_translate.py` がヘッダから `Proofs/Cpp/Gen/FormalPowerSeries.lean` を生成する（`convolution` などの生成モデルを import する）。

- `Proofs/Math/FpsMath.lean`（体 `F` 上の多項式）: `EqM n P Q` は「`x^n` を法として等しい」。
  - `IsInv n f R`: `f R ≡ 1 (mod x^n)`。
  - `IsLog n f R`: `R` の定数項は 0 で、`R' f ≡ f' (mod x^{n-1})`。
  - `IsExp n f R`: `R` の定数項は 1 で、`R' ≡ f' R (mod x^{n-1})`。
  - `log_unique`・`exp_unique`: `0 < k < n` で `(k : F) ≠ 0` なら、対数と指数は `x^n` を法としてただ 1 つに決まる。したがって微分の関係は `log` と `exp` の定義とみなせる。
  - `log_of_exp`: `log (exp f) ≡ f (mod x^n)`。
  - `inv_step`・`exp_step`: ニュートン法の 1 回で精度が 2 倍になる。
- `Proofs/Cpp/FormalPowerSeries.lean`（`mint = cp::ModInt<m>`、`m` は `2^31` 未満の素数、`n ≤ 2^k`、`2^{k+1} ∣ m - 1`）:
  - `fps_inv_spec`・`fps_log_spec`・`fps_exp_spec`: 結果は長さ `n` で、それぞれ `IsInv`・`IsLog`・`IsExp` を満たす。手数は `ci m k`・`cl m k`・`ce m k` 以下。`2^k < 2n` と選べば、固定した法 `m` について O(n log n)。`n` によらない `m` に比例する項は、畳み込みのたびに数える原始根の計算である。
  - `log_exp`: `fps_exp` の結果の対数は `f` に等しい。

差分テスト（`tests/diff/formal_power_series.py`）と C++ のテスト（`tests/formal_power_series.cpp`）で、翻訳と実装を確かめる。

- 差分テスト: `mint = cp::ModInt<998244353>`、係数 8 個以下の乱択の級数、`n ≤ 8`。
- C++ のテスト: O(n²) の漸化式と比べる（`n ≤ 70`、`n = 127`、`128`、`129`、`1000`、法 `998244353`、`469762049`、`17`）。`n = 2^17` で `exp(x)`、`1 / (1 - x)`。

## 元のソースからの変更

- 元のソースはない（新規）。
