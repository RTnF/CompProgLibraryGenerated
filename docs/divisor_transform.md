# divisor_transform（約数・倍数のゼータ変換、gcd/lcm 畳み込み）

`library/number_theory/divisor_transform.hpp` は、数列 `a[1], ..., a[n]` の約数・倍数についての和とその逆変換、gcd・lcm による畳み込みを求める。元のソース（`experiments/`）にはなく、ライブラリの拡充として追加した。

## 使い方

引数も戻り値も、添字をそのまま使う長さ `n + 1` の `std::vector<T>` である。

| 関数 | 結果の `[m]`（`1 ≤ m ≤ n`） |
|---|---|
| `divisor_zeta(a)` | `m` の約数 `d` についての `a[d]` の和 |
| `divisor_mobius(a)` | `divisor_zeta` の逆変換 |
| `multiple_zeta(a)` | `m` の倍数 `k ≤ n` についての `a[k]` の和 |
| `multiple_mobius(a)` | `multiple_zeta` の逆変換 |
| `gcd_convolution(a, b)` | `gcd(i, j) = m` となる `1 ≤ i, j ≤ n` についての `a[i] * b[j]` の和 |
| `lcm_convolution(a, b)` | `lcm(i, j) = m` となる `1 ≤ i, j ≤ n` についての `a[i] * b[j]` の和 |

添字 0 は使わない。変換は `a[0]` をそのまま残し、畳み込みは `[0]` に `a[0] * b[0]` を入れる。`lcm(i, j) > n` の組は捨てる。

前提: `a` は空でなく、`n < 2^31 - 2`、`|a| = |b|`。`T` は加減乗算のできる可換環（`long long`、`cp::ModInt<p>` など。変換に乗算は不要）。`T` が整数型のときは、途中の値が型に収まること。計算量: 時間 O(n log log n)、追加領域 O(n)。

## 実装

`Sieve` で `n` 以下の素数を列挙し、素数 `p` ごとに `b[kp]` と `b[k]`（`1 ≤ k ≤ n / p`）の間で足し引きする。順番は、足した結果を続けて使うゼータ変換と、元の値を使うメビウス変換で逆になる。畳み込みは、ゼータ変換して各点で掛け、メビウス変換で戻す。

## 検証（新方式、`docs/translation.md`）

`verifier/lean_translate.py` がヘッダから `Proofs/Cpp/Gen/DivisorTransform.lean` を生成する。`Proofs/Math/DivisorMath.lean` と `Proofs/Cpp/DivisorTransform.lean` で、値を可換環 `R` に写す `z : T → R` のもとで次を証明する（`Rep`。`Int` と `ModInt` の具体例は `Proofs/Cpp/BitwiseConvolution.lean` の `rep_int` と `rep_modint`）。

- `divisor_zeta_spec`・`multiple_zeta_spec`: 結果は表の和（`dz`・`mz`）である。
- `divisor_mobius_spec`・`multiple_mobius_spec`: 結果をゼータ変換すると `a` に戻る。ゼータ変換は単射なので（`divisor_unique`・`multiple_unique`）、ゼータ変換の結果をメビウス変換しても元に戻る。
- `gcd_convolution_spec`・`lcm_convolution_spec`: 結果は表の和（`pairSum`）である。
- 手数: 変換は `tb n = 7n + 7 + 2n(3 + 2 log2(log2 n))` 以下、畳み込みは `3 tb n + n + 2` 以下。

証明の要点:

- 素数の集合 `S` について、商 `y / x` が `S` の素数だけの積になる組（`Rel S x y`）での和を考える。素数を 1 つ加えると、和は 1 回のパスの分だけ変わる（`zd_step`・`zm_step`・`zd_mob`・`zm_mob`）。すべての素数を加えると、約数・倍数すべての和になる。
- 計算量: `n` 以下の素数 `p` についての `n / p` の和は `n (3 + 2 log2(log2 n))` 以下である（`prime_sum_le`）。`(m, 2m]` の素数の積は中央二項係数を割り切るので `4^m` 以下で、`(2^k, 2^(k+1)]` の素数の `n / p` の和は `2n / k` 以下になる。

差分テスト（`tests/diff/divisor_transform.py`）と C++ のテスト（`tests/divisor_transform.cpp`）で、翻訳と実装を確かめる。C++ のテストでは、`n ≤ 64` で定義どおりの計算と比べ、`n = 10^6` の約数の個数とメビウス関数も調べる。

## 元のソースからの変更

- 元のソースはない（新規）。
