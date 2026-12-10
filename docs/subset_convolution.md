# subset_convolution（部分集合畳み込み）

`library/fps/subset_convolution.hpp` の `cp::subset_convolution` は、交わらない 2 つの集合の和についての畳み込みを求める。元のソース（`experiments/`）にはなく、ライブラリの拡充として追加した。

## 使い方

`subset_convolution(a, b)`: 長さ `n = 2^k` の `std::vector<T>` を、`k` 要素の集合の部分集合（ビット列）で添字付ける。戻り値は同じ長さで、

`c[S] = Σ_{U ⊆ S} a[U] * b[S \ U]`

である。

前提: `n = 2^k`、`k < 30`、`|a| = |b|`。`T` は加減乗算のできる可換環（`long long`、`cp::ModInt<p>` など）。`T` が整数型のときは、途中の値が型に収まること。計算量: 時間 `O(k^2 2^k)`、追加領域 `O(k 2^k)`。

補助関数 `subset_sizes(n)` は各部分集合の要素数、`ranked_zeta(a, size, k)` は要素数ごとに分けた `a` のゼータ変換を返す。

## 実装

`a` と `b` を要素数 `0, ..., k` ごとに分けて、それぞれをゼータ変換する（`bitwise_convolution` の `subset_zeta`）。各 `d` について、要素数 `e` の部分と `d - e` の部分の各点の積を足し、メビウス変換して、要素数が `d` の添字だけを取り出す。

## 検証（新方式、`docs/translation.md`）

`verifier/lean_translate.py` がヘッダから `Proofs/Cpp/Gen/SubsetConvolution.lean` を生成する。`Proofs/Math/SubsetConvolutionMath.lean` と `Proofs/Cpp/SubsetConvolution.lean` で、値を可換環 `R` に写す `z : T → R` のもとで次を証明する（`Rep`。`Int` と `ModInt` の具体例は `bitwise_convolution` のものを使う）。

- `subset_convolution_spec`: 結果は定義の和（`disj`）で、手数は `4 (k + 3)^2 (2^k + 1)` 以下である。
- `subset_sizes_spec`・`ranked_zeta_spec`: 補助関数の結果と手数。

証明の要点: `U ∪ W = S` のとき、`|U| + |W| = |S|` は `U` と `W` が交わらないことと同値である（`split_iff`）。したがって、要素数の和が `|S|` になる組だけを OR 畳み込みから取り出せばよい（`ranked_inv`）。

差分テスト（`tests/diff/subset_convolution.py`）と C++ のテスト（`tests/subset_convolution.cpp`、定義どおりの `O(3^k)` の計算との比較）で翻訳と実装を確かめる。

## 元のソースからの変更

- 元のソースはない（新規）。
