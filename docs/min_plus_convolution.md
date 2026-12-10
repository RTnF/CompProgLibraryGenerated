# min_plus_convolution（min-plus 畳み込み、片方が凸）

`library/array/min_plus_convolution.hpp` の `cp::min_plus_convolution` は、凸な列 `a` と任意の列 `b` について `c[k] = min(a[i] + b[j])`（`i + j = k`）をすべての `k` で求める。元のソース（`experiments/`）にはなく、ライブラリの拡充として追加した。

## 使い方

`min_plus_convolution(a, b)`: 長さ `a.size() + b.size() - 1` の列 `c` を返す。

前提: `a` と `b` は空でない。`a` は凸、つまり `a[i + 1] - a[i] <= a[i + 2] - a[i + 1]`。長さの和は `2^30` 以下。`a[i] + b[j]` が `T` に収まる。計算量（`n = a.size()`、`m = b.size()`）: 時間 `O((n + m) log(n + m))`、追加領域 `O(n + m)`。

凹な列の max-plus 畳み込みは、両方の列の符号を反転して求められる。

## 実装

行 `k`、列 `j` の値が `a[k - j] + b[j]` の行列を考える。各行で値が最小になる列 `arg[k]` は、`k` について単調に選べる（monotone minima）。`step` を2のべきで半分にしながら、`k + 1` が `step` の奇数倍である行を、すでに求めた行 `k - step` と `k + step` の列の間だけ調べて求める（`fill_rows`、`best_column`）。1段で調べる列の数は合わせて `O(n + m)`。

## 検証（新方式、`docs/translation.md`）

`verifier/lean_translate.py` がヘッダから `Proofs/Cpp/Gen/MinPlusConvolution.lean` を生成する。`Proofs/Math/MinPlusMath.lean` と `Proofs/Cpp/MinPlusConvolution.lean` で、`T` を整数として次を証明する。

- `min_plus_convolution_spec`: 結果は `IsConv` を満たす。`c[k]` は `i + j = k` であるある `a[i] + b[j]` に等しく、そのようなすべての `a[i] + b[j]` 以下である。手数は、`W = n + m` として `10 + 4W + (⌊log2 W⌋ + 1) · 4W` 以下。

証明の要点:

- `Proofs.Math.MinPlus.monge`: `a` が凸なので、行列は Monge である。
- `opt_up`、`opt_down`: 上の行の最小の列より前の列と、下の行の最小の列より後の列は、調べなくてよい。
- `fill_next`: 求めた列は単調なので、1段で調べる列の数の和は `n + m` に比例する量で抑えられる。

差分テスト（`tests/diff/min_plus_convolution.py`）と C++ のテスト（`tests/min_plus_convolution.cpp`、定義どおりの計算との比較）で翻訳と実装を確かめる。

## 元のソースからの変更

- 元のソースはない（新規）。
