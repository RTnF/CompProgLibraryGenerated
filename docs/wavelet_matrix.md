# wavelet_matrix（ウェーブレット行列）

`library/array/wavelet_matrix.hpp` を include して `cp::WaveletMatrix<B> w(a)` を作る。元のソース（`experiments/`）にはなく、ライブラリの拡充として追加した。

## WaveletMatrix

静的な列 `a`（`0 ≤ a[i] < 2^B`）に対する区間の問い合わせ。

- `WaveletMatrix<B>(a)`: 構築する。`a` は `std::vector<long long>`。
- `count_less(l, r, x)`: `i ∈ [l, r)` で `a[i] < x` となる個数。`x` は任意の整数。
- `count(l, r, x)`: `i ∈ [l, r)` で `a[i] = x` となる個数。`x` は任意の整数。
- `kth_smallest(l, r, k)`: `a[l, r)` を昇順に並べたときの `k` 番目（0 始まり）の値。

例: `a = {3, 1, 4, 1, 5}` なら `count_less(0, 5, 4) = 3`、`count(1, 4, 1) = 2`、`kth_smallest(0, 5, 2) = 3`。

## 条件と計算量

- 前提: `1 ≤ B ≤ 62`、`0 ≤ a[i] < 2^B`、`n = |a| < 2^31`。問い合わせでは `0 ≤ l ≤ r ≤ n`。`kth_smallest` では `0 ≤ k < r - l`。
- 時間: 構築 `O(n B)`、各問い合わせ `O(B)`。領域 `O(n B)`。

## 実装

段 `d = B-1, …, 0` の順に、上の段で並べ替えた列 `cur` について次を記録する。

- `zc[d][i]`: `cur` の先頭 `i` 個のうち、ビット `d` が 0 の個数。
- `nz[d] = zc[d][n]`。

次の段の列は、ビット `d` が 0 の要素を前に、1 の要素を後ろに、それぞれ順序を保って並べたもの（安定な分割）。区間 `[l, r)` は、0 側では `[zc[d][l], zc[d][r])`、1 側では `[nz[d] + l - zc[d][l], nz[d] + r - zc[d][r])` に移る。

- `count_less`: `x` のビットを上から見て、ビットが 1 の段では 0 側の個数を足して 1 側へ進み、0 の段では 0 側へ進む。`x ≤ 0` と `x ≥ 2^B` は先に返す。
- `count`: `count_less(x + 1) - count_less(x)`。`x` が範囲外なら 0。
- `kth_smallest`: 0 側の個数が `k` より大きければ 0 側へ、そうでなければ `k` から引いてビット `d` を答えに立て、1 側へ進む。

## 検証（新方式、`docs/translation.md`）

`verifier/lean_translate.py` がヘッダから `Proofs/Cpp/Gen/WaveletMatrix.lean` を生成する。

- `Proofs/Math/WaveletMath.lean`:
  - `lv B a k`: `k` 段の安定な分割を施した列。`a` の並べ替えになる（`lv_perm`）。
  - `rank q S i`: 先頭 `i` 個のうち `q` を満たす個数。
  - `level_step`: ある段で区間が上位ビット `P` の要素を順に並べたものなら、0 側・1 側へ移った区間は上位ビット `2P`・`2P + 1` の要素を並べたものになる。
- `Proofs/Cpp/WaveletMatrix.lean`:
  - `WInv`: 構築結果が `zc[d][i] = rank (ビット d が 0) (lv B a (B-1-d)) i`、`nz[d]` = その全体の個数を満たすこと。
  - `init_spec`: 構築は `WInv` を満たし、手数は `2 + 3n + B(4n + 4)`。0 を数えるループ（`z1_step`）と安定な分割のループ（`z2_zero`、`z2_one`、`z2_done`）を段ごとに示す。
  - `count_less_spec`: 結果は `a[l, r)` で `x` 未満の個数。手数は `1 + B` 以下。
  - `count_spec`: 結果は `a[l, r)` で `x` に等しい個数。手数は `3 + 2B` 以下。
  - `kth_smallest_spec`: 結果 `v` は `a[l, r)` の `v` 未満の個数 `≤ k <` `v` 以下の個数を満たす（`k` 番目の値）。手数は `1 + B`。

差分テスト（`tests/diff/wavelet_matrix.py`、`B = 1, 3, 30, 62`）と C++ のテスト（`tests/wavelet_matrix.cpp`）で、翻訳と実装を確かめる。

- 差分テスト: 長さ 12 以下の乱択の列で、範囲外の `x` を含む各問い合わせ。モデルの行の書き込みは行の長さに比例するので小さい列に限る。
- C++ のテスト: 長さ 60 未満の乱択の列で素朴な計算と比べる（`B = 1, 3, 30, 62`）。長さ `2 · 10^5` の構築と、空の列。

## 元のソースからの変更

- 元のソースはない（新規）。
