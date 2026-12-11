# chromatic_number（彩色数）

`library/graph/chromatic_number.hpp` の `cp::chromatic_number` は、隣り合う頂点が違う色になるように無向グラフの頂点を塗る最小の色数を求める。元のソース（`experiments/`）にはなく、ライブラリの拡充として追加した。

## 使い方

`chromatic_number(n, from, to)`: 頂点は `0, ..., n - 1`、辺 `e` は `from[e]` と `to[e]` を結ぶ。彩色数を返す。多重辺があってもよい。`n = 0` のときは 0、辺がなければ（`n >= 1` のとき）1 を返す。

前提: `0 <= n < 30`、`0 <= from[e], to[e] < n`、`from[e] != to[e]`（自己ループがあると塗れない）。計算量（`m` は辺の数）: 時間 `O(2^n n log n + m)`、追加領域 `O(2^n log n)`。

## 実装

頂点集合を整数のビットで表す。

1. 1色で塗れる集合（独立集合）の表を、番号が最大の頂点について順に求める（`independent_sets`）。
2. `a` 色で塗れる集合と `b` 色で塗れる集合の和集合が、`a + b` 色で塗れる集合である。和集合の表は OR 畳み込み（`cp::or_convolution`、包除原理）の値が 0 かどうかで求める（`union_sets`）。値は組の個数なので `2^58` 以下であり、余りをとる必要はない。
3. `2^i` 色の表を全体が塗れるまで倍々に作る。そのあと、全体が塗れない最大の色数を `2^i` の大きい順に足して求める。答えはその次の数である。

塗り方の個数を素数で割った余りで数える `O(2^n n)` の方法は、余りがたまたま 0 になると誤るので使わない。

## 検証（新方式、`docs/translation.md`）

`verifier/lean_translate.py` がヘッダから `Proofs/Cpp/Gen/ChromaticNumber.lean` を生成する。`Proofs/Math/ChromaticMath.lean` と `Proofs/Cpp/ChromaticNumber.lean` で次を証明する。

- `chromatic_number_spec`: 結果 `k` について、`k` 色で塗れる（`Colorable`）。`k` より少ない色では塗れない。手数は `m + 24(n + 2) 2^n (⌊log2 n⌋ + 2)` 以下。

証明の要点:

- `colr_add`: `S` が `a + b` 色で塗れることと、`S` が `a` 色で塗れる集合と `b` 色で塗れる集合の和であることの同値。
- `ind_step`: 番号が最大の頂点 `v` を加えた集合が独立であることと、残りが独立で `v` と隣り合わないことの同値。
- `conv_pos`: 0 と 1 の表の OR 畳み込みの値が 0 でないことと、和がその集合になる組があることの同値。

差分テスト（`tests/diff/chromatic_number.py`）と C++ のテスト（`tests/chromatic_number.cpp`、塗り方の全探索との比較）で翻訳と実装を確かめる。

## 元のソースからの変更

- 元のソースはない（新規）。
