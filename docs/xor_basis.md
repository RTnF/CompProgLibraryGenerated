# xor_basis（xor 基底）

`library/number/xor_basis.hpp` のクラス `cp::XorBasis<B>` は、`B` ビット整数を GF(2) 上のベクトルとみなし、挿入した値の xor で作れる値全体（張る空間）を管理する。元のソース（`experiments/`）にはなく、ライブラリの拡充として追加した。

## XorBasis

- `XorBasis<B = 64>()`: 何も挿入していない状態（張る空間は `{0}`）。
- `insert(x)`: `x` を加える。`x` がそれまでの空間に入っていなければ `true`（階数が 1 増える）、入っていれば `false`（状態は変わらない）。
- `contains(x)`: `x` が空間に入るか。
- `max_xor(x)`: 空間の元 `v`（`0` を含む）についての `x xor v` の最大値。
- `rank()`: 空間の次元。

条件と計算量:

- 値は `unsigned long long`。前提: `0 ≤ x < 2^B`、`0 ≤ B ≤ 64`（`contains` は任意の `x` でよい）。
- 計算量: 各操作 `O(B)`。

## 実装

`b_[i]` は最上位ビットが `i` の基底ベクトル、または `0`（階段形）。`insert` は上位ビットから、立っているビット `i` で `b_[i]` があれば xor で消し、なければそこに置く。`contains` は同じ消去の結果が `0` かを見る。`max_xor` は上位ビットから、立っていないビット `i` を `b_[i]` との xor で立てる。

## 検証（新方式、`docs/translation.md`）

`verifier/lean_translate.py` がヘッダから `Proofs/Cpp/Gen/XorBasis.lean` を生成する。`Proofs/Cpp/XorBasis.lean` で次を証明する。

- 張る空間 `InSpan G v`（`0` と、生成元との xor で閉じた集合）。階段形 `Echelon`。
- 消去 `redFrom`（各ビットの段 `step` の合成）は xor について線形で、基底ベクトルを `0` に送る。よって `redFrom x = 0 ⇔ x が空間に入る`（`red_zero_iff`）。最上位ビットが `j` の空間の元があれば `b_[j] ≠ 0`（`echelon_top`）。
- 状態の不変条件 `BInv B L st`: 階段形で、基底の張る空間が挿入した値の列 `L` の張る空間に等しく、`rank_` は非零の基底の数。
- `insert_spec`: 戻り値は `x` が `L` の空間に入らないとき `true`。`BInv (L ++ [x])`。手数 `1 + B` 以下。
- `contains_spec`: `x` が空間に入るとき `true`。`max_xor_spec`: 戻り値は `x xor w`（`w` は空間の元）で、空間のすべての `v` について `x xor v` 以下（上位から貪欲に決めた不変条件 `MX`）。
- `rank_spec`・`rank_dim`: 階数は非零の基底の数で、それらは最上位ビットが相異なり（独立）、`L` と同じ空間を張る。`init_spec`: 空の列で `BInv`。

差分テスト（`tests/diff/xor_basis.py`、`B = 8, 64`）と C++ のテスト（`tests/xor_basis.cpp`、空間の総当たりとの比較）で翻訳と実装を確かめる。

## 元のソースからの変更

- 元のソースはない（新規）。
