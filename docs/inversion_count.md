# inversion_count（転倒数）

`library/array/inversion_count.hpp` を include して `cp::inversion_count(a)` を呼ぶ。元のソース（`experiments/`）にはなく、ライブラリの拡充として追加した。

## inversion_count

`i < j` かつ `a[j] < a[i]` となる組 `(i, j)` の数を `long long` で返す。要素型 `T` は `<` が狭義弱順序（C++ の `Compare` の要件。比較で同値な要素は転倒に数えない）であれば何でもよい（差分テストは `int`・`long long`・`unsigned long long`、C++ のテストは `std::string` も）。例: `{3, 1, 2}` → `2`、`{2, 2, 2}` → `0`。

`inversion_merge_runs(src, dst, lo, mid, hi)` は内部の部品で、整列済みの `src[lo, mid)` と `src[mid, hi)` を `dst[lo, hi)` にマージし、左右の間の転倒数を返す。

## 条件と計算量

- 前提: `|a| < 2^30`。`T` の `<` は狭義弱順序。
- 時間: `O(n log n)`（比較とコピーの回数）。追加領域 `O(n)`。

## 実装

ボトムアップのマージソート。幅 `w = 1, 2, 4, …` の段ごとに、隣り合う整列済みの区間 `[lo, lo + w)` と `[lo + w, lo + 2w)` をマージする。右側の要素を先に取るとき、左側に残る `mid - i` 個がそれより大きいので、その数を加える。再帰は使わない。

## 検証（新方式、`docs/translation.md`）

`verifier/lean_translate.py` がヘッダから `Proofs/Cpp/Gen/InversionCount.lean` を生成する。

- `Proofs/Math/InversionMath.lean`: 狭義弱順序 `StrictWeak`（非反射・推移・比較不能の推移）と、そこから従う `¬ b < a` の推移性・`a < b ∧ ¬ c < b → a < c`。列の転倒数 `inv`、2 つの列の間の転倒数 `cross`、`inv (L ++ R) = inv L + inv R + cross L R`、`cross` は各列の並べ替えで不変、整列済みの列の転倒数は 0。整列済みの 2 区間をその整列した並べ替えで置き換えると転倒数がちょうど `cross` だけ減る（`inv_replace`）。
- `Proofs/Cpp/InversionCount.lean`:
  - `merge_spec`: 戻り値は `cross (src[lo, mid)) (src[mid, hi))`、`dst[lo, hi)` は整列済みで `src[lo, hi)` の並べ替え、範囲外は変えない。手数は `1 + (hi - lo)`。不変条件 `MInv`（出力済みは整列済み・残りのどれよりも大きくない、取った右側の要素ごとに左側のそれより大きい要素を数えた和）。
  - `inversion_count_spec`: 結果は `inv a`。手数は `2 + 2n + (log2 n + 1)(4n + 3)` 以下。外側の不変条件は「幅 `w` の各区間は整列済み、`inv a = 累計 + inv cur`」、内側は「`[0, lo)` は幅 `2w` の区間ごとに整列済み、`inv a = 累計 + inv (tmp[0, lo) ++ cur[lo, n))`」。

差分テスト（`tests/diff/inversion_count.py`、極端な値と等しい値の多い乱択の列）と C++ のテスト（`tests/inversion_count.cpp`、`int` と `std::string` で素朴な数え上げと 3000 ケース比較、`n = 200000` の逆順）で翻訳と実装を確かめる。

## 元のソースからの変更

- 元のソースはない（新規）。
