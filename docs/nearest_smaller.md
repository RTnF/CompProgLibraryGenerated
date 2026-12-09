# nearest_smaller（最も近い小さい要素、ヒストグラムの最大長方形）

`library/array/nearest_smaller.hpp` は、各要素から見て左右で最も近い「より小さい要素」の位置と、それを使うヒストグラムの最大長方形である。元のソース（`experiments/`）にはなく、ライブラリの拡充として追加した。

## nearest_smaller_left / nearest_smaller_right

`cp::nearest_smaller_left(const std::vector<T> &a)` と `cp::nearest_smaller_right(a)` は、長さ `n = |a|` の `std::vector<int>` を返す。

- `nearest_smaller_left(a)[i]`: `j < i` かつ `a[j] < a[i]` である最大の `j`。なければ `-1`。
- `nearest_smaller_right(a)[i]`: `j > i` かつ `a[j] < a[i]` である最小の `j`。なければ `n`。
- `T` は狭義弱順序 `<` を持てばよい。等しい（同値な）要素は「より小さい」に含めない。

例: `a = {3, 1, 2, 1}` なら、左は `{-1, -1, 1, -1}`、右は `{1, 4, 3, 4}`。

前提: `n < 2^30`（`n = 0` でもよい）。計算量: 時間 O(n)、追加領域 O(n)。

## largest_rectangle

`cp::largest_rectangle(const std::vector<long long> &h)` は、幅 1、高さ `h[i]` の棒を並べたヒストグラムに含まれる長方形の最大面積 `max (hi - lo) · min h[lo, hi)` を返す。`h` が空なら `0`。

例: `h = {2, 1, 5, 6, 2, 3}` なら `10`。

前提: `n < 2^30`、`h[i] ≥ 0`、棒 `i` を含み高さが `h[i]` の長方形の面積が `long long` に収まること。計算量: 時間 O(n)、追加領域 O(n)。

## 実装

添字の単調スタック `st[0, t)`（値は狭義単調増加）を持つ。`i` を処理するとき、値が `a[i]` より小さくない要素を末尾から取り除く。残った末尾が答えで、そのあと `i` を積む。右側は `i` を大きいほうから処理する。

`largest_rectangle` は、各 `i` で高さを `h[i]` としたときに広げられる最大の幅 `right[i] - left[i] - 1` を使う。

## 検証（新方式、`docs/translation.md`）

`verifier/lean_translate.py` がヘッダから `Proofs/Cpp/Gen/NearestSmaller.lean` を生成する。`Proofs/Cpp/NearestSmaller.lean` で次を証明する。

- スタックの性質（左右共通）: 処理順の `m` 番目の添字を `p m` として、左右を同じ補題で扱う。
  - `Chain`: スタックの各要素について、1 つ下の要素がその「最も近い小さい要素」である。
  - `Cand`: スタックの先頭と `m` の間の要素は、`m` の要素より小さくない。
  - `inn_pop`・`inn_done`: 取り除く操作と積む操作で、これらの性質が保たれる。
- `nearest_smaller_left_spec`・`nearest_smaller_right_spec`: 結果は上の定義どおり（`IsLeft`、`IsRight`）。手数は `1 + 6n` 以下（ポテンシャルはスタックの大きさ）。
- `largest_rectangle_spec`: 結果は、ヒストグラムに含まれる長方形（`Fits`）の面積の最大値（`IsLargest`）。手数は `3 + 13n` 以下。

差分テスト（`tests/diff/nearest_smaller.py`、`T = int, long long`）と C++ のテスト（`tests/nearest_smaller.cpp`）で、翻訳と実装を確かめる。

- 差分テスト: 長さ 25 以下の乱択の列。等しい値と型の端の値を含む。
- C++ のテスト: 長さ 30 未満の乱択の列で素朴な計算と比べる。比較が第 1 成分だけの組（全順序でない狭義弱順序）も試す。長さ `2^20` のヒストグラム。

## 元のソースからの変更

- 元のソースはない（新規）。
