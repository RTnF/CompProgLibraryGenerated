# Disjoint Sparse Table

`library/segment_tree/disjoint_sparse_table.hpp` の `cp::DisjointSparseTable<M>` は、静的な列に対する半開区間 `[l, r)` の積を求める。任意のモノイド型 `M` を使用できる。`M::e()` が単位元を返し、ADL で見つかる `op(a, b)` が結合的な二項演算であること。演算と値のコピーが定数時間なら、構築は `O(n log(n+1))`、問い合わせは `O(1)`。構築後の格納領域は `O(n log(n+1))` で、問い合わせの追加領域は `O(1)`。

- `DisjointSparseTable(const std::vector<M>& v)` は入力をコピーし、各レベルの表を構築する。
- `product(int l, int r) const` は左から右の順序で積を返す。空区間は単位元、1要素の区間はその要素を返す。
- 入力は `0 ≤ l ≤ r ≤ n ≤ 2^31 - 1` を満たし、入力と途中の値が型の範囲に収まること。モノイドの演算は純粋とする。

`l` と `r-1` の最上位の相違ビットが、両端を分けるレベルを決める。そのレベルの左半分に保存した接尾積と、右半分に保存した接頭積を1回だけ結合する。[AtCoder Algorithm Lectures](https://info.atcoder.jp/entry/algorithm_lectures/disjoint_sparse_table)

## 左端の argmin

`cp::LeftmostArgMin<T>(value, index)` を各要素に用いる。`product(l, r).index` は、最小値をとる要素のうち最も左の添字を返す。`value` から最小値も取得できる。添字には元の0始まりの位置を入れる。既定構築と `e()` は添字が `-1` の単位元を作る。空区間ではこの単位元を返す。`T` は既定構築可能で、比較 `<` が全順序と整合すること。

```cpp
using Entry = cp::LeftmostArgMin<int>;
const std::vector<Entry> input{{5, 0}, {2, 1}, {2, 2}, {4, 3}};
const cp::DisjointSparseTable<Entry> table(input);
int index = table.product(0, 4).index; // 1
```

## 検証

`Proofs/Cpp/DisjointSparseTable.lean` が生成モデルについて、構築後の全行の内容、区間積、停止と手数、左端の argmin を証明する。レベル数は `bit_width(n - 1)`（`n ≤ 1` では0）で、各行は `n` 個の要素を持つ。各行は元の値のコピーと2回の線形走査で構築する。C++ のテストは非可換な行列積、和、同値の最小値、端点と空配列を検査し、差分テストはモノイド3種を生成 Lean と照合する。
