# interval_set（整数の区間集合）

`library/interval/interval_set.hpp` の `cp::IntervalSet<T>` は、整数の集合を、互いに離れた半開区間の列で持つ。区間単位の追加と削除ができる。元のソース（`experiments/`）にはなく、ライブラリの拡充として追加した。

## 使い方

```cpp
cp::IntervalSet s;         // T の既定は long long
s.insert(l, r);            // l, l+1, ..., r-1 を加える
s.erase(l, r);             // l, l+1, ..., r-1 を除く
s.contains(x);             // x を含むか
auto [a, b] = s.covering(x);   // x を含む区間 [a, b)。x が集合にないときは {x, x}
T y = s.mex(x);            // x 以上で、集合にない最小の整数
T c = s.size();            // 整数の個数（区間の個数ではない）
```

`n` を区間の個数とする。

| 操作 | 時間 |
|---|---|
| `insert`、`erase` | ならし O(log n) |
| `contains`、`covering`、`mex` | O(log n) |
| `size` | O(1) |

## 前提

- `T` は符号付き整数型。引数、区間の端、`size()` が `T` に収まる。
- `l ≥ r` の `insert` と `erase` は空の区間を表し、何も変えない。
- 隣り合う区間は 1 つにまとめる（`insert(0, 2)` と `insert(2, 5)` の後の区間は `[0, 5)`）。

## 実装

左端から右端への `std::map` を持つ。`insert` は重なるか接する区間をすべて取り除き、まとめた区間を 1 つ入れる。`erase` は重なる区間をすべて取り除き、残る左右の端を戻す。1 回の操作で増える区間は 1 個以下なので、取り除く区間の個数はならし O(1) になる。

## 検証（新方式、`docs/translation.md`）

`verifier/lean_translate.py` がヘッダから `Proofs/Cpp/Gen/IntervalSet.lean` を生成する。`std::map` は、キーの昇順の組の列に翻訳する（`Proofs/Cpp/Lib/OrderedMap.lean`）。証明は `T` を `Int` とする（`Proofs/Cpp/IntervalSet.lean`）。

`Mem m x` は「整数 `x` がどれかの区間に入る」を表す。`Valid st` は「区間はどれも空でなく、左から順に並び、重なりも接しもせず、`total` は整数の個数に等しい」を表す。

- `insert_spec`・`erase_spec`: `Valid` を保ち、集合は `[l, r)` との和・差になる。手数を `c`、区間の個数を `n` から `n'` として、`c + 2n'` は `2n + 8 + 3(1 + log2(n + 2))` 以下（ならし O(log n)）。
- `covering_spec`: `x` が集合にあれば、`x` を含む極大な区間。なければ `(x, x)`。
- `contains_spec`・`mex_spec`・`size_spec`: 上の表のとおり。

差分テスト（`tests/diff/interval_set.py`）と C++ のテスト（`tests/interval_set.cpp`）で、翻訳と実装を確かめる。C++ のテストでは、整数を 1 個ずつ入れた `std::set` と比べる。

## 元のソースからの変更

- 元のソースはない（新規）。
