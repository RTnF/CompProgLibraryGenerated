# Suffix array

`library/string/suffix_array.hpp` を include します。
長さ `n` の列 `s` の全接尾辞の開始位置を辞書順に並べた長さ `n` の配列を返します。
一方の接尾辞が他方の接頭辞なら短いほうが先です。例えば `"banana"` の結果は
`{5, 3, 1, 0, 4, 2}` です。空入力では空の配列を返します。

| 呼び出し | 入力 | 時間 | 追加領域 |
| --- | --- | --- | --- |
| `cp::suffix_array(s)` | `std::string` | `O(n)` | `O(n)` |
| `cp::suffix_array<T>(s)` | `std::vector<T>` | `O(n log n)` | `O(n)` |
| `cp::suffix_array(s, upper)` | `std::vector<int>`、各要素は `[0, upper]` | `O(n + upper)` | `O(n + upper)` |

`0 ≤ n ≤ 100000000`、有界整数列では `0 ≤ upper ≤ 100000000` が前提です。
整数列の `T` は `int`、`unsigned int`、`long long`、`unsigned long long` を使用できます。
文字列は NUL を含むバイト列として扱い、符号なしのバイト順を使います。
入力と途中の添字・長さは C++ の型の範囲に収まることを前提とします。

SA-IS の初回誘導では文字と L/S 型を使って LMS 部分列を並べ、隣接する異なる部分列に異なる整数名を割り当てます。
名前列の接尾辞を再帰で並べ、得られた LMS 接尾辞順から L 型と S 型を順に誘導します。
各段の隣接比較で各 LMS 部分列が左辺に現れるのは高々一度で、その長さの合計は入力長に比例します。
再帰する列は元の半分以下で、再帰先の有効な文字の種類数もその列の長さ以下です。
文字列は256通りのバイト値を直接使い、一般の整数列は `std::sort`、`std::unique`、`std::lower_bound` によって座標圧縮します。
有界整数列は入力値の順序を保ったまま番兵を足します。
[Nong・Zhang・Chan, Linear Suffix Array Construction by Almost Pure Induced-Sorting](https://scholars.hkbu.edu.hk/en/publications/linear-suffix-array-construction-by-almost-pure-induced-sorting/)

`Proofs/Cpp/SuffixArray.lean` は、生成モデルの各入口が停止し、全開始位置を含む辞書順の順列を返すことと手数上界を証明します。
`Proofs/Cpp/SuffixArray/Sort.lean` と `RecursionBudget.lean` は、
生成された再帰を縮約列の長さとアルファベットの上界に結びつけ、各段の作業領域の和を抑えます。
領域は配列要素とスカラー変数で数えます。標準ライブラリの意味と計算量の扱いは [翻訳規則](translation.md) に従います。
