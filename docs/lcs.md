# lcs（最長共通部分列、編集距離）

`library/array/lcs.hpp` は、2 つの列の最長共通部分列と編集距離を求める。元のソース（`experiments/`）にはなく、ライブラリの拡充として追加した。

## 使い方

```cpp
std::vector<T> r = cp::lcs(a, b);       // 最長共通部分列（列そのもの）
int d = cp::edit_distance(a, b);        // 編集距離
```

- `lcs(a, b)`: `a` と `b` の両方の部分列（連続でなくてよい）のうち最長のものを 1 つ返す。複数あるとき、どれを返すかは決めていない。長さだけが必要なら `.size()` を使う。
- `edit_distance(a, b)`: 1 要素の挿入、削除、置換を繰り返して `a` を `b` に変える最小の回数を返す。
- `T` は `==` で比較できればよい。文字列は `std::vector<char>(s.begin(), s.end())` として渡す。

`n = |a|`、`m = |b|` とする。

- 前提: `lcs` は `(n + 1)(m + 1) < 2^31`。`edit_distance` は `n, m < 2^31 - 1`。
- 計算量: 時間は両方 O(nm)。追加領域は `lcs` が O(nm)、`edit_distance` が O(m)。

## 実装

接尾辞 `a[i..]` と `b[j..]` についての動的計画法を後ろから計算する。`lcs` は表を使い、先頭から順に要素を選んで列を復元する。`edit_distance` は 1 行だけを保持する。

## 検証（新方式、`docs/translation.md`）

`verifier/lean_translate.py` がヘッダから `Proofs/Cpp/Gen/Lcs.lean` を生成する。

- `Proofs/Math/LcsMath.lean`:
  - `sublist_le`: どの共通部分列の長さも `lcsLen a b` 以下。
  - `Edits k a b`: ちょうど `k` 回の編集（任意の位置の挿入、削除、置換）で `a` が `b` になる。
  - `edits_ed`・`ed_le`: `ed a b` 回の編集で `a` を `b` にでき、それより少ない回数ではできない。編集の列を、列の対応付け（`Al`）に直して示す。
- `Proofs/Cpp/Lcs.lean`:
  - `lcs_spec`: 結果は `a` と `b` の部分列で、どの共通部分列よりも短くない（`IsLcs`）。手数は `2(n + 1)(m + 1) + 2(n + m) + 2` 以下。
  - `edit_distance_spec`: 結果は、`a` を `b` にする編集の最小の回数。手数は `(n + 2)(m + 1) + 1` 以下。

差分テスト（`tests/diff/lcs.py`）と C++ のテスト（`tests/lcs.cpp`）で、翻訳と実装を確かめる。C++ のテストでは、`lcs` を部分列の全列挙と、`edit_distance` を文字列の幅優先探索と比べる。

## 元のソースからの変更

- 元のソースはない（新規）。
