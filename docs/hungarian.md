# hungarian（割当問題、ハンガリアン法）

`library/graph/hungarian.hpp` は、`n` 行 `m` 列のコスト行列（`n ≤ m`）について、各行に異なる列を割り当てる最小のコストと、その割当を求める。元のソース（`experiments/`）にはなく、ライブラリの拡充として追加した。

## 使い方

```cpp
auto [cost, to] = cp::hungarian(a);   // a: std::vector<std::vector<T>>
// 行 i を列 to[i] に割り当てる。cost は a[i][to[i]] の和
```

- コストは負でもよい。和を最大にしたいときは、符号を反転して渡す。
- 最小の割当が複数あるとき、どれを返すかは決めていない。
- `n > m` のときは転置して渡す。

## 前提

- `T` は符号付き整数型。`a` の行の長さはすべて等しい。`n ≤ m < 2^31`（`assert` でも確かめる）。
- `C = max|a[i][j]|` として、`8C` と `nC` が `T` に収まる（途中の値の範囲）。

計算量は時間 O(n²m)、追加領域 O(n + m)。

## 実装

行を 1 つずつ追加する。ポテンシャル `u[i] + v[j] ≤ a[i][j]`（割り当てた組では等号）を保ち、追加する行から空いている列への最短路を、差 `a[i][j] - u[i] - v[j]` を辺の長さとする Dijkstra 法（O(nm)）で求める。経路に沿って割当をずらし、ポテンシャルを更新する。

## 検証（新方式、`docs/translation.md`）

`verifier/lean_translate.py` がヘッダから `Proofs/Cpp/Gen/Hungarian.lean` を生成する。

- `Proofs/Math/HungarianMath.lean`:
  - `Pot`: `i` 行までの割当とポテンシャルの条件。`Dij`: 最短路の探索の途中の条件。`Aug`: 割当をずらす途中の条件。
  - `opt_done`: `n` 行の `Pot` から、割当が最小であること（`Opt`）を双対（ポテンシャルの和）で示す。
- `Proofs/Cpp/Hungarian.lean` の `hungarian_spec`: `to` の長さは `n` で、`to[i]` は互いに異なる `m` 未満の列。`cost` は `a[i][to[i]]` の和で、どの割当のコスト以下でもある。手数は `1 + 2n + 3m + n(3 + 6m + n(2 + 2m))` 以下。`T` は `Int` として示す。

差分テスト（`tests/diff/hungarian.py`）と C++ のテスト（`tests/hungarian.cpp`）で、翻訳と実装を確かめる。C++ のテストでは、割当の全列挙と比べる。`int` で前提の上限の値も使う。

## 元のソースからの変更

- 元のソースはない（新規）。
