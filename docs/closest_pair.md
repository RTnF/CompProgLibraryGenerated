# closest_pair（最近点対）

`library/geometry/closest_pair.hpp` の `cp::closest_pair` は、平面上の整数座標の点のうち、距離が最小の2点を分割統治で求める。元のソース（`experiments/`）にはなく、ライブラリの拡充として追加した。

## 使い方

`closest_pair(x, y)`: 点 `i` の座標は `(x[i], y[i])`。距離の2乗の最小値 `d` と、それを与える2点の番号 `i < j` を `std::pair<T, std::pair<int, int>>` の `{d, {i, j}}` で返す。同じ座標の点があってもよい（そのとき `d` は 0）。

前提: `x.size() = y.size() = n`、`2 <= n < 2^30`。どの2点の距離の2乗も `T` に収まる。`T` は符号付き整数型。計算量: 時間 `O(n log n)`、追加領域 `O(n)`。

## 実装

点を x 座標の順に並べ、`w = 1, 2, 4, ...` について、連続する `2w` 個ずつの組の左半分と右半分の間の点の対を調べる（`compare_halves`）。このとき、各半分の中の対はすでに調べてある。

1回の `compare_halves` では、すべての点を y 座標の順に見る。その点の組の中央の線までの距離がいまの最小値より小さければ、同じ組で先に見た、線に近い点のうち最後の8個と比べる（`compare_last`）。全部の段で y 座標の順を共有するので、組ごとの併合は要らない。

## 検証（新方式、`docs/translation.md`）

`verifier/lean_translate.py` がヘッダから `Proofs/Cpp/Gen/ClosestPair.lean` を生成する。`Proofs/Math/ClosestPairMath.lean` と `Proofs/Cpp/ClosestPair.lean` で、`T` を整数として次を証明する。

- `closest_pair_spec`: 結果は `IsClosest` を満たす。番号は `i < j < n` であり、`d` は点 `i` と点 `j` の距離の2乗に等しく、どの2点の距離の2乗も `d` 以上である。手数は `10 + 40n(⌊log2 n⌋ + 1)` 以下。

証明の要点:

- 8個で足りること（`Proofs.Math.ClosestPair.packing`）: 各半分の中の点どうしの距離の2乗が `D` 以上なら、中央の線の近くの高さ `√D` の範囲に点は8個以下しかない。範囲を8個のますに分けると、同じますの2点の距離の2乗は `D` 未満になる（`half`）。
- `in_last`: 新しい点との距離が最小値より小さい点は、比べる8個に含まれる。

差分テスト（`tests/diff/closest_pair.py`）と C++ のテスト（`tests/closest_pair.cpp`、すべての対の計算との比較）で翻訳と実装を確かめる。

## 元のソースからの変更

- 元のソースはない（新規）。
