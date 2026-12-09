# eulerian_trail（一筆書き）

`library/graph/eulerian_trail.hpp` は、すべての辺をちょうど 1 回ずつ通る道（閉路を含む）を求める。元のソース（`experiments/`）にはなく、ライブラリの拡充として追加した。

## 使い方

```cpp
auto [vertices, edges] = cp::eulerian_trail_directed(n, es);    // 有向グラフ
auto [vertices, edges] = cp::eulerian_trail_undirected(n, es);  // 無向グラフ
```

`es` は `std::vector<std::pair<int, int>>` で、`es[i] = (u, v)` が辺 `i` を表す（有向なら `u → v`）。`m = |es|` とする。

- 道があれば、`vertices` は通る頂点の列（長さ `m + 1`）、`edges` は通る辺の番号の列（長さ `m`）。`edges[j]` は `vertices[j]` から `vertices[j + 1]` への辺である。無向の場合は、辺をどちら向きに通ってもよい。
- 道がなければ、`vertices` も `edges` も空になる。頂点がない `n = 0` のときも空になる。
- `m = 0`、`n ≥ 1` のときは `vertices = {0}`、`edges = {}`。
- 道の始点は選べない。複数の道があるとき、どれを返すかは決めていない。
- 自己ループと多重辺があってもよい。辺のない頂点は通らなくてよい。

前提: `0 ≤ n < 2^30`、`m < 2^30`、辺の端点は `0` 以上 `n` 未満。計算量: 時間 O(n + m)、追加領域 O(n + m)。

## 実装

1. 次数を調べて始点を選ぶ。有向なら「出次数 − 入次数」が正の頂点、無向なら次数が奇数の頂点で、なければ最初の辺の端点を使う。正の差の合計が 2 以上（有向）、奇数次数の頂点が 3 個以上（無向）なら道はない。
2. `eulerian_walk`: Hierholzer 法を明示的なスタックで行う。未使用の辺がある限り進み、行き止まりの頂点を取り出して道の後ろから並べる。隣接する辺は、頂点ごとの連結リスト（`it`、`nxt`）で持つ。
3. 並べた辺が `m` 本に満たなければ、連結でないので道はない。

## 検証（新方式、`docs/translation.md`）

`verifier/lean_translate.py` がヘッダから `Proofs/Cpp/Gen/EulerianTrail.lean` を生成する。`Proofs/Math/EulerMath.lean` と `Proofs/Cpp/EulerianTrail.lean` で次を証明する。

- `eulerian_trail_directed_spec`・`eulerian_trail_undirected_spec`: 結果は次のどちらかである（`Ans`）。
  - 道（`IsTrail`）である。頂点の個数、辺がちょうど 1 回ずつ現れること、隣り合う頂点と辺のつながりを含む。
  - 2 つの列が空で、道が存在しない。
- 手数は、有向で `3n + 14m + 9` 以下、無向で `3n + 27m + 9` 以下。

証明の要点:

- `Inv`: スタックと出力の両方がつながった道で、使用済みの辺はそのどちらかにちょうど 1 回現れる。未使用の辺の次数の差は、スタックの先頭と、出力の道の始点にだけ現れる。このため、行き止まりになった頂点は必ず出力の道の始点に一致する（`inv_pop`）。
- 有向と無向は、次数の差を整数で測るか 2 を法として測るかの違いとして、同じ補題で扱う（`BalSys`、`BalG`）。
- 道がないことの証明: 道があれば、次数の条件が成り立ち（`dir_none`、`undir_none`）、辺のある頂点はすべて始点から到達できる（`dir_rch`、`undir_rch`）。到達できる頂点の辺はすべて出力に含まれる（`final_all`）。

差分テスト（`tests/diff/eulerian_trail.py`）と C++ のテスト（`tests/eulerian_trail.cpp`）で、翻訳と実装を確かめる。

- 差分テスト: 6 頂点、9 辺以下の乱択のグラフ。
- C++ のテスト: 5 頂点、7 辺以下の乱択のグラフで、道の正しさと、道の有無が全探索と一致することを確かめる。`2^17` 頂点、`2^19` 辺のグラフ。

## 元のソースからの変更

- 元のソースはない（新規）。
