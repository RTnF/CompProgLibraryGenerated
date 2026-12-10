# offline_dynamic_connectivity（オフライン動的連結性）

`library/graph/offline_dynamic_connectivity.hpp` の `cp::OfflineDynamicConnectivity` は、無向グラフへの辺の追加・削除と「`u` と `v` は連結か」の問合せの列を先読みして、すべての問合せに答える。元のソース（`experiments/`）にはなく、ライブラリの拡充として追加した。

## 使い方

```cpp
cp::OfflineDynamicConnectivity dc(n);  // 頂点 0, ..., n - 1、辺なし
dc.add(0, 1);                          // 辺 {0, 1} を追加する
dc.same(0, 1);                         // 問合せ: いま 0 と 1 は連結か
dc.erase(1, 0);                        // 辺 {0, 1} を 1 本削除する
dc.same(0, 1);
std::vector<bool> r = dc.solve();      // {true, false}（問合せの順）
```

`add`・`erase`・`same` を時刻の順に呼び、最後に `solve()` を呼ぶ。多重辺と自己ループを追加してよい（多重辺は本数を数え、`erase` は 1 本だけ消す）。`solve()` は状態を変えないので、続けて操作を足してからもう一度呼んでもよい。

- 前提: `0 ≤ u, v < n < 2^31`。`erase(u, v)` は、その時点で辺 `{u, v}` があるときだけ呼ぶ。呼出しは合わせて `2^29` 回以下。
- 計算量（呼出し回数 `q`）: `add`・`erase`・`same` は 1 回 O(log q)、`solve` は時間 O(n + q log q log n)、追加領域 O(n + q log q)。

補助関数 `cover_interval(seg, l, r, e)` は、セグメント木の区間 `[l, r)` を覆うノードに `e` を加える。

## 実装

端点の組ごとに、最初にその組が現れた呼出しの番号を `std::map` で求めておく。`solve` は、辺の本数が正である時刻の区間を列挙し、時刻を葉とするセグメント木のノードに置く。葉を左から順に訪れ、根から葉までのノードにある辺を `RollbackUnionFind` で併合する。次の葉へ移るときは、共通の祖先の時点まで巻き戻す。

## 検証（新方式、`docs/translation.md`）

`verifier/lean_translate.py` がヘッダから `Proofs/Cpp/Gen/OfflineDynamicConnectivity.lean` を生成する（`RollbackUnionFind` の生成モデルを import する）。`Proofs/Math/OfflineConnectivityMath.lean` と `Proofs/Cpp/OfflineDynamicConnectivity.lean` で次を証明する。呼出しの列 `ops` の要素は `(種類, u, v)`（種類は 0 が追加、1 が削除、2 が問合せ）。

- `mult ops x y`: 呼出し `ops` の後の辺 `{x, y}` の本数。`Connected ops x y`: `mult ops` が正の組を辺とするグラフで `x` と `y` が連結（同値閉包）。`answers ops`: 各問合せの時点の `Connected` を順に並べた列。
- `init_spec`・`add_spec`・`erase_spec`・`same_spec`: 状態は呼出しの列を表す（`Valid`）。`add` などの手数は `8 + 2 log2 (q + 1)` 以下。
- `solve_spec`: 結果は `answers ops` に等しい。手数は `n + 70 (q + 1) (log2 q + 2) (log2 n + 1)` 以下。

証明の要点:

- `lifetimes_spec`: 辺が時刻 `τ` の葉の祖先に置かれていることと、`τ` に辺の本数が正であることは同値（`LI`、`cover_spec`）。
- `State`・`Ready`: 併合の列は訪れている祖先の辺の連結性と一致し、`saved[i]` は高さ `i` より上での併合の数。
- `visits_step`: 各ノードを訪れるのは 1 回だけなので、手数は置かれた辺の総数で抑えられる。

差分テスト（`tests/diff/offline_dynamic_connectivity.py`）と C++ のテスト（`tests/offline_dynamic_connectivity.cpp`、各問合せでの探索との比較）で翻訳と実装を確かめる。

## 元のソースからの変更

- 元のソースはない（新規）。
