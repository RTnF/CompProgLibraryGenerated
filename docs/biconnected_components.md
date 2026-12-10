# biconnected_components（二辺連結成分・二重頂点連結成分）

`library/graph/biconnected_components.hpp` は、無向グラフの二辺連結成分と二重頂点連結成分を求める。自己ループと多重辺があってもよく、連結でなくてもよい。元のソース（`experiments/`）にはなく、ライブラリの拡充として追加した。

## 使い方

```cpp
// es は std::vector<std::pair<int, int>> で、es[i] = (u, v) が辺 i を表す
std::vector<int> comp = cp::two_edge_components(n, es);                // 頂点ごとの成分番号
std::vector<std::vector<int>> b = cp::biconnected_components(n, es);   // 成分ごとの辺の番号
```

`m = |es|` とする。

- `two_edge_components`: 長さ `n` の列を返す。2 頂点の番号が等しいのは、どの 1 辺を除いても互いに到達できるときに限る。番号は 0 から隙間なく付く（順序は決めていない）。
- `biconnected_components`: 辺の番号の列を成分ごとに返す（列の中は昇順）。どの辺もちょうど 1 つの列に入る。異なる 2 辺が同じ列に入るのは、両方を通る単純閉路があるときに限る。橋と自己ループは 1 本で 1 つの成分になる。辺のない頂点はどの成分にも入らない。

橋は、両端の `comp` が異なる辺である。関節点は、2 つ以上の成分（自己ループの成分を除く）の辺の端点になる頂点である。

前提: `0 ≤ n < 2^30`、`m < 2^30`、辺の端点は `0` 以上 `n` 未満。計算量: 時間 O(n + m)、追加領域 O(n + m)。

## 実装

1. `dfs_forest`: 深さ優先探索の森を作る。再帰は使わず、明示的なスタックで行う。隣接する辺は、頂点ごとの連結リスト（`it`、`nxt`）で持つ。
2. `low_ranks`: 各頂点の部分木から、親への辺以外の 1 辺で届く頂点の、訪問順の最小値 `low` を求める。
3. 訪問順に、`low[v] == rk[v]` の頂点から新しい二辺連結成分を、親 `p` について `low[v] >= rk[p]` の頂点から新しい二重頂点連結成分を始め、それ以外は親と同じ成分にする。辺は、下側の端点と親を結ぶ辺と同じ二重頂点連結成分に入れる。

## 検証（新方式、`docs/translation.md`）

`verifier/lean_translate.py` がヘッダから `Proofs/Cpp/Gen/BiconnectedComponents.lean` を生成する。`Proofs/Math/BiconnectedMath.lean` と `Proofs/Cpp/BiconnectedComponents.lean` で次を証明する。

- `two_edge_components_spec`: 番号が等しいことと、どの辺を除いても連結であること（`TE`）が同値である（`TeAns`）。手数は `16n + 18m + 3` 以下。
- `biconnected_components_spec`: 列への分け方が、同じ単純閉路に乗ること（`OnCyc`）による分類と一致する（`BccAns`）。手数は `15n + 24m + 3` 以下。

証明の要点:

- `dfs_forest_spec`: どの辺も、森の中で先祖と子孫を結ぶ（`Forest.cmp`）。新しい頂点を訪れるとき、訪問済みの隣の頂点はすべてスタックにある（`D.visit`）。
- `headE_iff`・`headB_iff`: 成分を始める条件は、部分木から出る辺が「親への辺だけ」「親に向かうものだけ」であることと同値である。
- `te_iff`: 成分の先頭から下の部分木は、先頭とその親を結ぶ辺を除くと外とつながらない。逆に、先頭でない頂点は、どの辺を除いても親とつながる。
- `same_iff`: 先頭の部分木から外へは先頭の親を通るしかないので、単純閉路は 2 つの成分にまたがらない。逆は、木の辺と木以外の辺が作る閉路をつなぐ。2 つの閉路が辺を共有すれば、それぞれの辺を 1 本ずつ通る閉路がある（`onCyc_trans`）。

差分テスト（`tests/diff/biconnected_components.py`）と C++ のテスト（`tests/biconnected_components.cpp`）で、翻訳と実装を確かめる。C++ のテストでは、6 頂点、8 辺以下の乱択のグラフで定義どおりの全探索と比べ、`200000` 頂点の道と閉路も調べる。

## 元のソースからの変更

- 元のソースはない（新規）。単純グラフの橋と関節点を求める `lowlink` とは別の部品である。
