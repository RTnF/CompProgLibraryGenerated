# scc

`library/graph/scc.hpp` は有向グラフの強連結成分分解（AtCoder Library の `scc_graph::scc` と同じ契約）のヘッダーである。元のソース（`experiments/`）にはなく、ライブラリの拡充として追加した。依存部品は `csr_build`。

## scc

`cp::scc(int n, const std::vector<std::pair<int, int>> &edges)` は `std::vector<std::vector<int>>` を返す。

- 各頂点はちょうど 1 つのリストに入る。2 頂点が同じリストに入るのは、互いに到達できるときに限る。
- リストはトポロジカル順に並ぶ。すべての辺 `(u, v)` について、`u` のリストは `v` のリスト以前にある。
- 各リストは空でなく、頂点は昇順。
- 自己ループと多重辺を許す。
- 前提: `0 ≤ n`、すべての辺の両端が `[0, n)`、`n + edges.size() < 2^31`。
- 計算量: 時間 O(n + m)、追加領域 O(n + m)。

## 実装

辺から `from`/`to` を作り、`csr_build` で CSR 配列にする。Tarjan の算法を再帰なしで実行する。呼び出しスタック `stk` と各頂点の走査位置 `it` を明示し、訪問順 `ord`、`low`、Tarjan のスタック `visited` を持つ。頂点を終えたとき `low[v] == ord[v]` なら、`visited` から `v` までを取り出して成分にする（取り出した頂点は `ord = n` にして以後の `low` の更新から外す）。成分は逆トポロジカル順に見つかるので、成分番号 `groups - 1 - ids[v]` の順に並べ、頂点を昇順に追加する。

## 検証（新方式、`docs/translation.md`）

`verifier/lean_translate.py` がヘッダから `Proofs/Cpp/Gen/Scc.lean` を生成する（`csr_build` の生成モデルを import）。

- `Proofs/Cpp/SccInv.lean`: DFS の不変条件 `Inv`。
  - `visited` は `ord` の昇順で、活動中の頂点をちょうど含む。`stk` はその部分列で、隣り合う頂点は辺で結ばれる。
  - 走査済みの辺の先は訪問済みで、活動中なら `low` を下から抑える。`low` の証人が到達可能である。
  - 灰色の祖先は後から訪問した頂点に到達する。終了済みの頂点の `low` は最も近い灰色の祖先へ伝わる（`prop`）。
  - 割り当て済みの頂点は辺について閉じている。成分番号が等しいことと相互到達が同値で、辺に沿って番号は増えない。
- `Proofs/Cpp/SccSteps.lean`: 根の発見、白い頂点の発見、訪問済み頂点への辺、非根の終了、根の終了（成分の取り出し）の各ステップで `Inv` を保つ。根の終了では、取り出す集合（`ord ≥ ord v` の活動中の頂点）が `v` の強連結成分に一致することを、`root_reach`（到達可能な活動中の頂点は `ord ≥ ord v`）と `root_back`（`low` の証人をたどって `v` に戻る）で示す。
- `Proofs/Cpp/SccPot.lean`: 未走査の辺と頂点の状態からなるポテンシャル `pot`（初期値 `m + 3n`）。各反復で減るので停止と手数を与える。
- `Proofs/Cpp/SccCsr.lean`: `csr_build_spec` から、CSR の弧が入力の辺に一致すること（`csr_arc_iff`）。
- `Proofs/Cpp/Scc.lean`: 公開定理 `scc_spec`。成分番号 `comp` が存在して次が成り立つ。
  - リスト `g` は `comp v = g` の頂点の昇順の列で、空でない。
  - `comp u = comp w` と、入力の辺に沿った相互到達（`SccCsr.Path`）が同値。
  - すべての辺 `(u, w)` で `comp u ≤ comp w`。
  - 手数は `3 + 8m + 23n` 以下。

差分テスト（`tests/diff/scc.py`、3 頂点の全グラフと小さな乱数グラフ）と C++ のテスト（`tests/scc.cpp`、Warshall の推移閉包との比較、30 万頂点のパスと閉路）で翻訳と実装を確かめる。

## 元のソースからの変更

- 元のソースはない（新規。ACL の `scc_graph::scc` と同じ契約で、再帰を明示的なスタックに置き換えた）。
