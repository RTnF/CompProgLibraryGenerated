# two_sat

`library/graph/two_sat.hpp` は 2-SAT のクラス `cp::TwoSat`（AtCoder Library の `two_sat` と同じ契約）である。元のソース（`experiments/`）にはなく、ライブラリの拡充として追加した。依存部品は `scc`（とその依存の `csr_build`）。

## TwoSat

- `TwoSat(int n)`: 変数 `x_0, ..., x_{n-1}` を持つ。
- `add_clause(i, f, j, g)`: 節 `(x_i == f) || (x_j == g)` を追加する。
- `satisfiable()`: それまでの節をすべて満たす割り当てがあるかを返す。
- `answer()`: 直前の `satisfiable()` が `true` を返したとき、すべての節を満たす割り当て。

条件と計算量:

- 前提: `0 ≤ n`、すべての `i, j` が `[0, n)`、`2n + 2m < 2^31`（`m` は節の数）。
- 計算量: `add_clause` は償却 O(1)、`satisfiable` は O(n + m)、`answer` は O(n)。

## 実装

含意グラフの頂点 `2k` をリテラル `x_k == false`、`2k + 1` を `x_k == true` とする。節ごとに辺 `¬(x_i == f) → (x_j == g)` と `¬(x_j == g) → (x_i == f)` を加える。`satisfiable` は `scc` で成分を求め、各頂点の成分番号を `id` に書く。`id[2k] == id[2k + 1]` となる `k` があれば `false` を返す。そうでなければ `x_k = (id[2k] < id[2k + 1])` とする（成分はトポロジカル順なので、真のリテラルが後ろの成分に入る）。

## 検証（新方式、`docs/translation.md`）

`verifier/lean_translate.py` がヘッダから `Proofs/Cpp/Gen/TwoSat.lean` を生成する（`scc`・`csr_build` の生成モデルを import）。

- `Proofs/Math/TwoSatMath.lean`: 含意グラフの性質。
  - `path_sound`: すべての節を満たす割り当ては、辺とパスに沿って真を保つ。
  - `unsat_of_scc`: `2k` と `2k + 1` が互いに到達できれば、充足する割り当てはない。
  - `sat_of_order`: `2k` と `2k + 1` を分け、辺に沿って減らない番号 `comp` があれば、`x_k = (comp (2k) < comp (2k + 1))` がすべての節を満たす。
- `Proofs/Cpp/TwoSat.lean`: 公開定理。
  - オブジェクトの不変条件 `Valid n cl S`: 辺の列が節の列 `cl` の含意辺である。`init_spec` は空の `cl` を、`add_clause_spec` は節を 1 つ足した `cl` を与える。
  - `satisfiable_spec`: 結果が `true` であることと、`cl` を満たす割り当てが存在することが同値。`true` なら `answer_` はすべての節を満たす。`scc_spec` の成分番号（相互到達・トポロジカル順）から導く。
  - `answer_spec`。

差分テスト（`tests/diff/two_sat.py`）と C++ のテスト（`tests/two_sat.cpp`、2 変数の節の集合の抜き取り全列挙、乱数の例を全割り当ての探索と比較、20 万変数の連鎖）で翻訳と実装を確かめる。

## 元のソースからの変更

- 元のソースはない（新規。ACL の `two_sat` と同じ契約）。
