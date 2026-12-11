# tree_isomorphism（木の同型判定）

`library/tree/tree_isomorphism.hpp` の `cp::tree_isomorphism` は、根付き木の森の各頂点に、根付き部分木の同型類を表す番号を付ける。元のソース（`experiments/`）にはなく、ライブラリの拡充として追加した。

## 使い方

`tree_isomorphism(parent)`: `parent[v]` は頂点 `v` の親で、根では `-1`（負の値）とする。頂点の順序は任意でよい。結果 `num` は長さ `n` の `std::vector<int>` で、`num[u] == num[v]` は、`u` と `v` の根付き部分木が同型であることと同値である。子の順序は区別しない。

2本の根付き木が同型かどうかは、両方を1つの森に並べて根の番号を比べれば分かる。番号は呼び出しごとに付け直すので、別の呼び出しの番号とは比較できない。

前提: `parent[v] < n`、親をたどって閉路にならない、`n < 2^31 - 1`。計算量: 時間 `O(n log n)`、追加領域 `O(n)`。

補助のクラス `SequenceNumbers` は、整数の列に番号を付ける。`number(seq)` は、等しい列に同じ番号を、異なる列に異なる番号を返す（空列は 0）。要素が `0` 以上 `n` 未満（`n` はコンストラクタの引数）、`(番号) * n` が `long long` に収まることが前提で、要素1個につき `O(log k)`（`k` は登録した番号の個数）である。

## 実装

葉から順に、子の番号の列を整列し、その列に `SequenceNumbers` で番号を付ける。`SequenceNumbers` は、列の番号と次の要素の組から1つ長い列の番号を引く辞書（トライ）を `std::map` で持つ。

## 検証（新方式、`docs/translation.md`）

`verifier/lean_translate.py` がヘッダから `Proofs/Cpp/Gen/TreeIsomorphism.lean` を生成する。`Proofs/Math/TreeIsoMath.lean` と `Proofs/Cpp/TreeIsomorphism.lean` で次を証明する。

- `tree_isomorphism_spec`: 結果の長さは `n`、`num[u] = num[v]` と `Iso u v` は同値で、手数は `3 + 17n + 3n log2(n + 1)` 以下である。`Iso u v` は、`u` の部分木から `v` の部分木への全単射で、根を根に移し、親子関係を保つものが存在することを表す。
- `number_spec`: `SequenceNumbers` の番号と列の対応、および手数。

証明の要点:

- `Path.inj`、`Path.det`: トライの番号と列が1対1に対応すること。
- `St.step`、`St.all`: 処理した頂点の番号が子の番号の多重集合で決まること、最後に全頂点が処理されること。
- `num_iff`: 番号の一致と子の番号の多重集合の一致が同値なら、番号の一致と部分木の同型が同値であること（高さについての帰納法）。

差分テスト（`tests/diff/tree_isomorphism.py`）と C++ のテスト（`tests/tree_isomorphism.cpp`、括弧列の正規形との比較）で翻訳と実装を確かめる。

## 元のソースからの変更

- 元のソースはない（新規）。
