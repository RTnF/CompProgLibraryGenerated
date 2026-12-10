# rectangle_union_area（長方形の和集合の面積）

`library/geometry/rectangle_union_area.hpp` の `cp::rectangle_union_area` は、辺が軸に平行な長方形の和集合の面積を、座標圧縮と平面走査で求める。元のソース（`experiments/`）にはなく、ライブラリの拡充として追加した。

## 使い方

`rectangle_union_area(x1, y1, x2, y2)`: `n` 個の長方形 `x1[i] <= x <= x2[i]`、`y1[i] <= y <= y2[i]` の和集合の面積を返す。幅や高さが 0 の長方形、重なり、重複を許す。`n = 0` なら 0。

前提: 4つの列の長さが等しい。`x1[i] <= x2[i]`、`y1[i] <= y2[i]`。座標の差と面積が `T` に収まる。`T` は符号付き整数型。計算量: 時間 `O(n log n)`、追加領域 `O(n)`。

## 実装

長方形の左辺と右辺を x 座標の順に見る。いま見ている x で覆われている y の長さをセグメント木で管理し、隣り合う辺の間の面積を足す。

- 葉は、整列した y 座標の隣り合う2つの間の区間。`interval_lengths` が各節点の下の長さの合計 `total` を求める。
- `cnt[v]` は節点 `v` に置いた区間の数、`len[v]` は `v` の下で覆われた長さ（`v` の祖先に置いた区間は含めない）。`covered_length` が子から求める。
- `cover_leaves` は2つの葉から根まで上り、その間にある節点に区間を置く（`cover_level`、`put_interval`）。

## 検証（新方式、`docs/translation.md`）

`verifier/lean_translate.py` がヘッダから `Proofs/Cpp/Gen/RectangleUnionArea.lean` を生成する。`Proofs/Math/RectMath.lean` と `Proofs/Cpp/RectangleUnionArea.lean` で、`T` を整数として次を証明する。

- `rectangle_union_area_spec`: 結果は、どれかの長方形に含まれる単位マスの個数（`cells`）に等しい。頂点が整数なので、これが和集合の面積である。手数は `30 + 60n + 40n(⌊log2(2n)⌋ + 1)` 以下。

証明の要点:

- 節点の選び方（`Proofs.Math.Rect.covered_iff`）: 2つの葉の間の葉と、それらの葉だけが、区間を置いた節点の下にある。
- 木（`len_node`）: 根の `len` は、区間を置いた節点の下にある葉の長さの和である。更新は、変えた節点とその祖先のほかの `len` を正しいままに保つ（`good_fix`、`good_put`）。
- 走査（`area_step`）: 隣り合う辺の x 座標の間では、覆われた y の集合は変わらない。

差分テスト（`tests/diff/rectangle_union_area.py`）と C++ のテスト（`tests/rectangle_union_area.cpp`、マスの全探索との比較）で翻訳と実装を確かめる。

## 元のソースからの変更

- 元のソースはない（新規）。
