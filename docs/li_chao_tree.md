# li_chao_tree（Li Chao 木）

`library/segment_tree/li_chao_tree.hpp` のクラス `cp::LiChaoTree<T>` は、直線 `y = a x + b` を追加し、あらかじめ与えた座標での最小値を求める Li Chao 木である。元のソース（`experiments/`）にはなく、ライブラリの拡充として追加した。

## LiChaoTree

- `LiChaoTree<T>(xs)`: 問い合わせ座標 `xs`（狭義単調増加）。直線はまだない。
- `add_line(a, b)`: 直線 `y = a x + b` を加える。
- `get_min(i)`: 加えた直線の `x = xs[i]` での最小値。直線がなければ `std::numeric_limits<T>::max()`。

条件と計算量:

- `T` は全順序環（`int`、`long long` など）。
- 前提: `xs` は狭義単調増加、`xs.size() < 2^30`、`0 ≤ i < xs.size()`、`a x + b`（`x` は `xs` の要素）が `T` に収まる。
- 計算量: 構築 `O(n)`、`add_line`・`get_min` は `O(log n)`。

## 実装

節点 `k` が座標の区間 `[l, r)` を受け持つセグメント木で、各節点に直線を高々 1 本持つ。`add_line` は根から下り、空の節点に着いたらそこに置く。直線のある節点では、区間の中央 `xs[m]` で低い方を残し、もう一方を、端点の比較で勝てる可能性が残る側（左か右）の子へ持ち越す。どちらの端でも勝てなければ捨てる。`get_min(i)` は `i` を含む根から葉までの節点の直線の値の最小を取る。

## 検証（新方式、`docs/translation.md`）

`verifier/lean_translate.py` がヘッダから `Proofs/Cpp/Gen/LiChaoTree.lean` を生成する。

- `Proofs/Math/LiChaoMath.lean`:
  - 直線の値 `val`。2 本の差は 1 次式なので、`x` の増加に沿って符号は高々 1 回変わる（`between`、`beyond`）。
  - 降下の経路 `path n i`、節点 `Node n d k l r`。節点番号は `4n + 4` 未満（`node_lt`）、深さは `log2 n + 1` 以下（`node_depth`）、番号から区間が決まる（`node_unique`）。
  - `choose_facts`: 中央で低い直線を残したとき、降りない側では残した直線の方が低い。
- `Proofs/Cpp/LiChaoTree.lean`:
  - 状態の不変条件 `TInv L st`: 置かれた直線はすべて `L`（これまでに加えた直線）に属し、各座標 `xs[i]` と `L` の各直線について、`i` の経路上に置かれた直線でそこでの値が同じか低いものがある。
  - `init_spec`: 空の `L` で `TInv`。手数 `13 + 13n`。
  - `add_line_spec`: `TInv L` から `TInv (L ++ [(a, b)])`。手数は `3 + log2 n` 以下。降下中の不変条件 `AddInv`（持ち越し中の直線が区間 `[l, r)` 内を受け持つ）と、1 段の補題 `step_facts`・`leaf_facts`。
  - `get_min_spec`: 戻り値は `L` のすべての直線の `xs[i]` での値以下で、`L` のある直線の値に等しいか、`L` が空なら最大値。手数は `3 + log2 n` 以下。

差分テスト（`tests/diff/li_chao_tree.py`）と C++ のテスト（`tests/li_chao_tree.cpp`、全直線の総当たりとの比較）で翻訳と実装を確かめる。

## 元のソースからの変更

- 元のソースはない（新規）。
