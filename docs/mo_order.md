# mo_order（Mo のアルゴリズムの処理順）

`library/array/mo_order.hpp` の関数 `cp::mo_order(n, qs)` は、区間クエリ `[l, r)` を左右の端を 1 つずつ動かして処理するときの順序（Mo のアルゴリズム）を返す。元のソース（`experiments/`）にはなく、ライブラリの拡充として追加した。区間を伸縮する `add`/`remove` は利用者が書く。

## mo_order

- `mo_order(n, qs)`: クエリ `qs[i] = (l, r)` を処理する順の添字の列（`0 .. q-1` の置換）。
- `s = ⌊√q⌋`、ブロック幅 `w = max(1, n / s)`（`s = 0` なら `1`）。`l / w` の昇順に並べ、同じブロックでは偶数ブロックは `r` の昇順、奇数ブロックは `r` の降順。

条件と計算量:

- 前提: `0 ≤ l ≤ r ≤ n`、`n < 2^30`、`q < 2^30`。
- 返した順に左右の端を動かす総移動量 `Σ (|Δl| + |Δr|)` は `q + 8 (n + 1)(⌊√q⌋ + 1)` 以下（`O(n √q + q)`）。
- 計算量: `O(q log q)`（整列）。

## 実装

各クエリにキー `ブロック番号 × (n + 1) + (偶数ブロックなら r、奇数なら n − r)` を付け、`(キー, 添字)` の組を `std::sort` で整列して添字を取り出す。

## 検証（新方式、`docs/translation.md`）

`verifier/lean_translate.py` がヘッダから `Proofs/Cpp/Gen/MoOrder.lean` を生成する。

- `Proofs/Math/MoMath.lean`:
  - キーの順に隣り合う 2 クエリの移動量は `w + (w + n) × (ブロック番号の増分) + (キーの増分)` 以下（`step_le`。同じブロックでは `r` が単調で `|Δr|` がキーの増分に等しい）。
  - 列に沿って足し合わせ（`cost_le`）、ブロック番号 `≤ n / w ≤ 2s`、`(q − 1) w ≤ q + n (s + 2)` から総移動量の上界（`mo_bound`）。
- `Proofs/Cpp/MoOrder.lean`:
  - 平方根のループは `s = ⌊√q⌋`（`Nat.eq_sqrt`）、幅は `width n s`、キーは `key n w`（`code_key`）。
  - `mo_order_spec`: 戻り値は `0 .. q-1` の置換（整列の置換性）で、総移動量は上界以下（整列済みのキー列に `mo_bound`）。手数は `2 + ⌊√q⌋ + 5q + q (log₂ q + 1)` 以下。

差分テスト（`tests/diff/mo_order.py`）と C++ のテスト（`tests/mo_order.cpp`、置換であることと総移動量の上界、`n = q = 2×10^5` での移動量）で翻訳と実装を確かめる。

## 元のソースからの変更

- 元のソースはない（新規）。
