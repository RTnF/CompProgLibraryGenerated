# linear_recurrence（線形漸化式の第 k 項）

`library/fps/linear_recurrence.hpp` は、線形漸化式の第 `k` 項と、有理式 `P(x) / Q(x)` の `x^k` の係数を Bostan–Mori 法で求める。NTT の畳み込み（`convolution.hpp`）を使う。元のソース（`experiments/`）にはなく、ライブラリの拡充として追加した。

## 使い方

```cpp
using mint = cp::ModInt<998244353>;
mint x = cp::linear_recurrence(a, c, k);   // 線形漸化式の第 k 項
mint y = cp::bostan_mori(p, q, k);         // [x^k] P(x) / Q(x)
```

- `linear_recurrence(a, c, k)`: `d = |c|` とする。最初の `d` 項が `a[0], …, a[d-1]` で、`n ≥ d` で `a_n = c[0] a_{n-1} + c[1] a_{n-2} + … + c[d-1] a_{n-d}` を満たす数列の `a_k`（0 始まり）を返す。`d = 0` なら 0 を返す。例: フィボナッチ数は `a = {0, 1}`、`c = {1, 1}`。
- `bostan_mori(p, q, k)`: `P(x) = p[0] + p[1] x + …`、`Q(x) = q[0] + q[1] x + …` として、`P(x) / Q(x)` の `x^k` の係数を返す。

前提:

- `mint = cp::ModInt<m>` で、`m` は `2^31` 未満の奇素数。`0 ≤ k < 2^63`。
- `bostan_mori`: `p` と `q` は空でなく、`q[0] ≠ 0`。
- `linear_recurrence`: `|a| ≥ d`。`a` の `d` 項より後は無視する。
- `N` を、`bostan_mori` では `max(|p|, |q|)`、`linear_recurrence` では `d + 1` として、`2^h ≥ N` となる最小の `2^h` について `m - 1` が `2^{h+1}` で割り切れる。`m = 998244353` なら `N ≤ 2^22`。

計算量: 時間 O(N log N log k)（`linear_recurrence` はほかに O(|a|)）、追加領域 O(N)。原始根の計算を除く（C++ ではコンパイル時に行う）。

## 実装

`P(x) / Q(x) = P(x) Q(-x) / (Q(x) Q(-x))` の分母は偶数次の項だけを持つ。分母の偶数次の係数と、分子の次数の偶奇が `k` と等しい係数だけを残すと、`k` を `⌊k / 2⌋` にした同じ問題になる。`linear_recurrence` は `Q(x) = 1 - Σ c[i] x^{i+1}`、`P(x) = (Σ a[i] x^i) Q(x) mod x^d` として `bostan_mori` を呼ぶ。

## 検証（新方式、`docs/translation.md`）

`verifier/lean_translate.py` がヘッダから `Proofs/Cpp/Gen/LinearRecurrence.lean` を生成する。

- `Proofs/Math/LrecMath.lean`（体 `F` 上）:
  - `Series q p s k`: 数列 `s` が `x^k` の項まで `q s = p` を満たす。`series_exists`: `q 0 ≠ 0` なら、そのような `s` がある。
  - `half_step`: Bostan–Mori 法の 1 回の正しさ（標数は 2 でない）。
  - `series_of_rec`: 漸化式を満たす数列の母関数は `P(x) / Q(x)` である。
- `Proofs/Cpp/LinearRecurrence.lean`（`mint = cp::ModInt<m>`、`m` は `2^31` 未満の素数、長さは `2^h` 以下、`2^{h+1} ∣ m - 1`）:
  - `bostan_mori_spec`: `Series q p s k` を満たすどの `s` についても、結果は `s k`。
  - `linear_recurrence_spec`: 最初の `d` 項と漸化式を満たすどの数列 `s`（`IsRec`）についても、結果は `s k`。
  - 手数は、`k` の 2 進の桁数と 1 回の畳み込みの手数の積のオーダー（`cr`、`cc`）。固定した法 `m` について O(N log N log k)。

差分テスト（`tests/diff/linear_recurrence.py`）と C++ のテスト（`tests/linear_recurrence.cpp`）で、翻訳と実装を確かめる。C++ のテストでは、素朴な割り算と漸化式の計算（法 `998244353`、`469762049`、`17`）と比べるほか、大きい `k` のフィボナッチ数の恒等式、`d = 20000` を確かめる。

## 元のソースからの変更

- 元のソースはない（新規）。
