# bitwise_convolution（ビット演算の変換と畳み込み）

`library/fps/bitwise_convolution.hpp` は、ビット集合で添字付けた長さ `n = 2^k` の列の変換と畳み込みである。元のソース（`experiments/`）にはなく、ライブラリの拡充として追加した。

## 関数

`a` と `b` は長さ `n = 2^k` の `std::vector<T>`。添字 `S` を `{0, …, k-1}` の部分集合（ビット集合）とみなす。どの関数も長さ `n` の列を返す。

- `subset_zeta(a)[S]`: `T ⊆ S`（`T & S = T`）である `a[T]` の和。
- `subset_mobius(a)[S]`: `T ⊆ S` である `(-1)^{|S \ T|} a[T]` の和。`subset_zeta` の逆変換。
- `superset_zeta(a)[S]`: `T ⊇ S`（`S & T = S`）である `a[T]` の和。
- `superset_mobius(a)[S]`: `T ⊇ S` である `(-1)^{|T \ S|} a[T]` の和。`superset_zeta` の逆変換。
- `walsh_hadamard(a)[S]`: すべての `T` にわたる `(-1)^{|S & T|} a[T]` の和。
- `or_convolution(a, b)[S]`: `U | V = S` である `a[U] b[V]` の和。
- `and_convolution(a, b)[S]`: `U & V = S` である `a[U] b[V]` の和。
- `xor_convolution(a, b)[S]`: `U ^ V = S` である `a[U] b[V]` の和。

例: `a = b = {1, 1, 1, 1}`（`k = 2`）なら次のとおり。

- `or_convolution = {1, 3, 3, 9}`
- `and_convolution = {9, 3, 3, 1}`
- `xor_convolution = {4, 4, 4, 4}`

条件と計算量:

- `T` は可換環（`+`、`-`、`*`）。例えば `long long`、`cp::ModInt<p>`。
- `xor_convolution` だけは `T(1) / T(n)` で 1 回割るので、`n` が逆元を持つ体が必要。例えば奇素数 `p` の `cp::ModInt<p>`。
- 前提: `n = 2^k`、`k < 30`、`|a| = |b|`。整数型では途中の値が型の範囲に収まること。
- 計算量: 時間 O(k 2^k)（`xor_convolution` は除算 1 回を加える）、追加領域 O(2^k)。

## 実装

ビット `i = 0, …, k-1` ごとに 1 回のパスを行う。

- `subset_zeta`: ビット `i` が立つ `S` で `b[S] += b[S ^ 2^i]`。
- `subset_mobius`: 同じ位置で `b[S] -= b[S ^ 2^i]`。
- `superset_zeta`・`superset_mobius`: ビット `i` が立たない `S` で同様に足す・引く。
- `walsh_hadamard`: ビット `i` が立たない `S` について、対 `(b[S], b[S ^ 2^i])` を `(u + v, u - v)` にする。
- 畳み込み: 両方を変換し、各点で掛け、逆変換する。
  - OR: `subset_zeta` で変換し、`subset_mobius` で戻す。
  - AND: `superset_zeta` で変換し、`superset_mobius` で戻す。
  - XOR: `walsh_hadamard` で変換し、`walsh_hadamard` をもう一度かけて `n` で割る。

## 検証（新方式、`docs/translation.md`）

`verifier/lean_translate.py` がヘッダから `Proofs/Cpp/Gen/BitwiseConvolution.lean` を生成する。

### `Proofs/Math/BitwiseMath.lean`（可換環 `R` 上の関数 `f : ℕ → R`）

- パス:
  - `passG up c i`: 部分集合（`up = false`）または上位集合（`up = true`）向けの、係数 `c` のパス。
  - `passW i`: Walsh–Hadamard のパス。
  - `iter`: ビット `0, …, m-1` のパスを順にかけたもの。
- パスの代数:
  - 異なるビットのパスは可換（`passG_comm`、`passW_comm`）。
  - `passG up (-1) i` は `passG up 1 i` の逆（`passG_inv`）。
  - `passW i` を 2 回かけると 2 倍（`passW_twice`）。
  - ここから `iter_passG_inv` と `iter_passW_twice`（`2^k` 倍）が従う。
- 閉形式:
  - ビット `i` 未満のパスの後の値 `G`・`H` を和で表し、1 ビットずつ帰納法で示す（`G_step`、`H_step`、`G_eq_iter`、`H_eq_iter`）。
  - 最後の形は `subSum k c f S`（`T & S = T` にわたる `c^{|S \ T|} f T` の和）、`supSum`、`wht k f S`（`(-1)^{|S & T|} f T` の和）。
- 畳み込み:
  - 乗法的な核 `w(U op V) = w(U) w(V)` を持つ変換は畳み込みを各点の積にする（`transform_conv`）。
  - これを OR・AND・XOR に当てはめる（`subSum_conv`、`supSum_conv`、`wht_conv`）。
  - 逆変換の性質は `subSum_inv`、`supSum_inv`、`wht_twice`（`2^k` 倍）。

### `Proofs/Cpp/BitwiseConvolution.lean`（`T` について一般に証明する）

- 仮定 `Rep V z`: `z : T → R` が正しく表された値 `V` の上で `+`・`-` を保ち、積は `V` を満たして `z` を保つ。
- 各変換の仕様:
  - `subset_zeta_spec`、`subset_mobius_spec`、`superset_zeta_spec`、`superset_mobius_spec`、`walsh_hadamard_spec`。
  - 結果は `subSum k 1`、`subSum k (-1)`、`supSum k 1`、`supSum k (-1)`、`wht k`。
  - 手数は `2 + n + (k + 1)(n + 1)` 以下。
- 証明の不変条件:
  - 外側のループは `w = 2^i`、内側は「`m` 未満の位置はパス済み」。
  - `walsh_hadamard` は対の小さいほうの添字（`base`）で数える。
- 畳み込みの仕様:
  - `or_convolution_spec`・`and_convolution_spec`: 結果は `conv (2^k) (·|||·)`・`conv (2^k) (·&&&·)`（`U op V = S` にわたる `z a[U] · z b[V]` の和）。手数は `7 + 4(k + 2)(n + 1)` 以下。
  - `xor_convolution_spec`: 体 `F` への写像で、整数のキャストと `1 / a` を保つこと（`XRep`）と `2 ≠ 0` を仮定する。手数は `7 + 5(k + 2)(n + 1)` 以下。

### 具体化（`rep_int`、`rep_modint`、`xrep_modint`、`two_ne_zero_modint`）

- `T = long long`: `z = id`、`V` はつねに真。
- `T = cp::ModInt<p>`: `z` は `ZMod p` への剰余写像、`V` は `x < p`。
- `p` が奇素数なら `xor_convolution` の仮定も成り立つ。

### テスト

差分テスト（`tests/diff/bitwise_convolution.py`、`T = long long, cp::ModInt<998244353>`）と C++ のテスト（`tests/bitwise_convolution.cpp`）で、翻訳と実装を確かめる。

- 差分テスト: `k ≤ 5` の乱択の列。
- C++ のテスト:
  - `k ≤ 6` で定義どおりの O(4^k) の和と比べる。型は `long long`、`ModInt<998244353>`、`ModInt<7>`。`xor_convolution` は `ModInt<998244353>`、`ModInt<3>`。
  - 逆変換で元に戻ることを確かめる。
  - `k = 18` の OR 畳み込みの個数 `3^{|S|}` を確かめる。

## 元のソースからの変更

- 元のソースはない（新規）。
