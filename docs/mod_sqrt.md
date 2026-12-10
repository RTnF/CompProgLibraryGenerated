# mod_sqrt（平方剰余）

`library/number_theory/mod_sqrt.hpp` の `cp::mod_sqrt` は、素数 `p` を法とする平方根を Tonelli–Shanks 法で求める。乱数は使わない。元のソース（`experiments/`）にはなく、ライブラリの拡充として追加した。

## 使い方

`mod_sqrt(a, p)`: `x * x ≡ a (mod p)` を満たす `x`（`0 <= x < p`）を `std::optional<long long>` で返す。なければ空の値を返す。解が 2 つあるとき、どちらを返すかは定めない。

前提: `p` は素数で `p < 2^31`。`a` は負でもよい。計算量: `g` を `p` の最小の平方非剰余として、時間 `O(g log p + log^2 p)`、追加領域 `O(1)`。`g` は小さい（一般化リーマン予想のもとで `O(log^2 p)`）が、この上界は証明していない。手数の定理は `g` を含む形で述べる。

補助関数 `mod_sqrt_pow(x, e, p)` は `x^e mod p` を返す（`0 <= x < p < 2^31`、`e >= 0`）。

## 実装

`p` が奇素数で `a` が 0 でないとき、`a^((p-1)/2) != 1` なら解はない（オイラーの規準）。そうでなければ、`(p - 1) / 2 = q 2^e`（`q` は奇数）とし、平方非剰余 `z` を 2 から順に探す。`r = a^((q+1)/2)`、`t = a^q`、`c = z^q` から始めて、`r^2 = a t`、`t^(2^e) = 1`、`c^(2^e) = -1` を保ったまま `e` を 1 ずつ減らす。`e = 0` で `t = 1` となり、`r` が解である。

## 検証（新方式、`docs/translation.md`）

`verifier/lean_translate.py` がヘッダから `Proofs/Cpp/Gen/ModSqrt.lean` を生成する。`Proofs/Cpp/ModSqrt.lean` で次を証明する。

- `mod_sqrt_correct`: 停止し、`x` を返すときは `0 <= x < p` かつ `x * x ≡ a (mod p)`、空を返すときはどの整数 `x` も `x * x ≡ a` を満たさない。任意の平方非剰余 `g` について、手数は `(g + 6)(bitWidth p + 3) + (bitWidth p + 2)^2` 以下。非剰余の存在（`exists_nonres`）も証明しているので、正しさと停止に仮定は要らない。
- `pow_spec`: `mod_sqrt_pow` の結果と手数。

差分テスト（`tests/diff/mod_sqrt.py`）と C++ のテスト（`tests/mod_sqrt.cpp`、小さい素数での全探索との比較と大きい素数）で翻訳と実装を確かめる。

## 元のソースからの変更

- 元のソースはない（新規）。
