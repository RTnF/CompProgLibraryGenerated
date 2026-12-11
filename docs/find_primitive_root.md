# find_primitive_root（原始根）

`library/number_theory/find_primitive_root.hpp` の `cp::find_primitive_root` は、素数 `p` の最小の原始根を求める。元のソース（`experiments/`）にはなく、ライブラリの拡充として追加した（`convolution.hpp` の `primitive_root_constexpr` は `int` の範囲のコンパイル時計算用である）。

## 使い方

- `find_primitive_root(p)`: `g^0, g^1, ..., g^(p-2)` を `p` で割った余りがすべて異なる最小の `g`（`1 <= g < p`）を `std::uint64_t` で返す。前提: `p` は素数、`p < 2^63`。
- `is_primitive_root(g, p, factors)`: `g` が `p` の原始根かどうか。前提: `1 <= g < p`、`factors` は `p - 1` の素因数の列（重複してもよい）。時間 `O(log^2 p)`。
- `pow_mod_u128(x, e, p)`: `x^e` を `p` で割った余り。前提: `p >= 2`。時間 `O(log e)`。

計算量: `p - 1` の素因数分解（`cp::factorize`）のあと、候補を 1 から順に、1 個あたり `O(log^2 p)` で調べる。調べる個数（= 結果の値）に上界は示していないが、実際には小さい。

## 検証（新方式、`docs/translation.md`）

`verifier/lean_translate.py` がヘッダから `Proofs/Cpp/Gen/FindPrimitiveRoot.lean` を生成する。`Proofs/Cpp/FindPrimitiveRoot.lean` で次を証明する（数学部分は `Proofs/Math/PrimitiveRoot.lean`）。

- `find_primitive_root_spec`: 結果 `r` は `1 <= r < p`。`MRWitnessSet`（`is_prime` と `factorize` の仮定。`docs/is_prime.md`）のもとで、`r` の位数はちょうど `p - 1` であり（`IsPRoot`）、`r` より小さい正の整数は原始根でない。手数は `L` を `p` の2進の桁数として `Kc (p - 1) + 602 + r (2 + 3(L + 1)L)` 以下。第1項は `factorize` の証明済みの上界であり、実際の素因数分解はずっと速い（`docs/factorize.md`）。停止には仮定が要らない。
- `check_spec`、`pow_spec`: 1 個の候補の判定と、べき乗。

証明の要点: すべての素因数 `q` について `g^((p-1)/q) != 1` ならば位数は `p - 1` である（`proot_iff`）。原始根の存在は、有限体の乗法群が巡回群であることによる（`exists_proot`）。

差分テスト（`tests/diff/find_primitive_root.py`）と C++ のテスト（`tests/find_primitive_root.cpp`、位数を直接数える計算との比較）で翻訳と実装を確かめる。

## 元のソースからの変更

- 元のソースはない（新規）。
