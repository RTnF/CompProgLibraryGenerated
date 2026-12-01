# convolution

`library/fps/convolution.hpp` は数論変換（NTT）による畳み込みで、原本は `experiments/library/cpp/fps/convolution.hpp`（AtCoder Library の `convolution` と同じ構成）。`mint` は法 `m` の剰余型（公開版では `cp::ModInt<m>`、`library/modint/modint.hpp`）。

| 呼び出し | 結果 | 時間 |
| --- | --- | --- |
| `pow_mod_constexpr(x, n, m)` | `x^n mod m`（`[0, m)`） | `O(log n)` |
| `primitive_root_constexpr(m)` / `primitive_root<m>` | 素数 `m` の最小の原始根 | `O(m)`（コンパイル時） |
| `countr_zero_constexpr(n)` | `n` の末尾の 0 ビットの数 | `O(log n)` |
| `fft_info<mint>` | 1 の冪根と回転因子の表 | `O(log m)` |
| `butterfly(a)` | `a`（長さ `2^h`）を、原始 `2^h` 乗根 `ω` のビット反転順の冪での値の列にする | `O(2^h h)` |
| `butterfly_inv(a)` | `butterfly` の逆変換の `2^h` 倍 | `O(2^h h)` |
| `convolution_naive(a, b)` | 畳み込み `c[k] = Σ a[i] b[k-i]`（長さ `n + m - 1`） | `O(nm)` |
| `convolution_fft(a, b)` | 同じ（NTT） | `O((n+m) log(n+m))` |
| `convolution(a&&, b&&)` | 空なら空、`min(n, m) ≤ 60` なら `convolution_naive`、それ以外は `convolution_fft` | 同上 |
| `convolution<mod, T>(a, b)` | `T` の列を `ModInt<mod>` に変換して畳み込み、各項の `[0, mod)` の代表を `T` で返す | 同上 |
| `convolution_ll(a, b)` | `long long` の列の畳み込み（3 つの法の結果を中国剰余定理で復元） | 同上 |

前提: `m` は素数で `m < 2^31`（`fft_info`・`butterfly`・`butterfly_inv`・畳み込み）。変換長 `z = bit_ceil(n + m - 1)` が `m - 1` を割り切る（C++ が `assert` する。`998244353` なら `n + m - 1 ≤ 2^23`）。`butterfly`・`butterfly_inv` の長さは `2^h`（`2^h | m - 1`）。`convolution_naive`・`convolution_fft` は両方の列が空でない。`convolution_ll` は `n + m - 1 ≤ 2^24` で、真の畳み込みの各項が `long long` に収まる。`countr_zero_constexpr` は `n ≠ 0`。

## 検証

C++ ソースを生成モデル `Proofs/Cpp/Gen/Convolution.lean` に翻訳し、`Proofs/Cpp/Convolution/` で証明した。公開定理は `Proofs/Cpp/Convolution.lean`（`Proofs.Cpp.Convolution.Spec.*`、関数ごとに1つ）。`mint = cp::ModInt<m>` の各演算は modint の生成モデルの値（`ModIntOps.lean`）で、剰余 `z : ZMod m` に対する加減乗の対応を `ModZ.lean` で示した。

- `pow_mod_constexpr`・`countr_zero_constexpr`・`primitive_root_constexpr`: 値と停止。原始根は最小であることも示した（`Proofs/Math/PrimitiveRoot.lean`）。
- `fft_info`: `root[i]`・`iroot[i]` が `g^((m-1)/2^i)` とその逆元、`rate2`・`rate3`（とその逆）が回転因子の更新に必要な値になる（`Info.lean`、`Twiddle.lean`）。
- `butterfly`: 基数 2・4 の段（64 ビットの遅延剰余を含む）ごとに、各ブロックが部分多項式の値を持つという不変条件（`Proofs/Math/NttMath.lean`）を保ち、結果の `s` 番目が `a` の多項式の `ω^{rev(s)}` での値になる。`butterfly_inv` は逆向きの段で、`y^{2^h} = 1` を満たす全 `y` で結果の多項式が入力の値の `2^h` 倍を再現する。
- `convolution_fft`: 両方の変換の積を逆変換すると、`ω` の位数がちょうど `2^h` であること（相異なる `2^h` 点）と次数 `< 2^h` の多項式の一意性から、各係数が畳み込みの `2^h` 倍になり、`z^{-1}` を掛けて畳み込みを得る。`convolution_naive` は処理した `(i, j)` の組の部分和の不変条件で示した。
- `convolution<mod, T>`: 任意の `T`（`ModInt` への変換が `[0, mod)` の値を作るもの）で、結果が変換後の剰余の畳み込みの代表。
- `convolution_ll`: 3 つの法（素数性は試し割りの平衡木の証明書、`Primes.lean`）の結果から、CRT の和 `X ≡ r (mod M)` と `0 ≤ X < 3M` で `X = r + kM`（`k ∈ {0,1,2,3}`）を示し、`diff % 5` から `k` を復元する ACL の表（`offset_table`）を `k` と `2^64` の倍数の有限個の場合で確かめ、結果が真の値 `r` になることを示した（`ConvLL.lean`）。
- 手数はすべて上の時間のオーダーの式で抑えた（`primitive_root` の `O(m)` はコンパイル時の計算をモデルが実行時に数えたもの）。C++ では原本との比較（`tests/test_convolution_original.py`）、素朴な畳み込みとの比較（`tests/convolution.cpp`）、生成モデルとの差分（`tests/diff/convolution.py`）を確かめる。

## 元のソースからの変更

- `countr_zero_constexpr` のビット判定を `n & (1 << x)` から `(n >> x) & 1u` にした（原本は第 31 ビットで `int` の符号付きオーバーフロー。`docs/agent/fixes.md`）。
- `fft_info` の `divs[cnt++] = ...` を代入と加算の2文に分けた（結果は同じ）。
- 原本が埋め込んでいた `safe_mod`・`inv_gcd`（AtCoder Library と同じ）を、同じ関数の公開部品 `library/number_theory/safe_mod.hpp`・`inv_gcd.hpp` の include にした。原本の `ll`・`ull`（テンプレートで `int64_t`・`uint64_t`）を `std::int64_t`・`std::uint64_t` と書いた（型は同じ）。
- 名前空間 `cp` に置き、`std::` を修飾した。API・テンプレート引数・オーバーロード・機能はすべて元のまま。
