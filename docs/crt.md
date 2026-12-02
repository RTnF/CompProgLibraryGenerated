# crt

`library/number_theory/crt.hpp` は中国剰余定理（AtCoder Library の `crt` と同じ契約）のヘッダーである。元のソース（`experiments/`）にはなく、ライブラリの拡充として追加した。依存部品は `inv_gcd` と `safe_mod`。

## crt

`cp::crt(const std::vector<long long> &r, const std::vector<long long> &m)` は `std::pair<long long, long long>` を返す。

- 連立合同式 `x ≡ r[i] (mod m[i])`（`0 ≤ i < n`）に解があれば `(y, z)` を返す。`z = lcm(m)`、`0 ≤ y < z` で、解はちょうど `x ≡ y (mod z)` を満たす `x`。`n = 0` なら `(0, 1)`。
- 解がなければ `(0, 0)`。
- 前提: `r.size() == m.size()`、すべての `m[i] ≥ 1`、`lcm(m) < 2^63`、`n < 2^31`。`r[i]` は `long long` の任意の値でよい。
- 計算量: 時間 O(n log lcm(m))、追加領域 O(1)。

実装は ACL と同じで、合同式を 1 本ずつ併合する。法の大きい方を `m0` に交換し、`m1 | m0` なら剰余の一致を調べる。そうでなければ `inv_gcd(m0, m1)` で `g = gcd(m0, m1)` と `im · m0 ≡ g (mod m1)` を求め、`x = ((r1 - r0) / g % u1) · im % u1`（`u1 = m1 / g`）として `r0 + x · m0` を新しい剰余にする。`|x| < u1` と `u1² ≤ lcm` から途中の値は `long long` に収まる。ACL の `std::tie` と `std::swap` は、翻訳器が扱える `pair` の分解と一時変数の交換に書き換えた。

## 検証（新方式、`docs/translation.md`）

`verifier/lean_translate.py` がヘッダから `Proofs/Cpp/Gen/Crt.lean` を生成する（`inv_gcd`、`safe_mod` の生成モデルを import）。

- `Proofs/Math/CrtMath.lean`: 1 回の併合。`merge_dvd`（`M1 | M0` の場合）と `merge_gen`（一般の場合。`g ∤ R1 - R0` なら解なし、そうでなければ C++ の値 `r` が `0 ≤ r < M0 · u1 = lcm(M0, M1)` を満たし、2 本の合同式は `x ≡ r (mod lcm)` と同値）。整数の除算は C++ と同じ 0 方向への切り捨て（`Int.tdiv`/`Int.tmod`）で扱う。
- `Proofs/Cpp/Crt.lean`: ループの不変条件 `Good`（先頭 `i` 本の解は `x ≡ r0 (mod m0)`、`m0` はそれらの lcm、`0 ≤ r0 < m0`）、交換の両方向をまとめた `step`、`inv_gcd_spec` と `safe_mod_spec` の呼び出し。公開定理 `crt_spec` は次を示す。
  - 結果が `(0, 0)` で解がない。または `z = lcm(m)`、`0 ≤ y < z`、すべての `x` について「すべての合同式を満たす」と「`z | x - y`」が同値。
  - 手数は `1 + n (8 + 2 · bitWidth lcm(m))` 以下。

差分テスト（`tests/diff/crt.py`、小さい法の乱数系と lcm が `2^63` 未満の大きな互いに素な法）と C++ のテスト（`tests/crt.cpp`、法 6 以下・3 本以下の全系と小さい法の乱数系を `[0, lcm)` の全探索と比較、大きな法の結果の検算）で翻訳と実装を確かめる。

## 元のソースからの変更

- 元のソースはない（新規。ACL の `crt` の書き換え）。
