# iroot（整数の平方根・k 乗根）

`library/number_theory/iroot.hpp` は 64 ビット符号なし整数の平方根と `k` 乗根の切り捨てのヘッダーである。元のソース（`experiments/`）にはなく、ライブラリの拡充として追加した。

## isqrt

`cp::isqrt(unsigned long long n)` は `⌊√n⌋` を返す。

- 結果 `r` は `r² ≤ n < (r + 1)²` を満たす。
- 前提: なし（`0 ≤ n < 2^64`）。
- 計算量: 時間 O(log n)（32 回の二分探索）。

## iroot

`cp::iroot(unsigned long long n, int k)` は `⌊n^(1/k)⌋` を返す。

- 結果 `r` は `r^k ≤ n < (r + 1)^k` を満たす。
- `k = 1` なら `n`、`k ≥ 64` なら `n = 0` のとき 0、それ以外は 1。
- 前提: `1 ≤ k`（`int` の範囲）。
- 計算量: `2 ≤ k < 64` で時間 O(k log n)（32 回の二分探索、各回 O(k)）。それ以外は O(1)。

例: `isqrt(10) = 3`、`iroot(1000, 3) = 10`、`iroot(999, 3) = 9`、`iroot(2^64 - 1, 2) = 2^32 - 1`。

## iroot_le

`cp::iroot_le(r, k, n)` は `r^k ≤ n` かどうかを、64 ビットで桁あふれさせずに返す補助関数で、公開宣言に含める。積が `n` を超えると分かった時点で止める。前提 `1 ≤ k`。時間 O(k)。

## 実装

浮動小数の初期値を使わず、整数演算だけで二分探索する。`lo^k ≤ n < hi^k` を保ち、`lo = 0`、`hi = 2^32` から始める（`k ≥ 2` なら `(2^32)^k ≥ 2^64 > n`）。`isqrt` では `mid < 2^32` なので `mid * mid` は桁あふれしない。`iroot_le` は `p ≤ ⌊n / r⌋` のときだけ `p *= r` とする。

## 検証（新方式、`docs/translation.md`）

`verifier/lean_translate.py` がヘッダから `Proofs/Cpp/Gen/Iroot.lean` を生成する。`unsigned long long` は `UInt64` に翻訳され、各演算が桁あふれしないことを `toNat` で示す。

- `Proofs/Cpp/Iroot.lean`:
  - `phi`: 二分探索の残りの半減回数（`Nat.log2` による）。区間の幅が半分以下になると 1 減り（`phi_step`）、最初は 32 以下（`phi_le`）。
  - `isqrt_spec`: `r² ≤ n < (r + 1)²`、手数 34 以下。
  - `iroot_le_spec`: 結果は `r^k ≤ n` と同値、手数 `k + 2` 以下。
  - `iroot_spec`: `r^k ≤ n < (r + 1)^k`、手数 `2 + 32 (k + 3)` 以下。

差分テスト（`tests/diff/iroot.py`）と C++ のテスト（`tests/iroot.cpp`）で、翻訳と実装を確かめる。

- 差分テスト: `r^k` と `r^k - 1` の境界、`2^64 - 1` などの端、乱択の値。`k = 1, …, 1000`。
- C++ のテスト: `k = 1, …, 70` で境界の値と乱択の値を `unsigned __int128` で確かめる。`k = 10^9`。

## 元のソースからの変更

- 元のソースはない（新規）。
