# euler_phi（オイラー関数）

`library/number_theory/euler_phi.hpp` の関数 `cp::euler_phi(n)` は、オイラー関数 `φ(n)`（`1 ≤ k ≤ n` で `n` と互いに素な `k` の数）を返す。元のソース（`experiments/`）にはなく、ライブラリの拡充として追加した。

## euler_phi

- `euler_phi(n)`: `φ(n)`。

条件と計算量:

- 前提: `1 ≤ n < 2^62`。
- 計算量: `O(√n)`。

## 実装

`p = 2, 3, …` を `p² ≤ m`（`m` は素因数を除いた残り）の間調べ、`p` が `m` を割るなら `res -= res / p` として `m` から `p` を除き切る。最後に `m > 1` なら残りの素因数 `m` について同じ操作をする。

## 検証（新方式、`docs/translation.md`）

`verifier/lean_translate.py` がヘッダから `Proofs/Cpp/Gen/EulerPhi.lean` を生成する。

- `Proofs/Math/PhiMath.lean`: ループの不変条件 `PhiInv n m p res`（処理済みの部分 `A = n / m` と `m` は互いに素、`m` の素因数はすべて `p` 以上、`res = φ(A) · m`）。割り切れる `p` は素数（`phi_prime`）、`p` を除き切る段（`phi_div`）、ループ後に `m` は `1` か素数（`phi_end`）。Mathlib の `Nat.totient` の乗法性と素数べきの値を使う。
- `Proofs/Cpp/EulerPhi.lean`: `euler_phi_spec`: 戻り値は `Nat.totient n`。手数は `5 + 2⌊√n⌋ + 2⌊log₂ n⌋` 以下。

差分テスト（`tests/diff/euler_phi.py`）と C++ のテスト（`tests/euler_phi.cpp`、`n ≤ 3000` の総当たりと大きな素数・2 のべき）で翻訳と実装を確かめる。

## 元のソースからの変更

- 元のソースはない（新規）。
