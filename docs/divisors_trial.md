# divisors_trial（試し割りによる約数列挙）

`library/number_theory/divisors_trial.hpp` の関数 `cp::divisors_trial(n)` は、`n` の約数を昇順に返す。元のソース（`experiments/`）にはなく、ライブラリの拡充として追加した。`factorize.hpp` の `cp::divisors`（Pollard の ρ 法で素因数分解してから列挙、証明した手数は `O(n)`）と違い、手数 `O(√n)` を証明している。大きな `n` で約数の個数が少ないときは `cp::divisors` の方が速い。

## divisors_trial

- `divisors_trial(n)`: `n` の正の約数すべてを昇順に並べた `std::vector<long long>`。

条件と計算量:

- 前提: `1 ≤ n < 2^62`。
- 計算量: `O(√n)`。

## 実装

`d = 1, 2, …` を `d² ≤ n` の間調べ、`d` が約数なら小さい側の列に `d`、`d ≠ n / d` なら大きい側の列に `n / d` を加える。最後に大きい側の列を逆順にして後ろにつなぐ。

## 検証（新方式、`docs/translation.md`）

`verifier/lean_translate.py` がヘッダから `Proofs/Cpp/Gen/DivisorsTrial.lean` を生成する。

- `Proofs/Math/DivisorsMath.lean`: `k` 以下の約数の列 `small n k` と、その相方 `n / x`（`x ≠ n / x`）の列 `large n k`。`k² ≤ n < (k+1)²` のとき `small ++ reverse large` はちょうど `n` の約数で（`result_mem`）、狭義増加（`result_sorted`）。
- `Proofs/Cpp/DivisorsTrial.lean`: `divisors_trial_spec`: 戻り値は `small n ⌊√n⌋ ++ reverse (large n ⌊√n⌋)`。`divisors_trial_result`: それが `n` の約数全体を狭義増加に並べたもの。手数は `9 + 7⌊√n⌋` 以下。

差分テスト（`tests/diff/divisors_trial.py`）と C++ のテスト（`tests/divisors_trial.cpp`、`n ≤ 3000` の総当たりと大きな素数）で翻訳と実装を確かめる。

## 元のソースからの変更

- 元のソースはない（新規）。
