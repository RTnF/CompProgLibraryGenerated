# discrete_log（離散対数）

`library/number_theory/discrete_log.hpp` を include して `cp::discrete_log(x, y, m)` を呼ぶ。元のソース（`experiments/`）にはなく、ライブラリの拡充として追加した。

## discrete_log

`x^k ≡ y (mod m)` となる最小の `k ≥ 0` を返す。なければ `-1`。`0^0 = 1` とする（`y ≡ 1` なら `0`）。`x` と `m` は互いに素でなくてよい。例: `discrete_log(2, 3, 5) = 3`、`discrete_log(2, 0, 2^30) = 30`、`discrete_log(2, 3, 4) = -1`、`discrete_log(5, 1, 1) = 0`。

内部の部品:

- `discrete_log_pow(x, e, m)`: `x^e mod m`（繰り返し二乗法）。
- `discrete_log_giant(baby, x, y, m, s, p)`: giant step。`baby` は `(y x^j mod m) · 2^16 + j`（`0 ≤ j < s`）を整列した表、`p = x^32 mod m`。32 より大きい最小の解か `-1` を返す。

## 条件と計算量

- 前提: `0 ≤ x`、`0 ≤ y`、`1 ≤ m < 2^31`。
- 時間: `O(√m log m)`（表の整列と、giant step ごとの二分探索）。追加領域 `O(√m)`。

## 実装

1. `x`、`y` を `m` で割った余りにし、`k = 0, 1, …, 32` を直接試す。
2. `s = ⌈√m⌉` を求め、`j < s` について `(y x^j mod m) · 2^16 + j` を並べて整列する（`s ≤ 46341 < 2^16` なので値と `j` を 1 つの整数に詰められる）。
3. `i = 1, …, s` について `g = x^(32 + i s) mod m` を求め、`std::lower_bound` で値が `g` の要素のうち `j` が最大のものを探す。最初に見つかった `i` で `k = 32 + i s - j` を 1 回の冪乗で確かめ、合えば `k`、合わなければ `-1` を返す。どの `i` でも見つからなければ `-1`。

互いに素でない場合の扱い: `m < 2^31` なので、`a ≥ 32` では `x^a mod m` が周期的になる（周期 `P ≤ m`）。周期部分では `x^(a+t) ≡ x^(b+t)` から `x^a ≡ x^b` が従う（打ち消し）。解があれば、表との一致はすべて解を与え、最小解は最初の一致の最大の `j` から得られる。一致しても冪乗の確かめで外れる場合は、解がない。

## 検証（新方式、`docs/translation.md`）

`verifier/lean_translate.py` がヘッダから `Proofs/Cpp/Gen/DiscreteLog.lean` を生成する。

- `Proofs/Math/DiscreteLogMath.lean`:
  - `periodic`: `m < 2^31` なら `a ≥ 32` で `x^(a+P) ≡ x^a (mod m)`、`1 ≤ P ≤ m`。
    - `gcd(m, x^k)` は `k` について割り切りの鎖で、変化するたびに 2 倍以上になるので、`k ≤ 31` で止まる。
    - `m' = m / gcd(m, x^32)` は `x` と互いに素になり、オイラーの定理 `x^φ(m') ≡ 1 (mod m')` から周期 `P = φ(m')` を得る。
  - そこから次の補題を示す。
    - 打ち消し（`perI_cancel`）と、1 周期内の解（`perI_first`）。
    - `k - 32 ∈ [1, s^2]` を `i s - j`（`1 ≤ i ≤ s`、`0 ≤ j < s`）に分ける `decomp`。
    - giant step の 3 つの性質:
      - `giant_sol`: 解があれば一致は解を与える。
      - `giant_exists`: 解があれば一致がある。
      - `giant_min`: 最初の一致の最大の `j` が最小解になる。
- `Proofs/Cpp/DiscreteLog.lean`:
  - `pow_spec`: 結果は `x^e mod m`、手数は `bitWidth e + 2`。
  - `lb_props` と `table_lookup`: 狭義単調な表に対する `std::lower_bound` の性質。値 `g` の要素がある場合だけ条件が成り立ち、そのとき最大の `j` を返す。
  - `giant_spec`: 結果は 32 より大きい最小解か、解がなければ `-1`。手数は `54 + s(log2 s + 2)` 以下。
  - `discrete_log_spec` と `discrete_log_correct`: 結果は最小の `k`（`x^k mod m = y mod m`）か `-1`。手数は `88 + B(2 bitWidth B + 4)` 以下（`B = ⌊√m⌋ + 1`）。

差分テスト（`tests/diff/discrete_log.py`）と C++ のテスト（`tests/discrete_log.cpp`）で、翻訳と実装を確かめる。

- 差分テスト: `m ≤ 12` の全組、乱択、`10^6` までの法、内部部品（`2^31` 付近はモデルの評価が重いので C++ のテストで確かめる）。
- C++ のテスト: `m ≤ 60` の全組と乱択 3000 件を素朴な探索と比べる。`2^31` 付近では冪乗で確かめる。

## 元のソースからの変更

- 元のソースはない（新規）。
