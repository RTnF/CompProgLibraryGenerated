# sieve

`library/number_theory/sieve.hpp` は線形篩による最小素因数表のクラス `cp::Sieve` である。元のソース（`experiments/`）にはなく、ライブラリの拡充として追加した。

## Sieve

- `Sieve(int N)`: `0..N` の表を作る。
- `size()`: `N`。
- `spf(x)`（`2 ≤ x ≤ N`）: `x` の最小素因数。
- `is_prime(x)`（`0 ≤ x ≤ N`）: `x` が素数か。
- `primes()`: `N` 以下の素数を昇順に並べた `vector<int>`。
- `factorize(x)`（`1 ≤ x ≤ N`）: 素因数分解を（素数, 指数）の組の `vector<pair<int, int>>` で、素数の昇順に返す（`x = 1` なら空）。

条件と計算量:

- 前提: `0 ≤ N < 2^31 - 1`。表は `4 (N + 1)` バイト（`N = 10^7` で約 40MB）。
- 計算量: 構築 O(N)、`spf`・`is_prime`・`size` O(1)、`primes` O(π(N))（コピー）、`factorize` O(log x)。

要求仕様の構築計算量は O(N log log N) だったが、O(N log log N) の証明には素数の逆数和の評価（メルテンスの定理）が要るため、各合成数をちょうど 1 回だけ書く線形篩を採用した。より速い O(N) を証明している。実測では `N = 10^7` の構築が約 64ms（ローカル計測。値は Git に含めない）。

## 実装

`i = 2..N` の順に、`spf[i] == 0` なら `i` は素数なので `spf[i] = i` として素数表に加える。続いて素数表の `p` を小さい順に、`p ≤ spf[i]` かつ `p · i ≤ N` の間 `spf[p · i] = p` とする。合成数 `j` は `i = j / minFac(j)` のときに `p = minFac(j)` でちょうど 1 回だけ書かれる。

## 検証（新方式、`docs/translation.md`）

`verifier/lean_translate.py` がヘッダから `Proofs/Cpp/Gen/Sieve.lean` を生成する。

- `Proofs/Math/SieveMath.lean`: 外側のループが `2 ≤ i < I` を処理した後に書かれている添字 `Written I j`（`2 ≤ j` かつ `j < I`、または `j` が合成数で `j / minFac j < I`）、ステップの分解 `written_succ`、`p ≤ minFac i` なら `minFac (p · i) = p`（`minFac_mul`）。
- `Proofs/Cpp/SieveSteps.lean`: 外側の不変条件 `Outer`（`spf[j]` は書かれた `j` で `minFac j`、それ以外で `0`、素数表は `I` 未満の素数）、内側の不変条件 `Inner`、各ステップの補題。手数は表の非零要素数 `phi` をポテンシャルにする。各書き込みは 0 の要素を非零にするので、総書き込み数は `N + 1` 以下。`factorize` の不変条件 `FacInv`（既に取り出した組の積 × 残り = x、素数の昇順、残りの最小素因数はすべての既出の素数より大きい）。
- `Proofs/Cpp/Sieve.lean`: 公開定理。
  - `init_spec`: 構築した表は `Valid`（`2 ≤ j ≤ N` で `spf[j] = minFac j`、`j < 2` で `0`、素数表は `N` 以下の素数の昇順）。手数は `3 + 5 N` 以下。
  - `size_spec`、`spf_spec`、`is_prime_spec`（結果は `decide (Prime x)`）、`primes_spec`。
  - `factorize_spec`: 結果は素因数分解（素数・正の指数・素数の狭義昇順・積が `x`。素因数分解の一意性により一つに決まる）。手数は `2 + 5 · bitWidth x` 以下。

差分テスト（`tests/diff/sieve.py`、`N = 0, 1, 2, 30, 97` の全問い合わせ）と C++ のテスト（`tests/sieve.cpp`、`N ≤ 300` の全問い合わせを試し割りと比較、`N = 10^6` の素数の個数 78498 と抜き取りの分解）で翻訳と実装を確かめる。

## 元のソースからの変更

- 元のソースはない（新規）。
