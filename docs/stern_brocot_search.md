# stern_brocot_search（有理数の二分探索）

`library/number_theory/stern_brocot_search.hpp` は、分母と分子が `n` 以下の非負の有理数について、単調な条件の境界を Stern–Brocot 木で求める。元のソース（`experiments/`）にはなく、ライブラリの拡充として追加した。

## 使い方

`cp::stern_brocot_search(n, f)` は `{{a, b}, {c, d}}`（`std::pair` の組）を返す。

- `f(p, q)` は、分数 `p / q` が条件を満たすかどうかを `bool` で返す関数オブジェクトである。条件は単調とする。すなわち、ある分数で成り立てば、それ以下のすべての分数でも成り立つ。
- `a / b` は、条件を満たす最大の分数である。
- `c / d` は、条件を満たさない最小の分数である。すべての分数が条件を満たすときは `1 / 0` を返す。

対象は `0 <= p <= n`、`1 <= q <= n` の分数 `p / q` である。`f` には既約分数だけを渡す。

前提:

- `1 <= n <= 10^18`。
- `f(0, 1)` が成り立つ（この値は呼び出して確かめない）。

計算量: `f` の呼び出しは `O(log n)` 回、ほかの時間も `O(log n)`、追加領域は `O(1)`。

## 実装

隣り合う2つの分数 `a / b` と `c / d`（最初は `0 / 1` と `1 / 0`）を持つ。中間の分数 `(a + c) / (b + d)` で条件を調べ、その結果と同じ側の端を、結果が変わらない限り先へ進める。進める回数は倍々に伸ばした後に二分探索で決める。中間の分数が範囲に収まらなくなれば終わる。

## 検証（新方式、`docs/translation.md`）

`verifier/lean_translate.py` がヘッダから `Proofs/Cpp/Gen/SternBrocotSearch.lean` を生成する。`Proofs/Math/SternBrocotMath.lean` と `Proofs/Cpp/SternBrocotSearch.lean` で次を証明する。

- `search_spec`: 条件 `p` が単調（`Mono`）で `0 / 1` で成り立つとき、結果は `Boundary` を満たす。すなわち、範囲内の分数 `u / v` は、`u / v <= a / b` のとき、かつそのときに限り `p` を満たし、`c / d <= u / v` のとき、かつそのときに限り `p` を満たさない。どちらの端も既約である（`c / d` は `1 / 0` の場合を除く）。手数は、`f` の1回の手数を `cF` として、`2 + 5 (2 ⌊log2 n⌋ + 3) (1 + cF)` 以下である。`f` に渡す分数が既約で範囲内にあることも示す（`Valid`）。

証明の要点:

- `St.gap`: 中間の分数が範囲に収まらなければ、2つの端の間に範囲内の分数はない。
- `grow`: 両端が交互に動くので、`k` 回分の移動のたびに、両端の分母・分子の和の積が `k + 1` 倍以上になる。

差分テスト（`tests/diff/stern_brocot_search.py`）と C++ のテスト（`tests/stern_brocot_search.cpp`、全探索との比較）で翻訳と実装を確かめる。差分テストの関数オブジェクトは `verifier/diff_harness.py` の `difftest::FractionBound` を使う。

## 元のソースからの変更

- 元のソースはない（新規）。
