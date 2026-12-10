# slope_trick（Slope Trick）

`library/array/slope_trick.hpp` の `cp::SlopeTrick<T>` は、区分線形の凸関数 `f` を、傾きが 1 変わる点（折れ点）の 2 本のヒープで管理する。`dp[i + 1][x] = min dp[i][y] + |x - a|` の形の DP に使う。元のソース（`experiments/`）にはなく、ライブラリの拡充として追加した。

## 使い方

構築直後は `f = 0` である。

| 関数 | 内容 |
|---|---|
| `min()` | `f` の最小値 |
| `argmin_left()`、`argmin_right()` | `f` が最小になる区間の左端、右端（`std::optional<T>`。その側に限りがなければ `std::nullopt`） |
| `add_all(a)` | `f(x) += a` |
| `add_plus(a)`、`add_minus(a)`、`add_abs(a)` | `f(x) += max(0, x - a)`、`max(0, a - x)`、`\|x - a\|` |
| `clear_right()` | `f(x)` を `y ≤ x` での `f(y)` の最小値にする（左からの累積最小値） |
| `clear_left()` | `f(x)` を `y ≥ x` での `f(y)` の最小値にする（右からの累積最小値） |
| `shift(a)` | `f(x)` を `f(x - a)` にする（グラフを右へ `a` 動かす） |
| `slide(a, b)` | `f(x)` を `x - b ≤ y ≤ x - a` での `f(y)` の最小値にする（`a ≤ b`） |

前提: `T` は加減算と比較のできる数（`int`、`long long` など）で、折れ点と途中の値が `T` に収まること。計算量は、折れ点の数を `n` として `add_plus`・`add_minus`・`add_abs` が `O(log n)`、他は `O(1)`（`clear_left`・`clear_right` では、これに捨てた折れ点の解放が加わる）。追加領域 `O(n)`。

例: 数列を広義単調増加にする最小コスト（変更量の和）は、各 `a` について `clear_right(); add_abs(a);` としたあとの `min()` である。

## 実装

最小点の左の折れ点を最大ヒープ、右の折れ点を最小ヒープに入れる。それぞれに全体への加算値（`shift_left_`、`shift_right_`）を持たせる。`add_plus(a)` は `a` を左に入れてから左の最大値を右へ移し、`add_minus(a)` はその逆を行う。

## 検証（新方式、`docs/translation.md`）

`verifier/lean_translate.py` がヘッダから `Proofs/Cpp/Gen/SlopeTrick.lean` を生成する。`Proofs/Cpp/SlopeTrick.lean` では、`T` を全順序のついた可換群（順序が加法と両立する）として次を証明する。

- オブジェクトの表す関数 `F S x` は、最小値に、左の折れ点 `l` ごとの `max(l - x, 0)` と右の折れ点 `r` ごとの `max(x - r, 0)` を加えたもの。不変条件 `WF` は「左の折れ点はどの右の折れ点以下でもある」。
- `init_spec`・`add_all_spec`・`add_plus_spec`・`add_minus_spec`・`add_abs_spec`・`shift_spec`: 操作後の `F` は、操作前の `F` から表のとおりに変わる。
- `clear_right_spec`・`clear_left_spec`・`slide_spec`: 操作後の `F` は、表の範囲での最小値である（`MinOver`。最小値をとる点が範囲の中にあることも示す）。
- `min_spec`: 結果は `F` の最小値。`min_iff` と `argmin_left_spec`・`argmin_right_spec` をあわせて、最小になる点の全体が `argmin_left()` 以上 `argmin_right()` 以下の範囲に一致する。
- 手数: `add_plus`・`add_minus` は折れ点の数 `n` に対して `5 + 3 log2(n + 1)` 以下、`add_abs` は `11 + 6 log2(n + 2)` 以下、他は 2 以下。

差分テスト（`tests/diff/slope_trick.py`）と C++ のテスト（`tests/slope_trick.cpp`、整数点での値を直接計算した関数との比較）で翻訳と実装を確かめる。

## 元のソースからの変更

- 元のソースはない（新規）。
