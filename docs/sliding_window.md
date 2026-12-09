# sliding_window（スライド最小値・最大値）

`library/array/sliding_window.hpp` は、長さ `k` のすべての区間の最小値・最大値を求めるヘッダーである。元のソース（`experiments/`）にはなく、ライブラリの拡充として追加した。

## slide_min / slide_max

`cp::slide_min(const std::vector<T> &a, int k)` と `cp::slide_max(a, k)` は、長さ `n - k + 1` の `std::vector<T>` を返す。

- `slide_min(a, k)[i]` は区間 `a[i, i + k)` の最小値: 区間の要素で、区間のどの要素もそれより小さくないもの。
- `slide_max(a, k)[i]` は区間 `a[i, i + k)` の最大値: 区間の要素で、区間のどの要素よりも小さくないもの。
- `T` は狭義弱順序 `<` を持てばよい（全順序でなくてよい）。同値な要素が複数あるときは、そのうちのどれか 1 つを返す。

例: `a = {3, 1, 4, 1, 5}`、`k = 2` なら `slide_min = {1, 1, 1, 1}`、`slide_max = {3, 4, 4, 5}`。

前提: `1 ≤ k ≤ n = |a| < 2^30`。

計算量: 時間 O(n)、追加領域 O(n)。

## 実装

添字の単調キュー `q[h, t)` を配列で持つ（値は狭義単調増加）。各 `i` について次を行う。

1. 末尾の要素の値が `a[i]` より小さくない間、末尾を取り除く。
2. `i` を末尾に追加する。
3. 先頭が区間から外れていれば（`q[h] ≤ i - k`）取り除く。
4. `i ≥ k - 1` なら先頭の値を結果に追加する。

`slide_max` は比較を逆向きにしたもの。

## 検証（新方式、`docs/translation.md`）

`verifier/lean_translate.py` がヘッダから `Proofs/Cpp/Gen/SlidingWindow.lean` を生成する。

- `Proofs/Cpp/SlidingWindow.lean`:
  - `QInv`: `a[0, i)` を処理した後のキューの性質。
    - 添字と値が狭義単調増加。
    - すべて区間 `[i - k, i)` の中にある。
    - 区間のどの要素 `a[j]` についても、`j` 以降のキューの要素 `x` で `¬ a[j] < a[q[x]]` となるものがある。
  - `PInv`: 末尾を取り除いている途中の性質。取り除いた要素は `a[i]` より小さくないので、区間の要素はキューの残りか `a[i]` で押さえられる（`pinv_pop`）。
  - `push_qinv`・`drop_qinv`・`front_min`: 追加、先頭の除去、先頭が最小値であること。
  - `slide_min_spec`: 結果の長さは `n - k + 1`、各要素は区間の最小値（`MinAt`）、手数は `1 + 5n` 以下（ポテンシャル `t - h` で、取り除く回数の合計が追加の回数以下）。
  - `slide_max_spec`: `slide_max` は逆向きの順序での `slide_min` と定義上一致し（`slide_max_eq`、`rfl`）、逆向きの順序も狭義弱順序（`strictWeak_rev`）。各要素は区間の最大値（`MaxAt`）。

差分テスト（`tests/diff/sliding_window.py`、`T = int, long long, unsigned long long`）と C++ のテスト（`tests/sliding_window.cpp`）で、翻訳と実装を確かめる。

- 差分テスト: 長さ 30 以下の乱択の列。等しい値と型の端の値を多く含める。
- C++ のテスト: 長さ 30 以下の乱択の列で素朴な計算と比べる。比較が第 1 成分だけの組（全順序でない狭義弱順序）では、返す値が区間の要素であることも確かめる。長さ `2^20` の列。

## 元のソースからの変更

- 元のソースはない（新規）。
