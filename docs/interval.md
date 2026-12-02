# interval

`cp::Interval<T = long long>` は半開区間 `[start, end)` で、空の区間かどうかの旗 `is_n` を持つ（3 フィールド `s`, `e`, `is_n`）。元は `experiments/library/cpp/interval/interval.hpp` の `Interval<T>`。

- 前提: `Interval(s, e)` は `s <= e`（`assert`）。`intersection` は 2 つの有効な区間について。
- 計算量: すべて O(1)。
- 入出力: `is >> m` は `s`・`e` を読む（`is_n` は元と同じく更新しない）、`os << m` は `[s, e)` を出力する。入出力は証明の対象外（`unverified_functions`、AGENTS.md の方針）で、C++ テストで確かめる。

## 検証（新方式、`docs/translation.md`）

`verifier/lean_translate.py` がヘッダから `Proofs/Cpp/Gen/Interval.lean` を生成する。`Proofs/Cpp/Interval.lean` が、任意の全順序 `T` について次を証明する（いずれも 1〜2 tick）。

- 構築子 2 種とアクセサ（`start`、`end`、`is_null`、`length = e - s`）の値。
- 既定の `operator<=>` は `(s, e, is_n)` の辞書式順序 `ILt`（`false < true`）に従い、既定の `operator==` は全フィールドの等値を判定する。C++ の三方比較を使うには `T` も三方比較可能であることが必要になる。`!=`、`<`、`>`、`<=`、`>=` は演算子式として使用する。たとえば `a.operator<(b)` と書いていた箇所は `a < b` に置き換える。
- `intersection`: 重なるとき `[max, min)`、重ならないとき `[0, 0)`。

差分テスト（`tests/diff/interval.py`、`T = long long` と `T = int`）と C++ のテスト（`tests/interval.cpp`）で翻訳と実装を確かめる。

## 元のソースからの変更

- フィールドを `struct` の公開メンバーにし、アクセサを `const` にした（元の呼び方はすべて使える）。`constexpr` と入出力演算子は元のまま（2026-12-02 に復元）。名前空間 `cp` に置き、`std::` を修飾した。
