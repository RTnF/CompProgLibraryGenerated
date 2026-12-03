# prefix_function（接頭辞関数・KMP）

`library/string/prefix_function.hpp` を include して `cp::prefix_function(s)` と `cp::find_all(text, pat)` を呼ぶ。元のソース（`experiments/`）にはなく、ライブラリの拡充として追加した。
`std::string` と `std::vector<T>` のオーバーロードがある。`T` は `==` で比較できる型（差分テストは `int`・`unsigned int`・`long long`・`unsigned long long`）。文字列は NUL を含むバイト列として扱う。

## prefix_function

長さ `n` の結果 `pi` を返す。`pi[i]` は `s[0..i]` の最長の真の border（`s[0..i]` の接頭辞で、長さ `i + 1` 未満かつ接尾辞でもあるもの）の長さ。空入力の結果は空。例: `"aabaaab"` → `{0, 1, 0, 1, 2, 2, 3}`。

## find_all

`text[p .. p + |pat|) == pat` となる位置 `p` をすべて昇順に返す。`pat` が空なら `0..|text|` のすべて。`|pat| > |text|` なら空。例: `find_all("abababa", "aba")` → `{0, 2, 4}`。

## 条件と計算量

- 前提: 長さは `2^30` 未満。
- 時間: `prefix_function` は `O(n)`、`find_all` は `O(|text| + |pat|)`。追加領域は `O(|pat|)`（文字列版は作業用の整数列で `O(|text| + |pat|)`）。

## 実装

`pi[i - 1]` から始めて、`s[k] != s[i]` の間 `k = pi[k - 1]` で border をたどる。`find_all` は同じ遷移で `text` を走査し、`k == |pat|` で出現を記録して `k = pi[k - 1]` に戻る。内側のループの回数は `k` の減少で償却される。

## 検証（新方式、`docs/translation.md`）

`verifier/lean_translate.py` がヘッダから `Proofs/Cpp/Gen/PrefixFunction.lean` を生成する。

- `Proofs/Math/KmpMath.lean`: border（`Border`、`IsPi`）と一致状態（`Match`、`IsState`）の性質。border の border は border（`border_trans`）、短い border は長い border の border（`border_shorter`）、`l + 1` が border ⇔ `l` が border で次の文字が等しい（`border_succ`）、ループ不変条件 `StepInv`・`ScanInv`、出現と一致の対応（`occ_iff`）。
- `Proofs/Cpp/PrefixFunction.lean`:
  - `pf_spec`: 結果の長さは `n`、各 `pi[i]` は最長の真の border（`IsPi`）。手数は `1 + 5n` 以下（ポテンシャル `c + k`）。
  - `find_all_spec`: 結果は出現位置の昇順の列 `occurrences text pat` に等しい。手数は `4 + 5 (n + m)` 以下。
  - `pf_string_spec`（`2 + 7n`）、`find_all_string_spec`（`5 + 7 (n + m)`）: 文字列版は文字の値の列に写してから整数列版を呼ぶ。

差分テスト（`tests/diff/prefix_function.py`）と C++ のテスト（`tests/prefix_function.cpp`、総当たりの border と素朴な検索との比較）で翻訳と実装を確かめる。

## 元のソースからの変更

- 元のソースはない（新規）。
