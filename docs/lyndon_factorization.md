# lyndon_factorization（Lyndon 分解と巡回シフトの最小の開始位置）

`library/string/lyndon_factorization.hpp` は、列の Lyndon 分解と、辞書順で最小の巡回シフトの開始位置を求める。元のソース（`experiments/`）にはなく、ライブラリの拡充として追加した。

## 使い方

どちらの関数も、`std::vector<T>` と `std::string` を受け取る。`T` は `<` で全順序が定まる型とする。

- `lyndon_factorization(s)`: 列 `s` を `s = w_1 w_2 ... w_k` と分けて、各 `w_i` の開始位置を昇順に `std::vector<int>` で返す。`w_1 >= w_2 >= ... >= w_k`（辞書順）であり、各 `w_i` は Lyndon 語（空でなく、自身のどの真の接尾辞よりも小さい列）である。このような分け方は1通りしかない。`s` が空なら空の列を返す。
- `minimal_rotation(s)`: 巡回シフト `s[i, n) + s[0, i)` が辞書順で最小になる `i` のうち最小のものを返す。`s` が空なら `0` を返す。

前提: `n < 2^30`（`n` は `s` の長さ）。計算量: 時間 `O(n)`、追加領域は結果を除いて `O(1)`（`std::string` を渡した場合は `O(n)`）。

## 実装

- `lyndon_factorization`: Duval のアルゴリズム。先頭から、Lyndon 語の繰り返しとその真の接頭辞からなる範囲を伸ばし、伸ばせなくなったら繰り返しの部分を確定する。
- `minimal_rotation`: 2つの開始位置の候補 `i`、`j` を比べ、最初に異なる位置までの開始位置をまとめて候補から外す。

## 検証（新方式、`docs/translation.md`）

`verifier/lean_translate.py` がヘッダから `Proofs/Cpp/Gen/LyndonFactorization.lean` を生成する。`Proofs/Math/LyndonMath.lean` と `Proofs/Cpp/LyndonFactorization.lean` で次を証明する。

- `lyndon_vec_spec`、`lyndon_string_spec`: 結果は、`Fact`（Lyndon 語への広義単調減少な分解）を満たすある分解の語の開始位置である。手数はそれぞれ `2 + 7n`、`3 + 9n` 以下である。
- `rotation_vec_spec`、`rotation_string_spec`: 結果は `IsMinRot`（最小の巡回シフトの、最小の開始位置）を満たす。手数はそれぞれ `2 + 3n`、`3 + 5n` 以下である。

分解が1通りであることは証明していない。

証明の要点:

- `Duval.grow`: 繰り返しの次の要素より大きい要素が現れると、範囲全体が1つの Lyndon 語になる。
- `Duval.bound`: 確定した語より後に続く部分は、その語より大きくならない。
- `RInv.skip`、`min_rot`: 候補から外した開始位置には、より小さい巡回シフトが存在する。

差分テスト（`tests/diff/lyndon_factorization.py`）と C++ のテスト（`tests/lyndon_factorization.cpp`、定義どおりの検査との比較）で翻訳と実装を確かめる。

## 元のソースからの変更

- 元のソースはない（新規）。
