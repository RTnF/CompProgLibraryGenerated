# manacher（回文半径）

`library/string/manacher.hpp` を include して `cp::manacher(s)` を呼ぶ。元のソース（`experiments/`）にはなく、ライブラリの拡充として追加した。`std::string` と `std::vector<T>` のオーバーロードがある。`T` は `==` で比較できる型。

## manacher

長さ `n ≥ 1` の列に対し長さ `2n − 1` の配列 `L` を返す（空の列なら空）。`L[i]` は、`i` が偶数なら文字 `i / 2` を、奇数なら文字 `i / 2` と `i / 2 + 1` の間を中心とする最長の回文の長さ。例: `{1, -2, 1, 1, -2, 1}` → `{1, 0, 3, 0, 1, 6, 1, 0, 3, 0, 1}`。

条件と計算量:

- 前提: `n < 2^29`。
- 時間 `O(n)`、追加領域 `O(n)`。

## 実装

文字の間に区切りを挟んだ長さ `2n − 1` の列（区切りどうしは常に等しい）で、奇数長の Manacher 法を 1 回行う。右端が最も遠い回文（中心 `c`、右端 `r`）の内側では、鏡映の位置の半径から始める。

## 検証（新方式、`docs/translation.md`）

`verifier/lean_translate.py` がヘッダから `Proofs/Cpp/Gen/Manacher.lean` を生成する。

- `Proofs/Math/ManacherMath.lean`:
  - 位置の同値関係 `E`（同値関係であること）、半径 `P`、最大半径 `IsRad`。
  - 鏡映で半径が引き継がれる（`mirror_init`）。鏡映の半径が右端の手前で止まればちょうど同じ（`mirror_exact`）。
  - 区切り付きの半径と元の列の回文の対応（`pal_iff`、`answer`）。
- `Proofs/Cpp/Manacher.lean`:
  - `manacher_spec`: 各中心で、返す長さの回文が存在し、同じ中心のどの回文もそれより長くない（`PalAt`）。手数は `1 + 14n` 以下。
    - 計算量は、伸びた回数が右端 `r` の増加分以下であることによる（`kInit_ok`）。
  - `manacher_string_spec`: 文字列版。

差分テスト（`tests/diff/manacher.py`）と C++ のテスト（`tests/manacher.cpp`、総当たりとの比較）で翻訳と実装を確かめる。

## 元のソースからの変更

- 元のソースはない（新規）。
