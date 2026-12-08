# xorshift

`cp::Xor64` は 64 bit の Xorshift 乱数生成器である。元の `experiments/library/cpp/random/xorshift.hpp` の `Xor64` から、状態更新 `get()` を取り出した。コンストラクタ `Xor64(s)` は引数をそのまま状態にする（`init_spec`）。

- `get()`: 状態 `s` を `x = s; x ^= x << 7; x ^= x >> 9; s = x` に進め、新しい状態を返す。前提なし（`uint64_t` の全値）。結果は `[0, 2^64)`。状態 0 は 0 のまま（周期を得るには非零の種が必要）。
- 時間と領域: 分岐もループもない定数時間、定数個の局所変数。

## 元のソースからの変更

公開版は構築と状態更新を扱う。整数区間生成2メソッドと浮動小数の3メソッドは原本移植の作業中で、境界を含む C++ 試作を原本と比較した。試作変換器で全メソッドの Lean モデルを生成し、区間指定版の半開区間、状態更新、端点補正を含む絶対誤差の上界を証明した。正規乱数は生成モデル上で、非零の種と標準数学関数の精度条件の下で絶対誤差が `10^-6` 以下になる。平方根の誤差上界は二進64ビットの最近接丸めから導いた。対象ランタイムの対数と余弦の各分岐での精度証明と、正式な翻訳規則への移植が残る。 [原本の再現記録](experiments_findings.md) [検証の進捗](agent/handoff.md)

## 検証（新方式、`docs/translation.md`）

`verifier/lean_translate.py` がヘッダから `Proofs/Cpp/Gen/Xorshift.lean` を生成する（`unsigned long long` は `UInt64` で、シフトと排他的論理和は C++ と同じく 2^64 を法とする）。`Proofs/Cpp/Xorshift.lean` が次を証明する。

- `init_spec`: `Xor64(s)` の状態は `s`。tick 数 1。
- `get_spec`: `get()` は状態を `xnext s`（`x = s ^ (s << 7); x ^ (x >> 9)`）に進め、それを返す。前提なし（全状態）。tick 数 1。
- `xnext_zero`: 状態 0 は 0 のまま。

定理に含めていないこと: 非零の状態が非零のまま続くこと（C++ のテストで確かめる）、`get_int` など元の他のメソッド。差分テスト（`tests/diff/xorshift.py`）と C++ のテスト `tests/xorshift.cpp`（独立に書いた状態更新との照合、状態 0 の固定点、非零状態の持続）で翻訳と実装を確かめる。
