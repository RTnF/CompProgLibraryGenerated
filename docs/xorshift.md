# xorshift

`cp::Xor64` は 64 bit の Xorshift 乱数生成器である。元の `experiments/library/cpp/random/xorshift.hpp` の `Xor64` の構築子と6メソッドをすべて公開する。各メソッドは1回の抽選ごとに状態を1回進め、時間と追加領域は O(1)。

- `Xor64(s)`: 状態を `s` にする。状態 0 は 0 のまま（周期を得るには非零の種が必要）。
- `get()`: 状態 `s` を `x = s ^ (s << 7); s = x ^ (x >> 9)` に進め、新しい状態を返す。結果は `[0, 2^64)`。前提なし。
- `get_int(mi, ma)`・`get_ll(mi, ma)`: `mi + (抽選値 mod (ma - mi))`。結果は `[mi, ma)`。前提 `mi < ma`（型の全範囲で可）。
- `get_double()`: `抽選値 / 2^64` を `double` に丸めた値。結果は `[0, 1)`。丸めで 1 になる最大付近の抽選値は 1 の直前の値を返す。
- `get_double(lo, hi)`: 有限の `lo < hi` では `lo + unit * (hi - lo)` を `[lo, hi)` に収めた値（`unit` は丸めた `抽選値 / 2^64`。上端以上なら `hi` の直前の値、下端未満なら `lo`）。`hi - lo` がオーバーフローするときは `(1 - unit) * lo + unit * hi`。それ以外の入力（`lo >= hi`、無限大、NaN）は元の式 `lo + unit * (hi - lo)` をそのまま返す。
- `get_normal()`: 2回の抽選 `x`・`y` から Box–Muller 法 `sqrt(-2 log x) * cos(2π y)`。状態 0 では正の無限大。

## 証明（`Proofs/Cpp/Xorshift.lean` ほか）

`verifier/lean_translate.py` がヘッダから `Proofs/Cpp/Gen/Xorshift.lean` を生成する。`unsigned long long` は `UInt64`、`double` は `Proofs/Cpp/Lib/Binary64.lean` の二進64ビットモデル `F64`（`docs/translation.md`）。

- `init_spec`・`get_spec`・`xnext_zero`・`xnext_ne_zero`: 構築と状態更新。非零の状態は非零のまま（状態更新の単射性）。tick 数 1。
- `Spec.get_int`・`Spec.get_ll`（証明は `Proofs/Cpp/XorshiftInterval.lean`）: 型の範囲の `mi < ma` で結果は `mi + 抽選値 mod (ma - mi)`、`[mi, ma)` に入り、状態を1回進める。tick 数 2。
- `Spec.unit`・`Spec.unit_range`・`Spec.unit_error`: `get_double()` は `[0, 1)` に入り、`抽選値 / 2^64` との差は `2^-51` 以下。tick 数 3。
- `Spec.interval`・`Spec.interval_error`: 有限の `lo < hi` で結果は有限かつ `[lo, hi)` に入り、`lo + (抽選値 / 2^64)(hi - lo)` との差は「`hi` とその直前の値の差」と算術誤差（幅が有限なら `(|lo| + 10 (hi - lo)) 2^-53 + 7 · 2^-1075`、幅がオーバーフローするなら `8 · 2^-53 (|lo| + |hi|) + 5 · 2^-1075`）の大きい方以下。`interval_fallback`: それ以外の入力では元の式。`draw_time`: すべての入力で tick 数 7 以下。
- `Spec.normal_error`（証明は `Proofs/Cpp/XorshiftNormal.lean`）: 非零の状態で、前提 `NormalLibmAccuracy` の下、結果は有限で、2つの正確な抽選値 `抽選値 / 2^64` に対する Box–Muller の値との絶対誤差が `10^-6` 以下。状態を2回進め、tick 数 8。`Spec.normal_zero`: 状態 0 では、IEC 60559 の特殊値（`log(0) = -∞`、`sqrt(+∞) = +∞`、`cos(0) = 1`）の下で正の無限大。

前提 `NormalLibmAccuracy`: `[2^-65, 1]` の `x` で `log x` が非正かつ誤差 `60 · 2^-53` 以下、`[0, 8]` の `a` で `cos a` の誤差 `8 · 2^-53` 以下、`sqrt` は最近接丸め（IEC 60559 の要求）。`log` と `cos` の精度は C++ 標準も glibc の文書も保証しない（glibc の表は試験で観測した値）ので、利用者の判断（2026-12-09）で名前付きの前提とした（`docs/trust_policy.md`）。GCC 13.3・glibc 2.39 で116,384件を四倍精度の参照と比べた観測値は、`2^-53` 単位で `log` 約32、`cos` 約0.5。

テスト: `tests/xorshift.cpp` は独立に書いた状態更新、原本の逐語コピーとの比較（原本が定義され範囲内のときはビット一致）、区間の境界（非正規数、隣接値、最大有限値、オーバーフローする幅、空・逆順・無限大・NaN）と、丸めで 1 になる抽選値を ASan/UBSan 付きで調べる。差分テスト `tests/diff/xorshift.py` は生成モデルと C++ の値と状態を `double` のビットまで照合する（`get_normal` は Lean の `Float` 経由で同じ C ライブラリを使う）。

## 元のソースからの変更

原本の不具合を直した（`docs/agent/fixes.md`、原本も同じ修正をした）。直した入力以外では原本と同じ値を返す。

- `get_int`・`get_ll`: 区間幅 `ma - mi` を符号付きで計算していたため、幅が型に収まらない組（例: 最小値と最大値）で符号付きオーバーフロー（未定義動作）だった。幅を符号なしで計算する。
- `get_double()`: 抽選値が `2^64 - 1024` 以上だと `double` への丸めで 1.0 を返していた（コメントの `[0, 1)` に反する）。1 の直前の値を返す。
- `get_double(lo, hi)`: 同じ理由で `hi` を返すことがあり、`hi - lo` がオーバーフローする有限区間では無限大や NaN を返していた。上記の補正をした。
- private な補助関数 `rounded_unit()`（補正前の `抽選値 / 2^64`）を加えた。`get_normal` は原本と同じく補正前の値を使う。
