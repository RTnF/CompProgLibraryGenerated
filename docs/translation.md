# C++ から Lean への翻訳（新方式）

`docs/redesign_2026-11.md` の対応層である。公開ヘッダの C++ を、意味論を一度だけ定めた制限構文として読み、`verifier/lean_translate.py` が Lean の関数へ機械的に翻訳する。翻訳結果（`Proofs/Cpp/Gen/*.lean`）について、部品ごとの証明（`Proofs/Cpp/*.lean`）が正しさと計算量のオーダーを示す。C++ を文ごとに記号実行する証明は作らない。

## 意味論（`Proofs/Cpp/Prelude.lean`）

- 関数は `Proofs.Cpp.M := StateT Nat Option` の値になる。状態は tick 数、`none` は「正常に戻らない」（`assert` の失敗、`while` ループや再帰が `Cpp.fuel = 2^64` 回を超えること）を表す。正しさの定理は結果が `some` であることを含むので、停止も示す。
- 整数型（`int`、`long long` など符号付き）は `Int`。部品ごとに「入力と途中の値が型の範囲に収まる」を前提として一度述べ、各演算の範囲は証明しない。`/` と `%` は 0 方向への丸め（`Int.tdiv`/`Int.tmod`）、`&`・`|`・`^` は 2 の補数（Mathlib の `Int.land` などと同じ定義）、`<<` は `2^b` 倍、`>>` は算術シフト。
- 符号なし 32/64 bit 型（`unsigned`、`unsigned long long`、`std::uint64_t`、`size_t` など）は `UInt32`/`UInt64` で、折り返しを含めて C++ と同じ意味になる。符号付き・符号なしが混ざる演算は、翻訳器が C++ の通常の算術変換（幅と符号から共通の型を決める）を自分の型付けで再現し、明示的な変換を挟む（符号付き → 符号なしは `UInt64.ofInt` で 2^64 を法とする値、符号なし → 符号付きは、変換先が広ければ値のまま、同じ幅以下なら 2^w を法とした 2 の補数での値 `Cpp.toSigned w`（C++23 [conv.integral]）。`unsigned __int128` は 2^127 未満で使う前提で整数として扱う。`v.size()` は `Int`（非負）で、Clang が挿入する暗黙の `size_t` への変換は使わない。
- `bool` は `Bool`、`std::vector<X>` は `Array X`、`std::pair<A, B>` は `A × B`。
- テンプレート引数 `T` は Lean の型変数になり、使った演算だけを型クラス引数として要求する（`+` → `[Add T]`、`<` → `[LT T] [DecidableLT T]`、`T s = 0` → `[Zero T]`、整数から `T` への変換 → `[IntCast T]`、要素の読み出しと値初期化 → `[Inhabited T]`。2 つの型引数 `S`、`T` の間の `a < b` → `[Cpp.HLt S T]`、`T` から `S` への暗黙の変換 → `[Cpp.Conv T S]`（`T` から整数型への変換も `[Cpp.Conv T Int]` など）。同じ型では `LT` と恒等写像が既定のインスタンス）。静的メンバーだけを使う型引数 `P`（ポリシー）の呼び出し `P::f(args)` は、関数に明示的な引数 `P : cp.<関数>.Policy_P ...`（使われた静的メンバーをフィールドに持つ構造体。引数と結果の型は使われ方から決める）を加え、そのフィールドの呼び出しに翻訳する。差分テストのハーネスは具体化 `P = "cp::DpHeight<long long>"` を `{ e := cp.DpHeight.e, ... }` として渡す。呼び出し先の要求も呼び出し元へ伝わる。証明は Mathlib の代数構造（`AddCommMonoid T` など）を仮定して述べる。値初期化（`std::vector<T>(n)`）は `default` で、`T` が数値のときに `default = 0` を仮定する定理がある。
- 範囲外の添字は C++ では未定義動作で、各部品の前提（添字が範囲内）で除く。モデルの `Cpp.get`/`Cpp.set` は全域関数にするために範囲外でも値を返すが（`default` を読む、書き込まない）、これは C++ の挙動の主張ではなく、定理と文書はこの値に依存しない。前提を満たす入力で範囲外アクセスが起きないことは、証明の中の添字の範囲と、サニタイザ付きテスト・差分テストで確かめる。
- C++ オブジェクトの寿命とヒープ上の領域は扱わない。明示的に定義したコピー・ムーブ構築子は、本体と初期化子が対応構文に収まるときに値の変換として扱う。この場合の生成名は `init_copy`・`init_move` で、ムーブ元への代入も結果に含める。

## 翻訳の対象

| C++ | Lean |
| --- | --- |
| 自由関数・関数テンプレート | `def cp.f {T} [要求] (引数) : Cpp.M 出力` |
| クラス・クラステンプレート | `structure cp.C (T : Type)`（フィールド）と、メンバー関数ごとの関数 |
| const メンバー関数 | `cp.C.m (self : cp.C T) ... : Cpp.M R` |
| 非 const メンバー関数 | 出力に更新後の `self` を加える |
| コンストラクタ | `cp.C.init_<引数の型>`（重複がなければ `init`）。メンバー初期化子・既定のメンバー初期化子・値初期化の順 |
| 非 const 参照引数 | 出力に呼び出し後の値を加え、呼び出し側で書き戻す |
| 出力が複数 | 戻り値、参照引数（宣言順）、`self` の組 |
| 多重定義 | 名前に引数の型を付ける（`sum_int`、`sum_int_int`） |
| private メンバー関数 | 翻訳する。差分テストからは呼ばない |

文と式:

- `for (int i = a; i < b; i++)`（`<=`、`i--` と `>=`/`>` も）で、本体が `i` と上限の式の変数を変えず、上限が `size()` 以外の呼び出しを含まないもの → `for i in Cpp.range a b`（`Cpp.rangeDown`）。
- それ以外の `for`、`while` → `for _ in Cpp.forever do`（反復ごとに条件を調べて `break`）。`continue` の前に増分を実行する。
- 範囲 for（値または const 参照で、本体が範囲を変えないもの）→ `for x in v`。
- `if`/`else`、`return`、`break`、`continue`、局所変数の宣言（`let mut`）、代入、複合代入、`++`/`--`（文としてのみ）、`assert`（`Cpp.check`、失敗で `none`）、三項演算子（分岐に呼び出しを含まないもの）。
- 呼び出しは評価順に `let t ← f ...` として前に出す。`&&`/`||` の右辺の呼び出しは、新しい一時変数の束縛と tick だけからなる場合に、左辺が決めない場合だけ実行する枝 `if a then (do ...) else pure false` に翻訳する（書き戻しを含むものは拒否する）。三項演算子の分岐の中の呼び出しは拒否する。三項演算子の枝にある `optional::value()` の読取りは、選ばれた枝の中で実行する。型引数と整数の条件式の共通型と各枝からの変換は `Cpp.ConditionalResult` で指定する。
- 自分自身を直接呼ぶ再帰は、燃料引数つきの `name_rec (__fuel : Nat) ...` に翻訳する。本体は `match __fuel with | 0 => failure | __fuel + 1 => do ...` で、再帰呼び出しは `name_rec __fuel ...` になる。関数 `name` 自体は `name_rec Cpp.fuel ...` とする。燃料が尽きると `none`（失敗）なので、成功を述べる定理は再帰の深さが `Cpp.fuel` 未満であることも示す。相互再帰は拒否する（定義の順序は呼び出し先が先）。
- 同名の別宣言がない非公開の非 const メンバーでは、通常のレシーバー書き戻しで範囲 for の翻訳が止まる場合、レシーバーを読み取り専用にしたモデルで再検査する。直接再帰を確認し、フィールドへの代入・可変参照による書き戻し・`this` へのレシーバーを書き換える呼び出しが生成されれば拒否する。引数の可変参照は通常どおり書き戻し、範囲 for の走査対象と重なる更新も拒否する。C++ では非 const のオーバーロード選択を保つ。回帰は `tests/test_lean_model_recursive_receivers.py`。
- 代入の連鎖 `a = b = c` は `b = c; a = b`（代入式の値は代入後の左辺）として翻訳する。
- `std::iota(v.begin(), v.end(), x)` は `Cpp.iota`（`int` の要素、要素ごとに 1 手）、`std::stable_sort(v.begin(), v.end(), [&](E a, E b) { return e; })` は `Cpp.stableSortBy`（安定なマージソート）に翻訳する。手数は `sortCost n * (log2 n + 1)` とし、作業用メモリが不足した場合の比較回数も含む。比較のラムダは 2 引数で本体が 1 つの `return` の純粋な式（呼び出しや手数を含まない）に限る。`std::lower_bound(v.begin(), v.end(), x) - v.begin()` は `Cpp.lowerBound`（`x` 未満でない最初の位置。C++ と同じく範囲が `e < x` で分割されていることが前提）、`log2 n + 1` 手に翻訳する。 [C++ 標準草案](https://eel.is/c++draft/stable.sort)
- `std::reverse(v.begin(), v.end())` は `Array.reverse`（要素ごとに 1 手）に翻訳する。
- `std::sort(v.begin(), v.end(), C<A>::f)`（翻訳したクラスの静的メンバー関数を比較関数にするもの）は `Cpp.sortByM`（`Proofs/Cpp/Lib/SortBy.lean`。比較関数の結果による安定なマージソートで、1 比較を 1 手、合計 `sortCost n` 手と数える。定数時間の比較関数を前提にする）に翻訳する。
- 局所ラムダ `auto f = [&](引数) { return e; };`（既定の参照捕捉のみ、本体が1つの return、参照引数なし）は、呼び出し `f(args)` ごとに引数を束縛して `e` を展開する（参照捕捉なので呼び出し時点の値を読む）。呼び出しごとに 1 手。
- `long double` は有理数 `Rat` に翻訳し、`+ - * /` の結果と浮動小数リテラル（大域定数の初期化子を含む）を `Cpp.roundLD`（64 ビットの仮数への最近接丸め、偶数丸め。`Proofs/Cpp/Lib/Real.lean`。指数の範囲は前提）で丸める。比較・符号反転・64 ビット整数からの変換は厳密。`float` は未対応（拒否）。通常の算術変換で整数・テンプレート引数 `T` を `long double` へ変換する式は `Cpp.ToReal`（整数は厳密な埋め込み）、`long double` から `T`・整数への変換は `Cpp.FromReal`・`Cpp.realTrunc`（0 方向への切り捨て）。テンプレート引数の `long double` は `Proofs/Cpp/Lib/LongDouble.lean` の型 `LD`（同じ丸めの演算）で、誤差は `Tracks`（式を正確な値と誤差上界の組 `AV` で評価した上界）で述べる。
- `double` は `Proofs/Cpp/Lib/Binary64.lean` の `F64`（有限値は有理数、`±∞`、NaN。二つのゼロと NaN のペイロードは区別しない）に翻訳する。リテラル（10進・16進）と整数・bool からの変換は `F64.round`（二進64ビットへの最近接偶数丸め。非正規数と符号付きオーバーフローを含む）。`+ - *` は `F64.add`/`sub`/`mul`、単項マイナスは `F64.negate`、比較は `F64.less`/`lessEqual`/`equal`（NaN との比較は偽、`!=` は真）。`/` は分母が正の浮動小数リテラルのときだけ `F64.divPositive`（それ以外は拒否）。`std::isfinite`・`std::nextafter` は厳密な `F64.finiteValue`・`F64.nextAfter`、`std::log`・`std::sqrt`・`std::cos` は抽象的な `F64.Libm` の関数で、精度は使う定理が前提として述べる（`docs/trust_policy.md`）。`double` から他の数値型への変換と、`long double` と混ぜた式は未対応（拒否）。差分テストは値を `<奇数の仮数>p<指数>`・`nan`・`inf`・`-inf` の1トークンで厳密に受け渡し、Lean 側の `F64.Libm` には同じ C ライブラリを呼ぶ Lean の `Float` を使う。
- `std::optional` の要素型に `pair` とクラス・浮動小数を許す。`std::nullopt`、値から optional への変換（`some`）、文脈上の bool 変換（`has_value`）、`o->m`（`Cpp.optionalValue` のあとメンバーを読む。空なら未定義動作として停止）。
- クラステンプレート内の依存した `a op b`（両辺がそのクラス、または左辺がそのクラス）は、引数の型が右辺の型と一致するメンバー演算子がただ1つで、同名の自由関数がないときそのメンバー演算子を呼ぶ。`C<A...>::f(args)` は翻訳したクラステンプレート `C` の静的メンバー関数（パラメータを `A...` に束縛）。
- エイリアステンプレート `template <class T> using A = target;`（型パラメータのみ）は使う場所で `target` に展開する。値初期化した要素の vector（`std::vector<C> v(n)`、`resize(n)`）の要素は、ユーザー定義の既定コンストラクタがあればその値（1回呼ぶ）。`C<T>{a, b}`（テンプレート内の波括弧初期化）はコンストラクタ呼び出し。
- `cp` の子名前空間 `library3`（旧版 `experiments/library3` を元の名前のまま置く場所）は、中の宣言を `cp` 直下と同じに翻訳し、Lean の名前空間を `Proofs.Cpp.Gen.library3` にする（新版と同じクラス名でも衝突しない）。差分テストは C++ 側を `cp::library3::` で呼ぶ。
- 異なるテンプレート引数どうしの積 `a * x`（`T a`、`U x`）は `Cpp.MulResult T U`、その結果と `T` の和は `Cpp.AddResult`、結果の型への変換は `Cpp.Conv`（インスタンスの通常の算術変換）。整数のインスタンスでは差分テストが `Int` の積・和を与える。
- 依存部品（`--dep`）のクラステンプレートと非テンプレートのクラス（静的データメンバーのないもの。例 `DisjointSet`）・関数テンプレート・`const` 大域定数・変数テンプレート（例 `primitive_root`）は、要件を伝播させるためにこの翻訳の中でも翻訳し、出力はせず依存部品のモデルを参照する（ソースの範囲は依存部品のファイルから読む）。依存部品のクラステンプレートの静的定数とクラステンプレート外の定義、静的局所変数の型に現れるクラステンプレートも、自ヘッダのものと同じ規則で扱う。
- クラステンプレートの `static const T NAME;` とクラス外の定義 `template <...> const T C<...>::NAME = e;` は、`e` を返す静的メンバー関数 `NAME`（使うたびに 1 手）に翻訳し、`NAME` と `C::NAME` の参照はその呼び出しになる。
- テンプレート引数の型の値の `a << b`・`a >> b`（`b` は `int`）は `[Cpp.ShiftInt T]`（`Proofs/Cpp/Lib/DependentOperations.lean`）の `shl`・`shr` に翻訳する。整数の担体 `Int` のインスタンスは `Cpp.shl`・`Cpp.shr`。
- 部品の TOML の `unverified_functions` に挙げた入出力演算子（`operator<<`・`operator>>` に限る）は、利用者の決定（2026-10-12、入出力は証明しない）により翻訳から除く（自由関数とクラスの hidden friend）。C++ のテストでだけ確かめる。
- 自由関数テンプレートを呼び出し元と異なる型引数で呼ぶとき（`inv_perm(arg_sort(v))` の `T = int` など）、型引数を実引数の型から推論し、呼び出し先の型の要件をその型で置き換える。具体型だけになった要件（`[LT Int]` など）は引数にせず Lean のインスタンス探索に任せる。
- クラスの固定長の C 配列メンバー `T a[N][M]` は、長さ `N` の `Array` の各要素が長さ `M` の `Array` である値に翻訳する（`N`、`M` は非型テンプレート引数か整数リテラル）。既定構築では要素を既定値にする（C++ のスカラーは不定値なので、部品は読む前に書く）。暗黙のコピーは要素ごとのコピーで、要素数の手数を数える。ユーザー定義の構築子も既定のメンバー初期化子もないクラスの既定構築 `C x;` は、各フィールドの既定値の構造体に翻訳する。
- 配列への参照を返すメンバー関数（`T (&operator[](int i))[n] { return mat[i]; }`）は、その行の値を返す関数に翻訳する。参照を通した書き込みはモデルに含めない。`const` と非 `const` の同じ引数の多重定義は、`const` 版の名前に `_const` を付けて区別する。
- `bool` から算術の型引数 `T` への変換は、`0`/`1` の整数を `Int.cast` で `T` に変換する。
- クラスの hidden friend の二項演算子は、型引数を持つクラスでも、両辺がそのクラスで呼び出し元が同じ名前の型引数を持つときに解決する（ADL で見つかる別の完全一致は曖昧さのコンパイルエラーになるので、選択が黙って変わることはない）。
- `return a = e;` は代入 `a = e;` のあと、代入後の左辺 `a` を読み直して返す。左辺の評価に副作用（呼び出し、`++`/`--`、代入）があれば拒否する。C++23 [expr.assign] では代入の右辺が左辺より先に評価されるので、`_ps[a] = root(_ps[a])` の呼び出しは書き込みより前に行う。
- 左辺が三項演算子の複合代入 `(c ? a : b) op= x` は `if c then a op= x else b op= x` として翻訳する。
- 式文のコンマ演算子 `e1, e2` は左から順に評価する文として翻訳する。
- テンプレートでないクラスの `std::vector` メンバーへの代入 `v = w` は値の代入として翻訳する。右辺が左辺値の vector ならコピーの tick `w.size()` を加える。
- クラスの `static constexpr` なリテラルのメンバー `NAME` は、モデルの定数 `cp.Class_NAME` として翻訳する。
- 依存部品のヘッダ（TOML の `dependencies`）のクラステンプレートは、フィールドの配置だけを読む（翻訳しない。依存部品の入出力演算子は読み飛ばす）。既定の引数がそのクラスである型引数（`class E = Edge<Cost>`）の値の `x.member` は、既定のクラスでのフィールドの型 `V` を使い `[Cpp.Field "member" E V]` の `Cpp.Field.get` に翻訳する（`Proofs/Cpp/Lib/DependentOperations.lean`）。証明はこのインスタンスを持つ任意の `E` について述べられ、既定の `Edge<T>` のインスタンスは部品ごとに手で書く（`Proofs/Cpp/GraphListEdge.lean`）。
- 型引数のパック `template <class... Args>` は 1 つの型 `Args`（パックの組。空なら `Unit`）で、仮引数 `Args... args` はその値 1 つになる。パックは `v.emplace_back(a, b, args...)`（`v` は型引数 `E` の vector）でだけ使える。構築は引数の組 `(a, b, args)` の `Cpp.Construct E (Int × Int × Args)` に翻訳し、`E{a, b}` は `(a, b, ())` とする（組の最後は常にパック）。構築子が共有する状態（`Edge` の番号のカウンタなど）は `Cpp.ConstructState E` の `State` で、`E` を構築するメソッドは合成の参照引数 `cppConstructState` で受け取って返す。差分ハーネスは TOML の `diff.packs`（パックごとの C++ の引数の型の列。コマンド名に `@番号` を付ける）と `diff.lean_imports`（インスタンスのモジュール）を使い、状態の初期値は `Cpp.ConstructState.start`。
- 型引数 `E` の vector に副作用のない固定引数3個以上を渡す `emplace_back` では、引数の組の末尾に `Unit` を付けて同じ構築状態に渡す。既定型から型を取得できる書き換え可能なスカラーフィールドは `Cpp.WriteField.set` で更新し、入れ子 vector の元の位置へ書き戻す。const・volatile・参照のフィールドや、既定型に存在しないフィールドの代入は拒否する。
- `std::unordered_map<int, V>`（`V` は整数か vector）は `Cpp.UMap`（キーの重複しない連想リスト、`Proofs/Cpp/Lib/UMap.lean`）に翻訳する。`m[k]` は値（ない鍵には値初期化した値を入れる）と更新した表、`m[k] = e`・`m.count(k)`・`m.clear()` に対応する。手数は文書化された最悪の場合（1 回 `size + 1`）。表にある vector を値で返すとコピーの手数を数える。`m[k] = std::move(x)` は、`x` が局所変数でこの後使われないときだけ受け付け、`x` の値の代入とする。
- `std::priority_queue<T, std::vector<T>, std::less<T> / std::greater<T>>` と `std::stack<T>` は `Proofs/Cpp/Lib/PQ.lean` のリストに翻訳する。`top` は比較 `comp` で最良の要素（`pqBest`。整数とその組のように同値な要素が等しい全順序では C++ と同じ要素）、`push`・`pop` は `log2 size + 1` 手、`top`・`empty`・`size` は 1 手。`std::pair` の `<` は `Cpp.pairLt`。`top` の性質（比較が非反射的で推移的なら、キューの要素で、どの要素にも負けない）は `pqBest_spec`。
- スカラー要素と既定の容器を使う `std::queue<T>` は、先頭から末尾までの順序を持つリストに翻訳する（`Proofs/Cpp/Lib/Queue.lean`）。空の構築、`push`、対応する値を作る `emplace`、値としての `front`、`pop`、`empty`、`size` に対応する。`push`・`front`・`pop` は既定の `std::deque` の各操作に1手を数え、空のキューでの `front`・`pop` は失敗とする。
- `std::optional<T>` は `Option T` に翻訳する。空と値の構築、`has_value()`、値としての `value()`、`reset()`、1引数の `emplace` を扱う。`value()` は値があるときに1手で返し、空の場合は失敗とする（`Proofs/Cpp/Lib/Optional.lean`）。[C++23 の構築](https://timsong-cpp.github.io/cppwp/n4950/optional.ctor)、[参照操作](https://timsong-cpp.github.io/cppwp/n4950/optional.observe)、[emplace](https://timsong-cpp.github.io/cppwp/n4950/optional.assign)、[reset](https://timsong-cpp.github.io/cppwp/n4950/optional.mod)。
- 既定のアロケータを持つ `std::deque<T>` は `Array T` に翻訳する。空の構築、`size()`、添字での読取り・更新、`emplace_back`、異なる受け手の `swap` を扱う。クラスの非公開領域に置いた入れ子の単純な `struct` は、そのクラスの deque に格納し、スカラーまたは optional のフィールドだけを持つ場合にモデルの補助構造体にできる。[C++23 のコンテナ要件](https://timsong-cpp.github.io/cppwp/n4950/container.requirements.general)、[deque の末尾追加](https://timsong-cpp.github.io/cppwp/n4950/deque.modifiers)。
- 上の非公開 deque を既定デリータの `std::unique_ptr` で保持する場合、空の所有者を要素数0に対応させる。`get() == nullptr` なら0を返すサイズ取得、同じ所有者を必要に応じて空の deque で初期化した直後の `emplace_back()`、範囲内への添字アクセス、異なる所有者の `swap` を受け付ける。空の構築と所有者の交換では追加割り当てが発生しない。[C++23 の所有者の構築](https://timsong-cpp.github.io/cppwp/n4950/unique.ptr.single.ctor)、[make_unique](https://timsong-cpp.github.io/cppwp/n4950/unique.ptr.create)、[swap](https://timsong-cpp.github.io/cppwp/n4950/unique.ptr.single.modifiers)。
- 同じクラス型を返す2つの代入演算子が `const C&` と `C&&` を受け取る場合、生成名を `op_assign_copy` と `op_assign_move` にする。差分ハーネスでは右辺値参照引数に `std::move` を適用する。クラスの状態更新と参照引数の書き戻しには既存の規則を使う。
- スカラーまたはその vector を2要素以上持つ `std::tuple` は Lean の右結合の直積に翻訳する。各要素を副作用のない初期化子で構築し、値の分解宣言で各要素を取り出す。スカラーだけの具体化済み `std::tuple` は、Clang が同型への const 参照を取る標準のコピー構築子を選んだ場合、vector の添字アクセスなどから値で分解できる。スカラー値2個を持つ `std::pair` も分解できる。参照の要素や参照で分解する宣言は対象外。値の構築で `std::vector` を左辺値からコピーすると、その要素数を手数に加える。
- スカラー要素と既定の比較・アロケータを使う `std::set` は順序を保つリストに翻訳する（`Proofs/Cpp/Lib/OrderedSet.lean`）。空の構築、結果を捨てる `insert` とキー指定の `erase`、`count`、`size`、その場で `begin` または `rbegin` を逆参照して値を読む形を扱う。比較は厳密全順序の `<`。挿入・削除・検索には要素数に対数の手数を、両端の読取りには1手を数える。
- スカラーのキーと値、既定の比較・アロケータを使うメンバー変数の `std::map` は、キーの昇順の組の列に翻訳する（`Proofs/Cpp/Lib/OrderedMap.lean`）。反復子は列の中の位置（`Int`）で表し、`end()` は列の長さ。空の構築、`size`、`empty`、`begin`、`end`、`lower_bound`、`upper_bound`、`m[k] = v;`、`it = m.erase(it);`、反復子どうしの `==`・`!=`、文としての `++it;`・`--it;`、値としての `it->first`・`it->second` を扱う。位置が古くなる書き方を拒否するため、反復子の変数は関数に 1 個だけとし、複製と他の代入、挿入の後の使用、宣言の後の自クラスのメンバー呼び出し、`for` の中での map の変更は対象外とする（`tests/test_lean_model_ordered_map.py`）。テンプレートでないクラスの map では `!=` が書き換え式になり未対応なので、`!(it == m.end())` と書く。検索と挿入には要素数に対数の手数を、反復子の移動と削除には 1 手を数える。範囲外の反復子の参照は、vector の添字と同じく前提で除く。
- private なキーラッパーは、型引数の可変フィールドが1個あり、値とコピーの構築子がそのフィールドを初期化するだけで、唯一の比較 `operator<` が左右のそのフィールドに `<` を適用する形を検査する。このラッパーを既定の `std::set` に格納する場合、モデルはキーの値へ投影する。格納、キーによる削除・個数取得、サイズ、両端でのフィールドの値取得だけが許される。ラッパーやイテレータを別の式へ渡す経路、書き込み、比較や構築子の追加効果は拒否する。
- 関数内の `using P = …;` は以降の宣言で使える型の別名とする。`std::vector<bool>` の要素の読み書き（代理オブジェクトの `operator bool`・`operator=`）は `Bool` の配列の読み書きとする。式の中の `--v[i]`・`++v[i]` は、添字に副作用がなく、同じ完全式で `v` を他に使わないときに受け付ける。
- クラステンプレート `C<P1, …, Pk>` の中の `C<P1>::NAME`（残りの引数は既定）は、`NAME` の初期化式が `P1` だけに依存する静的定数なら、このクラスの `NAME` とする（`ListGraph<Cost>::UNREACHABLE`）。静的メンバーの呼び出しでは、引数や結果の型に現れないクラスの型引数を明示する。
- ループ本体の変更の解析では、`std::min`/`std::max` は何も変えず、`std::reverse`/`std::sort(v.begin(), v.end())` は `v` の要素だけを変え、このクラスの const メンバー関数は参照引数だけを変える。

STL:

| C++ | Lean |
| --- | --- |
| `v.size()`、`v.empty()`、`v[i]`、`v.back()`、`v.front()` | `Cpp.size v`、`v.size = 0`、`Cpp.get v i`、`Cpp.back v`、`Cpp.get v 0` |
| `v[i] = x`、`v[i][j] = x`、`p.first = x` | `Cpp.set` の入れ子、組の更新 |
| `v.push_back(x)`、`v.emplace_back(x)`、`emplace_back(a, b)`（pair） | `v.push x` |
| `v.emplace_back()`（スカラーまたは vector の要素） | 値初期化した要素の `v.push` |
| `v.pop_back()`、`v.clear()`、`v.resize(n[, x])`、`v.assign(n, x)`、`v.assign(w.begin(), w.end())`、`v.reserve(n)`、`v.erase(std::unique(v.begin(), v.end()), v.end())` | `v.pop`、`[].toArray`、`Cpp.resize`、`Cpp.replicate`、`w` のコピー（tick は `w.size()`）、（何もしない）、`Cpp.unique`（tick は `v.size()`） |
| `std::numeric_limits<T>::min()`/`max()`（`T` は `int`、`long long`、`int64_t`） | 整数リテラル |
| `std::is_floating_point_v<T>`、`std::numeric_limits<T>::has_infinity`（型パラメータT） | テンプレート引数ごとの `Cpp.NumericTraits "T" T` のBoolフィールド |
| `std::numeric_limits<T>::min()`/`max()`/`lowest()`/`infinity()`（型パラメータT） | 同じtraits引数の `minimum`/`maximum`/`lowest`/`infinity` |
| `if constexpr (std::is_floating_point_v<T>)` のthen内の `-std::numeric_limits<T>::infinity()` | 同じtraits引数の `negativeInfinity`。他の場所の単項minusは通常の `Neg T` 演算 |
| `std::vector<T> v(n[, x])`、`{a, b}`、コピー | `Cpp.replicate`、`[a, b].toArray`、同じ値 |
| `std::min`、`std::max`、`std::swap`、`std::abs` | `min`、`max`、入れ替え、`Int.natAbs` |
| `std::sort(v.begin(), v.end())` | `Cpp.sort v`（安定な mergeSort。tick は `n (log2 n + 1)`）。C++ では同値な要素の順序は不定なので、定理は全順序（整列結果が一意）で述べる |

STL はドキュメント通りの契約・動作・計算量オーダーを持つものと認め（`docs/trust_policy.md`）、上の対応はその動作をそのまま定義したものである。STL の前提条件（添字の範囲など）は部品の前提として述べる。

`min/max` は明示した `std::min/max`、または関数内の `using std::min/max` から解決される2引数呼出しを扱う。局所usingはブロックのスコープに従い、依存した名前探索ではusingのshadow宣言のみを候補とする場合に受理する。同名のユーザー関数は通常の関数として翻訳する。他のusing宣言と標準min/maxの明示的テンプレート引数は未対応として拒否する。[using宣言の規則](https://eel.is/c++draft/namespace.udecl)と[標準min/maxの契約](https://eel.is/c++draft/alg.min.max)に基づく。比較演算とLeanのMin/Maxがこの契約に一致することは型の対応条件であり、ADLで別の動作へ変更する型の対応を証明したものではない。

数値traitsは[型カテゴリ](https://eel.is/c++draft/meta.unary.cat)と[numeric_limitsの契約](https://eel.is/c++draft/numeric.limits.members)に従うデータ引数で、公理や全型共通の境界値は置かない。`NumericTraits`の文字列タグはC++型パラメータ名に対応する。TとUが同じLeanのIntに具体化されても、別の引数としてintとlong longの境界を渡せる。型カテゴリと、選択された分岐で参照するtraitsの値がそのC++具体型・特殊化と対応することを型の対応条件とする。constexprで破棄される分岐のフィールドには任意の未使用値を渡せる。非浮動小数の特殊化にhas_infinity/lowest/infinityの宣言がない場合も、それらのC++宣言を追加要求しない。無特殊化のユーザー型の境界値を数値ゼロと決めつけない。

constexprの両分岐をBool分岐として残し、未選択分岐のtraitフィールドは評価しない。浮動小数のthen内に限って負の無限大をtrait値として扱い、破棄される分岐のために非浮動小数型へNegを追加しない。この分岐の認識は上表の直接の条件式・直接の負の無限大式に限る。整数の差分driverはLP64の10型（signed/unsigned char、short、int、long、long long）について具体的なtraitsを渡す。doubleの両無限大と単項minusを持たないユーザー型も専用のnative/Lean検査を行う。この検査だけで浮動小数の一般演算の誤差を証明したとはしない。

差分driverの`field Class.field k`は、公開されたスカラー・vector・pairのフィールドを読む。private/protectedフィールドとrecordを含むフィールドにはこのコマンドを生成しない。CPPのgetter追加や、非公開表現へのアクセスをせずに、公開フィールドをモデルの投影と比較するための観測である。

ここにない構文・型・関数は `Unsupported` として拒否する。拒否された実装は `experiments/` に置く。

## 計算量（tick）

翻訳結果は次の点で tick を加える: 関数の入口で 1、ループの反復ごとに 1、`push_back`/`emplace_back` で 1（ドキュメントの償却 O(1)）、長さ `n` の vector を作る・コピーする・`resize`/`assign` するときに `n`（ドキュメントの O(n)）。STL 操作の tick はドキュメントの計算量のオーダーに合わせる。各反復・各関数の本体のそれ以外の部分は定数個の操作なので、tick 数のオーダーが C++ の実行時間のオーダーになる。部品の定理は tick 数の明示的な上界（例: `x.size() + 1`）を示し、そこからオーダーが従う。

## 差分テスト（信頼境界）

翻訳器そのものの正しさは証明しない。代わりに `verifier/diff_harness.py` が、翻訳した関数のシグネチャから同じコマンド言語のインタプリタを C++（公開ヘッダを呼ぶ、ASan/UBSan 付き）と Lean（翻訳結果を `lean --run` で実行）の両方に生成し、部品の生成スクリプト（`tests/diff/<部品>.py`）が出すコマンドで出力が一致することを確かめる。TOML の `diff.instances` に並べたテンプレート引数の具体化（例 `T = "long long"`）ごとに行う。

`verifier/model_bridge.py`（`check_public.py` の bridge 検査）は、ヘッダのハッシュと公開宣言、翻訳のやり直しと登録済みモデルの全文一致、証明がモデルを import すること、差分テストを確かめる。
同じ名前の非テンプレート自由関数が複数ある場合は、公開宣言の名前に Clang が取得した引数型の一覧を付けて区別する。

## クラス内のfriend関数定義

クラス内に本体を持つfriend関数は、receiverを持たない自由関数として翻訳する。クラスの型引数はLeanの型引数として引き継ぎ、非公開フィールドの読取りも通常の構造体の射影になる。friendの型宣言やfriendクラステンプレートは未対応として拒否する。差分テストのC++側では非修飾呼出しでADLを使う。クラステンプレートの型引数はfriend関数自身のテンプレート引数ではないので、C++の呼出しには付けない。

`tests/test_lean_model_friend.py` は、型引数を持つクラスの非公開フィールドをfriend関数から読み、通常の名前空間関数も呼んで、サニタイザ付きC++と翻訳したLeanの出力を比較する。

`*this` の値の読取りは、その時点の全フィールドの組になる。前置・後置 `operator++` / `operator--` の定義と、`++*this` / `--*this` による前置メンバー呼出しを扱う。非constメンバーの出力には返却値と更新後のreceiverを別々に含める。後置実装の `C r = *this; ++*this; return r;` は変更前の値を返し、receiverだけを更新する。返却参照を別名として保存し後から変更する構文は対象に含めない。差分テストでは返却オブジェクトの追加とreceiver更新の両方を保持し、`tests/test_lean_model_friend.py` で前置・後置の増減それぞれの返却値とreceiverを比較する。

## C++規格と比較

全公開部品の `standard` は `c++23`。AST抽出・公開宣言の照合・差分テスト・C++テスト・サニタイザ付きテスト・入出力テスト・テンプレート先行include・配布物検査に適用する。翻訳器と差分ハーネスのCLIも C++23 が既定で、旧規格の調査には `--standard c++17` または `--standard c++20` を明示できる。規格が混在する登録では、部品が自分より新しい規格の部品に依存するとエラーになり、一括includeと配布物検査には最大の規格を使う。構文の受理範囲は以下の翻訳規則に従う。

整数と型引数の `<=>` は `Ordering`（`lt` / `eq` / `gt`）へ翻訳し、2方向の `<` で比較する。型引数には `[LT T] [DecidableLT T]` を要求し、C++の比較と同じ順序を使う。浮動小数の部分順序は対象に含めない。C++の `std::strong_ordering` とLeanの `Ordering` の差分テスト出力はそれぞれ `-1` / `0` / `1` に揃える。

`bool operator==(const C&) const = default` はスカラーの全フィールドの等値の連言になる（型引数には `[DecidableEq T]`）。これは分数としての同値ではなく、フィールドごとの等値である。継承、非スカラーフィールドのデフォルト比較、その他の明示的なデフォルトメンバーは対応するまで拒否する。比較とデフォルト等値の回帰テストは `tests/test_lean_model_friend.py` にある。

既定のメンバー `operator<=>` は、スカラーの各フィールドを宣言順に比較し、最初の非等値を返す。真偽値は `false < true`。型引数ごとに、C++ の三方比較が強順序を返し、その順序が Lean 側の `LT` と一致することを前提とする。`Interval` の等値・三方比較は `tests/diff/interval.py` で検査する。

## 固定幅整数のビット演算

`std::bit_width(x)`・`std::countr_zero(x)`・`std::popcount(x)` は、解決済みの符号なし 32/64 bit の呼び出しを扱う。幅はゼロなら 0、それ以外は `log2(x) + 1`。末尾のゼロ数は上限を型のビット幅とし、ゼロ入力ではその上限を返す。`popcount` は 1 のビットの個数である（`Proofs/Cpp/Lib/Popcount.lean`）。返却型は `int`、呼び出しに 1 tick を課す。[C++23 作業草案の bit.pow.two・bit.count](https://www.open-std.org/jtc1/sc22/wg21/docs/papers/2023/n4950.pdf)

## 整数GCD・LCMの契約と費用

明示的な `std::gcd(a, b)` / `std::lcm(a, b)` は `Cpp.numericGcd` / `Cpp.numericLcm` へ翻訳する。[規格のGCD契約](https://eel.is/c++draft/numeric.ops.gcd)・[LCM契約](https://eel.is/c++draft/numeric.ops.lcm)、[cppreferenceのGCD](https://en.cppreference.com/w/cpp/numeric/gcd.html)・[LCM](https://en.cppreference.com/w/cpp/numeric/lcm.html)に従い、それぞれの引数の絶対値を先に取り、結果を共通の型へ変換する。例えば符号付き `-42` と符号なし `56` のGCDは14であり、先に負数を符号なしへ変換してはならない。両引数はbool以外の整数型、両絶対値と（LCMの場合）最小公倍数が共通の型の範囲内であることが前提になる。

`Cpp.NumericGcd` は絶対値と非負整数からの変換を明示する型クラスで、Int/UInt32/UInt64のインスタンスは純粋な定義を持つ。規格は両関数の時間上界を規定していないので、対数時間のSTL契約は仮定しない。呼出しには `[Cpp.NumericCost]` を要求し、与えられた `gcd` / `lcm` 費用関数の値をtickへ加える。この費用クラスに正本の既定インスタンスは置かない。部品の時間計算量を証明するときは費用の条件を明示するか、費用を証明できる明示的なアルゴリズムで置き換える。差分ハーネスだけは結果値の比較のため費用を1とする実行用インスタンスを置くが、時間計算量の根拠には使わない。

同名のユーザー関数を標準関数に置き換えない。標準数値関数の明示的なテンプレート引数は未対応として拒否する。`tests/test_lean_model_friend.py` で、ゼロ・負数・符号の混在・64bit境界と同名ユーザー関数の結果をC++/Leanで比較する。

スカラーだけのレコードの暗黙コピーと、一時レコードへの非constメンバー呼出しも扱う（例: `(C(a) += b)`）。同じ型のコピーをスカラー変換コンストラクタへ誤って渡さず、一時receiverの更新を元の値へ書き戻さない。暗黙のスカラー→レコード変換は、一意な非explicitの1引数コンストラクタに一致する場合に限る。ユーザー定義コピーコンストラクタや非スカラーフィールドの暗黙コピーは、この経路では未対応として拒否する。

構築子の本体では、初期化済みフィールドをreceiverとして非constメンバーを呼び出せる（例: `Ratio` の構築子から `normalize()`）。呼出し先の型クラス要求は、修飾されたクラス名（`Cpp.NumericGcd` / `Cpp.NumericCost` など）も保って呼出し元へ伝える。

差分ハーネスでオブジェクト番号を引数に渡す場合、C++では表の要素を参照で束縛し、実際の関数の値/参照引数宣言に従って呼ぶ。ハーネス独自のコピーでreceiverと引数の別名関係を消さない。`tests/test_lean_model_friend.py` の原本Ratio算術テストは自己除算も含む。ただしこの移行中のテストは入出力演算子を除いた算術部分を翻訳しており、原本クラス全体の翻訳・証明・公開の完了を示すものではない。

## ストリーム引数の状態変換

原本Ratioの入出力に必要な `std::istream&` / `std::ostream&` を、それぞれ `Cpp.IStream` / `Cpp.OStream` の状態へ翻訳する。`[Cpp.Streams]` は状態型を、`[Cpp.StreamRead T]` / `[Cpp.StreamWrite T]` は標準操作の実現を明示する。各操作は `Cpp.M` の純粋な状態変換であり、書式・ロケール・エラーフラグ・例外マスクなどを状態に持ち、その操作のコストと不帰還も表現できる。正本に書式を固定する既定の実現や費用インスタンスは置かない。

戻り値が `void` の関数に直接記述された `std::cout` は、モデルでだけ受け渡す出力状態へ対応させる。差分ハーネスは呼出し中の標準出力を採取する。

読取りは元の対象値も受け取る。これにより、失敗で値を保持する場合と変化させる場合を区別できる。各読取り後に対象フィールドとストリームの両方を更新し、連鎖した次の読取りへ渡す。出力は更新後のストリームへ次の挿入を行い、文字リテラル `'/'` を整数47の挿入と区別する。標準操作の契約は[算術型の抽出](https://eel.is/c++draft/istream.formatted.arithmetic)、[算術型の挿入](https://eel.is/c++draft/ostream.inserters.arithmetic)、[文字の挿入](https://eel.is/c++draft/ostream.inserters.character)に従う。利用する標準操作の実現がこれらの契約に対応することが信頼境界であり、標準I/Oの実装自体を証明したとは扱わない。

現在扱うストリーム式は、型引数Tの値/フィールドに対する読取り・書込みとnarrow文字リテラルの書込みである。具体的な `int` / `long` / `char` などのI/Oは、整数モデルが同じIntでも選ぶオーバーロードが異なるため、対応する型別の契約を用意するまで拒否する。多文字リテラルを文字1個の挿入へ置き換えない。ストリームをアルゴリズムのレコード内に格納する構文も未対応として拒否する。

`tests/test_ratio_stream_model.py` は入出力を除去せず、原本全体をnamespace/include/標準関数の明示修飾だけ変更して翻訳する。`tests/lean/ratio_stream_contract.lean` は任意の標準操作・状態・Tについて、抽出が2回の読取りとフィールド更新、挿入が分子の書込みと条件付きの区切り/分母の書込みに一致することを示す（入口の1tickと操作自身の費用・不帰還も保持）。原本の抽出は正規化しないので、その挙動を保存する。既定書式に対する具体的な実現をテスト側だけに用意し、通常入力、未完の入力、空入力、不正入力、EOF、戻り値と引数の状態をASan/UBSan付きC++と比較する。

汎用差分ハーネスはストリーム引数と参照戻り値にも対応する。入力ストリームはトークン数と、正規形の10進整数または不正入力を示す `x` で指定する。出力ストリームは引数トークンを消費せず、既定書式の空ストリームとして作る。入力の出力はEOF/failの2ビット、出力の出力は文字数と文字コード列になる。クラスの非const参照引数は `objref` と表示し、Lean側のオブジェクト表にも更新後の値を書き戻す。次の呼出しでその変更を検査できる。C++側はストリームの戻り値を参照で捕捉し、コピーを要求しない。

このテスト用の具体的な実現は、同じ幅の符号付き16/32/64bit整数（short/int/long/long longと対応する別名）に限る。shortの抽出は16bit境界で切り詰める。char/signed charの文字抽出をIntの数値抽出と取り違えたり、異なる幅を同じ抽出規則へ落としたりしない。未対応の具体化は明示的に拒否する。これは差分テストの実現の制限であり、C++候補のテンプレートや抽象ストリームモデルを特定型へ変更するものではない。EOF・不正入力・範囲超過による切詰めをC++と比較する。ストリームの標準操作自体に定数時間や無条件の停止は仮定しない。

差分検査の既定10進streamは、符号付き16/32/64 bitと符号なし32/64 bitを型ごとに実現する。符号なし入力は、絶対値がその幅の最大値以下なら符号を幅付きの値へ変換し、超えれば最大値へ飽和してfailbitを立てる。先行するfailbit・EOFと対象値の保持も扱う。これはcanonical decimal tokenまたは不正token `x` に限定した検査用の実現で、全書式・ロケールのparserを定義するものではない。同一driverでは幅と符号が揃った数値モデル、またはchar/signed charの文字モデルを許可する。異なる数値モデルや数値/文字モデルの混在は、別々の契約を具体化できないため拒否する。符号なし32/64 bitの境界・負号・overflowと、生の分数フィールドを `tests/test_ratio_stream_model.py` でC++/Lean照合する。

文字モデルは同じプロトコルのtoken表記を空白で結んで1文字ずつ読み、`bytes <個数> <0..255のbyteコード>...` でも入力できる。byteコードはcanonicalな10進表記を要求し、この経路は文字モデルだけで有効にする。検査用のC++ driverは8 bit byteと対象文字型のsignednessをstatic_assertで確認し、符号付き文字型では128以上のbyteを負の値へ解釈する。数値としての `24` と文字としての `'2'` / `'4'` を区別する。文字の抽出に成功して最後の文字を読んでも即座にEOFにはせず、次の抽出で入力切れを検出したときEOF/failを立てる。挿入は整数表記ではなく下位8 bitの文字を出力し、NUL・127・signed charの-1（255）のbyte値も検査する。0〜255の各byte、Cロケールの6種類の空白、NUL、負の分母、残余文字をC++/Leanで検査する。全てのbyte列や書式・ロケールを網羅したparserの証明ではない。

自由演算子のLean名には、同じヘッダ内に多重定義がなくても引数型のタグを付ける。例えばRatioの入出力は `cp.op_shr_istream_Ratio` / `cp.op_shl_ostream_Ratio` となる。別ヘッダの入出力演算子が同じ定数を定義することを避け、複数モデルを同時にimportできるようにする。

標準関数版のfrontend参照fixtureは `tests/fixtures/ratio_reference.hpp` に置き、公開実装は `library/number/ratio.hpp` とする。namespaceと標準名の修飾、既定型の等価なstd::int64_tへの表記変更以外は、修正済み原本と本体が一致することをテストする。単独include、既定型、汎用ハーネス経由の入出力を確認する。公開側は非公開Euclid helperを使い、対応証明は `Proofs/Cpp/Ratio.lean` に統合している。

## Ratioの数学層と生成関数の対応（移行途中）

`Proofs/Cpp/Lib/RatioMath.lean` は符号付き整数の正規化を純粋関数で定義し、分母が0でないときRatの正規分子・分母と一致すること、分母の正値性、互いに素性、値の保存を証明する。GCDでの除算が割り切れるので、C++の0方向への除算と整数除算が一致することも示す。増減と符号反転についても有理数の値を確認する。

`tests/lean/ratio_arithmetic_contract.lean` は候補から毎回生成したモデルへこれらの結果を接続する。正規化と2引数構築のIntモデル、単項マイナスのIntモデルについて結果と操作数を示す。1引数構築、前置/後置増減、単項プラスのデータ更新と操作数は型変数Tのまま証明する。GCDの費用は引き続き明示的パラメータであり、未規定の対数時間を仮定しない。LCMで共通分母を作る加減算についても、純粋モデルの値と生成された複合代入の結果・停止・費用を証明する。交差約分の乗除算・正分母の大小比較・正規化済み入力の等値・二項/左右スカラーラッパーも整数モデルへ接続した。正分母かつGCDが1という不変条件を構築・増減・四則演算が保つ条件も証明している。GCDとLCMによる整除ではtdiv/edivの一致を証明した。全型への数学的な対応、計算量オーダーと最終監査は未完了である。

小幅の符号なしテンプレート引数 `unsigned char` / `unsigned short`（`unsigned short int`を含む）の差分bindingは、数学整数Intを用いる。C++では演算時にintへ昇格するため、演算子ごとにUInt8/UInt16の折返しを適用しない。例えばunsigned charの128/1と1/2の比較では、途中の積256はintの値であり、0へ折り返してはいけない。入力と格納先を含む途中値の型範囲という部品の前提は維持する。この追加はテンプレートの具体bindingだけで、明示的なunsigned char/short宣言・幅を狭めるキャストの翻訳は、必要な変換意味論を備えるまで拒否する。

unsigned charのstreamは文字操作、unsigned shortのstreamは16bit符号なし数値操作に対応させる。文字のsignednessをdriverで保持し、unsigned charの128〜255は非負の値として抽出する。signed/unsigned文字モデルの混在も拒否し、C++側のstatic_assertで対象型のsignednessを照合する。

差分ハーネスの `calls` 引数で、検査対象の呼出し名を明示的に選べる。未指定なら従来どおり全呼出しを検査し、未知名や非公開関数の指定は拒否する。
この選択はC++ソースと全クラスの翻訳を変更せず、driverが具体化する入口を限定する。文字・符号なし型の算術検査では入出力を選ばず、その型のストリーム契約を数値の契約へ置換しない。
`tests/test_ratio_integral_models.py` はEuclid版Ratioの12二項/スカラー演算、複合代入の返値とreceiver、等値・比較をsigned char/char/short/int/long/long long/unsigned/unsigned long longについて照合する。
値が型の範囲に収まる正の小入力を用い、Fractionの期待値とASan/UBSan付きC++・Leanを比較する。文字型・符号なし型のストリームや全入力の型一般証明を示す検査ではない。

### レコードの返却と既定構築（Group移行用）

- 依存式の結果型がClangの汎用ASTでは未確定でも、翻訳器で求めた型が一意な非explicit・非可変参照の1引数構築に一致すれば、式を一度評価してから構築する。整数literalから型変数の構築引数への変換も、既存のZero/One/IntCastの規則に従う。レコードの波括弧返却は、引数個数で一意に選べる非explicitコンストラクタを呼び、単にフィールドを並べない。
- 新しく扱う委譲構築は、空body・引数なしの既定コンストラクタが、同じクラスの引数なしstatic factoryの結果を暗黙コピーする形に限定する（例: `GroupSum() : GroupSum(e()) {}`）。factoryの実行と失敗・仕事量を保ち、返されたスカラーフィールドを構築状態へ移す。任意の委譲、引数付きfactory、ユーザー定義copy/dtor、基底クラス、非スカラーの暗黙コピーは追加対応していない。
- 同じ引数型・参照形式・戻り型を持つhidden friendとnamespace関数templateが併存する場合は、生成名を `_hidden` / `_qualified` で区別し、両方の本体を翻訳する。C++差分driverは前者をADL、後者をnamespace修飾で呼ぶ。型tagだけが同じで実際の署名が異なるものや、他の同tagの曖昧なoverloadは拒否する。
- 回帰検査は `tests/test_lean_model_construction.py`。hidden/qualifiedで異なる本体、constructorが引数を変更する波括弧返却、factoryと変換引数の実行回数、明示構築・未対応委譲・copy/dtor/継承の拒否を確認する。公開Group本体の移行・群の法則の証明は別途行う。

差分driverでテンプレートの数値型をIntへ具体化するときは、Div/ModをそれぞれInt.tdiv/Int.tmodへ束縛する。Lean標準のEuclid除算では、例えば `-7 / 2` と `-7 % 2` がC++の `-3` と `-1` に一致しない。具体型を直接書いた非テンプレートの演算は従来どおりCpp.tdiv/tmodへ翻訳し、UInt32/64の束縛は変更しない。数学整数の証明で標準除算を用いる部品は、C++の切捨て除算と一致する条件（Ratioでは約数による正確な除算など）を保つ。Groupの整数逆演算では、体の逆元の法則と整数切捨ての仕様を区別する。

名前付きの整数・Boolの非型テンプレート引数は、Leanでも値パラメータとして保持する。例えば `template<unsigned N> struct C` は `structure cp.C (N : UInt32)`、メンバーの引数は `{N : UInt32}` になる。符号付き整数は幅64以下を数学的整数として扱い、符号なし32/64 bitはUInt32/UInt64を使う。型引数との混在、receiverやオブジェクト引数からの値引数の推論、自由関数への明示的な値引数を扱う。値引数は同じ整数型の名前、範囲内の十進整数リテラル、Boolリテラルに限る。整数幅の異なる名前からの変換、定数式の計算、自由関数で型と値を同時に明示する呼出し、既定引数の補完、auto・parameter pack・一般のポインタ引数は未対応として拒否する。無名のSFINAE引数は、後述のクラステンプレートの値比較に限って扱う。

差分ハーネスでは `diff.instances` の `N = "7u"` のような指定をC++とLeanへ渡す。非型引数とストリーム具体化を組み合わせる経路は未対応である。`tests/test_lean_model_value_templates.py` は符号付き・符号なしの境界、Bool、型との混在、明示呼出し・推論・hidden friendをサニタイザ付きC++とLeanで比較し、未対応構文の拒否も確認する。

クラス内に定義されたメンバーテンプレートとテンプレート構築子は、クラス引数に続けて関数自身のテンプレート引数を持つLean関数になる。Clangが同じ宣言の下に列挙する具体化は別の関数として重複生成しない。呼出しでは引数の型からメンバーの型引数を推論し、呼出しごとの具体化に応じて戻り値の型と必要な型クラスを置き換える。同じメンバーを符号付き整数とUInt32で呼ぶ場合も、演算は各型の演算を使う。明示的なメンバーテンプレート引数、推論できない引数、後述以外のSFINAE制約、宣言だけのメンバーテンプレートは未対応として拒否する。参照を受け取るテンプレート構築子があるクラスの同型構築も、暗黙コピーよりその構築子が優先される場合を正確に選べるまでは拒否する。回帰は `tests/test_lean_model_member_templates.py` に置く。

クラステンプレートの末尾にある無名の `std::enable_if_t<(2 <= m)> * = nullptr` は、制約を `Cpp.TemplateConstraint ((2 : UInt32) ≤ m)` の証明引数として構造体と関数へ残す。Preludeのこのクラスは命題の証明を1つ持つPropであり、公理や条件を満たすと仮定する既定instanceは置かない。具体的な差分テストでは `by decide` で条件を証明する。クラス型を使う引数・戻り値・局所変数や呼出し元へも条件を伝える。無名ポインタ引数の省略と明示的なnullptrを扱い、Clangが注入する無名パラメータの表記は同じ制約に対応させる。

現在の制約式は、整数の値パラメータ1つと非負のintリテラル1つの比較（`<`、`<=`、`>`、`>=`、`==`、`!=`）に限る。Clangが正規化した整数リテラルの値を使うため、例えば8進010は8になる。複合式、負の定数、int範囲外の定数、後述以外の型特性や関数・メンバー自身のSFINAE、名前付きの制約ポインタやnullptr以外の具体引数は未対応として拒否する。標準aliasと同名の独自aliasを混同しないため、`std::enable_if_t` の明示的な修飾を要求する。`tests/test_lean_model_class_constraints.py` は有効な境界値の出力一致と、無効な具体化をC++とLeanの両方が拒否することを確認する。

自由関数・メンバー・構築子自身の末尾の無名 `std::enable_if_t<P>* = nullptr` でも条件を証明引数として保持する。型条件Pは `std::is_signed_v<T>`、またはそれと `std::is_same_v<std::remove_cv_t<T>, __int128>` のOR、および条件全体の否定を扱う。型特性は `Cpp.TypeTraits "T" T`（isSigned / isCvInt128）へ渡す。タグはC++のテンプレート引数ごとに区別し、LeanのIntからC++の符号や128 bit型を推測する既定instanceは置かない。diffの具体化はネイティブC++でも両特性をstatic_assertで照合する。選択しなかった関数の不成立な条件を証明する必要はない。

各制約付き関数は、その条件下で翻訳・具体化する。C++本体からの呼出しでも、引数のC++整数型が分かり、対応済みの型条件で候補が1つに定まる場合は、そのオーバーロードを選ぶ。呼出しごとに型特性の値と条件の証明を明示的に渡し、既に証明した条件を呼出し元の仮定へ追加しない。差分driverではこれらの呼出し用の具体値もC++ static_assertで確認する。未知の型パラメータや曖昧な候補は推測せず拒否する。この対応だけでModInt全体の翻訳完了とはしない。回帰は `tests/test_lean_model_type_constraints.py` に置き、同じLean Intに対応する別のC++型の区別、cv付きsigned128、標準trait単独と拡張条件の区別、無効な具体化のC++/Lean両方の拒否、未選択の逆条件を確認する。

クラスの算術複合代入（`+=`、`-=`、`*=`、`/=`、`%=`）は、分解した算術で代用せずメンバーの本体を呼ぶ。解決済みCXXOperatorCallExprではCXXMethodDeclへの参照を確認し、自由関数の複合演算子をメンバーへ取り違えない。`*this` がreceiverの場合は各フィールドの更新へ戻し、返却値と更新したreceiverを保持する。文の形とreturn式中の複合代入を扱う。未解決の依存した複合代入で同名の自由関数候補がある場合は、メンバーを推測せず拒否する。

クラスをオペランドに持つ二項演算は、演算子関数の本体を呼ぶ。Clangが解決済みの場合は宣言IDと元の本体位置で対応する生成関数を特定する（クラステンプレートの具体化も元の定義へ対応させる）。未解決の式は、同じクラスの2オペランド、型パラメータなし、member候補なし、唯一のhidden friendという場合に限る。値パラメータを持つクラスは扱う。型パラメータを持つ演算子、mutable参照引数、非const receiver、競合候補は未対応として拒否する。オペランドで生じる関数呼出しを一度だけ評価し、保持した値から演算子を呼ぶ。実装と回帰は `tests/test_lean_model_class_operators.py` に置く。

クラスの明示的特殊化を主テンプレートのモデルへ置き換えることは認めず拒否する。`template struct C<...>` / `template class C<...>`（externを含む）の明示的実体化は主テンプレートのモデルを保持する。また、値クラスへの暗黙構築では、型条件で候補が一意に定まる非explicit構築子を呼ぶ。通常の構築子との順位比較が必要なら推測せず拒否する。

具体的な標準整数の抽出・挿入は `Cpp.SourceStreamRead "long" Int` / `Cpp.SourceStreamWrite "unsigned_int" UInt32` などの明示的な契約引数へ渡す。ClangのdesugaredQualTypeを使い、typedefの元の型とstdのオーバーロードを識別する。int/long/long longと、それぞれのunsigned型を扱う。longとlong longがともに64 bit/Lean Intであっても、locale facetや書式の動作を同一と仮定しない。状態・失敗/不帰還・コストは以前と同様に契約のMへ含め、既定instanceは置かない。

差分テストはこれらの型ごとに既定の十進書式を具体化し、int32の飽和とlong/long longの範囲、unsigned32の負入力、classへの書戻しを確認する。LP64の幅をnative static_assertで確認する。具体型契約だけを使う関数では無関係なtemplate具体化の型をストリームの型へ流用しない。char・bool・未対応のオーバーロードは別契約を用意するまで拒否する。`tests/test_lean_model_source_streams.py` は生成結果と任意のストリーム契約が一致する5命題もLeanで確認する。

ClangのUnresolvedMemberExprではnameが省略されることがある。その場合は直接書かれた末尾トークンからメンバー名を取り、子のbase式をreceiverとして保持する。明示objectのtarget.set(...)をthisへの呼出しに変えない。マクロ由来で名前を確定できない場合と明示template引数は、対応するまで拒否する。

UnresolvedMemberExprによる明示receiverの呼出しは、更新対象の収集にも含める。たとえばfriend内のt.set(...)がtを書き戻す場合、生成関数のtをlet mutで束縛する。呼出しの翻訳だけでなく、更新後のreceiverを保持したモデル全体のLeanコンパイルを検査する。

テンプレートの自然数変換をUInt32/UInt64へ具体化するときのNatCastは、各幅のofNatへ対応させる（2^32/2^64での還元）。具体的なC++整数からの符号なし変換と同じ値を持つ。元の型特性・演算の仮定と、整数の範囲前提は引き続き保持する。

名前空間直下の非volatileなconst/constexpr整数・Boolは、同型かつ範囲内の直接リテラル（符号付きの単項マイナスを含む）に限りLeanの `def cp.名前` へ翻訳する。参照はClangの宣言IDで対応させ、同名の仮引数や局所変数と区別する。暗黙型変換、演算や関数呼出しを含む初期化、初期値のない宣言、可変・volatileなグローバルは拒否する。この対応だけではグローバル配列や共有可変状態を扱わない。`tests/test_lean_model_global_constants.py` でC++・Lean比較と拒否条件を確認する。

名前空間直下の非テンプレート型別名は、修飾のない値型に限り展開し、Leanの `abbrev` も生成する。参照・ポインタ・const/volatileの型別名は、引数の参照性や修飾を消さないため拒否する。

`cp` 直下の名前付き子名前空間には、非テンプレート・非オーバーロードの自由関数定義を置ける。たとえば `cp::dynamic_modint::C` は `cp.dynamic_modint.C` になり、登録名は `FunctionDecl:dynamic_modint::C` になる。同じヘッダ内の呼出しは Clang の宣言 ID で解決し、状態付き関数の時計と状態も同じ宣言に対応させる。子名前空間の関数を別のヘッダの翻訳から呼ぶ依存関係は未対応。

可変グローバルは明示的な `cp.GlobalState` のフィールドにまとめる。対象は非volatileの整数・Bool・既知のクラス値と、それらの正の定数長の一次元C配列。直接参照と呼出し依存をたどり、状態を使う自由関数だけに状態引数と更新後状態の返値を付ける。参照は宣言IDで対応し、局所変数との名前衝突を避ける。固定長配列はArrayで表し、関数入口で要素数を検査する。添字の有効性は既存のvectorと同じ部品側の前提とする。

生成する非公開補助 `cp.initializeGlobals`（同名宣言があれば末尾に_を追加）は、スカラー/スカラー配列のstatic zero初期化と、クラス/クラス配列の暗黙の引数なし構築をモデル化する。クラス配列では各要素のコンストラクタを順に呼び、ループにもtickを付ける。これはC++オブジェクト寿命の証明ではない。差分ハーネスは起動時にこの補助を実行し、以降のコマンドへ状態を引き継ぐ。

名前空間の可変変数がすべて独立したゼロ初期化のスカラーである場合、メソッドからも状態を利用できる。状態型と初期化関数には宣言名に由来する接尾辞を付ける。スカラー配列やクラス値を含む名前空間状態を使うメソッド、参照引数付き関数、thread_local/externグローバル、明示初期化は拒否する。複数の状態付き呼出しや、global読取りと状態付き呼出しが同じ式に含まれる場合も拒否する。コンストラクタやメソッドの呼出しも対象となる場合は、順序が明確になるよう別の式に書く。依存ヘッダ間の共有グローバルは未対応。

非template・非overloadの自由関数の局所staticを、宣言IDごとに共有状態へ移す。対象はゼロ初期化の可変UInt32と、標準allocatorを取る空の `std::vector`。初期化の値や副作用が呼出し引数や到達順に依存しない形である。参照やポインタで返す関数、値を伴うvector初期化、volatile/thread_localは拒否する。配列の操作と費用は通常のvectorと同じ契約を使う。

1 つの型引数を持つクラステンプレートの可変な `static int` メンバー（`Edge<T>::next_id`）は、非負の `int` リテラルで初期化するクラス外定義 `template <class T> int C<T>::NAME = k;` に限って扱う。状態型は型引数 `T` と文字列のタグ（C++ での `T` の綴り）を引数に持つ構造体 `cp.GlobalState_… T tag` になり、具体化ごとの別のカウンタを表す（`int` と `long long` は Lean ではどちらも `Int` なのでタグで区別する）。状態を使えるのはそのクラスのメンバーだけで、他の可変状態との混在は拒否する。差分ハーネスは具体化の C++ の綴りをタグに使う。

非templateクラスの可変UInt32静的データは、範囲内の整数リテラルで初期化するクラス外定義に限って扱う。宣言と定義のIDを統合し、クラス内の無修飾アクセスとクラス名で修飾したアクセスを共有状態に対応させる。オブジェクトで修飾した静的アクセスは受け手の評価を伴い得るため拒否する。状態を読む・更新するコンストラクタは構築値と更新状態を返す。この形では名前空間の可変変数との混在を拒否し、状態付き呼出しの参照引数をクラス値またはストリームに限定する。競合する同時実行はモデルの対象外。モデルの状態型・初期化関数には宣言名から作る接尾辞を付けて別のモデルとの衝突を避ける。

クラス値の代入文は、Clangで選ばれたoperator=が暗黙生成され、全フィールドが具体的スカラーである場合に、右辺のクラス値で左辺を更新する。ユーザー定義代入や型変数フィールドの代入はこの規則で代用しない。`tests/test_lean_model_global_state.py` は状態の共有・shadowing・固定長・zero初期化・要素ごとの構築・暗黙代入と拒否条件を検査する。ModInt原本の全体も、元の20,000,003要素を保ってfresh生成・Leanコンパイルするが、生成の成功だけでは仕様証明を意味しない。ModIntの階乗表・二項係数の証明と全長のC++実行検査は[modint](modint.md)を参照。空配列の生成にはsource監査で許可される `Array.empty` を用いる。

uint32_tへの代入/初期化/返却の根で、型変数TとUInt32の混合剰余 `x % m` を扱う場合は、`Cpp.ModToUInt32 "T" T` を要求する。これはC++の通常の算術変換を行ってからuint32_tへ変換する式全体の純粋な契約であり、法を先にTへ変換しない。Clangが依存演算子をBinaryOperator/CXXOperatorCallExprのどちらで返しても同じ規則を使う。任意のユーザー型では契約を外から与え、整数の剰余則を勝手に仮定しない。

具体的なBool/UInt32/UInt64の契約は標準の整数演算で定義する。数学的Intを使う型束縛では、int以下の型はUInt32への昇格を先に行い、long/long long/128 bitは元の数学的整数で剰余を取る。callごとの既知の型packetから局所instanceを選び、タグは同じInt carrierの異なるC++型を区別する。差分ハーネスは直接束縛にも同じ規則を適用し、必要なLP64幅をC++のstatic_assertで確認する。符号付き/符号なし128 bitは、ソースの実際の型の範囲に収まる入力を使い、unsigned 128 bitの剰余契約では0以上2^128未満の全範囲を扱う。一般の128 bit算術は途中で折返さない条件のままである。

型がIntでも、テンプレート算術のModはC++の切捨て剰余に束縛する。ハーネスはdiff.instancesだけでなく、内部callの具体型packetからIntになる型も調べる。IntからUInt32/UInt64へのConvはofIntによる剰余変換として定義し、固定された符号なし変換で未知のinstanceを仮定しない。tests/test_lean_model_mixed_remainders.pyが負のint/long longで異なる昇格、Bool、UInt32/UInt64を比較する。

解決済みのクラス単項演算子（+/-/!/~）は、Clangの宣言IDと本体位置から、実際に選ばれたmember/free関数を呼ぶ。受け手/引数は一度だけ評価する。現状は型パラメータを含まない値クラスに限り、memberはconst、freeは可変参照引数なし、返値は参照でない場合を扱う。未解決の選択や未対応の更新/参照をNegのような算術instanceへ置き換えない。tests/test_lean_model_class_unary.pyがmember/freeの異なる意味、複数の単項演算子、一度だけの評価と拒否を確認する。

差分driverでは、Lean側のglobal状態は最初の状態付き関数呼出しで初期化し、その後の呼出しへ保持する。既に作ったクラスobjectは保持し、状態を使わないクラス演算だけなら大きな配列を構築しない。C++側の通常の起動処理は省略しない。従って状態を使わないコマンドだけの差分検査はLeanの起動ループを実行したことにはならず、起動自体はglobal用の専用検査・仕様証明で確認する。`test_lean_model_global_state.py`は大きな未使用配列、初回の状態付き呼出し前に作ったobjectの保持、後続の状態更新を回帰する。

`std::string` の長さと添字による読み取りを、実行環境の `char` の数値を入れた `Array Int` に対応させる。変更操作と部分文字列操作は対象外。固定長の `constexpr` C 配列は、全要素を同じ型のリテラルで初期化した場合に読み取り専用の `Array` に対応させる。 `cp` 直下の子名前空間では、従来の自由関数に加え、定数と型別名を修飾名付きで扱う。

型だけを持つ公開クラステンプレートの入れ子のレコードは、所属する外側の型とテンプレート引数を保った Lean の構造体へ対応させる。同名のレコードはファミリーごとに区別する。名前の衝突、入れ子の型名の隠蔽、非公開のレコード、外側にデータを持つ構造は拒否する。子名前空間の型別名テンプレートがこのファミリーの型引数をそのまま転送するときは、同じモデルを共有する。

依存型のフィールド読取りと、結果型に依存する加算・乗算・代入は `Proofs.Cpp.Lib.DependentOperations` の型クラスで表す。三項演算子の分岐は共通型への変換を含む。定義は各演算の契約を引数に取り、演算に結合則などを暗黙には仮定しない。差分ドライバで型付きの操作を指定するときは `diff.calls` で対象の宣言名を選べる。

クラステンプレートの型引数 `M` に依存する呼び出し（2026-11-19）:

- `M::f()`（引数なしの静的メンバー）は `Cpp.StaticCall "f" M R` のインスタンスの呼び出しに翻訳する。結果型 `R` は期待される型、なければ `M`。
- 定義の時点で通常の名前探索が何も見つけず、引数依存の名前探索だけで解決される 2 引数の呼び出し `op(a, b)`（Clang の `UnresolvedLookupExpr`、`usesADL` かつ候補なし）は `Cpp.AdlCall2 "op" A B R` に翻訳する。`R` は期待される型、なければ `A = B` のとき `A`。
- 型が型引数 `F` である値 `f` の呼び出し `f(x)` は `Cpp.Invoke1 F A R` に翻訳する。`R` は期待される型、なければ条件として使われる `bool`。
- 型がクラスの型引数 `F` である値 `f` のメンバー呼び出し `f.name(x)`（引数1つ）は `Cpp.Method1 "name" F A A` に翻訳する。結果の型は引数の型と同じとみなす（遅延セグメント木の `f.apply(x)`）。受け手 `f` は変更しない。実引数の `F::name` の翻訳を差分検証の具体化で与える。
- これらのインスタンスは副作用のない関数として与えられる（C++ の `M` と `F` がそうであることは利用者の前提。手数はインスタンスの `Cpp.M` が数える）。差分テストでは、`[diff] bindings` に挙げた部品のクラスを型引数に束縛でき（例 `M = "cp::MonoidMax<long long>"`）、ハーネスは静的メンバーと hidden friend（通常の多重定義解決と同じく、非テンプレートの friend を名前空間の関数テンプレートより優先）からインスタンスを作る。束縛するクラスの値は公開スカラー field で読み書きする。非公開のスカラー field を 1 つだけ持ち `operator<<`・`operator>>` を持つクラス（例 `mint = "cp::ModInt<998244353u>"`、非型テンプレート引数も可）は、C++ 側はそのストリーム演算子、Lean 側は field で読み書きする（入力は法未満の語に限る）。束縛したクラスの制約（`2 ≤ m` など）は具体値で `decide` する。

ほかに: 委譲構築子 `C(a) : C(b...) { body }` は多重定義解決で選んだ構築子で field を作ってから本体を実行する。式の中の局所整数変数の `i++`/`--i` は値を取り出してから更新する（同じ完全式で同じ変数を別に読む・変える場合は、評価順が未規定なので拒否する）。`do { body } while (cond)` は本体を先に実行し、本体の `continue` は拒否する。多重定義の候補は、既知の型の実引数がスカラーか集まり（vector・クラス）かで絞る。
