# 作業引き継ぎ

## 2026-12-12 第17弾（ユーザ承認、この順に進める）

- 第16弾は 00c2819 まで push 済み（全体ゲート141部品成功）。push は毎回ユーザの承認が必要。
1. 列の平衡二分木: 整数列への挿入・削除・区間反転・区間和・要素取得。乱数の優先度を使う treap、1操作あたり期待 O(log n)。通常の列に対する操作と結果が一致することと、期待時間のオーダーを証明。 → `library/array/sequence_treap.hpp` に登録
2. 三角形の列挙: n 頂点 m 辺の単純無向グラフの三角形を全部列挙する。次数の順に辺を向き付け、O(n + m√m)。漏れも重複もないことを証明。 → `library/graph/enumerate_triangles.hpp` に登録
3. Lyndon 分解: 列を辞書順で広義単調減少な Lyndon 語の列に分解する（Duval、O(n)）。結果が Lyndon 分解であることを証明。巡回シフトの辞書順最小の開始位置も求める。 → `library/string/lyndon_factorization.hpp` に登録
4. 有理数の二分探索: 分母・分子が N 以下の非負の有理数について、単調な条件を満たす境界の分数を Stern–Brocot 木で求める。条件の判定 O(log N) 回。境界の両側の分数が正しいことを証明。 → `library/number_theory/stern_brocot_search.hpp` に登録

## 2026-12-11 第16弾（ユーザ承認、この順に進める）

- 第15弾は 19d7fb1 まで push 済み（全体ゲート138部品成功）。push は毎回ユーザの承認が必要。
1. 最大独立集合: n 頂点（n <= 60 程度）の単純無向グラフ。次数で分岐する探索。独立性と最大性、分岐数の指数的な上界（O(1.381^n n) 程度）を証明。→ `library/graph/max_independent_set.hpp` に登録
2. 原始根: 素数 p（p < 2^63）の原始根を1つ求める。p - 1 を既存の factorize で素因数分解し、候補を 1 から順に調べる。位数がちょうど p - 1 であることを証明。候補1個の判定が O(log^2 p) であることを証明し、調べる個数には上界を付けない。 → `library/number_theory/find_primitive_root.hpp` に登録
3. 木の同型判定: 根付き木の森で、根付き部分木が同型な頂点どうしに同じ番号を付ける。子の番号の整列と辞書、O(n log n)。番号が等しいことと同型であることの同値を証明。 → `library/tree/tree_isomorphism.hpp` に登録

## 2026-12-10 第15弾（ユーザ承認、この順に進める）

- 第14弾は 673e929 まで push 済み（全体ゲート134部品成功）。push は毎回ユーザの承認が必要。
1. 長方形の和集合の面積: 軸に平行な長方形 n 個（整数座標、左 ≤ 右、下 ≤ 上）の和集合の面積。座標圧縮と平面走査、O(n log n)。どれかの長方形に含まれる単位マスの個数に等しいことを証明。→ `library/geometry/rectangle_union_area.hpp` に登録
2. min-plus 畳み込み（凸）: 凸な列 a（長さ n ≥ 1）と任意の列 b（長さ m ≥ 1）について c[k] = min(a[i] + b[j])（i + j = k）を全部の k で求める。monotone minima、O((n+m) log(n+m))。定義の最小値との一致を証明。→ `library/array/min_plus_convolution.hpp` に登録
3. 最近点対: 平面上の整数座標の点 n 個（n ≥ 2、重複可）の距離の2乗の最小値と、それを与える2点の番号。分割統治、O(n log n)。最小性を証明。→ `library/geometry/closest_pair.hpp` に登録
4. 彩色数: n 頂点の単純無向グラフの彩色数。**計算量は O(2^n n log n) に変更（2026-12-10 ユーザ承認。余りでの計算は誤りうるため、k 色で塗れる集合の表を倍々に作り二分探索する）**。求めた色数で塗れることと、それより少ない色では塗れないことを証明。 → `library/graph/chromatic_number.hpp` に登録

## 2026-12-10 第14弾（ユーザ承認: 最小有向全域木 → 全域最小カット）

- 第13弾は c34b246 まで push 済み（全体ゲート132部品成功）。push は毎回ユーザの承認が必要。
- `library/graph/minimum_arborescence.hpp` と `library/graph/global_min_cut.hpp` は証明・登録済み（第14弾の2件が完了）。次は全体ゲートと push の承認。
- 最小有向全域木: 有向グラフ（負の重みも可）と根 r について、r から全頂点に到達できる有向木の重みの最小値と使う辺。なければ nullopt。Chu-Liu/Edmonds、O(nm)、最小性を証明。
- 全域最小カット: 重み非負の無向グラフ（n ≥ 2）の頂点を空でない2組に分けるときの辺の重みの和の最小値と分け方。Stoer-Wagner、O(n^3)、最小性を証明。

## 2026-12-10 第13弾（ユーザ承認: subset_sum、オフライン動的連結性の2件をこの順に）

- 第12弾は 5dda728 まで push 済み（CI 48505210301）。
- `library/graph/offline_dynamic_connectivity.hpp` を登録済み（第13弾の2件が完了。次は全体ゲートと push の承認）。変換器はテンプレートでないクラスの `std::map` の反復子（`auto it`、`it->first`）を扱うようにした。`check_public.py --mode cpp --component X` は、依存部品も `--component` で並べないと include 検査で unknown dependency になる（全体ゲートでは起きない）。
- `library/fps/subset_sum.hpp` を登録済み（`Proofs/Math/SubsetSumMath.lean`、`Proofs/Cpp/SubsetSum.lean`）。差分テストの生成器（`verifier/diff_harness.py`）は、引数に現れないテンプレート引数を名前付きで渡すようにした。

## 2026-12-10 第10弾: interval_set

- 第9弾の残り（persistent_segment_tree、hungarian）を push（d4c4102、CI 48451539220）。全体ゲートは 121 部品で成功。
- 第10弾の承認は3件で、この順に進める: IntervalSet、二辺連結・二重頂点連結成分、約数ゼータ・gcd/lcm 畳み込み。ナップサックは候補に出したが選ばれていない（実装しない）。
- 第12弾（2026-12-10 ユーザ承認、この順）: `library/fps/subset_convolution.hpp` 、`library/segment_tree/fenwick_tree_2d.hpp`、`library/graph/steiner_tree.hpp`、`library/number_theory/mod_sqrt.hpp` は登録済み（4件完了）。次は全体ゲートと push の承認。第11弾は 2a62227 まで push 済み。
- 第11弾（2026-12-10 ユーザ承認: 補助木と Slope Trick の2件）: `library/tree/auxiliary_tree.hpp` と `library/array/slope_trick.hpp` を登録済み。push は毎回ユーザの承認が必要（第10弾は承認を得て 81051bd まで push 済み）。
- `library/number_theory/divisor_transform.hpp`（約数・倍数のゼータ・メビウス変換、gcd/lcm 畳み込み）。素数の逆数和の上界 `Proofs.DivisorMath.prime_sum_le` を自前で証明した（監査済みの Mathlib の閉包に primorial がないため）。
- `library/graph/biconnected_components.hpp`（二辺連結・二重頂点連結成分）。数学は `Proofs/Math/BiconnectedMath.lean`（単純閉路の関係の推移律 `onCyc_trans`）。
- `library/interval/interval_set.hpp`。変換器に `std::map`（反復子は位置。`docs/translation.md`、`Proofs/Cpp/Lib/OrderedMap.lean`、`tests/test_lean_model_ordered_map.py`）を追加した。

## 2026-12-10 第9弾: persistent_segment_tree、hungarian

- lcs と linear_recurrence を push（3e4af60、CI 48444838121）。全体ゲートは 119 部品で成功。
- `library/segment_tree/persistent_segment_tree.hpp`（`Proofs/Cpp/PersistentSegmentTree.lean`。`Valid m st N vs`: `vs` は版ごとの列）。承認仕様の `prod` は、`SegmentTree` に合わせて `product` という名前にした。
- `library/graph/hungarian.hpp`（`Proofs/Math/HungarianMath.lean`、`Proofs/Cpp/Hungarian.lean`。双対で最小を示す。while の測度は `shm`）。
- 第9弾の4件は実装と証明が完了。次は全体ゲート → push → 第10弾の候補を仕様付きで提案する（ユーザの承認が必要）。

## 2026-12-10 第9弾: lcs

- 第8弾を push（d100376、CI 48435428316 成功 13 分）。全体ゲートは 117 部品で成功。
- 第9弾の承認（4件すべて）: lcs / edit_distance、線形漸化式（bostan_mori(P, Q, k)、linear_recurrence(a, c, k)、`k < 2^63`）、永続セグメント木（set / prod / get、モノイドのテンプレート）、ハンガリアン法（n×m、n ≤ m、負のコスト可、O(n²m)）。この順に進める。
- `library/array/lcs.hpp`。`Proofs/Math/LcsMath.lean`、`Proofs/Cpp/Lcs.lean`。
- `library/fps/linear_recurrence.hpp`。`Proofs/Math/LrecMath.lean` と `Proofs/Cpp/LinearRecurrence.lean`（`FormalPowerSeries` の `conv_spec`・`Filled` を再利用）。

## 2026-12-10 第8弾: nearest_smaller

- 第7弾を push（43fe083、CI 48414087546 成功 16 分、113 部品）。第7弾完了。
- 第8弾の承認（4件すべて）: nearest_smaller と largest_rectangle、rollback_union_find（unite/same/size/root、snapshot/rollback、経路圧縮なし）、eulerian_trail（有向・無向、頂点列と辺番号列、なければ存在しないことを返す、Hierholzer の明示スタック）、形式的冪級数 inv/log/exp（ニュートン法と NTT、O(n log n)）。順序は nearest_smaller → rollback_union_find → eulerian_trail → 形式的冪級数。
- `library/array/nearest_smaller.hpp`。`Proofs/Cpp/NearestSmaller.lean` 1 ファイル。左右は、処理順から添字への写像 `p` を引数にした共通の補題で証明した。

- nearest_smaller を push（777eb93、CI 48427066152）。全体ゲートは 114 部品で成功。
- rollback_union_find: `Proofs/Cpp/RollbackUnionFind.lean` 1 ファイル（`WeightedUnionFind` の補題を使う）。
- eulerian_trail: `Proofs/Math/EulerMath.lean`（グラフの補題）と `Proofs/Cpp/EulerianTrail.lean`。有向・無向は次数の差の測り方だけが違う共通の補題で示す。道がないことは、次数の条件と連結性の必要性から示す。
- formal_power_series: `Proofs/Math/FpsMath.lean`（多項式の `x^n` を法とする合同）と `Proofs/Cpp/FormalPowerSeries.lean`。変換器は、依存部品の変数テンプレート、クラステンプレートの静的定数、静的局所変数の型を扱うよう拡張した。`check_public --mode cpp --component X` は、依存部品も `--component` に並べないと `unknown dependency` で失敗する。

## 2026-12-10 第7弾: bitwise_convolution（第7弾の最後）

- `library/fps/bitwise_convolution.hpp`（zeta/möbius、Walsh–Hadamard、OR/AND/XOR 畳み込みの 8 関数）。`Proofs/Math/BitwiseMath.lean`（約 2 秒）、`Proofs/Cpp/BitwiseConvolution.lean`（約 8 秒）。
- 逆変換は、1 ビットのパスの可換性と逆から示す（包除原理の和は計算しない）。畳み込みは、乗法的な核を持つ変換の一般形 `transform_conv` から示す。
- `xor_convolution` は `n` の逆元が要る（奇素数の `ModInt`）。`long long` では使えない。
- `Proofs.Cpp.Gen.Modint` を import すると `Field` が衝突するので `_root_.Field` と書く。

## 2026-12-10 第7弾: lagrange_interpolation

- `library/fps/lagrange_interpolation.hpp`（`Combination` に依存）。`Proofs/Math/LagrangeMath.lean`、`Proofs/Cpp/LagrangeInterpolation.lean`。
- 承認時の「Mathlib の Lagrange 補間と一致」は、`Mathlib.LinearAlgebra.Lagrange` が監査済みの閉包にないため、定義どおりの和（`lagrange_interpolation_spec`）と「n 点を通る次数 n 未満の任意の多項式の値」（`lagrange_interpolation_eval`）で述べた。
- 変換時の `--dep`/`--import` には TOML の `dependencies` を全部、同じ順に並べる（bridge がその順で再生成して比べる）。

## 2026-12-10 第7弾: sliding_window

- iroot を push（fad1c4e、ゲート 110 部品）。長いゲートのログは `/tmp` ではなく `.cache/` に置く（WSL の再起動で `/tmp` が消え、ゲートをやり直した）。
- `library/array/sliding_window.hpp`（`slide_min`、`slide_max`）。`Proofs/Cpp/SlidingWindow.lean` 1 ファイル（約 4 秒）。`slide_max` は順序を逆にした `slide_min` と `rfl` で一致するので、証明は `slide_min` だけで済む。

## 2026-12-09 第7弾: iroot

- centroid_decomposition を push（1f6c6ae、CI 48288406909 成功 11 分、109 部品）。第6弾完了。
- 第7弾の承認（4件すべて）: isqrt/iroot、sliding_window（slide_min/slide_max、任意の全順序、deque で O(n)）、lagrange_interpolation（f(0..n-1) mod 素数から f(x) を O(n)、Mathlib の Lagrange 補間と一致）、bitwise_convolution（部分集合の zeta/möbius、AND/OR 畳み込み、XOR は Walsh–Hadamard、長さ 2^k、O(k 2^k)）。順序は iroot → sliding_window → lagrange → bitwise。
- `library/number_theory/iroot.hpp`（`isqrt`、`iroot_le`、`iroot`）。`Proofs/Cpp/Iroot.lean` 1 ファイル（約 4 秒）。二分探索の回数はポテンシャル `phi g = log2 (g - 1) + 1` で示す。Mathlib の `Nat.log` は監査ログにないので core の `Nat.log2` を使う。
- 大きな UInt64 リテラル（2^32）はカーネルで重くなるので、C++ 側で `1ULL << 32` と書く（`hi0 : ((1 : UInt64) <<< 32).toNat = 2 ^ 32 := by decide`）。
- mvcgen の状態の組 `b` について、`b.2.1` が分解由来と let 由来で別の項になり omega が同一視しないことがある。`obtain ⟨P, I, O⟩ := b` で先に分解する。

## 2026-12-09 第6弾: centroid_decomposition（第6弾の最後）

- wavelet_matrix を push（cde8e4f、CI 48245771781 成功 11 分 39 秒、108 部品）。
- `library/tree/centroid_decomposition.hpp`（`centroid_find` と `centroid_decomposition(n, edges)`、明示スタック、依存 `csr_build`）。返り値 `(par, dep)`。
- 証明: `Proofs/Math/CentroidMath.lean`（成分 `InK`・大きさ `csz`・頂点除去での分割）、`Proofs/Cpp/CentroidDecomposition/{Find,Step,Adj,Spec}.lean`、本体 `Proofs/Cpp/CentroidDecomposition.lean`（`centroid_decomposition_spec`: `CDPost` と手数 `20 (n + m)(log2 n + 2)`）。モジュール全体のビルドは約 23 秒。
- 前提 `TreeEdges`: 0 を根とする木 `(p, d)` があり、入力の辺が `{c, p c}` と一対一に対応する。`adj_of_csr` が `csr_build` の結果から `Adj` を導く（`SccCsr.csr_arc_iff` と順位の単射性）。
- 計算量はポテンシャル `pot`（生きている頂点ごとに `(log2 n + 1 - lev)(3 + deg) + 2 + 4 deg`）で示した。各反復で手数以上に減る（`step_pot`）。`lev ≤ log2 n` は `2^dep · csz ≤ n` から出る。
- mvcgen に暗黙引数つきの仕様を渡すには `have fs := @find_spec' N p d E.rooted hn` として `mvcgen [..., fs]`。仕様の引数 `t` はコードの型（Int）に合わせた版を用意する。前提（`Adj` など）は `vcN.A` などの副目標になる。
- `check_public.py --component X` は依存部品も `--component` で並べないと `unknown dependency` になる。support の Lean モジュールは `Proofs.lean` にも import が必要。証明本体は Gen モデルを直接 import すること（bridge が確認する）。
- 証明ソースに `#` を書かない: `#[0]` は `[(0 : Int)].toArray`、`/-! # …` は見出し記号を外す。

## 2026-12-09 第6弾: wavelet_matrix

- `library/array/wavelet_matrix.hpp`（`template <int B = 30> struct WaveletMatrix`、`count_less`/`count`/`kth_smallest`）。`Proofs/Math/WaveletMath.lean`（`lv`・`rank`・`level_step`）、`Proofs/Cpp/WaveletMatrix.lean`（`WInv`、`init_spec`、`count_less_spec`、`count_spec`、`kth_smallest_spec`）。ファイル全体で約7秒。
- 構築の証明は段ごとの不変条件 `OInv`、0 を数えるループ `Z1`、安定な分割のループ `Z2`（`z2_zero`/`z2_one`/`z2_done`）を独立の補題にして、mvcgen の各ケースは補題の適用だけにした。
- `decide (…) = true` が `simpa` で落ちないとき（Decidable インスタンスの違い）は `of_decide_eq_true`/`of_decide_eq_false` を使う。
- 2回目の呼び出しが ∀ の下に残る（`count` が `count_less` を2回呼ぶ）ときは、`simp only [WP.bind]` の後に `Triple.iff.mp (f_wp …)` を手で当てる。
- 差分テストは長さ 12 以下（モデルの行の書き込みが行長に比例するため）。

## 2026-12-09 第6弾: discrete_log

- inversion_count を push（767721e、CI 48217203991 成功 11 分、106 部品）。
- `library/number_theory/discrete_log.hpp`（k ≤ 32 を直接、以降は BSGS。表は値·2^16+j を整列し `std::lower_bound`、最初の一致を冪乗で確かめる）。giant step は別関数 `discrete_log_giant`、冪乗は `discrete_log_pow`。
- 証明: `Proofs/Math/DiscreteLogMath.lean`（周期性は gcd(m, x^k) の 2 倍化と totient、素因数分解なし）、`Proofs/Cpp/DiscreteLog.lean`。
- 部分関数の呼び出しは `@[spec]` ではなく `mvcgen -trivial [f, pow_wp]` のように wp 形の仕様（`⦃fun t => Q.1 (結果) (t + 手数)⦄`、結果が非決定なら `⌜∀ r c, … → (Q.1 r c).down⌝`）を渡すと、呼び出しの後ろのループまで分解される。前提は `vcN.hx` などの副目標になる。
- `mvcgen` の既定の後処理が `2 ^ 62` の比較で再帰上限に達するので `-trivial` を付け、`post.except` は `simp` で閉じる。
- 差分テストで法を 2^31 付近にするとモデル評価が 589 秒かかった。10^6 までに抑えて 8 秒。

## 2026-12-09 第6弾（承認済み4件）: inversion_count

- Aho-Corasick を push（cf4413d、CI 48206944818 成功 11 分、105 部品）。
- 第6弾の承認（4件すべて）: inversion_count、centroid 分解、discrete_log、wavelet_matrix。順序は inversion_count → discrete_log → wavelet → centroid。
- `library/array/inversion_count.hpp`（ボトムアップのマージソート、`T` は狭義弱順序 `StrictWeak`）。`Proofs/Math/InversionMath.lean`、`Proofs/Cpp/InversionCount.lean`（`merge_spec`、`inversion_count_spec`）。本体の証明は1宣言が重いので `set_option maxHeartbeats 800000 in`（ファイル全体で約15秒）。
- mvcgen で別関数呼び出しの引数が `if` の let 変数のときは、整数引数と Nat の等式を受け取る版（`merge_spec_int`）を用意して渡す。omega が大きな文脈で遅いときは算術を独立の補題（`time_step`・`measure_step`）にする。

## 2026-12-09 Aho-Corasick（第5弾の最後）

- xorshift を push（88a5a58）。gate 104部品成功。
- `library/string/aho_corasick.hpp`（クラス `cp::AhoCorasick`、整数列・文字列の構築と `count_all`）を公開。構築は `add`（1パターン挿入）・`link_row`（1行の補完と子の失敗リンク）・`link`（根の行＋BFS）に分割し、それぞれの仕様を証明。
- Lean: `Proofs/Math/AhoCorasickMath.lean`、`Proofs/Cpp/AhoCorasickTrie.lean`（`Shape`・`add_spec`）、`AhoCorasickLink.lean`（`LInv`・`RInv`・`link_spec` で `Ready`）、`AhoCorasickCount.lean`（`count_all_spec`）、入口 `AhoCorasick.lean`（構築2種・`symbols`・文字列版、`Spec` の別名）。
- while ループ内の別関数呼び出しは `Triple.iff.mp (wp_of_triple (fun t => spec ...)) s ?_` で処理し、仮定付きの仕様を mvcgen に渡さない。ループ燃料のため `link_spec` は `節点数 + 1 < fuel` を前提にする（構築の前提ではパターン長の合計 + 2 < fuel）。
- 次: 第6弾の候補を仕様付きで提案し承認を待つ。

## 2026-12-09 xorshift の全メソッド公開（experiments 最後の1ファイル）

- 二部マッチングを push（aaac35f, c439245）。CI 48184015983 成功、約14分半。
- 利用者の判断: `log`・`cos` の精度は名前付きの前提 `NormalLibmAccuracy` とする（`is_prime` の `MRWitnessSet` と同じ扱い。`docs/trust_policy.md`）。glibc の対数・余弦の実装そのものの証明（`.cache/wip/xorshift_original_review/Glibc*`・`Log*`・`Cos*`）は打ち切り、公開には使わない。
- 試作変換器の `double` 対応（`F64`）を `verifier/lean_translate.py` に移した。除算は分母が正の浮動小数リテラルのときだけ。他の104部品の生成モデルはバイト一致（`.cache/wip/regen_check.py`）。
- Lean: `Proofs/Cpp/Lib/Binary64.lean`（丸め・隣接値・直前値の探索・`F64` 演算、名前空間 `Proofs.Cpp`）、`Proofs/Math/XorshiftMath.lean`・`XorshiftNormalMath.lean`、`Proofs/Cpp/XorshiftInterval.lean`（整数・単位・区間）、`XorshiftNormal.lean`（正規乱数）、公開入口 `Proofs/Cpp/Xorshift.lean`（`interval_fallback`・`draw_time` を追加）。
- 差分ハーネスに `double` の1トークン入出力（`<奇数の仮数>p<指数>`・`nan`・`inf`・`-inf`）と、Lean の `Float` で同じ C ライブラリを呼ぶ `F64.Libm` を追加。948件一致。
- 原本 `experiments/library/cpp/random/xorshift.hpp` の区間幅のオーバーフローと上端の丸めを修正（`docs/agent/fixes.md`）。修正後の原本と公開版は20万件でビット一致。
- Mathlib 監査に `Trigonometric.Bounds`・`Log.Basic`・`Real.Pi.Bounds` を追加（348,103宣言、nanoda 成功）。

## 2026-12-08 Xor64 の対数の表引き分岐

- `.cache/wip/xorshift_original_review/LogGeneralArithmetic.lean` は、補償和で最初の大きな丸め誤差が相殺されることを示した。`LogBinary64Rounding.lean` は、その証明が使う丸め条件を有限の二進64ビットモデルから導く。
- `LogReducedArgument.lean` は FMA と分離演算の縮約誤差を `2^-56` 以下に抑える。分離版は最初の `z - chi` の厳密性を仮定する。`LogReducedPolynomial.lean` と `LogPolynomialEvaluation.lean` は、縮約多項式の解析誤差と演算順に沿った丸め誤差を合わせて `2 * 2^-53` 以下に抑える。
- `LogTableBranch.lean` の2定理は、表引き分岐の算術について、縮約・表・指数・最初の表値加算に必要な条件の下で、結果が非正で絶対誤差が `60 * 2^-53` 以下になることを示す。依存公理は `propext`、`Classical.choice`、`Quot.sound`。ビット操作による指数と表番号の取り出し、表の各条件との接続、1付近の分岐、対象バイナリの演算順との対応が残る。 [glibc 2.36 の対数実装](https://raw.githubusercontent.com/bminor/glibc/glibc-2.36/sysdeps/ieee754/dbl-64/e_log.c)
- `check_glibc_log_table.cpp` は全表区間の端付近と区間内の乱数を使った290,640件を、ローカル glibc 2.39 の `log` とビット比較した。AVX2・FMA・FMA4 を無効にした実行は分離演算モデルと、既定の実行は縮約だけを FMA にしたモデルと全件一致した。逆のモデルはそれぞれ1件異なった。CI の Bookworm イメージ上での照合はこれから。

## 2026-12-08 Xor64 の平方根の丸めと glibc 定数表

- `.cache/wip/xorshift_original_review/Binary64Gap.lean` は隣り合う非負表現値の間隔を下側の指数から導いた。指数が切り替わる境界と非正規数の境界を含む。`Binary64Spacing.lean` は `[0, 16)` における最近接表現値との距離を `8 * 2^-53` 以下に抑え、平方根の IEC 60559 最近接丸め契約から必要な誤差上界を導いた。`GeneratedNormalError.lean` はこの定理を使い、平方根に独立の数値誤差条件を要求する代わりに最近接丸めを仮定する。生成証明と種0の証明を再型検査した。
- `LogSeries.lean` から `GlibcLogCertificates.lean` までで、glibc 2.36 の対数表128件の誤差がそれぞれ `2^-66` 以下、分割した `log 2` の和の誤差が `2^-84` 以下であることを Lean で証明した。`LogRangeReduction.lean` は表、指数、縮約引数、残る丸めの上界を組み合わせて `60 * 2^-53` 以下を導く。独立の有理数検査では、128区間で `|z / c - 1| < 1/256`、8,576組で指数項と表値の加算の表現が厳密であることも確認した。`log` の全入力保証には、C の各分岐で必要な算術上界と1付近の符号の証明が残る。 [glibc 2.36 の対数定数](https://raw.githubusercontent.com/bminor/glibc/glibc-2.36/sysdeps/ieee754/dbl-64/e_log_data.c) [対数本体](https://raw.githubusercontent.com/bminor/glibc/glibc-2.36/sysdeps/ieee754/dbl-64/e_log.c)
- `check_sincos_constants.py` は110行の正弦・余弦表と `π/2` の分割定数を有理数の区間で検査した。`CosRangeReduction.lean` は `|x| ≤ 2^-27` の分岐で `1` を返す場合の誤差と、象限の変換および角度のずれを誤差上界へ合成する定理を証明した。一般分岐での浮動小数演算の証明は残る。 [glibc 2.36 の余弦本体](https://raw.githubusercontent.com/bminor/glibc/glibc-2.36/sysdeps/ieee754/dbl-64/s_sin.c) [正弦・余弦表](https://raw.githubusercontent.com/bminor/glibc/glibc-2.36/sysdeps/ieee754/dbl-64/sincostab.c)
- 円周率と対数を追加した候補監査をローカルで実行した。Mathlib と依存パッケージは2,551モジュール。Lean カーネル再生と独立カーネルの348,103宣言が通過した。候補記録は `.cache/wip/xorshift_original_review/mathlib_audit_candidate.json`、実行ログは `/tmp/cplg-xor-mathlib-audit-candidate.log`。公開 CI は GCC 13.3.0 の Bookworm イメージを使用し、手元の差分試験は glibc 2.39 で実施した。CI 上の増分測定とランタイムとの対応確認が残る。

## 2026-12-08 Xor64 の生成モデルに正規乱数の精度証明を接続

- `.cache/wip/xorshift_original_review/NormalArithmetic.lean` は二進64ビットによる角度・平方根の引数・最後の積の丸め誤差を証明した。角度の証明は Mathlib の円周率の前後20桁の評価を使う。
- `GeneratedNormalError.lean` の `generated_normal_error` は C++ から生成した `get_normal()` に対する定理。非零の種と `NormalLibmAccuracy` の下で、厳密な二つの乱数に対する Box–Muller 式からの絶対誤差が `10^-6` 以下、状態更新が2回、手数が8 tick。精度条件は、対象範囲の `log` が非正かつ絶対誤差 `60 * 2^-53` 以下、`sqrt` が `16 * 2^-53` 以下、`cos` が `8 * 2^-53` 以下。`GeneratedNormalZero.lean` は種0の正の無限大と状態0を標準関数の特殊値の契約から証明する。両定理の依存公理は `propext`、`Classical.choice`、`Quot.sound`。
- `check_normal_contract.cpp` は GCC 13.3 の glibc 2.39 環境で縮約と数学組込みを切って実行し、種0と、非零の116,384件について結果・状態・各精度条件を照合した。四倍精度の参照との観測最大値は `2^-53` 単位で `log` が31.9978、`sqrt` が7.99907、`cos` が0.50263。最終出力は最大約 `1.054e-8`。公開に向けて対象ランタイムでの一様誤差保証、標準呼出しの正準宣言の特定、Mathlib の追加監査が残る。 [glibc の精度方針](https://sourceware.org/glibc/manual/2.39/html_node/Errors-in-Math-Functions.html)
- `verification/ListModules.lean` で生成側と証明側を合わせた import 閉包を取得した。全3,814モジュールのうち、現行監査にない Mathlib と依存パッケージのモジュールは592件。差分は `/tmp/cplg-xor-normal-mathlib-new.log`。追加監査と CI の増分実測が必要。
- `probe_math_declarations.py` の Clang 試作は、同じ AST で `<cmath>` の型指定付き参照と候補の7参照の宣言 ID が一致することを確認した。別定義の `extern "C" log` を与えた試験でも宣言 ID が一致するため、リンク先の数学ライブラリの同一性はこの方法の検査範囲に含まれない。平方根の最近接丸めから誤差を導く `Binary64Gap.lean` と `Binary64Spacing.lean` は型検査調整中。

## 2026-12-08 Xor64 の全ヘッダ生成と区間補間

- `.cache/wip/xorshift_original_review/weighted_candidate.hpp` は幅がオーバーフローする場合に `(1 - unit) * lo + unit * hi` を評価する。試作変換器 `lean_translate_binary64.py` は構築子と6メソッドを `WeightedCandidate.lean` に生成する。有限の値を有理数で表し、無限大と NaN を区別する。符号付きゼロと NaN ペイロードは数値モデルでは区別しない。 `MagnitudeSearch.lean` は `std::nextafter` が使う直前値の探索を証明した。
- `GeneratedUnit.lean` は引数なしの生成結果と状態更新を単位区間のモデルへ接続した。`WeightedSpec.lean` は有限で昇順の端点に対して区間指定版が半開区間に収まり、状態を1回進めて7 tick 以下で止まることを示す。正規乱数の生成式は `log`・`sqrt`・`cos` の解釈を引数に取り、状態を2回進めて8 tick で止まる。`NormalDomain.lean` は種が非零なら2つの丸めた乱数がともに `[2^-65, 1]` に収まることを生成モデルの状態更新から証明した。
- `OverflowInterpolation.lean` は幅がオーバーフローするなら端点の符号が逆であり、重み付き補間の各演算が有限に収まることを示す。`GeneratedIntervalError.lean` は、補正後の結果と `lo + (draw / 2^64) * (hi - lo)` の絶対誤差を、上端とその直前値の差および次の算術誤差の大きい方で抑える。幅が有限な場合の算術誤差は `(|lo| + 10 * (hi - lo)) * 2^-53 + 7 * 2^-1075`、幅がオーバーフローする場合は `8 * 2^-53 * (|lo| + |hi|) + 5 * 2^-1075`。有限の幅で最終加算だけがオーバーフローする場合も定理に含む。依存公理は `propext`、`Classical.choice`、`Quot.sound`。
- 区間指定試作は非正規数、隣接値、幅と最終加算のオーバーフローを含む1,090件で、C++ と生成モデルの出力・状態が一致し、有理数で計算した誤差が上界に収まった。C++ 原本比較は ASan/UBSan で通過し、ptrace 環境では LeakSanitizer を無効にした。既存の Vector・Polygon の生成結果はバイト一致。正式な翻訳規則への移植、正規乱数の数学関数の一様誤差条件、Mathlib の輸入範囲の監査が残る。

## 2026-12-08 Xor64 の二進64ビット境界と正規乱数

- `.cache/wip/xorshift_original_review/full_candidate.hpp` に原本の構築子と6メソッドをそろえた。原本の浮動小数コードは、区間幅がオーバーフローする有限区間と上端へ丸められる入力を持つ。試作は幅のオーバーフロー時に `std::lerp` へ切り替え、上端に達したら `std::nextafter(hi, lo)` を返す。正規乱数は丸めた単位区間の値を直接使い、元の出力と2回の状態更新を保つ。種0の正の無限大も比較対象に含めた。`compare_full.cpp` は ASan/UBSan で成功。通常域、非正規数、隣接値、最大有限値をまたぐ区間と無作為10,000種を検査した。 [C++ の線形補間](https://eel.is/c++draft/c.math.lerp) [次の表現可能値](https://en.cppreference.com/cpp/numeric/math/nextafter)
- `Binary64.lean` は非正規数の格子丸め、符号付きオーバーフロー、有限の結果の丸め誤差を型検査した。GCC が計算した加減乗除12,480件と Lean の有理数モデルが数値として一致した。`AdjacentBinary64.lean` は有限値のビット順序に対応する単調性と、正負・ゼロの直前の値を証明。`FiniteInterval.lean` は有限の下端と上端に対して直前の値が存在し、有限や無限大の中間値を半開区間内に収め、すでに区間内の表現可能値を保持することを証明した。
- `RawUnit.lean` は引数なしの補正前の単位区間値の相対誤差を `3 * 2^-53` 以下に抑えた。`NormalError.lean` は対数・平方根・余弦と各演算の誤差条件から、固定した2つの乱数に対する Box–Muller 式の絶対誤差が `10^-6` 以下になることを証明した。glibc 2.39 上の `check_normal_error.cpp` は116,384件で四倍精度の参照と照合し、観測した最大絶対誤差は約 `1.054e-8`。glibc の表は試験で観測した値なので、全入力の誤差条件を満たす根拠には使っていない。 [glibc 2.39 の精度表](https://www.sourceware.org/glibc/manual/2.39/html_node/Errors-in-Math-Functions.html)

## 2026-12-08 二部マッチングの登録と原本調査

- 承認済みの `cp::bipartite_matching` を `library/graph/bipartite_matching.hpp` に追加し、TOML・生成モデル・テスト・仕様・固定仕様台帳を登録した。固定仕様は60定理・122宣言を追加し、既存宣言の変更・削除は0件。
- 生成幅優先探索の距離と候補マッチングとの差の積を左頂点数で抑えた。生成DFSでは右の相手を更新するたびに旧距離が下がり、同じ長さの経路が残るならその右の相手はフェーズ中ずっと一致する。実際の走査済み辺とスタックを使い、その経路も遮断されることを証明した。探索済み条件、最短距離の伸び、残りのマッチ数の上界を生成ソルバーに接続し、成功フェーズ数を `2 * (Nat.sqrt L + 1)` 以下に抑えた。
- `Proofs/Cpp/BipartiteMatching.lean` の `bipartite_matching_spec` と `bipartite_matching_time` は、公開入口の停止・最大性・手数上界を示す。補助領域は幅・深さ優先探索のループ境界で辺と戻り値を含め `E + 6L + R` 要素以下。テストは総当たりと比較する5,000件、左右各10万頂点の長い増加路、生成モデルと左右の相手配列を比較する204件。公開形式の対象検査と104ヘッダーの配布ZIP展開先でのコンパイルに成功した。104部品の全件検証で276検査が成功し、独立カーネルで61,258宣言を検査した。ログは `/tmp/cplg-matching-full.log` と `/tmp/cplg-matching-audit.log`。追加6 Lean モジュールの合計は約64秒で、計測は `benchmarks/local/bipartite-matching-build/timing.txt`。作業ツリー上の登録で、まだ push していない。
- 原本 `random/xorshift.hpp` の公開版から5メソッドが欠けている。整数2メソッドは `.cache/wip/xorshift_original_review/IntegerProof.lean` で生成モデル上の範囲・毎回1状態更新・2 tick を型検査し、5,000種で原本および全幅の独立参照と ASan/UBSan 比較した。`Nonzero.lean` は状態更新の単射性と非零保存を型検査済み。浮動小数の上端丸めと種0の正規生成を再現し、`docs/experiments_findings.md` と違反一覧に記録した。二進64ビットの実験用変換器 `lean_translate_double.py` と `UnitDoubleSpec.lean` は、引数なしの補正候補を生成モデルへ接続し、結果が `[0, 1)` で手数が2 tickになることを型検査した。`UnitDoubleModel.lean` は絶対誤差を `2^-51` で抑える。試作の C++ は原本との9,098件の比較で補正すべき上端以外の結果と状態を保持し、既存の Vector・Polygon のモデル再生成はバイト一致。`IntervalDoubleModel.lean` は指数を制限しない純粋モデル上の区間生成の誤差と、上端の直前の値へ丸めるときの範囲を証明した。二進64ビットの指数境界と正規メソッドの検証、試作の正式な翻訳規則への移植が残る。
- `group.hpp` の原本照合と全件検証の結果を手書き台帳にも反映した。原本台帳の137件と5テストを再確認した。台帳と文書は作業ツリーにある。

## 2026-12-07 ソート補助の原本と二部マッチング

- 新版原本 `experiments/library/cpp/array/sort_util.hpp` の移植を更新中。出力付き座標圧縮は入力と出力が異なる vector という承認済み契約。安定ソートのモデル手数に作業用メモリ不足時の `O(n log² n)` を反映し、狭義弱順序の同値なキー、任意の添字変換、圧縮の汎用型について Lean 証明を追加した。公開 C++、テンプレート先行 include、生成モデル照合は通過済み。逆置換・逆添字ソート・圧縮で保持する vector の要素数の上界も型検査した。ローカルのビルド時間は `benchmarks/local/sort-util-build/timing.txt` に記録。公開全件検証のログは `/tmp/cplg-sort-unit-full.log`、台帳の再生成ログは `/tmp/cplg-sort-space-statements.log`。 [C++ 標準草案](https://eel.is/c++draft/stable.sort)
- 二部マッチングの `AugmentProof.lean` は生成された `augment` の停止、成功時にマッチ数が1増えること、失敗時に相手配列を保持すること、走査前後の辺カーソルを使った手数上界を型検査済み。`LayerLoopProof.lean` は生成された幅優先探索の停止と、増加路が見つからないときの探索済み集合の閉性を示す。`LayerMaximumProof.lean` は同じ判定から任意の実行可能なマッチングの辺数が現在のマッチ数以下であることを示す。これらは `.cache/wip/bipartite_matching/` にあり、公開入口のループとの接続と段数上界は作業中。
- 二部マッチングの `LayerCostProof.lean` と `LayerReachProof.lean` は生成された幅優先探索の手数上界と、探索で見つけた距離ごとの交互歩道の存在を示す。`AugmentPhaseProof.lean` は1回の深さ優先探索フェーズでマッチ数が減らず、手数が `2 + 6 * 左頂点数 + 3 * 辺数` 以下であることを示す。フェーズを補助関数へ抽出した生成モデルと C++ の公開入口は204ケースで同じ相手配列を返した。 `BlockingProgress.lean` は層を1つ進む残余辺だけの経路を遮断した後に同じ長さの増加路が残らないことを示す。深さ優先探索が遮断を満たすことと全体の段数上界を接続する作業は残る。
- ソート補助は公開103部品の全件検証に成功し、独立カーネルで59,829宣言を確認した。`f28757c9885282328e911b83c0285e273d87ab76` を push し、全18ジョブと配布が12分35秒で成功。配布 ZIP の103ヘッダーが同コミットとバイト単位で一致。 [CI](https://github.com/RTnF/CompProgLibraryGenerated/actions/runs/47842952053) [配布](https://github.com/RTnF/CompProgLibraryGenerated/releases/tag/headers)
- ソート補助の CI 中に新版原本 `experiments/library/cpp/algebraic_structure/group.hpp` と公開版を再照合した。原本30宣言、`int`・`double`・`long double` 計6,000件の ASan/UBSan 比較、公開 C++ とモデル照合、原本台帳137件と台帳テスト5件が成功。台帳追記後に公開103部品の全件再検証にも成功した。未コミットの変更はこの原本の台帳行と文書を含む。全件検証のログは `/tmp/cplg-group-inventory-full.log`。
- 二部マッチングの `VerifiedPublicProof.lean` の `bipartite_matching_spec` は、入力辺の範囲と生成モデルの燃料条件下で、公開入口の停止、左右の相手配列の整合性、辺列に対する最大性を示す。Lean の型検査に成功し、依存公理は `propext`、`Classical.choice`、`Quot.sound`。`RowsCountProof.lean` で隣接リストの総要素数が入力辺数と一致し、`LayerSuffixLinkProof.lean` で幅優先探索が返した層に沿う増加路の存在を確認した。`AugmentFailureProof.lean` が単一の深さ優先探索の失敗の意味を、`PhaseProgressProof.lean` が生成されたフェーズでのマッチ数の増加を証明する。
- `WorkspaceProof.lean` は幅・深さ優先探索のループ境界で作業配列と相手配列を含めて `E + 6 * 左頂点数 + 右頂点数` 要素以下であることを示す。公開登録の残件は、生成コードが各フェーズで最短増加路を遮断することと、最大マッチ数との差を使った平方根の段数上界を接続すること。
- 累積和 `651184d2dd15e61e9ff42da655371203b407d7c3` の本番 CI は push から13分36秒で成功。配布 ZIP の103ヘッダーを同コミットとバイト照合済み。 [CI](https://github.com/RTnF/CompProgLibraryGenerated/actions/runs/47710614682) [配布](https://github.com/RTnF/CompProgLibraryGenerated/releases/tag/headers)

## 2026-12-07 累積和の既定型復元

- 新版の原本 `experiments/library/cpp/array/cumulative_sum.hpp` に揃えて公開版2クラスの既定型を `std::int64_t` に変更。生成モデルの本体はバイト一致。保持要素数と2次元問合せの直接和の定理と、既定型の C++ 回帰および具体化 `std::int64_t` の差分を登録。証明台帳は累積和の新規宣言のみ追加。103部品の全件検証に成功し、独立カーネルで59,820宣言を確認。ログは `/tmp/cplg-cumulative-default-full.log`。
- 旧版 `experiments/library3/cpp/SegmentTree/SegmentTree.hpp` の移植を `1307ade2cb3fc039f637e3ac6d7d35fe17ead1d5` で `main` へ push。CI と配布は12分29秒で完了し、ZIP の103ヘッダーが同コミットとバイト単位で一致。 [CI](https://github.com/RTnF/CompProgLibraryGenerated/actions/runs/47703243750) [配布](https://github.com/RTnF/CompProgLibraryGenerated/releases/tag/headers)
- ユーザーは二部最大マッチングで左右の頂点数と0始まりの辺列を受け取り、両側の相手配列（未マッチは `-1`）を返す仕様を承認。空の部と重複辺を許す。反復版 Hopcroft–Karp、目標時間 `O((V + E)√V)`、追加領域 `O(V + E)`。
- 承認済みの入口を `.cache/wip/bipartite_matching/BipartiteMatching.hpp` に実装し、公開入口から生成モデルと C++ を204ケース照合。`RowsProof.lean` の `make_rows_spec` で辺列から隣接リストへの変換が辺の順序と重複を保持し、`1 + 2 * nLeft + 2 * edges.size` tick で終了することを証明した。探索本体・最大性・全体計算量を生成モデルへ接続してから公開する。

## 2026-12-07 旧版 SegmentTree の全件検証中に進めた作業

- 累積和の原本は両系列とも既定型が `ll = std::int64_t`。公開版だけ `long long` だった。`.cache/wip/cumulative_sum_default_type/restore.patch` に型復元、既定型回帰、差分対象 `std::int64_t` と 2 次元の領域・矩形和証明をまとめた。修正前後で生成 Lean 本体がバイト一致し、両原本との ASan/UBSan 比較が既定型と `double` で各1,000件ずつ成功。`Storage.lean` と `RectangleRange.lean` は、構築後の `(n + 1)(m + 1)` 要素と、矩形問合せが添字で切り出した要素の直接和を返すことを示す。
- `sort_util` は入力と出力が別の vector というユーザー承認済み契約で進める。`.cache/wip/sort_util_review/` で、弱順序の同値な要素の安定性、逆置換、汎用型の圧縮結果を型検査。独自の比較型・座標型・添字型で原本比較2,000件を ASan/UBSan で確認。`std::stable_sort` にはメモリが十分な場合と不足時の異なる比較回数の上界がある。低メモリ時を含める変換試作と新しい手数を型検査した。[C++ 標準草案](https://eel.is/c++draft/stable.sort)
- `experiments/library/cpp/algebraic_structure/group.hpp` の原本30 AST 宣言が公開版にあることを確認。両者を全 API について `int`・`double`・`long double` の各2,000件で ASan/UBSan 比較。成果は `.cache/wip/original_group_review/compare.cpp`。
- `.cache/wip/bipartite_matching/Optimality.lean` で増加路がないときの最大性と、交互探索に閉じた到達集合で検査できる十分条件を型検査。反復 BFS/DFS の C++ 試作は空部・重複辺を含む5,000件と左・右各10万頂点の長い増加路で ASan/UBSan を通過し、204件で生成モデルと一致。生成モデルの `seed_layers_ready` は初期キューに未マッチ左頂点が重複なく入り、初期化が `1 + 3n` tick 以下になることを示す。`Phases.lean` は最短増加路が伸び、残りのマッチ数との積が頂点数以下なら平方根の段数上界を導く。この2つの条件を生成ループで証明する作業は残る。

## 2026-12-06 旧版 SegmentTree の全積と公開 API

- 開発中の変更は `experiments/library3/cpp/SegmentTree/SegmentTree.hpp` の原本1件。空の `allProduct()` を修正し、公開クラスに `allProduct`・`searchProdRight`・`searchProdLeft` を追加。探索本体は新旧名で共有し、値で受け取った述語を参照で渡す。コピーもムーブもできない述語の回帰を追加した。
- 登録 Lean のビルド、公開 C++ のサニタイザとテンプレート先行 include、旧版原本との全 API 比較、探索の新旧名4,000ケースの生成モデル照合、全積の生成差分、配布 ZIP の検査が成功。Clang で原本18宣言のシグネチャを照合し、原本台帳137件を検査済み。証明台帳を全体で再生成し、変更は SegmentTree の宣言に限られることを確認。`benchmarks/local/library3-segment-tree-build/timing.txt` にビルド時間を保存。
- 2026-12-07、103部品の全件検証に成功。独立カーネルで59,806宣言を確認。ログは `/tmp/cplg-library3-stree-full.log`。
- Aho–Corasick の `.cache/wip/aho_corasick/OutputLaws.lean` は、失敗先から最長の終端接尾辞を選ぶ規則、終端列に重複がないこと、パターン ID の出力がその位置の接尾辞と一致すること、終端列の長さが出力数 + 1 以下であることを型検査済み。公開 API と生成モデルによる検証は未確定。

## 2026-12-06 空の SegmentTree の全積

- 原本 `experiments/library/cpp/segment_tree/segment_tree.hpp` と公開版の `product_all()` を修正。空の木では `M::e()` を返す。原本18宣言を再抽出し、名前空間と標準名前修飾を除いたクラス本体の一致を確認した。
- Lean の `product_all_spec` は空・非空の結果と手数を証明し、`Proofs.Cpp.SegmentTree` のビルドが成功。原本の空構築子3経路と非空の ASan/UBSan、公開版の登録 C++ 検査、生成差分3型各2,042件に成功。全体の台帳再生成ログは `/tmp/cplg-stree-empty-statements.log`。ここまで作業ツリーにあり、未 push。
- 103部品の全件検証 `python3 tools/check_public.py --mode all --jobs 2 --timeout-seconds 6600` に成功。独立カーネルで59,759宣言を確認。ログは `/tmp/cplg-segment-tree-empty-full.log`。
- `c14edb8e715e31a5978bd377be6ccb36a709e3d7` を push。16シャード、最終監査、配布が push から12分56秒で成功。公開 ZIP の103ヘッダーは同コミットとバイト単位で一致。[CI](https://github.com/RTnF/CompProgLibraryGenerated/actions/runs/47653261108) [配布](https://github.com/RTnF/CompProgLibraryGenerated/releases/tag/headers)
- 旧版 `experiments/library3/cpp/SegmentTree/SegmentTree.hpp` の `allProduct()` にも同じ不具合がある。`.cache/wip/library3_segment_tree_empty/` の修正案は原本のサニタイザ検査に成功し、既存の名前変更を除くと公開クラス本体と一致。`CumulativeSum` と `CumulativeSum2D` の既定型は原本の `ll = int64_t` と公開版の `long long` が異なる。`.cache/wip/cumulative_sum_default_type/` の試作は既存の生成モデルと本体が一致し、既定型と `double` の無作為試験が各1,000件成功。
- `sort_util` の `compress(x, unzip, offset)` は `x` と `unzip` が別の vector であることを契約とする（ユーザー確認済み）。同一 vector での範囲外読み取りは `/tmp/cplg-sort-alias.log` で再現した。`.cache/wip/sort_util_review/GenericInvPerm.lean` では `inv_perm` を添字変換が有効な任意の型へ一般化し、生成モデル上の停止・結果・手数を型検査済み。

## 2026-12-06 0-1 BFS の公開登録

- `9fa707f6c5f9e25b0cb17f673ffb673d5e1733f6` を `main` へ push。16シャード、最終証明監査、ヘッダー配布を含む CI が push から8分41秒で成功。公開 ZIP の103ヘッダーが同コミットとバイト単位で一致。[CI](https://github.com/RTnF/CompProgLibraryGenerated/actions/runs/47638849098) [配布](https://github.com/RTnF/CompProgLibraryGenerated/releases/tag/headers)
- `library/graph/bfs01.hpp` と TOML、C++ テストと生成差分ケース、`docs/bfs01.md` を追加。103部品目。 `Proofs/Cpp/Bfs01.lean` の `bfs01_spec` が結果・停止・`9 + 16n + 4m` tick 上界を、`workspace_bound` がループ境界の `m + 4n` 要素上界を示す。隣接リスト構築、行緩和、同じ距離の一層走査も生成モデルと接続。
- 0-1 BFS の C++・テンプレート先行 include・ASan/UBSan とモデル差分202件が成功。103ヘッダーの配布 ZIP は展開先だけでコンパイル確認済み。3モジュールの増分測定を `benchmarks/local/bfs01-build/timing.txt` に保存。証明台帳は既存宣言ハッシュを維持。103部品の最終監査が成功し、独立カーネルで59,758宣言を確認（`/tmp/cplg-103-audit.log`）。103部品の全件テストも成功（`/tmp/cplg-103-tests.log`）。当初のサンドボックス内実行は ptrace 下の LeakSanitizer の制約で停止したため、通信禁止のテストをサンドボックス外で再実行した。
- 原本の `search_util.hpp` と `interval_union.hpp` は全手続きについて現行公開実装を照合。整数型と比較可能な独自型の各1,000ケースをサニタイザ付きで原本と比較し、検証台帳へ生成モデル・証明・試験の根拠を登録。
- 原本 `experiments/library/cpp/number/square_matrix.hpp` の `pow(ll)` は `ll = std::int64_t`。公開側の `long long` を原本の型へ復元し、残りのクラス本体も名前空間・型別名を除いて同一と確認。公開版の生成 Lean は byte 一致。原本の全 API 回帰、公開版の登録 C++ と差分検査が成功し、原本18宣言の台帳を更新。メンバー関数ポインタを明示する呼び出し元は `std::int64_t` 型を使う。
- 旧版の `Group.hpp`、`Mapping.hpp`、`Monoid.hpp` は原本と公開側のクラス本体の一致、および型を変えた原本比較と生成モデルを確認し、検証台帳へ登録。
- Aho–Corasick の試作 `.cache/wip/aho_corasick/SuffixLaws.lean` は最長接尾辞を使った1文字遷移、失敗リンクの再帰式、テキスト走査後の接尾辞一致を型検査済み。同ディレクトリの C++ 試作は空パターンや重複を含む3000ケースで素朴な検索と一致。公開仕様の確認と生成モデルへの接続が残る。

## 2026-12-06 証明台帳の CI 修復と 0-1 BFS

- push `fcf05ce6d43f58a01302e8bf66402a796038aa62` の Actions 47306079871 は8分5秒で終了。16シャード成功、最終証明監査で `Proofs.DivisorsMath.large.eq_1` と `small.eq_1` が台帳に足りず、配布更新はスキップされた。直前の成功は 47299230654（`1a6d925`、13分40秒）。
- 台帳の再生成は `python3 tools/regenerate_statements.py` を使う。監査と同じ全体の import 順で、定理の文とそれを表す定義だけを取り出す。従来の `--modules` は廃止。再生成で定理2件を追加し、既存の文と定義のハッシュに変更なし。修正はローカル。
- `CumulativeSum`、`CumulativeSum2D`、`element_count`、`BinaryIndexedTree` の原本3ヘッダーについて、既存の公開部品との対応、汎用 Lean 定理、公開 C++ 検査と生成モデル照合を確認して検証台帳を更新。原本台帳の137ファイルのハッシュ・参照先確認とテスト5件が成功。
- ローカルで102部品の最終証明監査を再実行。35,778宣言のカーネル再生と独立カーネルの59,438宣言を確認。全件のテスト側は `/tmp/cplg-102-tests.log` に出力。
- 承認済みの 0-1 BFS は `.cache/wip/bfs01/` で作業中。2バケットの C++ 試作を Bellman–Ford と3000ケース比較し、ASan/UBSanで成功。具体化済みの整数 tuple のコピーを認識する試作変換器 `translate_bfs.py` で生成モデルを作成し、独立の Bellman–Ford と202ケースで一致。 `Bfs01Math.lean` は最短路のカット性質、処理済み頂点の再挿入を排除する定理、バケット遷移、挿入回数を抑えるポテンシャル、重複しない行走査の辺数上界まで型検査済み。生成モデルの各ループとの接続と公開登録が残る。Aho–Corasick と二部マッチングも承認済み。
- 本番変換器の具体化済みスカラー tuple の分解を拡張。STL回帰9件、Kruskal と DisjointSet の生成照合に成功。0-1 BFS の隣接リスト版 `Bfs01Rows.hpp` は構築を分離し、`BuildProbe.lean` の `build_spec` で各行の辺とその順序、および手数を証明。
- 最新の試作 `Bfs01RowStep.hpp` は1行の緩和を `relax_row` に分離。 `RowProbe.lean` の `relax_row_spec` は生成関数が純粋な `update` の fold と等しく、1行の手数が `1 + 2 * row.size` 以下であることを証明。最新の試作も ASan/UBSan 3000ケース、生成 Lean の202ケースが一致。残りは fold に対する大域不変条件と走査済み行・バケットの一意性を内外ループに接続すること。

## 2026-12-03 ライブラリ拡充: lis（最長狭義増加部分列）

- ユーザーの goal 更新: (1) experiments をすべて verify（is_prime は現状で十分、segment_tree_beats の償却 O(log² n) は後回し）、(2) CI 30 分以内、(3) 既出でないライブラリを頻出順に追加。要求仕様はユーザーの承認が必要。
- lis はユーザー指定の仕様（返り値は記事 https://miscalc.hatenablog.com/entry/2024/07/25/212618 の `cand`、N < 10^6 で最速）。`library/array/lis.{hpp,toml}`、`tests/lis.cpp`、`tests/diff/lis.py`、`docs/lis.md`。
- 実装: 前進パスは末尾との比較 1 回の高速路と分岐なし二分探索（`std::lower_bound` 版より乱数 10^6 で約 2.5 倍速）。後退パスは `tail` を層ごとの最大値として再利用。行は個数を数えてからちょうどの大きさで確保し、後ろから詰める。
- Lean（sorry なし）: `Proofs/Math/Lis.lean`（f・g・L、`mem_lis_iff`、`kept_iff`）、`Proofs/Cpp/LisSteps.lean`（`Fwd`/`Bwd`/`Rows`/`Fill`）、`Proofs/Cpp/Lis.lean`（`lis_run`: mvcgen の 20 ケースを `rename_i` で名前を付けて処理、`lis_spec`: LIS による特徴づけ）。証明は合計約 10 秒。
- push 6cc881d、CI 46941354693 成功（18 分）。
- ユーザーが承認した仕様（2026-12-03）: SCC（ACL scc_graph 契約、再帰なし O(n+m)）、座標圧縮、篩（最小素因数表 N ≤ 10^7）、CRT と 2-SAT（ACL 互換）。座標圧縮は `sort_util.hpp` の `compress` として既出だったので外した。順序は軽いものから: CRT → 篩 → SCC → 2-SAT。

## 2026-12-04 divisors_trial・euler_phi（第5弾）

- 第4弾は push 1a6d925（CI 14 分、100 部品）。第5弾の承認（4件すべて）: 0-1 BFS、約数列挙・オイラー関数、Aho-Corasick、二部マッチング。
- 約数列挙は factorize.hpp に `cp::divisors(uint64_t)`（Pollard の ρ）が既にあったため、`cp::divisors_trial`（試し割り、O(√n) 証明）として共存させた。候補提示の前に既存部品を grep すること。
- `library/number_theory/divisors_trial`（DivisorsMath: small/large、result_mem・result_sorted）、`library/number_theory/euler_phi`（PhiMath: PhiInv、phi_prime/phi_div/phi_end、Nat.totient）。Mathlib 監査に Nat.Totient・List.Range・List.Pairwise を追加。
- 差分テストは Lean のモデルも走らせるので、O(√n) の関数は n ≤ 10^7 にとどめる。
- 当時は全体モードのメモリ不足により `--modules` を使った。現行の再生成手順は2026-12-06の項を参照。
- 次: 0-1 BFS、Aho-Corasick、二部マッチング。

## 2026-12-04 gauss・mo_order（第4弾の残り）

- xor_basis は push 8e4f3c0（ゲート 98 部品通過）。
- `library/number/gauss.{hpp,toml}`（determinant / matrix_rank / linear_solve、依存 modint は差分テスト用、モデルは `--import Proofs.Cpp.Gen.Modint --dep library/modint/modint.hpp` で生成）。差分テスト用に `Proofs/Cpp/GaussOps.lean`（ModInt の Neg・DecidableEq）。
- Lean: `Proofs/Math/GaussMath.lean`（ブロック三角の行列式、行基本変形と解の集合）、`Proofs/Cpp/Gauss.lean`（Rep、OInv/RInv/KInv、SolEq/Ech/EInv/KR/NR、determinant = Matrix.det、linear_solve の解・解なし、matrix_rank = Matrix.rank は ker_eq＋階数退化次数＋rank_rref）。matrix_rank は linear_solve と同じ消去を右辺 0 で回す。
- `check_public --component X` は選んだ部品だけで依存を解決するので、依存がある部品は `--component modint` も付ける。
- `library/array/mo_order.{hpp,toml}`、`Proofs/Math/MoMath.lean`（step_le・cost_le・mo_bound）、`Proofs/Cpp/MoOrder.lean`。
- 第4弾（BinaryTrie・XorBasis・Gauss・Mo）完了。次は第5弾の候補を提示して承認を得る。

## 2026-12-04 xor_basis（第4弾）

- binary_trie は push 9044439（ゲート 97 部品通過）。
- `library/number/xor_basis.{hpp,toml}`（`template <int B = 64> class XorBasis`、b_[i] は最上位ビット i の基底か 0）、`tests/xor_basis.cpp`、`tests/diff/xor_basis.py`（B = 8/64）、`docs/xor_basis.md`。
- Lean: `Proofs/Cpp/XorBasis.lean` の 1 ファイル（InSpan、Echelon、消去 redFrom の線形性 → `red_zero_iff`・`echelon_top`、BInv、insert/contains/max_xor/rank/init の仕様、`rank_dim`）。
- 次: Gauss（草稿 .cache/wip/gauss、determinant・linear_solve 証明済み、matrix_rank は消去部分まで流用済み）、Mo の順序。

## 2026-12-04 binary_trie（第4弾）

- li_chao_tree は push a7fb05b（ゲート 96 部品通過）。
- 第4弾の承認（ユーザーが4件すべて選択）: BinaryTrie、XorBasis、Gauss（det/rank/solve）、Mo の順序。
- `library/set/binary_trie.{hpp,toml}`（`template <int B = 30> class BinaryTrie`、値は unsigned long long、子は c0_/c1_ の 2 配列）、`tests/binary_trie.cpp`、`tests/diff/binary_trie.py`（case_args で B = 3/30/63）、`docs/binary_trie.md`。
- Lean: `Proofs/Cpp/BinaryTrie.lean` の 1 ファイル（接頭辞 pfx・UInt64 ビット補題 bit_u64/or_bit_u64、TInv＝Shape（pre 写像・単射・子・親）＋cnt＋absent、insert/erase/count/min_xor/kth/init/size の仕様）。
- for ループ内の早期 return: 不変条件の「返した」側に `xs.suffix = []` を入れると step の検証条件で矛盾にできる。
- 次: XorBasis（草稿 .cache/wip/xorb、contains・max_xor・insert 証明済み）。

## 2026-12-04 li_chao_tree（第3弾の最後）

- manacher・weighted_union_find は push e24fe0d（ゲート 95 部品通過）。
- `library/segment_tree/li_chao_tree.{hpp,toml}`（クラス `cp::LiChaoTree<T>`、xs は狭義単調増加、節点配列 4n+4、`add_line` は三項演算子で分岐を減らした形）、`tests/li_chao_tree.cpp`、`tests/diff/li_chao_tree.py`、`docs/li_chao_tree.md`。
- Lean: `Proofs/Math/LiChaoMath.lean`（val、between/beyond、path・Node・node_lt・node_depth・node_unique、choose_facts）、`Proofs/Cpp/LiChaoTree.lean`（TInv、AddInv・Mid・mid_narrow、step_facts/leaf_facts をモデルの式に合わせた step_int、init/add_line/get_min の仕様）。
- `while(true)` 内の早期 return は状態の Option になる。done 不変条件で `z.1 = some st'` を述べ、事後の h_2 は none との矛盾で閉じる。
- 次: 第4弾の候補を提示して承認を得る。

## 2026-12-04 manacher・weighted_union_find（第3弾）

- hld は push 2d9cf04、CI 47131401229 成功（13 分、93 部品）。
- 第3弾の承認（ユーザー「残り3つは承認する」、最小費用流は graph_flow.hpp に既出のため除外）: WeightedUnionFind、manacher、LiChaoTree。
- manacher（library/string）: 区切り付き 2n-1 列で奇数 Manacher を1回。Lean: ManacherMath（E 同値関係、mirror_init/exact、pal_iff、answer）、Cpp/Manacher（MainInv、kInit_ok）。
- weighted_union_find（library/union_find）: 再帰なし 2 パス経路圧縮。Lean: WufMath（Sat・Conn・determined）、Cpp/WeightedUnionFind（VS 不変条件、DisjointSet の SizeCertificate・exactSizes_link を影の DisjointSet で再利用、link_vs）。abel は `import Mathlib.Tactic.Abel`。
- 文の再生成がメモリ不足で止まるときは memguard に `--reserve-mb 1200`。
- 次: LiChaoTree（草稿 .cache/wip/lichao、C++ 総当たり確認・翻訳済み）。

## 2026-12-03 hld（重軽分解）

- kruskal は push 7ece501、CI 47087476565 成功（10 分、92 部品）。
- `library/tree/hld.{hpp,toml}`（クラス `cp::HLD`、位置は BFS 順にブロックを割り当てる＝重い子優先の前順序）、`tests/hld.cpp`、`tests/diff/hld.py`、`docs/hld.md`。
- Lean: `Proofs/Math/HldMath.lean`（Rooted、Desc、sz、`block`・`positions`）、`Proofs/Cpp/Hld.lean`（TreeAdj、BfsInv/SizeInv/PosInv/PosIn、`Valid`、init/pos/order/subtree/lca/path の仕様）。
- 不変条件はパターン `fun ⟨..⟩` でなく射影 `st.2.2.1` で書く（omega が原子を分けるため）。呼び出し先の let は `simp only [...] at h ⊢` で展開する。
- これで第2弾の承認済み4件（combination・prefix_function・kruskal・HLD）が完了。次は新しい候補を提示して承認を得る。

## 2026-12-03 kruskal（最小全域森）

- prefix_function は push fae8a9c（91 部品）。
- `library/graph/kruskal.{hpp,toml}`（依存 disjoint_set、`std::tuple<int,int,T>` の辺リスト、戻り値 `(total, chosen)`）。
- 翻訳器: 依存部品の非テンプレートクラス（DisjointSet）の呼び出しに対応。差分ハーネス: C++ 側の `std::tuple` の読み込み。
- Lean: `Proofs/Math/KruskalMath.lean`（Conn・Forest・comps、`forest_length`、`sum_le_of_count`、`msf_of_cycle`、T は全順序加法モノイド）、`Proofs/Cpp/Kruskal.lean`（DisjointSet の三つ組 `ds_init/ds_same/ds_unite`、不変条件 `Inv`、`kruskal_spec`）。mvcgen に渡す呼び出し先の仕様は、頂点数のような引数を部分適用しておく（そうしないと手数などに誤って単一化される）。
- 容量: `.tools/elan` のツールチェーンを `~/.elan` への symlink に（3GB 減）。`.cache/wip` の古い草稿の削除はユーザーの手動実行待ち（一覧 /tmp/wip_del.txt）。
- 次: HLD。

## 2026-12-03 prefix_function（KMP）

- combination は push f03ffaa、CI 47069962783 成功（10 分、90 部品）。
- `library/string/prefix_function.{hpp,toml}`（`prefix_function`・`find_all`、string と vector<T>）、`tests/prefix_function.cpp`、`tests/diff/prefix_function.py`、`docs/prefix_function.md`。
- Lean: `Proofs/Math/KmpMath.lean`（border・一致状態）、`Proofs/Cpp/PrefixFunction.lean`（`pf_spec` 1+5n、`find_all_spec` 4+5(n+m)、string 版）。while ループは `WhileInv`（measure は k）、償却はポテンシャル `c + k`。呼び出し先の仕様は前提を事前条件に入れた版（`pf_spec'`）にすると mvcgen が実引数に適用できる。
- 次: kruskal、HLD。

## 2026-12-03 combination（二項係数テーブル）

- two_sat は push 220d6c7、CI 47041277665 成功（10 分）。第2弾の承認済み仕様: Combination<mint>(N)、prefix_function/find_all（KMP、草稿 `.cache/wip/kmp/`、KmpMath.lean は通る）、kruskal、HLD。この順に進める。
- `library/modint/combination.{hpp,toml}`（`cp::Combination<mint>`、依存 modint）。逆元は `mint(1) / fact[N]`（`inv()` メソッドより差分ハーネス・mvcgen で扱いやすい）。H は C を呼ばず同じ式を直接書く（mvcgen が呼び出し先の仕様を適用できなかったため）。
- Lean: `Proofs/Math/CombMath.lean`、`Proofs/Cpp/Combination.lean`（汎用 `mint` → 体 `F` の写像 `Rep`、`init_spec` 3+4N 手、fact/inv_fact/C/P/H の仕様）、`Proofs/Cpp/CombinationOps.lean`（ModInt の Zero/Div インスタンス）、`Proofs/Cpp/CombinationModInt.lean`（`rep_modint`、`hchar_modint`）。
- 差分ハーネス拡張: `[diff] bindings` のクラスが非公開スカラー field 1 つ＋ストリーム演算子なら C++ 側はストリームで入出力、非型テンプレート引数（`cp::ModInt<998244353u>`）を受け付け、束縛クラスの制約を decide する。既存の disjoint_sparse_table・graph_list・graph_flow の bridge は再確認済み。

## 2026-12-03 two_sat（2-SAT）

- scc は push cb782fe、CI 47035156090 成功（9 分）。
- `library/graph/two_sat.{hpp,toml}`（クラス `cp::TwoSat`、依存 scc・csr_build、ACL two_sat 契約）、`tests/two_sat.cpp`、`tests/diff/two_sat.py`、`docs/two_sat.md`。
- Lean（sorry なし）: `Proofs/Math/TwoSatMath.lean`（`path_sound`、`unsat_of_scc`、`sat_of_order`）、`Proofs/Cpp/TwoSat.lean`（`Valid`、init/add_clause/answer、`satisfiable_spec`。scc の呼び出しは Int 引数版 `scc_spec_int`）。
- これで承認済みの拡充候補（SCC・篩・CRT/2-SAT、座標圧縮は既出）がすべて完了。次は新しい候補をユーザーに提示して承認を得る。

## 2026-12-03 scc（強連結成分、Tarjan 法）

- sieve は push ec0de63、CI 46998170001 成功（11 分）。
- `library/graph/scc.{hpp,toml}`（依存 csr_build、ACL scc_graph::scc 契約、再帰なし）、`tests/scc.cpp`、`tests/diff/scc.py`、`docs/scc.md`。
- Lean（sorry なし、約 14 秒）: `Proofs/Cpp/SccInv.lean`（不変条件 `Inv` 30 項目）、`SccSteps.lean`（根・新しい頂点・既訪問・非根終了・根終了の 5 ステップ、取り出しループ）、`SccPot.lean`（ポテンシャル）、`SccCsr.lean`（CSR 弧 = 入力辺）、`Scc.lean`（mvcgen 41 VC、`scc_spec`）。
- mvcgen の知見: let と射影が混ざると omega が同じ項を別の原子と見るので、各 VC の冒頭で let を全部 `simp only [...] at *` で展開し、状態の組を `obtain ⟨...⟩ := b` で分解する。`rw` で Decidable の motive エラーになる所は `simp only`。
- 次: 2-SAT（`.cache/wip/twosat/two_sat.hpp`、C++ 検査済み）。

## 2026-12-03 sieve（線形篩・最小素因数表）

- crt は push e823714、CI 46990010475 成功（10 分）。
- `library/number_theory/sieve.{hpp,toml}`（クラス `cp::Sieve`: size/spf/is_prime/primes/factorize）、`tests/sieve.cpp`、`tests/diff/sieve.py`、`docs/sieve.md`。承認仕様の O(N log log N) はメルテンスの定理が要るので、線形篩で O(N) を証明（仕様より速い）。
- Lean（sorry なし）: `Proofs/Math/SieveMath.lean`（`Written`、`written_succ`、`minFac_mul`）、`Proofs/Cpp/SieveSteps.lean`（`Outer`/`Inner`/`phi` ポテンシャル/`FacInv`）、`Proofs/Cpp/Sieve.lean`（`init_spec` 3 + 5N 手、メソッド 5 本、`factorize_spec` 2 + 5 bitWidth x 手）。
- mvcgen の小技: ループ変数 `cur` は `obtain ⟨i, hi⟩ : ∃ i : Nat, i = …` と `subst` で Nat に置き換えると `toNat` が消える。let で束縛された名前は `simp only [名前] at *` で展開。break のある `for` の done は全体の prefix で不変条件を要求されるので、break 後に残りの要素も条件を満たさないこと（素数表の単調性）を示す。

## 2026-12-03 crt（中国剰余定理）

- `library/number_theory/crt.{hpp,toml}`（依存 inv_gcd・safe_mod、public_declarations に依存先の宣言も並べる）、`tests/crt.cpp`、`tests/diff/crt.py`、`docs/crt.md`。
- Lean（sorry なし）: `Proofs/Math/CrtMath.lean`（`merge_dvd`、`merge_gen`）、`Proofs/Cpp/Crt.lean`（`Good`、`step`、`crt_spec`。mvcgen 19 ケース。早期 return のあるループの状態は `Option × 状態`、途中の反復では `ret = none` を不変条件で保証するため、`xs.suffix = []` を some 側に入れた）。
- `--component` で依存部品を持つ部品を検査するときは依存先も `--component` に並べる（`unknown dependency`）。

## 2026-12-02 geometry（vector/line/polygon）の移植（push 61277bb、CI 46779727077 成功 12 分、80 部品）

- 部品 `vector`・`line`・`polygon`（`library/geometry/*.{hpp,toml}`、名前はファイル名と一致させる規則のため。Lean は `Proofs.Cpp.{Vector,Line,Polygon}`、モデル `Gen/{Vector,Line,Polygon}.lean`）。公開定理 `Proofs/Cpp/{Vector,Line,Polygon}.lean`、証明 `Proofs/Cpp/Geometry/{Vector,Line,Polygon,Hull}.lean`、`Proofs/Math/ConvexHull.lean`、`Proofs/Cpp/Lib/{Real,SortBy}.lean`。support.toml と Proofs.lean に登録、原本比較を checks に追加、`docs/geometry_*.md`、`docs/translation.md` に新しい構文、experiments_status 更新。
- 凸包: 実行の証明（`convex_hull_spec`、内外の while ループ、償却 tick `ticks + 8k ≤ base + 17i`）と数学（`hull_correct`: Plücker の推移律、鎖の不変条件 `Inv`、反転で上側の鎖、接続点の真の左折は非共線から）。strict/非strict（相異なる点）の両方。
- 浮動小数は Rat。`long double` の誤差は未証明と明記。
- 差分ハーネスの value_classes はスカラーか表示できるクラスのフィールドだけのクラスに限る（square_matrix の C 配列、tree_full_dp のフィールドなしクラスで壊れた）。次: library3 の一部の項目。

## 2026-12-01 fps/convolution.hpp（NTT）の移植（公開済み）

- 公開: `library/fps/convolution.{hpp,toml}`、`tests/convolution.cpp`、原本比較 `tests/test_convolution_original.py`（support.toml の checks に追加）、差分 `tests/diff/convolution.py`、`docs/convolution.md`、fixes.md（`countr_zero_constexpr` の `1 << 31`）、experiments_status を「済」に更新。
- Lean はすべて sorry なし: `Proofs/Cpp/Convolution/{ModIntOps,Scalar,Root,ModZ,Calls,Info,Twiddle,Butterfly,InvStage,ButterflyInv,Conv,Primes,ConvLL}.lean`、`Proofs/Math/{PrimitiveRoot,PrimitiveRootSearch,NttMath}.lean`。公開定理 `Proofs/Cpp/Convolution.lean`（`Proofs.Cpp.Convolution.Spec.*`、関数ごと）。16 モジュールを support.toml と Proofs.lean に登録済み。
- `convolution_fft`: butterfly/butterfly_inv の評価の性質 + ω の位数が 2^h（`om_inj`）+ 次数 < 2^h の一意性（`coeffs_zero`、`coeff_of_eval`）で係数を復元。`convolution_naive` は処理済みの組の部分和 `psum`/`NaiveSt`。
- `convolution_ll`（`ConvLL.lean`）: 法の素数性は試し割りの平衡木（`Primes.lean`）。`crt_core`（CRT の和 X ≡ r mod M、X = r + kM、`offset_table` で diff % 5 から k を復元）、`ll_value`（UInt64 演算を toNat で接続）。
- 重要な落とし穴（lessons.md 2026-12-01、memory）: 64ビットの大きなリテラルを値に持つ let を含むモデルへ mvcgen すると、kernel がリテラルを1ずつ剥がして OOM（WSL が落ちた）。生成モデルの写し `ll_param P1 P2 P3`（リテラルを引数化）を証明側に置き、`cp.convolution_ll a b = ll_param 754974721 ... a b := rfl` で接続した。重い Lean は memguard（上限 9GB、Mathlib の import だけで約 7GB）、新しい mvcgen 対象はまず低い maxHeartbeats で試す。omega は巨大係数の `∣` 仮定や let 値で詰まるので、`clear`/`clear_value` してから使う。
- statements 再生成（`LEAN_NUM_THREADS=1`、memguard。Proofs.lean に部品の proof `Proofs.Cpp.Convolution` も必要）、`import Mathlib` 全体は監査違反なので個別 import、Mathlib 監査に Polynomial.Roots・FieldTheory.Finite.Basic など5モジュールを追加（`tools/audit_mathlib.py`、289,655宣言）、翻訳器の明示テンプレート引数の検査を元の規則に戻した。全件 gate（77部品、`--timeout-seconds 10800`）成功。`d55f610` を push、[CI 46593088086](https://github.com/RTnF/CompProgLibraryGenerated/actions/runs/46593088086) 成功（18分）。
- 次: geometry 3本（`long double`、`Vec2<T>` を型パラメータで翻訳し順序体（Rat）上で証明、`long double` の誤差は別途か「誤差未証明」として台帳へ）、library3 の一部。

## 2026-11-30 tree.hpp（Tree クラス）の移植（公開済み）

- 目標: `experiments/library/cpp/tree/tree.hpp` の `Tree<Cost, E>` を 1 クラスのまま `library/tree/tree.hpp` に公開する（ユーザーの goal「./experiments をすべて verify」の残り: tree.hpp、fps/convolution.hpp、geometry 3 本、library3 の一部）。
- 公開ヘッダ（原本からの変更は cost_depth_ を Cost に、visited を vector<bool>、再帰ラムダを非公開メンバー `full_tree_dp_dfs`、build_ancestor の段数を最低1）、翻訳器の拡張、差分テスト・C++テスト・原本比較テストは済。
- Lean はすべて sorry なし: `Proofs/Math/{TreeMetric,TreeReroot,TreeDiameter,TreeDfs,TreeSearchSpec,TreeLca,TreeAgree,TreePathDfs,TreeRerootDp}.lean`、`Proofs/Cpp/Tree/{BuildDepth,State,Diameter,Init,Ancestor,Lca,RootRow,ParentTree,Path,Ready,FullDp}.lean`。公開定理は `Proofs/Cpp/Tree.lean` の `Proofs.Cpp.Tree.Spec.*`（alias、メンバー関数ごと）。`full_tree_dp` は生成モデルの値 `Full` と、根に依存しない意味づけ（一意な辺の値 `V` の族、`consistent_unique`・`full_meaning`）まで。
- 20 モジュールを `verifier/support.toml` と `Proofs.lean` に登録済み。`docs/tree.md`、fixes.md の2件（cost_depth_ の int 切り詰め、1頂点の build_ancestor）、experiments_status 更新済み。
- 全件 gate（76部品）成功。証明監査は `#` の字句を禁止するので `#[]` を `List.toArray []` に置き換えた。`1b43af6` を push し、[CI 46408350814](https://github.com/RTnF/CompProgLibraryGenerated/actions/runs/46408350814) は15分45秒で成功。配布ZIPの76ヘッダーに同じ `tree.hpp` が入っていることを確認した。
- 次: `fps/convolution.hpp`（NTT）、geometry 3本、library3 の一部。

## 2026-11-29 文字列アルゴリズム

- `library/string/{lcp_array,z_algorithm}.hpp` に文字列・整数列版を追加。LCP の入力は空でない列とその suffix array、Z は空入力を扱い非空なら `z[0] = n`。文字列の suffix array は符号なしバイト順を前提とする。両部品で最長共通接頭辞の結果と停止、線形手数、配列のサイズを生成モデルに接続した。共通の接頭辞と辞書順の補題は `Proofs/Cpp/Lib/{CommonPrefix,SuffixOrder}.lean`。
- 公開2部品のテンプレート先行 include・ASan/UBSan、4整数型の生成モデル照合、公開74ヘッダーの配布 ZIP の単独・一括コンパイルが成功。宣言台帳の既存 HEAD 宣言に変更なし。ビルド差分、全件検査と配布のログは `benchmarks/local/string-algorithms/`。 直列の全件ゲートは74部品・210検査で成功。Lean 再生6モジュールと独立カーネル32,307宣言を確認した。
- `library/string/suffix_array.hpp` に SA-IS の3オーバーロードを追加。文字列は符号なしバイト順、有界整数列は直接バケット、一般整数列は順序を保つ座標圧縮。空入力を含む3値の全88,573列、整数4型の境界値、両 char 符号モード、40万要素の反復列を公開テストで検査した。
- `Proofs/Cpp/SuffixArray/` では初回の左右誘導が LMS 部分列順を作ること、名前列の接尾辞順を元の LMS 接尾辞順に戻せること、最終の左右誘導が接尾辞順の順列を作ることを生成モデルに接続した。縮約列の半減と各段の作業領域の和も証明した。公開入口3つは `Proofs/Cpp/SuffixArray.lean`。同名の非テンプレートオーバーロードを引数型で区別できるよう公開宣言抽出を拡張した。公開75ヘッダーの単独・一括コンパイルが成功。計測と全件検査のログは `benchmarks/local/string-algorithms/`。
- suffix array の定理台帳更新で既存宣言の削除・変更は0件。独立した監査で Lean 再生40モジュール、nanoda 35,266宣言が成功。CI 分割の見積もりとローカルの実測は `benchmarks/local/string-algorithms/`。
- 全件ゲートで公開75部品・212検査が成功。配布 ZIP の75ヘッダーは作業ツリーのソースとバイト単位で一致した。

## 2026-11-29 Disjoint Sparse Table

- `library/segment_tree/disjoint_sparse_table.hpp` に静的モノイド区間積と `LeftmostArgMin<T>` を追加した。半開区間で空区間の積は単位元。最小値が同じなら小さい添字を選び、空区間の添字は `-1`。非可換の行列積でも結合順序を C++ で検査した。
- 生成モデルの構築、区間積、左端 argmin と格納要素数を `Proofs/Cpp/DisjointSparseTable.lean` で証明した。積・最小・argmin の3具体化で各8,795件の出力が一致。ASan/UBSan、テンプレート先行 include、配布ZIPの72ヘッダーの単独・一括コンパイルが成功した。計測と結果は `benchmarks/local/disjoint-sparse-table/`。定理台帳の既存宣言に差分なし。並列実行で既存の ModInt 補助検査が空きメモリ不足で停止し、直列の全件ゲートで公開72部品の206検査が成功した。Lean 再生5モジュール、独立カーネル31,985宣言も成功。

## 2026-11-28 の原本検証

- TreeSet の AVL 版を含む `1cad35eceef2fd76d7657400fdc78f5bca685288` の [CI 46142797681](https://github.com/RTnF/CompProgLibraryGenerated/actions/runs/46142797681) は18ジョブすべて成功。開始から完了まで8分25秒で、配布ZIP内の70ヘッダーは対象コミットの全ヘッダーとバイト単位で一致した。
- `experiments/library3/cpp/Graph/UnionFind.hpp` を `library/union_find/disjoint_set.hpp` の `cp::DisjointSet` へ移植。生成モデルから全メソッドの結果と停止、成分の要素数、経路上の全頂点の圧縮、各問い合わせと併合の最悪時対数手数を証明。差分1,227出力、原本と公開版の ASan/UBSan、テンプレート先行 include、配布ZIP内71ヘッダーの単独・一括コンパイルが成功。定理台帳の既存宣言の変更は0件。公開入口6件の Lean 再生と独立カーネル3,377宣言も成功。最初の全件ゲートは並列の補助検査が空きメモリ不足で停止した。直列の全件ゲートで71部品・204検査、Lean 再生7モジュール、独立カーネル31,430宣言が成功した。再走査では72ファイルの宣言と原本台帳137件を確認した。測定・検証ログは `benchmarks/local/disjoint-set/`。 コミット `0fcb2d1` の [CI 46149868485](https://github.com/RTnF/CompProgLibraryGenerated/actions/runs/46149868485) は11分21秒で全18ジョブ成功。配布ZIPの71ヘッダーは同コミットとバイト単位で一致。
- `.cache/wip/legacy_affine/` に `experiments/library3/cpp/AlgebraicStructure/Mapping.hpp` の試作を作成。異なるテンプレート引数同士の乗算を既存の `MulResult` に、積の中間型からの加算と戻り型への変換を `AddResult` と `Conv` に翻訳し、`Spec.lean` に構築・合成・逆写像・異種型の適用の証明を置いた。原本と試作の C++ で値渡し、混合整数、浮動小数、ユーザー定義型の中間積と和を検査し、生成モデルとの照合は `T=int,U=long long` と逆の組み合わせで各364出力が一致した。変換器本体への反映、浮動小数の誤差評価、正式登録が残る。
- `array/element_count.hpp` は `.cache/wip/element_count_check/self_elements.cpp` で、添字演算がコンテナ自身の型を返す場合に原本が動き、公開版は `value_type` がなくコンパイルできないことを再現した。試作 `compat.hpp` はこのケースと標準コンテナの ASan/UBSan を通る。変換器はコンセプト宣言を拒否する。2つの明示的実体化定義を除いても生成 Lean がパスのコメント以外で一致することと、ループの出力配列の領域上界を `Space.lean` で確認した。
- `experiments/library/cpp/union_find/` の2原本はバイト単位で同一で、クラス本体は名前空間と `std::` の修飾を除くと公開 `UnionFind` と同じ。両原本を公開版と同じテストで ASan/UBSan 検査した。`.cache/wip/union_find_contracts/Spec.lean` では `DisjointSet` との生成モデルの等価性を使い、既定構築を含む7入口について、成分の要素数、根の個数、経路全体の圧縮、結合結果、対数手数の定理を `UnionFind` 側に移した。定理の登録と台帳更新は次回の検証単位に残す。
- `.cache/wip/geometry_order/` の C++ 回帰で、原本 `Vec2<long double>::compare_x` の循環と、同じ象限内での `compare_arg` の比較不能関係の非推移性を再現した。`Counterexample.lean` は正の許容誤差を持つ有理数モデルで同じ反例を証明する。幾何部品を移植するときは、ソートに使う順序と幾何判定の許容誤差の両方を検証する。
- 同ディレクトリの並べ替え修正案では、`Polar.lean` が有理数の象限・傾きによる比較の推移性と、比較不能関係の推移性を証明する。`exact_product.hpp` の浮動小数の積比較は、`float`・`double`・`long double` について各80,625件を16進浮動小数表記から復元した整数演算と照合した。C++ の比較順序の修正案も ASan/UBSan 回帰を通過した。変換器への接続と原本の移植は残る。
- `.cache/wip/legacy_monoid/` では旧 `library3` の `MonoidMul` の4入口を現在の公開モデルに対応させ、任意の係数型で値と手数の一致を証明した。原本と公開版の照合は整数、浮動小数、ユーザー定義の積で ASan/UBSan を通過した。`.cache/wip/legacy_group/` では旧 `GroupSum` と `GroupAffine` の10入口を生成し、値と手数を証明した。旧 `GroupSum::inv` の `0 - x` を生成モデルに残している。正式登録と原本台帳への接続は残る。

## C++23 への移行

- 公開70部品、GCC 13.3.0・Clang 22.1.4 の検査、翻訳・差分ハーネス、配布ZIP検査を `-std=c++23` に揃えた。調査用に旧規格を指定できる。
- `doubling`、`tree_lca_same_depth`、公開ラッパー `bit_width_u64` は `std::bit_width`、公開ラッパー `countr_zero_u64` は `std::countr_zero` を使用する。`tree_lca_same_depth` は必要な行だけを持つ表を受け付ける。`Interval` は原本の既定の三方比較と既定の等値を使用する。ほかの比較は通常の演算子式で呼び出す。
- 5部品の生成モデル・Lean 証明・仕様台帳を更新した。GCC の通常実行・ASan/UBSan、5部品の差分テスト、配布ZIP検査、Lean 全ビルドを確認した。C++23 コミット `6e8a22a` の公理・仕様監査と独立カーネルによる30,419宣言の検査も成功した。
- 持ち込みソースの台帳を更新した。137件の構文、69件のコンパイル・リンク、72件の宣言抽出が C++23 で成功した。
- `check_public.py --mode tests` の全201項目と `--mode audit` が成功した。配布ZIPは個別70ヘッダと一括 include を C++23 で検査した。

## 2026-11-19 の状態

- 登録56部品はすべて新方式（`lean_model`）。monoid_lazy を 104cc0f で push。104cc0f の CI は失敗（23分）: `diff_harness.py` と新方式テストが `.tools/elan/bin/lake` を固定で使い、CI（PATH の lake）で FileNotFoundError。`lean_environment()`（`tests/lean_env.py`、`diff_harness.lean_environment`）で PATH の lake に落ちるよう修正済み（未push）。
- 旧方式の削除（未commit→この節の直後にcommit）: 旧 `Proofs/*.lean`（約450）、`Proofs/Generated/`、旧変換器（`verifier/` の scalar_ir/state_ir/nested_ir など）、旧テスト約120本、旧文書95本、STL 契約公理（`verification/stl_contracts.json` と関連コード）を削除。新方式の証明が使う旧定義・定理は宣言単位で抽出して `Proofs/Math/`（41モジュール、名前空間は旧名のまま）に残した。抽出の道具は `.cache/wip/legacy_prune/`（`Used.lean` が新方式の証明から推移的に使う旧宣言を列挙、`prune.py` が未使用宣言を削除、`iterate.sh` が未定義名を足して再ビルド）。statements.json は再生成（差分はモジュール名と束縛変数の衛生名だけであることを確認して `--accept-changed`）。
- 残り: 取り下げ4部品（segment_tree、lazy_segment_tree、segment_tree_beats、find_cycle）の新方式での再公開、push 後の CI 20分以内。segment_tree は `search_prod_right/left` の関数オブジェクト `F` の翻訳（純粋関数 `M → Bool` として扱う）が要る。find_cycle は原本 `graph/graph_list.hpp`（ListGraph）と `graph/edge.hpp` の移植が前提（試作 `.cache/wip/list_graph_lean_model/`、`.cache/wip/edge_lean_model/`）。
- 2026-11-19 夕方: 旧方式の削除を 821212f/cfc2010 で push。cfc2010 の CI は成功（7分10秒、監査6分51秒、最長シャード6分57秒）。
- segment_tree 再公開の作業中（未commit、`.cache/wip/segtree/`）: 変換器の試作 `v/lean_translate.py`（ADL の `op(a,b)`→`Cpp.AdlCall2`、`M::e()`→`Cpp.StaticCall`、関数オブジェクト `f(x)`→`Cpp.Invoke1`、一般の委譲コンストラクタ、式中の `i++`/`--i`（同じ完全式で再使用は拒否）、`do-while`、引数種別による多重定義解決）。Lean 側の型クラスは `dep_ops_add.lean`（`Proofs/Cpp/Lib/DependentOperations.lean` に追加する）。原本 `segment_tree.hpp`（namespace のみ追加）の翻訳は `/tmp/st.lean`（`python3 .cache/wip/segtree/v/lean_translate.py .cache/wip/segtree/segment_tree.hpp --output /tmp/st.lean` で再生成）。
- 証明: `SegmentTreeMath.lean`（汎用 `Mon M`、区間積・更新・構築・左右の二分探索の不変条件）と `Spec1..7.lean` を `Base.lean` と連結した `All.lean` を `lake env lean` で検査。get/product_all/product/update/set/init_vec/init_int/init_0/search_prod_right は sorry なしで完成（結果と計算量）。search_prod_left は Spec7 で vc1・vc4 を修正中（右探索 Spec6 の各 case を対称に移す）。
- 残り: 左探索の完成 → 変換器変更を verifier へ移す（diff_harness に StaticCall/AdlCall2 のインスタンス生成、F は専用差分テスト）→ library/segment_tree/segment_tree.hpp・TOML・テスト・docs → segtree_sum との関係整理 → gate → push。その後 lazy_segment_tree、segment_tree_beats、find_cycle（ListGraph）。
- 2026-11-19 夜: segment_tree を新方式で再公開（原本 `segment_tree/segment_tree.hpp` 全体、57部品の全件gate成功）。変換器に `Cpp.StaticCall`/`Cpp.AdlCall2`/`Cpp.Invoke1`、委譲構築子、式中の `++`/`--`、do-while、多重定義の種別による絞り込みを追加。差分ハーネスに `[diff] bindings`（型引数にクラスを束縛）を追加。探索は `tests/test_segment_tree_search.py`。
- lazy_segment_tree 作業中（`.cache/wip/lazy/`）: 変換器の追加 `Cpp.Method1`（`f.apply(x)`）は作業用コピー `.cache/wip/segtree/v/lean_translate.py` のみ（本体へ未反映）。原本の翻訳 `/tmp/lz.lean`。数学層 `LazyMath.lean`（`Act`、祖先のタグ合成 `P`、全押し下げ木 `virt` が `TInv` を満たす、push の保存、読み取り節点の祖先の補題 `read_left/right`、カーソル補題）。証明 `LSpec1.lean`（Ops、all_apply、push の関数仕様）、`LSpec2.lean`（LValid、`get_spec` 完成）。`Base.lean` は `mkbase.py` で再生成し `All.lean` を `lake env lean` で検査。
- 次: lazy の set、product（push 後の読み取り節点が `virt` と一致することを `read_left/right` で示し、SegmentTreeMath の PInv を `virt` に適用）、update 2 種、search 2 種、構築子。その後 beats、find_cycle。

## 新方式への移行（2026-11-12〜、最優先）

目標（利用者の指示）: 全証明を `docs/redesign_2026-11.md` の新方式へ移し、全部品（取り下げた segment_tree_beats・segment_tree・lazy_segment_tree・find_cycle を含む）を再公開し、push 後の CI を 20 分以内にする。

基盤（ローカル commit、未 push）:
- `Proofs/Cpp/Prelude.lean`: `Cpp.M := StateT Nat Option`（tick と非停止）、`Cpp.forever`（while）と `WhileInv` の mvcgen 仕様、vector・整数の演算。`check`（assert）は mvcgen が展開する。
- `verifier/lean_translate.py`: Clang JSON のテンプレート定義 → Lean。符号なしは `UInt32/UInt64`、`T::value_type` のコンテナ引数は `Array`、再帰・クラス入れ子・friend・ラムダ・`std::sort` は未対応。全公開ヘッダの翻訳状況は `for f in library/*/*.hpp; do python3 verifier/lean_translate.py $f; done` で確かめる。
- `verifier/diff_harness.py`（C++/Lean のインタプリタを生成して差分テスト）、`verifier/model_bridge.py`（`translation = "lean_model"` の bridge）、`docs/translation.md`（翻訳規則・STL の表）。
- 共有補題 `Proofs/Cpp/Lib/{Basic,Lowbit,Rle}.lean`。
- 移行済み: vector_sum, fenwick_tree, vector_max, vector_min, vector_fill, vector2d_sum, safe_mod, gcd_u64, bit_width_u64, countr_zero, search_util（`counts` を復元）, element_count。旧証明・旧モデルは `verifier/support.toml` の共有モジュールに移して残してある（最後にまとめて削除する）。
- 手順（1 部品）: `python3 .cache/wip/newmethod/tools/migrate.py NAME 'T=long long;T=int'`（ローカル補助。TOML 書き換え・旧証明の共有化・Proofs.lean）→ `Proofs/Cpp/<Stem>.lean` に仕様（正しさ＋tick の上界）を mvcgen で証明 → `tests/diff/NAME.py` → `python3 verifier/model_bridge.py --component NAME` → docs 更新 → commit。
- 証明のこつ: `mvcgen [f]` → `simp +zetaDelta at *`（`simp_all` は仮定を消すことがある）。仮定は型パターン `‹_ ∧ _›`、カーソルは `range_cursor ‹range _ _ = _ ++ _ :: _›` と `subst`。名前が要るときは Mathlib の `set`。`Proofs.Cpp.size` は `Array.size` と紛れるので修飾する。
- 2026-11-12 追記: 移行済みは上記＋pow_mod, inv_gcd（原本の pair API に復元、依存 safe_mod の呼び出し）, run_length（計 17）。statements.json は再生成済み（d17a096 の後）。証明ソースでは `#` が禁止（`#[]` は `([] : List T).toArray` と書く）。
- 作業中（`.cache/wip/newmethod/scratch/`）: `CsrScratch.lean`（csr_build の証明が完成。生成コードを内包しているので、登録時は Gen と証明に分ける）、`CsScratch.lean`（CumulativeSum 1 次元が完成）、`Cs2Scratch.lean`（2 次元の構築: 補題は完成、残りの VC は `extract_goal` の名前順で `rename_i` して補題を当てる途中）、`cs.hpp`（原本どおりの cumulative_sum.hpp。登録時に library へ置き、TOML の hash を更新）。
- 全件 gate（`check_public.py --mode all`）は失敗: 旧方式の `tests/test_dynamic_result_runs.py` が `returning a vector from a block with declarations is unsupported`（旧変換器が、元の形に戻したヘッダ（inv_gcd/search_util/element_count など）を読んでいる可能性。原因未調査。移行済み部品を参照する旧テストは support.toml の checks から外すか、旧検査を削除して解消する）。ログ `.cache/wip/newmethod/gate.log`。旧方式の test_template_class_layout が verifier 変更で毎回再実行され非常に遅い（CI 20 分の障害。monoid_lazy 移行後に削除する）。
- 未了: statements.json の再生成（`tools/regenerate_statements.py`。登録を変える作業と並行に走らせない）、全件 gate、push（原本単位・手動承認）、残り約 42 部品＋取り下げ 4 部品、旧方式の削除、CI 20 分の計測。

- 2026-11-12 夕方の状態（ローカル commit、未 push）: 移行済みは計 52 部品。上記に加え csr_build, cumulative_sum, interval, interval_union, tree_* の全断片（tree_full_dp を除く）, xorshift, mod61, floor_sum_unsigned, topological_sort, floyd_warshall, bellman_ford, dijkstra, prim, square_matrix。全件 gate は 2f334ae 時点で成功（監査を含む。statements.json を再生成し、公開定理名から `'` と `!` を除いた）。その後の dijkstra 以降は個別の bridge・ビルドだけ確認済み。
- 旧数学層の再利用: tree_order（TreeOrderMath の qrun）、tree_root（TreeRootMath の runL/stepD/stepF）、topological_sort（TopoSortMath）、floyd_warshall（FloydWarshallCall の Dm/Em）、bellman_ford（BellmanFordExec/PExec の roundsL など）、dijkstra（DijkstraMath/PMath）、prim（PrimStep の PInv、PrimBridge の prim_msf）、mod61（Mod61Math）、floor_sum_unsigned（FloorSumReciprocity）、square_matrix（MatPowMath）。旧方式を消すときはこれらの純粋な定義・定理を残す（または `Proofs/Cpp/Lib` へ移す）。
- 補助スクリプト: `.cache/wip/newmethod/tools/leanrun.sh FILE`（RSS 6GB で止める監視つき lean。`simp [Nat.add_mod, Nat.mul_mod]` で OOM になり WSL が落ちた）。
- 2026-11-13 の状態（ローカル commit、未 push）: 登録 56 部品のうち 48 部品を移行済み。追加分は segtree_sum, enumerate_quotients, floor_sum（符号付き。符号なし→符号付き変換を `Cpp.toSigned` で 2 の補数として翻訳）, is_prime（純粋モジュール `Proofs/IsPrimeMath.lean`）, union_find, lowlink（`Proofs/LowlinkPhiMath.lean`、旧 `LowlinkInv` の機械 `St` を詳細化）, doubling（`numeric_limits`、`assign(begin,end)`）, extrema（型引数の混在を `Cpp.HLt`/`Cpp.Conv`）, sort_util（erase-unique を `Cpp.unique`）。`verifier/state_bridge.py` は使われなくなったので削除。statements.json は 9ab25f3 で再生成（以後の `#` 除去で再生成が要るか gate で確認）。
- tree_full_dp は ff0b413 で移行済み（ポリシー `P::f` → 明示引数 `cp.tree_full_dp.Policy_P`。全ポリシーについて可換モノイドの仮定で証明、DpHeight は heightCM）。全件 gate は 9497e65 で成功（`--mode audit --timeout-seconds 1500` を別に走らせる）。
- 残り 7 部品: rolling_hash（mvcgen が長い let 鎖＋`4*m`＋`if` で OOM。`hash` は `run_tick_ite` と `split <;> rfl` で純粋関数に置き換える回避が `.cache/wip/rolling_hash/` にある。構築子のループ本体も同様に要る）, group/monoid/monoid_lazy/modint/dynamic_modint/ratio（friend 関数・static メンバ・暗黙の変換など、クラスまわりの翻訳器拡張）。取り下げた 4 部品。最後に旧方式の削除と CI 20 分の確認。

更新: 2026-11-09。時系列ログを圧縮して上書きした。目的は **experiments の全137ファイルを検証し、元API・機能・汎用性を保って移植すること**。一部のモデルやCI成功だけで完了としない。

## 2026-11-14 ratio の移行途中（未コミット・未push）

- `Proofs/Cpp/Ratio.lean` の `init_spec` / `normalize_spec` が `sorry` なしでコンパイル成功。互除法の停止測度、正規化結果、正規化後の互いに素性、`gcdCost + 4` のtick上界を証明。docs/ratio.mdも新定理に更新。
- `tests/diff/ratio.py` を追加。`model_bridge.py --component ratio` 成功、ASan/UBSan付きC++とLeanで510出力一致（ゼロ・64bit境界・乱数）。friend定義はADLが必要なので、翻訳器で定義元を記録しdiff_harnessで非修飾呼出しを生成。
- テンプレートクラス内friendの差分テスト呼出しも修正（クラスの型引数を関数テンプレート引数として付けない）。`tests/test_lean_model_friend.py` 成功: 非公開フィールド読取り・ADLと通常の名前空間関数をC++/Leanで比較。support.tomlに登録、翻訳規則をdocs/translation.mdに追記。
- 2026-11-14 続き: 原本Ratioの前置/後置増減に必要な `*this` の値読取り、`operator++/--`、`++*this/--*this` の前置呼出しを翻訳器へ追加。`tests/test_lean_model_friend.py` の2テスト成功（サニタイザC++/Lean、返却値とreceiverを明示値でも検査）。差分ハーネスでオブジェクト戻り値のpushをreceiver更新が上書きしていた不具合も修正。候補 `.cache/wip/ratio_restore/counter.hpp` の生成Leanがコンパイル成功。原本Ratio全体はまだ置換していない。
- 2026-11-14 続き: C++20規格を新方式の登録・Clang宣言/AST抽出・翻訳CLI・bridge・差分ハーネス・公開C++/sanitizer/IO/include・配布ZIP検査まで伝播。C++17→C++20依存は拒否。`tests/test_public_support.py` 27テスト成功（C++20必須headerの実compileを含む）。`<=>`→Orderingとスカラー全フィールドのdefaulted operator==を追加、`tests/test_lean_model_friend.py` 4テスト成功（分数の大小・同値とフィールド等値の違いも検査）。元のRatioをnamespace/includeのみ変更した候補 `.cache/wip/ratio_restore/original.hpp` はC++20でAST取得可能、現時点の先頭の翻訳拒否はストリーム型 `istream &`。候補はまだ公開していない。明示defaultedメンバー（等値以外）と継承は黙って省略せず拒否する。
- 検証ログ（2026-11-14）: `.cache/wip/ratio_restore/models.log` は新方式の登録50モデルを全再生成して一致、`bridge.log` は ratio/interval のbridge成功、`package.log` はZIP56headerの外部include成功。`public_support.log` は27テスト成功。全件C++は同ディレクトリの `cpp.log` で56部品すべて成功（C++/ASan/UBSan/テンプレート先行include）。Lean全件ビルド/最終監査は未実施。
- 2026-11-14 続き: `std::gcd/lcm` の値モデル（各引数の絶対値→共通型の結果）と混在符号の差分テストを追加。規格には計算量上界がないため `[Cpp.NumericCost]` の費用パラメータを要求し、対数時間と決め打ちしない（規格/cppreferenceをdocs/translation.mdへ引用）。差分テストだけの費用1は時間証明に使わない。スカラーレコードの暗黙コピー、一時receiverの複合代入、非explicit単一引数の暗黙構築を追加。原本算術候補 `.cache/wip/ratio_restore/arithmetic.hpp` の次の拒否は左辺Tへのoperator+=。原本をGCC20でコンパイルして `1LL + Ratio<long long>` の実バグを確認、未修正としてdocs/experiments_findings.mdへ記録。復元時にRatio(a)での演算へ修正する必要がある。ストリームも未対応、公開headerはまだ旧正規化のみ。
- 最新の検証: `test_lean_model_friend.py` の6件＋ユーザー定義コピー拒否1件が成功。`lake build Proofs.Cpp.Ratio` 成功（Prelude/生成Ratio/共有補題/Ratioを再ビルド）。算術対応追加後も `models.log` の50登録モデルが再生成一致。`git diff --check` とPython compile成功。原本Ratio全体は未完であり、commit/push/新しいCI計測は未実施。
- 2026-11-14 続き（原本の実修正）: `experiments/library/cpp/number/ratio.hpp` の左辺Tの4演算をRatio(a)で計算する形に修正。operator/=は新分子/分母を先に計算し、代入後normalize（自己除算の別名と負の除数の不具合）。修正前の失敗を確認後、`tests/test_ratio_original_api.py`（`tests/imports/ratio_scalar_left.cpp`）で360入力×int/long longの4演算＋自己除算がFractionと一致、ASan/UBSan成功。fixes.mdに即時追記、experiments_findings.md更新。原本の全API公開完了ではない。
- 算術移行の到達点: 原本からストリーム2本だけを除いた全算術（28関数）のT一般翻訳が生成・Leanコンパイル成功。構築子→非const helper呼出しと修飾クラスの要求伝播を修正。`test_lean_model_friend.py` は8件成功（原本の正負3組の算術・スカラー/Ratioの両辺の組合せ・前後置・比較・自己除算を含む）。ハーネスのオブジェクト引数もコピーではなく参照束縛へ変更し、本物の別名ケースを検査する。`models.log` は50登録モデル再生成一致。
- `inventory_imports.py --check` は旧移行で消えたdoubling/floor_sumの3根拠ファイル参照も検出したため、新方式の差分テスト/bridgeへ更新。Ratio行はC++20で33宣言を再抽出、原本hash/構文compile結果を更新し、137ファイルのinventoryチェック成功。review/proof/publicの全体完了フラグはpendingのまま。
- 2026-11-14 続き（ストリーム）: Preludeへ `Streams`（状態型）/`StreamRead T`（旧値も受け取るM変換）/`StreamWrite T`/文字用`StreamChar`を追加。書式・locale・flags・コスト・失敗/不帰還の実現を明示的なパラメータにし、正本の既定実現は置かない。型引数Tのフィールド等に対する連鎖shift・状態書戻し・narrow文字挿入を翻訳。具体int/long/charの区別や多文字定数を誤って共通契約に落とさず未対応として拒否。単一自由operatorのLean名も正しくop_shr/op_shlへ変換。
- 原本Ratio全体（30関数、入出力を含む）がnamespace/include/標準gcd/lcm明示修飾だけで生成・Leanコンパイル可能になった。`tests/test_ratio_stream_model.py` 2テスト成功。`tests/lean/ratio_stream_contract.lean` は任意T/任意標準操作について入力2回/条件付き出力と生成関数が一致することをrflで証明（コストも同じM式に保持）。具体既定書式7ケース（空/不正/EOF/生の2/4等）が原本C++ ASan/UBSanと一致し、返却参照もnativeで確認。support.tomlへ登録済み。フル翻訳は `.cache/wip/ratio_restore/restored.hpp` / `Restored.lean` でも確認可能。
- 最新: 既存friend/算術8テスト成功、50登録モデル再生成一致、inventory137成功、diff --check/py_compile成功。**未完**: 汎用diff_harnessのストリーム引数/参照戻り値のプロトコル（現テストは専用driver）、原本算術の仕様/計算量のLean証明、公開header/TOML/テスト/文書の切替、全件gate/監査/CI計測。他の6旧方式部品＋取り下げ4部品等も残る。標準GCD/LCMの費用パラメータを対数時間と決め打ちしない。公開headerは引き続き旧3フィールドRatioであり、全API移植済みとは扱わない。
- 2026-11-14 続き（汎用ハーネスへの統合完了）: diff_harnessへ既定書式の入力/出力ストリームを追加。入力はcount+canonical decimal/x、出力はEOF/failまたは長さ/文字コード。返却streamはC++でauto&捕捉。非constクラス参照はobjref表示＋Lean側object表へ更新。int/long longの各9ケースでEOF/不正/欠落/上下限超過の切詰め・オブジェクト更新後の再出力が一致。short/char/unsigned/幅混在を誤った共通規則へ落とさず拒否（テスト実現の制限でありCppテンプレートの変更ではない）。
- 単独ヘッダ候補 `experiments/verification/number/ratio.hpp` を追加。修正済み原本からnamespace/std修飾/default型表記のみ変更し、全API/本体の一致、standalone include、既定型をテスト。公開libraryへはまだ移していない。自由operatorには単独でも型タグを付け、cp.op_shr_istream_Ratio/cp.op_shl_ostream_Ratioへ改名。別ヘッダの演算子モデルを同時にLean compileする回帰も追加。
- 数学層 `Proofs/Cpp/Lib/RatioMath.lean` を追加しsupport/Proofs.leanへ登録。Int正規化=Rat正規分子/分母、正の分母・coprime・値保存、GCDのtdiv=ediv、増減/符号反転の値と加減算を証明（11定理）。`tests/lean/ratio_arithmetic_contract.lean` はfresh候補生成コードに対して正規化/2引数ctor/単項minusのIntモデルと費用、1引数ctor/前後置増減/単項plusのT一般のデータ更新と費用を証明、加減算のIntモデルの結果・停止・費用も証明（14定理）。stream contract 2本も同じfresh生成環境で検査。NumericCostを対数時間へ固定しない。
- **次の作業**: Ratioの乗除算・比較・等値および二項/混合型ラッパーの仕様証明、Intから全T/固定幅のモデル対応（差分バックエンドの型別実現も必要）、GCD/LCMの計算量の根拠（stdは上界未規定なので明示helper等を検討）、全API header/TOML/公開testsの切替、statements.json再生成と全件gate/独立監査、その後に原本単位push・CI20分計測。現公開ヘッダはまだ旧3フィールド版なので原本移植完了としない。追加したshared RatioMathの定理も最終spec/security監査はまだ。
- この段階の検証: stream/model契約7テスト、既存friend/算術8テスト、原本API1テスト（計16）成功。`models.log` は自由operator名の安定化後も登録50モデルが再生成一致、`bridge.log` は現公開ratio/interval成功、inventory137成功。新しい数学層11定理＋fresh生成との対応14定理＋stream2定理をチェック済み。最終仕様catalog/両kernel監査、公開全APIのgate、push後CI20分は未実施。ローカル候補の成功を原本全体の公開完了としない。
- 実行環境: `PATH="$PWD/.tools/elan/bin:$PATH" ELAN_HOME="$PWD/.tools/elan"` を指定（通常PATHにlakeなし）。
- **原本全体の移植完了ではない**。現公開ヘッダは旧来の符号/大きさ3フィールドとnormalizeのみ。原本の任意T・各コンストラクタ・算術/比較/入出力の復元が必要。全件gate・statements再生成・文書更新も未了。部分移行を理由にpushしない。

## 現在の作業

1. `library/`の59部品を原本に似た12分野へ移動し、隣接するTOML・source/include・テスト・文書・再帰登録/cache・配布ZIPを更新済み。本handoffも原本ごとの表へ圧縮済み。
2. 配置変更で見つかった旧ModIntモデルのずれとnested oracleの旧パス参照を解消。最新の全件gateは実75688が終了0（853.562秒）。inventory137・Lean1793build・59CPP/59bridge・共有242checks・52416宣言の命題/定義/公理依存・両kernel（nanoda49238宣言）・ZIP59header単独/一括includeが成功。証拠は `.cache/wip/library_layout_20261109/final_gate/{checks_state.json,all.log,package.log,archive.log}`。この成功は原本137ファイル全体の移植完了を意味しない。
3. `monoid_lazy`の元nested API候補（experiments/verification/algebraic_structure/monoid_lazy.hpp、原本とnamespace/includeだけ異なる）を検証中。1field値構築とRangeAdd::idの任意caller証明を追加し、原本/候補の6型ずつを検査した実46323は2tests/380.630秒終了0。kernel3857×8/3885×4・C++/UBSan・入力hash不変。値構築総IR work≤引数式nodes+6（literalは7）、idは変換/scope込み≤9、raw need=P.length+7。scalar/vector・権限・const結果・scope/peakを保持。RangeSetのvalue/default/id（2field）を27rootsで共通化し、3入口のprepare→body→field export・const/scalar/vector保持・work/peakがLean compile成功。総IR workは値構築≤式nodes+9、既定≤9、id≤10。実5160で原本/候補両familyの再生成/kernel/UBSan検査は成功（2tests/139.5秒、終了0、nanoda3930宣言×4、入力hash不変、receipt: `.cache/wip/set_record_ctor_20261109/registered/receipt.json`）。次は任意T/M・strict identity/lifetime・公開切替。任意T着手前の調査(2026-11-10): 一般caller補助(`GroupCall.refs2b_correct`等)はs64版とi32版が約1300行離れて複製されており、`addE`/`addE_den`/`MonoidLazyCall`の各定理もs64/i32を直書きしている。生成モデルも具体Ty(`⟨64,true,false⟩`)を埋め込む。任意Tには(1)`refs2b_correct`/`prep_ref2`等を`t : Ty`で一般化し、s64/i32版をその特殊化に置換、(2)変換器が`T`を`Ty`変数としたプログラム族`prog (t : Ty)`を出力し、既存の具体モデルが`prog s64`と`rfl`で一致することを確認、(3)MonoidLazyCallの各定理を`t.valid`仮定で再述、の順で進める。浮動小数Tは`docs/trust_policy.md`のRat+誤差予算が別途必要。
   手順1の先行例を実施(2026-11-10): `Proofs/GenericCall.lean`を追加し、`refs2b_gen`・`convG`・`shapeG_exec`・`addG_den`・`P_cellG`と、プログラム族`composeAdd (ty : Ty)`（`composeAdd s64 = 生成compose_RangeAdd_long_long`を`rfl`で確認）、任意Tyの`rangeadd_compose_gen`（仮定: x,y,x+yが`ty.valid`）をlake buildで証明。公理はpropext/Classical.choice/Quot.soundのみ、sorryなし。続けて`Proofs/GenericLazy.lean`に`sumOpX (ty)`（`sumOpX s64 = RangeSum_long_long_op_x`をrflで確認）と任意Tyの`rangesum_op_x_gen`を追加（同公理）。`op_size`はint固定でT非依存。`setComposeV/setComposeNoop (ty)`（s64でrfl一致）と`rangeset_compose_v_gen`/`rangeset_compose_noop_gen`も追加済み。`rangeadd_applyExt_gen/applySum_gen`、`rangeset_applyExtremum_gen/applySumX_gen`、`rangeadd_new0_gen/new1_gen`（`const_gen`/`ctor_gen`/`valid_zero`/`R0z_gen`含む）も追加し、`Proofs/Generated/MonoidLazy.lean`の登録11モデルは全て任意Tyの定理に接続（各`xxx_s64`が`rfl`で生成モデルと一致、公理はpropext/Classical.choice/Quot.soundのみ、sorryなし。HEAD e1b064e系のローカルcommit）。`tests/test_generic_template_family.py`（9.7秒）を追加: 公開ヘッダをlong long/int/unsigned/unsigned long longで再具体化し、共通nested変換器の出力10プログラム×4型が`Ty`族（`castTo`で同型castの省略を再現）と`rfl`で一致することを確認。これで登録11モデルの一般定理は変換器出力の4型と接続された（浮動小数は別）。`Proofs/GenericExtrema.lean`（`tests/lean/original_extrema_object_general.lean`をTy一般化: `tail ty`/`selectionBody ty i j`/`tail_exec`/`selection_exec`、公理は標準3種、sorryなし）を追加。`tests/test_generic_template_family.py`に原本RangeMax/RangeMin friend op（Add/Set両系統×{int, unsigned long long}）の`body = selectionBody ty 0 1 / 1 0`をrflで確認するテストを追加（約4分、1生成約30秒のため型を絞った）。`tests/lean/generic_extrema_object_call.lean`（`original_extrema_object_call.lean`のTy/添字一般化: `gProgram/gFields/gPerm/gView/gCombine`、stage_ready/finish_export/view_export_correct/object_export_correct等11定理）を追加し、同テストで各具体化（Add/Set×Max/Min×{int,unsigned long long}）の`exportViewFuel`/`exportObjectsFuel`が`gView/gCombine ty i j`とrfl一致、全定理が標準3公理のみ・sorryAxなしを確認。呼出し一般化を`stage_of_exec`（任意prog・入力数・ローカル数）/`finish_export`（出力スロット可変）に分解し、`Proofs/GenericExtrema.lean`に`identBody/ctorBody/ident_exec/ctor_exec/lowestV/highestV`（numeric_limits相当、有効性証明つき）を追加、fixtureに`nullary_export_correct`/`identity_export_correct`/`default_export_correct`を追加。テストで生成された`RangeMax/RangeMin`の`factory_e`/`construct1`（と各exportViewFuel）が`gNullary ty (identBody/ctorBody ty (lowestV|highestV ty))`とrfl一致（Add/Set×{int,unsigned long long}）、全定理の公理が標準3種の部分集合であることを確認。`tests/lean/generic_extrema_add_apply.lean`（`original_extrema_add_member_general/call`をTy一般化: `GenericAddApplyRaw.raw_exec`、`gApply/gApplyFields/gApplyView/gApplyObjects`、stage_ready/finish_export/view_export_correct/object_export_correct等）を追加し、`test_original_extrema_add_apply_equals_the_ty_family`（約2.5分）で原本RangeAdd::apply on RangeMax/RangeMin（{int, unsigned long long}）の生成プログラムとexportViewFuel/exportObjectsFuelが一般形とrfl一致、公理が標準3種の部分集合であることを確認。`tests/lean/generic_extrema_set_apply.lean`（`original_extrema_set_member_general/call`のTy一般化: choice/yes/noBody族、`raw_exec`、`gApply`等）と`test_original_extrema_set_apply_equals_the_ty_family`（約2.5分）を追加し、RangeSet::apply on RangeMax/RangeMin（{int, unsigned long long}）の生成プログラム/exportViewFuel/exportObjectsFuelが一般形とrfl一致、公理が標準3種の部分集合であることを確認。`tests/lean/generic_set_record_ctor.lean`（`original_set_record_constructor_general.lean`のTy一般化: program/view/fields/permissions族、raw_exec（castTo対応でcost/needは上界）、stage_ready/finish_export/entry_correct/value・default・id_correct/work等27定理）と`test_original_set_record_constructors_equal_the_ty_family`（約2分、{int, unsigned long long}×{RangeSetRangeMaxMin, RangeSetRangeSum}）を追加。RangeSetの値構築/既定構築/id()の生成プログラム・exportViewFuelが一般形とrfl一致、公理は標準3種の部分集合。`tests/lean/generic_scalar_record_ctor.lean`/`generic_scalar_record_zero.lean`（`original_scalar_record_constructor_general`/`zero_factory_general`のTy一般化）と`test_original_scalar_record_constructors_and_id_equal_the_ty_family`（約3分; RangeAdd/RangeMax×{Add/Set}×{MaxMin/Sum}の3組×{int, unsigned long long}）を追加。1フィールドレコードの値構築と`RangeAdd::id()`の生成プログラム・exportViewFuelが一般形とrfl一致、公理は標準3種の部分集合。`tests/lean/generic_add_sum.lean`（`original_mixed_add_sum.lean`のTy一般化: 族`gApply/gE/gNew0/gNew1/gOp/gCompose`と`apply_exec/mutable_values2/constant_body/two_values_body/e/default/new/op/compose`等）、`generic_set_value_ctor.lean`（`original_mixed_set_sum_value_ctor`の一般化）を追加し、`test_original_set_sum_transferred_programs_equal_the_ty_family`（約2分）で`lower_template_class`の`OriginalMixedAddSum`/`OriginalSetSum`の生成プログラムが一般形とrfl一致（{int, unsigned long long}）、公理は標準3種の部分集合。`generic_set_callers.lean`（`original_mixed_set_sum_callers`の一般化。RangeSum側はadd_sumの定理に帰着、RangeSet new1/idは`gSetNew1`族）も追加済みで、同テストがRangeSet側RangeSumプログラム(e/new0/new1/op)がAddSum族とrfl一致することも確認。`generic_set_compose.lean`（`original_mixed_set_sum_compose`の一般化: `gSetCompose`族、compose_exec/four_values_body_correct/compose_correct）も追加済み（同テストで生成プログラムとrfl一致）。`generic_set_apply_sum.lean`（`original_mixed_set_sum_apply`の一般化: `gSetApply`族、update_exec/apply_exec/RW2V2_correct/apply_correct、castTo対応）も追加済み（同テストで生成プログラムとrfl一致）。`original_mixed_set_sum_samples`は有限サンプルの`decide`検査で、一般定理が任意入力を覆うため一般化不要。`generic_record_apply.lean`（`original_record_apply`のapply部: `gRecApply`族、add_exec/apply_correct）と`test_original_record_apply_equals_the_ty_family`（約1.4分）を追加。original_record_applyの残り（RangeAdd_idの3文形、RangeMax/Min new0/new1/e/opが公開`group`/`monoid`の具体モデルへ等式で結ばれる部分）は`group.hpp`/`monoid.hpp`側の任意T化（浮動小数含む）に依存して未了。`generic_extrema_object_call.lean`に拒否定理`incomplete_object_rejected`/`missing_slot_rejected`/`vector_slot_rejected`（任意ty・任意callerでfault）を追加し、`original_extrema_object_values`の肯定ケース（有限サンプル）は`object_export_correct`/`identity_export_correct`/`default_export_correct`が任意入力で覆うため一般化済みとした。`generic_sum_add_apply.lean`（`original_add_member_general`+`original_add_member_call`のTy一般化: RangeAdd::applyがRangeSumの完全なオブジェクト（x,size）を返す。`gSumApply/gApplyFields/gPerm/gApplyView/gApplyObjects`、castTo対応でcost/needは上界）と`test_original_sum_add_apply_equals_the_ty_family`（約1.4分）を追加。`generic_sum_set_apply.lean`（`original_set_member_general/call`の一般化: RangeSet::applyがRangeSumの完全なオブジェクトを返す）と`test_original_sum_set_apply_equals_the_ty_family`（約1.4分）も追加済み。`generic_friend_op.lean`（`original_friend_object_return_general`+`original_friend_object_call`の一般化: friend opが完全なRangeSumオブジェクトを返す。`gOp/gFields/gPerm/gView/gObjects`）と`test_original_friend_op_returns_complete_sum_objects_for_every_ty`（約2分、Add/Set両系統×{int, unsigned long long}）も追加済み。`generic_sum_value_ctor.lean`（`original_value_constructor_general`の一般化: `RangeSum(T x,int size)`の値構築。`gValueCtor/gFields/gPerm/gView`）と`test_original_sum_value_constructor_for_every_ty`（約2分、Add/Set×{int, unsigned long long}）も追加済み。`generic_sum_default_ctor.lean`（`original_delegating_constructor_general`の一般化: `RangeSum()`の既定構築。`gDefaultCtor/gFields/gPerm/gView`）と`test_original_sum_default_constructor_for_every_ty`（約2分）も追加済み。`generic_sum_factory_e.lean`（`original_factory_export_general`の一般化: `RangeSum::e()`のfactory。`gFactoryE`）と`test_original_sum_factory_identity_for_every_ty`（約2分）も追加済み。`generic_add_compose.lean`（`original_value_add_call`の一般化: `RangeAdd`のfriend composeが完全なオブジェクトを返す。`gCompose`）と`test_original_add_compose_object_for_every_ty`（約2分、{RangeAddRangeMaxMin, RangeAddRangeSum}×{int, unsigned long long}）も追加済み。コピー配置系(`original_template_object_layout`/`original_delegating_object_layout`)は型非依存の複写機構の有限サンプル検査で、値は一般定理、プログラム形はrfl照合で覆われるため一般化不要と判断。`generic_set_compose_object.lean`（`original_set_object_general`+`original_set_object_call`の一般化: `RangeSet`のfriend composeが完全なオブジェクトを返す。`gCompose`、choose/arm/tail_exec/raw_exec）と`test_original_set_compose_object_for_every_ty`（約2分、{RangeSetRangeMaxMin, RangeSetRangeSum}×{int, unsigned long long}）も追加済み。apply系4フィクスチャ（extrema add/set、sum add/set）に任意ty・任意callerの拒否定理`readonly_receiver_rejected`/`incomplete_receiver_rejected`/`vector_receiver_rejected`を追加（`original_member_record_return`/`original_template_member_result`の読み取り専用receiver・不完全オブジェクト拒否に対応。引数スロット欠落と符号付き和の折返しfaultは未了）。残りは`original_template_object_layout`/`original_delegating_object_layout`（コピー配置）。MaxMin系で残るのは（旧）値出力(`original_extrema_object_values`の有限サンプル検査)の一般化と、原本の他クラス(Sum/Set/Add本体のobject版)。残りの任意T: 原本nestedモデル(tests/lean/original_*.lean等44ファイル約1万行、MaxMin op/e/apply、RangeSet値/既定/id、RangeSum構築/apply)、未了: unsigned等の折返し(x+yが範囲外)、他の関数(Sum/Set/MaxMin/apply/id/値構築)の一般化、変換器が`prog (t : Ty)`を出力する部分、check_public/security gateへの登録。Sum構築/e/op/apply・MaxMin op/e/apply・Add/Set composeは既存一般証明へ接続済み。任意T/M・strict identity/lifetime・公開切替・原本全体は未完了。全件gateは後続変更前のsnapshot。原本1ファイル全体の移植完了前にはpushしない。

## 判定と作業制約

- **公開59部品**と**原本137ファイル（header66/template6/driver65）**は別の単位。公開部品の検証があっても元class/API・任意T・全lifetimeの完了を意味しない。表の「部分」は原本全体未完了。
- 既存の大量の変更を保持する。`MEMORY.md`、cache、ツール実体、ローカル測定値は公開候補に含めない。新commit/pushなし。HEADは `5bf952dff99f102e9aea74aa0d096ac953c5cdec`、最後に確認したorigin/mainは `096d2902959f2607b39baee5c46e786feb31db70`。
- push粒度は原本1ファイル全体の移植完了。機密情報検査→commit→手動承認push→対象SHAのActions/配布物終了確認。[Git手順](git_workflow.md)を守る。
- リクエスト量を抑え、agentを増やさない。重いjobは1本、低優先度・offline。Lean1thread、nanoda固定2threads/既定16MiB。資源不足は上限増加で回避しない。観測timeoutだけでjobを再起動しない。
- コンテストサイトへテスト/CIから通信せず、この環境から提出しない。機密値をログへ出さない。

## 重点項目・再開地点

| 項目 | 確認済み | 残件・次の手 |
| --- | --- | --- |
| monoid_lazy / Sum | RangeSum構築、friend op、Add/Set compose、Add/Set applyの全fieldを任意callerへ接続。readonly/alias・const結果・scalar/vector保持とwork/peak | 任意T/M・厳密object identity/lifetime・元のnested class公開API全体を復元 |
| monoid_lazy / MaxMin | Add/Set×Max/Minのop/e一般callerとmember templateの全field返却。RecordArgumentで同一TUの宣言ID/patternを照合しmember pointer型もcompilerで確認 | Add/Set apply<M>は任意caller exportまで一般証明済み（work≤14/21）。元nested API候補はexperimentalへ配置済み。候補のSum/MaxMinとcomposeは一般証明接続済み。1field値構築/RangeAdd idも一般caller済み。RangeSet value/default/id、任意T/M・strict identity/lifetime・公開切替は未完了。copy/値構築のconditionalは選択枝だけ実行。副作用条件・入れ子record conditional等は未対応として拒否 |
| Group/Monoid | hidden friend・既定構築・汎用型制約を復元。LLモデルと一般caller、float単位元C++回帰 | 任意T・浮動小数Lean契約/誤差・strict lifetime。原本2系統の差を保って監査 |
| ModInt | 原本/移動後ヘッダはバイト同一、移動前配置と移動後からの生成モデルも同一 | 生成モデル11定義を再生成済み。Powのloop一般定理を追加セルのscope除去込みで更新し従来の数値上界を維持。Div/全Opsの一般定理もbuild成功。独立kernel36roots/6172宣言も成功。全件gateも成功。評価を消して照合だけ合わせない |
| Beats | 元構築の15vector/2scalar、初期callerからの資源上界、export・buffer保持・6操作の呼出し/receiver復元 | Safe条件導出、任意更新列・償却、全無関係vector保持、child入力、class converter/寿命・公開切替・独立監査 |
| Tree | 利用者のLCA上限を実表size()-1へ修正した変更を保持。全小木/境界/任意root・全対C++、全行降下の一般数学定理 | 元class全体のC++由来生成、build_ancestorのsingleton assert、cost_depthの型、直径/全API・lifetimeは未 |
| Fenwick/UnionFind | 公開クラスで元APIの保持を改善。Fenwick構築の範囲外と+=のみの型を修正。UnionFindの元class/コピー/receiverを監査 | 原本ファイル全体の完了監査、任意型/厳密lifetime。部分関数の成功を全API完了にしない |
| SegmentTree/Lazy | 現公開policy版は部分的に検証済み | 元のobject型・全操作/search左右・汎用性を狭めた違反を解消。クラスを関数ごとのファイルへ分割しない |
| SquareMatrix | 比較/powの不具合とpow(ll)/traitを修正、C++/UBSan比較済み | 候補全範囲の一般証明・原本APIそのままの公開判定 |

## 検査証拠

- `.cache/wip/scalar_record_ctor_20261109/registered/`: 実46323は2tests/380.630秒終了0。原本/候補6型ずつ、kernel3857×8/3885×4、C++/UBSan・入力hash不変。新12rootsの値構築は純粋scalar式を取り総work≤nodes+6、6rootsのRangeAdd idは総work≤9。全field exportと元scalar/vector・const権限・scope/peak。任意T/M/lifetime/全体は未完。

- `.cache/wip/monoid_lazy_candidate_sum_20261109/registered/`: 実70126は7tests/507.224秒終了0。kernel4316×3（原本1/候補Sum構築2）、4086×2（Sum op）、4117×4（MaxMin op/e）、4072×2（Add compose）、4102×2（Set compose）、4126/4104（Sum apply）。C++/UBSan・入力hash不変。原本/候補で同一の証明fixturesを使用。任意T/M・strict lifetime・全体未完はreceiptに明記。

- `.cache/wip/monoid_lazy_api_20261109/registered/`: 実97763は5tests/418.354秒終了0。新idの原本/候補API/copy回帰・旧id2件のcompile負例、旧frontend3673、Add compose/id4072×2、原本/候補MaxMin apply各4080/4080/4100/4100。C++/UBSan・入力hash不変、receiptは任意T/M/lifetime/全体未完を明記。共有検査は新API check追加で243件（全件gateは未再実行）。

- `.cache/wip/extrema_set_general_20261109/registered/`: 実76341はfresh原本4具体化のkernel4080/4080/4100/4100・C++/UBSan・入力hash不変で166.179秒終了0。Add/Set applyの任意caller・全scalar/vector保持・const結果・scope/peak・総work増分≤14/21。Set rawはnoop9/代入12、need≤P.length+13、prepare2参照+1値は7work。privateのraw/prepare単体は2759×2、caller草案もcompile成功。全体未完了と任意T/M/lifetime未検証はreceiptに明記。



- `.cache/wip/contract_review_20261109/`: 旧モデル/Pow/Call/Opsと現Componentを別olean領域へbuildし、旧契約2481宣言を不一致0で再現。既存named theorem133件の型変更は9件。公開ModInt34件では本体等式1件以外同一。tail/加減乗/汎用callerの正確な状態にcaptureセルを含め、除算callerのhbodyはcapture2回へ更新、入力/結果/数値上界は保持。review.jsonにソース/契約hashと判断、旧契約はstatements.before.json。契約のroot2481件は不変、14変更5追加のみ同期。

- `.cache/wip/library_layout_20261109/`: 旧doublingパスと変異scratch配置を修正。full_gateの実54494は共有242件成功後に最終closure照合で終了1。secrets/check.pyは変更対象全ファイルの変更前後・差分・未push履歴を検査（件数とhashはreceipt/inputs.json）。全ファイル版の生検出2件は変更前後のProofs.MultiVecN.rowKeyの公開宣言digestで、HEAD/現契約/検査済Lean環境からの再計算一致を確認。認証情報0件、疑似tokenの対照1件。生検出と根拠はnoncredential_findings.jsonに保持。inputs.jsonのhash時点の検査根拠であり、その後の編集には適用しない。

- `.cache/wip/modint_discard_20261108/`: 元モデル/Pow/Call/Opsのsnapshotとbuild harness。37305はPow build終了0。penv_pushed/returnedCopies/pushedCopies/returnedCopies_execを共通化し、div_exec_copiesで戻り値コピー数≤2を扱う。実16423のCallと23883のOpsがbuild成功。pushed/returnedCopiesでret captureを全PS・費用・領域に含め、従来の数値上界は維持。実41493のregistered_check.pyはbuild/bridge/CPP/36roots6172宣言のkernelと入力hash不変で終了0。registered/{inputs,receipt}.json参照。旧full_gate/run_checks.pyの実58423は終了1。配置変更の残存パス修正後、20261109の別dirで再検査する。次段の未検証draftは.cache/wip/extrema_template_general_20261108/{add_raw,prepare_ref_value}.draft.lean。検査対象へは未反映、全件gate後にfresh生成モデルでcompile/kernel検査してから登録する。C++原本/公開headerは今回変更なし。
- `.cache/wip/library_layout_20261108/`: moves.jsonで118ファイルの移動とヘッダ58同一/1include変更を確認。登録59・登録基盤19tests成功。実38333はinventory0/all1（全件gate未完）。all.logは59CPP成功とModInt橋渡し失敗を記録。modint_relocation.jsonで同じ旧配置でも生成差分が存在することを確認。実70116は58bridge/ZIP収録59件・単独/一括include検査をすべて終了0で回収済み。relocation_state.json参照。この旧配置検査のjobは終了済み。機密検査は同dir secrets/check.py、inputs.json/receipt.jsonで最終hashと結果を確認。
- `.cache/wip/member_template_result_20261108/new/`: 新3tests/161.944秒終了0。元Add/Set×Max/Minはnanoda2825宣言×4、custom2field copy/constructは2817。native/UBSan、未具体化型・不正要求・副作用条件の拒否、入力hash不変が成功。
- 同 `related/`: 実29467は18tests/350.508秒終了0。nanoda 2815/2811/4126/4104/4102/4102/4072/4072/4086/4316/2834/2648/2820。Sum caller・const/prefix・constructor/factory・class-copy/union_find・同名record拒否が成功。私的harnessの旧base置換漏れで古いrelatedのinputs/logを上書きしたため、今回の正本をこの新relatedへ複写済み。旧16testsのreceiptだけはlegacy_related_receipt_84162.json、旧hash根拠には使わない。
- `.cache/wip/member_apply_call_20261108/registered/`: Sum applyとcomposeの3tests/209.825秒終了0。Set apply4126/Add apply4104、compose4072×2/4102×2。Add総IR work増分≤24/Set≤25。新共有prepare補題の最終proof-security/root照合と全件gateも20261109に成功。
- `.cache/wip/tree_lca_rows_20261108/registered/`: 新3rootsと既存LCA callerのnanoda5277、2tests/11.602秒終了0。旧上限だけ戻した4頂点負例は境界assertで失敗、修正後成功。TreeLcaCallのbuildも成功（既存依存の非推奨警告あり）。
- 配置変更前の共有240 checksの旧結果は、現在の成功根拠には使わない。現在の全件成功は20261109/final_gate。機密検査の現時点の根拠は20261109/secretsのinputs.jsonであり、後続変更は最終hashで再検査する。

## 原本ごとの進捗と懸念

L=`experiments/library/cpp/`、L3=`experiments/library3/cpp/`。公開部分ありでも元class全体の検証は未完了。詳細・証拠は [原本台帳](../verification_inventory.json)、[移植違反一覧](../experiments_status.md)、[問題点](../experiments_findings.md)、[修正記録](fixes.md)。

| 原本 | 進捗 | 懸念・残件 |
| --- | --- | --- |
| `L/algebraic_structure/group.hpp` | 完了（整数具体化 long long・int） | 2026-11-09 intを追加、全定理を証明、全件gate成功。浮動小数Tは基盤整備後 |
| `L/algebraic_structure/monoid.hpp` | 完了（整数具体化 long long・int） | 2026-11-09 intを追加し全定理証明、全件gate成功。浮動小数TはC++回帰のみ、Leanは基盤整備後 |
| `L/algebraic_structure/monoid_lazy.hpp` | 進行中 | Sum applyの任意caller接続済み。MaxMin apply<M>はLL全入力（Addは加算範囲内）・任意caller接続まで。元API候補はexperimentalにあり、任意T/M・lifetime・公開切替は未 |
| `L/array/cumulative_sum.hpp` | 完了（整数具体化 long long・int） | 2026-11-11: `verifier/vector_bindings.py` の `merge_type_probes` で同位置・同実体の型probeを論理和に統合し `int` 具体化を生成。`Proofs/CumulativeSum{,2D}Int{Exec,Call}.lean` に i32 版の全定理（s64 固定の準備補題 `prepare_fs/frr/ft`・`mvFT`・`fwFT_init`・`mvV2D`・`fwV2D_init` は i32 複製を同ファイルに置く）。他の整数型・浮動小数Tは基盤整備後 |
| `L/array/doubling.hpp` | 部分 | 公開部品あり。元class/全API・汎用型との一致と全体検証が未完 |
| `L/array/element_count.hpp` | 部分 | 候補あり。原本API全体の生成/証明/公開判定は未 |
| `L/array/search_util.hpp` | 部分 | 公開部品あり。元class/全API・汎用型との一致と全体検証が未完 |
| `L/array/sort_util.hpp` | 部分 | 公開部品あり。元class/全API・汎用型との一致と全体検証が未完 |
| `L/fps/convolution.hpp` | 未 | NTT/FPSの元API・modint依存と計算量の生成/証明は未 |
| `L/geometry/line.hpp` | 未 | 原本API/依存型の変換・Lean証明・C++/include検査が必要 |
| `L/geometry/polygon.hpp` | 未 | 原本API/依存型の変換・Lean証明・C++/include検査が必要 |
| `L/geometry/vector.hpp` | 未 | 原本API/依存型の変換・Lean証明・C++/include検査が必要 |
| `L/graph/bellman_ford.hpp` | 部分 | 公開部品あり。元class/全API・汎用型との一致と全体検証が未完 |
| `L/graph/dijkstra.hpp` | 部分 | 公開部品あり。元class/全API・汎用型との一致と全体検証が未完 |
| `L/graph/edge.hpp` | 未 | 原本API/依存型の変換・Lean証明・C++/include検査が必要 |
| `L/graph/edge_flow.hpp` | 未 | 原本API/依存型の変換・Lean証明・C++/include検査が必要 |
| `L/graph/find_cycle.hpp` | 部分 | 公開部品あり。元class/全API・汎用型との一致と全体検証が未完 |
| `L/graph/graph_flow.hpp` | 未 | 原本API/依存型の変換・Lean証明・C++/include検査が必要 |
| `L/graph/graph_list.hpp` | 未 | 原本API/依存型の変換・Lean証明・C++/include検査が必要 |
| `L/graph/graph_matrix.hpp` | 未 | 原本API/依存型の変換・Lean証明・C++/include検査が必要 |
| `L/graph/lowlink.hpp` | 部分 | 公開部品あり。元class/全API・汎用型との一致と全体検証が未完 |
| `L/graph/prim.hpp` | 部分 | 公開部品あり。元class/全API・汎用型との一致と全体検証が未完 |
| `L/graph/topological_sort.hpp` | 部分 | 公開部品あり。元class/全API・汎用型との一致と全体検証が未完 |
| `L/graph/warshall_floyd.hpp` | 部分 | 公開部品あり。元class/全API・汎用型との一致と全体検証が未完 |
| `L/interval/interval.hpp` | 完了（stream演算子は方針で対象外） | 2026-11-09 `==`/`!=`/`<`/`>`/`<=`/`>=` を追加し一般定理・全件gate成功（commit 171a6bb）。次は `L/interval/interval_union.hpp` など小さい原本から同じ流れ（C++追加→nested_irで生成→Lean定理→statements再生成→全件gate→commit） |
| `L/interval/interval_union.hpp` | 部分（着手調査済み） | 元APIの復元を選択（2026-11-09）。調査: `verifier/` に `pair` 対応が皆無。必要な拡張は (1) `vector<pair<T,T>>` を2要素recordの要素とするvector、(2) `std::sort` のpair比較契約（またはソートの内部モデル）、(3) 構造化束縛 `auto &&[l, r]`、(4) `emplace_back(l, r)` と `.back().second` 代入、(5) vectorの値返し。公開側は現状2本のvector＋挿入ソート（違反として一覧済み） |
| `L/modint/dynamic_modint.hpp` | 部分 | 公開部品あり。元class/全API・汎用型との一致と全体検証が未完 |
| `L/modint/modint.hpp` | 部分 | 公開ModIntの11モデル/一般証明を更新、bridge/kernel成功。全件gate成功。原本class全API/汎用型の移植は未完 |
| `L/number/ratio.hpp` | 部分 | 公開部品あり。元class/全API・汎用型との一致と全体検証が未完 |
| `L/number/square_matrix.hpp` | 部分 | 比較・powの不具合とAPI型/traitを修正。候補の全class一般証明/公開切替は未 |
| `L/number_theory/enumerate_quotients.hpp` | 部分 | 公開部品あり。元class/全API・汎用型との一致と全体検証が未完 |
| `L/number_theory/factorize.hpp` | 未 | 原本API/依存型の変換・Lean証明・C++/include検査が必要 |
| `L/number_theory/floor_sum.hpp` | 部分 | 公開部品あり。元class/全API・汎用型との一致と全体検証が未完 |
| `L/number_theory/is_prime.hpp` | 部分 | 公開部品あり。元class/全API・汎用型との一致と全体検証が未完 |
| `L/random/xorshift.hpp` | 部分（調査済み） | 台帳「済」は過大。公開版は `get()` のみ。2026-11-09の試験で `get_int`/`get_ll`（`get()` をthis呼出し）を足すと共通変換器はモデル生成に成功（`Xor64_get_int` 等、get本体をinline）。残り: 整数2メソッドのLean証明（divrem・u64→int32 cast・ma-mi オーバーフロー前提）と、`get_double`/`get_double(lo,hi)`/`get_normal`（pow/sqrt/log/cos、浮動小数のRat＋誤差予算の基盤が未整備） | 2026-11-10追記: `get_int`/`get_ll` は `signed_conversion = "gcc13.3-lp64-twos-complement"` が必要（`mi < 0` で `.cast` は失敗扱い、`.targetCast` なら正しい）。現状は `tools/public.py` が `state_ir` のみ許可、`verifier/nested_bridge.py` が `lower_source` に方針を渡さない。この2点を拡張すれば `nested_ir` でモデル生成に成功することを確認済み（`Xor64_get_ll` が `.targetCast ⟨64,true,false⟩` を含む）。残り: 参照1個＋値渡し2個の呼出し準備補題、本体の実行・結果（`mi + xnext s % (ma-mi)`）、int版、浮動小数2メソッド。
| `L/segment_tree/binary_indexed_tree.hpp` | 部分 | 公開Fenwickクラスに構築3種/add/sum2種、+=のみの型を保持。任意T・厳密lifetimeは未 |
| `L/segment_tree/lazy_segment_tree.hpp` | 部分 | 公開chmin/maxの部分検証。元のobject/全作用/search左右・汎用性は未 |
| `L/segment_tree/segment_tree.hpp` | 部分 | 公開版は値/静的policyへ変更。元のモノイドobject・search左右・全汎用性の復元は未 |
| `L/segment_tree/segment_tree_beats.hpp` | 進行中 | 構築→15vector/2scalar export・6操作→receiver復元まで。Safe導出・任意操作列・償却/総資源・全lifetime/公開切替は未 |
| `L/segment_tree/segment_tree_beats_sum.hpp` | 未 | 別原本の全API/償却・重複統合を未確認 |
| `L/set/multiset.hpp` | 未 | std::multiset契約・元APIの変換/証明が必要 |
| `L/set/set.hpp` | 未 | std::set契約・元APIの変換/証明が必要 |
| `L/string/char_count.hpp` | 部分 | 局所監査のみ。標準string操作と汎用性の生成/証明は未 |
| `L/string/rolling_hash.hpp` | 部分 | 公開部品あり。元class/全API・汎用型との一致と全体検証が未完 |
| `L/tree/tree.hpp` | 部分 | LCA上限修正と全行降下定理/全対C++成功。元class全体・singleton構築・cost型/直径等は未 |
| `L/union_find/disjoint_set_union.hpp` | 部分 | 公開部品あり。元class/全API・汎用型との一致と全体検証が未完 |
| `L/union_find/union_find.hpp` | 部分 | 公開クラスの経路圧縮/統合・5scalar/3vector連携を検証。全原本/汎用型/lifetime監査は継続 |
| `L3/AlgebraicStructure/Group.hpp` | 部分 | 有限LL・Affine<int>の生成/一般caller済み。任意T・全object/lifetimeは未 |
| `L3/AlgebraicStructure/Mapping.hpp` | 部分 | Affineの値渡し/型変換を維持して有限具体化。任意T/全objectは未 |
| `L3/AlgebraicStructure/Monoid.hpp` | 部分 | library3の有限LL具体化を監査。任意T・全object/lifetimeは未 |
| `L3/Array/CumulativeSum.hpp` | 部分 | 公開部品あり。元class/全API・汎用型との一致と全体検証が未完 |
| `L3/Array/SortUtil.hpp` | 部分 | 公開部品あり。元class/全API・汎用型との一致と全体検証が未完 |
| `L3/Geometry/Point.hpp` | 未 | 原本API/依存型の変換・Lean証明・C++/include検査が必要 |
| `L3/Graph/BellmanFord.hpp` | 部分 | 公開部品あり。元class/全API・汎用型との一致と全体検証が未完 |
| `L3/Graph/Dijkstra.hpp` | 部分 | 公開部品あり。元class/全API・汎用型との一致と全体検証が未完 |
| `L3/Graph/GraphL.hpp` | 未 | 原本API/依存型の変換・Lean証明・C++/include検査が必要 |
| `L3/Graph/GraphM.hpp` | 未 | 原本API/依存型の変換・Lean証明・C++/include検査が必要 |
| `L3/Graph/Lowlink.hpp` | 部分 | 公開部品あり。元class/全API・汎用型との一致と全体検証が未完 |
| `L3/Graph/Prim.hpp` | 部分 | 公開部品あり。元class/全API・汎用型との一致と全体検証が未完 |
| `L3/Graph/TopologicalSort.hpp` | 部分 | 公開部品あり。元class/全API・汎用型との一致と全体検証が未完 |
| `L3/Graph/UnionFind.hpp` | 部分 | 有限クラス変換と公開版との差を確認。元版の全API/検証完了監査は未 |
| `L3/Graph/WarshallFloyd.hpp` | 部分 | 公開部品あり。元class/全API・汎用型との一致と全体検証が未完 |
| `L3/ModInt/ModInt.hpp` | 部分 | 公開ModIntのモデルずれは単体検査成功。元版の全API/汎用型への適用は未完 |
| `L3/NumberTheory/Factorize.hpp` | 未 | 原本API/依存型の変換・Lean証明・C++/include検査が必要 |
| `L3/NumberTheory/IsPrime.hpp` | 部分 | 公開部品あり。元class/全API・汎用型との一致と全体検証が未完 |
| `L3/SegmentTree/SegmentTree.hpp` | 部分 | 元版の全API/型の保持と公開版との差の解消が必要 |

テンプレート6件（L/L3各3件）とdriver65件は原本台帳で別管理。テンプレート自体の全検証と型/マクロ/乱択契約は未完。driverのコンパイル成功は依存ライブラリの証明には数えない。

## 詳細資料

- [元template class](../original_template_classes.md)、[class copy/constructor監査](../class_copy_audit.md)、[Beats候補](../beats_wide_candidate.md)、[信頼境界](../trust_policy.md)
- [CI/リリース記録](ci_release_handoff_20261103.md)は過去の経過資料。現行のpush粒度と再開地点はこの文書を優先する。
- 古い履歴は [11月1日以前](handoff_history_20261101.md)。今回の上書き前snapshotは `.cache/wip/library_layout_20261108/handoff_before.md`（ローカルのみ）。

- 2026-11-10: `Proofs/GenericCall|GenericLazy|GenericExtrema|SortPairsFrame` を `verifier/support.toml` の `lean_modules` に登録し、`verification/statements.json` を再生成（`NStmt` の sortPairs 追加分の既存ダイジェスト変更を受け入れ）。`tools/check_proof_security.py` 成功（約750秒、フル再構築時）。`monoid_lazy.hpp` は未完（`[x]` 未記入）。

- 2026-11-10: apply系の add フィクスチャ（`generic_extrema_add_apply`, `generic_sum_add_apply`）に、任意の符号付き `ty` で和が範囲外なら最初の宣言で fault する定理 `raw_sum_overflow_faults` を追加（`tests/test_generic_template_family.py` の該当2テスト成功、公理は標準3種以内）。未了: 引数スロット欠落の拒否、符号なしの折返し、`RangeAdd_id`/`RangeMax`/`RangeMin` の group/monoid 依存部、変換器の `prog (t : Ty)` 直接出力、公開側への切替。`monoid_lazy.hpp` は未完（`[x]` 未記入）。

- 2026-11-10: apply系4フィクスチャに引数オブジェクトの拒否定理（`missing_argument_object_rejected`, `extra_argument_object_rejected`, `incomplete_argument_rejected`, `vector_argument_rejected`）を任意 `ty` で追加、該当4テスト成功。apply系の「受け手・引数スロット欠落」拒否は完了。残り: 符号なし折返し、`RangeAdd_id`/`RangeMax`/`RangeMin` の group/monoid 依存部、変換器の `prog (t : Ty)` 直接出力、公開側への切替、浮動小数 `T`。`monoid_lazy.hpp` は未完（`[x]` 未記入）。

- 2026-11-10: add系2フィクスチャに、符号付き/符号なし/bool を一括して扱う `raw_exec_conv`（`ty.convert` の結果を仮定）と、符号なしの折返し（mod 2^width）を直接述べる `raw_exec_wrap` を追加。成功条件の一般化は本体（raw）層まで。`ObjectView` 層（`view_export_correct`/`object_export_correct`）の折返し版は未了。残り: `RangeAdd_id`/`RangeMax`/`RangeMin` の group/monoid 依存部、変換器の `prog (t : Ty)` 直接出力、公開側への切替、浮動小数 `T`。`monoid_lazy.hpp` は未完（`[x]` 未記入）。

- 2026-11-10: add系2フィクスチャの view/object 層まで折返しを一般化（`stage_ready_conv`/`view_export_correct_conv`/`object_export_correct_conv`＝`ty.convert` の結果を仮定、`object_export_wrap`＝符号なしで `mod 2^width` した値をエクスポート）。apply系4件の一般化は符号付き・符号なし・fault・拒否まで完了。残り: `RangeAdd_id`/`RangeMax`/`RangeMin` の group/monoid 依存部、他ファミリ（ctor/factory/compose 等）の折返し版、変換器の `prog (t : Ty)` 直接出力、公開側への切替、浮動小数 `T`。`monoid_lazy.hpp` は未完（`[x]` 未記入）。

- 2026-11-10: `generic_add_compose.lean` を `s`＋`hc : ty.convert (x+y) = some s` で既存定理ごと一般化（範囲内は `s = x+y` の特殊例）、`object_compose_wrap`（符号なし折返し）を追加。残りの算術を含むfixture: `generic_add_sum`, `generic_friend_op`, `generic_record_apply`, `generic_set_apply_sum`, `generic_sum_set_apply`（`product` を含む）。

- 2026-11-10: 共有補題に折返し版を追加。`Proofs/GenericCall.lean`: `convert_valid`, `convert_wrap`, `addG_den_conv`, `rangeadd_compose_conv_gen`, `addG_den_overflow`。`Proofs/GenericLazy.lean`: `rangesum_op_x_conv_gen`, `rangeadd_applyExt_conv_gen`, `rangeadd_applySum_conv_gen`, `rangeset_applySumX_conv_gen`（`ty.convert` の結果 `s`/`q` を仮定。公理は標準3種）。次はこれらを使うfixture（`generic_add_sum`, `generic_friend_op`, `generic_record_apply`, `generic_set_apply_sum`, `generic_sum_set_apply`）の in-place 一般化。

- 2026-11-10: 算術を含む全 generic フィクスチャ（`generic_add_sum`, `generic_friend_op`, `generic_record_apply`, `generic_add_compose`, `generic_set_apply_sum`, `generic_sum_set_apply`, add系apply2件）を `ty.convert` の結果（`s`/`q`/`s13`）を仮定する形へ一般化済み（範囲内は特殊例、符号なしの折返しは `convert_wrap`、符号付きの範囲外は `addG_den_overflow` 等でfault）。折返しの直接版（`*_wrap`）は add_compose/add_apply 2件のみ。残り: 変換器の `prog (t : Ty)` 直接出力、`RangeAdd_id`/`RangeMax`/`RangeMin` の group/monoid 依存部、公開側への切替、C++ のオブジェクト寿命の厳密検証、浮動小数 `T`。`monoid_lazy.hpp` は未完（`[x]` 未記入）。

- 2026-11-10: **公開側切替の設計メモ（`monoid_lazy` の元のネストAPI）**。レジストリの翻訳方式は `state_ir`/`nested_ir`/`context_class_ir` のみ（`tools/public.py:50`、`verifier/nested_bridge.py`）で、ネストしたクラステンプレート（`RangeAddRangeSum<T>::RangeSum` 等）は表現できない。公開するには新しい翻訳方式（例 `template_class_layout`）が要る: (1) `tools/public.py` で方式・bridge・宣言名（ネスト名）を許可、(2) bridge は登録した各インスタンス（family×T）について `emit_class_layout`/`lower_template_class` を再生成して `Proofs/Generated/*.lean` と一致を確認、(3) 現在 `tests/lean/generic_*.lean` にある一般証明を `Proofs/` のモジュールに移して `proof` に登録、(4) `public_declarations` にネスト宣言、(5) `statements.json` 再生成、(6) テスト・docs・check_public 全件。`tests/test_generic_family_*.py`（31本）は `support.toml` の `checks` に登録済み。T の対象は変換器の整数4種（`short`/`char`/浮動小数は未対応）。

- 2026-11-10: **公開側切替のアーキテクチャ（次の着手点）**。生成モデル（`emit_class_layout`）約1400行のうち、`MemberCopy`（約1000行）・`MemberView`・`MemberFactory`・`Stages` は T/family に依存しない固定の補助コード（`verifier/class_copy_layout.py` の定数）。(A) これを共有モジュール `Proofs/Member*.lean` に出し、生成物は `import`＋`open` する（インスタンス固有の `def`・`exportViewFuel` 等だけ約400行）。(B) `tests/lean/generic_*.lean` の一般証明は、生成名前空間にテスト側で貼り付ける現行方式をやめ、`ty` 族（`gApply ty` 等）だけを参照する共有 `Proofs/` モジュールとして1回だけ証明する（`lake build` が+1時間にならない）。(C) 新翻訳方式 `template_class_layout` は、登録インスタンス（family×T、T=変換器の整数4種）ごとに生成モデルを再生成して照合し、族との `rfl` 一致（現 `tests/test_generic_family_*.py` 相当）を検査する。(D) 最後に `library/` を元のネストAPI（std:: 修飾、`ll`→`long long`）へ切替、`public_declarations`・tests・docs・statements.json・全件gate。

- 2026-11-10: **公開側切替を、別アーキテクチャで実現**。`library/algebraic_structure/monoid_lazy.hpp` に元の入れ子API（4 family。`std::` 修飾と `ll`→`long long` のみ差）を追記し、既存の平らなクラスは簡便APIとして維持（`nested_ir` モデルは未インスタンス化のネストテンプレートを無視するため不変）。`monoid_lazy.toml` の `source_sha256`/`public_declarations` を更新、`tests/monoid_lazy.cpp` に入れ子APIの検査を追加、`tests/test_monoid_lazy_original_api.py` は公開版と原本のトークン一致＋全driver実行に変更（`check_public --component monoid_lazy --mode cpp` 成功）。共有補助 `Proofs/MemberSupport.lean`（`emit_class_layout(shared_support=True)`）と、一般証明の共有モジュール `Proofs/MonoidLazyGeneric/*.lean`（23本）を追加（`support.toml`・`Proofs.lean` に登録済み、`tools/public.py` の共有モジュール置き場に `Proofs/MonoidLazyGeneric` を許可）。次: フルgate（`check_proof_security.py`・`check_public.py --mode all`）、`tests/test_generic_family_*.py` を共有モジュール利用に簡素化（任意）、`[x]` 付与の判断。

- 2026-11-11: 全件gateで独立kernel（nanoda）がスタックオーバーフロー。原因は `Proofs/MonoidLazyGeneric/AddSum.lean` の `e_correct`/`default_correct` が `i32.valid 0 = true` を `rfl`（`2^31` 等の評価）で示していたこと。`Proofs.GenericLazy.valid_zero i32` に置換（スタックは増やさない）。切り分けは export の root を module ごと→宣言ごとに絞って nanoda を単独実行（`/tmp/bisect/run.py` 相当: lean4export `Proofs -- BUILTINS permitted names`、cwd はリポジトリ直下）。**教訓: 独立kernelでは具体的な幅の `Ty.valid` を `rfl`/`decide` で示さず、一般補題を使う。**

- 2026-11-11: **`monoid_lazy.hpp` を verify 完了**（チェックリスト `[x]`、コミット 83dbf50）。全件gate成功: `check_public.py --mode all` 59部品、独立kernel 51499宣言エラーなし（セキュリティ検査約850秒、他はキャッシュ）。範囲: 元の入れ子API公開、任意 `ty` の一般証明＋整数4種の生成モデル全数照合。残す制約: `short`/`char`（変換器が整数拡張未対応）・浮動小数T・C++の厳密なオブジェクト寿命（コピー/破棄回数）は未検証として `docs/monoid_lazy.md`・`docs/experiments_status.md` に記載。push は未実施（手動承認待ち）。次のチェックリスト対象は `experiments/library/cpp/array/cumulative_sum.hpp`。
- 2026-11-11: Lean検証時間の改善候補（AGENTS.md の継続改善方針）: キャッシュ無効時の `tests/test_template_class_layout.py` が単独1853秒（40ケースがそれぞれ固定nanoda約4100宣言を再検査）。`verifier/*.py` のどの変更でも再実行されるため、(1) キャッシュキーを実際に import する verifier モジュールに限定、(2) 同一生成モデルの kernel 検査を共有、(3) ケースを family 単位にまとめる、を検討する。`cumulative_sum` の i32 証明4ファイルは各1分未満。
- 2026-11-11: **`cumulative_sum.hpp` を verify 完了**（整数具体化 long long・int）。全件gate成功: `check_proof_security.py` と `check_public.py --mode all` 59部品（7200秒上限を1回超過したため2回に分けて実行、失敗なし）、独立kernel 51883宣言エラーなし。statements は既存命題の変更なしで7定理追加。push は未実施。次のチェックリスト対象は `experiments/library/cpp/array/element_count.hpp`。

- 2026-11-11: **`element_count.hpp` を移植**（公開 `library/array/element_count.hpp`、具体化 `std::vector<long long>`・`std::vector<int>`）。原本は要素型に `T`（コンテナ型）を使う不具合で標準コンテナに具体化できなかったため、`typename T::value_type` に修正（引数 `const T &v` は元のまま。`docs/agent/fixes.md`）。変換器: `vector<pair<A,B>>`（範囲が入れ子の整数型）を広い型の2行で表し狭いフィールドは拡大変換で格納（狭いフィールドの読み書き・sort・範囲forは拒否、引数は同型pairのみ）、戻り値の `typename std::vector<X>::value_type` を型probe付きでXへ、宣言のないブロックからのvector返却はスコープなしで下げる（`NState.leave` は退出スコープの根しか移さないため）。Lean: `Proofs/AppendCapacity.lean`（容量上界つき行追加）、`Proofs/FamilySteps.lean`（Family上の宣言/代入/条件）、`Proofs/ElementCountExec.lean`（行型tyと行1の式cvについて一般の本体証明）、`Proofs/ElementCountCall.lean`（`element_count_ll_correct`/`element_count_int_correct`: 結果の2行=rleの値/長さ、vの不変、仕事量・領域の線形上界、公理は標準3種）。`statements.json` は既存命題の変更なしで57定理追加。全件gateで lean4export の引数が ARG_MAX（2MiB）を超えたため、`tools/check_proof_security.py` で根を被覆集合へ縮め出力後に全宣言の包含を検証する形にした（`docs/proof_security.md`）。

- 2026-11-11: **CI の短縮と検証方式の見直し**。(1) CI を16シャード＋最終監査ジョブに分割（`tools/ci_shards.py`、重み `tools/ci_weights.json` は CI ログから `python3 tools/ci_shards.py update LOG...` で更新）。(2) CI の `LEAN_NUM_THREADS=1` で Lake がモジュールを1つずつビルドしていたため、`PROOF_BUILD_THREADS`（CIはコア数）で証明ビルドだけ並列化（冷えた全ビルド 44〜80分→約22分）。run 42994061436 は約2時間→62分（ほぼ全モジュールの再ビルドを含む）。(3) ユーザー決定で方式を変更（`docs/redesign_2026-11.md`、AGENTS.md 反映済み）: モデル証明＋制限構文の機械翻訳、整数範囲は前提、寿命・ヒープ領域は対象外、計算量はオーダー、全ビルド込みCI 30分以内。(4) `segment_tree_beats` の公開を取り下げ（旧証明228モジュール・約50%を削除、`statements.json` は削除のみ）。pushed: 722e957（CI分割）, ab698a6, 30e96f9, 1642172（重み更新・`cold_build` 手動実行入力）。local main は element_count の17コミットが未push（全件gate未完了、作業ツリーの `check_proof_security.py` の ARG_MAX 対策も未コミット）。次: 冷えたビルドの計測（workflow_dispatch `cold_build=true`）、新方式の翻訳器を小さい部品で試作。

- 2026-11-11（続き）: **全件CIが冷えた全ビルド込みで30分以内**。不要な旧方式の証明（寿命・コピー・ムーブ・ピーク領域・所有者/エイリアス）とその検査を削除し、`segment_tree`・`lazy_segment_tree`・`find_cycle` も検証待ちとして取り下げ（`docs/redesign_2026-11.md`）。計測: push run 43020608471 は12.5分、`cold_build=true` の run 43022586938 は22.4分（全ビルド735秒、kernel再生310秒、独立kernel 116秒）。公開55部品。pushed head 7e378fd。local main は element_count の17コミットが未push（全件gate未完了、作業ツリーの `check_proof_security.py` の ARG_MAX 対策も未コミット）。次: 新方式の翻訳器を小さい部品で試作し、取り下げた4部品（beats を含む）を新方式で再公開する。部品を足すたびに冷えたビルドを計測する。

### 2026-11-15 Ratio乗除算の純粋モデルと生成対応

- 前回は進捗あり（全API候補、算術・stream証明と差分検査）。継続して `Proofs/Cpp/Lib/RatioMath.lean` に exact cancellation、非ゼロ商、交差約分mul/divモデル、積・商の値、除算のcanonical fieldsを追加（6定理、既存と合わせ17）。除算はd≠0・m≠0で証明し、入力eの非ゼロはこの等式には不要。乗算の値は両分母≠0で証明するが、未正規化入力の乗算結果のcanonical性は主張しない。
- `tests/lean/ratio_arithmetic_contract.lean` に生成 `*=`/`/=` のexact runと値の4定理を追加（合わせ18）。成功を仮定せず、前提からsome結果の存在と停止を示す。仕事量は2回のnumericGcdCost（除算はnormalize分も）を保持し、std::gcdの未規定上界を決め打ちしない。
- shared moduleのlake build成功（葉1.2秒）、fresh全API生成モデルに算術18定理を連結した直接Lean検査成功。公開側は旧3フィールドのまま。次は比較・等値、二項/スカラーwrapperの仕様、型対応と計算量根拠、全API公開への切替。全件gate/独立kernel監査/CI20分とpushは未実施。
- 更新後のstream/model契約テストは7件すべて成功（ログ `.cache/wip/ratio_restore/stream_harness.log`）。差分ハーネス、ASan/UBSan、fresh生成との対応を同じ入口で再検査した。

### 2026-11-15 Ratio比較・等値

- 前回は進捗あり（乗除算の純粋モデルと生成対応）。今回 `RatioMath` に正分母のGCD約分比較の≤/<対応と、正規化結果の等値iff有理数値等値を追加（数学層20定理）。`ratio_arithmetic_contract.lean` に比較のexact run/値、任意Tのフィールド等値判定、正規化済み入力の有理数等値との対応を追加（算術層22定理）。shared module buildと生成候補連結のLean検査成功、警告なし。
- 入力operator>>はnormalizeしないため、2/4と1/2のフィールド等値は偽、比較はequalであることを保持。stream差分テストにこれと負数の大小の両方向を追加した。公開側は旧3フィールド版のまま、全APIの移植完了ではない。
- 次は二項/スカラーwrapperの仕様、全型の対応、GCD/LCM費用根拠と計算量オーダー、全API公開切替・全件gate・独立監査・push後CI20分測定。push未実施。
- 検証結果: stream/model契約7件成功（37.244秒）。追加した未正規化比較ケースを含む汎用streamハーネスの単独再検査も成功。int/long longのC++ ASan/UBSanとLeanの出力一致、py_compile・diff --check成功。全体gateや独立kernel監査の代用とはしない。

### 2026-11-15 Ratio二項/スカラーwrapper

- 前回は進捗あり（比較・等値証明）。今回は四則それぞれのRatio/Ratio・Ratio/T・T/Ratioの12形について、任意Tの生成関数が複合代入のrunを呼び結果を射影することを証明。スカラー構築込みの追加仕事量は2、Ratio同士は1、非帰還もOption.bindで保持する。
- 同じ12形に整数有理数値の仕様を追加。前提からsome結果・仕事量の存在を示し、加減乗除と一致。scalar castはRat.divInt_oneで接続し、可換性を仮定して減算/除算の左右を入れ替えない。さらにゼロ除数の複合代入と3wrapper形のrun=noneを証明（assertで失敗する入力を成功扱いしない）。算術契約は22→50定理。fresh生成連結の直接Lean検査成功（警告なし）。
- 未完: 原本全Tへの整数表現対応・乗算等のcanonical不変条件・GCD/LCMの時間上界と領域のオーダー・公開header/TOML切替・statements再生成・全件gate/独立監査・push後CI20分計測。他の旧方式部品と取り下げ4部品等も残る。公開Ratioは引き続き旧3フィールド、pushなし。
- 検証: wrapper追加後のstream/model契約7テスト成功（37.809秒、ASan/UBSanとLean差分を含む）。最後に加えたゼロ除数4定理も含めた全50算術定理は直接Lean検査で成功。`git diff --check`成功。公開側の全件gate/独立kernel監査は未実施。

### 2026-11-15 Ratio正規化不変条件

- 前回は進捗あり（二項/スカラー全12形とゼロ除数）。今回 `RatioMath.Canonical n d := 0 < d ∧ Int.gcd n d = 1` を定義。normalizeの成立、canonical fieldsとの一致、normalize固定点、増減・加減・除算での保存を証明した。
- 乗算はLean標準Rat.mulの交差約分実装とのフィールド一致を証明し、canonicalな両入力から積のcanonical fieldsと不変条件保存を導出。Int.tdiv/edivの差はGCDによる除算の整除性で解消。未正規化のstream入力について保存を仮定していない。
- 生成モデルの前後置増減4形について、返値と更新されたreceiver両方のcanonical性、値、停止とexact ticksを接続。生成mul_assignについても値・canonical性を接続。数学層20→31定理、算術層50→55定理。shared module build成功（葉1.3秒、警告なし）。
- 未了: 全T/固定幅と数学Intの対応、GCD/LCM費用上界と時間・追加領域のオーダー、全API公開header/TOML/テストへの切替、statements再生成と全件gate/独立監査。その後に原本単位pushとCI20分確認。他の旧方式部品と取り下げ4部品等も残る。公開Ratioは旧3フィールドのまま、pushなし。
- 最終検証: 更新後のstream/model契約7件が成功。fresh全API生成に算術55定理＋stream契約を連結してLean検査、C++ ASan/UBSanとのdiffも同じ入口で成功。`py_compile`と`git diff --check`成功。最終spec/security監査や全件gateの成功とは扱わない。

### 2026-11-15 Ratio型別検査と除算の接続

- 前回は進捗あり（canonical不変条件と乗算）。今回はdiff_harnessの数値stream実現にshort/short intの16bit境界を追加。shortを32bit intと同一の抽出へ落とさず、範囲外の読取りは[-32768,32767]へ切詰めとfailで検査する。既存の正負範囲超過/EOF/不正/未正規化比較ケースをshort/int/long longで行う。char/signed charは文字抽出なので引き続き拒否。unsignedと幅混在も未対応。
- RatioMathへLCM共通分母の左右の除算が整除によりInt.tdiv/edivで一致する2定理を追加（数学層33定理）。GCDの対応と合わせ、Ratioの負数の丸め差を説明する。shared build成功（葉1.3秒、警告なし）。docs/translation.mdの古い「乗除算・比較・ラッパー未証明」の記述を現在の証明範囲へ修正。
- 未了: 全T/固定幅の数学モデル対応をこの有限差分検査で証明したとはしない。GCD/LCM費用の時間上界・追加領域、全API公開切替、全件gate/独立監査、push後CI20分が残る。公開Ratioは旧3フィールドでpushなし。
- 検証結果: short追加後のstream/model契約7件成功（46.913秒）。3型のC++ ASan/UBSanとLean差分一致、fresh生成との契約証明、py_compile、diff --check成功。追加したLCM2補題はshared module buildでも検査済み。

### 2026-11-15 Ratioの明示GCD/LCM候補

- 前回は進捗あり（shortの型別streamとLCM整除）。std::gcd/lcmには時間上界規定がないため、差し替え候補 `experiments/verification/number/ratio_numeric.hpp` にtemplateのEuclid/符号処理/LCMを用意した。公開部品ではなく、最終的にはRatioの非公開helperへまとめる。原本の公開APIは変えていない。現全API候補もstd版のままで、まだ差し替えていない。
- `tests/lean/ratio_numeric_contract.lean` は毎回生成したモデルについて、非負GCD・符号付きGCDが正しい値を返して停止し、仕事量がそれぞれt+2+gcdCost / t+3+gcdCost以下であることを証明。既存gcdCostはlog2(a*b)+最大2なので、STLの費用仮定に頼らない。whileモデルのfuel制約はb.toNat/natAbs<2^64として明示（標準の符号付き64bit値は範囲内）。mvcgenの実験的tactic警告のみ、証明の未解決goalなし。
- `tests/test_ratio_numeric_model.py` をsupport checksへ登録。生成モデルへ証明を連結してLeanで検査し、190入力×3関数×short/int/long longをPython math.gcd/lcmと照合。C++ ASan/UBSanとLeanの差分も検査する。0、負、互いに素、Fibonacci、short境界を含む（最小負数のabsやLCMオーバーフローは契約外として除外）。
- 次はLCMの正しさ・時間上界、helperの型一般対応とRatio内部への組込み、既存算術契約の費用式更新、追加領域オーダー、全API公開切替・全件gate/独立監査・push後CI20分。公開Ratioは旧3フィールド、push未実施。
- 最終検証: 符号付き証明追加後の2テストが10.032秒で成功。fresh生成との2証明、Python期待値、3型のC++ ASan/UBSanとLean一致、py_compile/diff --check成功。全件gate/独立kernel監査は未実施。

### 2026-11-15 Ratio LCM補助の証明

- 前回は進捗あり（明示Euclidと符号付きGCD）。今回 `RatioMath.lcm_magnitude_formula` を追加（数学層34定理）し、絶対値をGCDで割ってから掛ける式とInt.lcmが一致することを証明した。
- staging ratio_lcmは既に絶対値を取った後の呼出しをratio_gcd_nonnegativeへ変更し、重複した符号処理/入口tickを省いた。生成モデルの `ratio_lcm_signed` は0入力・正負4分岐を含めてInt.lcmとの一致、停止、t+3+gcdCost(|a|,|b|)上界を証明。GCD/LCMのSTL時間仮定を使わない。gcdCost≤2+log2(a*b)も明記した。whileのb.natAbs<fuel制約は維持。
- `tests/test_ratio_numeric_model.py` はfresh生成にRatioMathをimportしてLCM証明も検査する。190入力×3関数×3型のASan/UBSan・Python・Lean照合を継続。
- 次はこのhelperをRatioの非公開関数へ組込み、既存の算術/stream契約をfresh生成モデルへ接続して費用式を更新する。元template/APIを保持し、候補の本体同一テストは許可したGCD/LCM置換を明示して修正する必要がある。追加領域・全型対応、公開切替/全件gate/独立監査、push後CI20分は未完了。公開Ratioも全API候補もまだstd版のままでpushなし。
- 最終検証: LCMとlog上界を含めた更新後の2テスト成功。freshモデルとの4定理、190入力×3関数×3型のPython/C++ ASan/UBSan/Lean一致、py_compile、diff --check成功。mvcgenの実験警告と既存simp分岐のlinter警告は残るが、未解決goalなし。全件gate/独立kernel監査は未実施。

### 2026-11-15 Ratio全API Euclid候補の組込み

- 前回は進捗あり（明示LCMの証明）。`experiments/verification/number/ratio_euclid.hpp` に全APIを保持した別候補を作成し、3個のnumeric helperをRatioの非公開static関数へまとめた。std呼出しをこのhelperへ置換し、不要なnumeric includeを除いた以外は既存std版候補と一致することをテスト。既存std版は55算術契約の比較基準としてまだ残す。最終公開は1headerにまとめる。
- 翻訳器はDeclRefExprのstatic CXXMethodDeclを名前でなく宣言idで解決。別クラスの同名staticへの誤対応は拒否。std::numeric_limits::max等の既存契約は従来の明示ハンドラを通す（最初の再生成チェックでここを検出して修正）。同名自由関数とprivate staticのnative/Lean回帰、および別クラス参照を誤受理しない負例を追加。
- `tests/test_ratio_euclid_model.py` をsupport登録。fresh全クラス生成でprivate helperの4定理とstream2定理を接続。`tests/lean/ratio_euclid_contract.lean` にnormalize/2引数構築/単項マイナス/乗算の4仕様を追加。純粋モデルのフィールドに一致し、仕事量はそれぞれ4+gcdCost、5+gcdCost、6+gcdCost、7+2個のgcdCostで上から抑える。停止とhelperのfuel前提を含み、NumericCost仮定は不要。
- 検証: Euclid候補4テスト40.117秒、既存friend8テスト26.922秒、更新したstatic宣言identity回帰1テスト2.352秒すべて成功。単独include・既定型・自己除算と、short/int/long longの入出力/未正規化比較のASan/UBSanとLean差分も実行。登録50モデルの再生成一致、py_compile/diff --check成功。
- 次はEuclid版の加減・除算・比較・全wrapperのモデル/費用接続と型一般対応、追加領域上界。全API公開header/TOML/テスト切替とstd候補/一時helper整理、全件gate/独立監査、原本単位pushとCI20分測定が残る。公開Ratioは旧3フィールド、pushなし。他の旧方式部品と取り下げ4部品等の目標も維持する。

### 2026-11-15 Euclid版Ratioの残る演算

- 前回は進捗あり（全API Euclid候補とnormalize/構築/負号/乗算）。今回 `ratio_euclid_contract.lean` に加減・除算・比較の仕様を追加。結果は既存純粋モデルのフィールドに一致し、仕事量上界は加減8+GCD(d,e)+GCD(z,l)、除算11+GCD(n,m)+GCD(d,e)+GCD(z,w)、比較4+GCD(d,e)。GCD表記はgcdCostの評価値。途中のl/wを含むwhile燃料前提を明示し、成功を仮定せず停止を示す。
- 全12形の二項/左右scalarラッパーに任意Tのrun対応を追加（複合代入の状態・非帰還・費用を保持、追加tickは1/2）。scalar構築・前後置増減・単項plus・任意Tのフィールド等値・正規化済み等値の値・ゼロ除数4形の証明もEuclidモデルへ接続。Euclid算術契約は計32定理。fresh生成連結のLean検査成功（11.558秒、次に全テストでも再検査）。
- 全クラスを直接呼ぶ算術差分テストを追加。既存friendテストのFraction期待値を再利用し、入力用headerだけをEuclid全API候補へ差替える。これで全12形・複合代入・前後置・比較・自己除算を検査し、stream付きヘッダもそのまま生成する。
- 未了: これらを最終公開用Proofs/モデル/TOMLへ登録、C++型対応と追加領域オーダー、API全体の仕様catalog/両kernel監査、std候補/一時helper整理。公開Ratioは旧3フィールド、pushなし。全件再公開とCI20分目標は未達で、他の旧方式部品・取り下げ4部品も残る。
- 最終検証: Euclid全候補5テスト49.894秒、数値helper2テスト13.900秒で成功。32算術＋4helper＋2stream定理をfresh生成で検査。Fraction算術期待値、3型stream、helperのPython期待値とASan/UBSan/Lean差分が成功。py_compile/diff --check成功。最終仕様catalog/独立kernel監査や全件gateの成功とは扱わない。

### 2026-11-15 Ratioのbit数による仕事量上界

- 前回は進捗あり（Euclid算術32定理）。今回共有 `Proofs/Cpp/Lib/RatioCost.lean` を追加してProofs.lean/supportへ登録。各GCD引数≤2^bitsならgcdCost≤2+2*bitsを証明し、有限個のGCD費用の和が(overhead+2*calls)*(bits+1)以下になる一般補題も証明した。leaf build1.4秒成功。定数の費用インスタンスやSTLの未規定上界は使わない。
- Euclid候補の実演算に5個のbit上界定理を接続（算術32→37定理）。normalize≤6*(bits+1)、乗算≤11*(bits+1)、加減≤12*(bits+1)、除算≤17*(bits+1)。結果の純粋モデルとの一致と停止も同じ仕様に保持。bitsはGCDが読む入力・中間値の共通絶対値上界を表す。特に加減では共通分母l/分子z、除算ではz/wも含める。元入力だけのbit数へ多項式中間値評価を代入する証明はまだないため、入力のみの大きさによるオーダー完了とはしない。
- 検証: shared RatioCost build成功、5上界を含むfresh全API生成連結のLean検査成功（12.958秒）。今回C++本文/翻訳器は変更なし。追加領域上界、全型対応と公開用spec/catalog・両kernel監査、公開切替、全件gate、push後CI20分は未完了。公開Ratioは旧3フィールド、pushなし。

### 2026-11-15 Ratioの入力のみのbit上界

- 前回は進捗あり（中間値を含む共通bit上界）。RatioCostにLCM≤B²、除算/約分の積≤B²、共通分母の拡大項≤B³、加減の正規化前分子≤2B³を追加。Int.natAbs_ediv_le_natAbsを使うため、数学的な商の符号に依存せず成立する。2*(2^bits)^3=2^(3*bits+1)、(2^bits)^2≤2^(3*bits+1)も証明（RatioCost計9定理）。shared leaf build1.5秒成功。
- これにより、Euclid生成モデルの加減・除算の仕事量を元入力のbit上界だけへ換算。加減≤16*(bits+1)、除算≤23*(bits+1)。構築≤7*(bits+1)、単項負号≤8*(bits+1)、比較≤6*(bits+1)も追加。前回のnormalize/乗算の元入力上界と合わせ、数学Intモデルの主要演算はO(bits+1)を示した。while燃料/入力と途中値のC++範囲前提は残る（計算量関数に中間値の大きさは含めない）。wrapperは前回証明した追加1/2tickのrun対応で接続できる。
- fresh全API生成にhelper/stream/算術43定理を連結したLean検査成功。新しい数学補題を小さく分割して使い、上限の増加は行わない。今回C++/翻訳器の変更なし。inventory137とdiff --check成功。
- 未了: 追加領域オーダーと全型対応、最終仕様catalog/両kernel監査、全API公開切替・候補整理・全件gate、原本単位pushとCI20分測定。他の旧方式部品と取り下げ4部品も引き続き対象。公開Ratioは旧3フィールド、pushなし。

### 2026-11-15 Ratioの追加整数型の算術検査

- 前回は進捗あり（入力のみのbit上界）。全APIヘッダの差分driverが全stream具体化も要求していたため、明示的な呼出し選択 `Harness(..., calls={...})` を追加。未指定の既存動作は全件のまま。未知名/非公開staticの指定は拒否する。全クラスの翻訳は省略せず、driverが具体化する入口だけを選ぶ。
- `tests/test_ratio_integral_models.py` をsupport登録。signed char/char/short/int/long/long long/unsigned/unsigned long longの8型について、全12形の四則二項/左右scalar、複合代入の返値とreceiver更新、等値・比較をFraction期待値とnative ASan/UBSan/Leanで検査。正の小入力で全中間値を型範囲内に保ち、unsignedの折返し結果を数学的有理数の結果として扱わない。
- 選択検査の成功を型一般の証明や未対応stream契約の代用にしない。unsigned short/unsigned charは現翻訳器未対応、文字型とunsignedのstreamも別の契約が必要。公開Ratioは旧3フィールド、pushなし。領域評価/全型対応/最終監査/全API再公開/CI20分と他の旧方式・取り下げ部品の目標は継続。
- 検証結果: 追加整数型の2テスト56.916秒成功。既存の全stream入口を選択なしで使う汎用harness回帰1テスト29.770秒成功（short/int/long long）。py_compile/diff --checkとinventory137成功。今回数学モデル/証明ソースの変更はなく、全件gate/独立kernel監査は未実施。

### 2026-11-15 Ratioの全二項演算の値・入力bit上界

- 前回は進捗あり（8整数型の算術差分）。今回は既存のrun_of_triple/triple_of_runとwrapper run対応を使い、全12形（四則×Ratio同士/右scalar/左scalar）に、有理数値の一致・停止・元入力bit数による仕事量上界を同じ仕様へ接続。Euclid算術43→55定理。
- 上界は加減18*(bits+1)、乗算13*(bits+1)、除算25*(bits+1)で、複合代入の入力bit上界と追加1/2tickから導いた。scalarはRat.divInt a 1として埋め込み、左右の順序を保持。正しい有理数操作の非ゼロ分母/除数前提とwhile燃料の範囲を明示し、成功や費用を仮定にしていない。C++の入力/途中値が型範囲内という部品前提は引き続き必要。
- 検証: fresh Euclid全API生成にhelper4・stream2・算術55定理を連結したLean検査が14.234秒で成功。今回C++/翻訳器/ハーネス変更なし。inventory137、diff --check成功。
- 未了: 追加領域のモデル評価・型一般の対応、公開用モデル/証明/catalogの登録・両kernel監査、std版候補/一時helper整理と全API公開切替、全件gate、原本単位pushとCI20分測定。他の旧方式・取り下げ部品も目標のまま。公開Ratioは旧3フィールド、push未実施。

### 2026-11-15 ユークリッド法の論理データ領域

- 前回は進捗あり（全12形の値・入力bit上界）。現Mはwork counterだけで領域counterがないため、領域の成功を宣言せず、まず純粋モデルのpayloadを評価。`Proofs/Cpp/Lib/RatioSpace.lean`（8定理）を共有登録。Euclidのstep/stateAt、現在のa,bと一時剰余の3値frame、payloadBitsを定義した。履歴は保持しないモデルであり、Lean評価スタック/C++ヒープ/寿命監査ではない。
- 各入力≤2^bitsから、全反復でstateの両値も≤2^bitsを証明。任意kのframeは3payload、payloadBits≤3*(bits+1)。整数非負状態のemod更新とNat stepの一致、C++のtmodから同じstepへの一致も証明した。bitsは数値のlog2(value+1)合計で、0のpayloadは0bitとする。
- `ratio_euclid_contract.lean` に生成private numeric_gcd_nonnegativeそのものがbody反復と等しい定理（rfl）と、非零bodyのrun/純粋step/frame bit上界を接続する定理を追加（Euclid算術55→57定理）。sourceのstate遷移と無関係な定数だけをspaceと定義したものではない。
- 検証: shared module build成功（葉1.2秒）、fresh全API生成との57算術＋helper/stream契約Lean検査14.390秒成功、inventory137とdiff --check成功。今回C++/翻訳器の変更なし。
- 未了: このループpayloadに呼出し側の固定個数の値を合成するRatio全体の論理領域上界、全型対応、最終公開モデル/証明/catalogと両kernel監査、全API公開切替・全件gate・原本単位push・CI20分測定。他の旧方式/取り下げ部品の目標も継続。公開Ratioは旧3フィールド、pushなし。

### 2026-11-15 呼出し側payloadの合成とLCM

- 前回は進捗あり（Euclidの3値frameと生成ループ対応）。RatioSpaceへpayloadBits_append/context_bits/with_contextを追加。任意の固定contextを保ったままEuclidを任意回反復しても、値の数はcontext.length+3、ビット量は(context.length+3)*(bits+1)以下になる。
- LCMの純粋モデルはEuclid中にa,bの2値を保持するcontext、最後の拡大段階に[a,b,gcd,a/gcd,a/gcd*b]の5値を保持するモデルとした。a>0かつ両入力≤2^bitsなら、両段階のpayload peak≤10*(bits+1)を証明。これは論理的な値の保持モデルで、C++ヒープやLean評価スタックを計測したものではない。共通RatioSpaceは8→14定理。
- fresh Euclid版で正のLCM入力について、numeric_lcmがa,bを保持してnumeric_gcd_nonnegativeを呼び、最後にa/g*bを返す計算形と一致することを証明。5値ループcontextの上界へ接続する証明も追加（算術57→59定理）。Ratio全クラスの領域完了とはしていない。
- shared module leaf build1.6秒成功。今回C++/翻訳器変更なし。未了: 上位Ratioの固定個数の値との合成・型一般対応・公開用証明/model/catalog登録と両kernel監査・候補整理/全API公開切替・全件gate・原本単位pushとCI20分。公開Ratioは旧3フィールド、pushなし。他の旧方式/取り下げ部品の目標も維持。
- 最終検証: fresh全API生成との算術59定理＋helper/stream契約検査成功。inventory137・diff --check成功。全件gate/独立kernel監査は未実施。

### 2026-11-15 正規化の符号付きpayload

- 前回は進捗あり（固定context合成/LCM）。RatioSpaceにsignedPayloadBits（各Intの符号1bit+natAbsのpayload）とsigned_context_bitsを追加。正規化の保持fields/符号付きGCD引数をnormalizeContext=[n,d,n,d]とし、GCD後は[n,d,g,n/g,d/g]、ゼロ分子では[0,1]を保持する純粋モデルとした。
- 入力natAbs≤2^bitsから、GCD中のcontext+3値frame≤11*(bits+1)、終了後≤10*(bits+1)、両段階のmax≤11*(bits+1)を証明。ゼロ・負数もspaceモデルで扱い、gcd/商の絶対値が元入力より増えないことを使う。RatioSpaceは14→18定理。C++実メモリ量/寿命を再導入したものではない。
- fresh Euclid版で非ゼロ分子のnormalizeの計算形（条件付き符号変更→numeric_gcd→両field除算）との一致を証明し、payload上界の定理も追加（Euclid契約59→61）。全クラスの呼出し/stream外部状態を含む領域完了とはしていない。
- 検証: shared module build1.7秒成功。fresh全API生成との61契約＋helper/stream検査14.004秒成功、inventory137・diff --check成功。今回C++/翻訳器変更なし。
- 未了: 上位四則/各wrapperの固定保持値との合成、型一般対応、公開モデル/証明/catalog登録と両kernel監査、候補整理/全API公開切替・全件gate、原本単位pushとCI20分測定。他の旧方式・取り下げ部品も目標のまま。公開Ratioは旧3フィールド、pushなし。

### 2026-11-15 四則とラッパーの論理領域

- 前回は進捗あり（符号付きnormalize payload）。`RatioArithmeticSpace.lean` を追加してProofs.lean/support登録。四則の全名前付き値を8値の固定contextとして同時に保持する保守的なenvelopeを定義し、LCM/GCD/normalizeの各callee frameのmaxを加えた。実際の寿命やC++ヒープを記号実行するモデルではない。
- RatioCostにgcd_sizeを追加（計10定理）。既存のB²/2B³上界から全保持値≤2^(3*bits+1)を示し、四則のpayload peak≤81*(bits+1)を証明。ラッパー側の元の4フィールドを合成する一般補題と加減/乗除wrapperの≤89*(bits+1)も証明。ArithmeticSpaceは8定理、leaf build1.7秒成功。
- fresh全APIで加減・乗除の計算形（LCMまたは2GCD→必要ならnormalize→返値/更新receiver）との一致をrflで証明し、各payload上界も接続。Euclid契約61→69定理。fresh検査14.144秒成功。ラッパーのsource run対応は既存12形の定理にあり、今回のwrapper領域は純粋モデルの保持値合成として証明した。
- docs/ratio.mdを履歴の追記形式から、現在の公開旧API/全API候補/前提/証明・検査範囲/残件の仕様へ整理。未完の型一般対応や最終監査を隠さず記載。
- 検証: 共通moduleビルド、fresh69契約＋helper/stream、inventory137、diff --check成功。今回C++/翻訳器の変更なし。未了: 全型と領域の全API対応、公開用model/proof/catalog・両kernel監査、候補整理/公開切替、全件gate、原本単位pushとCI20分。他の旧方式/取り下げ部品も目標のまま。公開Ratioは旧3フィールド、pushなし。

### 2026-11-15 全API Ratio候補の公理・両kernel監査

- 前回は進捗あり（四則/wrapperの論理領域）。今回 `tools/audit_ratio_candidate.py` を追加。公開中の非template cp.Ratioと衝突しないよう、全API候補を再生成し、helper4/stream2/算術69のソースを独立module `Proofs.RatioCandidateAudit` に合成する。共通Proofsソースは再帰的にscreenしてLakeでbuild、候補もscreenして再compileする。
- source/public catalogの全件gateの代わりではない開発用監査。既存InspectEnvironment/audit_dependencies/audit_axiom_definitions/audit_mathlib_coverage/leanchecker/lean4export/nanodaを再利用。入力header・証明・common module・policy・manifest/toolchainのSHA256を記録し、終了時に不変を確認する。Proofs namespaceのmodule探索にはscratchのCpp symlink viewを明示し、想定外のviewは拒否する。
- 実行結果: 公理依存/source監査5430宣言成功、`leanchecker --fresh Proofs.RatioCandidateAudit`成功、nanoda「Checked 5637 declarations with no errors」。environment上の候補430 theoremにはコンパイラ生成補助も含まれる（手書き契約数とは異なる）。project輸出照合900宣言で、全件監査と同じdirect-export probeによりstateAt/loopFuel/uniqueListの `_unsafe_rec` 3個は輸出器自身が扱わない補助宣言と確認し記録。他の輸出可能rootの欠落は拒否する。
- ローカル証跡: `.cache/wip/ratio_candidate_audit/result.json`（全入力hash・宣言名・export hash・省略された内部補助・独立kernel結果）、同directoryのenvironment/proofs.ndjson、`.cache/wip/ratio_restore/audit.log`。最終resultと現在の全入力hash一致を再確認、inventory137、py_compile/diff --check成功。
- 次: 型一般/領域の全API対応を仕上げ、公開用model/proof/catalogへ登録・候補整理/公開切替し、全件gateと最終spec監査/両kernelを実施。その後に原本単位pushとCI20分測定。今回の候補監査成功を全部品の再公開や公開catalog監査の成功とはしない。公開Ratioは旧3フィールド、pushなし。他の旧方式/取り下げ部品も目標のまま。

### 2026-11-15 符号なしGCD・正規化の型対応

- 前回は進捗あり（候補の両kernel監査）。`Proofs/Cpp/Lib/UnsignedMagnitude.lean` を共有登録。自然数への解釈・ゼロiff・剰余・fuel範囲・0未満でないことのインターフェースを定義し、UInt8/16/32/64の具体instanceを証明。さらにUnsignedDivisionで単位元と除算の自然数対応を同じ4幅で証明した。法則はclassの明示的な前提で、具体instanceに未証明公理は置いていない。
- `tests/lean/ratio_unsigned_contract.lean`（11定理）をfresh全API候補へ追加。generic lawful unsigned型のEuclid本体/符号wrapperの値と停止・gcdCost上界、4幅のGCD具体化、正規化の自然数pair結果、数学Intモデルとの一致、分母非零ならRat canonical fieldsとの一致、2引数構築、入力bit数による正規化の仕事量≤6*(bits+1)を証明した。正規化自身には余分な非overflow前提を置かず、除算/剰余が値を拡大しない性質で扱う。
- RatioMathへnormalize_nat_pairを追加（数学層35定理）し、NatのGCD/商を使う結果から既存Intの正規化モデルへ接続。符号なし四則・比較・入出力全体の型対応完了とはしない。UInt8/16のLean instance証明とC++のunsigned char/shortの直接binding対応は別であり、後者は未完了。
- `tests/test_ratio_integral_models.py` にunsigned32/64の最大値近傍8組ずつの正規化を追加。Fraction期待値とC++ ASan/UBSan/Leanの一致。既存8型の算術を含む全3テスト65.317秒成功。helperを共通化し、既存ケースの期待値や選択範囲は維持した。
- 候補監査toolは新module/契約のscreen・build・入力hash・輸出へ拡張。最終監査結果: 公理依存5685宣言成功、leanchecker --fresh成功、nanoda「Checked 5888 declarations with no errors」。候補481 theoremには生成補助を含む。既存と同じ3内部補助のdirect-export probe確認以外の省略なし。result.jsonと現在の全入力hash一致を再確認した。inventory137、py_compile/diff --check成功。
- 次はLCMと四則の型対応（乗算/減算の範囲・小幅整数の昇格の扱いを含む）、領域の全API対応、公開用model/proof/catalog登録・候補整理/公開切替・全件gate・最終公開監査。その後に原本単位pushとCI20分測定。他の旧方式/取り下げ部品の目標も継続。公開Ratioは旧3フィールド、pushなし。

### 2026-11-15 符号なしLCMと乗算の表現範囲

- 前回は進捗あり（unsigned GCD/normalize/構築）。UnsignedMagnitudeへUnsignedProductを追加。capacity・各値の範囲・積がcapacity未満なら自然数の積に一致する法則を定義し、UInt8/16/32/64の具体instanceをUInt.toNat_mulとmod_eq_of_ltから証明した。未証明公理や無条件の積の非overflow仮定は置かない。
- RatioMathへlcm_nat_formulaを追加（数学層36定理）。`ratio_unsigned_lcm` はNat.lcm(mag a,mag b)<capacityという標準LCMと同じ表現可能性の前提から、生成helperが正しい自然数LCMを返して停止し、仕事量≤t+3+gcdCostを証明する。ゼロ分岐は別扱いし、非零では既存generic Euclidのrun結果を合成している。
- unsigned契約は11→18定理。LCMの入力bit数上界≤5*(bits+1)、Int.lcmとの一致、4幅の具体化を追加。四則全体や小幅unsignedの直接C++bindingへの対応完了とはしていない。
- `test_unsigned_lcm_boundary_arithmetic` を追加。unsigned32/64それぞれ3組で、分母の積はoverflowするがLCMと結果分子は表現可能な加算を公開APIから検査。Fraction期待値、C++ ASan/UBSan、Leanが一致（新規target test1件12.600秒成功）。既存ケースの本体/範囲は変更していない。今回C++ header/翻訳器の変更なし。
- 候補監査の最終結果: source/公理依存5733宣言、leanchecker --fresh成功、nanoda「Checked 5936 declarations with no errors」。候補491 theoremは生成補助を含む。既存3内部補助の直接輸出probe以外に省略なし。result.jsonと現在の全入力hash一致を再確認。inventory137、py_compile/diff --check成功。
- 次は四則の型対応（加減の範囲・整数昇格を含む）、領域の全API接続、公開model/proof/catalog登録・候補整理/公開切替・全件gate・最終公開監査。その後に原本単位pushとCI20分測定。他の旧方式/取り下げ部品の目標も維持。公開Ratioは旧3フィールド、pushなし。

### 2026-11-15 符号なし乗算の状態・値の対応

- 前回は進捗あり（unsigned LCM）。ratio_unsigned_contractへgeneric unsigned乗算の2定理を追加（18→20）。交差約分後の分子・分母の積がcapacity未満という条件から、生成mul_assignの返値/更新receiver一致、両フィールドの自然数式、停止、仕事量≤t+7+gcdCost(n,e)+gcdCost(m,d)を示す。新しい費用仮定は置かず、2回の既存GCDのrunを合成した。
- RatioMathへmul_nat_pairを追加（数学層37定理）し、非ゼロ分母の条件の下でunsigned結果をIntの純粋乗算モデル、有理数の積へ接続した。積が表現範囲に収まらない場合の数学的な積の正しさは主張せず、別の入力へ結果をすり替えていない。Cpp本文/翻訳器は今回変更なし。
- test_unsigned_cross_cancel_boundary追加。unsigned32/64の各4組で、約分前の積はoverflowするが約分後は収まる分数を公開乗算APIで検査。Fraction、C++ ASan/UBSan、Leanが一致（新規target1テスト12.331秒成功）。既存ケースの内容は維持した。
- 最終候補監査: source/公理依存5746宣言、leanchecker --fresh成功、nanoda「Checked 5949 declarations with no errors」。候補496 theoremには生成補助を含む。既存3内部補助のdirect-export probe以外に省略なし。result.jsonと現在の全入力hash一致を再確認。inventory137、py_compile/diff --check成功。
- 未了: 加減・除算・比較などの型対応（小幅整数の昇格を含む）、全APIの領域/型接続、公開model/proof/catalog登録・候補整理/公開切替・全件gate・最終公開監査、原本単位pushとCI20分。他の旧方式/取り下げ部品も目標のまま。公開Ratioは旧3フィールド、pushなし。

### 2026-11-15 符号なし除算の型対応

- 前回は進捗あり（unsigned乗算）。ratio_unsigned_contractへ除算の2定理を追加（20→22）。除数の分子非零と交差約分後の分子/分母の積がcapacity未満という条件から、2GCD→一時値計算→normalizeをrunとして合成。返値と更新receiverが一致し、フィールドが既存Intの純粋divモデルと一致すること、停止とt+11+3個のgcdCost上界を証明した。新しいコスト仮定はない。
- RatioMathへdiv_nat_pairを追加（数学層38定理）。有効な分母と非零除数では、結果の有理数値が商に一致することも接続した。rawデータのLeanモデル仕様と、C++/有理数操作の有効入力の前提は区別する。Cpp本文/翻訳器は今回変更なし。
- test_unsigned_division_cross_cancel_and_alias追加。unsigned32/64の各4組で約分前の積が大きい除算を検査し、自己参照の複合除算でも返値・receiverの双方が1になることを確認。Fraction/C++ ASan/UBSan/Leanが一致（新規target1テスト13.020秒成功）。既存ケースの内容は維持。
- 最終候補監査: source/公理依存5752宣言、leanchecker --fresh成功、nanoda「Checked 5955 declarations with no errors」。候補500 theoremは生成補助込み。既存3内部補助のdirect-export probe以外の省略なし。result.jsonと現在の全入力hash一致を再確認。inventory137、py_compile/diff --check成功。
- 次は加減・比較などの型対応（小幅整数の昇格を含む）、全APIの型/領域接続、公開model/proof/catalog登録・候補整理/公開切替・全件gate・最終公開監査、原本単位pushとCI20分測定。他の旧方式/取り下げ部品の目標も継続。公開Ratioは旧3フィールド、pushなし。

### 2026-11-15 符号なし加減算の型対応

- UnsignedMagnitudeへUnsignedAddSubを追加。加算の和がcapacity未満、減算の右辺が左辺以下という条件で自然数演算と一致する法則をUInt8/16/32/64に対して証明した。具体型のcapacityはrewrite前に指数まで明示し、定義展開への依存を避けた。
- RatioMathへadd_nat_pair/sub_nat_pairを追加（数学層40定理）。unsigned契約は22→26定理。LCM・スケール後の積・加算結果の表現可能性、減算の非underflowを前提に、生成add_assign/sub_assignの返値と更新receiver、Intモデルのフィールド、有理数値、停止、仕事量≤t+8+gcdCost(d,e)+gcdCost(z,l)を証明した。既存LCM/normalizeのrunを合成し、新しいコスト仮定は追加していない。
- fresh候補proofテスト1件14.336秒成功。test_unsigned_add_subtract_boundariesを追加し、unsigned32/64の各6組（最大値ちょうどの和、ゼロになる差、大きな共通分母）と自己参照の複合減算について、Fraction/C++ ASan/UBSan/Leanで返値・receiverを検査。新規target1件13.273秒成功。Cpp本文/翻訳器の変更は今回なし。
- 最終候補監査: source/公理依存5825宣言、leanchecker --fresh成功、nanoda「Checked 6028 declarations with no errors」。候補510 theoremは生成補助込み。既存3内部補助のdirect-export probe以外に省略なし。result.jsonと現在の全入力hash一致を再確認。ログは.cache/wip/ratio_restore/unsigned_add_sub_audit.log。inventory137、py_compile/diff --check成功。
- 比較などの型対応、小幅整数の昇格、全APIの型/領域接続、公開model/proof/catalog登録・候補整理/公開切替・全件gate・最終公開監査、原本単位pushとCI20分測定が残る。他の旧方式/取り下げ部品の移行も継続対象。公開Ratioは旧3フィールド、pushなし。

### 2026-11-15 符号なし比較の型対応

- 前回は進捗あり（符号なし加減算と独立監査）。UnsignedOrderで型のLTとmagnitude上の自然数LTの一致を述べ、UInt8/16/32/64の具体instanceを証明した。RatioMathへcompare_nat_ltを追加（数学層41定理）。
- unsigned契約26→29定理。分母のGCDで除した後の2積がcapacity未満なら、生成op_cmpのOrderingが自然数の比較に一致する。非ゼロ分母ではRat値の順序に一致し、停止・仕事量≤t+4+gcdCost(d,e)、入力分母≤2^bitsなら≤t+6*(bits+1)を証明した。
- test_unsigned_comparison_after_denominator_cancellationを追加。unsigned32/64の各5組で、GCDによる分母約分前だけ積が大きくなる比較、大小の両方向、同値、ゼロ、自己比較をFraction/C++ ASan/UBSan/Leanで検査。target1件13.564秒成功。fresh候補proofテスト1件15.148秒成功（bit上界追加前）。その後のbit上界を含む候補全体は監査ツールでfreshコンパイル成功。Cpp本文/翻訳器の変更は今回なし。
- 最終候補監査: source/公理依存5853宣言、候補517 theorem（生成補助込み）、leanchecker --fresh成功、nanoda「Checked 6056 declarations with no errors」。既存3内部補助のdirect-export probe以外に省略なし。result.jsonの全入力hashを現在のファイルと照合済み。ログは.cache/wip/ratio_restore/unsigned_compare_audit.log。inventory137、py_compile、git diff --checkも成功。
- 小幅整数の昇格、単項/増減や入出力を含む全APIの型/領域接続、公開model/proof/catalog登録・候補整理/公開切替・全件gate・最終公開監査、原本単位pushとCI20分測定が残る。他の旧方式/取り下げ部品の移行も継続。公開Ratioは旧3フィールド、pushなし。

### 2026-11-15 前置・後置増減の値の対応

- 前回は進捗あり（符号なし比較と独立監査）。符号なし契約に増減の値の補題2本と前置/後置のsource仕様4本を追加（29→35定理）。和がcapacity未満、差が非負、分母非零という前提から有理数値が±1変化し、前置は新値、後置は旧値を返す。更新receiverも同時に示し、仕事量は前置t+1・後置t+2と厳密に一致する。
- Int契約にも前置/後置の値と更新状態を扱う4仕様を追加（69→73定理）。新しい算術仮定は置かず、既存のgeneric source runとRatioMathの増減値の定理を合成した。C++本文・翻訳器・共通数値法則は今回は変更なし。
- fresh候補proofテスト1件14.603秒成功。test_integral_prefix_postfix_boundariesを追加。8整数型で最大値付近・分数・ゼロになる差、さらに符号付き型では負数・ゼロからの減算を前置/後置の両方で検査。返値と更新receiverをそれぞれFraction/C++ ASan/UBSan/Leanで照合し、target1件45.630秒成功。charの負数は処理系の符号に依存するためケースに含めない。
- 最終候補監査: source/公理依存5865宣言、候補529 theorem（生成補助込み）、leanchecker --fresh成功、nanoda「Checked 6068 declarations with no errors」。既存3内部補助のdirect-export probe以外に省略なし。result.jsonの全入力hashを現在のファイルと照合済み。ログは.cache/wip/ratio_restore/increment_decrement_audit.log。inventory137、py_compile、git diff --checkも成功。
- 小幅整数の昇格、単項演算/入出力など残るAPIの型対応、全APIの領域接続、公開model/proof/catalog登録・候補整理/公開切替・全件gate・最終公開監査、原本単位pushとCI20分測定が残る。他の旧方式/取り下げ部品の移行も継続。公開Ratioは旧3フィールド、pushなし。

### 2026-11-15 単項演算とスカラー操作の論理領域

- 前回は進捗あり（増減の値と独立監査）。RatioArithmeticSpaceに7定理を追加（8→15）。コピー・等値の整数payload≤8*(bits+1)、前置/後置の保守的なsnapshot込み≤24*(bits+1)、構築と単項負号≤19*(bits+1)、比較≤39*(bits+1)を証明した。比較はoriginal4フィールド・GCD wrapperの2引数・GCD結果・2積をcontextに含め、反復の3payloadを加算する。実行履歴/heap/lifetimeの証明ではない。
- Int契約73→83定理。単項正号の値・正規化を経由する単項負号の有理数値と入力bit仕事量を接続。比較と単項負号のsource式、およびコピー/等値/増減/構築/負号/比較の領域モデルの仕様を追加。領域上界はInt層で、unsignedなど各具体型への全接続が済んだとはしない。
- unsigned契約35→41定理。単項正号の値と1tick、数学的負号が表現可能なゼロの正規形0/1と3tick、4幅の具体zero-negation仕様を追加。一般のNeg Tのゼロ法則を無条件に仮定せず、4幅ではUIntの具体定理から導いた。
- test_integral_unary_boundaries追加。8整数型の単項正号と、符号付き5型/符号なしゼロの負号で、Fraction期待値・C++ ASan/UBSan・Leanの値およびreceiver不変を照合（target1件43.290秒成功）。charの非零負号は処理系の符号に依存するため含めない。fresh proof target1件13.888秒成功後、構築/等値の領域2仕様を追加し、監査ツールで全候補fresh compile成功。C++本文・翻訳器は今回変更なし。
- 最終候補監査: source/公理依存5948宣言、候補545 theorem（生成補助込み）、leanchecker --fresh成功、nanoda「Checked 6153 declarations with no errors」。既存3内部補助のdirect-export probe以外に省略なし。result.jsonの全入力hashを現在のファイルと照合済み。ログは.cache/wip/ratio_restore/unary_scalar_space_audit.log。inventory137、py_compile、git diff --checkも成功。
- 残件は小幅整数の昇格・文字/符号なしstream等の具体型対応、全APIの領域接続、公開model/proof/catalog登録・候補整理/公開切替・全件gate・最終公開監査、原本単位pushとCI20分測定。他の旧方式/取り下げ部品の移行も継続。公開Ratioは旧3フィールド、pushなし。

### 2026-11-15 入出力の状態・仕事量・論理領域の合成

- 前回は進捗あり（単項演算/スカラー領域と独立監査）。stream契約2→10定理。抽出2read、整数形出力1write、分数形出力3writeの正常終了run式を証明し、それぞれの結果・最終stream状態・返すstreamの一致を示した。抽出は原本どおり生のn,dで、normalizeを追加しない。
- 各stream操作のrun/仕事量の契約を仮定して、Ratio側の1tickと呼出し先の仕事量の合計を上界にするHoare仕様を3本追加。入出力の定数時間やstream内部の無条件正常終了は仮定していない。EOF/failbitの処理はread/writeの契約へ保持する。
- Int層の固定保持値とstream操作ピークの最大を合成する領域2仕様も追加。≤8*(bits+1)+maxCalleePeakで、stream内部bufferの領域はcallee側の契約に含める。文字型/unsignedの具体stream解釈、全型の領域接続完了とはしない。
- test_ratio_stream_model.pyの7テスト全件44.582秒成功。既存の単独include/default、別headerのoperator共存、異なる具象型の拒否、3型のstream差分、EOF/fail/非正規化ケースを維持。新仕様で領域共通補題を使うためfresh proofのimportにRatioArithmeticSpaceを追加。C++本文/翻訳器の変更なし。fresh Euclid proof targetも仕事量仕様まで成功し、領域2仕様はstd候補の全件テストでcompileを確認した。
- 最終候補監査: source/公理依存5960宣言、候補556 theorem（生成補助込み）、leanchecker --fresh成功、nanoda「Checked 6165 declarations with no errors」。既存3内部補助のdirect-export probe以外に省略なし。result.jsonの全入力hashを現在のファイルと照合済み。ログは.cache/wip/ratio_restore/stream_work_audit.log。inventory137、py_compile、git diff --checkも成功。
- 残件は小幅整数の昇格・文字/符号なしstream等の具体型対応、全APIの領域接続、公開model/proof/catalog登録・候補整理/公開切替・全件gate・最終公開監査、原本単位pushとCI20分測定。他の旧方式/取り下げ部品の移行も継続。公開Ratioは旧3フィールド、pushなし。

### 2026-11-15 符号なし数値streamの具体差分モデル

- 前回は進捗あり（入出力の一般的な状態・仕事量・領域仕様と独立監査）。diff_harnessの既定10進streamへUInt32/UInt64のread/writeを追加。符号なしでは絶対値≤型の最大値の負数を幅付きに変換し、絶対値が超えると最大値とfailbitにする。先行fail/EOFで旧値を保持し、出力は符号なし10進表現を用いる。ローカルlibstdc++の_M_extract_intと、実際のC++呼出しで動作を確認した。
- signed16/32/64の既存実現を専用template文字列に分け、共通のtoken/stream型部分を共有した。幅とsignednessで具象モデルを選び、異なる幅/符号の混在や文字型を拒否する。型の制約をC++ヘッダへ追加したのではなく、未対応の差分driverが誤った契約で動くことを防ぐ検査である。算術のみのcalls選択も維持した。
- test_unsigned_numeric_stream_boundaries追加。Euclid候補のunsigned32/64各15ケースで、最大値前後、負の最大値前後、-1、分母側overflow、EOF/fail保持、非正規化2/4とcanonical1/2のfield不等/比較等をASan/UBSan C++・Lean・独立の期待値と照合。target1件13.343秒成功。その後Boolのoverflow判定を明示し、既存7+新規2=9テストを全件59.386秒で成功確認。mixed model拒否の新規テストも含む。inventory137、py_compile、git diff --check成功。
- C++本文・翻訳器・Lean証明は今回は変更なし。前回の候補監査（leanchecker --fresh、nanoda6165宣言）の入力hashが現在も一致することを確認済み。具体streamの実現は差分テストの対象であり、標準I/O実装の形式証明や全書式のparser検証とは扱わない。
- 残件は文字型stream・小幅整数の昇格などの具体型対応、全APIの領域接続、公開model/proof/catalog登録・候補整理/公開切替・全件gate・最終公開監査、原本単位pushとCI20分測定。他の旧方式/取り下げ部品の移行も継続。公開Ratioは旧3フィールド、pushなし。

### 2026-11-15 char/signed char streamの具体差分モデル

- 前回は進捗あり（符号なし数値stream）。diff_harnessへ文字用read/writeを追加し、char/signed charをIntの数値I/Oへ置換せず文字モデルへ具体化した。既存プロトコルのcanonical token表記を空白で結んだASCII列を用い、空白を飛ばして1文字を抽出する。文字xは数値modelでは不正tokenだが文字modelでは通常の文字になる。
- 文字読取り成功直後に末尾でもEOFを立てず、次の抽出で空列を検出したときEOF/failを立てる。先行fail/EOFでは旧field値を保持。挿入は下位8bitのbyteであり、整数の10進表記ではない。文字/数値は同じInt carrierでもstream契約が異なるため、driverでモデル種別を保持して混在を拒否する。
- test_character_stream_extraction_and_insertion追加。2型×12入力ケースで2tokenの2/4と1tokenの24、末尾/余剰文字、-1の2文字抽出、x、空入力、EOF・fail、raw50/52とcanonical25/26の比較を、独立期待値/ASan/UBSan C++/Leanで照合。出力のみのNUL・1・47・127、signed charの-1→255も検査。target1件13.699秒成功。全streamテスト10件76.795秒成功。bool/128bit等の未対応numeric拒否と、charを含む混在拒否も維持した。
- C++本文・翻訳器・Lean証明は今回変更なし。既存の候補監査（leanchecker --fresh、nanoda6165宣言）の入力hashが現在も一致することを確認済み。inventory137、py_compile、git diff --check成功。今回の文字入力はASCIIプロトコルに限り、128以上の入力byteをsigned/unsignedへ解釈する全parserの証明とはしない。
- 残件は小幅整数の昇格・unsigned char/short等の具体型対応、文字入力の全バイト等、全APIの領域接続、公開model/proof/catalog登録・候補整理/公開切替・全件gate・最終公開監査、原本単位pushとCI20分測定。他の旧方式/取り下げ部品の移行も継続。公開Ratioは旧3フィールド、pushなし。

### 2026-11-15 文字streamのraw byte入力と符号の検査

- 前回は進捗あり（ASCIIのchar/signed char stream）。文字用driverに `bytes <count> <0..255>...` を追加。numeric driverでは有効化せず、C++/Leanの両側でbyteの範囲とcanonical表記を検査する。C++側は8bit byteと対象文字型がsignedであることをstatic_assertし、対応しない処理系で誤った契約を黙って使わない。公開C++ヘッダのAPIにこの制約を追加したものではない。
- 文字readの空白処理をCロケールの6種類（9/10/11/12/13/32）に拡張し、128以上の入力byteを負のInt値へ解釈する。EOF/failの扱いとbyte出力を保持する。
- test_character_stream_all_input_bytes追加。2型で全256byteを先頭に置くケースと、空入力・空白のみ・NUL・負の分母・末尾/残余文字の8ケースを期待値/C++ ASan/UBSan/Leanで比較。単独target1件14.030秒成功。canonical byteのC++側検査を揃えた後、全stream11テスト93.422秒成功。
- その後、byteの再出力だけでは符号誤りが観測できないため、最初の256ケースへゼロとの大小比較を追加。負値/ゼロ/正値のOrderingをC++/Leanと期待値で検証し、target1件13.913秒成功。この追加後の全件再実行は行わず、変更対象の新規targetを検証した。
- 入力/途中値の型範囲という部品の前提を維持し、絶対値は実装で計算する場合に含めるとdocs/ratio.mdを明確化。streamから得た-128に対して、分子の絶対値を使わない比較まで不必要に除外しない。これは原本C++の不具合修正ではないのでfixes.mdには追記しない。
- C++本文・翻訳器・Lean証明は今回変更なし。既存の候補監査（leanchecker --fresh、nanoda6165宣言）の全入力hashが現在も一致することを確認済み。inventory137、py_compile、git diff --check成功。全256byteを試す有限テストで、全byte列・全書式/ロケールのparserを証明したとはしない。標準操作の一般契約は既存のStreamRead/Writeで引き続きパラメータ化している。
- 次は小幅整数の昇格・unsigned char/shortのbindingを優先し、全APIの領域接続、公開model/proof/catalog登録・候補整理/公開切替・全件gate・最終公開監査へ進む。全書式/ロケールの具体parser実装自体を再公開の追加要件にしない。原本単位pushとCI20分測定、他の旧方式/取り下げ部品の移行も未了。公開Ratioは旧3フィールド、pushなし。

### 2026-11-15 小幅unsignedテンプレートbindingと整数昇格

- 前回は進捗あり（全byte入力と符号検査）。diff_harnessへunsigned char/unsigned short（unsigned short int含む）のtemplate instance bindingを追加。Cpp演算のintへの昇格を保存するためIntを用い、演算子ごとのUInt8/16折返しにはしない。入力と格納値を含む途中値の型範囲という既存の非折返し部品の前提を維持する。
- 宣言/キャストの一般翻訳は拡張していない。instance_typeは差分driverのtemplate置換だけに使い、lean_translate.parse_typeの具体unsigned char/short拒否は維持する。直接書かれた小幅unsignedの戻り値/引数などを誤ったキャスト意味論で受理しない拒否テストも追加した。
- test_narrow_unsigned_template_promotionsで2型の12二項/スカラーAPI・複合代入・Eq/比較をFraction/C++ ASan/UBSan/Leanと照合。さらに128/1と1/2（16bitでは32768/1と1/2）を比較し、途中のintの積256/65536をTへ折り返す誤りならOrderingが逆転するケースを検査。2つの新targetテスト13.737秒成功。
- unsigned charはInt carrierの文字read/write、unsigned shortはInt carrierの16bit符号なし数値read/writeへ具体化。符号付き/符号なしの文字を混在させず、C++static_assertでsignednessを照合する。unsigned shortはローカルnum_getが直接unsigned shortを抽出することも確認した。negative tokenの幅変換/overflow、全256byte入力、符号を見る比較、ASCIIとbyte出力の既存テストへ2型を追加。stream全11テスト108.809秒成功。
- 公開C++/候補C++・翻訳器・Lean証明は今回は変更なし。既存候補監査（leanchecker --fresh、nanoda6165宣言）の全入力hash一致を確認済み。inventory137、py_compile、git diff --check成功。候補全体の両kernel成功と、具体bindingの差分成功を区別して記録する。
- 次はRatioの公開用model/proof/catalog整理・登録に必要な全APIの領域/型の接続と残件を照合し、候補整理/公開切替・全件gate・最終公開監査へ進む。具体unsigned char/short宣言・キャストの一般翻訳は未対応だが、Tを使う今回の候補に現れない構文までRatio再公開の追加要件にしない。全137原本の目標、原本単位pushとCI20分測定は継続。公開Ratioは旧3フィールド、pushなし。

### 2026-11-15 Ratioの公開側へ全APIを統合

- 前回は進捗あり（小幅unsigned binding）。library/number/ratio.hppをEuclid候補と同じ原本全APIのRatio<T>へ置換。1クラス・既定型・全構築/演算/比較/入出力を維持し、旧固定型3フィールドAPIを撤去した。metadataをC++20/ClassTemplateDecl:Ratio/新hashへ更新。公開作業ツリーの変更であり、push/release更新はまだ行っていない。
- 公開Gen/Ratio.leanをC++から再生成し、4つのfresh契約（numeric/stream/Euclid/unsigned）をnamespace Proofs.Cpp.RatioでProofs/Cpp/Ratio.leanへ統合。既存共通RatioMath/Cost/Space/ArithmeticSpace/UnsignedMagnitudeをimportする。公開proof module単体build成功、全体Lake1553 jobs成功。移行用の候補/証明断片はまだ重複しており、整理が残る。
- tests/ratio.cppは10整数型で全12二項/スカラー形・複合代入・前後置増減・単項・比較/Eq・自己除算・返す参照の同一性・非正規化streamを検査する形へ更新。期待の有理数表記は独立のstd::gcd正規化で作る。tests/diff/ratio.pyも全API共通の非overflowケースへ変更し、metadataに10整数型を登録（longも含む）。
- check_public --mode cpp --component ratio成功（native sanitizer/template-first include）、bridgeも10型で成功（66.974秒）。公開モジュール/metadata/生成caseでの結果で、候補だけの検査ではない。inventory137とdiff --check成功。
- regenerate_statements.py成功。roots3824→4579、定義閉包7000→7998、削除175、既存の同名宣言の変更なし。追加rootはRatio540・既に作業ツリーで移行済みのTreeFullDp283・Gen16・rangeDown1・TreeDpAlg.CM1、旧RatioCall/TreeFullDpCallのroot86件を置換した。カタログは今回より前の未反映TreeFullDp移行も現在のregistryに従って取り込む。無関係な証明の弱化を--accept-changedで受け入れたものではない。
- 公開側の全体最終監査は初回にprime付きroot名を拒否して停止し、監査側を修正して再実行した。再実行は両kernelまで成功（後掲）。候補側6165宣言の証跡とは別の公開全体の結果である。
- 残件: 公開全体監査結果の確認、候補/証明断片の整理と必要な全API領域/型の再点検、全件gate、原本単位pushとそのCI20分測定。他の137原本の移行目標は維持。公開側headerは旧3フィールドではなく原本API復元版になった。次セッションで旧状態と取り違えない。

### 2026-11-15 公開全体監査で見つかったprime付きroot拒否を修正

- 公開全体監査の初回は、source/公理/固定仕様の照合を通過後、既存TreeFullDpの5補題（kid_facts', range'_filter_gt/lt, V_dp', i3_vc'）の名前をASCII root規則が拒否して終了した。証明や仕様を変えていない。実際に失敗した監査ログは.cache/wip/ratio_restore/public_full_audit.log。
- check_proof_security.pyにproject_export_namesを追加してprimeを許容。subprocessのargvをlean4exportのname-literal parserへ渡す経路で、shellへの文字列展開は行わない。不正な空白/区切りを含む公開名の拒否、全safe rootの輸出coverage、exporter自身が省く内部補助のdirect probeは維持。候補監査ツールも同じ選択関数を利用する。
- test_proof_security.pyでprime付き定義/定理をcompileし、lean4export後の宣言集合に両方残るintegration testと、不正名拒否を追加。security全21テスト19.598秒成功。公開支援全27テスト3.514秒成功。レッスンにも追記した。
- 修正後の全公開auditは正常終了（.cache/wip/ratio_restore/public_full_audit_prime.log、session90288は終了済み）。公理/固定仕様/定義閉包46245宣言の照合、110変更moduleを含むProofs prefixのkernel再生、7591 rootからの輸出coverage、nanoda「Checked 43915 declarations with no errors」が成功。190内部補助はexporter自身が省くことをdirect probeで確認した。public checks passed for 56 component(s): audit。
- 全56部品のcppモード成功（現在の入力fingerprintに対応するcacheを含む）。全56部品のbridgeモードも成功（.cache/wip/ratio_restore/public_all_cpp.log、public_all_bridge.log）。これを全件gate成功や冷えたCI20分の実測とはしない。
- 未整理の旧Ratio検証はProofs/RatioCall.lean（445行）とProofs/Generated/Ratio.lean（11行）。参照はProofs.lean、support.tomlと旧RatioCall自身だけで、公開registry/canonical specのrootからは外れた。生きている監査の入力を変更しないため、完了後にこれらの旧登録/importとファイルを整理する。候補/証明断片の重複整理、全API型/領域の点検、全件gate、原本単位push・CI20分も未了。

### 2026-11-15 公開全体監査の成功と次の作業

- 全56公開部品のcpp・bridge・auditの各モードが現在のtreeで成功。公開支援27件とsecurity21件も成功。全件gate（全supportチェックを含むall/tests）やCI push後20分を達成したとはしない。
- 環境情報・正確なphase timing・入力hashはgitignore対象benchmarks/local/ratio_republication_20261115/audit.jsonに保存した。依存/プロジェクトcacheがあるローカル監査であり、冷えたCIやpushからの計測ではない。測定値をtracked資料へ転載しない。
- 次は旧RatioCall/Generated.Ratioの登録・import・ファイル削除、移行用候補/証明断片の重複整理を行う。必要なsource/frontend検査は保持し、wide boundary等のCppテストが公開headerを検査するように整理する。整理後は入力が変わるため全体監査を再確認する。
- 監査phaseから、宣言を持たないaggregate Proofs moduleのimport変更だけでProofs prefix全体を再生している可能性が分かった。CI20分へ向けた候補として、実際の所有宣言と読み込まれたmoduleを確認して安全にtargetを減らせるか調べる。検査済みcacheの範囲や独立kernel全coverageを弱めて省略しない。
- Ratioの原本APIは公開側treeで復元済みだが、原本単位push・release更新は未実施。他の未移行/取り下げ部品と137原本の目標を維持し、未了のgoalをcompleteにしない。

### 2026-11-15 Ratio旧検証の削除と正本への集約

- 前回は進捗あり（公開全56部品cpp/bridge/audit）。Proofs/RatioCall.lean、Proofs/Generated/Ratio.lean、対応するProofs.lean importとsupport登録を削除。依存検索で他の参照がないことを確認し、inventory137も成功。旧方式専用のRatio証明456行を残さない。
- experiments/verification/number/ratio_euclid.hppを削除し、integral/stream/Euclid検査はlibrary/number/ratio.hppを直接参照。std関数版とfree helperはfrontend比較用fixtureとしてtests/fixtures/ratio_reference.hpp、ratio_numeric.hppへ移動した。元のAPI/本体差分を検査するテストは維持。
- 公開証明の重複だったtests/lean/ratio_euclid_contract.leanとratio_unsigned_contract.leanを削除。fresh検査はProofs/Cpp/Ratio.leanからmodel importだけを除いてfresh翻訳モデルと組み合わせる。numeric/stream/std arithmeticのfixture契約は、それぞれ別の標準関数/free helperモデルのfrontend検査に必要なので保持する。
- tools/audit_ratio_candidate.pyはtools/audit_ratio.pyへ改称し、公開header/model/metadataと公開対応証明を入力にする。modelのfresh一致、共通source監査、両kernel、入力hash照合を実行。新scopeの結果は.cache/wip/ratio_audit/result.json、nanoda6165宣言成功。過去のcandidate証跡は.cacheに保持して混同しない。
- 公開sourceを直接用いるEuclid5テスト、numeric fixture2テスト、integral12テスト、stream11テストが全件成功。Source/frontend/parserで対応を広げたのではなく、検査対象と正本を統一した。従来の境界値・Fraction期待値・全byte・aliasの検査を削っていない。

### 2026-11-15 空の集約moduleの再生と全体監査

- check_proof_security.pyにreplay_required_modulesを追加。screened buildのListModulesに存在し、InspectEnvironmentで所有宣言がないmoduleだけ、変更後のカーネル再生prefixから外す。未観測moduleや所有宣言のあるmoduleは維持。Mathlib基準変更時の--fresh全再生、固定仕様/公理照合、全safe rootの輸出coverage、nanoda全再検証は変えない。
- 実際に空のimport集約と子の定理moduleをcompileし、ListModules/InspectEnvironmentから子だけを再生対象と判定するintegration testを追加。未観測や宣言ありの場合のunit testも含め、security全23テスト成功。fixtureの実行cwdはscratchとし、既存Proofsパッケージの探索先にshadowされないようにした。
- 整理後の全56公開部品audit成功（.cache/wip/ratio_restore/public_cleanup_full_audit.log）。source/公理/固定仕様46180宣言、34225 project宣言を7588 rootsで輸出、exporter自身が省く190内部補助のdirect probe、nanoda43865宣言が成功。今回の変更は空のProofs集約だけだったため、既に検査済みでhashが同じ実宣言の再生は不要と判定した。
- 環境と正確なphase timingはgitignore対象benchmarks/local/ratio_republication_20261115/cleanup_audit.jsonに保存。warmなローカル結果であり、push後のCI20分の実測ではない。
- 全件gateを実行中: check_public.py --mode all --jobs4 --timeout-seconds7200、.cache/wip/ratio_restore/public_cleanup_full_gate.log、exec session39630。現在のsource/metadataを固定して共有検査も確認している。まだ全件gate成功とはしない。次セッションは同じhandleをpollし、観測が途切れただけで再起動しない。
- mainはorigin/mainより85 local commits進んだ既存状態で、今回の未commit変更が重なっている。pushは原本1ファイル単位、全件gateと差分確認後の手動承認が必要（docs/agent/git_workflow.md、.codex/rules/git-push.rules）。途中でまとめてpushせず、既存commit/ユーザー作業を尊重する。現時点でpush/commitは行っていない。
- Ratioの公開側復元は進んだが、全件gate、移植単位完了の型/領域/登録最終点検、push・release・CI20分確認と、他の未移行/取り下げ部品を含む137原本の目標は未完了。

### 2026-11-15 全件gateの継続確認と配布物/API点検

- exec session39630の全件gateは同じprocessで継続中。観測の途切れを理由に再起動していない。Ratio検査群、nested/template/frontend、旧frameworkの共有検査が順に通過し、これまで報告された失敗はない。未完了のためall gate成功とはしない。ログは.cache/wip/ratio_restore/public_cleanup_full_gate.log。
- 全56hppだけのarchiveをbenchmarks/local/ratio_republication_20261115/library-hpp.zipへ生成し、check_header_package.pyでarchive内容の一致と、そのheaderだけによるcompileが成功。gitignore対象であることを確認済み。外部releaseへは未反映。
- actual Translatorの公開call28項目を列挙し、登録diff generatorが28項目全てを呼ぶことと、検査済み環境のtheorem type_dependenciesに全項目が現れることを確認した。これは宣言coverageであって、単なる名前出現を仕様レビューや全型証明の代用にはしない。詳細はlocalのpublic_api_declarations.json/public_api_theorem_mentions.json。
- CI workflowは16 shard＋audit＋release構成。現行planと、nested_templates(10 methods)/ratio_integral(12)/ratio_stream(11)をmethod分割する案を、local current_shard_plan.txt/split_methods_proposal.jsonへ保存した。進行中gateを固定するためtracked CI設定には適用していない。local実測をCI実測のweightsへ混ぜない。新planの評価と、push後の実CI20分確認は引き続き必要。
- CI・git設定はread-onlyで確認。mainの既存85 local commitsをまとめて送ってよいとは判断していない。Ratio原本単位の完了点検、全件gate終了、差分・secret/配布物点検を先に済ませ、必要なpush承認は具体的な対象が揃った段階で行う。現時点でcommit/pushはしていない。

### 2026-11-15 全件gate成功とCIのメソッド分配

- 整理後の全件gateは正常終了した（.cache/wip/ratio_restore/public_cleanup_full_gate.log、session39630終了0）。全56登録部品と全共有検査が成功し、入力fingerprint一致の全体proof-security成功を含む。全137原本の移行完了やpush後CI20分の達成とは区別する。
- tools/ci_weights.jsonのsplit_methodsへnested_templates、ratio_integral_models、ratio_stream_modelを追加。既存のCI実測weightは変更せず、検査単位だけを細かくした。支援27テストとworkflow16分割の検査は成功。分割4ファイルの全73methodはunittest discoveryと計画が完全一致し、重複なし。計画は312tasks。ローカル計画の数値はbenchmarks/local/ratio_republication_20261115/split_shard_plan.txtにのみ保存。
- 分配変更後の全件gateを実行中: .cache/wip/ratio_restore/public_split_full_gate.log、exec session86152。対象source/登録/docsは固定中。次は同じhandleをpollする。完了前に成功と扱わない。
- docs/ratio.md、docs/experiments_status.mdには公開監査・整理・全件gateが未了という古い記述が残る。gate完了後、成功した検査と残る型/領域接続レビュー・原本単位push・CI計測を区別して更新する。pushなし。

### 2026-11-15 分配変更後の全件gate成功

- session86152は正常終了0。public_split_full_gate.logの312task全件成功、現在の入力fingerprintでproof-security成功cacheを確認し、public checks passed for 56 component(s): all。未実行taskは残っていない。新しいsplit method33件は実行され、残りは必要に応じて既検証cacheを利用した。全件のfresh実行や冷えたCI20分とは主張しない。
- docs/ratio.mdとexperiments_status.mdの古い未完了記述を更新。公開model/proof/catalog・旧検証整理・全体監査・全件gateは完了、全APIの型/領域対応の最終点検と原本単位push/release・CI計測を残件として明示した。
- 本セッションではgitのcommit/pushは行っていない。mainの既存85 ahead commitsを無条件にpushしない。次はRatioのAPI/前提/論理payloadの対応を具体的に点検し、原本1ファイルの完了条件を満たしてからgit workflowに従う。全137原本の移行目標は継続中。

### 2026-11-15 Ratio全APIの対応点検と構築仕様の補完

- 前回は進捗あり（312検査成功とCI分配変更）。新方式では非折返し型の演算を、型範囲の前提のもと数学整数で扱う。具体C++整数型全てへの追加証明を完了条件として増やさず、元のtemplate/APIを保ってInt層と純粋領域モデルの対応を点検した。docs/ratio.mdへ公開28入口すべての実行/値/仕事量/論理payloadの証明対応表を追加。12二項形は既存のrun/value定理と共通wrapper envelope、streamは既存のrun/work/payloadと呼出し先契約へ接続する。
- 1引数構築についてratio_euclid_init_scalar_value_payloadを追加。生成init_Tの返却fields、Rat値=n、1 tickでの停止、入力とコピー保持値の8*(bits+1)上界を同時に示す。fuel前提は不要。既存のstaging/candidateというproof内の古いコメントも整理。公開proof buildとfresh単体compile成功。測定手順・条件・入力hashはignoredのbenchmarks/local/ratio_republication_20261115/scalar_certificate_build.jsonに保存した。
- カタログ再生成はroots4579→4580、closure7998→8000、削除0、changed existing=[]。既存命題の変更を一括受容していない。追加後の全件gateはexec session74906、.cache/wip/ratio_restore/public_scalar_full_gate.logで実行中。共有検査完了、Ratio moduleのleanchecker再生成功、nanoda全体検査待ち。次は同じhandleをpollする。
- 次の旧方式Groupをread-onlyで調査。原本の3クラスをそのままcpへ包んだprototypeは、依存式からの暗黙構築・既定の委譲構築・recordのbrace returnが現翻訳器の不足だった。公開/変換器を変えず、.cache/wip/group_restore/lean_translate.pyに試作した。元の3クラス全体を翻訳してLean compile成功、26呼出しのC++ ASan/UBSan/Lean/独立期待値が一致（cases.txt/result.txt/Driver.lean等）。これは公開移行完了ではない。prototypeのROOTはimport後にリポジトリrootへ明示設定する。
- Groupの公開移行で残る点: namespace qualified cp::opも現公開APIとして維持すること（同じsignatureのhidden friendとのmodel名区別が必要）、default Tを原本llと同型に保つこと、frontendの負例/副作用/構築順を検査すること、group旧Call/Generated専用の登録・テストを整理すること、純粋モデルで群・合成の法則/停止/時間・論理領域を示すこと。library3旧版の別APIは別の原本として未解決台帳から落とさない。gate実行中なのでtracked frontendやGroupには変更していない。
- 変更/未追跡52ファイルを秘密鍵・GitHub token・AWS access key・代入済みsecretのパターンで検査し検出0。完全な機密監査やstage済み差分レビューの代わりにはしない。git操作はread-only、commit/pushなし。既存85 ahead commitsの原本単位での公開整理は未了。

### 2026-11-15 Ratioの移植単位検証完了

- session74906は終了0。public_scalar_full_gate.logで全312検査成功、変更したRatio moduleのleanchecker再生成功、root coverage/probeを含むnanoda43867宣言成功、全56部品all gate成功を確認した。新しい構築定理も最終公開全体監査に含まれる。
- docs/ratio.mdの全28入口対応表で型/領域の最終点検を完了し、experiments_status.mdを「移植済（新方式、未push）」へ更新。現在の公開sourceで解消したRatioのAPI縮小は違反一覧から外した。残る具体型全てへの別証明や、実装に現れない小幅unsigned構文を新方式の追加完了条件にしない。
- fixes.mdのRatio2行が誤って付記後に置かれていたため、実際の修正表の末尾へ移動し、再発防止欄を現在の公開証明に更新した。新しい原本バグの追加記録ではない。
- Ratioの原本単位の移植・ローカル検証は完了。push/release更新・実CI20分は未完了。既存85 ahead commitsの公開順序を原本単位に保つ必要があり、一括pushしない。Groupはまだignored scratchの試作だけ。

### 2026-11-15 Ratioを保存しGroupの新方式移行へ着手

- Ratio移植はローカルcommit `0702be8301168d62808ef6bd483ddb872c15fbe9` に保存済み。51ファイル。commit直後はclean、mainはorigin/mainより86 aheadだった。全件gate・両kernelの最終成功は上記public_scalar_full_gate.log。pushはしていない。既存の大量の未push履歴を原本単位で公開する順序の整理は残る。
- Groupに必要なfrontendを実装: 依存式の型を求めてから一度だけ評価する暗黙1引数構築、constructorを実行するrecordのbrace返却、空の既定構築から同classの引数なしstatic factory結果への委譲コピー、同一署名のhidden friend/qualified template双方の別モデル名。委譲は原本の形式だけに限定し、非空body/引数付き構築/他factory/独自copy/dtor/継承/非scalarコピーは受理しない。既存50 lean_model全件の生成本文は完全一致。
- experiments/verification/algebraic_structure/group.hppを候補として追加。原本3クラスのT/default/全member/hidden friendを保持し、既存公開のqualified cp::opも維持。defaultのllは同じstd::int64_tへ修飾し、int/long longにだけ依存する旧frontend witness/明示具体化は候補には置かない。既存tests/group.cppを候補includeへ差し替えたnative ASan/UBSan suiteとdefault型のstatic_assert成功。公開libraryのGroupはまだ旧方式であり候補へ切り替えていない。
- GroupMath.lean（候補）で加法/乗法の結合律・単位元・逆元、アフィン合成/結合律/単位元/逆元を純粋値で証明。一般の逆元はAddGroup/DivisionRing/Field等の条件付きであり、整数を体としない。整数用affineIntInvをInt.tdivで別定義し、傾き±1について逆元の法則を示した。affineEnvelopeは9scalar cellsの保守的モデル。全APIの領域対応はまだ残る。
- GroupContracts.leanはfresh翻訳とGroupMathへ連結する開発fragment。原本20入口＋qualified op3入口の全23入口について返すfield・停止・定数tick（1/2/3）を証明。GroupMulは実際のconstructor assertの条件を持つ。さらにaffine_integer_inverseはDiv Int=Int.tdivを明示し、非単位元でもC++の切捨てfieldと2tickに一致する。23定理+整数用1定理で、公開登録や両kernel全体監査はまだしていない。
- 追加検査tests/test_lean_model_construction.pyは最新9テスト成功。全3クラスとhidden/qualified、異なるhidden/qualified本体、変換引数の1回評価とwork、brace返却がconstructorを実行すること、拒否例、fresh候補+純粋モデル+24対応定理を確認する。supportへ登録した。imported TestCase自体を再発見しないようfriend helperはmoduleとしてimportする。
- 新しく見つけた検査側の実不一致: generic T=IntのDiv/ModをLean標準で具体化していた。符号全組60呼出しで修正前のC++/Lean不一致を再現（template_division_before.log）。diff_harnessのInt carrierのcall-siteだけInt.tdiv/tmodへ明示bindingし、non-template Cpp.tdiv/tmodとUInt32/64を維持した。GroupAffine(2,3).inv()のb=-1も回帰に含む。元C++バグではなくfixes.mdには追加しない。数学Intで標準除算を使うRatio等は、正確な約数による除算という既存条件を維持する。
- binding修正後の検証: 全56部品bridge成功（public_bridge_after_binding.log、session79910終了0）、RatioIntegral12テスト成功（ratio_integral_after_binding.log、session18634終了0）、RatioStream11テスト成功（ratio_stream_after_binding.log、32798終了0）、friend8テスト成功（friend_after_binding.log、90234終了0）、construction最新9テスト成功（construction_tests.log、50636終了0）。public support27件、inventory137、workflow16、diff --checkも成功。binding/frontend変更後の全件all gate・最終監査はまだであり、Ratio commit時の全件成功と区別する。
- 次: Groupの全APIの論理領域・整数切捨て仕様と前提を完結し、候補の公開登録/metadata・diff generator・生成model・canonical proofへ統合する。旧GroupCall/Generated.Groupと専用登録/検査の依存を確認して整理し、catalog再生成・両kernel・全件gate・build増分を確認する。library3旧版の異なるpublic-field/Mapping APIの未解消台帳は維持する。frontend整備だけではpushしない。

### 2026-11-16 Groupを公開側へ切替・全件gate実行中

- 前回は進捗あり（Ratio保存とGroup候補）。HEADはec0b830、mainはorigin/mainより87 aheadのまま。今回の変更は未commit、pushなし。全137原本の目標と、原本単位push・CI20分の実測は継続する。
- library/algebraic_structure/group.hppを原本全3クラス＋既存qualified opの候補へ切替。元のT・全member・hidden friend・委譲/暗黙/brace構築・const参照applyを保持し、default llは同型std::int64_t、旧witness/明示具体化は不要になった。元のfield/signature/token bodyと3hidden friendが一致する機械比較も成功（original_api_review.json）。metadataはlean_model、CPP17、公開宣言6、diff10整数型。単体native ASan/UBSan/template先行includeと10型bridge成功。native default型static_assertも追加した。
- 正本はProofs/Cpp/Gen/Group.lean、Proofs/Cpp/Lib/GroupMath.lean、Proofs/Cpp/Group.lean。原本20＋qualified3の全23入口のfields/正常停止/1〜3tickと、整数用Int.tdivの追加対応、モデルの群の法則/アフィン合成/逆元/論理領域を公開rootへ接続。Frameは最大10scalar cells、factory+ctorの保守的な8を含め18以下。Tの内部表現・実heap/lifetimeは対象外。Field等の条件付き法則をFloatや整数全体へ無条件に適用しない。docs/group.mdを新方式へ改訂し、library3別APIの未解消差は維持。
- 旧GroupCall2522行とGenerated/Group66行を撤去。現在の他の公開部品からの依存17件と残すfrontend fixtureを調べ、必要な共通補題のみ533行のProofs/LegacyScalarCallCore.leanへ抽出した。互換namespace GroupCall/GroupCallIntは保つが、GroupInstanceやGroup専用プログラム/部品証明は含まない。MonoidCall等の4importを変更。全体Lake build成功。remaining5旧方式部品を移すまで共通基盤として保持する。
- library3回帰が旧GroupのNProgramと比較していた部分は、test-onlyのtests/lean/scalar_reference_programs.lean（14参照program）へ分離。original_record_applyは独立copy/zero参照、original_mixed_add_sumはMonoidCallCoreの一般ctor/e定理を直接用いる。Group専用kernel testは新Proofs.Cpp.Groupのconstructor/op/law/spaceへ、apply testは新生成モデルの任意入力・初期tickと等値入力/順序変更の観測へ移行。元CPPのconst参照/コピー検査はnativeに保持。experiments/verificationのGroup3候補重複は削除。
- カタログはroots4580→4389、closure8000→7855。初回はws2定義の変更を拒否した。旧/新envの全recordを比較し、型・本体・levels・dependencies・unsafeは完全一致で所有moduleだけGroupCall→LegacyScalarCallCoreと確認してから--accept-changedで更新した。他の既存命題/定義の変更なし。正確な2recordとreviewはcatalog_module_move_rows.json/catalog_module_move_review.json（.cache/wip/group_restore）。一時の巨大な全env診断dumpはレビュー後に削除した。
- 関連検査: construction9、scalar_delegation8（独立kernel含む）、新apply1、library3原本templates8が成功。nested_templates10は最初2件失敗（新generic e証明のunused simp s64警告、撤去した比較補題のexport root残り）。警告の原因と古いroot2件を直し、失敗した2methodの再実行は独立kernel3674/3874宣言を含め成功。他8methodは初回で成功。全件gateでは10methodすべて改めて確認中。検査を緩めたり上限を増やしていない。
- ビルド差分を1CPU/LEAN_NUM_THREADS=1で、前提oleanを既にbuildした条件下で測定。beforeはHEADの旧model/proof（import先だけ隔離modelへ変更）、afterは新Gen/Math/proof/共通coreの4target。全6compile成功、対象compiler作業量は減った。数値/CPU/方法/制約/原本hashはignoredのbenchmarks/local/group_migration_20261115/build_delta.jsonとmeasure_build.pyに保存。冷えた全ビルド・依存client再コンパイル・実CI20分の測定ではない。
- 現在の56hppだけのZIPとmanifestを同じignored benchmark directoryへ保存。check_header_package.pyでarchive内容一致と各header単体/全header同時のcompileが成功（package_check.log）。元137ソースのinventory/hash、workflow16、diff --checkも成功。
- 全件gateはexec session78479で継続中: .cache/wip/group_restore/public_full_gate.log、check_public.py --mode all --jobs4 --timeout-seconds7200。現在のsource/metadataを固定した。共有検査が順に成功し、ここまでfailureなし。まだ最終auditの成功とはしない。次はこの同じhandleをpollし、観測が途切れただけで再実行しない。終了後に失敗対応または両kernel/全件成功の確認、staged差分・機密点検とlocal保存を行う。
- 新方式は登録56中51。残る旧方式はmonoid/monoid_lazy/modint/dynamic_modint/rolling_hash。元137原本と取り下げ部品・API違反は全体目標に残る。次Monoidの隔離probeのみ.cache/wip/monoid_restoreへ保存した。実frontendはlocal using std::min/maxをまだ扱えず、そのusingだけin-memoryでskipしたprobeでは次にUnresolvedLookupExpr（依存型のconstexpr/numeric_limits関連）が不足と分かった。tracked Monoid/frontendはgate中に変更していない。元のfloating infinity/lowest分岐や汎用Tを削って移行しない。

- 同じsession78479の直近観測では313件中291件成功、残るgeneric family共有検査を実行中。failureなし。最終proof-securityは未完了。sourceは固定し続け、handoffのみ追記した。変更/未追跡ソースの秘密鍵・GitHub token・AWS keyパターン検査は検出0。stage済み差分点検とcommitはgate終了後に行う。

### 2026-11-16 Group切替後の全件gate成功

- 同じsession78479が正常終了0。public_full_gate.logは全313検査、source/公理/固定仕様46286宣言の照合、7640rootsからの輸出coverage、14変更moduleのleanchecker再生、exporter自身が省く190内部補助のdirect probe、nanoda43972宣言が成功し、全56部品all gate成功で終わった。未完了processは残っていない。空の集約Proofsのみ再生prefixから除外する既存の安全なcache判定を用いた。冷えたCI・実push後20分の測定ではない。
- docs/group.md・experiments_status.mdをこの結果へ更新。source/API/純粋モデル/全23入口・群の法則・領域の対応、旧専用検証整理、catalog/両kernel/配布header検査を確認済み。浮動小数丸め誤差とlibrary3別APIの残件を証明済みとして扱わない。
- 次のMonoidに向け、標準draftのnumeric.limits.membersとmeta.unary.catを確認した。隔離native probe numeric_limits_contract.cppは8整数型のbounds、doubleの±infinity、単項minusを持たずdefault値7のNoNeg型でもeが使えることをASan/UBSan付きで確認した。Cppmaster/std traitsの分岐を削らず、不要なNeg T制約やunspecializedの0仮定を導入しない。ignoredの.cache/wip/monoid_restore/next_steps.mdにsource linksと設計上の注意を保存。実frontend/Monoidはまだ未変更。

- stage済みのdiff --checkで新規共通core末尾の空行が見つかったため、その1行だけを削除した（現在532行）。通常projectで再buildしsource audit成功。監査済みscratch版と再build版の保持helper閉包をlean4exportで輸出し、全バイト同一と確認した（eof_cleanup_review.json）。oleanにはメタデータ差があったがkernel式/証明は同一。全件gate後にアルゴリズム/命題/計算定義を変えていない。

### 2026-11-16 Monoid前提: 局所usingと標準min/maxの識別

- Group全体移行はlocal commit `0555ac14bccda589cba81a7e83bbf310fb44d3b4` に保存済み。pushなし。全体目標は継続中で、登録51/56の新方式化と元137原本の全移植・再公開は別である。
- lean_translate.pyで関数内のUsingDeclはstd::min/maxだけ受理し、ブロックスコープに記録する。依存呼出しはlookup候補がUsingShadowDeclのみの場合に標準演算へ対応させる。従来の関数名だけでのmin/max置換をやめ、ユーザー定義の同名・引数なし関数を通常呼出しとして翻訳する。標準min/maxの明示的template引数は未対応として拒否し、同名ユーザー関数への誤対応を防ぐ。
- construction12テストが成功。ASan/UBSan C++とLeanの差分で標準/ユーザー関数、局所usingのスコープ、非テンプレート呼出しを確認し、unsupported using/明示template引数の負例を追加した。登録済みlean_model全51部品をfresh生成し、保存モデルと全文一致。Proofs/C++master/TOMLの変更なし。Group後の全件gateをこのfrontend変更後に実行したとはしない。
- docs/translation.mdに対応範囲と一次資料を追記。ADLで独自動作に差し替える型について標準min/max契約への対応を証明したとはしない。Monoidの依存型traits/numeric_limits、公開field観測、純粋数学証明は引き続き未完了で、部品移植完了・push可能とは扱わない。
- 既存friend翻訳8テストも成功。Monoid候補の実翻訳はUsingDeclを通過し、次の未対応expression UnresolvedLookupExpr（依存traits）で拒否されることを再確認。git diff --check成功。今回のfrontend/テスト/翻訳仕様/handoffの4ファイルは未commit、稼働中の検査processなし。次はtraitsとnumeric_limitsの契約・型ごとの具体化を実装する。

### 2026-11-16 Monoidの型ごとの数値traits・全入口候補

- 前ターンはprogress（UsingDecl対応・誤った同名min/max置換の修正・20テスト・51生成物照合）。その変更に続けて作業した。公開のMonoid header/TOML/旧証明はまだ変更していない。目標は引き続き137原本の全移植・再公開と実push後CI20分であり、登録51/56で完了とはしない。
- Cpp.Preludeにデータclass NumericTraits (tag : String) (T : Type)を追加。isFloatingPoint/hasInfinityとmin/max/lowest/±infinityの値を保持し、公理・全Int共通instanceは置かない。tagはC++型パラメータ名なので、T=int/U=long longを同じLean Intにしても別packetを渡せる。LP64の整数10型はdriverが具体packetを束縛する。cppのT型や関数を有限型に制限したものではない。
- 直接のif constexpr(std::is_floating_point_v<T>)をBool分岐として残し、then内の直接の負のinfinityだけpacketのnegativeInfinityへ対応させる。非浮動小数で破棄される枝のためにNeg Tを要求しない。他の文脈の単項minusは通常のNeg Tを維持する。任意のconstexpr式の分岐消去を一般に実装したものではない。
- decl/参照のtraitsとdependent numeric_limits min/max/lowest/infinityを翻訳し、e→default構築にも要件が伝播する。両枝returnの末尾へ不要なfailureを出していた点は、構文的なalways_returnsで直した。登録済み51モデルはfresh生成して全件一致を確認済み（public_fields情報追加直前）。
- ClassInfoはC++のpublic/private/protectedを記録。差分driverにfield Class.field indexを追加した。スカラー/vector/pairだけ観測し、非公開fieldとrecordを含むfieldのコマンドは生成しない。公開APIへgetterを足さずにMonoid.xを比較できる。CPPdriverは従来どおり元small_templateを先にincludeする。
- constructionの整数10型bounds比較、T/U同carrierの異なるbounds、NoNeg（default値7・Negなし）、doubleの±infinity、浮動小数packetの有限fallback、guard外minusの回帰を追加。浮動小数の演算一般の誤差を証明済みとは扱わない。nativeはASan/UBSan付き。最初のbounds比較は値がすべて一致したが生成Leanのdead-code warningで失敗し、末尾failure修正後に成功した。検査の警告出力を除外して通してはいない。
- 未公開の全3クラス候補をexperiments/verification/algebraic_structure/monoid.hppへ保存。元のhidden friend・qualified op・public x・value/default ctor・e・floating分岐を保持し、既定型は原本llと同じstd::int64_tへ戻した。型だけの旧witness/明示具体化は候補から除いた。候補全15入口の値・停止・work=1/2/3の証明はtests/lean/monoid_model_contract.leanにあり、fresh候補翻訳と結合してcompileするtestを追加した。
- 純粋モデルProofs/Cpp/Lib/MonoidMath.leanをsupport/Proofs.leanへ登録。Mulの結合則/単位元、Max/Minの結合則・範囲条件付き単位元・値選択/上下界・範囲の閉包、全operation frame≤4とnested callee≤4の領域上界≤8を証明しbuild成功。T演算の費用/表現サイズは別契約、C++heap/寿命/Leanstackを数えるモデルではない。
- 候補の全3クラス・hidden/qualified両opの差分は整数10型で成功（ignored verify_candidate.py）。再現用tests/diff/monoid.pyを追加し、候補int/long long/unsigned long longに対して極値のidentityと全組のopをCPP/Lean/独立期待値で比較するtestも成功した。ケース最大積121はsigned charにも収まる。
- 関連unittest discover test_lean_model_*.pyは26件成功（frontend_tests.log）。その開始後に追加した候補全組差分1件も成功し、現時点の19 construction+8 friendをカバーする。registry全56と編集proof-source監査、diff --checkも成功。全件all gate/両kernel再監査済みとはしない。
- 登録全56のbridgeを同じexec session81154で継続中（bridge_frontend.log、jobs2、timeout1800）。最後の観測はfenwick_tree開始、ここまでfailureなし。観測の切れだけで再起動しない。終了後にこの段落へ結果を追記する。
- 次の切替では旧MonoidCall(769行)/MonoidCallCore(294)/MonoidCallCoreInt(292)/Generated.Monoidを整理する必要がある。Coreのmul_execは部品固有Generated.Monoidに依存するが、ctor/const/refs/e等の共通補題はLegacyScalarCallCore・IntervalCall・ScalarRefs・MonoidLazyCall等が使う。既存test_original_template_classes/test_nested_templatesとtests/lean/original_nested_max.leanが旧MonoidInstance/MonoidCallへ比較する箇所を持つ。共有部分を必要分だけ保ち、テスト固有参照モデルを分離してから専用生成物を消す。元CPP変更によるbugfixではないのでfixes.mdには追記していない。
- 同じbridge session81154が正常終了0。全56件が成功し、末尾はpublic checks passed for 56 component(s): bridge。稼働中bridgeはない。候補31root（15入口+12純粋定理+traits4定義）の独立kernelを別のsession37070で実行中（candidate_kernel.log）。
- 同じcandidate kernel session37070も正常終了0。31rootの閉包1889宣言がnanodaでエラーなし。今回の候補単位の確認であり、全プロジェクトのleanchecker再生・固定仕様catalog更新・全件all gateを代替しない。新規定理/定義はcomponent切替時に固定仕様へ反映する。未完了processはない。

### 2026-11-16 Monoid公開側切替と旧専用証明撤去（全件gate中）

- 前ターンはprogress。全入口候補/traits/field観測をlocal WIP 447fc938b16f99599de0e7937c95219d831a95e8へ保存済みで、そこから作業を続けた。現在は未commitの移行変更がある。全体目標は137原本の全移植・再公開と実push後CI20分であり、登録済み全件の移行だけでは完了にならない。
- 公開monoid.hppを全3クラス候補へ切替。任意T、public x、暗黙value/default/e、hidden friend/qualified opを保持。既定型は原本ll=int64_tと同じstd::int64_tへ戻し、native static_assert3本を追加。型だけの有限witnessと明示具体化を撤去。旧原本のfield/全method署名・body/hidden friend bodyの比較も成功（パラメータ名とstd修飾・local usingのみ正規化、original_api_review.json）。初期化の意味と停止は生成対応証明/native検査で別に確認する。
- 登録はlean_model/Proofs.Cpp.Monoidへ切替。新Gen.MonoidとCpp.Monoidを追加し、全15入口の返り値・正常停止・work1/2/3、およびMonoidMath12定理の公開root wrapperを接続。3クラス・6公開宣言・1hpp/1TOML/1文書を維持し、差分は10整数型の各468出力が一致した（public_bridge.log）。cpp/テンプレート先行includeも成功（public_cpp.log、static_assert追加前の対象実行。新assertも全件gateが検査する）。
- Proofs/MonoidCall.leanとGenerated/Monoid.leanを撤去。Core/CoreIntから部品固有mul_execとGenerated.Monoid importを削除し、共有のconst/ctor/ref/e等の補題だけ残した。旧MonoidCall/Int互換namespaceの一般wrapperはLegacyMonoidCallCore.leanへ移し、IntervalCallのimportを更新。元の声明を弱めてはいない。
- 旧frontendの既存テストが必要とする閉じたNProgram参照11本をtests/lean/monoid_reference_programs.leanへ移し、残る入れ子Maxテスト用の参照証明だけmonoid_reference_calls.leanへ分離した。public Proofsから参照/依存しない。テスト内のMonoidInstance比較をこの独立参照へ向けた。未公開候補headerと重複contract fixtureは撤去し、構築回帰は公開masterからfresh生成して正本証明を読む。
- 元クラス8テスト成功。nested_templates10は最初9成功/1失敗。テスト外namespaceへの証明移動でopen Proofsを落としたことと、不要なsimp引数・非推奨補題名を修正。失敗したtest_original_nested_maxだけの再実行は独立kernel3659宣言とnativeを含め成功（nested_max_retry2.log）。検査の警告やエラーを除外していない。construction19も成功。全件gateがnested10件すべてを改めて確認する。
- 固定仕様catalogはroots4389→4356、closure7855→7825、削除112、既存宣言のhash変更0で更新成功（catalog.log）。--accept-changedは不要で使っていない。移動したhelperが旧rootの型閉包に残らないため、既存声明のmodule移動による変更もない。
- 暖まった前提oleanの下、1CPU/LEAN_NUM_THREADS1で旧4targetと新6targetを各1回fresh compileし、全10件成功。対象コンパイラ作業量は増加した。新側は純粋法則/全15入口/共有coreを含めて測っており、減少やCI20分達成を主張しない。方法・環境・値・source hashはignored benchmarks/local/monoid_migration_20261116/measure_build.pyとbuild_delta.jsonだけへ保存。冷えた全build・client再build・実push後CIの測定ではない。
- 現在の公開56hppだけをZIP化し、全ファイル一致・各header単体/同時includeのcompile成功（package.log）。archive/manifestは同じignored benchmark directory。docs/monoid.mdと台帳を新方式の範囲・未完了gate・浮動小数一般誤差の残件へ更新した。traitsの未選択fieldには任意値を渡せることを翻訳表へ明記し、has_infinity等のない非浮動小数の特殊化へC++側の宣言を追加要求しない。
- 全件gateはexec session20664で実行中: .cache/wip/monoid_restore/public_full_gate.log、check_public.py --mode all --jobs4 --timeout-seconds7200。入力を固定し、以後handoffだけ追記する。同じhandleの実終了コードを確認するまで再起動しない。完了後は失敗対応またはsource/公理/固定仕様/leanchecker/nanodaの結果、全56部品の成功を確認してからdocsの検証完了状態・差分/機密点検・local commitを行う。pushなし、CI/releaseの実確認も未実施。

- gate待機中の次作業調査で、元experiments/library/cpp/modint/modint.hppの2件をASan/UBSan付きで再現した（.cache/wip/modint_restore/original_boundaries.cpp/out、boundaries_review.json）。ModInt<7>(-7).get()とset(-14)が7（期待0）、素数m=4294967291で(m-1)+(m-1)が4294967284（期待4294967289）。前者はpublic modint.hppの既存コメントにも記載されているが、原本は未修正。後者はuint32_t加算のwrapで比較判定を誤る。ここでは前提に吸収せず、次のModInt原本全体移植で修正と専用回帰・docs/agent/fixes.mdへの記録を行う。現在はMonoid gate入力を固定しており、その原本/公開コードや台帳はまだ触っていない。元のmodint constructor/setのsigned/unsigned member template、SFINAE、非型法parameter、負のpow、stream等も復元対象で、既存の縮小public APIを移行完了基準にしない。
- 次ModInt原本のfirst unsupportedは実際にはclass member FunctionTemplateDecl（frontend_requirements.json）。非型法parameter・SFINAE・member templateの全体対応が必要で、最初の診断だけを全不足項目とはしない。大きな法4294967291は平方根までの試し割りでも素数と確認した。原本の素数前提から外れた例ではない。
- 直近の同じ全件gate session20664は164件成功/失敗marker0。template_class_layoutのrecord/compose一般回帰を継続中。実終了はまだ確認していない。登録のlean_modelは52/56（Monoidはこのgate待ち）、残る旧登録はmonoid_lazy/modint/dynamic_modint/rolling_hash。今回の切替変更は未commitで、直前のWIP HEADは447fc93。稼働中の検査はこのgateだけで、子テストを別途再起動しない。

### 2026-11-16 全件gate継続と次ModInt修正候補

- 同じgate exec session20664をこのターンでもpollし、liveと確認。直近256件成功/失敗marker0。共有template/旧変換器の回帰を継続しており、最終両kernelはまだ未確認。再起動していない。Monoid関連の正本・証明・metadata・テストは固定したまま、handoff以外のtracked入力を変更していない。
- 待機中に次ModIntの候補を.cache/wip/modint_restore/repaired_original.hppへ保存した。原本全ファイルのAPI、SFINAE付きsigned/unsigned ctor/set、friend/stream、fac/C/initも削らず、signedのctor/setは2回剰余で0へ正規化、+=/-=はuint64中間値で還元、負powは(pow(-(n+1)) * *this).inv()へ変更してLLONG_MINの符号反転を避ける。これは隔離候補のみで、原本/publicやfixes.mdはまだ変更していない（候補の書換えを原本修正として記録しない規則に従う）。
- 原本を直接includeするbaseline_driverも用意し、負の法倍数がmになること、大きな法4294967291の加算が4294967284（期待4294967289）、0-(m-1)が6（期待1）、pow(LLONG_MIN)がUBSanのnegationエラーで停止することを確認した。baseline_failures.json/pow_min_baseline.stderrへ保存。法の素数性も試し割りで確認しており、原本の素数前提に反する例ではない。
- 修正候補は同じ公開演算をnative ASan/UBSanで実行し、5法（2/7/998244353/2147483647/4294967291）×836出力が独立Python整数剰余/モジュラpowと全一致した（check_repair.py、repair_checks.json、cases_*.txt）。符号付き/符号なしの型幅境界・乱数、receiver自己参照の加減算、signed指数両端を含む。候補のCPP正しさの有限検査であり、Lean対応/時間領域の証明やModInt原本全体の公開移植完了ではない。
- 先にMonoid全件gateを完了してlocal保存した後、これら原本修正と専用回帰・fixes.md記録、ModIntの全API（非型parameter/member template/SFINAE/負pow/streams/fac/C/init等）復元を進める。既存縮小public ModIntを完成形にしない。
- 次ModInt候補の純粋補題をignored BoundaryMath.leanへ用意した。Int.tmodを2回使う正規化=Int.emod、正規化中間値、1回還元の剰余との一致、uint64加減算の値域・剰余関係・中間幅/非underflow、負指数のnatAbs分解とLL範囲内の段階、inverse/powの代数法則を証明し、警告なしでcompile成功。候補の補題だけで、Cpp非型/member-template/グローバルfacとの機械対応は未実装。独立kernelの確認結果はboundary_kernel.logへ保存する。
- 同じgate session20664の最新ログは295件成功/失敗marker0。終端のall成功はまだない。ModInt隔離BoundaryMath14rootは別session36535で正常終了し、nanoda2256宣言がエラーなし（boundary_kernel.log）。ModIntの補題/CPP候補/driverはすべて.cache/wip/modint_restore内で、未反映・未commit。Monoid gate以外の検査processは終了済み。次も20664をpollし、止まっていない検査を再起動しない。

- 同じgate session20664で全313検査が成功し、最終監査へ進んだ。raw source/公理依存/固定仕様照合46387宣言が成功。7708rootから34282 project宣言を輸出する準備ができ、126変更moduleのleanchecker再生も成功した。所有宣言0の集約Proofsだけを既存cache規則で再生対象から除いた。現在はexport開始後で、coverage/direct probe/nanoda/最終終了コードはまだ未確認。ここを全件完了と誤読しない。
- 次ModIntの完全APIをClangから棚卸しし、api_inventory.jsonへ保存した。対象はModInt class templateだけでなくmint/mint17、MAX_FAC、可変global fac、自由関数C/initも含む。既存縮小public側からの棚卸しではこれらを落とすため、原本を基準にする。候補CPP内のsmall_template includeは隔離実行用の絶対パスであり、正本へ丸ごとコピーせず本体の差分だけ反映する。

### 2026-11-16 Monoid新方式の全件gate成功

- 継続していた同じexec session20664が正常終了0。全56部品・313検査に加え、source/公理依存/固定仕様46387宣言、7708roots→34282 project宣言の輸出coverage、126変更moduleのleanchecker再生、nanoda44069宣言がすべて成功した（public_full_gate.log）。exporterが省く190内部補助はdirect probeで同じ省略を確認し、輸出漏れを放置したものではない。所有宣言0の集約Proofsだけを既存の安全な再生cache規則で除外した。未完了の検査processは残っていない。
- docs/monoid.mdと台帳をこの結果へ更新した。測定値と環境は引き続きbenchmarks/local/だけに置く。対象ビルド増分は増加しており、冷えた全buildや実CI20分達成とはしない。浮動小数の一般演算誤差とlibrary3の別APIなどの残件は引き続き台帳対象で、原本137全体の完了とはしない。
- 検証済みの移行差分とこの記録をまとめてローカルcommitへ保存する。次セッションはgit log/statusの実状態を確認してからModIntへ進む。公開履歴には先行89 local commitの複数部品/途中作業があるため一括pushしていない。pushは原本1ファイルの完了単位と毎回の手動承認、対象SHAのCI/release確認が必要。

### 2026-11-17 Monoid local保存とModInt原本の修正開始

- Monoid全件移行をlocal commit `759e24db656fba627313ee10a48aec819b9337be`へ保存し、直後のtree cleanを確認した。全56部品・313検査、46387宣言の固定仕様/公理監査、126moduleのLean再生、nanoda44069宣言はそのcommitの移行入力について成功済み。実gateログの終了時刻は11月16日JST、commit操作は11月17日。pushはしていない。
- その保存後に、ModIntの隔離候補で検査していた3分類の原本bugをexperiments/library/cpp/modint/modint.hppへ反映し、その場でfixes.mdに2026-11-17の3行を追記した。signed ctor/setの負倍数、+=/-=の大きな法での折返し誤判定、pow(LLONG_MIN)の未定義符号反転。原本のT/U/SFINAE・全public API・fac/C/initを保持し、隔離用の絶対includeはコピーしていない。
- 専用のtests/test_modint_original_boundaries.py、tests/imports/original_modint_boundaries.cpp、tests/diff/modint_original.pyを追加し、support.checksに登録した。正本と元small_templateを先にincludeするASan/UBSan付きnativeで、5素数法×836出力がPython整数剰余/モジュラpowと全一致した。両端値・乱数・自己参照・符号付き指数両端を含む。固定CPP具体化は検査用で、原本の法や引数型を制限したものではない。
- 純粋補題14本をProofs/Cpp/Lib/ModIntMath.leanへ移してsupport/Proofs.leanに登録した。整数正規化/還元・word中間値・負powの指数分解/代数法則を扱う。新方式への機械翻訳、member template/SFINAE/非型parameter/global fac・C/initの全体対応は未実装。公開modint.hppや旧登録model/proofはこの段階では変更していない。
- inventoryは変更した原本1行だけを既存のscanner/compilerでrefreshし、宣言78件・全137ソースのhash/依存参照確認に成功した。rowの全体statusはpendingのままで、部分回帰を全API検証済みとは記録していない。public.registry全56とdiff --checkも成功した。最後の全件gate成功からはこれらModInt準備の変更があるので、新しいtree全体のall成功とは主張しない。

- 同じ原本の追加不具合として、GCC/C++17のis_signed_v<__int128>がfalseのためctor/setへ__int128(-1)を渡すと4294967295（法7で期待6）になることも確認し、修正した。std::is_same_v<std::remove_cv_t<T>, __int128>とのORでsigned側へ分類し、unsigned側は補集合とした。std::is_signedの特殊化や入力型の限定は行わない。修正前のcommit759e24dの原本を別includeで直接コンパイルして同じ不一致を再確認した（signed128_original.out）。fixes.mdへ4行目を追記済み。
- 専用generator/driverへsigned/unsigned128の両端・negative/cv明示setを追加。現行の原本で5素数法×856出力=4280出力が全一致し、ASan/UBSanテスト成功。原本rowは再scan後も78宣言で、inventory全137とpublic.registry全56が成功した。
- 正式なProofs.Cpp.ModIntMath namespaceでも14rootを独立kernelへ通し、2256宣言がエラーなし（canonical_math_kernel.log）。source audit/通常buildも成功。既存公開modintのcpp/bridgeは変更なく成功、test_public_support.pyの27検査も成功。原本の新方式モデルと全体監査は未完了で、今回の準備を再公開完了とはしない。Monoidのcommit後の変更なので、現tree全体をMonoid gate時と同じ全件検証済みとも扱わない。
- 現在のHEADはMonoid移行の759e24d。その後のModInt原本4分類修正・専用回帰・純粋14補題・inventory/docs/supportの準備は未commitで保持している。正本最終版のtest_modint_original_boundaries.pyは4280出力が一致し、inventory137/public.registry56/diff --checkが再確認できた。機密パターン検査は検出0、review.jsonはignored benchmarks/local/modint_repairs_20261117へ保存。稼働中の検査processはない。次は原本全7トップ宣言を保つ非型parameter/member-template/SFINAE/globalの翻訳整備へ進む。public modintの縮小APIをそのまま新方式化して完了とはしない。

- 2026-11-17 続き: 翻訳器と差分ハーネスへ名前付きscalar非型テンプレート引数を追加中（未commit）。型と値を区別してclass/free functionのbinder・呼出し・receiver/引数からの推論へ渡す。新規test_lean_model_value_templates.pyの7件と既存test_lean_model_[fc]*.pyの27件が成功（.cache/wip/value_templates/）。既存52登録モデルの再生成も変更なし。support.checksとtranslation.mdへ登録・制限を記載。SFINAE/メンバーテンプレート/global fac等の原本ModInt全体対応は引き続き未完。追加レビューで値引数の整数幅不一致を拒否する検査を加えたため、その最終変更の回帰を次に実行する。
- 同日の最終回帰: 値引数の整数幅変換拒否を含め新規8件が成功、support登録の27件も成功。公開56部品のcpp検査は成功。bridge全56の検査は継続中（.cache/wip/value_templates/bridges.log、session18128）。原本をnamespace/includeだけ調整して再翻訳した最初の拒否は、classの無名NonTypeTemplateParmDecl（enable_if pointer）。この制約を消して全API対応済みとはしない。frontend_requirements.jsonへ現行原本hashと拒否理由を更新した。
- 最終レビューで、型と値を同時に明示する自由関数呼出しが型指定を落とし得る経路を発見し、未対応として拒否する検査と回帰を追加した（原本の不具合ではないのでfixes.md対象外）。最終test_lean_model_value_templates.pyは9件成功。最終翻訳器で全52登録モデルを再生成し全て既存と一致（models_final.log、session63597終了0）。bridge全56も終了0（bridges.log、session18128）；この実行の途中に上記の新規値テンプレート専用拒否を追加したので、最終treeのall gateとしては扱わない。cpp全56、既存関連27件、support27件も成功。現在稼働中の検査はない。変更は引き続き未commit/未push。次は無名SFINAE制約とmember templateを意味を保持して扱い、原本ModIntの全78宣言・fac/C/initまで対応する。
- 2026-11-17 続き: member template/テンプレート構築子の汎用宣言収集を追加（具体化を重複出力しない）。引数からの型推論、戻り値の型置換、呼出しごとの型クラス要求の置換を追加し、NumericTraitsの引用符内tagは保持する。専用4テストで直接構築/set/echo、CPP本体内からの構築/set/echo、同一applyのInt/UInt32別具体化と符号なし折返し、明示member型引数の拒否が成功。supportとtranslation.mdへ登録。最終の明示引数判定をcallee末尾へ限定した後の関連全体回帰と52モデル再生成を次に実行する。SFINAE等を消して原本全体を対応済みとはしていない。
- 上記実装で関連40テストが全成功（all_templates_final.log、session64103終了0）、52モデルも全て再生成一致（models_member_final.log、session81862終了0）。追加の実行probeで、参照template ctorが暗黙copyより優先されるsourceはCPP99/Lean5となることを確認したため、その競合の検出拒否と専用回帰を追加した。これは新規翻訳機能の境界で原本bugではない。最終の専用5テストとsupport27テストを実行中（member_tests_final.log/session48466、support_member_final.log/session7938）。この最終guardはtemplate ctorのあるcopyに限定され、現登録52の生成結果が全一致したtreeからの変更点はこれだけ。新しいtreeのall gateは未実行。
- 最終guard後の専用5件とsupport27件は両方終了0、diff --check成功。稼働中検査なし。今回のmember template変更も未commit/未push。未了は原本ModIntの無名SFINAE/overload、再帰pow/inv、全scalar/stream/global fac/C/initと汎用仕様・計算量・監査の接続、および他原本を含む全体移行/再公開/実CI20分。全体目標は継続中。
- 2026-11-17 続き: classの末尾の無名std::enable_if_t<値比較>*=nullptrを、Preludeの新しいPropクラスCpp.TemplateConstraint（命題の証明を持つ、既定instanceなし）へ翻訳する処理を追加。structure/全member/引数/返却/局所class型と呼出し元へ証明要求を伝播し、diff側は具体値ごとにby decideで証明する。Cpp17の元の無名ポインタtemplate引数はC++側から消していない。Clangの注入型Box<N,value-parameter-0-1>と明示Box<7,nullptr>をモデルへ対応させる。現対応は比較1個のみで、関数SFINAE/型特性等は引き続き拒否。
- 専用5テスト成功（constraints_final.log、session66216終了0）：N=2/9/UInt32最大でC++ ASan/UBSanとLeanが一致、hidden friend/固定具体化/引数の制約伝播、8進010→8のAST正規化、未対応複合式拒否、N=1のC++/Lean両方の拒否。Prelude build成功。support.checksとtranslation.mdに登録した。次に共有変更後の関連全体テストと52登録モデルの再生成を行う。
- 共有変更後の52モデル再生成は全一致（models_constraints_final.log/session84625終了0）、support27検査成功（support_constraints_final.log/session95774終了0）。関連46検査のうち45成功、残り1は新たに対応したN>0の単純class SFINAEを以前の未対応一覧で拒否する期待値が残っていたため。旧拒否テストを引き続き未対応のN>0 && N<9へ更新し、値template9検査を再実行中（value_constraints_final.log/session18737）。implementationはその46検査から変更していない。
- ModInt原本をnamespace/include/標準enable_if_tの修飾だけ調整した隔離候補でclassのmと((2:UInt32)≤m)を収集し、既定constructorまで進むことを確認した（qualified_class_constraint_probe.json）。その次のmember templateのSFINAEが未対応。原本を縮小していない。全体移行・再公開・実CI20分は未完で、未commit/未pushのまま。
- 値template9検査の再実行は終了0。45成功だった関連検査と合わせて、更新した拒否ケースも成功した（value_constraints_final.log/session18737）。稼働中検査なし。次はconstructor/setの型特性SFINAEとoverload選択を保持する対応へ進む。現在treeの全件all監査・commit・push・実CI計測は未実施。
- 2026-11-17 続き: function/member/constructorの末尾の無名std::enable_if_t制約をSig.constraintsへ保存し、各生成関数のCpp.TemplateConstraint証明引数へ残す。std::is_signed_v<T>とsigned128判定OR・全体否定を、Preludeのタグ付きCpp.TypeTraits（isSigned/isCvInt128）へ翻訳する。既定instanceでLean IntからCPP型を推測せず、diff具体化はCPP static_assertで両フィールドを照合する。文字列tagのTは型置換で変えない。
- 専用5テスト成功（type_constraints_final.log/session45206終了0、Prelude build session25951終了0）。Int carrierを共有するlong long/unsigned shortやsigned/unsigned128・const128、std trait単独の128、constructor/setの各generic定義、invalid unsigned→signed条件のCPP/Lean双方拒否、selected_callsで未選択の逆条件を要求しないことを確認。test_lean_model_friend.compareへ任意calls引数を追加した（既定動作同じ）。新検査をsupportへ登録し、現在の限界をtranslation.mdへ明記した。
- 原本のnamespace/include/標準名修飾のみの隔離候補はclass19メンバーを収集し、ctor2本/set2本それぞれの型制約を保持した（qualified_type_constraint_probe.json）。最初の未対応はtop-level VarDeclへ進んだ。元CPPのMAX_FAC/fac/C/initや全APIは消していない。同数引数の制約付きoverloadの本体内自動選択/呼出しごとのTypeTraits具体化、global/alias、pow/inv再帰等は未了。単独関数の制約付き翻訳を原本全体の完了とは扱わない。
- 最終treeで関連51テストが全成功（all_type_constraints_final.log/session34843終了0）、52登録モデルの再生成が全一致（models_type_constraints_final.log/session91969終了0）、support27検査も成功（support_type_constraints_final.log/session6599終了0）。diff --check成功、検査processは全て終了。HEAD759e24dからの今回までのModInt準備/翻訳器変更は未commit/未push。全件all監査と実CI計測はまだ行っていない。
- 次はTypeTraitsの呼出しごとの具体化と制約付きoverloadの選択を実装し、原本CPPのpow/inv等からctor/setを呼ぶ経路へつなぐ。単独定義を通すだけでは原本全APIの移行にならない。global fac/MAX_FAC/C/initやalias、再帰とstream具体化、純粋モデルへの全体対応/正しさ・計算量/全件監査も残る。登録52/56の数字を137原本の移植完了と取り違えない。
- 2026-11-17 続き: 制約付きctor/set等をCPP本体から呼ぶとき、既知のCPP整数引数型のstd trait条件で候補を絞り、唯一の候補だけを選ぶ。Callごとにタグ付きTypeTraitsのBool値とTemplateConstraintのby decide証明を明示して渡す。提供済みの要求はcallerへ伝播しない。型特性/条件のbinder名は生成関数とcallで一致するようにした。native diffはsource callで使ったCPP型もstatic_assertで照合する。未知の型パラメータは拒否し、carrierのIntから推測しない。
- *this receiverのcompound member呼出しと、クラス複合代入の式/文をmember本体へつなぐ対応も追加。解決済みCXXOperatorCallExprのcalleeはCXXMethodDeclに限り、free compound operatorを勝手にmemberとして呼ばない。vector reference aliasのlhsは従来のlvalue解決へ戻す。原本のoperator/=の単独body翻訳も成功した（pow_dispatch_trace.log）。
- 専用7検査成功（type_dispatch_final.log/session1967終了0）：同じwrapper内のint/unsigned/long long/unsigned long long/signed128/unsigned128/Bool別ctor/set、意図的に逆にしたglobal diff型bindingからの独立、*thisのreturn式と通常文の複合代入、未知dependent型の拒否を含む。Classの隔離probeはstreamの具体型契約が最初の未対応、各body調査ではpowのclass乗算も未対応だった（class_methods_dispatch_probe.json）。全原本のAPI移植完了ではない。
- 共有変更後の関連53検査は全成功（all_type_dispatch_final.log/session18127終了0）、52モデルも再生成一致（models_type_dispatch_final.log/session58538終了0）、support27検査成功（support_type_dispatch_final.log/session59307終了0）。その後の追加probeで、dependent Box<N>のcompound +=でfree friendが優先されるsourceがCPP100/Lean1になる不一致を確認した（dependent_compound_probe.log）。この新しい対応の境界として、未解決CompoundAssignOperatorにfree候補があれば拒否するguardを式/文へ追加した。原本の不具合ではないのでfixes.md対象外。
- 最終guard後の専用8検査は成功（type_dispatch_guard_final.log/session6766終了0）。依存compound free/member競合の拒否を式/文の両方で確認した。最終guardが公開モデルへ影響しないことを52モデルの再生成で再確認中（models_type_dispatch_guard_final.log）。再実行用補助はignored .cache/wip/value_templates/check_registered_models.py。whole-tree all gate、commit/push、実CI20分の確認はしていない。
- 最終guard後の52モデル再生成も全一致（models_type_dispatch_guard_final.log/session26853終了0）。専用8件・共有53件（最後のfree競合拒否追加前）・support27件の結果と区別して記録する。検査processは全て終了、diff --check成功。HEAD759e24dのまま、今回までのModInt準備変更は未commit/未push。
- 次の原本作業では、Marker fixtureのBool/128検査はoverload選択とpacketの検査であり、原本ModIntの全T算術を証明したものではない点に注意。bool等の整数昇格を含むctor/setの算術の対応も原本の全API検証で確認する。残りはtyped concrete stream契約、powのclass二項演算と再帰、global fac/MAX_FAC/C/init/alias、純粋仕様/停止/時間/領域の証明と全件監査、他原本を含む再公開と実CI20分。目標の137原本の範囲は縮小していない。
- 2026-11-17 続き: class二項演算を演算子の生成関数へ接続。解決済みcalleeは宣言IDと本体位置でgeneric/具体化を対応させる。未解決は同じvalue classの2引数・memberなし・唯一のhidden friendだけを受理し、type template/mutable ref/非const receiver/競合は拒否する。既評価オペランドの値をcall_sigへ渡し、Cpp内のmake等を二重に実行しない。free値templateの要求もcallごとに具体化する。
- 値クラスへの暗黙構築もstd trait条件で候補が一意の場合に接続し、ordinary ctorと競合する順位比較は拒否する。明示class特殊化を主テンプレートで誤検証しないよう拒否を追加（通常の明示実体化は保持）。test_lean_model_class_operators.pyを追加してsupportへ登録。
- 初期class演算4件が成功、その後のconstruction/class/type関連38検査も成功（class_binary_related.log/session93591終了0）。型パラメータを持つmemberの追加拒否後の最終回帰は次に行う。原本powのbody生成が成功した（pow_binary_probe.log/session89804終了0）。streamを除いた隔離診断では次の拒否はrecursion through pow（math_recursion_probe.log/session16671終了0）。これは診断用候補のみで、元のstreamやglobal APIを原本/公開側から消して移植済みとはしていない。
- 最終sourceで関連61検査が全成功（all_class_binary_final.log/session89991終了0）、52登録モデル再生成が全一致（models_class_binary_final.log/session9451終了0）、support27検査も成功（support_class_binary_final.log/session81177終了0）。明示実体化を追加しても生成モデルが同じであるpositive検査も含む。diff --check成功、稼働中検査なし。HEAD759e24dのままで、今回までのModInt準備は未commit/未push。
- 次はconcrete streamのsource型契約とpow/invの再帰依存を扱う。streamでは原本の一時変数ll yが無初期化なので、失敗/eof時もnativeと標準実装で確認する（この段階では未確認・未修正で、成功入力だけを前提にして移植済みとはしていない）。Bool等のctor/set整数昇格、global fac/MAX_FAC/C/init/alias、全APIの純粋仕様・停止・時間/領域証明と全件監査も残る。原本全体を縮小して公開したり、61検査をwhole-tree all/実CI20分の根拠にしたりしない。
- 2026-11-17 続き: 原本streamのll yが無初期化で、空入力ではstd::_M_extractのsentryがfalseとなり書き込まれないことを実装で確認。修正前の空入力は-ftrivial-auto-var-init=patternで法7の結果1、zeroで0。y=0へ修正し即時fixes.mdへ5件目を追記。tests/test_modint_original_stream.pyと専用generator/driverを追加し、5素数法×44結果×2初期化設定=440結果がASan/UBSanで一致（original_stream.log/session61840終了0）。元のdefinedな失敗/overflow/例外動作と参照返却を維持する。inventory原本1行を再scanして78宣言/全137hash確認成功（stream_inventory.log/session50168終了0）、row全体はpending。
- PreludeへSourceStreamRead/Write(source:String)(α:Type)を追加。int/long/long long/unsigned各型の具体的IOを、desugaredQualType由来の別tagで渡す。stream状態/locale/書式/不帰還/コストはopaque契約のままで既定instanceなし。diffの具体化はtagごとのdecimal codec、source-onlyでは無関係なT/U bindingを使用せず、LP64幅をCPPで確認する。専用2検査と初期3契約のLean確認が成功（source_streams.log/session68426、source_stream_contract.log/session92074）。その後、契約を5命題へ追加して正式テストに組み込み、supportへ両新検査を登録した。最終の関連回帰/52モデルを次に確認する。
- 最終の型別IO実装で関連64検査全成功（all_source_streams_final.log/session37856）、Ratio stream11件成功（ratio_streams_final.log/session34322）、原本の算術/stream native2件成功（original_native_final.log/session76589）、52モデル一致（models_source_streams_final.log/session20149）、support27件成功（support_source_streams_final.log/session67763）。5契約はsource_stream_contract.leanをfresh modelへ連結して確認する正式unitに含む。
- その後、現行原本クラスへ適用するとstream内t.set(y)のUnresolvedMemberExprでname省略があり、先頭token tをself call扱いする未対応を確認した。末尾の直接tokenからsetを取り、明示base tをreceiverに保持する対応を追加。macro/明示template引数は拒否する。専用11件が成功（dependent_receiver_final.log/session47612）、現在の原本クラスprobeはrecursion through powまで進んだ（full_class_stream_after_member.log/session80069）。
- 原本の最新hashはb1abb42057b117be82e4adef5e275322f312db247eeaceaedd29f50f4ab52658。inventory全137のcoverage/hashも再確認成功（inventory_stream_final.log）。receiver修正後の関連65件と52モデルを再確認中。公開ModInt全体の登録切替/アルゴリズム証明/全件all監査と実CI20分、他原本を含む再公開は未完。HEAD759e24dのまま未commit/未push。
- receiver修正後の最終関連65件は全成功（all_source_receiver_final.log/session85018終了0）、52モデルの再生成も全一致（models_source_receiver_final.log/session27249終了0）。今回のsource/型別IO/receiverの変更があるため、以前のMonoid全件gateを現在treeのall成功として使わない。検査processは全て終了、diff --check成功。
- 次はpow/invの再帰依存を、元API・全指数範囲・constexprを保つ形で解消し、原本クラス全体の生成/Leanコンパイルを通す。既存Proofs.Cpp.PowModにはUInt64 modular productとbinary exponentiationのlog時間仕様があるため、証明を再利用できる。Bool等のctor/set昇格、global fac/MAX_FAC/C/init/alias、全publicの仕様/停止/時間/領域証明、登録切替と全件監査、他原本を含む再公開/実CI20分も残る。
- 2026-11-17 続き: 原本pow/invをprivate static constexpr pow_nonnegative(base:uint32, exponent:ull)へ分離し、相互再帰を除去。negative magnitudeは(ull)(-(n+1))+1でLLONG_MINを保持。公開member/friend27宣言の型・SFINAE・constexprが変更なし（nonrecursive_api_review.log/session51991終了0）。候補4280算術出力一致後、helperを既存pow_modと同形にして、ModIntPowerModel.helper_eq/helper_runで計算の一致、結果・停止・exact 2+bitWidthのtick・residue範囲を証明した。符号付き指数のuint64 magnitudeと旧負指数の積の剰余等式をModIntMathへ追加した（16補題）。
- 原本へ反映し、正式test_modint_power_model.py/lean/modint_power_contract.leanをsupportへ登録。クラス部分はstreamも含め全生成・Leanコンパイル成功（power_model_final.log/session39430終了0）。Ctor/setのgeneric型・m≥2条件とglobal fac/MAX_FAC/C/init/aliasは原本に残したまま。クラス抽出は検査のためだけで、原本全体を公開済みとはしない。
- 全体Leanコンパイルでstreamのt.set(...)のreceiverをlet mutにし損ねる不備を検出し、assigned_namesにもUnresolvedMemberExprを追加。元のm≥2 SFINAE型と同じ制約を付けた回帰が成功（mutable_receiver_final.log/session45704、nonrecursive_lean.log/session64494）。
- 反映後の原本native3検査は成功（nonrecursive_native_final.log/session36468）：4280算術結果、440IO結果、122constexpr static_assertに加えpow/inv型・object size・helper privateを検査。ModIntMath通常build成功（nonrecursive_math_final.log/session1789）。新しいprivate helperを含むinventoryは81宣言へ再scan、137原本hash検証成功（nonrecursive_inventory_final.log/session9794）。row全体statusはpendingのまま。最終の共有回帰/52モデルを次に確認する。
- 追加した公開powの実行モデル検査ではNatCast UInt32不足を検出。PreludeにUInt32/UInt64のNatCastをofNatとして登録し、実行時も標準unsigned変換へ対応させた。初回の5法別driverは全成功（power_model_oracle_final.log/session98924終了0）。同じクラスの繰返しコンパイルを避け、5法を1driverで検査するよう整理し、同じ指数/底境界のC++・Lean・Python比較が成功（power_model_shared_final.log/session64669終了0）。
- canonical原本の公開27宣言・constexpr/object layout/private helper維持をnativeで検査し、class全体fresh modelとhelper_eq/helper_runもLeanで確認するtest_modint_power_model.pyは正式supportに登録済み。shared65検査/52モデル/support27件はNatCast追加前まで成功（all_nonrecursive_final.log/session57947、models_nonrecursive_final.log/session19098、support_nonrecursive_final.log/session77826）。NatCast追加後の65件/support27件を最終確認中。CPP translator本体はその52モデル一致以降変更なし。
- 最終NatCast追加後の共有65検査が全成功（all_nonrecursive_cast_final.log/session31780終了0）、support27件成功（support_nonrecursive_cast_final.log/session82870終了0）。private helperの状態3×UInt64が有効データ192 bit以下である補題をmodint_power_contractへ追加し、クラス生成/値・停止・exact tickとnative oracleを含む2検査が成功（power_model_space_final.log/session96507終了0）。inventory137確認も成功（inventory_nonrecursive_check.log）。
- 稼働中検査なし。原本Cppのprivate constexpr helper反映、Math16補題、全class fresh modelと契約をtestで確認済みだが、global fac/MAX_FAC/C/init/aliasはまだ翻訳されておらず、全API仕様/計算量・Ctor/Set全型（Bool等の昇格を含む）・公開登録切替/全件all監査・再公開と実CI20分は未了。HEAD759e24dのままで今回の変更は未commit/未push。共有NatCast追加はCPP translatorの生成textを変更しないため、translator最終52再生成一致の結果（models_nonrecursive_final.log）と区別して保持する。

- 2026-11-17 続き: namespace直下の非volatile const/constexpr scalar直接literalをLean定数へ生成する対応を追加。DeclRefExprは宣言IDで対応し、同名local/parameterと区別する。型変換/範囲外/演算・call初期化/extern初期値なし/mutable/volatileは拒否。tests/test_lean_model_global_constants.pyの2件成功（global_constants.log/session40732終了0）、supportへ登録。原本全体probeではMAX_FAC=20000003を収集後、facの可変globalで拒否（global_fac_probe.log/session67861終了0）。原本APIの削除や定数の縮小はしていない。
- 共有translator変更後の52登録モデルは全一致（models_constants_final.log/session65750終了0）、support27件成功（support_constants_final.log/session11362終了0）。lean_model全関連testは67件全成功（lean_model_constants_final.log/session38397終了0）。HEAD759e24dのまま未commit/未push。global fac/C/init/alias、全型ctor/set、純粋仕様/計算量証明・公開登録切替/全件gate、137原本の再公開と実CI20分は未了。

- 2026-11-17 続き（前ターンは定数対応と検査の実進捗）: namespaceの非テンプレートvalue型別名をTyへ展開し、abbrevを生成。mutable globalはcp.GlobalStateとして自由関数に明示入力/返値を付ける。宣言IDで読書きを解決し、関数依存へ状態使用を伝播する。固定C配列はArray、元の長さを入口で検査。各globalのstatic zero初期化/暗黙default ctor（配列は要素ごと）を非公開のinitializeGlobals補助で生成する。個々の文をheapで記号実行する証明は作っていない。
- 元fac/initに必要な暗黙operator=を、選択されたClang宣言がimplicitかつ全fieldが具体scalarの場合だけclass値の書込みへ翻訳。user-defined assignment/型変数fieldは代用しない。namespaceのcv/ref/pointer型別名、thread_local/extern global、明示initializer、global stateを使うmethod/参照parameter付き関数、式中global readとstateful callの混在/複数call、local static/extern/tls、GlobalState名衝突は拒否。global stateを含む複数header/依存間の合成は未対応。
- 原本ModInt全文のfresh生成とLeanコンパイルが成功（full_globals_assignment.log/session25632、full_globals_generate_final.log/session37003、full_globals_lean.log終了0）。canonicalのmint/mint17/MAX_FAC=20000003/fac/C/initを保持し、test_lean_model_global_state.pyが正式に再検査する。元20m配列のモデル起動を実行せず、別の小fixtureでzero初期化/各要素のdefault constructor/loop代入/状態共有/名前shadowingをASan/UBSan C++とLeanで比較する。原本の定数やAPIを縮小していない。
- 差分Harnessは起動時に生成initializerを実行し、ObjectsのglobalStateを各callへ引き継ぐ。initializerはC++の公開call候補に出さない。入力処理と同じIO do内に初期化matchを直接置くとLeanのuniverse elaborationで失敗したため、独立initializeObjects関数で型を固定。最終protocol単独回帰が成功（global_protocol_helper.log/session32402終了0）。
- 全共有lean_model72件成功（all_global_state_current.log/session39075終了0）、Ratio stream11件成功（ratio_global_state_current.log/session67236終了0）、support27件成功（support_global_state_current.log/session21555終了0）、52登録モデル再生成一致（models_global_state_current.log/session49870終了0）。その後、tests/lean/modint_globals_contract.leanの3補題を追加し、全文fresh modelに連結してLean成功（globals_contract.log/session78294終了0）。C=read-only tableQuotientの対応、任意成功runの結果/費用の合成、正常終了時のglobal state不変を示す。二項係数としての値/停止や時間オーダー、initの階乗不変条件はまだ証明していない。これら72件だけを全件all gate/実CIの根拠にしない。
- 今回までのModInt準備は未commit/未push、HEAD759e24dのまま。次は全型ctor/set（Bool等のusual arithmetic promotionとcross-type %の翻訳・契約を重点確認）、全publicの純粋仕様/停止/時間・領域証明、公開header/TOML/test/doc登録切替とlegacy削除・全件監査へ進む。137原本の再公開、CI push→20分以内は未達。

- 2026-11-17 続き（前ターンはglobal状態/原本全文生成の実進捗）: Bool ctor/setの実行モデルがNatCast Bool不足で失敗することを原本fresh modelで再現（bool_constructor_before.log/session27907終了1）。TとUInt32の%をT同士へ変換していたため。Cpp.ModToUInt32(tag,T)で、通常算術変換→剰余→uint32_t変換の式全体を純粋契約へまとめた。BinaryOperatorだけでなく依存CXXOperatorCallExprの%も扱う。原本C++は今回変更しておらず、fixes.mdに原本bugとして重複記録しない。
- PreludeのBool/UInt32/UInt64 instanceとintModToUInt32で具体化。int以下はUInt32への昇格、long/ll/128は数学的Intの剰余を使い、負int32と負llの違いを保つ。known type packetからcallごとにlet _の型classinstanceを入れ、要求をdischargeする。letIはLean do内で後続let←の構文エラーになったので使用しない。Int→UInt32/UInt64 ConvはofIntで定義。差分driverは直接型束縛にも同じ契約を使い、内部packetがIntなら切捨てModを選ぶ（diff.instancesだけから決めない）。必要なLP64幅と型特性をnative static_assertで確認。
- tests/test_lean_model_mixed_remainders.pyをsupport登録。int/llの負値の異なる通常変換、Bool/U32/U64をC++/Lean/Pythonで確認。ModIntMathは22補題（元16+Bool/U32/U64剰余、UInt32ofInt値、非負wide整数/狭いunsignedの剰余）。wideは入力の上限を2^127へ狭めず、unsigned128の全範囲を含む。一般unsigned128演算は途中折返しなしの前提を維持。Math build成功（remainder_math_full.log/session81739終了0）。
- tests/test_modint_constructor_model.pyをsupport登録。canonicalクラスのBool ctor/set、16型×2法の直接束縛、signed/unsigned128の全幅high/low入力、fresh生成のctor契約を検査。直接型の同一headerはパス/内容/standardを確認してASTを再利用し、各native/Lean driver自体は別に実行する。128用high/lowは数学的に無桁あふれの組立てで、汎用rdのll一時変数へ巨大値を入力しない。
- 13型段階のCtor全4検査成功（constructor_all_final.log/session8224終了0）：Bool、13型×2法、128全幅、初期10補題。その後wchar_t（このGCCではsigned32）/char16_t/char32_tを追加し、16型×2法の直接検査成功（constructor_char_bindings_final.log/session50732終了0）。CPP型flags/文字幅を確認する。char16_tの直接template bindingはMath Int、char32_tはUInt32。具体的なchar16_t/unsigned narrow宣言・cast一般はまだsubset外。
- tests/lean/modint_constructor_contract.leanは最終14補題：U一般のctor/set実行と、剰余契約の値条件下の正規化/範囲、signed標準整数のMath Int ctor/set結果/停止/exact 1 tick/範囲、結果1word、default/get/mod/unary+。fresh canonical生成で成功（constructor_contract_final.log/session57778終了0）。型ごとの混合剰余6数学補題と合わせる。任意user型の%の物理コストをO(1)とする証明ではない。
- 共有74件成功（all_remainder_current.log/session30050終了0）、support27件成功（support_remainder_current.log/session10127終了0）、Powのhelper契約/全指数境界2検査成功（power_remainder_final.log/session15204終了0）。文字型追加後のtype constraints11件成功（type_constraints_char_final.log/session4390終了0）、mixed remainder2件成功（mixed_remainders_char_final.log/session37045終了0）、52登録モデル再生成も全一致（models_remainder_char_final.log/session8972終了0）。74件は文字型追加直前、後続の専用検査と区別する。稼働中検査なし、diff --check成功。
- HEAD759e24dのまま未commit/未push。次は公開ModIntの+=/-=/*=/比較・前後置増減・単項minus・free演算子・pow/inv/除算を、全UInt32法と元の負指数APIの純粋仕様・停止・時間/領域へ接続する。ModIntMathのaddWide/subWide等とPowModを再利用できる。global initの階乗不変条件/Cのbinomial仕様と計算量、元ファイル全体の公開header/TOML/test/doc切替・legacy削除/全件all/独立kernel監査、137原本の再公開、実push→CI20分も未了。局所の74件をwhole-tree all成功としない。

- 2026-11-17 続き（前ターンはCtor/Setと基本取得14補題の実進捗）: ModIntMathにWord32還元/add/sub/mulの純粋モデルとNat対応を追加。x+yとx+m-yの64 bit中間値、UInt32×UInt32の64 bit積の無桁あふれ、還元後uint32_t変換の値保存を証明。mの範囲を2^31へ狭めず全UInt32で扱う。increment/decrement/negateの値と負号の加法的逆も追加。固定ArithmeticFrameは224 bit、calleeBits≤224を含む448 bit上界も示す。現在Mathは32補題、build成功（arithmetic_space_math.log/session29585終了0）。Frameはモデルの固定scalarデータenvelopeでCppheap/lifetimeやLean stackの証明ではない。
- tests/lean/modint_arithmetic_contract.leanで原本fresh生成へ26補題を接続：複合+=/-=/*=、free+/-/*、前後置++/--、==/!=、単項minus。結果・更新self・後置の旧値・正規化範囲・停止・exact ticksを示す。複合/前置/比較は1、free/後置/負号は2 tick。受け手と右辺が同じ値のケースも前提から排除しない。tests/test_modint_arithmetic_model.pyをsupportへ追加。2検査成功（arithmetic_final.log/session55994終了0）：fresh 26補題とnativeASan/UBSan/Lean/Pythonの比較。7法にm=4294967295/4294967294を含み、self+=self/self-=self/self*=self、前後置の値/更新、比較、負号を確認。元のC++は今回変更していない。
- 追加nativeでクラス単項minusをNeg(Class)へ落とす未対応を検出。Clangで解決済みのmember/free宣言IDを使って+/-/!/~をcall_sigへ接続し、operandは一度だけ評価する。const member/可変参照引数なしfree/参照でない返値/値parameterのみのclassに限定し、未解決選択・非const・参照返却・型parameter classは拒否。tests/test_lean_model_class_unary.pyの3件成功（class_unary.log/session93969終了0）。member/freeが異なる意味になる例、mutable-reference make(count)を受け手にして一度だけの評価、拒否4ケースを含む。原本bugではないのでfixes.mdへ追記しない。
- comparisonのWord等値とNat等値のdecideはrflで等しいとは限らず、==はUInt32.toNat_injによるsimp、!=は等値の場合分けで接続した。最終26補題の診断compileも終了0（arithmetic_proof_final.log/session50825）、fresh正式検査は上記arithmetic_final.log。
- 共有77件全成功（all_unary_final.log/session34503終了0）、support27件成功（support_unary_final.log/session49083終了0）、52登録モデル再生成一致（models_unary_final.log/session46749終了0）、diff --check成功。processは全て終了。新しいMath/fixtureは全件all/独立kernel監査へまだ反映・検査していない。HEAD759e24dのまま、今回までのModInt準備は未commit/未push。
- 次はinv/pow/divisionの公開関数の値・停止・log時間（負指数は|n|とm両方）/領域をprivate pow_nonnegative/PowModから導き、IOのtyped opaque契約をModInt自身の正規化へ接続する。原本streamのllはint64_t aliasのため、このGCC/LP64でfresh source tagはlong。Native440 IOは前ターンまでに検査済みだがModInt自身のstream proofは未了。global initの階乗不変条件/Cのbinomial仕様と計算量、元ファイル全体の公開header/TOML/test/doc切替・legacy削除/全件all/独立kernel監査、137原本の再公開と実push→CI20分も未了。

- 2026-11-17 続き（前ターンは算術26補題と77共有検査の実進捗）: ModIntMathへsignedPowerResidue、Fermatの純粋IsPrime/逆元法則を使うinverse_residue_unit/quotient_residue_unit、非零正規値の任意冪の剰余非零を追加。Fermatの旧statement証明はimportせず、既存Proofs.Fermatの純粋定理だけを再利用。Mathは35補題、正常build（prime_power_math_final.log、signed_power_math.log/session52615終了0）。
- tests/lean/modint_power_contract.leanは最終25補題。helperから公開inv/非負pow/負pow（LLONG_MIN）/複合・自由除算の結果・範囲・停止・exact ticksを導いた。inv=4+bw(m-2)、pow非負=4+bw(n)、pow負=8+bw(abs n)+bw(m-2)、/=6+bw(m-2)、free /=7+bw(m-2)。素数法かつ正規非零値の逆元/商/負冪の逆数法則を証明。零のinvと負powはnone、0^0を含む非負powは通常仕様。signedPowerResidueへの全域（Cpp signed64範囲と負時非零）の一致、10*(1+log2(abs n+1)+log2m)の仕事量上界、inv≤5+log2m/free div≤8+log2mを示す。
- exact ticksの足し算をsimp only(add_assoc/comm)だけでは定数まで正規化できないため、クロック等式をomegaで先に固定してrwする。check(decide(value.x≠0))はBool=trueの明示等式でrwしてからOption.bindへchangeする。Nat.zero_powはこのimportでは0<exponentを要求。NatAbsとtoNatの等式をlog2内部に使うときはomega任せにせずrwする。これらはproofの調整で原本不具合ではない。
- 公開CallerFrameは5×UInt32+2×UInt64=288 bit、caller2個+loop3×UInt64の選んだモデル作業データは768 bit以下。Cppheap/lifetime/Leanstack/原子的演算の内部は除外した尺度。全source-width前提はCppの入力範囲条件として保持する。
- tests/lean/modint_stream_contract.leanを新設して同じfresh canonical classへ連結し、ModInt自身のIO7補題を証明。source readはlong（元ll=int64_tのGCC/LP64 desugared型）、writeはunsigned_int。読み取り値の正規化、返却stream=更新stream、read終了+1tick/write終了tick、primitive noneならwrapperもnone。書式/locale/例外/費用/領域のopaque契約を具体化して誤魔化さない。
- test_modint_power_model.pyの正式検査はPowModとModIntMathをimportし、上記25+7補題を原本classのfresh生成へ連結する。実行比較は5素数法のpowに加えinv、自己/=、free/複合divの境界を同じdriverへ追加。正式2検査成功（public_power_all_final.log/session77853終了0）。この同一CPP/Lean/Python driverで原本APIを保って検査し、public headerはまだ変更していない。
- 原本IOの440結果のnative回帰も成功（stream_public_contract_native.log/session35328終了0）、support27件成功（support_public_power.log/session89682終了0）。今回translator/Preludeは変更なしなので、前ターンの77件/52モデル一致を現在の全件all成功へ置き換えず保持する。新Math/Pow/IOは通常Leanで確認したが、全件all/独立kernel監査は未了。検査processは全て終了。
- HEAD759e24dのまま未commit/未push。次は原本のglobal initの階乗不変条件/Cのbinomial仕様と計算量へ進む。MAX_FAC=20000003を縮小しない。具体的998244353の素数性は有限ループで998m個の割り算をdecideせず、効率的な証明/証明書を使う。元ファイル全体の公開header/TOML/test/doc切替・legacy削除/全件all/独立kernel監査、137原本の再公開と実push→CI20分も未了。部分証明でpushしない。

- 2026-11-17 続き（global階乗表/Cの実証明）: 新規`Proofs/Cpp/Lib/PrimeCertificate.lean`は4定理。oddChecksの深さ14平衡木で奇数3..32769の非整除を通常decideで検査し、平方根の補題からFermat.IsPrime 998244353を証明。Mathlibの重いLucasモジュールは追加buildせず、native_decide/sorry/新公理はない。通常build約4秒（prime_certificate_final.log/session76217終了0）。`ModIntFactorial.lean`は7定理で階乗のcoprime/非零、分母の非零、階乗商=n.choose kの剰余、固定素数を提供。Choose.Basicをimportしbuild正常（factorial_math.log/session7900終了0）。両moduleをProofs.leanとsupportへ登録。
- `tests/lean/modint_globals_contract.lean`は20定理。元initとrfl一致するinitModel（端点は変数）を使い、全k<Nの階乗表と長さ保持、2+4(N-1) tickを不変条件で証明。元のinitializeGlobalsとrfl一致するinitialModelでreplicate N zeroと1+2N tickを証明。N=20000003のままで評価しない。時計の大きな算術をomegaで十進定数へ直すとkernel deep recursionになったが、式のまま等式で移すと通る。mvcgenへ原本の閉じた巨大rangeを直接渡す方式は採らず、資源上限も増やさない。
- TableRepからC(n,k)が40 tickでn.choose k mod 998244353を返し、表を保持することを証明（0≤k≤n<N）。元entry pointのstartup→init→Cとinit→Cも接続。選んだ表データ32N bit、変数Nについて初期化時間O(N)の上界を追加。Cppheap/lifetime/Leanstackは対象外。
- `tests/imports/original_modint_factorial.cpp`と境界unittestの追加1件は原本の全20,000,003要素をASan/UBSan付きで独立整数剰余と比較し、末尾を含むCの端/対称性/Pascal関係を確認。全3境界検査成功（factorial_native_final.log/session53613終了0）。新たな原本bugではなくfixes追記なし。support27件成功（support_factorial_final.log/session32673終了0）。
- source監査が#を禁止するためglobal配列生成を#[]からArray.emptyへ変更（verifier/lean_translate.pyの1箇所）。fixtureも同じ変更。initial_specの初期条件にrflのconjを明示して修正。固定primeの小規模回帰を追加。global正式6検査成功（globals_audit_syntax_fixed.log/session78247終了0）、その後下記lazy回帰を足して7件成功（globals_lazy_regressions.log/session5105終了0）。52登録lean_model再生成は全一致（models_array_empty_final.log/session30211終了0）。
- `.cache/wip/modint_restore/PublicModInt.hpp`は原本の全体からnamespace cpと必要標準include、std::修飾/int64_t,uint64_tを付けた自己完結候補（公開側はまだ変更していない）。m/型template/SFINAE/constexpr/負指数/global全APIを保つ。この候補をfresh翻訳しctor14+算術26+power25+IO7+global20等を連結したPublicModIntComplete.leanが通常コンパイル成功（public_candidate_proof.log/session2138終了0）。
- tools/audit_ratio.pyを参考に作ったignored scratch audit_candidate.pyで、上記候補のsource/axiom依存とfresh leanchecker、lean4export→nanodaを検査。5,897環境宣言/候補moduleの207 theorem（生成aux含む）を監査し、独立kernelは6,113宣言をエラーなしで検査（candidate_kernel.log/session64194終了0、kernel_audit/result.jsonに入力hash）。これは候補とその依存の開発監査であり、登録全件allの代用ではない。scratchのProofs/CppとFermat.*は通常build先へのsymlinkで、sourceは再監査する。
- 差分driverは巨大global配列を常に起動時に構築していたため、globalStateをOptionにして最初のuses_globals呼出しで初期化するよう改善。以前作ったclass objectは保持する。C++起動処理は元のままなので初期化失敗ならnative側で検査が失敗し、statelessだけのLean実行ではstartupを検査したとはしない。7 global回帰は2千万要素の未使用配列を構築せずstateless実行できること、初回global呼出し前後でBox objectを保持することも確認。
- full candidateの全call driverをm=7にするとCの固定mint=998244353返却をModInt<7>のobject配列へ格納しようとしてC++コンパイルが失敗。Harnessは同じclassの異なる非型実体を1driverへ格納する用途が未対応。m=998244353,T=long long,U=unsigned long longなら原本全体を保ったdriverで8出力のctor/get/freeadd/LLONG_MINpowと整数期待値が一致（public_candidate_diff_fixed.log/session73269終了0）。7等の別法は既存のclass-only/wrapper/native検査で維持し、公開時のdiff登録とこの制約は混同しない。
- HEAD759e24dのまま、未commit/未push。公開header/TOML/test/docを新方式へ切替、契約を本登録proof moduleへ移す、旧ModInt群/参照/statement登録削除、全件all/独立kernel監査と増分build予算、原本1ファイル完了後のpush→CI20分確認は未了。137原本全体の目標はactive、52/56登録lean_modelのまま。進捗だけでpushしない。
- 旧ModInt削除時の注意: ModIntCall/Exec/Pow/Ops/ComponentとGenerated/ModIntの他に、MonoidCallCore/MonoidCallCoreInt、VectorSumCall、XorshiftCallがModIntCall/Execをimportしている。前二者はs64_valid等の共通補題を使うため、ファイル名だけで全削除しない。既存Legacy*Coreへの分離方針と参照closureを確認してから、必要な共通補題を残して旧部品を外す。
- proof-securityの23回帰も成功（security_factorial_final.log/session70643終了0）。Array.emptyとlazy差分対応後の共有test_lean_model_*.pyは79件全成功（shared_lazy_final.log/session63647終了0）。検査processは全て終了。diff --checkも成功。次は上記公開候補を本登録へ切替し、既存tests/modint.cppのunsigned指数前提を元のsigned APIへ直して全API検査をつなぐ。

- 2026-11-17 続き（ModInt公開切替の実進捗）: library/modint/modint.hppを原本全体のcp namespace/std修飾版へ切替。型template/SFINAE、全27 public member/friendの署名/constexpr、aliases、負指数、fac/C/initとMAX_FAC=20000003を保持。source_declsで27宣言の正規化比較が一致（session12060終了0）。`modint.toml`をlean_model/Proofs.Cpp.Modint/Cpp/Gen/Modint.lean/Cpp/Modint.leanへ切替、全92個の手書き契約と生成auxを本proofへ接続。公開cppテストはsigned指数へ戻し、型別構築/IO/前後置/高法/全長階乗表を追加。docs/modint.mdも新仕様へ全面更新。
- 公開C++/ASan/UBSan/template-first include成功（public_cpp.log/session70071終了0）、公開source/model差分65出力成功（public_bridge.log/session9667終了0）。その後diff generatorのpow/invを値1だけから非自明な非零剰余へ変更し、全件gateで再検査する。公開cpp単体の手動sanitize実行も成功（public_native.log/session81022終了0）。
- 旧ModIntExec/Call/Pow/Ops/ComponentとGenerated/ModIntの6moduleを削除。必要な11汎用補題（u32/s64範囲、get_tail、exec_ret、prep4種）だけをLegacyScalarPrepareへ原文で移し、旧namespaceを互換に保持。ModInt固有program/アルゴリズム証明は残さない。MonoidCallCore/Int、VectorSumCall、XorshiftCallのimportを差替えて正常build（legacy_consumers_build.log/session50376終了0）。support/Proofs.leanを更新しregistryは56中53 lean_model。公開支援27検査も成功（public_support_switched.log/session1442終了0）。
- 全ソースをscreenした独立scratchのbuildと通常テスト用importの配布が成功（public_prepare.log/session65364終了0）。旧artifactに依存しない1556 jobsのbuild。公開環境のdumpはpublic_environment.jsonl/session18654終了0（約1.2GBのため台帳確認では行ごとにhash/依存だけ保存して処理）。
- statements.jsonの変更を確認して更新。旧ModIntComponentの34rootを除去し、新公開moduleの197root（生成equation/congr_simp含む）を追加。共通宣言のhash変更はbitWidth.eq_1の1個だけで、旧IsPrime→新Modintへ自動生成所有moduleが変わったもの。kind/type/levels/body/unsafeは旧dumpと全一致を確認。関係ない既存宣言は変更なし（contract_review.json/log、session63657終了0）。台帳を無条件に全更新したわけではない。
- 新旧public proof閉包を同じ4threads、各project artifactなし、同じ固定Mathlib/toolchainキャッシュで比較した。旧100 project modules→新10。手順/source hashes/環境/コマンド/実測はignored benchmarks/local/modint-port-build/{before,after}.log,result.jsonに保存（measure_port.log/session67983終了0）。これはproof閉包の比較で全件cold CI時間の測定ではない。git check-ignoreで除外を確認。
- experiments_statusはModIntのAPI制限違反を除去し、全件検証中・未pushと記録。verification_inventoryの同原本rowへ生成/証明/公開テストのevidenceを追加したが、全件gateとpush/CI前なのでstatusは未完了のまま。library3原本は別途確認が必要として全137件の範囲を保持する。
- 現在の全件gate: `PROOF_BUILD_THREADS=4 ELAN_HOME=... python3 tools/check_public.py --mode all --jobs 4 --timeout-seconds 7200` が public_all.log / session8700 で稼働中。ローカル逐次群のためCI20分とは別の時間枠（git_workflow記載）。同じhandleで結果を確認し、観測timeoutだけで再起動しない。公開check allと独立kernel監査、増分の解釈、機密検査/最終diff/commit、原本1ファイル単位のpush手動承認・対象SHAのCI20分・配布物確認は未了。HEAD759e24dのまま、今回まで未commit/未push。目標全137原本の移行/再公開はactive。

- 2026-11-18 継続: 全件gate session8700は生存をwrite_stdinで確認済み。public_all.logの成功タスクは現在187/328、失敗なし。コードは固定したまま旧generic layout/caller回帰を実行中で、全件成功・最終audit・commit/pushはまだ。bridge:modintは更新後の非自明なpow/invケースを含め成功。機密パターン検査では変更/新規58ファイルにprivate key/tokenの候補なし、diff --check成功。次unitのread-only調査メモは.cache/wip/modint_restore/next_dynamic_notes.md（static m/階乗cache/C、namespace衝突等）に保存し、原本の未修正疑義を修正済みとは扱っていない。観測だけでsession8700を再起動しない。

- 2026-11-18 続き: public_all.log/session8700の全328タスク（C++/bridge/support）が全成功。最終auditもsource build/Mathlib coverage、公開root/型/定義閉包、公理依存を通過（46,412依存宣言、869外部module、project 34,151宣言/7,798export root）。現在同じsession8700で304 moduleのkernel replayを実行中。監査全体/独立kernel/全件gateの最終終了コードはまだ確認していない。プロセスはwrite_stdinで生存確認、再起動不要。コードは固定中。
- 配布物も.tools不要の公式package_headers→check_header_packageで検査済み。.cache/wip/modint_restore/library-hpp.zipは56個の.hppだけを含み、archiveだけで全ヘッダの個別/一括compileが成功（header_package.log/session27372終了0）。main pushのverify-shard/verify-audit両成功後だけrelease-headersが走るworkflowも確認。
- 次のDynamicModInt用の分離試作を/tmp/dynamic-modint-port-draftに作り、.cache/wip/dynamic_modint_port_draftへ保存。mainのverifier/Lean/CPPは変更していない。static class scalarのout-of-line literal初期化、宣言ID正規化、状態付きmethod/constructorとctor経由callerへの状態伝播を試作。小さなWordのC++ASan/UBSanとfresh Leanが7,6,0,5で一致し、ctor/factoryを含む版は7,6,0,5,4で一致。ctor_run/reduce_runの2補題もcompile成功。StaticState*.hpp/.lean/.cpp、lean_ctor_run.log、comparison_passed/ctor_comparison_passed.txtを保存。試作は未merge、TODOに評価順/alias/static初期化順/local cache/namespace/global-state名の衝突等の未対応を明記。公開API全体の移植とは扱わない。main変換器にはまだ取り込まない。
- DynamicModInt原本を変更せずnative反例8ケースを実行（BugsBefore.cpp/bugs_before.json）。m=7で-7→7（期待0）、signed128(-1)→4294967295（期待6）。素数m=4294967291で(m-1)+10→4（期待9）、0-(m-1)→6（期待1）。pow(INT64_MIN)はUBSan終了1。factorial(4)はm=7→11変更後も3（期待2）、factorial_inv(2)はm=1000000007→998244353変更後も500000004（期待499122177）。m=7のfactorial_inv(0)は内部の過大な先行構築でassert終了-6（期待1）。これらは未修正で、直したときに原本bugとしてfixesへ追記する。前提を狭めて回避しない。証拠と原本source hashは分離draftに保存。
- ModInt公開移植の最終audit後に、必要なら共通依存ready状態から新規exclusive moduleの追加buildも測る（既存benchはbefore/afterのpublic proof閉包比較で、全件CIの増分とは呼ばない）。台帳/進捗の最終反映、機密/差分確認とcommit/push承認、該当SHAのCI20分/リリース確認は未了。goal全体は全137原本/全部品のままでactive。

- 2026-11-18 継続: ModInt全件gateの304 moduleのleanchecker再生が成功。輸出coverage確認も成功し、exporter自身が省く189宣言を直接probeで確認した。session8700は同じ実行のnanoda段階で稼働中。inventoryの137原本coverage/hash検査も成功。最終出口は未確認。
- `.cache/wip/dynamic_modint_port_draft/candidate/modint/dynamic_modint.hpp` に隔離して原本修正候補を作成。負倍数、有効な128 bitの符号、大きい法の加減算、最小負冪、安全な入力一時変数、法変更時の両cache更新、小さい法での逆階乗の先行構築範囲を修正。旧原本で再現した8件をASan/UBSanで照合し成功。CacheCheck.cppは小さい素数で全有効CをPascal表と比較し、法の繰り返し変更・100000境界・stream初回抽出失敗も確認した。ModIntの監査対象は固定し、実験原本・fixesはまだ変更していない。候補を原本へ反映するときに修正表も更新する。
- 同じ隔離変換器では関数内の定数ゼロ/空vectorで始まるstaticを明示状態へ追加し、class vector要素のcopy時のClang型aliasを確認した。候補全体からfactorial/factorial_inv/C込みでfresh生成・Lean compile成功（session1488終了0）。長さを縮めず、法7→11変更をまたぐfactorial_invとCのcpp/lean出力4,0,6,10が一致（session14664/49884終了0）。C++の法変更とLeanの状態更新はdriverで実行。独立した小規模境界・cache検査は上記の通り。実装本体へはまだ未反映。
- `DynamicFullContracts.lean`は全候補fresh生成に、算術の値/状態/時計、既存pow_modとのhelper一致、逆階乗の伸長不変条件とCのcache値からの正しさ等を連結してcompile成功（session92151終了0）。残りはglobal名衝突を防ぐproduction設計、aliasと評価順の厳密な監査、生成cache関数の一般の保存/停止/費用の証明、全原本API対応と公開切替。候補の限定検査を全件gate成功とは区別する。

- ModIntの全件gate session8700は終了0。全56部品と328検査、固定仕様・公理依存、304 module再生、独立kernel 44,111宣言を確認した。実測ログはignored .cache/wip/modint_restore/public_all.log。配布ZIPの検査と原本137件の台帳hash検査も成功。ローカル台帳だけを更新し、push後のCI20分と配布は未確認。
- ModInt固有artifactのみを隔離して、同じ4スレッド・共通依存がビルド済みの条件で増分を新旧測定した。測定対象と時間はgit管理外のbenchmarks/local/modint-port-build/incremental.jsonとログに保存した。測定がカバーするのは部品の証明のみ。

- ModIntの公開切替をローカルcommit `8d99c33b8e69815919d90e0c9902875111e7db39` に保存した。変更62パスの機密パターンとstage差分を確認。origin/mainの追跡refは7e378fd、mainは91commit先行しており、ModIntより前の複数原本の作業を含むため、そのHEADを原本単位のpushとして実行していない。push単位を組み直す場合は対象の祖先含む全差分を照合し、当該先端の全件検証を完了してから手動承認を求める。CI20分とrelease更新はまだ未確認。
- そのコミット後、DynamicModIntのC++修正を実験原本へ反映。修正表に5行を追加し、`tests/test_original_dynamic_modint.py` をsupportへ登録。テストは原本・template先行includeをASan/UBSanとpattern初期化で検査し、終了0（session33067）。宣言45件を原本から再抽出、137件coverage/hashも通過。原本の状態は修正済・native検査済で、現行公開DynamicModInt・変換器・Lean登録は未切替。隔離モデルは実験原本と同じ修正を含む。これ以降のDynamicModInt変更にModIntの完了済み全件gateを流用しない。

- 2026-11-18 継続（DynamicModIntの本番生成）: 隔離試作のうち、ゼロ/空std::vectorで始まる非template自由関数の局所staticと、非templateクラスの範囲内リテラル付きUInt32静的データを本番変換器へ導入。宣言IDで状態を識別し、静的データの宣言・定義IDを統合。状態付きコンストラクタの値・状態とmethod callerへの伝播も対応。生成の接尾辞は宣言名から決定する。名前空間globalだけの既存形式はそのまま。参照が静的スカラーとaliasし得る形、オブジェクト式で修飾した静的アクセス、動的初期化、複数の状態付き呼出し等を拒否。vectorのコピー元のvalue_typeはcanonical型が同一の場合に限り解決。
- 原本の単項負号/複合除算を、静的値の読み取りやinvの結果を局所変数にした順序明示形にした。登録済み原本テストはASan/UBSan実行と、原本全体からのfresh Lean生成・法7→11をまたぐ逆階乗とCの実行照合の2件とも成功（production_contract_tests.log/session41217終了0）。グローバル/局所staticの差分実行と拒否11件成功（production_state_tests.log/session93089終了0）。既存公開モデル53件は再生成時にbyte一致（production_model_regen.log/session49187終了0）、support27件成功、CI shard構成、inventoryの原本137件/hash、diff --checkを確認。全件公開gateの再実行ではない。
- `Proofs/Cpp/Lib/DynamicModIntFactorial.lean` を正式登録。逆階乗表の伸長端点、1要素追加の単元不変条件、2つの逆元cacheからの二項係数を証明。fresh生成に連結する `tests/lean/dynamic_modint_contract.lean` は初期状態、複合加減乗算の返値/状態/時計、既存pow_modとの一致、Cの呼出し順を確認。各cache関数のループ不変条件/停止/費用とCの定理への接続は次段階。静的ModIntのcp::Cと動的版Cを含む公開ヘッダ共存、公開登録、旧証明撤去、全件gateも未了。現在のDynamicModInt差分は未コミット・未push。検証済みModInt commitは8d99c33のまま。

- 2026-11-18 継続（DynamicModInt通常階乗の全入力証明）: 原本の通常階乗のループを、既に読み取った法と既存の階乗表だけを使う固定幅計算へ書き換えた。正規化した添字と前の剰余の積を64 bitで還元し、元の状態・API・添字範囲を保つ。法変更で0!を1に戻す。旧原本の障害修正から独立した証明向け書換えなのでfixesへの追加なし。
- `tests/lean/dynamic_factorial_growth.lean` で本番変換器がfresh生成した `cp.factorial` と `factorialModel` の等価性を証明（`factorial_model_eq`）。`factorial_growth_spec` は配列のprefixを添字ごとに伸ばし、2 tick/要素で全限界まで反復する。resize前のprefixを保持する補題と法変更時の初項の補題を使い、`factorial_spec` を原本 `cp.factorial` へ接続。前提は32 bit符号付きの非負添字、法≥2、現在の法とmarkerが一致する場合の正しい非空表。結果はn! mod mで、現在の法・逆階乗表・逆階乗markerを保持し、自身の表を検証済みにする。サイズ上界max(旧長,max(100000,n+1))、時間上界5+3*max(100000,n+1) tick。命中時は1 tickで全状態を保持する（`factorial_hit_run`）。
- 原本fresh生成のLean証明検査と実行検査を分離し、mvcgenの警告をnative比較出力へ含めない。ASan/UBSan・fresh Lean証明・法切替の生成モデル実行を含む既存2テストが成功（factorial_full_tests.log/session35482終了0）。原本inventory 45宣言/全137件のhash lint（session27247終了0）とdiff --check成功。今回の通常階乗以外の公開登録や全件gateは未了。
- 次は逆階乗ループ全体の状態・値と費用の証明。既存の `inverse_factorial_step` は1要素の純粋補題であり、ループの全体証明を代替しない。通常階乗と同様、定義等価な有限ループにして先行キャッシュの法一致を不変条件とする。指数計算は既存のPowMod仕様と接続できる。両cacheの全体証明をCの既存 `combination_eq` へつなぎ、公開API/名前の共存と旧方式整理へ進む。commit8d99c33後のDynamicModInt作業は未コミット・未push。

- 2026-11-18 継続（DynamicModInt逆階乗と組合せの全入力証明）: 原本の二分累乗を法を明示する内部static関数へ取り出し、クラスのprivate helperと逆階乗表の更新で共用。逆階乗は法未満の添字のFermat冪を表の前項に掛ける。既存の素数法・分母非零の前提で演算は同じ。ループ内の読み取り専用引数は局所値にして、現行変換器が添字を変更し得る引数と判断しないようにした。freshモデルの逆階乗は `Cpp.range`。通常階乗と逆階乗の配列伸長は `resize_retains_prefix` を共用。
- `tests/lean/dynamic_inverse_growth.lean` は既存PowModから内部累乗の剰余と停止を導く。逆階乗prefixの単元条件、伸長ループの正しさ（1要素あたり4+bitWidth(m-2) tick）、生成された `factorial_inv` とモデルの一致、リセット/伸長/命中を含む `inverse_factorial_spec` と命中の1 tickを証明。法≥2の素数、nは非負int、n<m、法marker一致時のcache不変条件が前提。生成関数の費用と表長の上界を付けた。
- `tests/lean/dynamic_combination.lean` は両cacheの全入力定理を `combination_eq` に接続。 `combination_run` は0≤k≤n、分母側kとn-kが素数法未満の全添字を扱い、n<mへの制限は不要。二項係数mod m、両cache不変条件、法保存、処理時間の上界を示す。原本の公開側への移行、クラス全演算の個別契約を公開証明へ組み込むこと、既存modintのCとの名前共存、全件gateとpush/CI20分確認は残る。
- キャッシュ命中のみの `combination_hit_run` は8 tickで全状態を保持。ASan/UBSan、原本全体のfresh生成への全契約接続、法変更をまたぐLean実行を含む2検査が最終版で成功（combination_full_tests.log/session33970終了0）。原本44宣言の再走査、全137原本の台帳・hash検査も成功（session81805終了0）。DynamicModInt差分は未コミット・未push。

- 2026-11-18 継続（DynamicModInt公開登録）: 正負の冪・逆元・除算、符号付き/符号なしの構築とset、増減と算術・比較、標準ストリームを原本由来モデルに接続。二分累乗とキャッシュの純粋仕様をまとめた公開証明は `Proofs/Cpp/DynamicModint.lean`、生成物は `Proofs/Cpp/Gen/DynamicModint.lean`。静的な法と二つの階乗キャッシュ、クラスの全入口を公開ヘッダへ戻した。静的版 `cp::C` と併用できるよう動的版を `cp::dynamic_modint::C` とした。登録で `cp` 直下の子名前空間の通常関数を扱い、AST IDで解決する。旧 `DModInt` の証明・生成物を除いた。登録56件中54件がlean_model。現行の旧方式2件はrolling_hashとmonoid_lazy。
- 公開ヘッダからの再生成一致、差分88結果、公開および原本のASan/UBSan、全登録のテンプレート先行include、別翻訳単位での共有法/キャッシュ、ヘッダ配布ZIP、原本137件の台帳、変換器の状態回帰12件を個別確認。共有依存をビルド済みにした増分では旧専用2モジュールから新専用3モジュールへ移行。計測方法と実測値はignored `benchmarks/local/dynamic-modint-port-build/result.json`。最初の証明台帳再生成で3つの既存eq_1の所有moduleだけが動いた。公開証明の集約importを既存利用元の後ろに置き、既存の宣言所有順を維持した。
- 台帳再生成は roots 4519→4528、既存名のhash変更0。全件gateは `PROOF_BUILD_THREADS=4 ELAN_HOME=... python3 tools/check_public.py --mode all --jobs 4 --timeout-seconds 7200`（session96501、`.cache/wip/dynamic_modint_port_draft/public_all.log`）。gateと独立kernelを確認してstatusを更新する。HEADは8d99c33、今回のファイルは未コミット・未push。origin/mainまでの複数原本を一括pushしない。実CI20分と配布更新は未確認。
- rolling_hashの分離試作はignored `.cache/wip/rolling_hash_port_draft/`。原本の `{1,-1}` に対する `{-1}` の末尾照合とmatchが両クラスで失敗し、区間hashは2305843009213693950、単体hashは7だった。負値を64 bit unsignedに変換する前にM61を加える試作は32 bit有符号/無符号の境界・全16基数・全区間・高位byteのASan/UBSan回帰を通過。Horner.leanに連結・区間切出しの純粋補題を保存。std::stringの読み取りをcharの配列に対応させる局所試作では、変換で配列内容が保存され、長さnのとき1+3n tickで停止する定理が通った。原本と公開ヘッダはまだ変更していない。

- 2026-11-18 継続（全件監査の短縮）: DynamicModInt候補の旧監査経路で台帳照合・許可公理照合と新規3モジュールのLean再生を通過。書き出した同じ閉包に固定nanodaを実行し44,229宣言を検査した（`public-nanoda.log`）。全件gateの4並列実行は旧monoid_lazy関連のレイアウト回帰2件のexportが120秒に達して終了。テスト間の競合を減らした2並列の再実行は `public_all_jobs2.log`（session46024）。全件gateとpushはまだ完了していない。
- `verification/InspectEnvironment.lean` が検査用に型・本体を出力する対象を台帳と許可公理の照合に必要な宣言へ絞る。全46,533宣言の依存関係・所有・unsafe属性と、残す型・本体を旧出力と全行比較した。詳細欠落、型と定義の変更を負例で検査した。再生記録がない場合に `verification/ReplayProject.lean` で全project宣言を監査済み依存の環境へ再生し、未監査モジュールと不正な証明項を拒否する。監査回帰24件成功。別scratchでビルドcacheあり・再生記録なしの本番監査を完走（`cold_audit_production.log`、session71021終了0）。Lean再生36,958宣言、閉包の独立kernel検査44,229宣言。環境・計測はignored `benchmarks/local/dynamic-modint-port-build/audit-inspection.json`。push後CIの所要時間は未確認。
- rolling_hashの続きは分離試作で、両クラスの文字列と整数列API、全16基数のフラットな表を実装し、原本修正案とのASan/UBSan差分とfresh生成Leanのコンパイルを通過。M61乗算の4M61未満の生値上界、符号付き要素の正規化、生成されたhash_allの全入力証明を追加。共通の区間hash補助関数で積を正規化してから差を取り、ASan/UBSanの比較を再確認。 `IntervalReducedProofs.lean` は正しい前計算表を仮定した `SimpleRollingHash.hash(l,r)` の値と停止を4 tickで証明。 `TableProofs.lean` の行不変条件と `BuildProofs.lean` の `simple_build_spec` を組み合わせ、生成された単一基数の前計算が長さn+1の両表を作り、3+9n tickで完了する証明が通った（`flat_build.log`、session27133終了0）。照合ループ、公開構築子と文字列オーバーロードへの接続、複数基数全体の定理は残る。
- 2026-11-18 継続（rolling_hash複数基数）: 分離試作の `MultiBuildProofs.lean` で全16基数の選択、基数1行のハッシュと冪の構築、行外の保持を証明。 `RollingRowsProofs.lean` の `rolling_init_vec_spec` は (0≤s≤16) の整数列構築子について、幅 (s(n+1)) の両表の全行の内容と (1+2s(n+1)+s(3+7n)) tick の終了を証明。局所添字を渡して生成ループを有限の `Cpp.range` にした。負のstrengthでも原本の構築子と同じく行を作らず、保存するstrengthはそのまま。 `MultiIntervalProofs.lean` の `rolling_slice_run` は表の各基数の区間ハッシュを4 tickで証明。最新モデルと全証明の連結、原本修正案との最新ASan/UBSan差分が成功（session66259, 77979終了0）。公開ハッシュベクトルと各種照合、文字列構築の接続は次段階。動的modintの全件gate session46024は旧テンプレート回帰を越え、残りの旧IR共有検査を継続している。
- 2026-11-18 継続（rolling_hashの探索）: 分離試作の `HashVectorProofs.lean` が公開区間ハッシュの全基数の値と1+7s tick、`MultiHashAllProofs.lean` が検索対象の全基数の値と1+2s+s(3+5m) tickを証明。 `MatchProofs.lean` が最初の不一致で打ち切る比較、`BoundaryMatchProofs.lean` が配列の接頭辞・接尾辞照合、`StringSourceProofs.lean` が文字列から文字配列への変換を証明した（session3918終了0）。照合の仕様はハッシュの一致。
- `SearchProofs.lean` の `search_candidates_spec` は任意の候補順について最初の一致を返すことと候補列の長さに基づく時間上界を証明する。生成モデルの通常探索と指定順探索へ接続した `NormalSearchProofs.lean` と `CustomSearchProofs.lean` が成功（`flat_custom_search_final.log`、session42002終了0）。指定順探索の添字条件は到達する候補に限り、最初の一致より後ろの添字は参照しない。通常探索を有限の `Cpp.range` に変更した最新C++試作も既存のASan/UBSan付き原本比較に合格（session35419終了0）。次は単一基数向け `SimpleSearchProofs.lean` の比較を同じ探索定理に接続し、文字列オーバーロードと構築子を含む公開入口を網羅する。ここまでのrolling_hash差分は `.cache/wip/rolling_hash_port_draft/` のみ。
- 単一基数の `SimpleSearchProofs.lean` も、生成された区間ハッシュと検索対象のハッシュを4 tickで比較する定理および通常探索の最初の一致と時間上界まで接続した（`flat_simple_normal.log`、session48020終了0）。このクラスの指定候補探索と接頭辞・接尾辞が次段階。DynamicModInt候補の2並列全件検証はsession46024の生存を確認し、旧方式のgeneric-family回帰を実行中。完了とpushは未確認。
- 2026-11-18 継続（rolling_hash公開入口の分離検証）: `SimpleCustomProofs.lean` と `SimpleBoundaryProofs.lean` で単一基数の指定順探索と接頭辞・接尾辞を証明。 `SimpleConstructors.lean` は単一基数の整数列/文字列構築子を累積hashと冪表へつなぎ、`RollingStringConstructor.lean` は複数基数の文字列構築と負strength（表を作らない）の両構築子を証明。 `PublicQueryProofs.lean` は文字列変換と整数列/文字列の全照合overloadを各証明済み本体へ接続。 `PublicHashProofs.lean` は `hash(a)` の両版と、有効な添字とnposが異なることを証明。全連結試作 `FlatPublicAll.lean` が終了0（`flat_public_all_final.log`、session93817）。
- C++試作で分離した照合補助をprivateにし、文字列変換をinlineにした。生成Leanは直前版とbyte一致。template先行includeを含む2翻訳単位のASan/UBSan実行、全16基数のsigned/unsigned charとshort、boolを加えた原本差分が成功。長さとcharの数値を読む独立試作の差分harnessは、文字列の構築/照合118件でC++とLeanが一致（`string_diff_draft.log`）。部分文字列、resize、添字代入を拒否する変換器試作の回帰4件も成功。文字列はネイティブchar値の配列として扱う。
- rolling_hashの以上はignored `.cache/wip/rolling_hash_port_draft/`。本番ではこの試作を登録し、元の `rh_in` 内の宣言、範囲前提、追加領域、旧部分公開の `RollingHash<int>` との表記差を確認してから台帳・原本修正・旧証明整理・全件検証を進める。DynamicModIntの全件gate session46024は旧generic-family回帰中で、305件以上成功。push後のCI20分・配布更新は未確認。
- 2026-11-18 継続（DynamicModInt全件検証）: session46024は `public_all_jobs2.log` の `public checks passed for 56 component(s): all` で完了。Lean再生・公理照合と、独立カーネルの44,229宣言を検査した。ローカルの公開登録を検証済みに更新。push後のCI20分・配布更新は未確認。
- 2026-11-18 継続（rolling_hashの公開API互換）: 分離試作 `OriginalSurfaceDraft.hpp` は `cp::RollingHash<T>` を従来どおり単一基数・スカラーの戻り値で保持し、単一基数の本体を共有する。元の複数基数APIは `cp::rolling_hash::RollingHash`（`cp::MultiRollingHash` の型alias）、単一基数APIは `cp::SimpleRollingHash`。元の `rh_in` の定数、基数のC配列、mul/mod、文字列変換も `cp::rh_in` に保持。変換器試作は名前空間の定数・型aliasを扱い、固定長の全要素をリテラルで初期化したconstexpr配列を読み取り専用で翻訳する。読み取り専用の回帰8件が成功。
- 旧公開クラスの生成構築子・区間/接頭辞hashを新証明へ接続し、基数表を用いた生成モデルと証明の分離ビルドが終了0（`split_candidate_build.log`、session27721）。文字列と旧公開ラッパー、rh_inを含むC++/Lean差分124件が一致（`original_surface_diff.log`）。旧公開テストの変更なしの再実行、双方のAPI共存テストのASan/UBSan、テンプレート先行での全56ヘッダの結合コンパイルも終了0（session29375）。以上はignored `.cache/wip/rolling_hash_port_draft/`。本番のファイル移動、変換器と部品登録、原本・台帳、同一条件でのビルド増分、旧証明整理と全件gateが残る。
- 2026-11-18 継続（ローカルコミット）: DynamicModInt移行と全件監査短縮を `9bd588033a38b54f219c6c71a93a925440377ad8` に保存。32パスのステージ差分と機密パターンを確認。origin/mainは7e378fd、mainは92commit先行して複数原本を含むため、このHEADを原本1ファイル分としてpushしていない。
- 2026-11-18 継続（rolling_hash本番登録）: `library/string/rolling_hash.hpp` を両クラス・全16基数・全照合overload・互換ラッパー・`cp::rh_in` の基数表へ切替。原本も負の符号付き要素を正規化し、修正表と80宣言を再抽出した台帳を更新。 `Proofs/Cpp/Gen/RollingHash.lean`、`Proofs/Cpp/RollingHash.lean`、差分ケース・読み取り専用文字列/constexpr配列の回帰を登録し、旧RollingHash専用7モジュールを削除。Leanの配列リテラル `#[]` はソース監査で拒否されたので、既存の `List.toArray` 生成規則に合わせた。監査設定の変更なしで両ソースを確認。
- 部品ビルド、AST/モデル再生成、C++とLean差分145件、登録CPP/ASan/UBSan/テンプレート先行include、原本修正回帰、変換器回帰8件、原本137件の台帳検査が成功。新旧の増分は `benchmarks/local/rolling-hash-port-build/` に保存。最終台帳はroots4528→4835、既存名の変更0。全件gateは最終版の増分測定後に同じsession53385で開始し、`.cache/wip/rolling_hash_port_draft/public_all_rolling_final.log` に出力する。rolling_hash差分は未コミット・未push。登録56件中55件がlean_modelで、残りの旧公開登録はmonoid_lazy。
- 次のmonoid_lazyは `.cache/wip/monoid_lazy_lean_model/` で検討開始。現行公開ヘッダのfresh生成はnested classで拒否。原本の4ファミリーの型を一意の補助型へ展開し、元のメンバー型名をaliasとして保持する `flatten_draft.py` を保存。ここまで進めた変換の次の境界は整数に固定しない汎用 `apply<M>` における `x.x` の構造的メンバーアクセス。公開のmonoid_lazyは未編集。
- 2026-11-18 継続（monoid_lazy汎用更新）: ignored `.cache/wip/monoid_lazy_lean_model/` で、原本の4ファミリーを個別レコードに展開して元のメンバー型aliasを保持。原本の既定型は `ll = std::int64_t`。旧公開の既定 `long long` と両立させる入口は別途必要。極値の `min/max` は `using std::min/max` と非修飾呼出しでADLを維持し、原本の `numeric_limits` の整数・浮動小数分岐を保持。公開ヘッダは未編集。
- `translate_mixed.py` と `DependentMixedOperations.lean` は、構造的 `apply<M>` のメンバー読取り・加算・暗黙変換を型付きで分ける。代入版は三項演算子の共通型への変換を両枝に保持。 `RangeSet<double>.id().apply<long long>(2^53+1)` は元C++と同じ `2^53` に丸まる。区間和では `int*T` と `T*int` の異なる結果型、更新前の値を参照するオーバーロード代入、既知recordの依存fieldの書込みを扱う。操作の効果は抽象型の純粋な値変換の契約内。この試作を本番変換器や差分harnessにはまだ組み込んでいない。
- `MixedWithExamples.lean` は生成された全4種類のapply値・更新後receiver・1または2tick、加算・上書きのcompose、4極値のop/e、区間和の純粋モデルの結合と作用を確認（session23656終了0）。 `native_comparison.cpp` は原本と試作をASan/UBSanで比較し、既定型、ADL、整数・double、無操作の丸め、異種加算/乗算/代入型を確認（session37975終了0）。Leanの具体化は個別のrecordと実数変換を含め51、9007199254740992、7と、異種sumの24、22を確認。次は旧公開互換面、残りの構築子・合成定理、演算辞書を結び付けるC++/Lean差分harnessと全既存生成物の一致。
- rolling_hashの最終版増分は同じ共有依存を用いたfresh module測定で旧7モジュール25.903秒、現行2モジュール7.929秒。全件gate session53385は実行中で127件成功。CI20分とpushは未確認。
- 2026-11-18 継続（monoid_lazy入れ子の翻訳）: 分離試作 `.cache/wip/monoid_lazy_lean_model/translate_nested.py` で、C++の入れ子クラスを変更せずに型だけの公開クラステンプレートを翻訳。Clang ASTの短い型名を所属ファミリーに結び、4ファミリーの同名recordを区別する。型名のshadowing、衝突、外側のデータや非公開の入れ子は拒否。境界回帰4件が成功。依存fieldのmutation検出は明示された左辺に絞り、登録済み55新方式モデルを再生成して全件byte一致（`audit_model_regeneration_final.log`）。
- `CompatibleNested.hpp` は従来のflat APIと入れ子を同じ型のまま維持し、`cp::monoid_lazy` の型aliasを追加して原本の既定型 `std::int64_t` を使えるようにする。既存の `cp::Range*<>` は旧公開どおり `long long`。非修飾 `min/max` と `using std::min/max` で原本のADLを保持。aliasの既定型とASan/UBSanによる原本比較が成功。
- `CompatibleNestedActions.lean` は公開C++から生成した56関数全件を値とtickの定理に接続し、区間和の作用と合成、極値の単調な写像の純粋法則を確認（session55355終了0）。入れ子のC++型名で生成した差分ドライバ109結果と、型辞書を明示した異種更新5結果がC++/Leanで一致（session70088終了0）。 `diff_harness_nested.py` に入れ子の名前解決と既存のcall選択を渡す本番候補を保存。本番では台帳の型alias、登録済み差分ケースと異種更新回帰、Preludeの演算契約、旧検証の整理、増分測定と全件gateをつなぐ。
- rolling_hash全件gate session53385は旧テンプレート構築回帰を実行中。push後CI20分は未確認。既存の16 shard計画はcacheやビルド前処理を除く推定最長1026.6秒。実行時間の根拠には使わず、最後の旧公開を移行した後に旧証明・旧検査を整理する際の比較値とする。
- 2026-11-18 継続（monoid_lazy分離登録）: ignored `.cache/wip/monoid_lazy_lean_model/integration/` に現行worktreeの分離複製を作り、`library/algebraic_structure/monoid_lazy.hpp` とTOML、生成モデルと証明、依存演算の契約、変換器、入れ子差分ドライバ、追加回帰と文書を揃えた。登録56件全てが `lean_model`。元の4ファミリーと平坦APIを保持し、既定型の区別とADLを登録C++テストに追加。Leanの旧monoid_lazy専用2モジュールは、現在は旧汎用IRの回帰と依存を保つため、分離登録ではsupport扱い。唯一残っていた `nested_bridge.py` は分離環境の公開登録から外した。
- 分離環境で、モデルbridgeの109結果、異種演算の5結果、C++/ASan/UBSan/テンプレート先行include、新しいスコープ回帰4件、原本API回帰2件、登録基盤27件、ソース監査と3新モジュールの `leanchecker` 再生を確認。異種演算C++ fixtureのincludeを公開ヘッダへの相対パスに直して再実行した（`integration_dependent_final.log`、session64660終了0）。既存55モデルを含む最終版のfresh生成再確認はsession36879、`integration_exact_regeneration.log`。新旧の専用モジュール増分は `benchmarks/local/monoid-lazy-port-build/result.json` に記録。旧2モジュール1.932秒、新3モジュール3.373秒（共有依存ビルド済み、直列のfresh compile）。
- 分離環境の公開証明import閉包を調査。現行669モジュール中262が公開閉包、旧 `MonoidLazyCall` を使う公開部品は0。旧IRの直接回帰3スクリプトに51チェックがあり、既存16 shard推定でこれらの有無は最長1041.5秒→843.5秒。新方式で不要となる旧検証の整理に使う候補値であり、CI実測ではない。分離環境は旧回帰を残している。本番合流では対象ファイルを明示し、台帳と証明閉包を再監査する。
- 本番worktreeのrolling_hash全件gate session53385は稼働中で182件成功。monoid_lazyの登録候補は分離環境に置いたまま。本番への合流、旧証明基盤の整理、その後の全件gate、pushと実CI20分の確認は未了。
- 2026-11-19 継続（find_cycle再公開試作）: ignored `.cache/wip/find_cycle_lean_model/` の `Cycle.hpp` が隣接リストを同じ頂点順・同じ辺順で探索し、閉路上の辺を「出発頂点、行内添字」で復元して元の型 `E` を返す。明示スタックと5本の配列は頂点数に比例し、グラフや辺の付加情報を複製しない。 `ListGraphCycle.hpp` は既存クラスの `find_cycle_directed()` の本体から同じヘルパーを呼ぶ分離試作。公開ヘッダと原本は未編集。
- 元C++との差分は乱数1920件、空・自己ループ/平行辺2件について辺の順序・重み・IDまで一致し、独立の到達可能性とも照合。ASan/UBSanで10万頂点の鎖と閉路、および既存 `ListGraph` を経由する既定辺型と独自辺型も成功（sessions12543、11058）。依存フィールド `E::to` の整数変換とその型クラスの呼出し先への伝播を、monoid_lazy試作に重ねた `translate_cycle.py` で通した。生成 `Cycle.lean` とC++の辺列差分134件成功（`runtime_diff.log`）。
- `EdgeSelection.lean` は生成関数が添字配列から辺の値をそのまま返し、選択処理が1辺2tickであることを定理化。旧Git履歴からC++実行証明を含まないDFSの純粋不変条件とステップ論を抽出して現行Leanへ合わせ、仮想CSRと隣接行の同値、頂点＋辺の探索予算、探索完了時の非巡回性、灰の頂点への後退辺からの辺付き閉路、depth/incomingのpush/pop/root/skip保存、C++配列と純粋状態の初期対応まで確認（`PureWithArrays.lean`、session99436終了0）。次は生成DFSの各ステップへ配列対応とポテンシャルを接続し、実際に出力する添字列と純粋閉路仕様をつなぐ。
- monoid_lazy分離登録の最終再生成は56件がbyte一致（`integration_exact_regeneration.log`）。本番のrolling_hash全件gate session53385は生存を確認し、208件通過。各部品の最終登録、push、push後CI20分は未確認。
- 2026-11-19 継続（find_cycle配列遷移）: `.cache/wip/find_cycle_lean_model/ArrayTransitions.lean` で、生成DFSの根追加・辺カーソル前進・頂点追加・頂点終了と同じ配列更新を純粋遷移に対応づけた。 `Represents` のdepth/incomingの非負性を全頂点に保ち、親辺の添字を保持する。連結確認 `PureWithTransitions.lean` はsession19275終了0。次は生成ループへ遷移・ポテンシャル・出力を接続する。rolling_hashの修正記録には原本4か所の行リンクと、負の要素が原因で同じ列のハッシュが異なった理由の説明を追加。
- 2026-11-19 継続（rolling_hash全件検証）: session53385は `public_all_rolling_final.log` の `public checks passed for 56 component(s): all` で完了。330チェックと公開証明の台帳・公理・再生を確認し、独立カーネルは44,398宣言を検査。公開側の状態表をローカル全件検証済みに更新。
- find_cycle分離試作の `SearchSteps.lean`、`ConcreteBudget.lean`、`StepModel.lean`、`RootLoop.lean` を接続し、探索が続くと予算が減ること、根1個の有限ループの終了形と時計＋残予算の上界を証明。 `CycleStructured.hpp` では根探索と辺添字の復元を関数に分け、原本とのASan/UBSan差分を再実行。生成された `directed_cycle_collect` は `StructuredBridge.lean` で辺添字・長さ・時計まで証明済み（session99899終了0）。生成された根探索の `ScanRootBridge.lean` は、Leanが受理したwhile不変条件を記述し、枝ごとの証明義務が残る。公開・原本は未編集。
- rolling_hashの原本ファイル単位の移植をローカル `f5dc97d` に保存。monoid_lazyの分離登録を本番worktreeに取り込み、現在登録されている56部品は全件 `lean_model`。monoid_lazyの構文・生成照合、C++サニタイザとテンプレート先行確認、汎用更新の5件の差分、`lake build` 1555ジョブ、原本台帳137件のハッシュ確認は成功。旧 `nested_bridge.py` を削除し、旧汎用IR回帰から参照される2モジュールはsupportとして保持。全件gateはsession15927、`.cache/wip/monoid_lazy_lean_model/public_all_production.log`。push・配布更新・push後CI20分は未確認。
- find_cycle分離試作の `ScanRootBridge.lean` は生成 `directed_cycle_scan_root` の全分岐を純粋探索の不変条件・停止・操作回数上界に接続。成功時の辺添字とスタック高が非負であることも定理に含めた。`ForestProgress.lean` は訪問済みの根を飛ばした場合と根の探索が完了した場合の訪問済み頂点の保存、初期探索予算が頂点数と辺数の和であることを確認。両方を含むLean検査がsession72417で終了0。外側ループの生成モデルへの接続と公開登録は未了。
- `ScanCollect.lean` の `collect_scan_hit` で、根探索が返した閉路の発見位置から生成関数が実際に返す「頂点、隣接行内の辺添字」の列まで接続し、閉路の全添字と復元の追加tick上界 `3 * n + 2` を証明。連結検査 `ScanCollectProbe.lean` はsession70318終了0。外側ループは各根の反復でこの補題か `root_completion_visits_prefix` を適用し、探索予算を全根で共有する。monoid_lazy本番全件gateはsession15927の稼働を確認し、直近ログで143件通過。
- `find_cycle` 分離試作の `ForestBridge.lean` が全根を巡る生成ループを証明（session47115終了0）。閉路がない場合は非巡回性を、ある場合は単純閉路を表す辺添字列を保証。`CycleResult.lean` が各添字で元の辺 `E` を取り出すこと、全体のtickが初期値＋辺数＋`15 * n + 4` 以下、モデル上の追加要素が `7 * n` 以下を証明。旧Lowlink証明をimportしない `StandaloneCycleCompact.lean` は終了0。C++の `CycleStructured.hpp` から生成し直したモデルを旧版とbyte一致確認し（絶対sourceパスで実行）、`modules/` の生成・純粋モデル・根探索・全体仕様の4モジュールに分けて再ビルド。`leanchecker` は4モジュールを再生しsession49431で終了0。既定辺型と独自 `Arc` 型で旧 `ListGraph` を使う試作APIをASan/UBSanで確認（全件gateと同じ `detect_leaks=0`）。
- `find_cycle` の公開には、別の原本 `graph/graph_list.hpp` の公開移植と、`ListGraph::find_cycle_directed` 本体を機械的に翻訳する接続が残る。実装は隣接行の番号を辺の始点とするため、元クラスの `operator[]` から行を直接編集する場合も、辺の `from` が行の頂点と一致する入力で原本比較を行った。`graph_list.hpp` は私有の隣接リストに加え最短路キャッシュ・型付き辺・可変引数の辺追加などを持ち、それらを公開範囲から落とさず移植する。monoid_lazy本番全件gateはsession15927を再確認し、直近ログで167件通過。
- 2026-11-19 継続（ListGraphの記憶域と最短路キャッシュ）: `.cache/wip/list_graph_lean_model/` で `std::unordered_map<int, std::vector<T>>` の参照とclearを試作。キーが未登録なら空の配列を挿入し、既存キーの参照は表を保持する。モデルのsubscriptは最悪計算量に合わせてキー数＋1 tick、clearは消すキー数、`distance(from)` の戻り値コピーは行の長さを数える。`std::reverse(v.begin(),v.end())` は同じ配列全域に限定して反転し、長さの半分のswapを数える。規格草案の [unordered_map要素アクセス](https://eel.is/c++draft/unord.map.elem)、[挿入](https://eel.is/c++draft/unord.map.modifiers)、[clearと計算量](https://eel.is/c++draft/unord.req#general)、[reverse](https://eel.is/c++draft/alg.reverse) を確認。
- `GraphCache.hpp` の原本由来の `distance` 2種、`reset_shortest`、`shortest_path` を `translate_map.py` で生成。Leanで距離とキャッシュ状態、親の連鎖が `-1` まで続くときの経路順と停止、到着頂点が `-1` ならキャッシュを参照しないこと、操作回数を証明。C++ ASan/UBSanと生成Leanの出力14行が一致し、`IntArrayMap`、生成 `GraphCache`、`GraphCacheSpec` の `leanchecker` はsession34727終了0。`GraphStorage.hpp` では既定・頂点数付きの両コンストラクタと `add_node` を生成し、空の行の追加、辺数の保持、キャッシュの消去、操作回数を証明（`leanchecker` session57444終了0）。公開ソースと本番変換器は未変更。既存 `dijkstra` と `monoid_lazy` は変換器の生成元コメント以外が一致（session55493）。残る接続は可変引数での辺構築、隣接行への可変参照、最短路側からのキャッシュ書込み、定数・出力と原本クラス全体。monoid_lazy本番全件gateはsession15927で実行中、直近186件通過。
- 2026-11-19 継続（ListGraphの辺追加と閉路メソッドへの接続）: `.cache/wip/list_graph_lean_model/translate_edges.py` は原本の有向・双方向の辺追加を、Clang ASTで展開される末尾の引数packと2つの端点仮引数の宣言IDを照合して翻訳する。辺型パラメータは隣接リストの型から取得。型名置換で生成モデルは成功し、同名ローカル変数へのすり替わりは拒否（session19728）。`EdgeConstruction.lean` は辺型ごとの共有状態、引数pack、2端点の書き換えを持つ。`GraphEdgesSpec.lean` は型ごとの構築契約の下で、行を選択してから構築し、構築結果で2回目の引数と行を決める順序、辺数、キャッシュの消去、操作回数を証明。ASan/UBSanと生成Leanで8行が一致し、空pack、自己ループ2本、原本 `Edge<long long>` のグラフをまたぐID、端点を書き換える辺と異種の明示参照packを照合。`leanchecker` は3モジュールを再生してsession33671終了0。具体辺コンストラクタのLeanインスタンスは差分試験用の手書きで、原本 `Edge<T>` の型別staticの機械翻訳は残る。
- `ListGraphCycleDraft.hpp` は、これまで生成した頂点追加・辺追加・最短路キャッシュの読み出しと、実際に `adj` から呼ぶ `ListGraph::find_cycle_directed()` を1クラスに統合。`translate_list_graph.py` から全定義を再生成し、その出力だけをimportした `ListGraphCycleSpec.lean` で戻る辺とグラフ全状態の保持、`O(n+m)` のtickを証明。生成を含む4モジュールの `leanchecker`（session36392）と原本クラスとの辺順・重み・ID比較および既定辺型のASan/UBSan（session96020）は終了0。公開登録は行っていない。次に、隣接行への可変参照、最短路からのキャッシュ書込み、定数・出力、`Edge<T>` の機械翻訳と依存登録を進める。monoid_lazyの全件gateはsession15927で続行中、直近205件通過。
- 2026-11-19 継続（Edgeの型別IDとストリーム出力）: `.cache/wip/edge_lean_model/Edge.hpp` は原本 `graph/edge.hpp` 全体にnamespace・include・`ostream`の明示修飾だけを適用。`translate_edge.py` は型パラメータ1個のクラスの符号付きstaticと、同じクラスのコンストラクタ初期化子での後置インクリメントをClangの宣言IDで照合。Leanの整数型に写すと `int` と `long long` が同じになるため、カウンタの型には元の特殊化を表す文字列を追加。異なるタグの状態を同じ呼出しに混ぜる例はLeanが拒否。`EdgeSpec.lean` は初期ID、両コンストラクタの値と増分、抽象ストリームでの挿入の順序と同一出力状態の返却を証明。
- `EdgeStream.lean` は文字列1個を1回の書式付き挿入として扱う契約を追加し、試作変換器は原本に必要な通常の狭いASCIIリテラルを認識。依存クラスの整数フィールドは宣言の型名から出力オーバーロードを選ぶ。[C++規格草案の文字と文字列の挿入](https://eel.is/c++draft/ostream.inserters.character)
- `EdgeListGraph.lean` は生成された `Edge` の両コンストラクタを生成 `ListGraph` の辺構築に接続。原本C++のASan/UBSanとLeanを比較し、`int` と `long long` の独立したID列、グラフに入れた辺のIDと重み、出力の文字列と幅のリセットが6行一致。生成モデルを含む4モジュールの `leanchecker` はsession29325終了0。`dynamic_modint` と `ratio` の変換結果は生成元コメント以外が一致（session84863）。試作では呼出し側が明示的に特殊化タグと構築契約を選ぶ。公開登録には差分ドライバの型正規化・状態受渡しと本番変換器への統合が残る。monoid_lazy全件gateの直近は231件通過。
- 2026-11-20 継続（lazy_segment_tree再公開）: 元の `LazySegmentTree<M, F>` 全体（構築子3種、`set`/`get`/`product`/`product_all`、点と区間への作用、左右の二分探索）を新方式で公開。`library/segment_tree/lazy_segment_tree.hpp` は元のクラスに名前空間・標準ヘッダ・`std::` だけを加えた。生成モデル `Proofs/Cpp/Gen/LazySegmentTree.lean`、証明 `Proofs/Cpp/LazySegmentTree.lean`（汎用の作用 `Act` と `Ops` の下で全関数の値・`LValid` 保存・計算量）、数学 `Proofs/Cpp/Lib/LazySegmentTreeMath.lean`。区間積・探索は `SegmentTreeMath` の補題を全押し下げ木 `virt` に適用し、区間作用は境界祖先 `Cut` を除く木条件 `RTInv` と葉の処理済み区間 `UInv` で証明。
- 変換器: `f.apply(x)`（クラスの型引数の値のメンバー呼出し）を `Cpp.Method1` に翻訳。差分harness: 入れ子クラス `cp::Family<T>::Member` の束縛、`Method1` インスタンス、`e()`/`id()` から始める引数の構築、整数モデルでの依存演算インスタンス、インスタンスごとの生成器引数 `case_args`（`verifier/model_bridge.py`）。`RangeAddRangeSum`・`RangeSetRangeSum` で各1531出力一致。C++テストでは `RangeAddRangeMaxMin` が余りの葉の `e()` への加算で溢れることを確認し、前提として `docs/experiments_findings.md` に記録。
- 単独ビルド約2分。残り: `segment_tree_beats`、`find_cycle`（`graph_list.hpp`/`edge.hpp` の移植）、`segtree_sum` の扱い。証明作業の注意は Lean の宣言ごとの heartbeat 予算（大きな mvcgen 定理に `maxHeartbeats`）、重い定義が文脈にあると omega が遅いこと。
- 2026-11-21 継続（segment_tree_beats再公開）: 元の `SegmentTreeBeats` 全体（構築子、`chmin`/`chmax`/`add_val`/`update_val`/`calc_max`/`calc_min`）を新方式で公開。ヘッダは名前空間・標準ヘッダ・`std::`・クラス内の `ll = std::int64_t` と `INF` を加え、構築子だけを同じ節点値を作る再帰 `_build` に書き換えた（元との照合を `tests/segment_tree_beats.cpp` に追加）。証明は数学 `Proofs/Cpp/Lib/SegmentTreeBeatsMath.lean`（要約 `Summ`、`BS`、`T`、`Inv`、`Safe`、節点操作）と `Proofs/Cpp/SegmentTreeBeats.lean`（`view` での橋渡し、各再帰を高さの帰納法、公開 `Valid` 上の7定理、各操作 `48n+1` 手以下）。償却 `O(log^2 n)` は未証明。本体の検査は約120秒、ピーク3.3GB（大半は `push_cpp`）。
- 変換器: 自己再帰（燃料つき `_rec`）、`static constexpr` メンバー定数、代入の連鎖、`(c ? a : b) op= x`、コンマ文、非テンプレートの vector 代入を追加（`docs/translation.md`）。既存58モデルは不変。差分テストは1530出力一致。元の不具合（chmin後の大きな加算で格納値が溢れる、`n = 0` の構築）は `docs/experiments_findings.md`。
- メモリ: WSLの異常終了を防ぐため `tools/memguard.py` を追加し、ゲートの `run()` と `process_supervisor` に組み込んだ。重いLeanの単発実行は `python3 tools/memguard.py --max-rss-mb N -- cmd` で行う。mvcgen の多数のVCに `simp ... at *`（特に `Sz` 展開や omega の discharger）をかけるとメモリが爆発する。
- 残り: `find_cycle`（`graph_list.hpp`/`edge.hpp` の移植）、`segtree_sum` の扱い、CI 20分の複数回確認。
- 2026-11-21 継続（find_cycle再公開）: 取り下げ前と同じ形の `library/graph/find_cycle.hpp`（CSR・明示スタック・頂点列で返す）を新方式で再公開した。旧証明から純粋な数学（`FindCycleInv`/`Step`/`Spec`/`Phi`）を `Proofs/Math/` に戻し、Lean の更新で `rw` が `≤` を閉じなくなった箇所を直した。`Proofs/Cpp/FindCycle.lean` は lowlink と同じ形の橋渡し（`Abs`、外側の `OI`、探索の `II`、測度 `mu`）と後処理の 2 つのループの証明。差分テストは400出力一致。違反一覧に元の `ListGraph::find_cycle_directed` の形へ戻す作業を記載。
- 注意: mvcgen のループ状態の射影や let 束縛の変数（`k✝ := fsp - j` など）は、omega に別の原子として見える。表示が同じでも omega が失敗するときは、変数を明示した小さな補題に切り出して単一化で渡す。`rename_i` は let 束縛も数えるので、仮定は `‹OI _ …›` の型で取る。
- segment_tree_beats の push（245b637）後の CI は約10.5分で成功。
- 2026-11-21: find_cycle push（d91c205）の CI は約7分で成功。cold_build の手動実行（run 44867998226）は全ビルドを含めて約12分で成功した。
- 2026-11-21: 利用者の決定。目標「全ての部品を再公開する」は2026-11-11に取り下げた4部品（segment_tree、lazy_segment_tree、find_cycle、segment_tree_beats）を指し、完了とする。未移植の原本（graph_flow、graph_matrix、segment_tree_beats_sum など）と違反一覧の狭い形の解消は別の作業。segtree_sum は残す（未決事項から外す）。
- 2026-11-21 継続（segment_tree_beats_sum公開）: 元の `SegmentTreeBeatsSum` 全体（構築子、6操作と `calc_sum`）を新方式で公開した。ヘッダは beats と同じ書き換え（`_build`、範囲外の葉は `sum = 0` を明示）。証明は beats の証明を `sum` を加えた構造体に移した `Proofs/Cpp/SegmentTreeBeatsSumCore.lean`（共有モジュール、約130秒・4.3GB）と、和の不変条件 `SInv` の数学 `Proofs/Cpp/Lib/SegmentTreeBeatsSumMath.lean`、各再帰が `SInv` を保つことと公開定理（`ValidS`）の `Proofs/Cpp/SegmentTreeBeatsSum.lean`（約55秒・3.8GB）。前の結果とは決定性から `triple_and` で合わせる。差分テスト1530出力一致。
- 2026-11-22 継続（factorize公開）: 原本 `number_theory/factorize.hpp`（`factorize`・`factorize_count`・`divisors`）を新方式で公開した（`library/number_theory/factorize.hpp`、依存 `gcd_u64`・`is_prime`、型は元の `ull` = `std::uint64_t`）。ラムダは関数、`std::gcd` は `gcd_u64`、`counts` はその場の連長圧縮、試し割り `i * i <= n` は `i <= n / i`（原本で折り返しは起きないので同値）。証明 `Proofs/Cpp/Factorize.lean`（約8秒）、数学 `Proofs/Math/FactorizeMath.lean`。rho の停止はループ状態の歩みの番号 `firstIdx` を測度にし、鳩の巣原理（`floyd_meets`）で示した。時間は `O(n)` を証明（rho の期待 `O(n^{1/4})` は未証明）。素数性と約数の完全性・重複なしは `MRWitnessSet` のもと。原本の `n = 0` の無限ループは findings に記録。
- 注意（mvcgen）: `‹decide (_ ≠ 0) = true›` のように型に穴があると assumption が失敗するので `rename_i` で名前を付ける。`decide` の instance 不一致は `of_dec_true {p} [Decidable p]` のような汎用補題で外す。`2 ^ fuel` を展開するとカーネルが評価しようとして失敗するので `64 ≤ fuel` だけを使う。
- 注意（独立カーネル）: `divisors_spec` の `n = 1` 分岐を `subst` と `simp`・`omega` でその場で閉じた版は nanoda がスタック溢れで落ちた（`(1 : UInt64).toNat` の計算が深くなる）。分岐を別補題 `div_one` に切り出し、`rfl` で `toNat` を外すと通った。切り分けは `.cache/proof-security-scratch` の環境で宣言を書き出して nanoda を単独実行する（書き出しは作業用プロジェクトのビルドを読むので、調べる版をそこへ写してビルドする）。
- 2026-11-22: factorize push（ef481f3）の CI は約6.5分で成功。62部品（すべて `lean_model`）での cold_build の手動実行（run 44959396894）は全ビルドを含めて約19.1分で成功した（律速は verify-audit、2026-11-21 の11分から延びた）。20分の目標に余裕がない。`Proofs/` は約2.65MB。
- 2026-11-22 継続（beats 系の証明短縮）: 上の cold_build で律速だった `verify-audit` の全ビルド（705秒）の大半は `SegmentTreeBeats`（419秒）と `SegmentTreeBeatsSumCore`（391秒）の同時ビルドだった。節点操作 `unm_cpp`/`unmin_cpp`/`addAll_cpp`/`upd_cpp` を、場合分けごとの mvcgen をやめて `triple_of_run`（`run` を `simp only` と `rfl` で計算）に書き換えた。場合分けの仮定は `eq_true`/`eq_false` に直して命題そのものだけを書き換える（`a = b` のままだと simp が `a` を `b` に書き換え、他の条件を壊す）。`push_cpp`/`push_sum` は `mvcgen -trivial` に変えた（`mvcgen_trivial` の試行が VC ごとに約0.5秒、計40秒）。ローカルの単独ビルドは `SegmentTreeBeats` 124→35秒、`SumCore` 130→42秒、`SegmentTreeBeatsSum` 57→30秒。定理の主張は不変（statements は補助宣言 `_proof_*`/`_simp_*` の番号だけ変わり `--accept-changed`）。全件ゲートと監査は通過。ローカル commit のみ（次の移植の push で送る）。次に重いのは `LazySegmentTree`（CI 168〜343秒、`lsearch_right_spec` 30秒の大半は `all_goals simp +zetaDelta at *`）。
- 2026-11-22: 利用者の判断により短縮（226eba5）を例外として push。push の CI（run 45005136098）は約10.2分で成功。cold_build の手動実行（run 45005160152）は約14.9分で成功（前回19.1分）。監査ジョブの全ビルドは705→324秒（`SegmentTreeBeats` 419→103秒、`SumCore` 391→105秒、`Sum` 68→35秒）。次に重いのは `LazySegmentTree`（172秒）。
- 2026-11-23（目標: experiments/ 全件の verify、1ファイルごとに commit、CI 30分）: `string/char_count.hpp` を新方式で公開（`library/string/char_count.hpp`、本体は元のまま）。`char_count_spec`（`rle s`、`3n+2` 手、前提 `s.size() < 2^31`）。証明に `#` を書くと安全検査で落ちる（`#[]` は `([] : List Int).toArray`）。63部品の全件ゲートと監査は通過。
- 2026-11-23: `union_find/union_find.hpp`（と同一の `disjoint_set_union.hpp`）を元の形のまま再公開（`_ps`/`_num_groups`/`_n`、全メソッドで再帰の経路圧縮）。変換器に `return a = e;`（代入後の左辺を返す）を追加。証明は `root_rec` を燃料の帰納法、圧縮の性質 `Comp`（根・根の値・各要素の根を保つ）、`link_forest`。違反一覧の番兵表現の行を削除。mvcgen は 2 回目の呼び出しに仕様を当てないので `Triple.iff.mp (root_wp ..)` を手で使う。
- 2026-11-23: `array/sort_util.hpp` を元の API で公開（`arg_sort`・`inv_arg_sort`・`compress` 2 種を追加、旧 `compress(x, unzip, cmp)` は置き換え）。変換器: `std::iota`、ラムダ比較の `std::stable_sort`、`std::lower_bound(...) - v.begin()`、自由関数テンプレートの型引数の推論（具体型だけの要件は引数にしない）。`Prelude` に `stableSortBy`・`iota`・`lowerBound`。安定性は `stable_index_sort`（`pair_sublist_mergeSort` と重複なし）。`Prelude` を変えると全件ゲートは約 70 回の再開が要る。
- 2026-11-23: `number/square_matrix.hpp` を元の `SquareMatrix<T, n>` クラスのまま公開（旧版の関数 8 個を置き換え）。変換器: 固定長の C 配列メンバー（`Ty.length`）、配列への参照を返す関数、構築子なしの既定構築、bool→T、const 版の名前 `_const`、型引数つきクラスの hidden friend 演算子。差分テスト: 静的メンバー関数を `call Class.name` で呼べる、C 配列の出力。証明: `Fill`/`FillK` の要素ループ不変条件、途中で返す二重ループは「返したらカーソルが末尾」の不変条件、`pow` は `Proofs/Cpp/Lib/SquareMatrixMath.lean`（環での `PW`、`pow_round`）。`MatPowMath` は削除。
- 2026-11-25（目標: experiments/ 全件の verify、CI 30分）: `graph/graph_matrix.hpp` と `warshall_floyd.hpp` を元の `MatrixGraph<Cost>` の 1 クラスとして公開（`library/graph/graph_matrix.hpp`）。原本の不具合（親の行列が対角以外 `-1` のため `get_shortest_path` が常に空）を修正し fixes.md に記録。変換器: クラステンプレートの `static const` メンバーとクラス外定義（値を返す静的メンバー関数。差分ハーネスは呼び出し対象から除く）、`std::reverse`、テンプレート型の `>>`/`<<`（`Cpp.ShiftInt`、`DependentOperations`）、TOML の `unverified_functions`（入出力演算子だけを翻訳と差分テストから除く。`drop_unverified`）。証明: 数学 `Proofs/Math/GraphMatrixMath.lean`（歩道 `wt`、in-place ループ `fwK` の値の不変条件 `VInv`、負閉路の同値 `neg_iff`（`simple_neg`）、負閉路なしでラウンド＝同時更新 `round_sim`、親の不変条件 `PInv`（行ごとの順位））、実行 `Proofs/Cpp/GraphMatrix.lean`（全メソッド。`get_shortest_path` は `nrank` を測度に停止）。ビルド約 10 秒。到達不能⇔空経路と `UNREACHABLE/2` の置き換えの意味は未証明（C++ テストのみ）。旧 `floyd_warshall` 部品は残した。
- 注意（mvcgen の VC）: 名前のない仮定は `rename_i` で全部に名前を付ける（`elab`/`macro` は安全検査で禁止）。`case invN => exact ⇓⟨xs, b⟩ c => ⌜...⌝` の継続行は `exact` より右の列に置く（`case invN =>` の行に `exact` を書くと関数適用の引数が列の条件で切れる）。状態の射影 `b.2.2` は仮定と自分で書いた項で omega の原子が分かれることがあるので、型を書いた `have` で揃える。
- 2026-11-25: graph_matrix push（6f83837）の CI（run 45514424198）は約8.6分で成功（64部品）。
- 2026-11-25（目標: experiments/ 全件の verify、CI 30分）: `graph/edge.hpp` を元の `Edge<T>` のまま公開（`library/graph/edge.hpp`）。変換器: 1 型引数のクラステンプレートの可変 `static int`（`next_id`）を、型引数と C++ の綴りのタグを引数に持つ状態 `cp.GlobalState_… T tag` に翻訳（11-19 の試作 `.cache/wip/edge_lean_model/translate_edge.py` から移植）。差分ハーネスは具体化の綴りをタグに使う。証明 `Proofs/Cpp/Edge.lean`（構築した値・カウンタ +1・1 手）。次は `edge_flow.hpp`（同じ形）、その後 ListGraph 系（試作 `.cache/wip/list_graph_lean_model/` の `EdgeConstructor`/`ReadField`/`IntArrayMap` の設計を参考にする）。
- 2026-11-25: edge push（a04338b）の CI（run 45541844053）は約8.3分で成功（65部品）。`graph/edge_flow.hpp` を元の `FlowEdge<T>` のまま公開（`library/graph/edge_flow.hpp`、同じ静的カウンタの翻訳。証明 `Proofs/Cpp/EdgeFlow.lean`）。
- ListGraph 系の変換器拡張は作業用の写し `/tmp/lg/verifier`（消える場所なので、本体に取り込むまでの一時置き場）で進めた: 依存クラスのフィールドの型を既定のテンプレート引数から引く `Cpp.Field`、`unordered_map<int, V>`（`Cpp.UMap`、連想リスト、最悪手数）、`template <class... Args>` の転送と `E` の構築状態（`Cpp.ConstructState`/`Cpp.Construct`、メソッドの合成引数 `cppConstructState`）、`priority_queue`/`stack`（`Proofs/Cpp/Lib/PQ.lean`）、関数内の `using`、`vector<bool>` の代理、`--v[i]`、`ListGraph<Cost>::UNREACHABLE`、const メンバー呼び出しの変更解析。ラムダは非公開の const メンバー関数（`prim_span`・`lowlink_dfs`・`find_cycle_dfs`）に書き換える。
- 2026-11-25: edge_flow push（833501e）の後、ListGraph の変換器拡張を `verifier/` に取り込んだ（上の一覧）。他の部品の生成モデルは interval の `let mut b := b` が消えただけ（`std::max`/`std::min` を変更なしと扱うため。証明は通り、statements の変更 2 件を承認）。`graph/graph_list.hpp` を `ListGraph<Cost, E>` のクラス本体として公開（`library/graph/graph_list.hpp`、依存 `edge`、証明 `Proofs/Cpp/GraphList.lean`、`E = Edge<T>` のインスタンス `Proofs/Cpp/GraphListEdge.lean`）。差分ハーネス: TOML の `diff.packs`・`diff.lean_imports`、既定構築できない束縛クラスでは `start` を出さない、束縛クラスの入出力演算子を除く。
- 次: `dijkstra.hpp` から順にメンバーをこのクラスへ加える。全メンバーの下書き（翻訳済み）は `.cache/wip/listgraph/graph_list.hpp`、`priority_queue`/`stack` のモデルは `.cache/wip/listgraph/Lib/PQ.lean`（使うときに `Proofs/Cpp/Lib/PQ.lean` に置き、`verifier/support.toml` に登録する）。`check_public.py --component graph_list` は依存の `--component edge` も併せて指定する。
- 2026-11-25（dijkstra 下書き）: `ListGraph::dijkstra`（遅延削除の `priority_queue`）の数学と実行の証明が `.cache/wip/listgraph/scratch/` で `sorry` なしに通った。`DjMath.lean`（不変条件 `Inv`: 済み頂点 `D` と最後に取り出したキー `L` は幽霊変数、`relax` の fold、`inv_init`/`inv_stale`/`inv_fresh`/`not_redone`、`final_le`（距離 ≤ 全歩道の重み）、`final_chain`（距離 < U なら親の連鎖が重み = 距離の歩道）、測度 `rest`/`restS`）、`PQT.lean`（`pqBest_spec`）、`ExecPart.lean`（`dijkstra_spec`: 費用 ≤ `t0 + C1 + K(2R0+1) + 3 + 表の大きさ`、`K = log2(2R0+2) + 3`、`R0 = n + m`）。`assemble.sh` で `DjExec.lean` を組み立てて `lake env lean` で確認する。取り込み時は `Chain` を GraphList の証明と共有するモジュールに移す。
- 2026-11-25: graph_list push（a950cf4）。続けて `dijkstra.hpp` を `ListGraph::dijkstra` として取り込み（`Proofs/Cpp/Lib/PQ.lean`、`Proofs/Math/ParentChain.lean`（`Chain` を GraphList の証明から移した）、`Proofs/Math/ListDijkstraMath.lean`、`Proofs/Cpp/GraphList.lean` の Dijkstra 節）。差分テスト 3538 出力一致。次は `bellman_ford.hpp`（下書きは `.cache/wip/listgraph/graph_list.hpp`）。
- 2026-11-25: graph_list push（a950cf4）の CI は約9.5分で成功（67部品）。
- 2026-11-25（bellman_ford 下書き）: `.cache/wip/listgraph/scratch/BfMath.lean` に `ListGraph::bellman_ford` の数学が `sorry` なしで通った。`bf_correct`: 到達不能 → `U`、負閉路から到達可能 → `NEG`、それ以外は最短（全歩道の費用以下で `U` 未満）かつ親の連鎖が費用 = 距離の歩道。前提 `Valid`（端点・|費用| ≤ C）、`n C < U`、`NEG + C < U`、`NEG + C < -((1 + (n-1)m) C)`。実行の証明は `BfExecPart.lean`（`assemble_bf.sh` で `BfExec.lean` を組み立てる）で着手: 6 つの不変条件（2 相 × 周・行・辺）を状態の等式で書いた段階。残り: 各 VC（内側の段は `step1`/`step2` と一致、行の後は `flatMap` の結合、周の後は `round1`/`round2` の反復）、手数、取り込み（`library/graph/graph_list.hpp` に `bellman_ford` を追加、`Proofs/Math/ListBellmanFordMath.lean`、差分テスト、文書）。
- 2026-11-25: dijkstra push（3a0b23b, d0431fe）の CI は約8.5分で成功。`bellman_ford.hpp` を `ListGraph::bellman_ford` として取り込み（`Proofs/Math/ListBellmanFordMath.lean`、`Proofs/Cpp/GraphList.lean` の BellmanFord 節）。旧部品の未証明だった「負閉路から届く頂点は必ず印が付く」と親の連鎖の停止も証明した。差分テスト 5125 出力一致。次は `prim.hpp`。
- 2026-11-25: bellman_ford push（d534c00）。`prim.hpp` を `ListGraph::prim`（と非公開 `prim_span`）として取り込み（`Proofs/Math/ListPrimMath.lean`、`Proofs/Cpp/GraphList.lean` の Prim 節。最適性は既存の `PInv`/`prim_msf` に接続）。差分テスト 5503 出力一致。次は `lowlink.hpp`（再帰。下書き `.cache/wip/listgraph/graph_list.hpp` の `lowlink_dfs`）。
- 2026-11-25: bellman_ford push（d534c00）の CI は約8.7分で成功。
- 2026-11-25: prim push（`16260f643708c7b741e99a10a6cd7d11ef9f0766`）の [CI 45594054296](https://github.com/RTnF/CompProgLibraryGenerated/actions/runs/45594054296) は6分51秒で成功。全16シャード、証明監査、ヘッダ配布も成功。同じ main で `cold_build=true` を指定した [追加計測 45596096876](https://github.com/RTnF/CompProgLibraryGenerated/actions/runs/45596096876) は12分13秒で成功。監査ログで `Proofs` の全ビルド（Lake 1058ジョブ）とカーネル再生を確認した。実測は `benchmarks/local/ci-20261125/main-cold.json`。
- `graph/lowlink.hpp` の原本は親への辺をすべて飛ばし、平行辺2本を橋として誤検出していた。DFS木の戻り辺を1本だけ飛ばすよう修正。テンプレート先行include、GCC 13.3.0、ASan/UBSan で4頂点の平行辺・自己ループあり全11,664グラフを正順・逆順で検査した（`tests/test_lowlink_original.py` を共有検査に登録）。原本台帳137件のハッシュ検査も成功。
- `experiments/verification/graph/lowlink_multigraph.lean` は、平行辺1本の削除と単純グラフでの橋判定、自己ループを除く射影での関節点、隣接リストから既存の `MInv` の CSR 射影への接続を証明済み。生成モデルとの接続に使う補題は `row_cursor`、`effective_scan`、`effective_return`、`final_bridge_test`。親への辺を既に2本以上読んだ頂点の実 low は、親への全辺を飛ばす射影の low を親の ord で上限付けした値。自己ループは low と射影のカーソルを動かさない。
- 移植候補は `.cache/wip/listgraph/lowlink/graph_list.hpp`。prim まで入った公開版に修正済みの再帰 DFS を非公開メンバーとして追加。現行の変換器で生成した `Generated.lean` は Lean 検査成功、ASan/UBSan 付き C++ と差分3,502出力一致（`diff.py`、lowlink は600呼出し）。`experiments/verification/graph/lowlink_results.lean` が2配列の整列と置換を、`ReturnSorted.lean`（同じ試作ディレクトリ）が生成モデルの成功時に2配列が整列済みでグラフ状態が保存されることを証明。追加回帰の入ったローカル検査シャード14/16も成功。
- 次は生成された再帰呼出しを `inv_root`、`inv_push`、`scan_projected_inv`、`inv_pop` に接続する。子の探索からの復帰後は `effective_return` で親の low と関節点を保ち、橋の条件を `final_bridge_test` に接続する。未訪問頂点数で再帰の停止、走査辺数と出力ソートで時間を示す。公開登録と push はその後。
- 2026-11-25（lowlink 再帰モデル）: `.cache/wip/listgraph/lowlink/Work.lean` の `dfs_work` は本番変換器が生成した `lowlink_dfs_rec` を燃料の帰納法で検証。未訪問頂点数を再帰の深さの上界にし、未訪問頂点ごとの `2 + 2 × 出次数` を走査と更新の費用に充てる。訪問済み頂点の ord/low を子の呼出しが保持する `Cells`、新規訪問順と連番を記録する `Discovery`、追加で訪問した全頂点の隣接辺を走査済みとする `Scanned` も同じ定理で得られる。関節点・橋の出力件数には未訪問頂点数と未走査辺数の両方を使う。
- 同ファイルの `lowlink_work` は公開入口の全頂点ループと整列を含む停止、グラフ状態の保存、各出力が `k = min(n, m)` 件以下、`1 + 6n + 2m + 2k(log₂ k + 1)` 以下の手数を証明した。ここで `m` は隣接リストの弧の総数。空グラフや孤立頂点が多い場合も同じ上界で扱う。
- `VisitProjection.lean`（同じ試作ディレクトリ）は生成モデルの訪問ビット・ord・連番を `MInv` の `Vis` へ対応させ、`enter_root`、`enter_child`、`advance_visited_inv`、`pop_projection` で各抽象遷移の不変条件を保存する。`visited_edge_step` と `advance_visited_low` で既訪問の辺を処理したときの low と親への辺のスキップフラグを確認し、`pop_child_values` で復帰時の親の low・関節点の条件・橋の条件を接続した。完了済みの頂点の順序・親・low・分離子数・完了時刻は以降の抽象遷移で不変（`PreservesFinished`）。
- 再検査順: `draft=.cache/wip/listgraph/lowlink`。変換器で `"$draft/graph_list.hpp" --dep "$draft/edge.hpp" --import Proofs.Cpp.Gen.Edge --unverified 'operator<<'` を再生成し、`lake env lean -o .lake/build/lib/lean/LowlinkDraft.olean "$draft/Generated.lean"`、同様に `"$draft/Work.lean"` を `LowlinkDraftWork.olean`、`experiments/verification/graph/lowlink_multigraph.lean` を `LowlinkDraftMultigraph.olean` に出力し、`lake env lean "$draft/VisitProjection.lean"` を実行した。再生成一致、Lean 検査、差分3,502出力、原本のASan/UBSan回帰、台帳137件、公開登録67件の検査が通過。
- 残りは、生成された再帰ループ上で `St` のスタック・カーソルと出力述語を維持する単一の帰納証明、出力の完全性・重複なし、追加領域、公開用の登録と全件gate。今回の作業で公開 C++ は更新していない。
- 2026-11-25（`graph/lowlink.hpp` の公開登録）: 上記の残りを `Proofs/Cpp/ListLowlink*.lean` と `Proofs/Math/ListLowlinkMultigraph.lean` に取り込んだ。再帰の入口と戻りを既存の `MInv` に接続し、完了したフレームで関節点を追加し、親への復帰で橋を追加する不変条件を証明。無向多重グラフの橋は1本の出現を除く定義で完全性を証明し、親方向を含まない端点組の重複も排除した。`Proofs/Cpp/GraphList.lean` の `lowlink_spec` が生成された `ListGraph::lowlink()` の2出力の正しさ・整列・重複なし・停止・手数をまとめ、`lowlink_workspace_slots` は探索中の配列と再帰フレーム数を上から抑える。
- 原本と公開版の多重グラフ回帰、`graph_list` の ASan/UBSan・テンプレート先行 include と公開ヘッダ再生成・差分検査は成功。Lean 宣言台帳では既存の公開定理は同一。GraphList の既存補助証明は改番後のダイジェストと照合し、`sortLex.eq_1` は所有モジュール以外の全フィールドが一致することを確認した。部品の増分計測は `benchmarks/local/list-lowlink/`。最終全件gateは `gate.log` に出力。
- `lowlink` のローカル全件gateは登録済み67部品で成功。更新された10モジュールのカーネル再生と独立カーネルによる27,108宣言の検査も成功。次の `graph/find_cycle.hpp` は `.cache/wip/listgraph/find_cycle/` で再帰メンバーの生成と原本対公開候補のサニタイザ比較まで確認済み。
- 2026-11-26（`graph/lowlink.hpp` の push 完了）: `49a399cf86291f06338727e91cd119e42099ac97` の [CI 45716523590](https://github.com/RTnF/CompProgLibraryGenerated/actions/runs/45716523590) は7分32秒で成功。16 シャード、証明監査、ヘッダ配布の18ジョブを確認し、配布 `library-hpp.zip` のリリース本文が同じコミットを指すことも確認した。計測記録は `benchmarks/local/list-lowlink/ci-45716523590.json`。
- 2026-11-26（`graph/find_cycle.hpp` の再帰モデル）: `.cache/wip/listgraph/find_cycle/` で本番変換器が生成した再帰メンバーを対象に、ASan/UBSan 原本比較、差分5,330出力（閉路探索900呼出し）、Lean の `Constructor`・`Found`・`Projection`・`Reconstruct`・`CycleWitness`・`Scan` を確認。辺の既定構築でIDが空グラフでも1つ進む。探索色と親辺配列を既存の `FInv` へ射影し、根・子の開始、黒の行き先の読み飛ばし、完了の遷移が射影を保つことを示した。灰の頂点を見た分岐は、元の辺値のまま単純閉路を復元し、同じ閉路を返し続ける。`Scan.lean` で隣接行の任意位置に対する生成ループ本体を分離し、白・灰・黒と既に閉路がある場合の式を証明。次は燃料の帰納法と行内のループ不変条件を組み合わせ、全探索の停止・手数・追加領域を公開入口まで接続する。
- 2026-11-26（`graph/find_cycle.hpp` の公開登録）: `Proofs/Cpp/ListFindCycle*.lean` で任意の隣接行と全根の生成ループを証明し、`Proofs/Cpp/GraphList.lean` に閉路有無・停止・時間・追加領域と既定辺の共有 ID の定理を登録。元の非 const 辺参照を保つため、直接再帰の非公開メンバーを読み取り専用レシーバーとして再検査できるよう変換器を拡張した。レシーバーの直接代入と他のメンバー呼出しによる更新を拒否する回帰、独自辺のコピー・代入のオーバーロードを検査する C++ 回帰、原本台帳137件、GraphList の ASan/UBSan・テンプレート先行 include・再生成と差分、ヘッダ配布物の結合検査が成功。Lean 宣言台帳では既存の補助定理20件の改番を同一ダイジェストで照合した。全件gate と部品の増分計測は `benchmarks/local/list-find-cycle/`。
- `find_cycle` のローカル全件gateは登録済み67部品で成功。14モジュールのカーネル再生と独立カーネルによる27,389宣言の検査も成功。次の `graph/topological_sort.hpp` は `.cache/wip/listgraph/topo/` で通常版と辞書順最小版を生成済み。原本との ASan/UBSan 比較は1,200グラフ×2手続き、C++/Lean差分は4,431出力が一致した。共通の次数集計・初期 ready 集合・行更新に加え、辞書順最小性、終了時に残った頂点のある状態と完全なトポロジカル順序の両立不能を示す補題を確認した。
- 2026-11-26（`graph/find_cycle.hpp` の push 完了）: `23b5ce63f7db7b92bbf1de50e5538abb0c78747e` の [CI 45731134280](https://github.com/RTnF/CompProgLibraryGenerated/actions/runs/45731134280) は8分02秒で成功。16 シャード、証明監査、ヘッダ配布の18ジョブを確認し、公開リリースの `library-hpp.zip` が同じコミットを指すことも確認した。実行記録は `benchmarks/local/list-find-cycle/ci-45731134280.json`。
- 2026-11-26（`graph/topological_sort.hpp` の公開登録）: 通常版のスタックと辞書順最小版の最小ヒープを元のまま `ListGraph` に取り込んだ。`Proofs/Math/ListTopological.lean` と `Proofs/Cpp/ListTopological*.lean` は平行辺を数える入次数、待機集合、全頂点の順序、辞書順最小性、停止、線形の追加領域を証明。最小版は各頂点を待機集合に1回入れるため、ヒープ費用は頂点数に掛かる。GraphList の公開試験は ASan/UBSan・テンプレート先行 include と生成照合・差分を通過した。Lean 台帳は既存の定理・定義と同一で、公開定理3件と補助定理1件を追加。配布候補67ヘッダの結合検査、台帳137ファイル、16シャードの定義を検査した。全件gate と部品の増分計測は `benchmarks/local/list-topological/` に保存。
- `topological_sort` のローカル全件gateは登録済み67部品で成功。19モジュールのカーネル再生と独立カーネルによる27,677宣言の検査も成功。次の `graph/graph_flow.hpp` は `.cache/wip/graph_flow_lean_model/` で試作中。原本で自己ループの順辺が逆辺の添字として自分を指すことと、流量0・到達不能で `min_cost_flow` が配列外を読むことを再現した。試作修正のサニタイザ回帰、FIFO キューの C++/Lean差分100件と、試作変換器による FlowGraph 全本体の Lean コンパイルを確認済み。
- 2026-11-26（`graph/topological_sort.hpp` の push 完了）: `c93ce340a48fbcc705bb443dbe7aa8084919fe1c` の [CI 45745579365](https://github.com/RTnF/CompProgLibraryGenerated/actions/runs/45745579365) は7分53秒で成功。16 シャード、証明監査、ヘッダ配布の18ジョブと、同一コミットを指す `library-hpp.zip` を確認した。実行記録は `benchmarks/local/list-topological/ci-45745579365.json`。
- FlowGraph 試作は `GeneratedIndexed.lean`、`EdgeBindings.lean`、`BasicSpecs.lean` の Lean 検査が成功。差分は `diff.py` の1,264出力が一致し、最大流、最小費用流、傾き列、処理後の各行を照合した。`BasicSpecs` で流量0の即時終了とグラフ保存、最大流用の2本の辺の構築引数と逆辺の添字を証明。`BfsMath.lean` は FIFO の層と既走査の辺、正容量の残余辺だけをたどる歩道を不変条件にし、最終レベルが最短残余距離になることを証明。試作変換器の追加は FIFO、値の tuple/分解宣言、固定引数の辺構築、既知フィールドの型を用いた書き戻し。原本への修正と統合登録は全動作の検証を終えてから行う。
- 2026-11-26（FlowGraph の残余ネットワーク）: `BfsProgram`・`BfsProjection`・`BfsRows`・`BfsLoop`・`BfsEntry` で試作生成 BFS の入口まで到達性と最短層を接続した。手数は `3 + 4n + 2m` 以下（`m` は残余弧数）、作業領域はレベル配列と FIFO に `2n` スロット以下。`ResidualMath`・`ResidualSlots`・`ResidualView` は隣接配列の2回の容量更新を、頂点・辺の同一性を保つ逆辺一組の更新へ対応させる。`DinicLevels` は層を1つ進む増加路による更新で既存の層が保たれ、層グラフの増加路が消えた後の残余経路は以前より長いことを示す。`ResidualOptimality` は到達側のカットと費用ポテンシャルで、それぞれ実行可能な追加流量と追加費用を抑える。
- Bellman–Ford の費用が `F_MAX` と同じときに原本が未到達を返す不具合を再現した。`graph_flow_reach.hpp` は親配列で未到達を表し、費用が `F_MAX` 以上の直接辺・中継辺、正の上限を超える既存の残余更新を ASan/UBSan で確認した。`CostParents` と `CostSeen` は、最終緩和時刻の逆順に親辺をたどることで、同一の辺番号、容量が正の単純な経路、費用の一致を得る。残件は、修正候補の生成 Bellman–Ford の行走査と停止をこの不変条件へ接続すること、生成 DFS と増加路更新・遮断流を接続すること、両公開入口の最適性・時間・追加領域を証明して登録すること。
- `GeneratedReach.lean` と `EdgeBindingsReach.lean` は未到達判定を修正した候補を検査。`diff_reach.py` は ASan/UBSan 付き C++ と生成 Lean で、費用境界を含む1,279件の出力が一致した。`CostSearchReachProgram`・`CostSearchRows`・`CostSearchPass` は生成 Bellman–Ford を行の fold へ分解し、更新なしのパスがラベルを保存して緩和可能な辺を残さないことと、停止までの走査手数を証明した。`ResidualPaths` は実行可能ポテンシャルがあれば最短路を頂点数未満の単純路で取れることを示す。生成モデルがその回数内に固定点へ至る証明は作業中。
- `DinicProgram` は生成 DFS の再帰1段を行内の辺試行に分離し、成功時の隣接配列の2回更新を `ResidualSlots.adjust` と照合した。`ResidualView` は BFS の未到達レベルから残余カットを得て、DFS の狭義比較が正容量の弧で次の層を選ぶことを示す。`PairLayout` は有効な `(頂点, 行内位置)` の全体から逆辺付きネットワークを構成する。`AuditDinic.lean` と `AuditCost.lean` に列挙した試作定理は基礎公理のみで、両根の `leanchecker --fresh` は成功。原本137ファイルの台帳と `git diff --check` も成功した。
- `CostSearchProjection` で親頂点と辺番号の2配列を正確な残余弧へ対応させ、`CostSweepSound`・`CostConvergence` で全行1回の走査が見つけた距離を改善し、経路長の上界を1つ広げることを確認した。`CostEntry.bellman_ford_spec` は生成 Bellman–Ford の入口について、至る頂点・最短距離・親弧を検証し、`2 + 6n + n(1+n+m)` 以下の手数とサイズ `n` の3配列を得る。`m` は残余弧数。最短費用が `F_MAX` に等しい場合を含む。続きは `CostPathData` と `CostBottleneck` の親配列走査、残余更新と傾き列の公開入口への接続。
- `CostPublic.slope_spec` と `min_cost_flow_spec` を生成された公開入口に接続した。`CostBottleneck` と `CostAugment` が親配列で選んだ弧の最小容量と逆辺更新を証明し、`CostSlopeRound` は各区間の全整数流量の最適費用を証明する。指定流量が実現できなければカットを根拠に `-1` を返す。流量上限 `F > 0` に対して傾き列は `F + 1` 点以下、手数は `2 + F(7 + 8n + n(1+n+m))` 以下。実行可能ポテンシャルをもつ残余ネットワークを前提とする。`flow_oracle.cpp` は負費用 DAG と非負費用の有向多重グラフ計3,000件の全容量割当を列挙し、ASan/UBSan 付き候補の最大流、全傾き区間の各整数費用、指定流量の返り値と比較した。
- `DinicDfs` は生成 DFS の失敗時の閉塞、成功時の経路と容量更新、現在辺の位置が進んだ分を除く探索手数を証明。`DinicBlock` は飽和した弧と `F_MAX` をそのまま送る増加の回数を抑え、`DinicPhase`・`DinicPublic.max_flow_spec` は最短残余距離の厳密な増加と到達カットから生成された最大流の最適性と停止を証明した。`CanonicalLayout` は実データの全残余弧を重複なく列挙し、件数が隣接行の長さの総和に等しいことを検査。候補の DFS は失敗した辺の次へ非公開カーソルを進める。候補の変更後もテンプレート先行・ASan/UBSan の独立全探索3,000件と、新規生成による C++/Lean の1,279出力が一致。`verify_proofs.sh` で候補の全試作モジュールを依存順に再検査できる。
- 原本 `experiments/library/cpp/graph/graph_flow.hpp` に自己ループの逆辺添字、流量0の早期終了、費用 `F_MAX` と未到達の切り分けを反映した。`tests/test_original_graph_flow.py` と `tests/imports/graph_flow_source.cpp` を共有検査に追加し、GCC 13.3.0、テンプレート先行 include、ASan/UBSan で成功。原本25宣言の再走査と台帳137件のハッシュ検査は成功した。公開用の変換器・Lean モジュール登録、辺追加後の残余構造の保存と追加領域の契約は未完了。今回の差分はローカルに保持した。
- `InsertionLayout` は既定の `FlowEdge<int>` を使う両辺追加で、生成された公開呼び出しが逆辺構造を保存することを証明した。空の行だけからなるグラフと孤立頂点の追加についても残余構造の補題が通った。`CanonicalPublic` は実データの全残余弧を使う最大流・最小費用流の定理を検査。最大流・最小費用流の試作根を `leanchecker --fresh` で再検査し、`paired_max_flow`・`paired_min_cost_flow`・`slope_spec` を含む4,819宣言を独立カーネルで検査した。
- 2026-11-26（FlowGraph の公開登録）: 本番変換器へキュー、値のタプルと分解宣言、型引数の辺構築とフィールドの書き戻しを追加し、`library/graph/graph_flow.hpp` と `Proofs/Cpp/GraphFlow.lean` に統合した。最大流の作業配列と再帰フレームは線形、最小費用流の3ラベル配列と傾き列の合計は `O(n+F)`。全探索の容量割当3,000件と公開 API のテンプレート先行 include・ASan/UBSan、生成モデルと C++ の各1,248出力（`int`・`long long`）、変換器・原本の回帰17件、原本台帳137件が成功。宣言台帳は既存の記録を保ち、公開定理44件とその定義閉包を追加。68部品のローカル全件gate、Lean の再生77モジュールと独立カーネル28,999宣言、68ヘッダの配布物の結合検査が成功。全件検証と部品のビルド増分の実測は `benchmarks/local/graph-flow/` に保存した。
- 2026-11-27（FlowGraph の push 完了）: `4896e407c2d9cbde17e111920ec48b30b8af0fcb` の [CI 45847283137](https://github.com/RTnF/CompProgLibraryGenerated/actions/runs/45847283137) は12分15秒で成功（最後のジョブまで）。16シャード、証明監査、配布の18ジョブを確認。配布リリースが同じコミットを指し、取得した ZIP とローカルで検査した68ヘッダの ZIP がバイト単位で一致した。記録は `benchmarks/local/graph-flow/`。
- 2026-11-27（TreeSet の移植）: `set/set.hpp` の重複時の件数、不在削除の null アクセス、節点の解放漏れ、コピーから元の集合を破壊できる問題を再現。固定シードから挿入キーを決めた4,096要素の例では、最小キーの検索で4,095回比較した。順序付き集合の候補は非 const の左辺値だけを取る比較・コピーを持つキーにも対応し、原本との有効入力4,000件の照合と試作生成モデルの2型各1,999出力が成功。実装を原本と公開側に移し、正式変換器・台帳・全件gateの検証を進めている。試作の記録は `.cache/wip/tree_set/`。
- TreeSet の正式生成、Lean 公開ルート、テンプレート先行 include、C++ ASan/UBSan、差分各1,999出力が成功。原本の C++ 回帰と変換器への拒否回帰も成功し、原本15宣言を再走査して全137ファイルの台帳を確認した。公開69部品のローカル全件gate、Lean の再生3モジュールと独立カーネル29,082宣言、69ヘッダの配布物の結合検査が成功。既存の定理台帳に変更はなく、公開ルート42件を追加した。全件検証と部品のビルド増分の実測は `benchmarks/local/tree-set/`。
- 2026-11-27（TreeSet の push 完了）: `7b26ae09479ff020763f24a2eaa6c6d3306ded05` の [CI 45854776647](https://github.com/RTnF/CompProgLibraryGenerated/actions/runs/45854776647) は8分42秒で成功（最後のジョブまで）。16シャード、最終監査、配布の18ジョブを確認。配布リリースが同じコミットを指し、取得した ZIP はローカルで検査した69ヘッダの ZIP とバイト単位で一致。記録は `benchmarks/local/tree-set/`。
- 2026-11-27（TreeMultiSet の試作）: `.cache/wip/tree_multiset/` に、全個数削除の返り値、0個追加、空の最小値、不足した列挙引数、コピーの問題の再現を保存。固定シードと親キー列を保持する修正候補は1,000操作のサニタイザ回帰、純粋 Lean の更新と親キー列は2,000操作の照合、純粋定理は固定独立カーネル2,095宣言を検査。ポインタの代わりに添字と安定格納を使う試作も C++ 回帰に通り、生成された挿入・削除の試作モデルとノードの親子添字・件数・部分木の合計が6,771出力一致。全公開 API への機械翻訳と証明、原本修正と登録は続行中。
- TreeMultiSet の添字格納の試作を `verify_arena.sh` で C++ から再生成して検査した。生成モデルで新規割り当てと再利用が正しい単一節点を作ること、解放が空きリストを延ばすこと、部分木合計の再計算、分割が論理 treap の2本と一致して元の節点を分け合うことを証明。対象外のスロットは保存される。生成された分割の手数は高さ `h` に対して `4 + 7h` 以下。fresh Lean と固定独立カーネルの3,193宣言が成功した。ログは `.cache/wip/tree_multiset/arena-audit.log`。
- 分割と結合は占有スロット数から生成関数の固定燃料で停止することまで示した。結合は左右の高さの和を `h` として `3 + 8h` 以下。初期化と添字版の新規キー挿入も純粋モデルへ接続した。挿入後の格納枠数は、挿入前の枠数と挿入後の異なるキー数の最大値に等しく、空き枠が残る限り再利用する。`arena-insert-audit.log` で3,801宣言の独立検査に成功。添字版の C++/Lean の6,771出力も再生成後に再照合した。
- 返り値の変換試作で `std::optional<T>` と `vector<tuple<T, size_t, T>>` を差分検査に追加。値タプルの `emplace_back` と、選択された枝だけで `optional::value()` を読む条件式を試作変換器で検査した。`queries_probe.hpp` の上下隣接キー、順位、k番目、最小・最大、親キーつき全列挙と範囲列挙が C++/Lean の979出力で一致。更新系の独立検査済み生成ファイルは試作変換器更新後も再生成一致。削除は `GeneratedErase.lean` で一致キー・左右の生成再帰分岐を分解済み。残りは削除と空きリスト・公開戻り値の接続、個数変更、検索・列挙の証明、共有乱数・出力・コピーと正式登録。親の既定値 `-1` は元の C++ 条件式の型変換を保つ。
- TreeMultiSet の統合試作 `.cache/wip/tree_multiset/optional/unified_probe.hpp` で、生成された削除・探索・個数変更を純粋 treap へ接続。全削除は空きリストへ節点を1枠返して格納枠数を保ち、部分削除は節点を保持する。元の固定シードから共有優先度を生成する状態の更新、`add`、個数指定削除、`remove_all`、`count`、`size` の戻り値と停止を証明した。更新・両端/上下隣接・k番目・順位・親キー付き全列挙と半開区間列挙・`verify()` は共通モデルからの証明を通し、`arena-queries-audit.log` の独立カーネルで4,732宣言が成功。更新2,400件で旧修正試作と全親キー列が一致し、整数への暗黙変換と整数からの明示構築を持つキーでも元の条件式が選ぶ親キーと一致した。
- `std::cout` を既存の抽象ストリームで扱う試作は、C++ の `aoj_dump(const T&, const T&)` のまま、Lean では入出力状態を受け渡す。2つの集合で交互に更新し、問い合わせと閉区間出力を含めた4,682出力が ASan/UBSan 付き C++ と生成モデルで一致した。出力の数学は `TreapClosedRange.lean`、繰り返しループは `StreamRepeat.lean`、木全体のストリーム証明は `ArenaDump.lean` で作業中。正式な変換器、コピー・ムーブの全仕様の移植、原本修正、公開台帳と全件gateが残る。
- 2026-11-27（TreeMultiSet の正式登録）: 試作でコピー・ムーブと閉区間出力まで含む4,871宣言が独立カーネルを通った。公開ヘッダ、生成モデル、純粋 treap とスロット配置の証明を登録し、定理台帳に28個の公開ルートを追加した。既存の仕様は変わらない。原本の修正を `docs/agent/fixes.md` に記録し、61宣言を再走査した。全137ファイルの台帳照合、C++ サニタイザ、原本と公開版の2,400更新と親キー列、`int`・`long long` 各4,712出力の生成モデル差分が成功した。全70ヘッダの配布ZIPは展開後の結合コンパイルまで検査した。ビルド増分とローカル全件ゲートのログは `benchmarks/local/tree-multiset/`。ゲートの完走、push後の同一SHAのCIと配布は続行中。
- TreeMultiSet は原本の `ll` と同じ `std::int64_t` を既定型にした。deque の確保を最初の挿入まで遅らせ、原本と同じ `noexcept` の既定構築・ムーブを割り当てなしで実装した。この変更で公開 C++ から再生成された Lean モデルはバイト単位で一致。変換器は非公開の所有者を要素列へ対応させ、無条件のサイズ取得、確保なしの挿入、別の所有者のサイズ取得を拒否する。確定版の原本回帰・3型各4,712出力の差分・配布ZIPが成功し、確定版の全件gateを実行中。`set/set.hpp` の公開版にも同じ既定型の差が残っていることを `.cache/wip/tree_set/default-key-regression.log` で再現した。
- TreeMultiSet 確定版で全70部品・201検査のローカル全件gateが成功。最終監査は同一Lean入力の実行結果を再利用した。その実行でLean再生48モジュールと独立カーネル30,454宣言を確認済み。原本台帳137ファイルと展開後の70ヘッダも検査した。配布と30分条件は対象コミットのpush後に確認する。
- TreeMultiSet を `8fdd91fe3f8ec76af6d9c0d34560f86116d152ac` で公開した。[CI 46010878566](https://github.com/RTnF/CompProgLibraryGenerated/actions/runs/46010878566) は push から8分10秒で配布まで全18ジョブを完了。同じコミットを指すリリースの ZIP はローカル検証済み70ヘッダの ZIP と一致した。記録は `benchmarks/local/tree-multiset/`。
- 2026-11-28（TreeSet の順位・順序統計）: 最悪時 `O(log n)` の要件に合わせ、`.cache/wip/tree_set/avl/` で部分木サイズを持つ AVL 木を試作。順位は存在時に0始まりの半開区間、不在時に `{-1, -1}`。上下検索は指定キーを含む。純粋 AVL の挿入・削除が平衡と整列を保ち、高さが `2 * log2(n + 1) + 1` 以下になることを証明した。生成 C++ モデルは有効な節点配置と平衡条件のもとで順位、k番目、上下検索の結果と対数手数上界を証明済み。ASan/UBSan では昇順・降順・混合の計10,000更新と残存キーの削除を検査し、生成モデルとの照合は `int` と `std::int64_t` で各3,256出力が一致。生成更新入口への接続と登録・全件gateが残っているため、新APIは試作に置いている。
- TreeSet の生成モデルで挿入・削除後の平衡と整列、空き枠の再利用、順位・k番目・上下検索を検証し、公開ヘッダと証明に組み込んだ。最小値・最大値は両端の添字を保持して定数時間。追加領域は探索が定数、更新が高さに比例するスタックを使う。格納枠は削除後も再利用のために保持する。公開部品の C++ サニタイザ・テンプレート先行 include、生成一致、原本台帳137ファイル、配布ZIPの結合検査が成功。Lean のビルド増分と全件ゲートのログは `benchmarks/local/tree-set-avl/` に保存。全件ゲート、コミットと push 後の確認を進めている。
- TreeSet の公開入口15件をすべて差分検査し、`int`・`long long`・`std::int64_t` 各3,250出力が一致。旧順序付き集合の変換器回帰は専用の試験用ヘッダに移した。修正後の全件ゲートは70部品・201検査が成功し、Lean の再生21モジュールと独立カーネル31,233宣言を確認した。ローカル結果は `benchmarks/local/tree-set-avl/gate-final.log`。
- C++23 移行を含む作業ツリーでも、TreeSet の C++／Lean 差分テストと独立カーネルによる31,198宣言の検査が成功した。

## 2026-12-02 library3 の移植

- `point`（Geometry/Point.hpp）: push a6a0c23、CI 46806395119 成功 10 分（81 部品）。
- `group_library3`・`mapping_library3`・`monoid_library3`（AlgebraicStructure/*.hpp）: 元の API のまま名前空間 `cp::library3`。変換器は `cp::library3` を透過的に扱い Lean 名前空間 `Proofs.Cpp.Gen.library3` に出す（`TRANSPARENT_NAMESPACES`）。異なるテンプレート引数の積は `Cpp.MulResult`。差分ハーネスは `cp::library3::` 修飾、整数の MulResult/AddResult インスタンスを生成。`tools/public.py` は `ClassTemplateDecl:ns::Name` を許す。
- library3 の他の行（グラフ・数論・セグ木・ModInt）は公開部品に統合済みと台帳を更新。
- push ed413f4（CI 46814535280 成功）、1108bcd（`interval` の `constexpr`・入出力演算子を復元、CI 46816436518 成功。shard 12 の crates.io 接続失敗は再実行で成功）。84 部品。
- 台帳 `docs/experiments_status.md`: experiments/library と library3 の全ヘッダーに行があり「未」はない。規則違反一覧の項目はすべて解消済みと確認した。

## 2026-12-02 浮動小数の丸め誤差と graph_matrix の経路（push 待ち）

- `long double` を演算ごとの最近接丸め `roundLD = roundP 64`（`Proofs/Cpp/Lib/Real.lean`）でモデル化。翻訳は `long double` の `+ - * /`・リテラルに丸めを入れる（`float`/`double` は拒否）。`tests/test_round_model.py` で float/double/long double の 3600 演算がハードウェアと一致。誤差 `roundP_err`（相対 `2^-p`）、整数の厳密性 `roundP_int`（`Proofs/Cpp/Lib/RoundLD.lean`）。
- テンプレート引数の浮動小数は `Flt p`（`Real.lean`、Mathlib なし: Monoid の既存の文の型を変えないため）、誤差の伝播は `Approx`/`AV`/`Tracks`（`Lib/LongDouble.lean`）。幾何の誤差定理 `Geometry/Float.lean`、整数座標の long double 凸包 `Geometry/FloatHull.lean`、任意の `T` の凸包の実行定理 `Geometry/HullT.lean`。group/monoid/monoid_lazy と library3 版の浮動小数の誤差定理。Max/Min は無限大つきの `XF`。
- Mathlib 監査に Order.Field.Power、Data.Rat.Floor、Order.BigOperators.Group.Finset を追加（監査成功）。
- graph_matrix: 距離が `UNREACHABLE` ⇔ 到達不能（`distance_unreachable_iff`、閉路除去 `shorten`）、到達可能なら経路は空でない（`shortest_path_nonempty`、in-place ループの不変条件 `MInv`/`parent_unreach`、`get_shortest_path_spec` に `EmptyWit` を追加）。`Proofs/Math/GraphMatrixReach.lean`。
- 残り: segment_tree_beats の償却 O(log² n)（現状は各操作 O(n) を証明）、is_prime の `MRWitnessSet` は公表された計算結果を仮説として明示（Lean では証明不能な規模）。
