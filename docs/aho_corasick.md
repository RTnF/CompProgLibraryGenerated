# aho_corasick（Aho-Corasick 法・複数パターンの出現数）

`library/string/aho_corasick.hpp` は複数パターンの出現回数を一度の走査で数えるクラス `cp::AhoCorasick` である。元のソース（`experiments/`）にはなく、ライブラリの拡充として追加した。

## AhoCorasick

- `AhoCorasick(int sigma, const vector<vector<int>>& patterns)`: 記号 `0..sigma-1` 上のパターン列からオートマトンを作る。
- `AhoCorasick(const vector<string>& patterns, char base, int sigma)`: 文字 `c` を記号 `c - base` に写して同じものを作る。
- `count_all(const vector<int>& text)`: 長さ `|patterns|` の `vector<long long>` を返す。`[id]` は `text` の中で `patterns[id]` が現れる位置の数。重なる出現は別に数え、空パターンは `|text| + 1` か所すべてに現れ、等しいパターンは同じ数になる。
- `count_all(const string& text)`: 文字 `c` を `c - base` に写してから数える。結果は元の文字列での出現数に等しい（引き算は単射なので）。

例: `AhoCorasick({"he", "she", "his", "hers", "", "s"}, 'a', 26).count_all("ushersheis")` → `{2, 2, 0, 1, 11, 3}`。

## 条件と計算量

- 前提: すべての記号（文字列版では `c - base`）が `[0, sigma)` にある。パターンの長さの合計と `|text|` は `2^30` 未満。
- 時間: 構築 `O(sigma · (1 + L))`（`L` はパターンの長さの合計）、`count_all` は `O(|text| + L + |patterns|)`。出現の総数には依存しない。
- 領域: `O(sigma · (1 + L))`。

## 実装

`add` がパターンを 1 本ずつトライに挿入し（欠けた遷移は `-1`）、終点の節点を `node_of` に記録する。`link` は根の行を埋めてから幅優先順 `order` に節点を処理し、`link_row(v)` が `v` の各記号 `c` について、子がなければ遷移を `next[fail[v]][c]` で補い、子 `u` があれば `fail[u] = next[fail[v]][c]` として `u` を待ち行列に加える。`count_all` は完全な遷移表でテキストを走査して各節点の訪問回数を数え、`order` の逆順に `visits[fail[u]] += visits[u]` と失敗木の部分木和を取ってから `node_of` で読む。

## 検証（新方式、`docs/translation.md`）

`verifier/lean_translate.py` がヘッダ（クラス全体）から `Proofs/Cpp/Gen/AhoCorasick.lean` を生成する。

- `Proofs/Math/AhoCorasickMath.lean`: 最長のトライ接尾辞 `Longest` と失敗リンク `Failure` の性質（子があれば子、なければ失敗先の遷移：`child_transition`・`missing_child_transition`、失敗リンクの再帰式 `failure_child`、走査後の状態 `scan_spec`）。ラベル付き節点 `Nodes`、失敗関数 `FailOk`、順序 `OrderOk`、失敗木の部分木 `Below` と、逆順の累積で部分木和が得られること。
- `Proofs/Cpp/AhoCorasickTrie.lean`: 挿入の不変条件 `Shape`（ラベルは単射、辺は `-1` か子のラベル `lab v ++ [c]`、子のラベルを持つ節点への辺は必ずある、ラベル集合はパターンの接頭辞全体、記号は `[0, sigma)`）。`add_spec`: 挿入後も `Shape` を保ち、パターンの節点を記録する。手数は `2 + |p| (sigma + 3)` 以下。
- `Proofs/Cpp/AhoCorasickLink.lean`: 幅優先の不変条件 `LInv`（`order` の先頭 `i` 個の行は完成していて各遷移が最長のトライ接尾辞、`order` は重複のない根から始まるラベル長の昇順、`order` の中身は根と処理済みの節点の子、待ち行列の節点の失敗リンクは正しい）と行の処理 `link_row_spec`、1 段の前進 `link_advance`、根の行 `root_linv`。`link_spec`: 結果は `Ready`（完全な遷移表・失敗関数・順序・パターンの節点）。手数は `3 + 2 sigma + N (2 sigma + 2)` 以下（`N` は節点数）。
- `Proofs/Cpp/AhoCorasickCount.lean`: `count_all_spec`: `Ready` のもとで結果の `[j]` は出現数 `occurrences P[j] text`（`text` の各接頭辞のうち `P[j]` を接尾辞に持つものの数）。手数は `2N + |text| + 3 |P|`。
- `Proofs/Cpp/AhoCorasick.lean`: `build_spec`、`symbols_spec`、公開定理（`Spec` 名前空間）。
  - `init_int_vec`: 整数列版の構築は `Ready`。手数は `7 + 3 sigma + 3 |P| + L (sigma + 3) + (1 + L)(2 sigma + 2)` 以下。
  - `init_vec_int_int`: 文字列版の構築は `c - base` に写したパターンで `Ready`、`base` を保つ。
  - `count_all`、`count_all_string`（手数 `2 + 2N + 4 |text| + 3 |P|`）、`shifted`（`base` を引いても出現数は変わらない）。

差分テスト（`tests/diff/aho_corasick.py`、空パターン・重複・空テキストを含む乱択の小さな入力で両方のオーバーロード）と C++ のテスト（`tests/aho_corasick.cpp`、素朴な検索との比較 3000 ケースと大きな入力の抜き取り）で翻訳と実装を確かめる。

## 元のソースからの変更

- 元のソースはない（新規）。
