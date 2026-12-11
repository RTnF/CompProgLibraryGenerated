# SequenceTreap（列の平衡二分木）

`library/array/sequence_treap.hpp` の `cp::SequenceTreap` は、整数の列への挿入・削除・区間反転・区間和・要素取得を、1操作あたり期待 `O(log n)` で行う。元のソース（`experiments/`）にはなく、ライブラリの拡充として追加した。

## 使い方

| 操作 | 内容 | 前提 |
| --- | --- | --- |
| `SequenceTreap()`、`SequenceTreap(v)` | 空の列、`v` と同じ列 | |
| `size()` | 要素数 `n`（`O(1)`） | |
| `insert(i, x)` | `i` 番目の要素の前に `x` を挿入する | `0 <= i <= n` |
| `erase(i)` | `i` 番目の要素を削除する | `0 <= i < n` |
| `reverse(l, r)` | `[l, r)` の要素を逆順にする | `0 <= l <= r <= n` |
| `sum(l, r)` | `[l, r)` の要素の和 | `0 <= l <= r <= n` |
| `get(i)` | `i` 番目の要素 | `0 <= i < n` |

添字は0始まり。要素の任意の部分の和が `long long` に収まり、挿入の総数（構築時の要素を含む）が `2^31 - 1` 未満であることを前提とする。計算量: `size` 以外の操作は期待 `O(log n)`、列からの構築は期待 `O(n log n)`。領域は挿入の総数 `q` に対して `O(q)` で、削除した要素の領域は再利用しない。`sum` と `get` も木の形を変えるため、const ではない。

## 実装

優先度を持つ二分木（treap）を、位置での分割 `sequence_split` と連結 `sequence_merge` で操作する。優先度は固定の種の xorshift で作る。反転は部分木に印を付け、たどるときに子へ伝える。節点は配列に置き、0番の節点を空の木とする。

## 検証（新方式、`docs/translation.md`）

`verifier/lean_translate.py` がヘッダから `Proofs/Cpp/Gen/SequenceTreap.lean` を生成する。`Proofs/Math/SequenceTreapMath.lean` と `Proofs/Cpp/SequenceTreap.lean` で次を証明する。

- `insert_spec`、`erase_spec`、`reverse_spec`、`sum_spec`、`get_spec`、`size_spec`、`init_spec`、`init_vec_spec`: 各操作の結果が、通常の列に対する操作の結果と一致すること。これは優先度の値によらずに成り立つ。
- 手数は、操作の位置で列を分けた3つの部分から決まる `work` によって `17 + 20 work` 以下に収まる（どの優先度でも成り立つ）。構築の手数は、先頭からの各部分の `rc` の和で抑えられる。
- `expected_work`: 優先度の大小の順序が一様な順列であるとき、`work` の平均は `4 (log2 n + 1)` 以下である。`expected_recs` は `rc` について同じことを述べ、平均は `log2 n + 1` 以下である。`work_order` は `work` が優先度の大小の順序だけで決まることを述べる。

期待時間は、優先度が独立で一様な乱数であり、操作の列が優先度によらずに決まることを前提とする（`docs/architecture.md` の乱択の方針）。固定の種の xorshift がこれを満たすことは証明していない。

証明の要点:

- `Rep a t l`: 木 `t` が節点の列 `l` を表す。反転の印、部分木の大きさと和、優先度の順序（親は子以上）を含む。
- `rc_max`、`split_rec_spec`、`merge_rec_spec`: 分割と連結で訪れる節点の数は、分割点から左右に優先度の最大値が更新される回数以下である。
- `tops_mul`、`sum_recs`、`harm_le`: 長さ `m` の列で最大値が更新される回数の平均は調和数 `1 + 1/2 + ... + 1/m` に等しい。

差分テスト（`tests/diff/sequence_treap.py`）と C++ のテスト（`tests/sequence_treap.cpp`、`std::vector` との比較）で翻訳と実装を確かめる。

## 元のソースからの変更

- 元のソースはない（新規）。
