# binary_trie（二分トライ）

`library/set/binary_trie.hpp` のクラス `cp::BinaryTrie<B>` は、`B` ビットの非負整数の多重集合を二分トライで管理する。元のソース（`experiments/`）にはなく、ライブラリの拡充として追加した。

## BinaryTrie

- `BinaryTrie<B = 30>()`: 空の多重集合。
- `insert(x)`: `x` を 1 個加える。`erase(x)`: `x` を 1 個除く（前提: `count(x) ≥ 1`）。
- `count(x)`: `x` の個数。`size()`: 要素数。
- `min_xor(x)`: 要素 `y` についての `x xor y` の最小値（前提: `size() ≥ 1`）。
- `kth(k)`: 小さい方から `k` 番目（0 始まり）の要素（前提: `0 ≤ k < size()`）。

条件と計算量:

- 値は `unsigned long long`。前提: `0 ≤ x < 2^B`、`0 ≤ B ≤ 63`、要素数と節点数（`1 + B ×` 挿入回数）が `2^31` 未満。
- 計算量: 各操作 `O(B)`。領域は挿入 1 回あたり高々 `B` 節点。

## 実装

節点 0 を根とし、各節点に子 2 つ（なければ `-1`）と部分木の要素数を持つ。`insert` は上位ビットから下り、ない子を作って数を 1 増やす。`erase` は同じ経路の数を 1 減らす（節点は残す）。`min_xor` は各ビットで `x` と同じビットの子に要素があればそちらへ、なければ反対へ進む。`kth` は 0 側の子の要素数と `k` を比べて下る。

## 検証（新方式、`docs/translation.md`）

`verifier/lean_translate.py` がヘッダから `Proofs/Cpp/Gen/BinaryTrie.lean` を生成する。`Proofs/Cpp/BinaryTrie.lean` で次を証明する。

- 接頭辞 `pfx B d x = x / 2^(B-d)` と、1 段下の接頭辞 `2 pfx + bit`（`pfx_succ`）。UInt64 のビット演算との対応（`bit_u64`、`or_bit_u64`）。
- 状態の不変条件 `TInv B S st pre`:
  - 各節点 `v` は接頭辞 `pre v =（深さ, ビット列）` を表す。
  - 節点は根からの木をなす（`Shape`: 接頭辞は重複しない、子は 1 段下の接頭辞、根以外は誰かの子）。
  - `cnt[v]` は `S` のうち接頭辞が `pre v` の要素数。ない子の接頭辞を持つ要素はない。
- `insert_spec`: `TInv S` から `TInv (S ++ [x])`。手数 `1 + 4B` 以下。降下中の不変条件 `LInv` と、既存の子へ進む段 `step_old`・節点を作る段 `step_new`。
- `erase_spec`: `x ∈ S` のとき `TInv (S.erase x)`。`count_spec`: `S.count x`。`size_spec`: `S.length`。
- `min_xor_spec`: 戻り値は `S` のある `y` の `x xor y` で、すべての `y` について `x xor y` 以下。上位から決めたビットが最適であることを不変条件 `MInv` で保つ。
- `kth_spec`: 戻り値 `r` は `#{y < r} ≤ k < #{y ≤ r}`（`k` 番目に小さい値の特徴づけ）。
- `init_spec`: 空集合で `TInv`。各操作の手数は `O(B)`。

差分テスト（`tests/diff/binary_trie.py`、`B = 3, 30, 63`）と C++ のテスト（`tests/binary_trie.cpp`、`std::multiset` との比較）で翻訳と実装を確かめる。

## 元のソースからの変更

- 元のソースはない（新規）。
