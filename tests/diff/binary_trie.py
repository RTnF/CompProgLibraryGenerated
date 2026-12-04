"""Differential commands for the generated BinaryTrie model: random inserts, erases of present values, and queries."""
import random
import sys

bits = int(sys.argv[1]) if len(sys.argv) > 1 else 30
rng = random.Random(20261204)
lines = []
multisets = []
for _ in range(40):
    lines.append("new BinaryTrie.init")
    multisets.append([])
for _ in range(3000):
    k = rng.randrange(len(multisets))
    s = multisets[k]
    x = rng.randrange(1 << bits) if rng.random() < 0.5 else rng.randrange(min(8, 1 << bits))
    op = rng.random()
    if op < 0.35:
        lines.append(f"do BinaryTrie.insert {k} {x}")
        s.append(x)
    elif op < 0.5 and s:
        y = rng.choice(s)
        lines.append(f"do BinaryTrie.erase {k} {y}")
        s.remove(y)
    elif op < 0.65:
        lines.append(f"do BinaryTrie.count {k} {x}")
    elif op < 0.8 and s:
        lines.append(f"do BinaryTrie.min_xor {k} {x}")
    elif s:
        lines.append(f"do BinaryTrie.kth {k} {rng.randrange(len(s))}")
    else:
        lines.append(f"do BinaryTrie.size_ {k}")
print("\n".join(lines))
