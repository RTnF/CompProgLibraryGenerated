"""Differential test commands for Tree<long long, Edge<long long>> (verifier/diff_harness.py).

Random trees (random parents, relabelled vertices, random edge directions and nonnegative costs) built with the
four constructors: edge lists with and without costs (rooted at a random vertex), a parent array with a root, and a
parent array whose root is found (parent[r] = r or negative). For each tree: the rows (operator[], with the edge ids
of the shared Edge<long long> counter), diameter, height, depth, cost_depth, path for all pairs, build_ancestor,
ancestor up to the depth, lowest_common_ancestor and distance for all pairs."""
import random

rng = random.Random(20261129)
lines = []
count = 0


def new(line):
    global count
    lines.append(line)
    count += 1
    return count - 1


def arr(xs):
    return f"{len(xs)} " + " ".join(map(str, xs)) if xs else "0"


for trial in range(160):
    n = rng.randint(1, 9)
    perm = list(range(n))
    rng.shuffle(perm)
    par = [0] * n
    for i in range(1, n):
        par[perm[i]] = perm[rng.randrange(i)]
    root = perm[0]
    kind = trial % 4
    if kind < 2:
        fr, to, co = [], [], []
        for i in range(1, n):
            a, b = perm[i], par[perm[i]]
            if rng.random() < 0.5:
                a, b = b, a
            fr.append(a)
            to.append(b)
            co.append(rng.randint(0, 10**6))
        r = rng.randrange(n)
        if kind == 0:
            k = new(f"new Tree.init_int_vec_vec_vec_cstate {r} {arr(fr)} {arr(to)} {arr(co)}")
        else:
            k = new(f"new Tree.init_int_vec_vec_cstate {r} {arr(fr)} {arr(to)}")
        depth_root = r
    else:
        p = par[:]
        p[root] = root if rng.random() < 0.5 else -1
        if kind == 2:
            k = new(f"new Tree.init_int_vec_cstate {root} {arr(p)}")
        else:
            k = new(f"new Tree.init_vec_cstate {arr(p)}")
        depth_root = root
    for v in range(n):
        lines.append(f"do Tree.op_index {k} {v}")
        lines.append(f"do Tree.depth {k} {v}")
        lines.append(f"do Tree.cost_depth {k} {v}")
    lines.append(f"do Tree.diameter {k}")
    lines.append(f"do Tree.height {k}")
    for u in range(n):
        for v in range(n):
            lines.append(f"do Tree.path {k} {u} {v}")
    lines.append(f"do Tree.build_ancestor {k}")
    for v in range(n):
        for i in range(n):
            lines.append(f"do Tree.ancestor {k} {v} {i}")
    for u in range(n):
        for v in range(n):
            lines.append(f"do Tree.lowest_common_ancestor {k} {u} {v}")
            lines.append(f"do Tree.distance {k} {u} {v}")
print("\n".join(lines))
