"""Differential test commands for cp::library3::Affine (library/algebraic_structure/mapping_library3.hpp).

Small values: the constructors, ide, apply<long long>, compose on all pairs, inv (nonzero a only), fields."""
lines = []
affs = [(1, 0), (2, 3), (-1, 5), (3, -4), (-6, -2), (1, 1)]
lines.append("new Affine.init_0")
for a, b in affs:
    lines.append(f"new Affine.init_T_T {a} {b}")
m = len(affs) + 1
lines.append("call Affine.ide")
for k in range(m):
    lines.append(f"field Affine.a {k}")
    lines.append(f"field Affine.b {k}")
    lines.append(f"do Affine.inv {k}")
    for x in (0, 1, -3, 1000):
        lines.append(f"do Affine.apply {k} {x}")
    for j in range(m):
        lines.append(f"call compose {k} {j}")
print("\n".join(lines))
