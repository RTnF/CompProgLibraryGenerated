"""Differential test commands for cp::library3::GroupSum / GroupAffine (library/algebraic_structure/group_library3.hpp).

Small values: the constructors, e, op on all pairs, inv (nonzero a only for GroupAffine, as C++ divides by a), fields."""
lines = []
sums = [0, 1, -1, 7, -12, 10**9]
lines.append("new GroupSum.init_0")
for v in sums:
    lines.append(f"new GroupSum.init_T {v}")
n = len(sums) + 1
lines.append("call GroupSum.e")
for k in range(n):
    lines.append(f"field GroupSum.x {k}")
    lines.append(f"do GroupSum.inv {k}")
    for j in range(n):
        lines.append(f"call op_GroupSum_GroupSum {k} {j}")
affs = [(1, 0), (2, 3), (-1, 5), (3, -4), (-6, -2), (1, 1)]
lines.append("new GroupAffine.init_0")
for a, b in affs:
    lines.append(f"new GroupAffine.init_T_T {a} {b}")
m = len(affs) + 1
lines.append("call GroupAffine.e")
for k in range(m):
    lines.append(f"field GroupAffine.a {k}")
    lines.append(f"field GroupAffine.b {k}")
    lines.append(f"do GroupAffine.inv {k}")
    for j in range(m):
        lines.append(f"call op_GroupAffine_GroupAffine {k} {j}")
print("\n".join(lines))
