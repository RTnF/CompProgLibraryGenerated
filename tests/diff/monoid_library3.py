"""Differential test commands for cp::library3::MonoidMul (library/algebraic_structure/monoid_library3.hpp)."""
lines = ["new MonoidMul.init_0"]
vals = [0, 1, -1, 7, -12, 30000]
for v in vals:
    lines.append(f"new MonoidMul.init_T {v}")
lines.append("call MonoidMul.e")
for k in range(len(vals) + 1):
    lines.append("field MonoidMul.x %d" % k)
    for j in range(len(vals) + 1):
        lines.append(f"call op {k} {j}")
print("\n".join(lines))
