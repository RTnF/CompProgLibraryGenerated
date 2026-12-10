"""Differential test commands for SlopeTrick (verifier/diff_harness.py)."""
import random

rng = random.Random(20261210)
print("new SlopeTrick.init")
print("do SlopeTrick.min_ 0")
print("do SlopeTrick.argmin_left 0")
print("do SlopeTrick.argmin_right 0")
for k in range(1, 9):
    print("new SlopeTrick.init")
    for _ in range(60):
        a = rng.randint(-20, 20)
        f = rng.choice(["add_plus", "add_minus", "add_abs", "add_plus", "add_minus", "add_abs", "add_all", "shift",
                        "slide", "clear_left", "clear_right"])
        if f == "slide":
            print(f"do SlopeTrick.slide {k} {a} {a + rng.randint(0, 5)}")
        elif f.startswith("clear"):
            if rng.random() < 0.4:
                print(f"do SlopeTrick.{f} {k}")
        else:
            print(f"do SlopeTrick.{f} {k} {a}")
        for g in ("min_", "argmin_left", "argmin_right"):
            print(f"do SlopeTrick.{g} {k}")
