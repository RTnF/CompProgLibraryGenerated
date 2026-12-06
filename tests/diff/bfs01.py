"""Cases for the generated 0-1 BFS model."""
import random


def case(n, edges, source):
    print("call bfs01", n, len(edges), *(x for edge in edges for x in edge), source)


case(1, [], 0)
case(5, [(0, 2, 1), (0, 1, 0), (1, 2, 0), (2, 3, 1), (2, 2, 0)], 0)
rng = random.Random(20261206)
for _ in range(200):
    n = rng.randint(1, 11)
    edges = [(rng.randrange(n), rng.randrange(n), rng.randrange(2))
             for _ in range(rng.randrange(40))]
    case(n, edges, rng.randrange(n))
