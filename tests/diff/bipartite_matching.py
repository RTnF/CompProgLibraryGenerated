"""Cases for the generated bipartite maximum matching model."""

import random


def case(left_size, right_size, edges):
    print("call bipartite_matching", left_size, right_size, len(edges),
          *(endpoint for edge in edges for endpoint in edge))


case(0, 0, [])
case(0, 4, [])
case(3, 0, [])
case(3, 3, [(0, 1), (0, 1), (0, 0), (1, 2), (1, 1), (2, 2)])
rng = random.Random(20261208)
for _ in range(200):
    left = rng.randrange(11)
    right = rng.randrange(11)
    edges = [(rng.randrange(left), rng.randrange(right))
             for _ in range(rng.randrange(41))] if left and right else []
    case(left, right, edges)
