"""Exact regression checks for the ordered partial traces. No proof input.

Only integer pairs (real part, imaginary part) occur before the final
normalisation. Exercise complex phases and a state outside the paired orbits.
"""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from random import Random

if not __debug__:
    raise SystemExit("Run without -O")


def sign(order):
    return (-1) ** sum(a > b for a, b in combinations(order, 2))


def norm(z):
    return z[0]**2 + z[1]**2


def multiply(x, y):
    a, b = x
    c, d = y
    return a*c - b*d, a*d + b*c


def add(target, key, z, factor=1):
    a, b = target.get(key, (0, 0))
    target[key] = (a + factor*z[0], b + factor*z[1])


def partial_trace(x, k, n):
    columns = defaultdict(list)
    for indices, (a, b) in x.items():
        assert len(indices) == 4 and tuple(sorted(set(indices))) == indices
        for perm in permutations(indices):
            s = sign(perm)
            columns[perm[k:]].append((perm[:k], (s*a, s*b)))
    gram = {}
    for rows in columns.values():
        for i, u in rows:
            for j, (a, b) in rows:
                add(gram, (i, j), multiply(u, (a, -b)))
    assert sum(a for (i, j), (a, _) in gram.items() if i == j) == 24*n
    for (i, j), (a, b) in gram.items():
        assert gram[j, i] == (a, -b)
    return Q(sum(map(norm, gram.values())), (24*n)**2), gram


def check(x):
    n = sum(map(norm, x.values()))
    p1, gram = partial_trace(x, 1, n)
    p2, _ = partial_trace(x, 2, n)
    square = {}
    for a, b in combinations(x, 2):
        if set(a).isdisjoint(b):
            add(square, tuple(sorted(a+b)), multiply(x[a], x[b]), 2*sign(a+b))
    w = Q(sum(map(norm, square.values())), n*n)
    assert w == 2 - 32*p1 + 36*p2
    if p1 == Q(7, 54):
        assert 972*p2 < Q("91.5475") < Q("91.885")
    return p1, 972*p2, gram


def main():
    assert check({(0, 1, 2, 3): (1, 0)})[:2] == (Q(1, 4), 162)
    pairs = [(i, i+1) for i in range(0, 10, 2)]
    edges = [a+b for a, b in combinations(pairs, 2)]
    phases = [(1, 0), (0, 1), (-1, 0), (0, -1)]
    scores = set()
    for trial in product(phases, repeat=3):
        x = dict.fromkeys(edges, (1, 0))
        x[edges[0]] = (3, 0)
        x.update(zip(edges[1:4], trial))
        p, value, _ = check(x)
        assert p == Q(7, 54)
        scores.add(value)
    assert max(scores) == 89 and len(scores) > 1
    print("64 phase assignments at p1 = 7/54, distinct scores:", *sorted(scores))

    # Integer squared weights 4, 2, 2, 1. No two determinants share a triple.
    control = {(1, 2, 6, 8): (2, 0), (0, 1, 7, 9): (1, 1),
               (1, 3, 4, 8): (1, -1), (3, 5, 7, 9): (0, 1)}
    p, score, g = check(control)
    assert p == Q(7, 54)
    assert all(v == (0, 0) for (a, b), v in g.items() if a != b)
    occupations = sorted(Q(4*v[0], 24*9) for (a, b), v in g.items() if a == b)
    assert occupations == [Q(i, 9) for i in (1, 2, 2, 3, 3, 3, 4, 4, 6, 8)]
    print("Non-paired control at p1 = 7/54, score:", score)
    rng = Random(915475)
    for _ in range(5):
        check({i: (rng.randrange(-5, 6), rng.randrange(-5, 6))
               for i in combinations(range(10), 4)})
    print("Ordered traces and exterior squares agree exactly, including five dense controls.")


if __name__ == "__main__":
    main()
