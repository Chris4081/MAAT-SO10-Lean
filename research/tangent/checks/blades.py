"""Sparse exterior algebra in ten orbitals.

Each blade is coded by an integer bit mask. Coefficients in a given
calculation may be integers, exact rational intervals or polynomials.
The dot product and contractions here use real coordinates. The two
channels are evaluated separately at the real reference point.
"""

from itertools import combinations as choose

zero = 0


def add(d, k, z):
    if z:
        a = d.get(k, 0) + z
        if a:
            d[k] = a
        else:
            d.pop(k, None)


def dot(a, b):
    return sum((a[i] * b[i] for i in a.keys() & b.keys()), zero)


def scale(a, c):
    return {i: c * x for i, x in a.items() if c * x}


def combine(a, b, c=1):
    r = a.copy()
    for i, x in b.items():
        add(r, i, c * x)
    return r


def bitset(indices):
    return sum(1 << j for j in indices)


def bits(mask):
    return (1 << i for i in range(10) if mask >> i & 1)


def sg(a, b):
    return -1 if sum((b & (u - 1)).bit_count() for u in bits(a)) % 2 else 1


def wedge(a, b):
    r = {}
    for i, x in a.items():
        for j, y in b.items():
            if not i & j:
                add(r, i | j, sg(i, j) * x * y)
    return r


def transitions(a, b, m=1):
    # m-body contraction matrix, unnormalized trace binom(4,m)*N
    r = {}
    for i, x in a.items():
        for j, y in b.items():
            for S in choose(bits(i & j), 4 - m):
                z = sum(S)
                add(r, (i ^ z, j ^ z), sg(i ^ z, z) * sg(j ^ z, z) * x * y)
    return r


def flow(X, i, j, imag):
    r = {}
    for mask, x in X.items():
        for p, q, c in ((1 << i, 1 << j, 1), (1 << j, 1 << i, 1 if imag else -1)):
            if mask & q and not mask & p:
                z = mask ^ q
                add(r, z | p, c * sg(q, z) * sg(p, z) * x)
    return r


def edge(i, j):
    return (3 << (2 * i)) | (3 << (2 * j))


masks = [bitset(A) for A in choose(range(10), 4)]
