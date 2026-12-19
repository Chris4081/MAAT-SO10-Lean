"""Finite Clifford trace checks and a polynomial identity for the annihilator.
Independent of Lean. Axis a=0,...,9 denotes mathematical axis a+1.
Only integer phases and integer polynomials are used.
"""

import itertools as it
import sympy as sp
from search_cayley import row_indices, col_indices, signs, basis


def bit(n):
    return 1 << n


def gamma(m, a):
    # gamma_(2j) = exterior + contraction, gamma_(2j+1) = i(exterior - contraction)
    j = a // 2
    phase = 2 * ((m & (bit(j) - 1)).bit_count())
    if a % 2:
        phase += -1 if m & bit(j) else 1
    return m ^ bit(j), phase % 4


def act(m, axes):
    phase = 0
    for a in reversed(axes):
        m, k = gamma(m, a)
        phase += k
    return m, phase % 4


def traces():
    for m, i, j in it.product(range(32), range(10), range(10)):
        a, b = act(m, (i, j))
        c, d = act(m, (j, i))
        assert (a, b) == ((m, 0) if i == j else (c, (d + 2) % 4))
    trace = {}
    for mask in range(1024):
        if mask.bit_count() % 2:
            continue
        word = [i for i in range(10) if mask & bit(i)]
        tr = [0, 0]
        for m in range(32):
            if m.bit_count() % 2:
                continue
            u, k = act(m, word)
            if u == m:
                tr[k % 2] += 1 if k < 2 else -1
        trace[mask] = tr
        if not mask:
            assert tr == [16, 0]
        elif mask == 1023:
            assert tr[0] == 0 and abs(tr[1]) == 16
        else:
            assert tr == [0, 0]
    print("Clifford relations, traces of all 512 even words on the even half checked")
    # A product has mask A xor B. Every inversion of distinct generators contributes -1.
    masks = [sum(bit(j - 1) for j in word) for word in basis]
    pos = {m: i for i, m in enumerate(masks)}

    def sign(a, b):
        return (-1) ** sum(x > y for x in basis[a] for y in basis[b])

    rows = [{} for _ in basis]
    for q, (i, j, f) in enumerate(zip(row_indices, col_indices, signs.ravel())):
        rows[q // 6][int(i)] = (int(j), int(f))
    # Enumerate all directed closed paths in Q and accumulate coefficients
    # of tr(Q_a Q_b Q_c). Compare to real parts of tr(S_a S_b S_c)/16.
    pair_to_blade = {
        (i, j): (a, f) for a, row in enumerate(rows) for i, (j, f) in row.items()
    }
    terms = {}
    for a, b in it.product(range(210), repeat=2):
        m = masks[a] ^ masks[b]
        assert trace[m][0] * sign(a, b) == 16 * (a == b)
        for i, (j, f) in rows[a].items():
            if j not in rows[b]:
                continue
            k, g = rows[b][j]
            if (k, i) not in pair_to_blade:
                continue
            c, h = pair_to_blade[k, i]
            key = (a, b, c)
            terms[key] = terms.get(key, 0) + f * g * h
    expected = {
        (a, b, pos[x ^ y]): -sign(a, b)
        for a, x in enumerate(masks)
        for b, y in enumerate(masks)
        if x ^ y in pos
    }
    assert terms == expected
    print(
        "All quadratic trace coefficients and",
        len(terms),
        "nonzero ordered cubics agree",
    )
    print(
        "The volume term has zero real trace. Degree 4 is trace-orthogonal to degrees 0 and 2."
    )


def product(a, b):
    out = {}
    for i, x in a.items():
        for j, y in b.items():
            if i & j:
                continue
            sign = (-1) ** sum(
                (j & (bit(u) - 1)).bit_count() for u in range(5) if i & bit(u)
            )
            out[i | j] = out.get(i | j, 0) + sign * x * y
    return out


def contraction(z, a):
    out = {}
    for i, x in a.items():
        for j, t in enumerate(z):
            if i & bit(j):
                sign = (-1) ** (i & (bit(j) - 1)).bit_count()
                out[i ^ bit(j)] = out.get(i ^ bit(j), 0) + sign * t * x
    return out


def chart():
    # Normalized scalar 1, degree-two part u, degree-four part v.
    u = {m: sp.Symbol("u" + str(m)) for m in range(32) if m.bit_count() == 2}
    v = {m: sp.Symbol("v" + str(m)) for m in range(32) if m.bit_count() == 4}
    uu = product(u, u)
    f = {m: 2 * v[m] - uu[m] for m in v}
    z = [(-1) ** i * f[31 ^ bit(i)] for i in range(5)]

    def check(z, v):
        psi = {0: 1, **u, **v}
        left = contraction(z, psi)
        right = product(contraction(z, u), psi)
        assert all(sp.expand(left.get(m, 0) - right.get(m, 0)) == 0 for m in range(32))

    check(z, v)
    for i in range(5):
        check([int(i == j) for j in range(5)], {m: e / 2 for m, e in uu.items()})
    for m in range(32):
        if m.bit_count() % 2:
            continue
        assert act(m, [2 * i for i in range(5) if m & bit(i)])[0] == 0
    print(
        "Annihilator polynomial identity checked in the scalar chart and the F=0 case"
    )
    print(
        "Even Clifford products send each of the 16 basis words to the scalar up to phase"
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    traces()
    chart()
