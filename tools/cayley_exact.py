"""Cross-check the algebraic point and two 210 x 210 differential matrices.
Run without -O. These integer/rational checks are outside the Lean kernel.
The signed blade basis is shared with the numerical search. All matrix arithmetic
here uses exact SymPy integers, including ranks of the joint eigenspaces.
"""

from pathlib import Path
import re
import sympy as sp
from search_cayley import row_indices, col_indices, signs, phi, basis, pairs, unit


def coordinates():
    source = (
        Path(__file__).resolve().parents[1] / "MAATSO10" / "Coordinates.lean"
    ).read_text()
    encoded = source.split("def cayleyCoeff")[1].split("noncomputable def")[0]
    pos, neg = encoded.split("else if")
    expected = {
        int(x): sign
        for part, sign in [(pos, 1), (neg, -1)]
        for x in re.findall(r"k == (\d+)", part)
    }
    data = {
        sum(1 << (j - 1) for j in word): int(val)
        for word, val in zip(basis, phi)
        if val
    }
    assert data == expected and len(data) == 14
    print("Cayley coordinates agree with all 14 signed masks of Coordinates.lean")


def radial():
    t = sp.Symbol("t")
    a = sp.Rational("0.08355109347883612")
    b = sp.Rational("0.14786264428575807")
    v = sp.expand(3 * (14 * t**2 - 1) ** 2 + 588 * a * t**4 - 168 * b * t**3)
    d = sp.expand(9 * (168 * t**3) ** 2 + 8 * 14 * t**2 * v)
    eq = sp.cancel((sp.diff(v, t) * d - v * sp.diff(d, t)) / t)
    interval = (
        sp.Rational("0.25808139045131233211842875"),
        sp.Rational("0.25808139045131233211842876"),
    )
    assert sp.Poly(eq, t).count_roots(*interval) == 1
    assert eq.subs(t, interval[0]) < 0 < eq.subs(t, interval[1])
    small = [
        (left, right)
        for (left, right), m in sp.intervals(sp.Poly(eq, t), eps=sp.Rational("1e-51"))
        if interval[0] < left <= right < interval[1]
    ]
    assert len(small) == 1
    u = sum(small[0]) / 2
    k = (-288 * v / d).subs(t, u)
    print("One root in Lean interval (Sturm count)")
    print("Midpoint estimates for t, k, N")
    print(*(sp.N(z, 36) for z in [u, k, 14 * u**2]))
    top = 8 * b**2 / (3 - (3 + 7 * a / 8) * ((6 + 2 * b**2 / 9) / (6 + 7 * a / 4)) ** 2)
    print("Scalar upper endpoint", sp.N(top, 30))


def family():
    # Coordinates of (s+d)e1234 + (s-d)e5678 + z(Phi-e1234-e5678).
    s, d, z = sp.symbols("s d z")
    e, f = unit("1234"), unit("5678")
    x = sp.Matrix(
        [
            int(a) * (s + d) + int(b) * (s - d) + int(c) * z
            for a, b, c in zip(e, f, phi - e - f)
        ]
    )
    Q = sp.zeros(45, 45)
    for m, (i, j, sig) in enumerate(zip(row_indices, col_indices, signs.ravel())):
        Q[int(i), int(j)] = int(sig) * x[m // 6]
    n = x.dot(x)
    c = (Q**3).trace()
    p = 6 * n**2 - (Q**4).trace()
    assert sp.expand(n - 2 * (s**2 + d**2 + 6 * z**2)) == 0
    assert sp.expand(c - 24 * z**2 * (3 * s + 4 * z)) == 0
    assert sp.expand(p - 3 * n**2 + 48 * d**2 * (s**2 - 2 * z**2)) == 0
    print("Three-parameter family: all polynomial coefficients of N, C and P agree")


def matrices():
    p = sp.SparseMatrix([int(z) for z in phi])
    assert p.dot(p) == 14
    flat = [
        (int(i), int(j), int(f))
        for i, j, f in zip(row_indices, col_indices, signs.ravel())
    ]
    assert len(flat) == len(set((i, j) for i, j, f in flat)) == 210 * 6
    R = [
        sp.SparseMatrix(45, 45, {(i, j): f for i, j, f in flat[6 * a : 6 * a + 6]})
        for a in range(210)
    ]
    Q = sum((R[i] * p[i] for i in range(210) if p[i]), sp.zeros(45, 45)).as_immutable()
    Q = sp.SparseMatrix(Q)
    Q2 = Q * Q
    assert Q == Q.T and Q2.trace() == 84 and (Q2 * Q).trace() == 168
    assert 6 * 14**2 - (Q2 * Q2).trace() == 588

    def contract(Z):
        return sp.SparseMatrix(
            [
                sum(f * Z[i, j] for i, j, f in flat[a : a + 6])
                for a in range(0, len(flat), 6)
            ]
        )

    assert 3 * contract(Q2) == 36 * p
    assert 24 * 14 * p - 4 * contract(Q2 * Q) == 168 * p
    eye = sp.SparseMatrix.eye(210)
    hc = 3 * sp.SparseMatrix.hstack(*(contract(m * Q + Q * m) for m in R))
    hp = (
        24 * 14 * eye
        + 48 * p * p.T
        - 4
        * sp.SparseMatrix.hstack(*(contract(m * Q2 + Q * m * Q + Q2 * m) for m in R))
    )
    assert hc == hc.T and hp == hp.T and hc * hp == hp * hc
    assert hc * p == 72 * p and hp * p == 504 * p
    print("hP hC joint dimension")
    count = 0
    for a, b in [
        (168, -12),
        (168, 36),
        (216, 0),
        (264, 18),
        (280, -6),
        (328, -6),
        (504, 72),
    ]:
        dimension = 210 - sp.SparseMatrix.vstack(hp - a * eye, hc - b * eye).rank()
        assert dimension > 0
        count += dimension
        print(a, b, dimension)
        if (a, b) == (504, 72):
            assert dimension == 1
        elif (a, b) == (168, 36):
            assert dimension == 23
        else:
            assert a >= 168 and b <= 36
    assert count == 210
    tangent = sp.SparseMatrix.zeros(210, 45)
    for col, (i, j) in enumerate(pairs):
        for blade, scale in zip(basis, p):
            if scale == 0 or (i in blade) == (j in blade):
                continue
            src, dst, sign = (i, j, 1) if i in blade else (j, i, -1)
            word = tuple(dst if a == src else a for a in blade)
            sign *= (-1) ** sum(
                x > y for q, x in enumerate(word) for y in word[q + 1 :]
            )
            tangent[basis.index(tuple(sorted(word))), col] += sign * scale
    assert tangent.rank() == 23
    assert hp * tangent == 168 * tangent and hc * tangent == 36 * tangent
    print("Infinitesimal rotations span the (168,36) block of dimension 23.")
    print("One radial and 186 transverse directions remain.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    print("SymPy", sp.__version__)
    coordinates()
    radial()
    family()
    matrices()
