"""Exact reconstruction of the new two-axis and nested spectrum certificates.

Run with Python and SymPy. This optional calculation reads the Lean source
and writes no files. The Lean proof does not depend on this calculation.
"""
from itertools import combinations_with_replacement
from pathlib import Path
import re

import sympy as sp

if not __debug__:
    raise RuntimeError("Enable assertions for this check")

HERE = Path(__file__).resolve().parent
R = sp.Rational
TARGET = R(497, 400)
LINES = [
    (R(1), R("0.37398"), R("1.748")),
    (R("1.3"), R("0.42467"), R("1.215")),
    (R("1.9"), R("0.50402"), R("0.721")),
    (R("2.1"), R("0.52639"), R("0.63")),
]
ROWS = [
    (R("1.53"), R("1.01"), R("0.423")),
    (R("3.6"), R("2.5"), R("0.4")),
]


def show(expr):
    return str(sp.expand(expr)).replace("**", "^")


def eliminate(expr, variable):
    quad = sp.expand(expr).coeff(variable, 2)
    assert quad < 0
    peak = sp.expand(-expr.diff(variable).subs(variable, 0) / (2 * quad))
    return peak, sp.expand(expr.subs(variable, peak))


def two(norm, m, n, p, h):
    return (4*((1+h)*(n-p)+h*(m-p))*(norm-m-n+p)
            + 6*(m+h*p)*(norm-m+h*(n-p))) / (1+h)


def check_lines():
    m, n, p = sp.symbols("m n p")
    text = (HERE / "Lines.lean").read_text()
    for i, (k, c, h) in enumerate(LINES):
        center, poly = eliminate(two(1, m, n, p, h), p)
        # Compare with n = c - k*m using the slack z = c - k*m - n.
        z = sp.Symbol("z")
        diff = (poly.subs(n, c-k*m) - poly).subs(m, (c-z-n)/k)
        assert all(coef >= 0 for coef in sp.Poly(diff, z, n).coeffs())
        point, value = eliminate(poly.subs(n, c-k*m), m)
        assert value < TARGET
        assert f"{c} < n+{k}*m" in text
        assert f"h ({h}) (by norm_num)" in text
        assert f"sq_nonneg (p-({show(center)}))" in text
        assert f"sq_nonneg (m-{point})" in text
        print(f"Line {i} margin {TARGET - value}")


def nested_polynomials():
    j, t, f, u, x, r, p = sp.symbols("j t f u x r p")
    text = (HERE / "NestedLines.lean").read_text()
    result = []
    for a, b, h in ROWS:
        expr = two(1+a*j, (1+a)*r-a*x, (1+a)*u-a*x, p, h)
        center, poly = eliminate(expr, p)
        joined = (poly + 4*(a+b)*x*(1-j-x) + 6*b*j*(1-j)) / (1+a+b)
        point, envelope = eliminate(joined, x)
        poly = envelope.subs({r: t, u: f})
        assert f"sq_nonneg (p-({show(center)}))" in text
        assert f"sq_nonneg (x-({show(point)}))" in text
        assert show(poly) in text
        for v in (t, f):
            for J in (0, R("0.241")):
                for T in (0, R("0.321")):
                    for F in (0, R("0.348")):
                        assert poly.diff(v).subs({j: J, t: T, f: F}) > 0
        result.append(poly.subs(t, sp.Symbol("h")) - TARGET)
    return result


def compare_old_relaxation():
    vals = [R(n, 100000) for n in
            (72060, 72060, 57880, 54500, 45900, 24700, 18225, 18225, 18225, 18225)]
    center = R(2, 5)
    scale = sp.sqrt((R(56, 27)-R(8, 5)) / (sum(t*t for t in vals)-R(8, 5)))
    ts = [center + scale*(v-center) for v in vals]
    assert sp.simplify(sum(ts)) == 4
    assert sp.simplify(sum(t*t for t in ts)) == R(56, 27)
    assert all(t >= v for t, v in zip(ts, ts[1:]))
    a, _, _, _, _, f, _, h, _, j = ts
    assert a < R("0.7206") and j > R("0.08") and sum(ts[:3]) < R("2.02")
    assert h + R("1.14")*j > R("0.38994")
    assert h + R("2.1")*j > R("0.52228")
    assert f + R("1.2")*h + R("1.6")*j > R("0.75719")
    assert R("2.5578") < sum(ts[:4]) < R("2.5879")
    assert h + j < R("0.37398")
    print("Scalar example passes earlier spectral tests and fails line 0.")


def verify_spectrum(index, low, high, nested):
    text = (HERE / f"Spectrum{index}.lean").read_text()
    axes = sp.symbols("a b c d e f g h i j")
    a, b, c, d, _, f, _, h, _, j = axes
    sq = sum(v*v for v in axes)
    sub = {j: 4-sum(axes[:-1])}
    slack = [p-q for p, q in zip(axes, axes[1:])]
    slack += [R("0.7206")-a, R("2.02")-a-b-c, R("2.5879")-a-b-c-d]
    slack += [h+k*j-s for k, s, _ in LINES]
    slack += [f+R("1.2")*h+R("1.6")*j-R("0.75719"), j-low, high-j]
    basis = [(int(v), int(w)) for v, w in
             re.findall(r"^  have p(\d+)_(\d+) := mul_nonneg", text, re.M)]
    active = [int(v) for v in re.findall(r"^  unfold bound(\d+) at", text, re.M)]
    assert len(set(basis)) + len(set(active)) == len(basis) + len(active) == 54
    terms = [slack[v]*slack[w] for v, w in basis] + [nested[i] for i in active]
    mon = [v*w for v, w in combinations_with_replacement(axes[:-1], 2)] + list(axes[:-1])

    def vec(expr):
        poly = sp.Poly(expr.subs(sub), *axes[:-1])
        return sp.Matrix([poly.coeff_monomial(m) for m in mon])

    weights = sp.Matrix.hstack(*map(vec, terms)).gauss_jordan_solve(-vec(sq))[0]
    assert min(weights) > 0
    total = sp.expand((sq+sum(z*y for z, y in zip(weights, terms))).subs(sub))
    assert total.is_Rational and total < R(56, 27)
    fields = [f"({show(slack[v].subs(sub))})*({show(slack[w].subs(sub))})" for v, w in basis]
    fields += [f"({show(nested[i].subs(sub))})" for i in active]
    rhs = " +\n    ".join(f"({z})*{y}" for z, y in zip(weights, fields))
    assert f"have cert : {show(sq.subs(sub))} +\n    {rhs} = ({total}) := by ring" in text
    print(f"Case {index}: {len(basis)} products + {len(active)} quadratic terms, "
          f"margin {R(56, 27)-total}")


if __name__ == "__main__":
    compare_old_relaxation()
    check_lines()
    polynomials = nested_polynomials()
    for index, (lo, hi) in enumerate([(80, 123), (123, 162), (162, 241)]):
        verify_spectrum(index, R(lo, 1000), R(hi, 1000), polynomials)
