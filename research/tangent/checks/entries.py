"""Direct quartic polarization for all 44,310 unmixed axis sums.
Integers throughout the field evaluation, including imaginary axes.
The exterior algebra, rows and G are read independently of exact.py."""

import re
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations as choose
from pathlib import Path

if not __debug__:
    raise RuntimeError("Enable assertions")
ROOT = Path(__file__).resolve().parents[1]
axes = list(choose(range(10), 4))
idx = {a: i for i, a in enumerate(axes)}
X = {
    idx[(2 * i, 2 * i + 1, 2 * j, 2 * j + 1)]: 3 if j == 1 else 1
    for i, j in choose(range(5), 2)
}


def orientation(a):
    return (-1) ** sum(x > y for i, x in enumerate(a) for y in a[i + 1 :])


assert (
    list(
        map(
            tuple,
            [
                [int(a) for a in b.split(",")]
                for b in re.findall(
                    r"!\[([0-9,]+)\]",
                    (ROOT / "proof/TIndex.lean").read_text(encoding="utf-8"),
                )
            ],
        )
    )
    == axes
)


@lru_cache(None)
def slots(i, j):
    a = axes[i]
    b = axes[j]
    d = set(a) & set(b)
    if i == j:
        return (None, 0, tuple((10 * k + k, 1) for k in a))
    if not d:
        return (tuple(sorted(a + b)), orientation(a + b), ())
    if len(d) == 3:
        p = next(x for x in a if x not in d)
        q = next(x for x in b if x not in d)
        return (None, 0, ((10 * p + q, (-1) ** (a.index(p) + b.index(q))),))
    return (None, 0, ())


def sample(y):
    # N, S and W use ascending coordinates, without 4! multiplicities.
    cr = {}
    ci = {}
    wr = {}
    wi = {}
    n = sum(a * a + b * b for a, b in y.values())
    for i, (a, b) in y.items():
        for j, (c, d) in y.items():
            k, s, t = slots(i, j)
            if s:
                wr[k] = wr.get(k, 0) + s * (a * c - b * d)
                wi[k] = wi.get(k, 0) + s * (a * d + b * c)
            for key, sg in t:
                cr[key] = cr.get(key, 0) + sg * (a * c + b * d)
                ci[key] = ci.get(key, 0) + sg * (b * c - a * d)
    S = sum(z * z for U in (cr, ci) for z in U.values())
    W = sum(z * z for U in (wr, wi) for z in U.values())
    return 9 * (S + W) - 29 * n * n, 27 * S - 56 * n * n


def entry(i, a, b):
    v = axes[i]
    if a not in v:
        return 0
    w = tuple(b if c == a else c for c in v)
    return orientation(w) * X.get(idx.get(tuple(sorted(w))), 0)


def fee(channel):
    obj = (
        (ROOT / "Connect/Gram.lean")
        .read_text(encoding="utf-8")
        .split("-- BEGIN WEIGHTS\n")[1]
        .split("-- END WEIGHTS")[0]
    )
    table = [{} for _ in axes]
    weights = []
    for w, terms in re.findall(r"\(([0-9/]+), \[(.*?)\]\)", obj):
        ts = [
            (int(m), int(i), int(j))
            for m, b, i, j in re.findall(
                r"\((-?\d+), (true|false), (\d+), (\d+)\)", terms
            )
            if (b == "true") == channel
        ]
        if not ts:
            continue
        for i in range(210):
            v = sum(
                m * (entry(i, a, b) + (1 if channel else -1) * entry(i, b, a))
                for m, a, b in ts
            )
            if v:
                table[i][len(weights)] = v
        weights.append(Q(w))
    assert len(weights) == (37 if channel else 32)
    return table, weights


def read_forms():
    # Parse the actual expanded matrix rows, independent of generator.
    txt = (ROOT / "proof/TForms.lean").read_text(encoding="utf-8")
    forms = {}
    for tag, a in re.findall(r"def (form\d+) .*? :=\n(.*?)\n\ntheorem", txt, re.S):
        form = {}
        for i, row in re.findall(r"x(\d+)\*\((.*?)\)(?: \+\n|$)", a):
            for coeff, j in re.findall(r"\(([-0-9/]+)\)\*x(\d+)", row):
                form[int(i), int(j)] = Q(coeff)
        assert tag not in forms and form
        forms[tag] = form
    assert len(forms) == 14
    return forms


def matrix(channel):
    txt = (ROOT / "proof/TLedger.lean").read_text(encoding="utf-8")
    tag = "imagG" if channel else "realG"
    section = txt.split("def " + tag + " (x")[1].split("def " + tag + "Indices")[0]
    out = {}
    ids = []
    for label, row in re.findall(r"(form\d+) (.+)", section):
        seq = list(map(int, re.findall(r"\(x (\d+)\)", row)))
        ids += seq
        assert len(seq) == 1 + max(i for i, j in forms[label])
        for (i, j), val in forms[label].items():
            out[seq[i], seq[j]] = val
    assert len(ids) == len(set(ids)) == 210
    assert sorted(ids) == list(range(210))
    assert all(out[j, i] == v for (i, j), v in out.items())
    return out


base = {i: (a, 0) for i, a in X.items()}
assert sample(base) == (0, 0)
forms = read_forms()
controls = Counter()
for im in [False, True]:
    G = matrix(im)
    rows, weights = fee(im)
    count = 0
    for i in range(210):
        for j in range(i, 210):

            def plus(t, include=True):
                y = base.copy() if include else {}
                for k in (i, j):
                    a, b = y.get(k, (0, 0))
                    y[k] = (a, b + t) if im else (a + t, b)
                return y

            ep, sp = sample(plus(1))
            em, sm = sample(plus(-1))
            eu, _ = sample(plus(1, False))
            # sqrt(18) Xstar instead of Xstar. Q has degree 2 in it, A1 degree 3.
            K = Q(2 * eu - ep - em, 36)
            a1 = Q(8 * (sp - sm) - sample(plus(2))[1] + sample(plus(-2))[1], 12 * 27)
            normal = Q(6561, 256 * 18**3) * a1 * a1
            rad = Q(0) if im else Q((X.get(i, 0) + X.get(j, 0)) ** 2, 18)
            orbit = Q(4, 3 * 18) * sum(
                weights[t] * (rows[i].get(t, 0) + rows[j].get(t, 0)) ** 2
                for t in rows[i].keys() | rows[j].keys()
            )
            g = G[i, i] + G[j, j] + 2 * G.get((i, j), 0)
            m = K - 16 * (2 + 2 * (i == j) - rad) + normal + orbit - g
            assert not m, (im, i, j, m)
            for name, err in [
                ("omit_orbit", orbit),
                ("omit_normal", normal),
                ("omit_radial", rad),
                ("flip_K", 2 * K),
                ("drop_cross", G.get((i, j), 0) if i != j else 0),
            ]:
                if err:
                    controls[name] += 1
            count += 1
    assert count == 22155
    print(
        "imaginary" if im else "real", count, "/ 22155 exact. All mismatch values zero."
    )
assert len(controls) == 5
print("Nonzero residual counts under deliberate errors", sorted(controls.items()))
