"""Rational stress tests for the two scalar bounds and the Cloud integration.

An optional archive argument verifies the received files and recomputes all
tabulated energies. No program from the supplied archive is executed.
"""

from collections import Counter
import csv
from decimal import Decimal
from fractions import Fraction as Q
import hashlib
from itertools import combinations
from pathlib import Path
import sys
import zipfile

root = Path(__file__).resolve().parents[1]
a = Q("0.08355109347883612")
b = Q("0.14786264428575807")
sources = {
    "Transfer.lean": (
        "Transfer.lean",
        "af48265c7c6c4d17df6fe759a0047f327a36ab7542693afd880ed67ddd6588bd",
    ),
    "Cayley.lean": (
        "CloudCayley.lean",
        "51d9d08b45f8ef3123196cb02195a4ec013841f1f83e9ed8f03e01017201f03d",
    ),
}


def decimal(q):
    return Decimal(q.numerator) / Decimal(q.denominator)


def energy(k, n, c, p):
    return 3 * (n - 1) ** 2 + a * p + b * c + 9 * k * c * c / (8 * (36 + k * n))


def bound(ratio):
    f = 8 * ratio * (1 - ratio)
    n = (6 + 2 * b * b / 9) / (6 + 2 * f * a)
    k = 8 * b * b / (3 - (3 + f * a) * n * n)
    c = -2 * b * (8 / k + 2 * n / 9)
    p = f * n * n
    r2 = ratio * n
    d2 = n - r2
    assert n == r2 + d2 and 8 * r2 * d2 == p
    assert c * c < Q("5.59") ** 2 * d2**3
    assert energy(k, n, c, p) == 0
    assert (5 * n * d2 <= 4 * p) == (ratio == Q(5, 32))
    assert (energy(Q(12, 5), n, c, p) > 0) == (ratio == Q(5, 32))
    print("r^2/n", ratio, "P/n^2", f, "k", decimal(k))
    print("n", decimal(n), "c", decimal(c), "p", decimal(p))
    print(
        "4p-5nd^2",
        decimal(4 * p - 5 * n * d2),
        "W(12/5)",
        decimal(energy(Q(12, 5), n, c, p)),
    )


def five_pairs():
    # Compute D from one-axis contractions and P from Q, independently of W.
    terms = {
        tuple(sorted((2 * j, 2 * j + 1, 2 * k, 2 * k + 1)))
        for j, k in combinations(range(5), 2)
    }

    def component(word):
        if tuple(sorted(word)) not in terms:
            return 0
        return (-1) ** sum(x > y for i, x in enumerate(word) for y in word[i + 1 :])

    def gram_square(rows):
        return sum(sum(x * y for x, y in zip(u, v)) ** 2 for u in rows for v in rows)

    axes = range(10)
    pairs = list(combinations(axes, 2))
    t = [[component((i,) + u) for u in combinations(axes, 3)] for i in axes]
    q = [[component(i + j) for j in pairs] for i in pairs]
    n = len(terms)
    d = 4 * n * n - gram_square(t)
    p = 6 * n * n - gram_square(q)
    w = {}
    for i in terms:
        for j in terms:
            if set(i) & set(j):
                continue
            u = tuple(sorted(i + j))
            w[u] = w.get(u, 0) + (-1) ** sum(x > y for x in i for y in j)
    wed = sum(x * x for x in w.values())
    assert (n, d, p, wed) == (10, 240, 300, 180)
    assert 4 * p == 5 * d and 4 * wed == 3 * d
    print("Five disjoint pairs, sum of all ten pair products: N D P W", n, d, p, wed)


def cloud(path):
    assert (
        hashlib.sha256(path.read_bytes()).hexdigest()
        == "0828141f75f0e07cb4581de9bf61c648c4388b62ab8f98dbdf761984be8d4184"
    )
    with zipfile.ZipFile(path) as z:
        for old, (new, _) in sources.items():
            assert z.read(old) == (root / "MAATSO10" / new).read_bytes()
        rows = list(csv.DictReader(z.read("search.csv").decode().splitlines()))
        spectrum = [
            tuple(map(int, line.split()))
            for line in z.read("spectrum.log").decode().splitlines()[2:9]
        ]
    checked = (
        (root / "logs/cayley_exact.txt")
        .read_text()
        .split("hP hC joint dimension\n")[1]
        .splitlines()[:7]
    )
    triples = [tuple(map(int, s.split())) for s in checked]
    assert sorted(spectrum) == sorted((36 - c, p - 168, m) for p, c, m in triples)
    print(
        "Cloud archive SHA256 and both Lean sources agree. All seven eigenvalue blocks agree."
    )
    assert [int(r["i"]) for r in rows] == list(range(5120))
    k = Q("0.7645372995799424")
    errors = []
    for row in rows:
        n, c, p, e = [Q(row[s]) for s in ("N", "C", "P", "E")]
        errors.append(abs(energy(k, n, c, p) - e))
    print(
        "Cloud CSV rows", len(rows), "flags", sum(r["success"] != "True" for r in rows)
    )
    print("Classification", dict(Counter(r["classification"] for r in rows)))
    print("Max energy discrepancy from decimal N,C,P", decimal(max(errors)))
    print("Minimum reported energy", min(float(r["E"]) for r in rows))
    assert max(errors) < Q("1e-12")
    assert not any(Q(r["E"]) < -Q("1e-9") for r in rows)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    for new, h in sources.values():
        assert hashlib.sha256((root / "MAATSO10" / new).read_bytes()).hexdigest() == h
        print(new, h)
    bound(Q(1, 8))
    bound(Q(5, 32))
    five_pairs()
    if len(sys.argv) > 1:
        cloud(Path(sys.argv[1]))
