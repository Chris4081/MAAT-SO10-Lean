"""Generate centred contraction equations and a second integer-only consistency check."""

from collections import Counter
import json
from itertools import product
from pathlib import Path
from root import cert

base = Path(__file__).parent
d = json.loads((base / "cert.json").read_text())
cert(d)
n = 19
s = d["scale"]
t = d["inverse_scale"]
x = d["center"] + [s]
r = d["radius"]
A = d["inverse"]
D = t * s**3 * r
P = []
for p in d["polys"]:
    g = Counter()
    for c, *ind in p:
        for mask in product([0, 1], repeat=4):
            a = c
            idx = []
            for i, h in zip(ind, mask):
                if h:
                    idx.append(i)
                    a *= r if i < n else 0
                else:
                    a *= x[i]
            if a:
                g[tuple(idx)] += a
    P.append(g)


def poly(p):
    return (
        "["
        + ", ".join(
            "(" + str(v) + ", " + str(list(ids)) + ")"
            for ids, v in sorted(p.items())
            if v
        )
        + "]"
    )


src = [
    "import SymCheck.Contraction",
    "noncomputable section",
    "namespace PairBox",
    "set_option maxHeartbeats 6000000",
    "set_option maxRecDepth 8192",
    f"def den : ℕ := {D}",
]
for i, p in enumerate(P):
    src.append(
        f"def h{i} : Poly := " + poly({k: v for k, v in p.items() if len(k) >= 2})
    )
for i, row in enumerate(A):
    a = Counter({(i,): D})
    for m, p in zip(row, P):
        for k, v in p.items():
            if len(k) < 2:
                a[k] -= m * v
    src.append(
        f"def r{i} : Row := [(1, "
        + poly(a)
        + "), "
        + ", ".join(f"({-m}, h{j})" for j, m in enumerate(row) if m)
        + "]"
    )
    src.append(f"lemma pass{i} : 2*sizeR r{i} < den := by decide +kernel")
src += [
    "def matrix : Fin 19 → Row := ![" + ", ".join("r" + str(i) for i in range(n)) + "]",
    "theorem crossingBox : ∃! x : X, ‖x‖ ≤ 1 ∧ ∀ i, den*x i = evalR (matrix i) x := by",
    "  apply solve matrix den (by decide)",
    "  intro i",
    "  fin_cases i",
]
src += ["  · exact pass" + str(i) for i in range(n)]
src += ["end PairBox", "#print axioms PairBox.crossingBox"]
(base / "Crossing.lean").write_text("\n".join(src) + "\n")
