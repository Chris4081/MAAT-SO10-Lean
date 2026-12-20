"""Generate Lean identities in the original (unshifted) amplitudes."""

import json
from pathlib import Path
import sympy as sp
from itertools import product
from collections import Counter
import sys

base = Path(__file__).parent
d = json.loads((base / "cert.json").read_text())
s = d["scale"]
t = d["inverse_scale"]
x = d["center"] + [s]
r = d["radius"]
A = d["inverse"]
n = 19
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


def fmt(a):
    return f"({a})" if a < 0 else str(a)


def lin(p):
    return " + ".join(
        fmt(v) + "".join("*u " + str(j) for j in k)
        for k, v in sorted(p.items())
        if len(k) < 2 and v
    )


def raw(p):
    return " + ".join(
        fmt(c) + "".join("*x " + str(j) for j in ind if j != n) for c, *ind in p
    )


def dot(row, zz):
    return " + ".join(fmt(v) + "*(" + zz(j) + ")" for j, v in enumerate(row) if v)


def start(imp):
    return [
        "import SymCheck." + imp,
        "noncomputable section",
        "namespace PairBox",
        "set_option maxHeartbeats 24000000",
        "set_option maxRecDepth 20000",
    ]


def save(out, m):
    (base / (m + ".lean")).write_text("\n".join(out + ["end PairBox"]) + "\n")


out = start("Crossing") + [
    "def center : X := ![" + ", ".join(fmt(i) for i in x[:-1]) + "]",
    f"def actual (u : X) : X := fun i => (center i+{r}*u i)/{s}",
]
lim = int(sys.argv[1]) if len(sys.argv) > 1 else n
for i in range(n):
    out += [
        "def eq" + str(i) + " (x : X) : ℝ := " + raw(d["polys"][i]),
        "def rhs"
        + str(i)
        + " (u : X) : ℝ := "
        + lin(P[i])
        + " + evalP h"
        + str(i)
        + " u",
    ]
out += [
    "def equations (x : X) : X := !["
    + ", ".join("eq" + str(j) + " x" for j in range(n))
    + "]",
    "def shifted (u : X) : X := !["
    + ", ".join("rhs" + str(j) + " u" for j in range(n))
    + "]",
]
for i in range(lim):
    out += [
        f"lemma expand{i} (u : X) : {s**4} * eq{i} (actual u) = rhs{i} u := by",
        f"  simp [eq{i},rhs{i},actual,center,h{i},evalP,mon]",
        "  ring",
    ]
save(out, "Polynomial")
out = start("Crossing")
M = sp.Matrix(A)
adj, den = M.to_DM().inv_den()
adj = adj.to_Matrix()
assert den != 0
den = int(den)
out += [
    "def combo" + str(i) + " (z : X) : ℝ := " + dot(A[i], lambda j: "z " + str(j))
    for i in range(n)
]
out += [
    "def combo (z : X) : X := !["
    + ", ".join("combo" + str(j) + " z" for j in range(n))
    + "]"
]
for i in range(lim):
    out += [
        f"lemma invert{i} (z : X) (h : combo z=0) : z {i}=0 := by",
        f"  have id (w : X) : ({den}:ℝ)*w {i} = "
        + dot(adj.row(i), lambda j: f"combo w {j}")
        + " := by",
        "    simp ["
        + ", ".join(["combo"] + ["combo" + str(k) for k in range(n)])
        + "]",
        "    ring",
        f"  apply (mul_eq_zero.mp (show ({den}:ℝ)*z {i}=0 by rw [id z,h];simp)).resolve_left",
        "  norm_num",
    ]
save(out, "Inverse")
out = start("Polynomial")
out.insert(1, "import SymCheck.Inverse")
for i in range(lim):
    out += [
        f"lemma back{i} (u : X) : den*u {i} - evalR r{i} u = combo{i} (shifted u) := by",
        "  simp only [r"
        + str(i)
        + ",den,evalR,combo"
        + str(i)
        + ",shifted,"
        + ", ".join("rhs" + str(j) for j in range(n))
        + (",Matrix.cons_val_zero,Matrix.cons_val_one]" if i < 10 else "]"),
        "  simp only [evalP,mon]",
        "  push_cast",
        "  ring",
    ]
if lim == n:
    out += [
        "lemma trivialKer (z : X) (h : combo z=0) : z=0 := by",
        "  funext i",
        "  fin_cases i",
    ]
    out += [f"  · exact invert{i} z h" for i in range(n)]
    out += [
        "lemma vanishing (u : X) (h : ∀ i, den*u i=evalR (matrix i) u) : shifted u=0 := by",
        "  apply trivialKer",
        "  funext i",
        "  fin_cases i",
    ]
    for i in range(n):
        out += [
            f"  · change combo{i} (shifted u)=0",
            f"    rw [← back{i}]",
            f"    exact sub_eq_zero.mpr (h {i})",
        ]
    out += [
        "theorem rawRoot : ∃ u : X, ‖u‖ ≤ 1 ∧ equations (actual u)=0 := by",
        "  obtain ⟨u,⟨a,b⟩,_⟩ := crossingBox",
        "  have v := vanishing u b",
        "  refine ⟨u,a,?_⟩",
        "  funext i",
        "  fin_cases i",
    ]
    for i in range(n):
        out += [
            f"  · have zz : rhs{i} u=0 := congrFun v {i}",
            f"    rw [← expand{i}] at zz",
            "    exact (mul_eq_zero.mp zz).resolve_left (by norm_num)",
        ]
    out += ["#print axioms PairBox.rawRoot"]
save(out, "Lift")
