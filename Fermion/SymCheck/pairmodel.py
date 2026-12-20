"""Generate explicit degree, hafnian and ten Lagrange equations, independently of SymPy."""

from itertools import combinations as C
from pathlib import Path
import json

centers = json.loads(Path(__file__).with_name("cert.json").read_text())["center"]
V = list(range(5))
E = list(C(V, 2))


def total(a):
    return " + ".join(a)


def vector(a):
    return "![" + ",\n  ".join(a) + "]"


def pairs(v):
    x = v[0]
    for y in v[1:]:
        yield E.index((x, y)), E.index(tuple(z for z in v if z not in (x, y)))


def equation(i, j):
    rest = [k for k in V if k != i and k != j]
    return (
        total(
            f"haf x {omit}*x {E.index(tuple(k for k in rest if k != omit))}"
            for omit in rest
        )
        + f" - (a+b*(degree x {i}+degree x {j})+{int(i < 2) + int(j < 2)}*c)*x {E.index((i, j))}"
    )


out = [
    """import SymCheck.Lift
noncomputable section
namespace PairBox
set_option maxHeartbeats 6000000
abbrev PairAmp := Fin 10 → ℝ
def minus (z : X) : PairAmp := ![z 0,z 1,z 2,z 2,z 3,z 4,z 4,z 5,z 5,z 6]
def plus (z : X) : PairAmp := ![z 10,z 11,z 12,z 12,z 11,z 12,z 12,z 13,z 13,z 14]"""
]
out += [
    "def degree (x : PairAmp) : Fin 5 → ℝ := "
    + vector(total(f"x {k}^2" for k, p in enumerate(E) if j in p) for j in V),
    "def haf (x : PairAmp) : Fin 5 → ℝ := "
    + vector(
        total(f"x {a}*x {b}" for a, b in pairs([v for v in V if v != j])) for j in V
    ),
    "def normal (x : PairAmp) (a b c : ℝ) : Fin 10 → ℝ := "
    + vector(equation(i, j) for i, j in E),
]
out += [
    """def admissible (x : PairAmp) (L : ℝ) : Prop :=
  (∑ i, x i ^2) = 1 ∧ 27*(∑ i, degree x i ^2)=28 ∧ 2*(degree x 0+degree x 1)=L
def W (x : PairAmp) := 4*∑ i,haf x i ^2
def Valid (z : X) : Prop :=
  admissible (minus z) (z 18) ∧ admissible (plus z) (z 18) ∧
  normal (minus z) (z 7) (z 8) (z 9)=0 ∧ normal (plus z) (z 15) (z 16) (z 17)=0 ∧
  W (minus z) = W (plus z)
lemma from_eq (z : X) (h : equations z=0) : Valid z := by
  refine ⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,?_,?_,?_⟩"""
]
for k in (7, 8, 9, 15, 16, 17):
    out += [
        "  · have a : eq" + str(k) + " z=0 := congrFun h " + str(k),
        "    simp ["
        + ("Fin.sum_univ_succ," if k not in [9, 17] else "")
        + ("degree," if k not in [7, 15] else "")
        + ("minus" if k < 10 else "plus")
        + "]",
        "    unfold eq" + str(k) + " at a",
        "    linarith only [a]",
    ]
for name, ids in [
    ("minus", [0, 1, 2, 2, 3, 4, 4, 5, 5, 6]),
    ("plus", [10, 11, 12, 12, 11, 12, 12, 13, 13, 14]),
]:
    out += ["  · funext i", "    fin_cases i"]
    for k in ids:
        out += [
            f"    · have a : eq{k} z=0 := congrFun h {k}",
            f"      simp [normal,haf,degree,{name}]",
            f"      unfold eq{k} at a",
            "      linarith only [a]",
        ]
out += [
    """  · have a : eq18 z=0 := congrFun h 18
    simp [W,haf,minus,plus,Fin.sum_univ_succ]
    unfold eq18 at a
    linarith only [a]
theorem pair_root : ∃ z : X, Valid z ∧
    2.562045564859208241629 < z 18 ∧ z 18 < 2.562045564859208241630 ∧
    0.01475 < z 9/18 ∧ z 9/18 < 0.01476 ∧ 0.02157 < z 17/18 ∧ z 17/18 < 0.02158 ∧
    (∀ i, 0 < minus z i) ∧ (∀ i, 0 < plus z i) ∧
    degree (plus z) 0 = degree (plus z) 1 ∧ 0.7 < degree (minus z) 0 ∧
    degree (plus z) 0 < 0.65 := by
  obtain ⟨u,h,v⟩ := rawRoot
  have b (i : Fin 19) : -1 ≤ u i ∧ u i ≤ 1 := by
    exact abs_le.mp (by simpa using (norm_le_pi_norm u i).trans h)
  refine ⟨actual u,from_eq _ v,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩""".replace(
        "241629 <", "241628 <"
    )
]
for k in (18, 18, 9, 9, 17, 17):
    out += [
        f"  · norm_num [actual,show center {k} = {centers[k]} by rfl]; linarith only [(b {k}).1,(b {k}).2]"
    ]
for name, ids in [
    ("minus", [0, 1, 2, 2, 3, 4, 4, 5, 5, 6]),
    ("plus", [10, 11, 12, 12, 11, 12, 12, 13, 13, 14]),
]:
    out += ["  · intro i", "    fin_cases i"]
    for k in ids:
        out += [
            f"    · norm_num [{name},actual,show center {k} = {centers[k]} by rfl]; linarith only [(b {k}).1]"
        ]
out += ["  · simp [degree,plus]"]
for name, bounds in [
    ("minus", [(0, ".648"), (1, ".463"), (2, ".207")]),
    ("plus", [(10, ".690"), (11, ".127"), (12, ".273")]),
]:
    for j, (k, val) in enumerate(bounds):
        s = "  · " if j == 0 else "    "
        val = "0" + val
        if name == "minus":
            out += [
                s
                + f"have h{j} : {val} ≤ actual u {k} := by norm_num [actual,show center {k} = {centers[k]} by rfl];linarith only [(b {k}).1]",
                f"    have p{j} := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ {val}) h{j} 2",
            ]
        else:
            out += [
                s
                + f"have h{j} : 0 ≤ actual u {k} := by norm_num [actual,show center {k} = {centers[k]} by rfl];linarith only [(b {k}).1]",
                f"    have p{j} := pow_le_pow_left₀ h{j} (show actual u {k} ≤ {val} by norm_num [actual,show center {k} = {centers[k]} by rfl];linarith only [(b {k}).2]) 2",
            ]
    out += [f"    simp [degree,{name}]", "    linarith only [p0,p1,p2]"]
out += ["end PairBox", "#print axioms PairBox.pair_root"]
Path(__file__).with_name("PairModel.lean").write_text("\n".join(out) + "\n")
