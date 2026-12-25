"""Rebuild three Lean files in memory and check them against the shipped sources.
Use the matrix G from exact.py and the rational square order in squares.json."""

import re
from pathlib import Path

import exact

cert = exact.cert


def save(name, imp, text):
    text = (
        "".join("import " + x + "\n" for x in imp.split())
        + """
noncomputable section
namespace FT
set_option maxHeartbeats 26000000
set_option maxRecDepth 9000
"""
        + text
        + "\nend FT\n"
    )
    text += "".join(
        "#check FT." + x + "\n#print axioms FT." + x + "\n"
        for x in re.findall(r"^theorem (\w+)", text, re.M)
    )
    f = Path(__file__).resolve().parents[1] / "proof" / (name + ".lean")
    assert f.read_text(encoding="utf-8") == text, f.name + " differs from the expansion"


def linear(v):
    return (
        " + ".join("(" + str(x) + ")*x" + str(i) for i, x in enumerate(v) if x != "0")
        or "0"
    )


patterns = []
forms = ""
laws = "open Paper16 Connect\n"
joined = "open Paper16 Connect\n"
for d in cert:
    m = exact.raw[d["sign"]].extract(d["indices"], d["indices"])
    if m not in patterns:
        b = "form" + str(len(patterns))
        patterns.append(m)
        u = ["x" + str(i) for i in range(m.rows)]
        v = " ".join(u)
        xs = " ".join("(" + x + " t)" for x in u)
        mat = " +\n  ".join(
            x + "*(" + linear(list(map(str, m[i, :]))) + ")" for i, x in enumerate(u)
        )
        piv = " +\n      ".join(
            "(" + a + ")*(" + linear(vec) + ")^2" for a, vec in d["pivots"]
        )
        forms += f"""
def {b} ({v} : ℝ) : ℝ :=
  {mat}

theorem {b}_psd ({v} : ℝ) : 0 ≤ {b} {v} := by
  have h : {b} {v} =
      {piv} := by
    unfold {b}
    ring
  rw [h]
  positivity
"""
        laws += f"""
theorem {b}_regular ({v} : Input →ₗ[ℝ] ℝ) :
    Regular (fun t => {b} {xs}) := by
  unfold Regular {b}
  refine ⟨?_,fun a b => ?_⟩
  · have c (g : Input →ₗ[ℝ] ℝ) : Continuous g := g.continuous_of_finiteDimensional
    fun_prop (disch := exact c _)
  · simp only [map_add,map_sub]
    ring
"""
    d["tag"] = "form" + str(patterns.index(m))
assert len(patterns) == 14
save(
    "TForms",
    "Mathlib.Tactic.Ring Mathlib.Tactic.Positivity Mathlib.Data.Real.Basic",
    forms,
)
save("TLaws", "TForms Connect.BlockLaw", laws)
for s, name, part in ((1, "realG", "realPart"), (-1, "imagG", "imagPart")):
    group = [d for d in cert if d["sign"] == s]

    def args(d, op):
        return " ".join("(" + op + " " + str(i) + ")" for i in d["indices"])

    terms = " +\n  ".join(d["tag"] + " " + args(d, "x") for d in group)
    idx = ", ".join(str(i) for d in group for i in d["indices"])
    joined += f"""
def {name} (x : Fin 210 → ℝ) : ℝ :=
  {terms}

def {name}Indices : List Nat := [{idx}]
theorem {name}_all : {name}Indices.Perm (List.range 210) := by decide +kernel

theorem {name}_psd (x : Fin 210 → ℝ) : 0 ≤ {name} x := by
  unfold {name}
"""
    for d in reversed(group[1:]):
        joined += "  refine add_nonneg ?_ (" + d["tag"] + "_psd " + args(d, "x") + ")\n"
    joined += "  exact " + group[0]["tag"] + "_psd " + args(group[0], "x") + "\n"
    joined += f"""
theorem {name}_reg : Regular (fun x => {name} (fun i => {part} i x)) := by
  unfold {name}
"""
    for d in reversed(group[1:]):
        joined += (
            "  refine regular_add ?_ (" + d["tag"] + "_regular " + args(d, part) + ")\n"
        )
    joined += "  exact " + group[0]["tag"] + "_regular " + args(group[0], part) + "\n"
joined += """
def ledger (x : Input) := realG (fun i => (x i).re) + imagG (fun i => (x i).im)

theorem ledger_psd (x : Input) : 0 ≤ ledger x :=
  add_nonneg (realG_psd _) (imagG_psd _)

theorem ledger_regular : Regular ledger := regular_add realG_reg imagG_reg
"""
save("TLedger", "TLaws", joined)
print("14 patterns, 122 blocks, 265 squares. All three source expansions match.")
