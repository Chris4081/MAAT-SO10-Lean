# Paper I · Complete edition v1.2

**24 December 2026 update.** [Complex equality](../../research/transfers/Affine/Classification.lean) and the [unrestricted fixed-purity bound](../../research/transfers/Joint/Second.lean) are now proved in Lean. The original proof map below records the earlier scope. See the [supplement](../../research/transfers/README.md) for reproduction.

Christof Krieg · 20 December 2026 · [Read the paper](../../output/pdf/01_Affine_Purity.pdf) · [LaTeX](../01_Affine_Purity.tex) · [Papers and addendum](../README.md)

The ten-page v1.1 manuscript is the basis of this fifteen-page revision. The first ten pages keep the original mathematical argument, equation numbers (1)–(15), Figure 1 and page locations for the discussion. The abstract, links, explanatory text and verification notes have been updated. The five-page working version previously in this repository has been superseded. Use the complete edition for references to the original discussion.

**Follow-up, 21 December 2026.** The [seven-page addendum](../../output/pdf/04_Nine_and_Ten.pdf) determines the nine-orbital boundary and tightens the ten-orbital upper bound at $p_1=7/54$ to $1157/12150$ over both fields. See its [proof map](../addendum/README.md) for the distinction between analytic geometry and scalar Lean proofs. The page numbers below refer to Paper I v1.2.

## Where to find each argument

| Pages | Result | Reproduction or proof |
|---|---|---|
| 1, 3–5 | Theorem 1, affine optimality, strict interior inequality | [Trace-one normalization](../../MAATSO10/Fermion.lean), [real wedge estimate](../../MAATSO10/SharpWedge.lean), [endpoints](../../Fermion/Purity/Endpoints.lean), [real operator criterion](../../Fermion/Purity/RealEquality.lean) and [maximum](../../Fermion/Purity/Maximum.lean). The original complex argument is now covered by [CPair.classification](../../research/transfers/Affine/Classification.lean), including the two unitary equality orbits. |
| 2 | Signed one-parameter family, including identical one-particle matrices at opposite signs | [Exact formulas](check_example.py), [Lean witnesses](../../Fermion/Purity/Witness.lean), [figure](pairs.pdf) and [source](plot.py) |
| 6 | Theorem 2 and strict local maximum at fixed norm and one-particle purity | [Real bound](../../Fermion/Coupled/Final.lean), [two-marginal calculation](tools/hessian.py), [exterior-square calculation](Cloud/hess89.py) and [exact output](../../logs/affine-hessian.txt) |
| 7 | Prior work and formal scope | [16 original queries](Audit.lean) and [theorem types and dependencies](../../logs/affine-audit.txt) |
| 8–10 | Appendices A1–A3, analytic bound for real and complex coefficients | [Occupation scaling](../../Fermion/Upper96/Axis.lean), [block estimate](../../Fermion/Coupled/CF.lean), [joint inequality](../../Fermion/Coupled/Line.lean), [rational endpoints](check_appendix.py) |
| 11 | Theorem 3, improved **real** upper bound | [Tail variance](../../Fermion/TailCheck/Variance.lean), [spectral constraints](../../Fermion/SymCheck/Hull.lean), [weighted inequalities](../../Fermion/FourthCheck/Lines.lean), [global result](../../Fermion/SymCheck/Global.lean) and [rational endpoints](refinement.py) |
| 12–13 | Theorem 4, exact five-pair optimum, complex phases and spectrum | [Pair proof](../../Fermion/FreeL/README.md), [phase and spectrum guide](../../Fermion/Proof28/README.md), [complete coefficient table in II](../../output/pdf/02_Pair_Maximum.pdf) |
| 14–15 | Two local maxima at a fixed additional occupation | [Lean localization](../../Fermion/SymCheck/LocalData.lean), [uniform interval calculations](../../Fermion/Window/README.md) and [derivation in III](../../output/pdf/03_Local_Crossing.pdf) |

At $p_1=7/54$, the complex upper bound in Theorem 2 is $143/1458$. Theorem 3 gives $118373/1215000$ over the reals. The value $89/972$ is attained and is optimal in the five-pair family. The unrestricted maximum remains open over both fields. The Hessian at the witness on page 6 has 349 negative and 69 orbital zero directions after imposing two constraints. Page 14 concerns two different states under three constraints.

## Reproduce the checks

Use the repository root, normal Python assertions and the [pinned packages](../../Fermion/requirements.txt). For the optional figure test use ReportLab 4.5.1. The vector figure is already included for the PDF build. The 54 Lean modules accompanying v1.1 are in the Fermion library. Build it once before the live Lean check using the [setup guide](../../Fermion/README.md#reproduction).

~~~sh
python3 -B papers/affine/verify.py
lake build FermionPurity
python3 -B papers/affine/verify.py --lean --figure --search
python3 -B papers/check_tables.py
python3 -B Fermion/Window/window_inertia.py
python3 -B papers/build.py --check
~~~

The first command compares the printed examples, both appendices' scalar arithmetic and the exact Hessian counts against the reference logs. It also checks the saved dependencies of the 16 original queries, which overlap other audits. The live option reruns those queries. The figure option compares the original vector file byte for byte. Python tests of the pair certificate and the crossing are covered in the [series guide](../README.md).

The two exact methods agree on 88,200 entries before projecting out the two constraint normals. The eigenvalues in the log refer to the coefficient of the quadratic term, half the Hessian. The [coordinate tests](Coupled/check.py) and [15 full-space searches](Coupled/states.py) are numerical controls. Their floating-point output can vary. See the [control log](../../logs/affine-controls.txt) and [search log](../../logs/affine-states.txt).

## Test a proposed counterexample

~~~sh
python3 -B papers/affine/test_state.py papers/affine/example.csv
~~~

Each row gives four strictly increasing orbital indices from 1 to 10 and the real and imaginary parts of the coefficient. Use rational values and omit zero entries. [The evaluator](test_state.py) normalizes automatically and tests both particle purities with exact fractions. The [reference state](example.csv) attains $89/972$. A rounded vector may fail the exact constraint.

The orbital labels in the manuscript start at 1. The pair certificate labels its five vertices from 0. The variable $L$ on page 2 is a normalization factor. In the later sections it denotes the sum of the four largest occupations. The block norms $m,v$ in the appendix correspond to square roots of the quantities often called M and Z in the formalization.

The manuscript and original figure are CC BY 4.0. See the [attribution statement](../../ATTRIBUTION.md) and [software license](../../LICENSE). Maatis Cloud supplied mathematical proposals, the second Hessian implementation and scalar checks. OpenAI Codex assisted with the mathematics, formalization, numerical checks, writing and typesetting.
