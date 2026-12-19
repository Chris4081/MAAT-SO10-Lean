# Same Hessian, Different Ground States

**A sharp degree bound with fixed cubic couplings in SO(10)**  
Christof Krieg · Independent researcher, Germany · Preprint v1.1 · Research branch based on Lean v1.0.1

**Two-field extension · 19 December 2026** · [Results and limits](docs/Symmetry.md) · [Deutscher Prüfbericht](docs/Symmetrie.md)

Two real scalar four-forms can have the same internal symmetries and the same reduced derivatives through order three while the reference is a global minimum for only one of the two potentials. See the [family theorem](MAATSO10/HeavyJets.lean), [no-go theorem](MAATSO10/SymmetryMetric.lean) and [two projection identities](MAATSO10/ChannelIdentities.lean). This branch is unpublished. The [fixed parameter comparison](MAATSO10/BenchmarkGlobal.lean) is now proved. At M = 6 and g = 3, the reference is a local minimum with a lower competitor at κ = 1/2, and the entire reference orbit at Y = 0 is exactly the ground set at κ = 4. The projector ranks are separate arithmetic checks.

**Threshold update** · [Proof and open problem](docs/KappaStar.md) · [Transition in Lean](MAATSO10/ThresholdLaw.lean). The exact threshold is an attained maximum. The reference ties with a second ground state at the threshold. In Lean, 0.76453729957994237228 < $\kappa_{\rm C}$ ≤ $\kappa_*$ < 1.376 and $\kappa_{\rm C}$ < 0.76453729957994237229. The signed Cayley line has threshold $\kappa_{\rm C}$. Equality with the global threshold $\kappa_*$ is open.

**Projection and spectrum** · [Proof and counterexamples in German](docs/Seven.md) · [Lean theorems](MAATSO10/EightResult.lean). The seventh condition excludes the first scalar tuple. Additional spectral bounds exclude the second. For the fixed parameters the full two-field result holds for every κ ≥ 1.376. The separate constant-coefficient model has the exact reference ground set for every K ≥ 0.04147. The question for K = 0.03 remains open. See the [remaining obstruction](MAATSO10/ProjectionFloor.lean) and [conditional criterion](MAATSO10/FixedShape.lean).

**Earlier geometric transfer** · [Full proof at 12/5](MAATSO10/TransferGeometry.lean) · [Strict upper bound](MAATSO10/SharpStrict.lean) · [Review in German](docs/Transfer.md). The two Lean files supplied by Maatis Cloud are included unchanged. The proof of the geometric hypotheses includes the sharper inequality 4‖X∧X‖² ≤ 3D on the full real four-form space.

## Original one-field result

[Read the paper](sources/Krieg_Same_Hessian_Different_Ground_States_v1.1_2026.pdf) · [Read Theorem 1 in Lean](MAATSO10/Paper.lean) · [Review guide](REVIEW.md) · [Deutsch](README.de.md)

Can two scalar potentials agree through the third derivative along a whole orbit and still have different ground states? For a real four-form in ten dimensions, the answer is yes. A Cayley form has lower energy than the reference orbit for the initial quartic potential. Adding a sufficiently large multiple of the square of a cubic invariant makes the orbit exactly the set of global minima.

Under the parameter conditions on page 2, **six is the least possible polynomial degree**. This holds even when just the Hessian is prescribed at the reference minimum. It also holds with the value and all derivatives through order three fixed along the orbit.

## What to check

| Question | Entry point |
|---|---|
| Do the formal assumptions and conclusions match page 2? | [Expanded statement](MAATSO10/Paper.lean) and [final proof](MAATSO10/Main.lean) |
| How does SO(10) act on 210 coordinates? | [Field space](MAATSO10/Four.lean), [action](MAATSO10/Action.lean) |
| How is the lower bound proved? | [Invariant count](MAATSO10/Grading.lean), [degree bound](MAATSO10/Minimum.lean) |
| Why does the argument work globally? | [Exterior-square bound](MAATSO10/Total.lean), [stabilization](MAATSO10/Stability.lean) |
| What did Lean check? | [Statements](logs/statements.txt), [axiom reports](logs/axioms.txt), [second build](logs/rebuild.txt) |
| Where are the numerical calculations? | [Original computational supplement](sources/Krieg_SO10_Supplement_v1.1_2026.zip) |

Read the type of each theorem alongside its axiom report. Earlier conditional lemmas can still require geometric or rank hypotheses. The final statement `MAAT.paper_v11` takes the five parameter inequalities on page 2. The proof uses a direct operator argument for the exterior-square bound. It does not depend on the alternative nine-dimensional normal-form hypothesis.

## Run the checks

Install Elan, Git and Python 3. The optional generator and rank checks also require SymPy (tested with Python 3.11.8 and SymPy 1.14.0). Run from the repository root in a POSIX shell. Allow network access for the initial Lean and Mathlib downloads. The pinned versions are Lean 4.24.0 and Mathlib v4.24.0.

```sh
shasum -a 256 -c SHA256SUMS
. ./tools/env.sh
lake exe cache get
sh tools/check.sh
python3 tools/regenerate.py
python3 tools/check_channel_ranks.py
python3 tools/benchmark.py
python3 tools/cayley_coordinates.py
```

On Linux, `sha256sum -c SHA256SUMS` is an alternative. Check the original files before the build refreshes the logs. The [English review guide](REVIEW.md) and [German correspondence table](docs/PDF-Lean.md) explain the scope. A [German reading guide](sources/Krieg_Vierform_Lesehilfe_DE_v1.1_2026.pdf) accompanies the paper.

## Research status and AI use

This is a discussion preprint. Independent review is welcome, especially of the correspondence between the mathematical text and the Lean definitions. For the original paper, verification covers the mathematical statement of Theorem 1. It does not establish novelty, the numerical example K = 1400, or the later physical interpretation.

Christof Krieg initiated the study within the MAAT project. OpenAI Codex contributed substantially to the derivations, literature search, code, internal checks and writing. It generated the Lean formalization, including alternative proof arguments, and ran the local builds. The contribution signed Maatis Cloud proposed the mixed radial test for the separate comparison potential V+ described in the paper. These checks were internal.

## Citation and attribution

Please cite **Christof Krieg (2026), Same Hessian, Different Ground States**, preprint v1.1, and identify the formalization as **MAAT-SO10-Lean v1.0.1**. The [archived release](https://doi.org/10.5281/zenodo.25340168) predates the extension. Cite this research branch separately by commit. CITATION.cff and .zenodo.json describe the archived version.

The software is under [MIT](LICENSE). The paper, original illustrations, reading guide and documentation are under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). See [Attribution and license scope](ATTRIBUTION.md) and [CITATION.cff](CITATION.cff).
