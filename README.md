# Same Hessian, Different Ground States

**A sharp degree bound with fixed cubic couplings in SO(10)**  
Christof Krieg · Independent researcher, Germany · Preprint v1.1 · Lean release v1.0.1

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

Install Elan, Git and Python 3. Run from the repository root in a POSIX shell. Allow network access for the initial Lean and Mathlib downloads. The pinned versions are Lean 4.24.0 and Mathlib v4.24.0.

```sh
shasum -a 256 -c SHA256SUMS
. ./tools/env.sh
lake exe cache get
sh tools/check.sh
python3 tools/regenerate.py
python3 tools/cayley_coordinates.py
```

On Linux, `sha256sum -c SHA256SUMS` is an alternative. Check the original files before the build refreshes the logs. The [English review guide](REVIEW.md) and [German correspondence table](docs/PDF-Lean.md) explain the scope. A [German reading guide](sources/Krieg_Vierform_Lesehilfe_DE_v1.1_2026.pdf) accompanies the paper.

## Research status and AI use

This is a discussion preprint. Independent review is welcome, especially of the correspondence between the mathematical text and the Lean definitions. Formal verification applies to the mathematical statement of Theorem 1. It does not establish novelty, the numerical example K = 1400, or the later physical interpretation.

Christof Krieg initiated the study within the MAAT project. OpenAI Codex contributed substantially to the derivations, literature search, code, internal checks and writing. It generated the Lean formalization, including alternative proof arguments, and ran the local builds. The contribution signed Maatis Cloud proposed the mixed radial test for the separate comparison potential V+ described in the paper. These checks were internal.

## Citation and attribution

Please cite **Christof Krieg (2026), Same Hessian, Different Ground States**, preprint v1.1, and identify the formalization as **MAAT-SO10-Lean v1.0.1**. For a reproducible reference, use the DOI of the archived software version when available.

The software is under [MIT](LICENSE). The paper, original illustrations, reading guide and documentation are under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). See [Attribution and license scope](ATTRIBUTION.md) and [CITATION.cff](CITATION.cff).
