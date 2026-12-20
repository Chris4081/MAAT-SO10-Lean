# Four fermions in ten orbitals

Christof Krieg · 20 December 2026 · [Deutsch](README.de.md) · [Analysis](Analysis.md) · [Repository overview](../README.md)

How much two-particle purity is compatible with a prescribed one-particle purity? Write $p_k=\operatorname{tr}(\gamma_k^2)$ for reduced density matrices normalized to trace one. We fix $p_1=7/54$ throughout. For a normalized four-form $X$, put $W=\lVert X\wedge X\rVert^2$. Then $36p_2=W+58/27$. The variable $L$ is the sum of the four largest eigenvalues of the occupation matrix $T=4\gamma_1$.

## Results and limits

| Question | Result | Where to check |
|---|---|---|
| All normalized real four-forms, with 210 coordinates | $89/972\le \max p_2<118373/1215000$ | [Global.lean](SymCheck/Global.lean), theorem `bracket13592` |
| Five orbital pairs at $L=8/3$ | $\max p_2=89/972$ for real amplitudes | [Endpoint bound](SymCheck/Endpoint.lean) and [attaining vector](SymCheck/Attained.lean) |
| Can distinct pair spectra have equal stationary purity? | Yes, near $L=2.562045564859208$, $p_2=0.08879461406121816\ldots$ | [Amplitude equations](SymCheck/PairModel.lean) and [localization](SymCheck/LocalData.lean) |
| Are the two states local maxima at fixed $N,S,L$ in the full space? | The transverse second variation is negative for each, modulo orbital rotations | [Analytical argument and interval computations](Analysis.md), outside Lean |
| Do all five shifted residuals have to be nonzero? | They can all vanish while a symmetric matrix residual survives | [Explicit real four-form](SymCheck/Cycle.lean) and [variance identity](SymCheck/Symmetric.lean) |

**The unrestricted maximum remains open.** No proof here puts a global maximizer into the pair family or forces $L=8/3$. The full real-space upper bound does not establish a corresponding complex upper bound. The existence of a local crossing does not rule out a higher third branch.

## How to read the proofs

1. [The normalization](../MAATSO10/Fermion.lean) and [purity identities](Purity/Endpoints.lean) lead to the real optimization problem in [Maximum.lean](Purity/Maximum.lean). The four-form upper bound combines [an occupation floor](SymCheck/Lower.lean), [spectral constraints](SymCheck/Hull.lean) and [weighted estimates](SymCheck/Global.lean).
2. The [pair model](SymCheck/PairModel.lean) uses ten independent real amplitudes. The endpoint theorem fixes the sum for two designated pairs. Its upper bound therefore applies in particular when these pairs are the two most occupied. At the attaining vector, the designated pairs indeed have the largest occupations. The identification with the orbital basis is explained in the [analysis](Analysis.md).
3. [Contraction.lean](SymCheck/Contraction.lean) proves a general fixed-point criterion. [Crossing.lean](SymCheck/Crossing.lean) checks its integer data. [Polynomial.lean](SymCheck/Polynomial.lean), [Inverse.lean](SymCheck/Inverse.lean) and [Lift.lean](SymCheck/Lift.lean) return to the original equations. The [localized theorem](SymCheck/LocalData.lean) includes distinct spectra, equal values and different multipliers. The interpretation as intersecting smooth branches uses the implicit function theorem separately.
4. [Joint.lean](SymCheck/Joint.lean) and [ParityRows.lean](SymCheck/ParityRows.lean) connect the symmetric residuals and parity. These refinements are independent of the latest improvement of the full-space upper bound.

The optional library has [155 source imports](FermionPurity.lean). Earlier conditional estimates retain their hypotheses. The [116 supplemental axiom reports](../logs/purity-axioms.txt) supplement the [original audit](../logs/axioms.txt). Read each formal statement before using it.

## Reproduction

Run from the **repository root**. For a quick check with Python 3 and standard checksum utilities, use

```sh
shasum -a 256 -c SHA256SUMS
python3 tools/check_purity.py
```

For Lean 4.24.0 with the pinned Mathlib dependency, use

```sh
. ./tools/env.sh
lake exe cache get
python3 tools/check_purity.py --live
```

The live command runs `lake build FermionPurity` and checks [PurityAudit.lean](../tools/PurityAudit.lean). The original `lake build` target remains `MAATSO10`. No Python scientific packages are required for these Lean checks.

For the computational supplement use a separate environment. The reference run used CPython 3.11.8. The scripts rely on assertions, so run without optimization.

```sh
python3 -m venv .venv
.venv/bin/python -m pip install -r Fermion/requirements.txt
.venv/bin/python Fermion/reproduce.py
```

The [runner](reproduce.py) works in a temporary directory. It compares the integer certificate and six generated Lean files byte for byte, rechecks the supplied stationary solutions, recomputes four matrix archives and tests 120 perturbations. With `--search` it also repeats the exploratory multistart search. Different numerical libraries can change the search output. See the [reference run](../logs/purity-computation.txt).

## Provenance and citation

Christof Krieg initiated the project. Maatis Cloud contributed scalar proofs, the symmetric residual argument and the initial pair crossing calculation. OpenAI Codex assisted with the mathematical analysis, formalization, alternative calculations, code and documentation. These checks are internal. No independent peer review or priority claim is implied.

Cite the exact Git commit of this extension. The [archived v1.0.1](https://doi.org/10.5281/zenodo.25340168) documents the original SO(10) formalization. The repository's [attribution and license terms](../ATTRIBUTION.md) apply.
