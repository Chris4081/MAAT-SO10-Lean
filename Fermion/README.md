# Four fermions in ten orbitals

Christof Krieg · 20 December 2026 · [Papers I–III](../papers/README.md) · [Deutsch](README.de.md) · [Analysis](Analysis.md) · [Repository overview](../README.md)

How much two-particle purity is compatible with a prescribed one-particle purity? Write $p_k=\mathrm{tr}(\gamma_k^2)$ for reduced density matrices normalized to trace one. We fix $p_1=7/54$ throughout. For a normalized four-form $X$, put $W=\lVert X\wedge X\rVert^2$. Then $36p_2=W+58/27$. The variable $L$ is the sum of the four largest eigenvalues of the occupation matrix $T=4\gamma_1$.

## Results and limits

**[24 December 2026 · Complete geometric proof](../research/transfers/Joint/README.md)** At norm one and $p_1=7/54$, Lean gives $89\le972\max p_2<91.5475$ over all complex inputs. Two coupled row estimates allow a different argument from the earlier scalar calculation. The exact maximum remains open.

**[22 December 2026 · New calculations](../research/purity/README.md)** At the same $p_1$, the new analytical bound is $972\max p_2<91.5475$. [FreshCap.scalar_cap](../research/purity/lean/FreshGlobal.lean) takes geometric inputs. The 91 additional modules have a [separate build](../research/purity/verify.py). Candidate 7 tests the scalar conditions only.

**[Addendum of 21 December 2026](../output/pdf/04_Nine_and_Ten.pdf)** The analytic argument gives the tighter interval $89/972\le\max p_2<1157/12150$ for ten orbitals over both fields. The [separate Lean check](../papers/addendum/README.md) assumes six geometric inputs. The following table records the results in the existing `FermionPurity` library.

| Question | Result | Where to check |
|---|---|---|
| All normalized real four-forms, with 210 coordinates | $89/972\le \max p_2<118373/1215000$ | [Global.lean](SymCheck/Global.lean), theorem `bracket13592` |
| Five disjoint orbital pairs, $L$ free | $\max p_2=89/972$ for real and complex amplitudes, with $L=8/3$ forced at equality | [Proof and certificate](FreeL/README.md), [real](FreeL/Endpoint.lean) and [complex](FreeL/Complex.lean) theorems |
| Earlier result at fixed $L=8/3$ | $\max p_2=89/972$ for real amplitudes | [Endpoint bound](SymCheck/Endpoint.lean) and [attaining vector](SymCheck/Attained.lean) |
| Can distinct pair spectra have equal stationary purity? | Yes, near $L=2.562045564859208$, $p_2=0.08879461406121816\ldots$ | [Amplitude equations](SymCheck/PairModel.lean) and [localization](SymCheck/LocalData.lean) |
| Are the two states local maxima at fixed $N,S,L$ in the full space? | The transverse second variation is negative for each, modulo orbital rotations | [Analytical argument and interval computations](Analysis.md), outside Lean |
| Do all five shifted residuals have to be nonzero? | They can all vanish while a symmetric matrix residual survives | [Explicit real four-form](SymCheck/Cycle.lean) and [variance identity](SymCheck/Symmetric.lean) |

The [phase classification and spectrum](Proof28/README.md) characterize complex pair maximizers up to orbital changes. The audit includes 59 additional theorem statements.

**The maximum over all 210 amplitudes remains open.** A reduction of an unrestricted maximizer to five orbital pairs would suffice. The pair theorem proves the value for the entire ten-amplitude family. The full real-space upper bound does not establish a corresponding complex upper bound. The existence of a local crossing does not rule out a higher third branch.

## Equality and the purity gap in the pair family

Choose an ordering of the five pairs. The ten amplitudes $x_e$ correspond to the edges of the complete graph on those pairs. The positive vector $(3,1,1,1,1,1,1,1,1,1)/\sqrt{18}$ attains the maximum. All maximizers have these magnitudes up to relabeling. Relative phases matter. With $y_e=|x_e|^2$, Lean proves the [real](FreeL/Quantitative.lean) and [complex](FreeL/Support.lean) estimates

$$
\sum_e [(18y_e-1)(2y_e-1)]^2 \le 9720\left(\frac{89}{972}-p_2\right).
$$

Each missing edge costs at least $1/9720$ in purity. The [proof guide](FreeL/README.md) explains the sum of squares and the separate exact check of the identification with the ten-orbital model.

## How to read the proofs

1. [The normalization](../MAATSO10/Fermion.lean) and [purity identities](Purity/Endpoints.lean) lead to the real optimization problem in [Maximum.lean](Purity/Maximum.lean). The four-form upper bound combines [an occupation floor](SymCheck/Lower.lean), [spectral constraints](SymCheck/Hull.lean) and [weighted estimates](SymCheck/Global.lean).
2. The [pair model](SymCheck/PairModel.lean) uses ten independent real amplitudes. The earlier endpoint theorem fixes the sum for two designated pairs. Its upper bound therefore applies in particular when these pairs are the two most occupied. At the attaining vector, the designated pairs indeed have the largest occupations. The identification with the orbital basis is explained in the [analysis](Analysis.md).
3. [Contraction.lean](SymCheck/Contraction.lean) proves a general fixed-point criterion. [Crossing.lean](SymCheck/Crossing.lean) checks its integer data. [Polynomial.lean](SymCheck/Polynomial.lean), [Inverse.lean](SymCheck/Inverse.lean) and [Lift.lean](SymCheck/Lift.lean) return to the original equations. The [localized theorem](SymCheck/LocalData.lean) includes distinct spectra, equal values and different multipliers. The interpretation as intersecting smooth branches uses the implicit function theorem separately.
4. [Joint.lean](SymCheck/Joint.lean) and [ParityRows.lean](SymCheck/ParityRows.lean) connect the symmetric residuals and parity. These refinements are independent of the latest improvement of the full-space upper bound.

The optional library has [187 source imports](FermionPurity.lean). Earlier conditional estimates retain their hypotheses. The [207 supplemental axiom reports](../logs/purity-axioms.txt) supplement the [original audit](../logs/axioms.txt). Read each formal statement before using it.

## Reproduction

Run from the **repository root**. For a quick check with Python 3 and standard checksum utilities, use

```sh
shasum -a 256 -c SHA256SUMS
python3 tools/check_purity.py
python3 Fermion/FreeL/reproduce.py
```

For Lean 4.24.0 with the pinned Mathlib dependency, use

```sh
. ./tools/env.sh
lake exe cache get
python3 tools/check_purity.py --live
```

The live command runs `lake build FermionPurity`, checks [PurityAudit.lean](../tools/PurityAudit.lean) and compares the [32 free-occupation statements](../logs/purity-free-types.txt) with fresh Lean output. The original `lake build` target remains `MAATSO10`. No Python scientific packages are required for these Lean checks.

For the computational supplement use a separate environment. The reference run used CPython 3.11.8. The scripts rely on assertions, so run without optimization.

```sh
python3 -m venv .venv
.venv/bin/python -m pip install -r Fermion/requirements.txt
.venv/bin/python Fermion/reproduce.py
```

The [runner](reproduce.py) works in temporary directories. It first runs the [free-$L$ checks](FreeL/reproduce.py), including the exact tangent Hessian. For the crossing it compares the integer certificate and six generated Lean files byte for byte, rechecks the supplied stationary solutions, recomputes four matrix archives and tests 120 perturbations. With `--search` it also repeats the exploratory multistart search. Different numerical libraries can change the search output. See the [reference run](../logs/purity-computation.txt).

## Provenance and citation

Christof Krieg initiated the project. Maatis Cloud contributed scalar proofs, the symmetric residual argument, the initial pair crossing calculation and the analysis of boundary supports and stationarity for free $L$. OpenAI Codex assisted with the sum-of-squares certificate, mathematical analysis, formalization, independent calculations, code and documentation. These checks are internal. No independent peer review or priority claim is implied.

Cite the exact Git commit of this extension. The [archived v1.0.1](https://doi.org/10.5281/zenodo.25340168) documents the original SO(10) formalization. The repository's [attribution and license terms](../ATTRIBUTION.md) apply.
