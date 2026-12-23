**Snapshot of 22 December 2026.** This guide preserves the dated results, papers and review instructions of the two-library version. See the [current overview](../README.md).

# Same Hessian, Different Ground States

**A sharp degree bound with fixed cubic couplings in SO(10)**

Christof Krieg · Independent researcher, Germany · Preprint v1.1 · Lean 4.24.0 · Mathlib v4.24.0

[Paper (PDF)](../sources/Krieg_Same_Hessian_Different_Ground_States_v1.1_2026.pdf) · [Theorem 1 in Lean](../MAATSO10/Paper.lean) · [Review guide](../REVIEW.md) · [Deutsch](../README.de.md)

**Review • 22 December 2026** · [Theorem and Lean types](../PAPER_LEAN_CROSSWALK.md) · [Adversarial audit and p. 6 precision note](../MATHEMATICAL_AUDIT.md) · [Evidence by result](../VERIFICATION_STATUS.md) · [Clean build and review kit](../REPRODUCIBILITY.md) · [Open problems](../OPEN_PROBLEMS.md) · [AI assistance](../AI_TRANSPARENCY.md)

Can two potentials agree in value and in every derivative through third order along an entire orbit, yet disagree on whether that orbit contains the ground states? **Yes.** This repository gives an explicit example for a real four-form in ten dimensions, with 210 independent components.

The [Zenodo archive, v1.0.1](https://doi.org/10.5281/zenodo.25340168) contains the original formalization. The [previous GitHub snapshot](https://github.com/Chris4081/MAAT-SO10-Lean/tree/0bc5c4419b66a1f99aa572967abf75cc9950d59e) includes the two-field extension through the eighth condition. This research version adds the [ninth condition](../docs/Nine.md), [two scaling arguments](../docs/Ten.md), the [three-axis bound](../docs/Eleven.md) and the [four-axis bound](../docs/Twelve.md).

## Four fermions · 22 December 2026

At $p_1=7/54$, the new analytical argument for real and complex states in ten orbitals narrows the interval to **$89 \le 972\max p_2 < 91.5475$**. The [Lean theorem](../research/purity/lean/FreshGlobal.lean) proves the upper bound from explicit scalar hypotheses. Deriving all of them from the same arbitrary four-form remains open in Lean. The [five-pair maximum](../Fermion/FreeL/README.md) is exact. The unrestricted maximum remains unknown.

The [calculation guide](../research/purity/README.md) follows the common test form, Bessel estimate, column constraints and polar test through [candidate 7](../research/purity/notes/polar.md). Its score of $91.00736635$ belongs to a scalar relaxation. No four-form attaining that score has been constructed.

**Verification.** The [workflow](../.github/workflows/verify.yml) runs separate SO(10) and fermion jobs, serializes the largest reductions and retains the combined audit. The fermion job also rebuilds [91 standalone modules with 276 named axiom reports](../research/purity/logs/lean.txt) and repeats the [certificate and field checks](../research/purity/logs/calculations.txt). See the [clean build commands](../REPRODUCIBILITY.md). The following section records the earlier addendum as published.

## Four fermions · 21 December 2026

**[Addendum to Paper I · Nine and ten orbitals](../output/pdf/04_Nine_and_Ten.pdf)** · [Source and verification guide](../papers/addendum/README.md)

At one-particle purity $p_1=7/54$, what changes when another orbital becomes available? The ninth orbital leaves the maximum unchanged. The tenth increases it. Whether $89/972$ is optimal in the full ten-orbital space remains open.

| State space | Two-particle purity | Evidence |
|---|---|---|
| Eight or nine orbitals | $\max p_2=84/972$ | Analytic proof and equality cases, [pp. 1–3](../output/pdf/04_Nine_and_Ten.pdf) |
| Ten orbitals, real or complex | $89/972 \le \max p_2 < 1157/12150$ | Analytic geometry and [conditional scalar proof in Lean](../papers/addendum/verification/Bound9256.lean) |
| Ten orbitals, real, 210 coordinates | $89/972 \le \max p_2 < 118373/1215000$ | Earlier [full real-space proof in Lean](../Fermion/SymCheck/Global.lean) |
| Five disjoint pairs, real or complex, with $L$ free | $\max p_2=89/972$ | [Sharp pair maximum in Lean](../Fermion/FreeL/README.md) |

The addendum has [21 separate axiom reports](../papers/addendum/verification/logs/rebuild.txt). The full geometric derivation of the new upper bound still needs formalization.

**[Paper I v1.2 · complete edition](../output/pdf/01_Affine_Purity.pdf)** has 15 pages. The original proofs, Figure 1 and equations (1)–(15) remain on pages 1–10. Pages 11–15 add the stronger real bound, the exact paired optimum and two local maxima under an additional occupation constraint. [Page guide and checks](../papers/affine/README.md)

[Papers and sources](../papers/README.md) · [I · Affine bound](../output/pdf/01_Affine_Purity.pdf) · [II · Pair maximum](../output/pdf/02_Pair_Maximum.pdf) · [III · Local crossing](../output/pdf/03_Local_Crossing.pdf)

The [phase classification and spectrum](../Fermion/Proof28/README.md) characterize complex pair maximizers up to orbital changes. The audit includes 59 additional theorem statements.

**The pair proof now determines $L$.** Every maximizer in this family has $L=8/3$, the sum of the four largest natural occupations. Lean proves the [real](../Fermion/FreeL/Endpoint.lean) and [complex](../Fermion/FreeL/Complex.lean) maxima. Whether the same maximum holds for arbitrary four-fermion states with 210 amplitudes remains open.

At fixed $L$ there is a separate question about local maxima. At $L\approx 2.562045564859208$, [two stationary pair states](../Fermion/SymCheck/LocalData.lean) have the same purity and different occupation spectra. The local maximality and branch crossing are supported by [separate interval and second-variation calculations](../Fermion/Analysis.md). The [uniform verification of all 64 blocks](../Fermion/Window/README.md) covers $|L-2.562045564859|\le10^{-8}$.

The optional Lean target is `lake build FermionPurity`. [Instructions](../Fermion/README.md#reproduction) cover the 207 additional axiom checks, the rational certificate and the numerical tests. This extension is separate from the archived v1.0.1 release.

## Theorem 1 in the preprint

A Cayley form has lower energy than the reference orbit for the initial quartic potential $V_0$. Adding $(K/v^2)C^2$, where $C$ is a cubic invariant, makes that orbit exactly the set of global minima for all sufficiently large $K$. The value, Hessian and all other derivatives through third order on the orbit stay fixed.

Under the [five parameter inequalities](../MAATSO10/Paper.lean) on page 2, **six is the least possible polynomial degree**. This holds both when only the Hessian is prescribed at the reference minimum and when the value and derivatives through order three are prescribed on the entire orbit.

## Research extension · 19 December 2026

The [two-field theorem](../MAATSO10/HeavyJets.lean) gives two potentials with the same internal symmetries. After minimizing over the heavy field $Y$, their reduced potentials agree through third order on the reference orbit. Only one full potential has that orbit at $Y=0$ as its ground set. The [proof guide](../docs/Symmetry.md) explains why the distinction between full and reduced derivatives matters.

### Fixed parameters

The bounds below use $v=1$, $\lambda=3$, $a=0.08355109347883612$ and $b=0.14786264428575807$. The two-field model also fixes $M=6$ and $g=3$.

| Model | Proved in Lean | Open question |
|---|---|---|
| One field, constant $K$ | For every **$K \ge 0.0351$**, the simple unit orbit is exactly the ground set. | Does $K=0.03$ suffice? |
| Two fields, coupling $\kappa$ | For every **$\kappa \ge 1.1575$**, the same orbit at $Y=0$ is exactly the ground set. | Does the Cayley line determine the global threshold? |

[Lean proofs of both bounds](../MAATSO10/TwelveResult.lean) · [Fixed example at κ = 1/2 and κ = 4](../MAATSO10/BenchmarkGlobal.lean) · [Threshold derivation in German](../docs/KappaStar.md)

The [Cayley threshold](../MAATSO10/CayleyLine.lean) $\kappa_{\mathrm{C}}$ and the global threshold $\kappa_*$ satisfy

$$
0.76453729957994237228 < \kappa_{\mathrm{C}} \le \kappa_* < 1.1575,
\qquad \kappa_{\mathrm{C}} < 0.76453729957994237229.
$$

At $\kappa_*$, an [additional ground state](../MAATSO10/ThresholdLaw.lean) ties with the reference. The table gives sufficient values for the stated parameters. The exact global thresholds remain open.

### Why the bounds improved

The [twelfth condition](../docs/Twelve.md) uses the sum $H_4$ of the four smallest eigenvalues of $T$. The [proved inequality](../MAATSO10/CutWeights.lean) $W\le(11/5)NH_4$ [excludes the previous spectrum](../MAATSO10/TwelveChecks.lean) with $H_4=0.288$, including its rescaling. A further negative scalar trial fails an additional analytic block test.

### Four fermions in ten orbitals

The [real equivalence](../MAATSO10/Fermion.lean) between $4W\le3D$ and the linear purity bound is proved in Lean. [Paper I](../output/pdf/01_Affine_Purity.pdf) gives a separate analytic argument for the complex extension and the equality cases. [Scope and literature review](../docs/Fermion.md) in German. Priority remains open.

Other proofs cover the [symmetry obstruction](../MAATSO10/SymmetryMetric.lean), [two projection identities](../MAATSO10/ChannelIdentities.lean) and [geometric transfer](../docs/Transfer.md), including the bound $4\lVert X\wedge X\rVert^2\le 3D$ in ten dimensions. The projector ranks are separate arithmetic checks.

## What to check

| Question | Entry point |
|---|---|
| Do the formal assumptions and conclusions match page 2? | [Expanded statement](../MAATSO10/Paper.lean) and [final proof](../MAATSO10/Main.lean) |
| How does SO(10) act on 210 coordinates? | [Field space](../MAATSO10/Four.lean), [action](../MAATSO10/Action.lean) |
| How is the lower bound proved? | [Invariant count](../MAATSO10/Grading.lean), [degree bound](../MAATSO10/Minimum.lean) |
| Why does the argument work globally? | [Exterior-square bound](../MAATSO10/Total.lean), [stabilization](../MAATSO10/Stability.lean) |
| What did Lean check? | [Statements](../logs/statements.txt), [axiom reports](../logs/axioms.txt), [second build](../logs/rebuild.txt) |
| Where are the numerical calculations? | [Original computational supplement](../sources/Krieg_SO10_Supplement_v1.1_2026.zip) |

Read the type of each theorem alongside its axiom report. Earlier conditional lemmas can still require geometric or rank hypotheses. The final statement `MAAT.paper_v11` takes the five parameter inequalities on page 2. The proof uses a direct operator argument for the exterior-square bound. It does not depend on the alternative nine-dimensional normal-form hypothesis.

## Reproduce the checks

The [19 December build report](../logs/primary.txt) for the original target covers **205 Lean modules** and **806 axiom queries** in two staged local builds with separate output directories and a shared toolchain. The [audit](../tools/check_audit.py) allows only `propext`, `Classical.choice` and `Quot.sound`. A theorem's hypotheses are visible in its [type](../logs/statements.txt).

Run these checks in the repository root with Python 3. Check the original files before rebuilding, since a build refreshes the logs. On Linux, `sha256sum -c SHA256SUMS` also works.

```sh
shasum -a 256 -c SHA256SUMS
python3 tools/check_audit.py
python3 tools/check_purity.py
python3 tools/check_seven.py
python3 tools/check_ninth.py
python3 -B tools/check_tenth.py
python3 -B tools/check_eleventh.py
python3 -B tools/check_twelfth.py
python3 -B tools/check_fermion.py  # NumPy
python3 Fermion/FreeL/reproduce.py
```

These commands check the file inventory, the saved audit and the rational calculations. To compile the proofs and regenerate the audit, install Elan and Git. The first run downloads Lean and Mathlib.

```sh
. ./tools/env.sh
lake exe cache get
sh tools/check.sh
```

The following additional checks use Python 3 and, for the generator and rank checks, SymPy. The [review guide](../REVIEW.md) lists further tests. See also the [German reading guide](../sources/Krieg_Vierform_Lesehilfe_DE_v1.1_2026.pdf) and [PDF-to-Lean correspondence](../docs/PDF-Lean.md).

```sh
python3 tools/regenerate.py
python3 tools/check_channel_ranks.py
python3 tools/benchmark.py
python3 tools/cayley_coordinates.py
python3 tools/check_transfer.py
python3 tools/check_six.py
```

## Research status and AI use

This is a discussion preprint. Independent review is welcome, especially of the correspondence between the mathematical text and the Lean definitions. For the original paper, verification covers the mathematical statement of Theorem 1. The later [benchmark check](../verification/BenchmarkReview.lean) implies K = 1400 at the stated parameters. The general explicit estimate on page 6, novelty and the physical interpretation have separate scopes.

Christof Krieg initiated the study within the MAAT project. OpenAI Codex contributed to the derivations, literature search, code, internal checks and writing. It generated the Lean formalization, including alternative proof arguments, and ran the local builds. Maatis Cloud proposed the mixed radial test for the separate comparison potential V+ and contributed scalar proofs and geometric arguments for the [sixth](../docs/Six.md), [seventh](../docs/Seven.md), [ninth](../docs/Nine.md), [tenth](../docs/Ten.md), [eleventh](../docs/Eleven.md) and [twelfth](../docs/Twelve.md) conditions. These checks were internal.

## Citation and attribution

- **Original work** — Christof Krieg (2026), *Same Hessian, Different Ground States*, preprint v1.1. The archived formalization is [MAAT-SO10-Lean v1.0.1](https://doi.org/10.5281/zenodo.25340168). [CITATION.cff](../CITATION.cff) and [.zenodo.json](../.zenodo.json) describe that release.
- **Later results** — Cite the exact research commit used for the calculation (`git rev-parse HEAD` in a checkout). The Zenodo DOI above refers to the original release.

The software is under [MIT](../LICENSE). The paper, original illustrations, reading guide and documentation are under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). See [Attribution and license scope](../ATTRIBUTION.md).
