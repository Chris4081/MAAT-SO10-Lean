# Four fermions in nine and ten orbitals

Christof Krieg · Papers I–III and an addendum to I · 21 December 2026 · [BibTeX](papers.bib) · [Deutsch](../README.de.md)

In ten orbitals a pure four-fermion state has 210 complex determinant amplitudes. Can one particle marginal tell us how pure another can be? The first paper gives an affine bound. The second solves a restricted optimization problem. The third compares two local solutions under one additional constraint. The addendum determines the nine-orbital boundary and tightens the ten-orbital bound. All use trace-one marginals and $p_j=\mathrm{tr}(\gamma_j^2)$.

| Read | Question and answer | Sources |
|---|---|---|
| I · [A sharp affine purity bound for four fermions in ten orbitals](../output/pdf/01_Affine_Purity.pdf) · 15 pages | What holds for every pure state? $36p_2\le1+20p_1$, with Slater and uniform pairing equality orbits. | [LaTeX](01_Affine_Purity.tex) · [Page guide](affine/README.md) · [Real](../MAATSO10/Fermion.lean) · [Complex](../research/transfers/Affine/Classification.lean) |
| II · [An Exact Two-Particle Purity Maximum in the Five-Pair Model](../output/pdf/02_Pair_Maximum.pdf) · 7 pages | At $p_1=7/54$, how large can $p_2$ be with five disjoint pairs? Exactly $89/972$, with one complex orbit of maximizers. | [LaTeX](02_Pair_Maximum.tex) · [Appendix](quartics.tex) · [28 squares](../Fermion/FreeL/README.md) · [Phases and spectrum](../Fermion/Proof28/README.md) |
| III · [A Transverse Crossing of Two Local Purity Maxima for Four Fermions](../output/pdf/03_Local_Crossing.pdf) · 7 pages | What changes when the sum $L$ of the four largest occupations is fixed as well? Two inequivalent local maxima exchange order near $L=2.562045564859208$. | [LaTeX](03_Local_Crossing.tex) · [Lean localization](../Fermion/SymCheck/LocalData.lean) · [Uniform checks](../Fermion/Window/README.md) |
| Addendum to I · [Two-Particle Purity for Four Fermions in Nine and Ten Orbitals](../output/pdf/04_Nine_and_Ten.pdf) · 7 pages | At $p_1=7/54$, the maximum is $84/972$ for eight or nine orbitals. Ten orbitals give $89/972\le\max p_2<1157/12150$. | [LaTeX](addendum/source/Addendum.tex) · [Verification guide](addendum/README.md) · [Scalar theorem](addendum/verification/Bound9256.lean) |

## Scope of verification

The table above describes the papers as printed. The following guide includes the later [Lean supplement](../research/transfers/README.md), checked against the public sources on 25 December 2026.

- **I.** For normalized pure states in ten orbitals, [CPair.classification](../research/transfers/Affine/Classification.lean) proves $36p_2\le 1+20p_1$ and equality precisely on the Slater and Yang orbits. [AffineAttainment.least_affine](../research/transfers/Global/Attainment.lean) compares all affine majorants. The [earlier draft](../output/pdf/Fermion.pdf) and [page guide](affine/README.md) preserve the earlier scope and numbering.
- **II.** Lean proves the constrained pair bound, equality phases, sharp phase loss and spectrum in the stated coordinates. The homogeneous polynomial identity has an independent integer check. The action on orbital blades is explained analytically. The letter $D$ in II denotes squared pair degrees, distinct from the defect in I.
- **III.** Lean proves a [local crossing of stationary paired branches](../research/transfers/Hessian/PairMatrices.lean) and a [second variation](../research/transfers/Hessian/Intrinsic.lean) in a natural frame with a strict occupation gap. The continuation over the printed interval and the 64 block tests use [additional computer-assisted arguments](../Fermion/Window/README.md). The full inertia and orbital kernel needed for strict local maximality remain outside this Lean proof.
- **Addendum to I.** [ParticleHole.maximum](../research/transfers/Holes/Maximum.lean) gives feasibility and the exact maximum for $2\le n\le d\le9$. It does not classify every maximizing state. For ten orbitals the [original implication](addendum/verification/Bound9256.lean) takes six geometric hypotheses. [Independent rational arithmetic](addendum/verification/audit.py) checks the 53 printed index pairs. A [later proof](../research/transfers/Global/Bound.lean) starts at the state itself.
- **Open problem.** Can a state outside every unitary image of the five-pair model exceed $89/972$ at $p_1=7/54$? For the unrestricted complex maximum $m$, [PairLift.maximum915475](../research/transfers/Joint/Maximum.lean) proves $89\le 972m<91.5475$. This strengthens the printed upper bound. Even $972m<91$ remains open.

The preprints disclose AI assistance and invite independent verification. Their scientific priority is open. The Zenodo DOI for the earlier SO(10) software release does not identify any of these papers. Cite the individual titles, author, date and version using the [citation file](papers.bib). The original three papers refer to [their code snapshot](https://github.com/Chris4081/MAAT-SO10-Lean/tree/391694cafe822f9ce5d205b2b8a9da6447193437).

## Reproduce the results

Start at the repository root. See the [installation instructions](../Fermion/README.md#reproduction) for Lean 4.24.0, Mathlib and the [pinned Python packages](../Fermion/requirements.txt). Leave Python assertions enabled. Use a disposable checkout for the original core audit, which writes logs.

~~~sh
sh tools/check.sh
python3 -B tools/check_fermion.py
python3 -B tools/check_purity.py --live
python3 -B Fermion/reproduce.py --search
python3 -B Fermion/Window/window_inertia.py
python3 -B papers/affine/verify.py --lean
python3 -B papers/check_tables.py
python3 -B papers/addendum/verification/witnesses.py
python3 -B papers/addendum/verification/audit.py
python3 -B papers/addendum/verification/verify.py --repo .
~~~

The core audit has 806 dependency reports and the earlier fermion supplement has 207. The [addendum checks](addendum/README.md#reproduction) cover a separate set of 21 axiom reports, including two optional investigations. These counts include earlier results. Inspect the [original theorem statements](../logs/statements.txt), [pair statements](../logs/purity-free-types.txt), [phase and spectrum statements](../logs/purity-proof28-types.txt) and [interval logs](../logs/purity-window.txt).

## Rebuild the PDFs

Use Python 3 and pdfLaTeX with the packages listed in [purity.sty](purity.sty), including Mathpazo, TeX Gyre Heros, microtype and TikZ. The [vector figure](affine/pairs.pdf) is included. No network requests are needed. The command below builds the four manuscripts twice in a temporary directory, checks page counts and writes the PDFs to the output directory. With Poppler’s `pdfinfo` installed it also checks the GitHub link on page 1 of the addendum.

~~~sh
python3 -B papers/build.py
~~~

Use the option --check to compare an existing build without replacing it. Binary equality may vary between TeX distributions. The reference build used TeX Live 2025. The appendix of II is generated from [the rational coefficient table](../Fermion/FreeL/squares.txt) using [quartics.py](quartics.py). The build checks that the typeset appendix agrees with the table. With Poppler’s `pdftotext` installed, the build also checks that both commands on page 5 of Paper II copy as plain ASCII, including the two hyphens in `--live`.

Manuscripts and original figures are [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The accompanying original software uses the [MIT license](../LICENSE).
