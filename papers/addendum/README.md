# Two-Particle Purity for Four Fermions in Nine and Ten Orbitals

**24 December 2026 update.** [Exact maxima through nine orbitals](../../research/transfers/Holes/Maximum.lean) and the [ten-orbital upper bound](../../research/transfers/Global/Bound.lean) are now proved in Lean. The original proof map below records the earlier scope. See the [supplement](../../research/transfers/README.md) for reproduction.

Christof Krieg · Research note v1.0 · 21 December 2026

[Read the seven-page PDF](../../output/pdf/04_Nine_and_Ten.pdf) · [LaTeX](source/Addendum.tex) · [Paper I](../../output/pdf/01_Affine_Purity.pdf) · [All papers](../README.md) · [BibTeX](../papers.bib)

This seven-page addendum uses Paper I, *A sharp affine purity bound for four fermions in ten orbitals*, v1.2 (20 December 2026). Equation (6) on p. 3 of Paper I fixes the normalization. Its pp. 9–10 supply the shared projection argument used on p. 7 here. The addendum retains the Academia PDF and builds separately from the original three papers.

At $p_1=7/54$, the maximum for eight or nine orbitals is $84/972$. The printed ten-orbital interval is $[89/972,1157/12150)$. The [later Lean theorem](../../research/transfers/Joint/Maximum.lean) tightens this to $89\le972\max p_2<91.5475$. It is open whether the left endpoint is optimal. The results are proposed for independent review. There is no claim of priority.

## Original verification scope by page

| Pages | Mathematical content | Reproduction and limits |
|---|---|---|
| 1–3 | Piecewise boundary, equality and transfer to other particle counts | [witnesses.py](verification/witnesses.py) computes both reduced matrices for the explicit real families, checks the quartics by interpolation and checks the ten-orbital witness. The upper and equality proofs are analytic. |
| 4 | Product estimate, deletion and scaling | [Gain.lean](verification/Gain.lean) checks related scalar product inequalities. [Bound9256.lean](verification/Bound9256.lean) proves the extreme cutoffs given `High` and `Low`. |
| 5 | Repeated projection | [Cascade.lean](verification/Cascade.lean) checks the homogeneous quadratic and the two consequences under `Tail3` and `Tail5`. The Hodge and min–max arguments are analytic. |
| 6 | Three leading axes and the fourth occupation | [Sectors.lean](verification/Sectors.lean) uses `Top3`. [generator.py](verification/generator.py) reconstructs the rational weights and [Products.lean](verification/Products.lean) from the 53 pairs. [audit.py](verification/audit.py) parses the index table directly from the manuscript and tests all 55 determining points. |
| 7 | Updated supporting lines and the final implication | [Sectors.lean](verification/Sectors.lean) uses `Top4`. [Bound9256.lean](verification/Bound9256.lean) combines the six inputs plus ordering, trace and squared trace as `DoubleStep.scalar_cap`. |
| Optional | Two additional scalar tests, independent of the upper-bound argument | See [additional checks](verification/Other_checks.md). [Station.lean](verification/Station.lean), [Multiplier.lean](verification/Multiplier.lean) and [Coupling.lean](verification/Coupling.lean) are supplied for these tests. |

No module constructs all geometric hypotheses from an arbitrary complex four-form. The scalar implication and explicit witnesses have different scopes. The package checks 21 axiom reports across eight modules, including the optional checks. The output names only `propext`, `Classical.choice` and `Quot.sound`. See the [Lean log](verification/logs/rebuild.txt), [arithmetic checks](verification/logs/audit.txt) and [witness checks](verification/logs/witnesses.txt).

## Reproduction

Run all commands from the **repository root**. Use Python 3 with assertions enabled. Check the repository inventory first. Use `sha256sum -c SHA256SUMS` on Linux or the first command below on macOS. The two Python checks need only the standard library.

```sh
shasum -a 256 -c SHA256SUMS
python3 -B papers/addendum/verification/witnesses.py
python3 -B papers/addendum/verification/audit.py
```

The [53 rational weights](verification/weights.json) can be checked without a numerical optimizer. The audit evaluates the identity on the ten vertices and 45 edge midpoints of the trace simplex. These values determine a quadratic on its affine span.

### Lean and Mathlib

The addendum uses eight standalone modules, separate from the `FermionPurity` target. The following commands reuse Mathlib from the main project. If the root environment is already set up, run only the final command with a Python interpreter that has SymPy installed. Initial setup needs Elan and network access.

```sh
python3 -m venv .venv
.venv/bin/python -m pip install -r papers/addendum/verification/requirements.txt
lake exe cache get
.venv/bin/python -B papers/addendum/verification/verify.py --repo .
```

The verifier checks both the toolchain and the dependency manifest. It regenerates the certificate in a temporary directory, compares it byte for byte and compiles the modules from source. The reference run used Python 3.11, SymPy 1.14.0, Lean 4.24.0 and the pinned Mathlib manifest. Architecture names may differ.

### Rebuild the PDF

Use the [repository build instructions](../README.md#rebuild-the-pdfs) with a full TeX Live installation. This comparison checks all four PDFs without replacing them.

```sh
python3 -B papers/build.py --check
```

The addendum builds from [Addendum.tex](source/Addendum.tex) and [series.sty](source/series.sty). The figures are [the purity boundary](source/boundary.tex) and [the explicit state](source/support.tex). Fonts and PDF bytes can vary between TeX distributions.

## Attribution

The text, figures and paper sources are shared under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The verification code uses the [MIT license](verification/LICENSE). References retain their own terms. OpenAI ChatGPT and Codex assisted with mathematical exploration, writing and computational verification.
