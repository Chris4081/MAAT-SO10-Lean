# Exact Gradient Profiles and Sharp Projective Distances for Pfaffians of Alternating Gram Matrices

**Christof Krieg · 23 December 2026 · Discussion preprint 1.0**

[PDF, 14 pages](../../output/pdf/05_Pfaffian_Profiles.pdf) · [LaTeX](main.tex) · [Bibliography](references.bib) · [Lean library](../../ProjectionCompatibility/README.md) · [Types by page](CROSSWALK.md) · [Prior work](LITERATURE.md) · [German audit](AUDIT.de.md) · [Discussion text](ACADEMIA.md)

A fixed alternating pairing $D$ acts on the columns of a rectangular matrix. On the unit Frobenius sphere we prescribe the modulus of the Pfaffian of $2FDF^{\mathsf T}$. How fast can this quantity change? How close can two prescribed levels come? Theorem 1 answers both questions over the real and complex numbers. Page 9 exhibits two matrices at the same positive level, with the same left Gram matrix and different speeds. This is a useful test of any proposed shortcut.

## Independent verification

Start in a new directory containing either the extracted review kit or a complete checkout of the matching revision. Commands assume a POSIX shell and run from the root containing `lean-toolchain`. Git, Elan, Python 3 and the usual build tools are required. No local research data, other project checkouts, Python packages or TeX installation are needed for the formal check. A first installation needs network access to the toolchain and dependencies. Keep the Git metadata of the external packages. The standalone package contains no project build objects and sets only the matrix library as the default. The repository has three targets, so name the target explicitly.

### 1. Check the source snapshot and build

Use `shasum -a 256 -c SHA256SUMS` on macOS if `sha256sum` is unavailable. Digests detect changes relative to the supplied list. Authenticate the source or the archive digest separately.

```sh
set -eu
work=$(mktemp -d)
unset LEAN_PATH LEAN_SRC_PATH PYTHONOPTIMIZE
test ! -e .lake
test -z "$(find . -name '*.olean' -print -quit)"
sha256sum -c SHA256SUMS
lean --version
lake --version
export LEAN_NUM_THREADS=2
lake exe cache get
python3 -B verification/ci_build.py ProjectionCompatibility
python3 -B verification/projection/check.py "$work/reports"
diff -u verification/projection/types.txt "$work/reports/types.txt"
diff -u verification/projection/inventory.txt "$work/reports/inventory.txt"
```

The resource monitor runs `lake build ProjectionCompatibility`. The manifest pins Mathlib v4.24.0 at `f897ebcf72cd16f89ab4577d0c826cd14afaafc7` and its transitive dependencies. Use Lean 4.24.0. Fetching the external Mathlib cache saves time. Do not copy previous project objects or update dependency revisions. The auditor checks Git revisions, tracked edits in packages, imports, object inventory, forbidden source forms and the axioms of every project declaration, including compiler-generated auxiliaries.

The expected [inventory](../../verification/projection/inventory.txt) contains 55 modules with 774 constants, including 653 theorem entries. The [named output](../../verification/projection/types.txt) covers 453 distinct names with type and axiom queries. These are different counts. The only observed dependencies in the union are `propext`, `Classical.choice` and `Quot.sound`. Run the [driver](../../verification/projection/Types.lean) yourself with `lake env lean verification/projection/Types.lean` to inspect the raw output. The Lean kernel, toolchain, dependencies and correspondence of the formal statement with the intended mathematics remain review obligations.

### 2. Try to falsify the paper

1. Read [Exact](../../ProjectionCompatibility/Exact.lean) with pages 2 and 7. Check the factor $2^r$, the two domains for the level and the distinction between a squared norm and a norm.
2. On pages 4–6 try changing the frame between summands, omitting the common sign or moving the row weights through a unitary transformation. The failure examples explain the restrictions.
3. At a zero compare [Zero](../../ProjectionCompatibility/Zero.lean) with [Edges](../../ProjectionCompatibility/Edges.lean). A maximum local slope does not imply differentiability at every zero.
4. Compare the full-space [Proposition 2](../../ProjectionCompatibility/Obstruction.lean) with the **analytic** Proposition 5 on page 13. For two real rows, supplying the norm can reduce the dimension. The general statements concern fixed linear observations over the base field.
5. The scalar optimization is known. A particularly useful review would identify an earlier derivation of the joint transverse bound for arbitrary strengths or the exact distance between every pair of levels when the pairing rank exceeds the row count.

### 3. Reproduce the external checks and figures

Continue in the same shell. The scripts use assertions, exact symbolic arithmetic and seeded examples. Last digits in the [recorded output](../../verification/projection/controls.txt) can vary across numeric libraries. No numerical estimate enters a Lean proof.

```sh
python3 -m venv "$work/venv"
py="$work/venv/bin/python"
"$py" -m pip install -r papers/projection/requirements.txt
"$py" -B verification/projection/controls.py
"$py" -B verification/projection/rectangular.py
"$py" -B verification/projection/sphere.py
cp -R papers/projection "$work/paper"
MPLCONFIGDIR="$work/mpl" "$py" -B "$work/paper/figures.py"
```

[Figure 1](figures/arc.pdf) parametrizes one attaining arc. [Figure 2](figures/profiles.pdf) varies the row count and strengths. [Figure 3](figures/distances.pdf) compares the sharp distance with lower bounds from the global constants. The PDFs are vector plots calculated by [figures.py](figures.py).

### 4. Compile the article

Use TeX Live with pdfLaTeX, BibTeX, latexmk and the packages listed in [main.tex](main.tex). The included vector figures suffice. To omit step 3 first run `cp -R papers/projection "$work/paper"`. The separate LaTeX archive can instead be compiled directly from its extracted directory.

```sh
cd "$work/paper"
export SOURCE_DATE_EPOCH=1797984000 FORCE_SOURCE_DATE=1
latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex
```

Inspect `main.pdf` and the final pass in `main.log`. Different TeX or font installations can change line breaks and PDF bytes. The local verification used TeX Live 2025. The mathematical article is self-contained. The author credits, attribution terms and status of external checking are distinct from the version of the underlying proof collection (1.3) and from the repository's earlier release.

Original manuscript, figures and documentation © 2026 Christof Krieg, [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Original software under the [MIT license](../../LICENSE).
