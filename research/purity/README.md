# Four fermions in ten orbitals · 22 December 2026

**25 December update.** For $p_1=7/54$ the [unrestricted bound](../tangent/README.md) is now $89\le 972\max p_2<90.69808$. This page documents the earlier argument.

Christof Krieg · [Repository overview](../../README.md) · [Deutsche Lesehilfe](README.de.md) · [Earlier addendum](../../output/pdf/04_Nine_and_Ten.pdf) · [Proof status](../../VERIFICATION_STATUS.md)

**What is the largest two-particle purity at $p_1=7/54$?** For trace-one marginals write $p_k=\mathrm{tr}(\gamma_k^2)$. In the five-pair model we partition the ten orbitals into five pairs and occupy two complete pairs at a time. This allows $\binom{5}{2}=10$ amplitudes among the $\binom{10}{4}=210$ available in the full problem. The [five-pair construction](../../Fermion/FreeL/README.md) attains $89/972$. The analytical argument for real or complex states now gives

$$
89 \le 972 \max p_2 < 91.5475 .
$$

**24 December update.** The [field-level proof](../transfers/Joint/README.md) now establishes this bound for all 210 complex amplitudes and proves existence of a greatest value. It uses a stronger occupation test to bypass one of the older conditions. The 22 December scalar implication described below retains its hypotheses. The exact unrestricted maximum remains open.

## How to review the bound

Use the orthonormal increasing determinant basis. Let $t_1\ge\cdots\ge t_{10}$ be the eigenvalues of $T=4\gamma_1$. With $W=\lVert X\wedge X\rVert^2$, the [normalization identity](../../papers/addendum/source/Addendum.tex) gives $972p_2=58+27W$. The target $89/972$ corresponds to $W=31/27$.

Start with [FreshCap.scalar_cap](lean/FreshGlobal.lean) and [the analytical derivation, §7](notes/bessel.md). The letters `a` through `j` in that theorem denote ordered occupations. The block calculations use some of the same letters for different quantities. Check all of the following on the **same state**.

| Lean input | Mathematical obligation |
|---|---|
| `ord`, `tr`, `sqtr` | Decreasing order, sum 4 and sum of squares $56/27$. |
| `hh`, `ll` | The [high and low deletion estimates](lean/Bound.lean) for the largest and smallest occupations. |
| `common` | A single residual $R$ obeys the floor inequality and all three [scaled projection tests](lean/FreshCuts.lean). Separate choices of $R$ would weaken the statement. |
| `h3`, `u3` | The [top-three estimate](lean/Top.lean) and [deletion constraint](lean/Balance.lean) must share $P$. |
| `joint` | [PositiveCap.Joint](lean/Support91.lean) for the sum $L$ of the four largest occupations. This includes $W-v^2\le31/27$, $v^2+2y^2\le(4-L)^2/4$ and the linked bounds in `Data`. |

The [spectral certificate](lean/FreshProducts.lean) and [supporting inequalities](lean/FreshSupports.lean) give $W<497/400$. The Lean conclusion uses $183095/1944000=36619/388800=91.5475/972$. This improvement over $91.561/972$ uses the spectral and supporting inequalities independently of the exclusions below. A conditional result for a particular choice of block masses cannot replace this global step.

## Calculations in order

The German notes preserve the hypotheses at each stage. The [projection argument](notes/projections.md) gives the earlier normalization and geometric background. For the split into four inner and six outer orbitals, write $X=A+B+C+F+E$ in decreasing inner degree. With juxtaposition denoting exterior multiplication, use $m=\lVert2AE+C^2+2BF\rVert$, $v=\lVert2BE+2CF\rVert$ and $y=\lVert2CE+F^2\rVert$. Then $W=m^2+v^2+y^2$.

| Stage | What to check | Source and calculations |
|---|---|---|
| 21 Dec · [VZero21](notes/zero.md) | The even contribution and cancellation when $v=0$. Vanishing $v$ permits nonzero odd-sector mass. | [Witness](lean/Witness.lean) · [cover checks](checks/zero/) |
| 21 Dec · [VPositive21](notes/positive.md) | Quantitative extension and common projection data for positive $v$. | [Joint](lean/Support91.lean) · [checks](checks/positive/) |
| 22 Dec · [VSharedJ21](notes/shared.md) | One test form for two mixed products. The scalar bound reaches $91.561/972$. | [SameTest](lean/SameTest.lean) · [scalar cap](lean/Global.lean) · [checks](checks/shared/) |
| 22 Dec · [VBessel21](notes/bessel.md) | A common Bessel estimate excludes 4B. A separate calculation gives $91.5475/972$. | [Exclusion](lean/Exclude.lean) · [scalar cap](lean/FreshGlobal.lean) · [checks](checks/bessel/) |
| 22 Dec · [VColumns21](notes/columns.md) | Four column losses exclude 5 and 6A under the specified data. | [Region](lean/Region.lean) · [6B](lean/Sixth.lean) · [checks](checks/columns/) |
| 22 Dec · [VPolar21](notes/polar.md) | A polar test excludes 6B. [Polar.free](lean/Release.lean) allows $j,f$ to vary while retaining the other assumptions in `Data`. | [Phase](lean/Orientation.lean) · [candidate 7](lean/Seventh.lean) · [remaining constraints](lean/Window7.lean) · [checks](checks/polar/) |

**A failed shortcut.** The polar test uses a different normalization from the earlier unit two-form estimate. [Polar.distinct](lean/Orientation.lean) checks the numerical identity $j+0.35f(s+t)=283/185>1.4995$ in the four-parameter example of [§3](notes/polar.md). Here $f$ denotes the norm of the exterior square of $F$. The local variable named `f` inside `Polar.distinct` represents the entire polar contribution $f(s+t)$. The original bound on $j+0.35f$ survives. The reference to `Beweis.md` in that module corresponds to the polar note.

**What survives?** [Polar.seventh](lean/Seventh.lean) supplies scalar data satisfying `Axes` and `Extended` with $W=1.22249505$, hence a score of $91.00736635$. This shows why these conditions alone cannot force a score below 91. Realizability by a single four-form is unknown. The value supplies no new lower bound on the physical optimization problem. See [§7 of the polar note](notes/polar.md) for additional restrictions on orientation.

## Reproduce from the repository root

Use the pinned Lean and Mathlib versions and Python packages in the [clean build guide](../../REPRODUCIBILITY.md). After installing Elan and obtaining the repository, run the following in a fresh checkout. Use a virtual environment outside the checkout for Python.

```sh
unset LEAN_PATH LEAN_SRC_PATH PYTHONOPTIMIZE
lake exe cache get
python3 -B research/purity/verify.py --jobs 2
work=$(mktemp -d)
python3 -m venv "$work/venv"
. "$work/venv/bin/activate"
python -m pip install -r Fermion/requirements.txt
python -B research/purity/reproduce.py --fields
```

* [verify.py](verify.py) uses a fresh temporary directory outside the Lake targets. It checks the [module and query inventory](queries.txt), compiles 91 modules, checks 276 named reports and inspects all declarations in those modules. The [reference run](logs/lean.txt) covered 1,138 constants including auxiliary declarations. The only axiom dependencies were `propext`, `Classical.choice` and `Quot.sound`. Hypotheses in theorem statements remain in force. Omit `--jobs 2` for a serial run.
* [reproduce.py](reproduce.py) regenerates 16 Lean files and six weight tables in a temporary directory. It compares bytes after the documented namespace change from `SharedR` to `CloudProducts` for one file. It checks both rational covers and the candidate calculations. The [reference log](logs/calculations.txt) separates the eight optional field tests selected with `--fields`. Floating-point comparisons, including the cancellation example's numerical cross-check, are regression evidence. The cover traversal is an external rational computation.
* The [workflow](../../.github/workflows/verify.yml) runs both commands in the fermion job. Neither standalone calculation is part of `lake build FermionPurity`. The [original addendum checks](../../papers/addendum/verification/) retain their own inventory.

OpenAI ChatGPT (referred to as Cloud in the notes) and Codex assisted with the arguments, code, tests and writing. The notes document exploratory choices and unsuccessful routes. No claim of independent peer review or priority is made. [Attribution and licenses](../../ATTRIBUTION.md) apply.
