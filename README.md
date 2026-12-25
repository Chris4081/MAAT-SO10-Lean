# MAAT-SO10-Lean

**Three mathematical questions in Lean 4** · Christof Krieg · 25 December 2026 · [Deutsch](README.de.md)

| Question | Result and proof status | Lean entry point | Paper | Open question |
|---|---|---|---|---|
| Can local measurements determine the ground state of an SO(10) potential? | Two examples agree through order three. Degree six is minimal under the paper's assumptions. **Formal.** | [MAAT.paper_v11](MAATSO10/Paper.lean) | [Same Hessian, Different Ground States](sources/Krieg_Same_Hessian_Different_Ground_States_v1.1_2026.pdf) | Is the Cayley direction globally decisive? |
| How pure can a pair of fermions be at $p_1=7/54$? | **Lean proves** $89\le 972\max p_2<90.69808$. The five-pair maximum is exactly $89/972$. | [Global theorem](research/tangent/Seven/GlobalBound.lean) · [Guide](research/tangent/GUIDE.md) | [Exact pair maximum](output/pdf/02_Pair_Maximum.pdf) | Can any state exceed $89/972$? |
| How close can two Pfaffian levels be? | An exact gradient envelope and minimum projective distance for fixed real or complex skew pairings. **Formal, with separate endpoint theorems.** | [FullPf.full_profile](ProjectionCompatibility/Exact.lean) · [Zero](ProjectionCompatibility/Zero.lean) | [Exact Gradient Profiles](output/pdf/05_Pfaffian_Profiles.pdf) | Which frames realize equality? |

## Checking the SO(10) theorem · 25 December 2026

At the same reference point, two potentials can agree through order three while their fourth derivatives distinguish some directions and miss others. For the same stabilizing $K$, the fourth derivative of their difference is $216K$ along $(e_{1256}+e_{3456})/\sqrt{2}$ and zero along $e_{5678}$. [Read the assumptions and checks](verification/CONVENTIONS.md) or inspect the [Lean statement and dependencies](verification/conventions.txt).

The new checks cover the group action, the minimizing orbit and the signed Cayley coordinates. The [benchmark bounds](MAATSO10/TwelveResult.lean) are sufficient. Whether the Cayley direction sets the global threshold [remains open](OPEN_PROBLEMS.md).

## Four fermions in ten orbitals · 25 December 2026

**All 210 complex amplitudes are free.** Fix the one-particle purity of a normalized pure state at $p_1=7/54$. A known paired state attains $972p_2=89$. [`Seven.tensorMaximumTight`](research/tangent/Seven/GlobalBound.lean) proves that the global maximum exists and is strictly below $90.69808$ on this scale. Whether it is below 90 or exactly 89 remains open.

The [full tangent test](research/tangent/proof/TTest.lean) gives necessary conditions on a maximizer. For the additional [local stability estimate](research/tangent/proof/TConclusion.lean), Lean assumes `FT.Entries`. The 44,310 coefficient comparisons have [exact external checks](research/tangent/checks/README.md). The global bound is independent of that assumption.

[Start here](research/tangent/README.md) · [Proof guide](research/tangent/GUIDE.md) · [20 theorem statements and axioms](research/tangent/audit/statements.txt)

### Earlier bounds · 24 December 2026

**Intermediate result.** At $p_1=7/54$ the unrestricted maximum satisfies $89\le972\max p_2<91.5475$. [The upper bound](research/transfers/Joint/Second.lean) covers every normalized pure state of four fermions in ten orbitals, with all 210 complex amplitudes free. [The maximum theorem](research/transfers/Joint/Maximum.lean) proves attainment and supplies a state at $89/972$. The [proof guide](research/transfers/Joint/README.md) also explains the separate proof of $972p_2<91.885$.

The [supplement](research/transfers/README.md) covers the affine equality cases, sharp bounds through nine orbitals, local crossing and the Pfaffian mass criterion. It has a [separate verification procedure](research/transfers/README.md#reproduce-the-checks).

Can one choice of four orbitals rule out a high two-particle purity? **Yes, under explicit conditions.** For a normalized state with $p_1=7/54$, one basis satisfying [five mass limits and a projection test](FermionGeometry/README.md) gives $972p_2\le90.99914$. Lean derives the bound from all 210 complex amplitudes and proves that a common unitary change of basis preserves both purities. A [three-term example](verification/geometry/RUN.md) misses the mass limits in every basis. The later global proof dispenses with these extra hypotheses.

[Proof guide](FermionGeometry/README.md) · [Main theorem](FermionGeometry/Cut16.lean) · [Exact statements](verification/geometry/statements.txt) · [Rebuild and examples](verification/geometry/RUN.md)

## Projection compatibility · 23 December 2026

A measurement of the Pfaffian modulus constrains how far the input matrix must rotate to reach a second value. One explicit arc realizes all the minimum distances. For more active column pairs than row pairs, the polynomial cannot factor through a fixed linear map to one square matrix of the row size. The [sharp dimension theorem](ProjectionCompatibility/Obstruction.lean) in Lean shows that even deciding vanishing on the full input space requires the row count times the rank of the pairing in linear coordinates.

[Independent library](ProjectionCompatibility/README.md) · [Paper and figures](papers/projection/README.md) · [Theorem map](papers/projection/CROSSWALK.md) · [Literature comparison](papers/projection/LITERATURE.md)

## Reading the earlier work

* **22 December** · [Four-fermion calculations and limits](research/purity/README.md).
* **21 December** · [Nine and ten orbitals](output/pdf/04_Nine_and_Ten.pdf) and [the four fermion manuscripts](papers/README.md).
* **19 December and earlier** · [Detailed research history, SO(10) hypotheses and citations](docs/Research-History.md). [Zenodo v1.0.1](https://doi.org/10.5281/zenodo.25340168) archives the original formalization. Cite the particular revision for later work.

## Verify the current purity bound

Run from the root using Elan, Git and Python 3.11. The verifier rebuilds 697 project modules in an empty directory. For a quick source and import check only, use `--plan`.

```sh
lake exe cache get
python3 -B research/tangent/verify.py -j 2
```

[Instructions and external controls](research/tangent/README.md) · [All verification procedures](REPRODUCIBILITY.md)

### Verify the earlier 24 December transfer separately

From the root of the extracted ZIP or Git checkout, use Elan, Git and Python 3.11. The first run downloads the compiler and external packages. The check rebuilds all 251 required project modules from source.

```sh
set -eu
lake exe cache get
reports=$(mktemp -d)
python3 -B research/transfers/verify.py --packages .lake/packages -j 2 \
  --report "$reports/transfers.txt" --full-report "$reports/full.txt"
tail -n +2 research/transfers/verification-full.txt > "$reports/expected.txt"
tail -n +2 "$reports/full.txt" > "$reports/actual.txt"
diff -u "$reports/expected.txt" "$reports/actual.txt"
```

Expect 4,804 declarations and 264 named results in the full inventory. The comparison skips only the platform header of the [reference transcript](research/transfers/verification-full.txt). An empty `diff` means the reports match. See the [proof guide](research/transfers/Joint/README.md) for the assumptions, the two distinct arguments and the open maximum problem.

## Verify the underlying fermion geometry alone

Use the pinned Lean and Mathlib v4.24.0 environment. The fermion geometry target depends only on Mathlib. The [matrix library](papers/projection/README.md) has its own build instructions.

```sh
lake exe cache get
lake build FermionGeometry
reports=$(mktemp -d)
python3 -B verification/geometry/check.py "$reports"
diff -u verification/geometry/types.txt "$reports/types.txt"
diff -u verification/geometry/statements.txt "$reports/statements.txt"
```

For the larger builds use the [memory-aware commands](REPRODUCIBILITY.md). The [workflow](.github/workflows/verify.yml) runs five Lean jobs and separate external checks. The default target stays `MAATSO10`. [Review](REVIEW.md) · [Verification status](VERIFICATION_STATUS.md) · [Open problems](OPEN_PROBLEMS.md) · [AI assistance](AI_TRANSPARENCY.md) · [Attribution and licenses](ATTRIBUTION.md)
