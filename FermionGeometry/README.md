# Can an orbital split rule out high two-particle purity?

**24 December 2026 · Christof Krieg** · [Deutsch](README.de.md) · [Repository overview](../README.md) · [Reproduce the checks](../verification/geometry/RUN.md)

For a pure state of four fermions in ten orbitals, fix one-particle purity at $p_1=7/54$. The [five-pair example](../papers/README.md) reaches $p_2=89/972$. Here a state is specified by 210 complex four-form amplitudes. We give a sufficient test for $972p_2<91$. The [25 December result](../research/tangent/README.md) gives the stronger unrestricted bound $972p_2<90.69808$ by a different argument. The optimum remains open.

## The test

Choose one orthonormal orbital basis and split the first four orbitals from the remaining six. Expand the normalized four-form $X=A+B+C+F+E$ by the number of occupied orbitals among the first four. Each mass is the sum of squared absolute amplitudes in its sector. The table uses exact decimals.

| Inner occupation | Component | Mass | Center | Upper limit |
|---:|:---:|:---:|---:|---:|
| 4 | $A$ | $a$ | 0.33465 | 0.33469 |
| 3 | $B$ | $b$ | 0.16940 | 0.16944 |
| 2 | $C$ | $c$ | 0.27145 | 0.27149 |
| 1 | $F$ | $d$ | 0.12630 | 0.12634 |
| 0 | $E$ | $e$ | 0.09820 | 0.09824 |

Write products as exterior products. In the part of $X\wedge X$ with all four inner orbitals occupied, form the vector $M=2AE+C^2+2BF$. Define $K=|\langle M,C^2\rangle|/\|M\|$ for $M\ne0$, with $K=0$ at $M=0$. This is a projection magnitude. The SO(10) coupling uses the same letter in a different problem.

* **One suitable basis suffices.** If the five one-sided limits hold together with $K\le c$ in that basis, [Cut16.one_cut](Cut16.lean) gives $972p_2\le90.99914$ for the original state. The rotation preserves the two purities. It can change the masses and $K$.
* **At the exact center**, [Cut16.at_center](Cut16.lean) gives $972p_2\le90.982606$ when $K\le c$. Conversely, reaching 91 at these masses would require $K>1.00132c$. In the larger region only $K>c$ follows from [Cut16.outside](Cut16.lean).
* **For arbitrary masses**, [KyFan16.threshold](KyFan16.lean) gives a necessary test for reaching 91. For every unit test $J$ that attains the middle output norm, [the explicit upper bound](Master15.lean) must be at least $11/9$. Its spectral input is the sum of the two largest squared singular values of $J$.

The occupation split need not be natural. Neither a paired expansion nor stationarity is assumed. The real-coordinate specialization is [Paper16.real_box](Paper16.lean).

## How to inspect the proof

Start with the [printed statements and definitions](../verification/geometry/statements.txt). The numerical cut is a theorem about a single vector. The intermediate predicate `High15.Data` represents a relaxation. The proof constructs its witnesses from that vector.

| Step | Check |
|---|---|
| Input and normalization | [Load16](Load16.lean) numbers increasing quadruples lexicographically from orbitals 0 through 9. [Density16](Density16.lean) checks the factor $1/\sqrt{24}$ on ordered amplitudes, positive semidefiniteness, Hermiticity and trace one. |
| Identity | [Purity16](Purity16.lean) uses the partial trace on ordered tensor slots. [FockPurity16](FockPurity16.lean) and [Paper16.identity](Paper16.lean) give $W=\|X\wedge X\|^2=2-32p_1+36p_2$. At the chosen $p_1$, $972p_2=58+27W$. |
| Shared signs | The other two outputs are $V=2BE+2CF$ and $Y=2CE+F^2$. [VTest16](VTest16.lean) chooses a common test for $V$. [VDrop16](VDrop16.lean) retains the signed real contributions $r,z$ with $r+z=\|V\|$. Separate absolute values could change cancellation after rescaling. |
| Deletion and mixed estimates | [DeletionFock16](DeletionFock16.lean) and [DeleteBlocks16](DeleteBlocks16.lean) bound $\|V\|^2+2\|Y\|^2$ by $(b+2c+3d+4e)^2/4$. [BF16](BF16.lean) couples the first two outputs. [CFGeom16](CFGeom16.lean) transfers the total norm between a singular frame for $J$ and a frame adapted to $CE$. |
| Spectrum | [Paper16.universal](Paper16.lean) quantifies an auxiliary number. [KyFan16.maximum and measured](KyFan16.lean) identify the actual spectral maximum, including tied and zero singular values. |
| Joint conditions | [Bridge16](Bridge16.lean) derives the scalar premises. [Cases16.combined](Cases16.lean) joins them with the split rescaling and its mixed term. [Box15](Box15.lean) applies the one-sided limits. |
| Basis change | [Unitary16](Unitary16.lean) verifies tensor isometry. [Orbit16](Orbit16.lean) preserves the two-copy overlaps, [Compress16](Compress16.lean) returns to blade coordinates, and [Cut16](Cut16.lean) states the result for the original input. |

## Why the hypotheses matter

**An attainable example.** The [sparse family](../verification/geometry/witness.py) has 13 specified amplitudes and $K=0$. Its center masses and partial traces are checked externally by [a second calculation](../verification/geometry/verify_witness.py). [Witness15.existence](Witness15.lean) checks the intermediate-value argument from scalar formulas. The coordinate evaluation of this particular family is external. It gives $64.32<972p_2<64.35$ at the target purity and says little about sharpness.

**Two rejected data sets.** The first set, labelled 15A, needs $y=\|Y\|=0.3286$. [Uniform16.no15A](Uniform16.lean) gives $y<0.3286$ under its other data. The second, 15B, passes [the scalar test](Challenge15.lean) at 91.0092604 and [uniform sector rescaling](Scaling15.lean) in a collinear model. [SplitGeom16.no15B](SplitGeom16.lean) separates the pure and mixed parts of $C$ and gives $y^2<0.3247^2$, whereas 15B needs $y=0.3282$. The mixed bound uses the unnormalized $F$ and the factor $0.559\cdot0.1263$. With the other stated data [Cases16.score15B](Cases16.lean) gives $972p_2<90.947562$. Each exclusion depends on the specified data.

**Coverage fails for some states.** The three-term example in the [verification guide](../verification/geometry/RUN.md) has the prescribed $p_1$ but no choice of four orbitals meets the mass limits. Its score is only 58. A global argument could still target just states with $W\ge11/9$, or bound the complementary region separately.

The [earlier scalar calculations](../research/purity/README.md) and [matrix library](../ProjectionCompatibility/README.md) have independent verification paths. This library imports only its own modules and Mathlib.
