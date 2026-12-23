# ProjectionCompatibility

**A standalone Lean 4 library for real and complex matrices** · Christof Krieg · 23 December 2026

[Article](../output/pdf/05_Pfaffian_Profiles.pdf) · [Concordance](../papers/projection/CROSSWALK.md) · [Rebuild guide](../papers/projection/README.md) · [German audit](../papers/projection/AUDIT.de.md)

A matrix of measurements can have two constraints at once. One may prescribe a Hermitian Gram matrix and an alternating pairing, or a Pfaffian level and a required overlap with another matrix. The question is whether *the same entries* can realize both. The library treats the matrix questions independently of their physical motivation. Its only external mathematics dependency is Mathlib.

## One example

Take four rows, six columns, and the skew pairing with three blocks of strengths $2,1,1/2$. On the unit Frobenius sphere the modulus of $\operatorname{Pf}(2FDF^{\mathsf T})$ ranges from zero to $1/2$. The nearest zero and maximum lie $\pi/6$ radians apart.

Dropping the third block to zero leaves both numbers unchanged. Yet a linear observation that can decide zero versus nonzero on **all** inputs requires 24 field coordinates before the change and only 16 after it. The extremal profile and the entire polynomial carry different information.

## Suggested reading order

| Question | Lean entry | Exact scope |
|---|---|---|
| Can two prescribed matrices be realized by the same pairs of columns? | [Gram](Gram.lean) · `PCT.gram_iff`, `fixed_iff`, `minimum` | Paired positive pivots, positive semidefinite block, even rank, rank divided by two as minimum number of pairs. |
| Can a mass or spectral test be used without constructing columns? | [Mass](Mass.lean) · [Estimates](Estimates.lean) · [Transfer](Transfer.lean) | The arbitrary mass criterion quantifies over a Gram matrix. The closed test is for canonical coordinates. Weighted inequalities require their stated partial-sum inputs. |
| Which pair strengths matter? | [Youla](Youla.lean) · [Blocks](Blocks.lean) · [TopPairs](TopPairs.lean) | Pair decomposition, repeated singular values, choice of a leading set even at ties. |
| What can a fixed linear observation discard? | [Obstruction](Obstruction.lean) · `FullPf.detector_dimension`, `no_square_detector`, `detector_sharp` | On all matrices, zero detection needs at least the row count times the pairing rank when the rank is sufficient. Projection to the active columns attains that count. |
| How can one compare simultaneous derivatives? | [Minors](Minors.lean) · [Form](Form.lean) · [Mixture](Mixture.lean) · [JointFrame](JointFrame.lean) · [Operator](Operator.lean) | A single finite signed mixture on one frame. Separate row bounds and the sum of transverse squares. |
| How is the maximum proved? | [Reduction](Reduction.lean) · [Extreme](Extreme.lean) · [Sphere](Sphere.lean) · [Attain](Attain.lean) | Two virtual masses, a known scalar extremum proved here by a three-coordinate argument, and explicit attainment. |
| Where is the matrix theorem? | [Exact](Exact.lean) · [Zero](Zero.lean) · [Edges](Edges.lean) · [Instances](Instances.lean) | `FullPf.full_profile`, `zero_maximum`, `limit_profile` and `low_rank`. The slope at zero is separate from the positive-level gradient. |

## Building

From the repository or standalone review root run the following.

```sh
lake exe cache get
lake build ProjectionCompatibility
python3 -B verification/projection/check.py reports
```

The [umbrella](../ProjectionCompatibility.lean) imports 54 proof modules. The [type driver](../verification/projection/Types.lean) checks 453 names. The [full inventory](../verification/projection/inventory.txt) also traverses auxiliary declarations. The Lean namespaces `PCT`, `PCT.Winkel`, `PCT.Profil`, `PCT.FixedD`, `ProjectionCompatibility` and `FullPf` are unchanged. Former flat imports such as `import Exact` now read `import ProjectionCompatibility.Exact`. No older proof was substituted for a later theorem.

## Development and scope

The initial question came from comparisons of common projections in four-fermion research. Early work on pair pivots (1.0) led to angle bounds (1.1), a scalar profile (1.2), the signed fixed-pairing comparison (1.2.1) and the matrix proof (1.3). This edition adds an independent obstruction to linear dimension reduction. The earlier conditional implications remain identifiable as such. MAAT supplied motivation for looking at shared losses. No MAAT assumption occurs in the proofs.
