# From the papers to Lean

The [separate matrix concordance](papers/projection/CROSSWALK.md) covers the Pfaffian profile paper, including its own Theorem 1, the linear observation result and analytic additions. The [matrix type transcript](verification/projection/types.txt) uses the matching third library. The remainder of this file covers the SO(10) paper.

**Reference.** Christof Krieg, [Same Hessian, Different Ground States, v1.1](sources/Krieg_Same_Hessian_Different_Ground_States_v1.1_2026.pdf), pp. 1–12. The reference SHA-256 is `6532d9726ebf174f2b35ae664a85d9d786eba38dde4834bc63378d1b807a8271`. Page numbers below refer to that PDF. The fermion preprint has a separate version history.

Start by reading page 2 against [the actual declaration](MAATSO10/Paper.lean) and [fresh printed types](verification/contract.txt). The additional [review code](verification/Check.lean) expresses invariance using a map on fields, the orbit via two scalar equations and degree via a polynomial witness. It checks these interfaces in Lean. The choice of coordinates and the match to the printed mathematical conventions still require a human reading.

The [25 December checks](verification/CONVENTIONS.md) put the active group action, signed Cayley coefficients and the two fourth-derivative tests into [explicit Lean statements](verification/conventions.txt). The short historical kit below and the paper are unchanged.

## Read the quantifiers first

For **every** real tuple `(v,a,b,l)`, with `l` representing λ, the only premises are

$$
v>0,\qquad a>0,\qquad \lambda>0,\qquad
\sqrt{14}/4 < |b|/a,\qquad |b|/a < 8/3.
$$

They imply two different minimum-degree statements and an explicit existence statement.

| Page 2 requirement | Exact interface and audit |
|---|---|
| A real polynomial on the whole field space | [DegreeLE](MAATSO10/Degree.lean) supplies a single multivariate polynomial in the blade coordinates with total degree ≤ n, evaluating to F at **every** field. This excludes nonsmooth extensions and equality merely on a sample. |
| Invariant admissible competitor | [Invariant](MAATSO10/Action.lean) and `∀ y, F (X₀ v) ≤ F y`. Competitors may have other minimizers. The minimum need not have value zero in the Hessian-only class. |
| Same Hessian | Equality of `iteratedFDeriv ℝ 2` at the reference as continuous bilinear maps. It fixes all mixed entries. Equal eigenvalues alone would be a different condition. |
| Same three-jet | For every field on the orbit and each natural order j ≤ 3, equality of the ambient iterated Fréchet derivatives. At order zero evaluation recovers the value. No tangent restriction or field elimination. See [Jets](MAATSO10/Jets.lean) and [Orbit](MAATSO10/Orbit.lean). |
| Least degree six for each class | Two `IsLeast` statements on sets of attainable degree **caps**. Membership at 6 supplies existence. Minimality forbids every smaller cap. [TheoremOne](MAATSO10/TheoremOne.lean) uses the reference orbit member to pass from the stronger jet class to the Hessian class. |
| Eventual exact ground set | For each parameter tuple there exists a real K₀ ≥ 0 such that **every** K > K₀ works. For F = V + (K/v²)C² the result includes `∀ x, (∀ y, F x ≤ F y) ↔ Orbit v x`, the full jet, invariance, `DegreeLE 6 F` and `¬ DegreeLE 5 F`. This does not specify the optimal K₀ or its endpoint. |

The contrast with the original quartic follows separately from [cayley_counterexample](MAATSO10/Cayley.lean). [Review.contract](verification/Check.lean) joins it to all three conclusions. [Main](MAATSO10/Main.lean) proves `theorem_one` through [Minimum](MAATSO10/Minimum.lean). The four extra premises of `theorem_one_of_inputs` are discharged by `wedge_le_defect`, `zero_defect`, `local_orbit` and `invariant_span`. Quoting only that intermediate lemma would leave an incomplete proof.

## Coordinates and normalizations

* [Four](MAATSO10/Four.lean) uses `Fin 10` numbered 0–9 and `Blade` as four-element subsets. The 210 real coefficients in `Four` represent increasing wedges. Six comparison signs extend to all permutations, with repetitions zero. The mask 15 is the first four axes in [Coordinates](MAATSO10/Coordinates.lean). The product-space topology suffices for derivatives in finite dimension. Physical lengths are computed by N, not by silently interpreting the default function norm as Euclidean.
* The paper's 45-by-45 symmetric Q uses increasing pairs. Lean's 100-by-100 ordered matrix has zero repeated pairs. With B the signed duplication matrix, BᵀB = 2I and Q_ordered = B Q Bᵀ. Each traced power therefore carries a factor 2 to the power of its order. N = ‖Q_ordered‖²/24, C = tr(Q_ordered³)/8, tr4 = tr(Q_ordered⁴)/16. T uses ordered triples divided by 6. The denominator for the eight-form norm squared is 8! = 40320. See [Traces](MAATSO10/Traces.lean), [Shuffle](MAATSO10/Shuffle.lean) and [independent controls](verification/controls.py).
* P = 6N² − tr4, D = 4N² − tr(T²), V = λ(N−v²)² + aP + bvC. The sign of b is free inside the stated interval. Under positive rescaling X ↦ vX, all terms of the stabilized energy scale as v⁴, including K C²/v².
* `Special` alone says det g = 1. `Moves` adds gᵀg = I and equality of the transformed ordered tensors. [Change](MAATSO10/Change.lean) proves `change_op`, `lift_trans`, `op_injective`. Thus the unique active image of x is `changeAxes gᵀ x`. The transpose reverses the passive convention. [Review.action and Review.inv_iff](verification/Check.lean) test existence, uniqueness and both directions of the invariance translation.
* [Nearest](MAATSO10/Nearest.lean) proves `orbit_iff` for v > 0, identifying the orbit with N = v² and D = 0. [SupportFour](MAATSO10/SupportFour.lean) and [Simple](MAATSO10/Simple.lean) handle the support argument. Reversing one occupied and one unused axis preserves determinant and gives the opposite orientation. There is no quotient of the derivative domain.

## Remaining claims by page

| Page | Proof boundary |
|---|---|
| 1–2 | [Cayley](MAATSO10/Cayley.lean) gives N = 14, C = 168, tr4 = P = 588 at Φ, and V(X_C) = v⁴(3a−12\|b\|/√14) < 0. The signed blade list is explicit. The expansion from the complex volume form and the plotted arcs are separate checks. No Cayley optimality is assumed. |
| 3 | [Stationary](MAATSO10/Stationary.lean), [Positive](MAATSO10/Positive.lean) and [Local](MAATSO10/Local.lean) prove stationarity, a uniform nearest-direction curvature bound and local nonnegativity. The new `Review.strict_local` supplies strictness off the orbit. The irreducibility discussion is not a Lean classification. The full coordinate table has a separate exact check. |
| 4 | [Reflection](MAATSO10/Reflection.lean), [Odd](MAATSO10/Odd.lean), [Upper](MAATSO10/Upper.lean), [Lower](MAATSO10/Lower.lean) exclude degree ≤ 5. [Grading](MAATSO10/Grading.lean) counts homogeneous **O(10)** invariants in degrees 0–4 using basis uniqueness and weights, giving 1,0,1,1,4. The SO problem uses reflection averaging. [Projection](MAATSO10/Projection.lean) identifies Z4 with ‖∇C/6‖². [MatrixProof](MAATSO10/MatrixProof.lean) connects the four derivative rows, divided by norms squared 1,1,2,2, to determinant −2304. |
| 5 | [Exterior](MAATSO10/Exterior.lean) proves P = 2D − W, W = ‖X∧X‖². [Total](MAATSO10/Total.lean) proves W ≤ D and P ≥ D ≥ 0 via operators. [Compact](MAATSO10/Compact.lean) and [Stability](MAATSO10/Stability.lean) use a positive base-energy gap and completion of the square. Neither the printed normal-form route nor the exact maximum formula (5) is a premise. |
| 6 | The general explicit m estimate is analytical. A distinct later theorem [Twelve.constant](MAATSO10/TwelveResult.lean) implies K = 1400 at the fixed example. [BenchmarkReview](verification/BenchmarkReview.lean) checks it and the decimal caveat in the [audit](MATHEMATICAL_AUDIT.md). |
| 7–8 | The alternative V₆ has a different cubic and a weaker parameter range. Its construction and the scattering discussion are analytical. [Fourth](MAATSO10/Fourth.lean) proves equality of V and the **squared-cubic** stabilizer on the entire indicated plane and difference 216K in the fourth directional derivative at X₀ for v > 0. [tensor_contrast](verification/Conventions.lean) identifies this as the contraction of the difference of the ambient fourth Fréchet derivatives with four copies of the normalized direction. It also proves a zero contraction on another unit direction. |
| 9–10 | Numerical values, open channels, renormalization assumptions and finite one-loop comparisons are outside the classical theorem. No loop-level mass identity was checked here. |
| 11–12 | V₈ and V₊ comparisons, the separate failed running benchmark, plots, literature and auxiliary scripts have their own evidential scope. The Weyl-character computation is external. No unification conclusion follows. |

For extension-specific limits see [verification status](VERIFICATION_STATUS.md). For an executable route see [reproducibility](REPRODUCIBILITY.md).
