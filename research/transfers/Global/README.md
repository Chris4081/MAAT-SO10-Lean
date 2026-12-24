# Natural orbitals and the two equality families

The input is a vector of 210 complex amplitudes. Both reduced density matrices have trace one. All orbital indices start at zero.

## Natural orbitals

[Natural.lean](Natural.lean) proves covariance of the one-particle matrix under the **same** unitary acting on each of the four tensor slots. `NaturalOrbitals.exists_rotation` gives a diagonal one-particle matrix in an orbital frame, including repeated eigenvalues and zeros. The decreasing occupations $t_i=4(\gamma_1)_{ii}$ satisfy

$$
\sum_i t_i=4,\qquad \sum_i t_i^2=16 p_1.
$$

[Affine.Bound](../Affine/Bound.lean) derives the affine inequality from these data and the incident estimates. [Rigidity.lean](Rigidity.lean) tests a separate conditional argument. It requires a stronger stationarity hypothesis than the one obtained for actual fields. The endpoint proof uses [CPair.stationary](../Affine/Endpoints.lean).

## Endpoint representatives

| Family | Lean results | Purities $(p_1,p_2)$ |
|---|---|---|
| Slater | [Slater.orbit_iff](Slater.lean) characterizes $p_1=1/4$ by support on the single blade $0123$ in some unitary frame. `Slater.two_body` gives the second purity. | $(1/4,1/6)$ |
| Yang | [YangOrbit.endpoint](Yang.lean) verifies ten equal amplitudes of squared modulus $1/10$ on the unions of two of the five consecutive pairs, allowing a common complex phase and a unitary orbital change. | $(1/10,1/12)$ |

The reverse Yang argument starts with [CPair.square_shape](../Affine/Shape.lean). [Square.lean](Square.lean) computes the ordered four-slot tensor of a squared two-form and proves covariance. [Youla.lean](Youla.lean) uses the square Youla factorization from [ProjectionCompatibility](../../../ProjectionCompatibility/Completion.lean). The scalar Hermitian square $(9/25)I$ forces all five strengths to be $3/5$. [Std.lean](Std.lean) fixes the orientation and [Standard.lean](Standard.lean) computes the resulting amplitudes.

## Why this line is least

[Attainment.lean](Attainment.lean) constructs both witnesses in the original input coordinates. `AffineAttainment.least_affine` proves that every affine majorant on normalized inputs dominates $(1+20p_1)/36$ at every $p_1$ in $[1/10,1/4]$. The comparison uses the two witnesses and linear interpolation. The pointwise optimal purity at interior values is a separate problem.
