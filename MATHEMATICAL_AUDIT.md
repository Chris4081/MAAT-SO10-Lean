# Adversarial review of the public proof

## Attempts to overstate the ten-orbital result · 25 December 2026

The [proof guide](research/tangent/GUIDE.md) fixes $p_1=7/54$ and $q=972p_2$ on the normalized complex state space.

* **Does the upper bound assume pairing or a favorable choice of basis?** [`Seven.tensorMaximumTight`](research/tangent/Seven/GlobalBound.lean) quantifies over the full tensor problem. A unitary change to natural orbitals permits the spectral estimates. The paired state supplies the lower bound. The strict upper bound $90.69808$ rules out 91 and leaves 90 open.
* **Does stationarity certify a maximum?** The [external interval calculation](research/tangent/checks/README.md) at $q\approx83.912622$ finds three negative directions for the sign convention $K=-D^2L/2$. [`FT.rejectD`](research/tangent/proof/TDecision.lean) rejects the example under its explicit hypotheses. This tests the need for a second-order condition.
* **Can minimum curvature 16 justify $q+48d^2\le89$ on a whole neighborhood?** The [curve calculation](research/tangent/checks/curve.py) gives a loss ratio $48-27t^2/4+O(t^4)$ near zero. [`FT.Curve.sharp`](research/tangent/proof/TSharp.lean) makes the scalar comparison with the fixed reference. The identification of this distance with the orbit distance $d$ uses the analytic nearest-point argument in the guide. The weaker local estimates still have the separate [coefficient hypothesis](research/tangent/proof/TRawStar.lean).

## Convention tests · 25 December 2026

At the [starting revision](https://github.com/Chris4081/MAAT-SO10-Lean/tree/54ba64d6e0bbdbaf60c7fa727c8d84501ba93c88), the monitor for the cubic Hessian checked magnitudes, support, trace and square. Reversing both entries in one unprobed complementary pair can preserve all those checks. The Cayley reader also assigned signs by branch order. Changing a literal return value could escape that reader. Neither weakness implies a false coefficient in the proof.

The [new comparison](verification/CONVENTIONS.md) checks the signed action entry by entry, and Lean proves the coefficient rule for all masks. A second test rejects an overly strong reading of the fourth-derivative result. The full tensors differ for every stabilizer above the threshold, yet a unit direction exists along which the difference vanishes identically. The main theorem and the archived PDF are unchanged.

## Matrix component · 23 December 2026

The [input observations, corrections and limitations](papers/projection/AUDIT.de.md) and [English theorem map](papers/projection/CROSSWALK.md) belong to a separate review. Try the following attempted reductions.

* With pairing rank equal to the number of rows the polynomial reduces to a determinant. Above that rank even testing for zero on all inputs requires more linear coordinates than one square matrix. See [the dimension proof](ProjectionCompatibility/Obstruction.lean). The norm-constrained question requires the separate argument on p. 13. Two real rows are exceptional.
* Equal left Gram matrix and value do not imply equal gradient norms. Page 9 supplies a pair of exact counterexamples to a universal speed law and to uniqueness of the maximizing spectrum. Test them with [rectangular.py](verification/projection/rectangular.py) and [controls.py](verification/projection/controls.py).
* Moving the frame inside a weighted sum or averaging the value term separately loses information. Check pp. 4–6 against the actual row estimates. The scalar bound is known. See the [literature table](papers/projection/LITERATURE.md).

## Earlier SO(10) audit

**Target.** The [frozen observations](verification/FROZEN.md) precede the additional checks on this branch. The baseline is the public tree `22cbc3ac8c60a33e54cf5ab44c8e46e919054bba`. This is a reproducibility and specification audit by an AI assistant involved in the project. It is not independent peer review.

**Verdict.** No counterexample to the two least-degree claims or to the eventual exact ground set was found. There is a genuine precision issue on page 6, a difference in the strength of the local interface on page 3 and several ways to overstate the extensions. The manuscript, original Lean sources and archived output were left intact. See the [page map](PAPER_LEAN_CROSSWALK.md) for what the formal result entails.

## Finding 1 • A rounded strict inequality on page 6

The numerical paragraph reports K > 0.0217352 at the normalized Cayley point. If taken literally as a sufficient test for lifting **that point**, this is too low. At v = 1 with the exact decimals on page 9, the energy there is

$$
3a-12b/\sqrt{14}+(72/7)K .
$$

The zero occurs at K_point = (7/72)(12b/√14 − 3a) ≈ 0.02173521067031733. Thus **0.02173521** passes the displayed decimal inequality while the energy is still negative. If read only as a necessary condition, the printed inequality is true but weaker. The safe wording is to use the exact expression, mark the decimal approximate and say explicitly that the test concerns one point.

There is a second, larger distinction. At K = 0.022 the normalized energy is positive, yet at X = −0.258 Φ it is approximately −0.01188658542. The ray test uses N = 14t², P = 588t⁴, C = −168t³ at X = −tΦ. [BenchmarkReview.lean](verification/BenchmarkReview.lean) checks both strict signs, the decimal failure and K = 1400 as a corollary of the later benchmark theorem. None of these tests identifies the global optimum. The independent [rational check](verification/controls.py) gives B²/(4m) ≈ 1385.88608307 for the explicit page 6 formula. Its general derivation is not part of the central Lean proof.

## Finding 2 • Strict transverse local minimality

[LocalOrbit](MAATSO10/Compact.lean) asserts eventual nonnegativity near every orbit point. As a predicate alone it would also hold for a flat zero potential. The printed strict claim needs more. The lower bound in [Positive](MAATSO10/Positive.lean) is strong enough. A separate [Lean proof](verification/Check.lean) tests strictness by a different argument.

Take c = (a + 3|b|/8)/2. The strict upper ratio implies 3|b|/8 < c < a. The lower ratio remains valid at c. Apply local nonnegativity with parameters (v,c,b,λ/2). The difference from the original potential is

$$
V_{a,\lambda}-V_{c,\lambda/2}
= (\lambda/2)(N-v^2)^2+(a-c)P .
$$

This is strictly positive off the orbit by P ≥ D ≥ 0 and the zero-defect criterion. Hence near each orbit point x every y outside the orbit satisfies V(x) < V(y). This proves the missing explicit conclusion without a spectral classification. It does not assert an isolated minimum in all directions.

## Finding 3 • The compactness objection does not apply to this PDF

The [supplement](sources/Krieg_SO10_Supplement_v1.1_2026.zip) contains the manuscript source. Line 308 of main.tex takes the **closure** of the negative set on page 5. Page 11 invokes the same L. An overbar is easily lost in plain text. The local neighborhoods exclude the orbit from L. Continuity gives V ≤ 0 there. If C vanished at such a point, the positive base off the orbit would contradict that sign. For the D² comparison every simple form has C = P = 0, hence strictly positive radial energy unless it belongs to the orbit. Coercivity supplies boundedness. No correction to this version is justified by that objection.

## Attempts to break the specification

| Proposed failure | Test and result |
|---|---|
| Vacuous premises or a hidden sign choice | v = a = b = λ = 1 is certified by `admissible_example`. Replacing b by −1 preserves both ratios and reverses the chosen Cayley sign. The witness energy is unchanged. |
| Replace strict inequalities by closed ones | At the lower endpoint the displayed normalized witness has zero energy. At the upper endpoint one normal eigenvalue 16a − 6\|b\| vanishes in units of v². These tests break the respective proof steps. They do not settle the endpoint theorems. With b = 0 even V itself is a globally minimizing quartic by the base bound. |
| Invariance tests too few fields | A determinant-one shear meets `Special` alone but fails orthogonality. [Review.action](verification/Check.lean) proves existence and uniqueness for every proper orthogonal g. `Review.inv_iff` proves equivalence to invariance under the explicit action. Neither the identity alone nor the 14-term witness defines the domain. |
| Replace SO by O throughout | Averaging over a reflection fixing the reference, the probes and the witness permits testing the even part. The lower bound concerns SO competitors. The graded basis theorem concerns O invariants. No equality of the two invariant rings is required. |
| Drop invariance | The degree-two function ½H[x−X₀,x−X₀], H the prescribed positive semidefinite Hessian, minimizes at X₀ with the same Hessian. It differs at −X₀ because radial curvature is positive. Both orientations are on the orbit. This is a counterexample to dropping invariance. |
| Replace global minimality by local minimality | The original quartic then qualifies in both classes and fails at the Cayley witness. Replacing the jet with a plane test likewise misses the fourth directional signal. |
| Substitute a common finite K for all parameter choices | Keep v = 1 and multiply a,b,λ by the same positive factor. The negative witness energy scales linearly while the K term stays fixed. Any proposed common finite K eventually fails. |
| Hidden loss of mixed derivatives | Coordinatewise pure derivatives can miss a term h z². At (0,0) every axial restriction of this monomial is zero but ∂h∂z² = 2. Equality as multilinear maps blocks this shortcut. The orbit result includes j = 0,1,2,3. |
| Interpret reduced derivatives as full two-field data | [heavy_response](MAATSO10/HeavyJets.lean) gives (κ−r)v⁴t²/2 along Y = tX on the light orbit. The heavy Hessian can already change at order two. |
| Universal exterior bound W ≤ D/2 | The unnormalized sum of ten equally weighted determinants on five pairs has D = 240 and W = 180. It attains 3/4 and refutes the stronger guess. The original paper only needs W ≤ D. |
| Infer pairing by averaging eigenvalues | For normalized occupations tr T = 4, averaging disjoint pairs loses ∑(t₂ᵢ₋₁−t₂ᵢ)²/32 in p₁. Even exact paired degeneracy alone supplies no common determinant representation. |

## Independent coordinate control

[controls.py](verification/controls.py) constructs signed tensors directly from increasing wedge indices with integer arithmetic. It compares 45 and 100 coordinates per pair space, computes exterior products without the shuffle code and reconstructs Φ from the two-form and volume expansion. It uses zero, simple, Cayley, five-pair and five seeded dense inputs with orientation-preserving sign changes. These examples test conventions only.

For the local table it differentiates the trace polynomials at the first unit blade. For directions A,B in matrix coordinates, writing E = Q(e), the cubic bilinear term is 6 tr(EAB), and the fourth trace contributes 8 tr(E²AB) + 4 tr(EAEB). The code uses the first variation of T for D. It compares all 44,100 entries of each Hessian for D, P and C at the unit reference blade against sector formulas, including the signed Hodge action. These are independently constructed invariant Hessians. No potential Hessian arrays were exported from Lean. On the 90-dimensional k = 2 sector the cubic Hessian has trace zero, square 36I and no coupling to its complement. Hence 45 eigenvalues of each sign. The other dimensions are 15,80,24,1. The Hessian of ‖∇C/6‖² there is the square of the cubic Hessian divided by 18. The four normalized rows give determinant −2304. These finite checks supplement the proof and do not certify irreducibility.

## Limits

The reading covers the central theorem, its supporting claims and the interfaces of the extensions. It does not rederive every loop integral, prove the analytical complex-state classification, establish literature priority or validate any physical model. A correct theorem can still encode a different convention. The review contract shares the original coordinate definitions, so the separate basis calculation and human inspection remain useful. See [open problems](OPEN_PROBLEMS.md).
