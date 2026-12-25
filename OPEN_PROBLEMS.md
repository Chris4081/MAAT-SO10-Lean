# Open problems and next verification targets

## Ten orbitals · 25 December 2026

**The threshold 91 is settled.** At $p_1=7/54$, write $q=972p_2$ for a normalized pure four-fermion state. [`Seven.tensorMaximumTight`](research/tangent/Seven/GlobalBound.lean) gives $89\le\max q<90.69808$ over all 210 complex amplitudes. This answers the earlier questions about reaching 91 below. See the [proof guide](research/tangent/GUIDE.md) for the successive improvements.

1. Can any state reach $q\ge90$? Equivalently, can the exterior square have squared norm $W\ge32/27$ on this level?
2. Can any state exceed 89? [`FT.target_iff`](research/tangent/proof/TDecision.lean) reduces the question to the existence of a candidate satisfying the joint necessary conditions. The paired construction attains 89.
3. Prove [`FT.Coefficients`](research/tangent/proof/TRawStar.lean) from the actual field definitions. This would discharge `FT.Entries` in the [local theorem](research/tangent/proof/TConclusion.lean). A global argument would still have to treat states farther than $1/10$ from the reference orbit.

## Earlier transfer priorities · 24 December 2026

The [transfer supplement](research/transfers/README.md) supersedes the earlier checklists below for the complex affine classification, the addendum bound, particle–hole maxima through dimension nine, the moving projector and the closed unit-pair mass test.

1. The [global proof](research/transfers/Joint/README.md) gives $89\le972\max p_2<91.5475$. Can a normalized state at $p_1=7/54$ reach $972p_2\ge91$ or exceed 89? At the first threshold the spectral argument would have to work at $W=11/9$ instead of $497/400$. Deriving the earlier `PositiveCap.Joint` from the same state is a separate open problem. [A scalar counterexample](research/transfers/Joint/Separation.lean) rules out deducing its `Common` condition from the new `Common` condition alone.
2. For the [crossing](research/transfers/Hessian/README.md), extend the [real pair transfer with an occupation gap](research/transfers/Joint/Realizes.lean) to the full crossing analysis, certify the interval blocks and inertia, identify the orbital kernel and justify the constrained local maxima. The paper's wider continuation window remains separate.
3. For the [matrix result](research/transfers/Mass/README.md), separate general unequal weights and partially fixed pairs from the proved unit-strength free case. A claim about fermionic realizability still needs a common state.

## Four-fermion geometry · 24 December 2026

At $p_1=7/54$, reaching $972p_2\ge91$ requires $W\ge11/9$. By [Cut16.outside](FermionGeometry/Cut16.lean), every basis meeting the five mass limits would then have $K>c$. Can all such states be excluded using the [joint constraints](FermionGeometry/Cases16.lean), including those with no suitable mass split? The [three-term obstruction](verification/geometry/RUN.md) rules out a blanket coverage argument for all states at this $p_1$. Its score is only 58.

The new library proves the unitary invariance of the purities and a geometric transfer for this specific test. The earlier global scalar certificates and the full orbital action on the five-pair spectral representation still require separate arguments.

## Matrix questions · 23 December 2026

1. **Equality.** Classify all simultaneous saturators of the row and transverse inequalities. Any answer must account for both maximizing spectra on [page 9](output/pdf/05_Pfaffian_Profiles.pdf#page=9).
2. **Stability.** Quantify near-equality with explicit dependence on the gap between the last selected and the next strength. Include ties or state a positive gap hypothesis.
3. **Scope.** Characterize forms obeying the joint estimate on every orthonormal frame. Comass one is insufficient. Search for prior work giving the same envelope by a different argument.
4. **Formal work.** Prove the norm-supplied observation theorem of [Appendix C](papers/projection/sphere.tex) and the chord comparison in Lean. Keep the two-real-row exception explicit. Complete the canonical-to-general transfer needed for a closed mass criterion.
5. **Application.** Any use in a four-fermion problem must realize the measurements with the same pairing and normalization. On 23 December both the unrestricted maximum at the prescribed purity and the target $972p_2<91$ were open. The [25 December result](research/tangent/Seven/GlobalBound.lean) settles the latter.

## Earlier SO(10) and fermion questions

These priorities rank the risk of drawing a stronger conclusion than the checked type allows. Each item gives a proposed completion test. A conditional implication may already be a valid theorem.

## Highest priority • statements about entire spaces

1. **Earlier scalar route.** The [field proof](research/transfers/Global/Bound.lean) and the [stronger theorem](research/transfers/Joint/Maximum.lean) settle the numerical upper bounds. It remains a separate question whether the same state supplies every hypothesis of [PositiveCap.Joint](research/purity/lean/Support91.lean). [Separation](research/transfers/Joint/Separation.lean) rules out deducing the older common condition from the newer one alone.
2. **Sharpness at intermediate purities.** The [complex classification](research/transfers/Affine/Classification.lean) already resolves affine equality. Determine the pointwise upper curve in ten orbitals between the two equality purities. A best affine majorant need not give the true maximum at any interior point.
3. **K = 3/100 for the original benchmark.** [Shape03](MAATSO10/FixedShape.lean) asks for 31329 N³C² ≤ (100NP + 30C²)² on every real field. A universal proof would suffice. A violation refutes this route only. A negative energy at K = 0.03 or an off-orbit zero would refute the exact-ground claim itself. Test actual coordinates, not arbitrary scalar tuples.
4. **Cayley optimality for the two-field benchmark.** [Moment.conditional_threshold](MAATSO10/CubicMoment.lean) requires both the spinor data and a quartic estimate. Construct the 16-dimensional representation and traces, the weighted rank-seven constraint and the largest-eigenvalue ordering from N = 14. Separately prove 7|C| − C²/48 ≤ P on the full sphere or exhibit a violation. The spectral data alone would not give this inequality. The direct refutation test is a field with negative reduced energy at κ_C. See [CayleyLine](MAATSO10/CayleyLine.lean) and [CayleySphere](MAATSO10/CayleySphere.lean).
5. **Unrestricted optimum at p₁ = 7/54.** The five-pair witness supplies a lower bound. Seek an explicit field above 89/972 or a global upper bound of that value. A reduction only needs one maximizing state in some unitary image of the family. Claiming every maximizer is paired requires a stronger theorem. Neither pairing occupations by averaging, a local Hessian, spectral quartets nor phase rigidity within the family proves either reduction.

## Next • transfer and sharpness questions

* Lift [to_canonical](Fermion/Proof28/Orbit.lean) and [ten_quartets](Fermion/Proof28/FullSpectrum.lean) through the exterior-power action of U(10). The latter already holds for the stated matrix similarities. Establish the compatibility of the matrix representation with orbital rotations. Keep the extra defect inequality in [real_clusters](Fermion/Proof28/Clusters.lean) visible.
* [ParticleHole.maximum](research/transfers/Holes/Maximum.lean) settles the feasible domain and value through nine orbitals. Classifying all attaining states is a separate problem. At $p_1=7/54$, the value $84/972$ for four particles and eight or nine orbitals cannot bound the maximum in dimension ten from above.
* For the crossing, extend the [moving projector result](research/transfers/Hessian/Intrinsic.lean) beyond its strict gap hypothesis where possible and prove the orbit kernel and constrained inertia. The [uniform interval check](Fermion/Window/README.md) still requires a formal connection to the full second variation.
* Formalize the explicit page 6 m estimate at general parameters if a constructive K is needed. The numerical instance already has a stronger formal proof. The degree theorem does not settle the optimal threshold, the parameter endpoints, or minimal degree given only an unordered mass spectrum.
* Lower priority for Theorem 1 are representation-theoretic multiplicities, complete scattering and loop calculations and the separate degree-eight and degree-twelve comparisons. Physical applications require additional assumptions about dynamics and matching.

## Certificate work plan

| Priority | Candidate | What remains to be checked |
|---|---|---|
| 1 | [28 squares](Fermion/FreeL/Sharp.lean), phase loss and [53 products](papers/addendum/verification/Products.lean) | The actual constrained inequalities are in Lean. Keep independent generator comparisons. If a standalone formal audit of the printed coefficients is wanted, parse the rational data into a reflected polynomial identity and compare normal forms. No optimizer is needed. |
| 2 | [Coordinate table](verification/controls.py) and [Cayley expansion](verification/Conventions.lean) | The signed mask formula and fourth-derivative comparison are in Lean. Connect the full external tables for the signed cubic Hessian and seven Cayley blocks to the corresponding matrix entries in Lean. The four probes already have a derivative proof. |
| 3 | [Projection ranks](tools/check_channel_ranks.py) and Cayley tangent data | Use trace identities for the projectors or exact factorizations with certified ranks. The labels of the three channels do not supply dimension proofs. |
| 4 | [Crossing interval matrices](Fermion/Window/window_inertia.py) | Export rational boxes and integer congruences, prove containment and strict pivot or diagonal bounds, then verify the block decomposition and tangent quotient. A rounded eigenvalue file is insufficient. |
| 5 | Full-field certificate | No all-state sum of squares establishing 89/972 is present. A valid certificate must use the true normalization, purity constraints and complex conjugation. Purely numerical feasibility has no proof status. |

See the [certificate inventory](VERIFICATION_STATUS.md#certificate-inventory) before adding work. Independent review can proceed on the original degree theorem without resolving these questions.
