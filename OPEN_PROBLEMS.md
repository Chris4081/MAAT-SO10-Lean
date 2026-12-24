# Open problems and next verification targets

## Current transfer priorities · 24 December 2026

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
5. **Application.** Any use in a four-fermion problem must realize the measurements with the same pairing and normalization. The unrestricted maximum at the prescribed purity and the target 972 p₂ < 91 remain open.

## Earlier SO(10) and fermion questions

These priorities rank the risk of drawing a stronger conclusion than the checked type allows. Each item gives a proposed completion test. A conditional implication may already be a valid theorem.

## Highest priority • statements about entire spaces

1. **Ten-orbital addendum.** Starting from an arbitrary normalized four-form at p₁ = 7/54, derive ordering, trace, squared trace and all six premises of [DoubleStep.scalar_cap](papers/addendum/verification/Bound9256.lean) for *the same* W and occupations. First implement the high and low deletion bounds, then the repeated tail projections, then the two leading-sector estimates. Allow the natural basis to change after scaling. A closed Lean result should expose only the field, normalization and p₁. Prove real and complex versions separately. The scalar implication already checks the 53-product calculation. For the [22 December refinement](research/purity/README.md), prove the shared residual and simultaneous top-three witnesses of [FreshCap.scalar_cap](research/purity/lean/FreshGlobal.lean), then derive [PositiveCap.Joint](research/purity/lean/Support91.lean) including W − v² ≤ 31/27. Resolve whether [candidate 7](research/purity/notes/polar.md) admits compatible orientations before treating its scalar score as attainable.
2. **Complex exterior algebra.** Connect the Hermitian contraction kernels, antisymmetric pair normalization, particle–hole duality and unitary changes of basis. Show the real coordinate specialization agrees with [Fermion](MAATSO10/Fermion.lean). A real transpose in place of an adjoint can pass all real tests. Include explicit non-real phases and zero amplitudes. Reprove the complex affine inequality and equality characterization on that model.
3. **K = 3/100 for the original benchmark.** [Shape03](MAATSO10/FixedShape.lean) asks for 31329 N³C² ≤ (100NP + 30C²)² on every real field. A universal proof would suffice. A violation refutes this route only. A negative energy at K = 0.03 or an off-orbit zero would refute the exact-ground claim itself. Test actual coordinates, not arbitrary scalar tuples.
4. **Cayley optimality for the two-field benchmark.** [Moment.conditional_threshold](MAATSO10/CubicMoment.lean) requires both the spinor data and a quartic estimate. Construct the 16-dimensional representation and traces, the weighted rank-seven constraint and the largest-eigenvalue ordering from N = 14. Separately prove 7|C| − C²/48 ≤ P on the full sphere or exhibit a violation. The spectral data alone would not give this inequality. The direct refutation test is a field with negative reduced energy at κ_C. See [CayleyLine](MAATSO10/CayleyLine.lean) and [CayleySphere](MAATSO10/CayleySphere.lean).
5. **Unrestricted optimum at p₁ = 7/54.** The five-pair witness supplies a lower bound. Seek an explicit field above 89/972 or a global upper bound of that value. A reduction only needs one maximizing state in some unitary image of the family. Claiming every maximizer is paired requires a stronger theorem. Neither pairing occupations by averaging, a local Hessian, spectral quartets nor phase rigidity within the family proves either reduction.

## Next • transfer and sharpness questions

* Lift [to_canonical](Fermion/Proof28/Orbit.lean) and [ten_quartets](Fermion/Proof28/FullSpectrum.lean) through the exterior-power action of U(10). The latter already holds for the stated matrix similarities. Establish the compatibility of the matrix representation with orbital rotations. Keep the extra defect inequality in [real_clusters](Fermion/Proof28/Clusters.lean) visible.
* For the separate eight- and nine-orbital curves, prove the particle–hole conversion and equality cases rather than only testing the witnesses. The lower-dimensional optimum 84/972 at this p₁ cannot be used as an upper bound in dimension ten.
* For the crossing, transfer the amplitude constraints to the moving spectral projector, control degeneracies and prove the orbit kernel. The [uniform interval check](Fermion/Window/README.md) relies on a particular Hessian formula. Independent sign tests sharing that formula do not validate the formula itself.
* Formalize the explicit page 6 m estimate at general parameters if a constructive K is needed. The numerical instance already has a stronger formal proof. The degree theorem does not settle the optimal threshold, the parameter endpoints, or minimal degree given only an unordered mass spectrum.
* Lower priority for Theorem 1 are representation-theoretic multiplicities, complete scattering and loop calculations and the separate degree-eight and degree-twelve comparisons. Physical applications require additional assumptions about dynamics and matching.

## Certificate work plan

| Priority | Candidate | What remains to be checked |
|---|---|---|
| 1 | [28 squares](Fermion/FreeL/Sharp.lean), phase loss and [53 products](papers/addendum/verification/Products.lean) | The actual constrained inequalities are in Lean. Keep independent generator comparisons. If a standalone formal audit of the printed coefficients is wanted, parse the rational data into a reflected polynomial identity and compare normal forms. No optimizer is needed. |
| 2 | [Coordinate table](verification/controls.py) and [Cayley expansion](tools/cayley_coordinates.py) | Finite sums, signs and integer matrix products can use exact tables plus checked evaluation. Prove their relation to the actual derivative maps first. The four probes already have that link. |
| 3 | [Projection ranks](tools/check_channel_ranks.py) and Cayley tangent data | Use trace identities for the projectors or exact factorizations with certified ranks. The labels of the three channels do not supply dimension proofs. |
| 4 | [Crossing interval matrices](Fermion/Window/window_inertia.py) | Export rational boxes and integer congruences, prove containment and strict pivot or diagonal bounds, then verify the block decomposition and tangent quotient. A rounded eigenvalue file is insufficient. |
| 5 | Full-field certificate | No all-state sum of squares establishing 89/972 is present. A valid certificate must use the true normalization, purity constraints and complex conjugation. Purely numerical feasibility has no proof status. |

See the [certificate inventory](VERIFICATION_STATUS.md#certificate-inventory) before adding work. Independent review can proceed on the original degree theorem without resolving these questions.
