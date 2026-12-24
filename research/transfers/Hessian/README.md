# Stationary branches and second variation

This note refers to [Paper III](../../../papers/03_Local_Crossing.tex), especially sections 2–7. The results here concern two different aspects of the claim about local maxima.

## A local crossing proved from the original Lean certificate

[BranchTransfer.physical_crossing](PairMatrices.lean) gives an open interval containing an occupation $l$ with

$$
2.56204556485920824162892578 < l < 2.56204556485920824162892580.
$$

On this interval, two real analytic stationary solutions in the five-pair chart satisfy the norm and purity constraints. The minus branch has the larger two-particle purity to the left of $l$, and the plus branch to the right. Equality occurs exactly at $l$. The derivative of the plus-minus difference lies strictly between $0.006820618$ and $0.006820642$ throughout. This is a local existence theorem. Its interval has **no certified positive lower bound on its width**. The chart keeps every parameter in the displayed bracket, whose entire width is $2\cdot10^{-26}$.

1. [Inverse](Inverse.lean) reuses the 19 rational row bounds from [SymCheck.Crossing](../../../Fermion/SymCheck/Crossing.lean). At the fixed point, the step derivative has norm at most one half, so the residual has invertible derivative. The analytic inverse function theorem applies.
2. [Lift](Lift.lean) adapts the substitutions of [PairModel](../../../Fermion/SymCheck/PairModel.lean) and [Lift](../../../Fermion/SymCheck/Lift.lean). It allows the last residual to vary while the first eighteen equations remain exact. [Path](Path.lean) checks the strict inequalities throughout the original certificate cube, using the coordinate estimates from [LocalData](../../../Fermion/SymCheck/LocalData.lean). The path parameter is $10^{144}(W_- - W_+)/4$.
3. [Branches](Branches.lean) differentiates the ten pair coordinates. At stationarity the value derivative along any constrained path is $cL'/18$. If $L'$ vanished at the crossing along the new path, the prescribed parameter would have derivative zero. [Occupation](Occupation.lean) uses this contradiction and a second analytic inverse to take $L$ itself as parameter.
4. [Crossing](Crossing.lean) proves the stated order reversal. [PairMatrices](PairMatrices.lean) uses a one-orbital deletion matrix and the existing [signed two-orbital contraction](../../../Fermion/Proof28/Coordinates.lean). Both marginals have trace one and the first has purity $7/54$. Maximizing over diagonal weights between zero and one with sum four gives the claimed occupation, attained by the first four orbitals. One minus occupation exceeds $0.7$ while all plus occupations are below $0.65$.

The less local [BranchTransfer.anchored](Branches.lean) and [secant](Branches.lean) cover the paper's stated interval of radius $10^{-8}$ **conditional on** continuation with the indicated multiplier bounds. The [external window checks](../../../Fermion/Window/README.md) remain separate. The local proof above does not use either those checks or that assumption.

## The Hessian in 210 complex coordinates

[FieldHessian.intrinsic_second](Intrinsic.lean) gives the second derivative of the homogeneous Lagrangian along the real line $x+r y$ in the 210-entry complex model. The occupation term is the actual sum of the $k$ largest eigenvalues of $T=4\gamma_1$, counted with multiplicity. [Principal](Principal.lean) writes the sum as the supremum of subset sums and proves that a spectral cutoff attains it.

The center must be in a diagonal frame with a strict gap between the chosen and remaining indices. Internal degeneracies are permitted. Take $k=4$ to read the application to Paper III. The following steps eliminate the auxiliary path hypothesis in [secondVariation](Variation.lean).

1. [Selection](Selection.lean) uses an analytic inverse to block-diagonalize the perturbed family. Its derivative is invertible because it only divides by differences across the gap.
2. [Construct](Construct.lean) transports the initial projector by the local change of basis and proves differentiability, idempotence and commutation.
3. [Separate](Separate.lean) bounds the row sums of the perturbation on both blocks. [Principal](Principal.lean) transports the cutoff to the original matrix. [Intrinsic](Intrinsic.lean) proves that the projector trace equals the sum of the top eigenvalues throughout a neighborhood.

[MovingTrace.second](Projector.lean) derives the correction $2\sum_{i\in u,j\notin u}|Z_{ij}|^2/(t_i-t_j)$ by differentiating idempotence and commutation. The proof needs only the first derivative of the projector. The other terms use the same ordered partial trace and exterior square as [Paper16](../../../FermionGeometry/Paper16.lean). The mixed tensor in the code equals twice the polarized exterior product before division by $\sqrt{70}$.

## Limits

Local stationarity in pair coordinates and an exact Hessian formula do not certify local maximality. Work remains to identify the pair-coordinate matrices with the embedded ordered-tensor marginals, lift stationarity through the sign sectors, certify the interval block entries and inertia, identify the orbital kernel, and justify the transverse slice. The claims about maxima modulo orbital rotations, the full continuation radius and the absence of higher branches do not follow from these modules.

The directional derivative theorem does not assert joint Fréchet differentiability of order two. It also leaves the distinct two-constraint count of 349 negative and 69 zero directions at the paired witness in Paper I outside this proof.

The two import roots are `Hessian.PairMatrices` and `Hessian.Intrinsic`. Their dependencies use the existing `FermionPurity` and `FermionGeometry` targets. All modules were checked with Lean 4.24.0 and warnings treated as errors.
