# Can four fermions exceed the five-pair maximum?

Fix a normalized pure state of four fermions in ten orbitals. Let $p_j=\mathrm{tr}(\gamma_j^2)$, with each reduced density matrix scaled to trace one. Throughout this guide $p_1=7/54$ and $q=972p_2$. The full problem allows all 210 complex amplitudes in an orthonormal exterior basis.

**Lean proves that the unrestricted maximum exists and satisfies**

$$
89\le \max q < 90.69808.
$$

Start with [`Seven.tensorMaximumTight`](Seven/GlobalBound.lean) for this result. The full tangent test below gives further necessary conditions on a maximizer. The stronger local estimates depend on one explicit finite comparison. The questions $\max q<90$ and $\max q=89$ remain open.

## 1. Follow the unrestricted bound

Group the ten orbitals into five pairs. The ten ways of choosing two whole pairs define ten basis vectors. Assign one amplitude $3/\sqrt{18}$ and the other nine $1/\sqrt{18}$. This reference state $x_*$ attains $q=89$, the [exact maximum in the paired family](../../Fermion/FreeL/Complex.lean). It gives the lower endpoint in the full problem.

For the upper endpoint, the exterior square gives a convenient scalar $W=\|x\wedge x\|^2$. The exact identity on this level is $q=58+27W$. The successive strict bounds have different proofs.

| Upper endpoint for $q$ | Lean entry point | Key step |
|---|---|---|
| 91.5475 | [`PairLift.maximum915475`](../transfers/Joint/Maximum.lean) | Earlier transfer from scalar estimates to complex states |
| 91 | [`Attack91.unrestricted91`](Attack91/Global.lean) | Joint occupation and projection constraints exclude $W\ge11/9$ |
| 90.7 | [`Attack90.unrestricted907`](Attack90/Strict.lean) | Split at a top-four occupation sum of 2.597 to exclude $W\ge109/90$ |
| 90.69808 | [`Seven.unrestrictedTight`](Seven/GlobalBound.lean) | Refined constraints exclude $W\ge1.21104$ |

For the last step, label the natural occupations in descending order $t_1,\ldots,t_{10}$, with sum four. Write $L_4=t_1+\cdots+t_4$. If $W\ge1.21104$, [`Seven.jointGlobal`](Seven/GlobalBound.lean) forces $L_4\ge2.5745$. In the range $L_4\le2.59710$ it also forces

$$
L_4+0.44(t_1+t_2)\ge3.1835.
$$

[`Seven.naturalTight`](Seven/GlobalBound.lean) uses one projection estimate above this range and another within it. Both contradict the assumed $W$. Every state admits a natural orbital basis, including states with repeated occupations.

## 2. Which states could improve the lower endpoint?

Two restrictions help focus the search.

* **Spectrum.** At $L_4=8/3$ the maximum is exactly 89 by [`Dual89.global_result`](Dual89/Summary.lean). The reference spectrum has four entries $2/3$ and six entries $2/9$. [`Orbit89.orbit_iff`](Orbit89/Classification.lean) identifies the states attaining 89 at that spectrum as exactly the unitary orbit of $x_*$.
* **Support in every basis.** If $q>89$, every orbital basis must contain two occupied four-element sets $A,B$ with exactly one common orbital. [`Audit.tensor_bounds`](proof/LinearAudit.lean) even gives a choice with $|x_A|^2 |x_B|^2>(q-89)/15000000000$. Conversely, [`Single.tensor_rigid`](proof/SingleMain.lean) shows that if $q\ge89$ and a basis avoids all such intersections, then $q=89$ and the state has a paired representation in that basis. Finding a single intersection in a particular basis cannot exclude a maximizer.

## 3. Test all second-order directions together

Write $N=\|x\|^2$ and let $S$ be the sum of squared natural occupations, extended homogeneously away from unit norm. Put $f=S-(56/27)N^2$ and $E=9(W+S)-29N^2$. On the specified level, $3E=q-89$. At a stationary point $x$ with multiplier $k$, use the sign convention

$$
L(y)=E(y)-E(x)N(y)^2-kf(y),\qquad K=-D^2L(x)/2.
$$

The 210 complex coordinates give 420 real directions. For $q>58$, the two independent constraints leave a tangent space of dimension 418. [`FT.tensor_test`](proof/TTest.lean) proves that a global maximizer admits **one multiplier valid in every orbital basis**. All unitary orbit velocities, including diagonal phases, lie in the kernel of $K$. Removing their span of dimension $r$ leaves a matrix of size $418-r$.

[`FT.one_test`](proof/TTest.lean) proves equivalence between positive semidefiniteness of this matrix and the full second-order sign condition. [`FT.bordered`](proof/TBorder.lean) gives an equivalent negative-index test at regular stationary points. The bordered form augments $K$ by one real variable coupled to the level derivative. Its negative index must equal one, expressed in Lean by the existence of a negative line and the absence of a negative definite plane. Both formulations give necessary conditions. Passing either test leaves higher-order variations and the global comparison open.

A useful check is the stationary example near $q=83.912622$. [`FT.rejectD`](proof/TDecision.lean) rejects it under explicit parameter and stationarity hypotheses. The [external checks](checks/) certify those data and count three negative tangent directions, 84 zero directions and 331 positive directions by rational intervals.

## 4. Audit the local claim separately

Let $d$ be the minimum Euclidean distance from $x$ to the unitary orbit of $x_*$. Phase is included in the minimization. [`FT.tensor_near`](proof/TConclusion.lean) proves **assuming [`FT.Entries`](proof/TBridge.lean)**

$$
d\le1/10\ \Longrightarrow\ q+24d^2\le89,\qquad
d\le1/200\ \Longrightarrow\ q+47d^2\le89.
$$

The occupation spectrum may vary. Equality in the first estimate occurs exactly on the reference orbit.

The [quadratic tables](proof/TLedger.lean) cover both real and imaginary coordinates. Lean verifies the 265 weighted squares across 122 blocks. The remaining step identifies these tables with the corrected Hessian of the actual field. [`FT.coefficients_iff`](proof/TRawStar.lean) converts this into 22,155 comparisons per channel, including diagonal pairs. Conjugation handles the mixed terms. Two external exact calculations support the identification. A Lean proof of `FT.Coefficients` is still needed. Reviewers can compare [the direct quartic evaluations](checks/entries.py) with [the matrix construction](checks/exact.py). One common source of error is to identify tangent vectors with finite displacements. A unit chord direction $v$ from the nearest reference point has real inner product $-d/2$ with that point. [The chord estimate](proof/TChord.lean) retains this radial correction.

**Why stop short of 48?** The external calculation gives $r=69$ at $x_*$ and minimum reduced curvature 16, suggesting a limiting factor $3\cdot16$. To test it, replace the unnormalized leading amplitude 3 by [`FT.Curve.largeRoot`](proof/TSharp.lean) at $u=t^2$, add amplitude $t$ on the zero-based sets $0246$ and $1357$, then normalize. [`FT.Curve.sharp`](proof/TSharp.lean) proves the scalar comparison with the fixed reference. The [external calculation](checks/curve.py), together with the nearest-point argument below, gives

$$
(89-q)/d^2=48-27u/4+O(u^2).
$$

The orbit step is analytic. The displacement is real and orthogonal to the orbit velocities. A single real orbital replacement generates two singly occupied pairs, whereas the displacement has zero or four. Imaginary velocities are orthogonal automatically. In a sufficiently small normal neighborhood of this compact smooth orbit, the reference is therefore the nearest point. Thus 48 fails arbitrarily close to the orbit even though the curve itself stays below 89.

## 5. What would finish the problem?

[`FT.target_iff`](proof/TDecision.lean) reduces global optimality to excluding every `FT.Candidate`. Its local restriction is explicitly an implication with premise `FT.Entries`. Proving that premise would complete the local argument. A global proof would still have to exclude better states farther from the orbit.
