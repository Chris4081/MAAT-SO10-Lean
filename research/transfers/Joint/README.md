# Two global bounds at fixed one-particle purity

**25 December update.** For $p_1=7/54$ the [unrestricted bound](../../tangent/README.md) is now $89\le 972\max p_2<90.69808$. This page documents the earlier argument.

[Guide](../README.md) · [Deutsch](../README.de.md) · [Exact theorem types](../verification.txt)

For a normalized **pure state of four fermions in ten orbitals**, fix $p_1=7/54$. Let $m_*$ be the largest two-particle purity among all such complex states. The [maximum theorem](Maximum.lean) gives

$$
89 \le 972m_* < 91.5475 .
$$

The upper endpoint is excluded. It is not claimed to be sharp. The witness at 89 belongs to the paired family. No assertion that a global maximizer belongs to that family is needed.

## Check the quantifiers first

* [Paper16.Input](../../../FermionGeometry/Paper16.lean) is `Fin 210 → ℂ`. Both upper bounds take just $\sum_i |x_i|^2=1$ and $P_1(x)=7/54$. The real specializations use coefficientwise inclusion.
* The [tensor map](../../../FermionGeometry/Blade16.lean), inverted in [Compress16](../../../FermionGeometry/Compress16.lean), expands each determinant into 24 ordered terms with amplitude divided by $\sqrt{24}$ and the permutation sign. [Purity16.gamma](../../../FermionGeometry/Purity16.lean) contracts the remaining slots with complex conjugation. The ordered two-particle matrix has size 100 with support on the 45-dimensional alternating sector. [Density16](../../../FermionGeometry/Density16.lean) proves the density properties. We use $p_k=\mathrm{tr}(\gamma_k^2)$ with trace-one marginals.
* [CPair.data](../Affine/Bound.lean) selects one natural frame. The descending occupations $t_i$ are eigenvalues of $4\gamma_1$, indexed from zero. Write $L=t_0+t_1+t_2+t_3$ and $W=\Vert X\wedge X\Vert^2$. The frame has $\sum t_i=4$, $\sum t_i^2=56/27$, and $972p_2=58+27W$. Ties are allowed.

## Two contradiction arguments

| Entry point | Assume | Spectral consequence | Geometric contradiction |
|---|---|---|---|
| [CPair.unrestricted91885](First.lean) | $972p_2\ge91.885$ | [Threshold](../Range91/Threshold.lean) gives $W\ge251/200$ and $L\ge2.5921$. | [BFProj.packet](../BFProj/Packet.lean) and [SharedR.finish](../../purity/lean/Finish.lean) give $W<251/200$. |
| [CPair.unrestricted915475](Second.lean) | $972p_2\ge91.5475$ | [Range91.strong](../Range91/Strong.lean) gives $L\ge2.5879$ from $W\ge497/400$. | [BFProj.coupled](../BFProj/Coupled.lean) and [Joint91.close](Supports.lean) already give $W<497/400$ for $L\ge2.584$. |

Each row is a separate proof. In both, the lower bound on $L$ is conditional on a putative counterexample. It is not a universal bound on occupations.

### First route

The [projection proof](../PairAxis/README.md) and [contraction proof](../BFProj/README.md) use the same test four-form and axis in the six outer coordinates. This supplies a common $z\in[0,1/3]$ for $h\le(1-z)b$ and for the bound on the projected $C\wedge C$ term, with

$$
k(z)=\frac{\sqrt z+\sqrt{4-3z}}{2}.
$$

[BFProj.toShared](First.lean) sets the two **auxiliary** strengths equal to $\sqrt{(1-z)/2}$ to realize the cubic upper envelope in [SharedR.Blocks](../../purity/lean/Blocks.lean). This does not impose equal singular values on the original state.

### Second route

The [two-row inequalities](../Range91/README.md) retain a common residual after deleting orbital 9. Two subsequent rescaling estimates give quadratic constraints on occupations 9, 7 and 5. Three rational spectral identities cover the full remaining range of $t_9$. The improved lower bound on $L$ allows a different upper estimate from the older [FreshCap argument](../../purity/lean/FreshGlobal.lean).

In the same four-plus-six decomposition, [FourCut.four](../Global/Four.lean) gives

$$
W=m^2+v^2+y^2,\qquad v^2+2y^2\le(4-L)^2/4,\qquad 12m^2\le(6-L)^2.
$$

Here $m,v,y$ are sector norms, distinct from $m_*$. [BFProj.coupled](../BFProj/README.md) uses one inner basis for the $C\wedge C$ and $C\wedge F$ projections. For the resulting coefficients $q,g$, [Joint91.weighted](Dual.lean) gives two bounds. [Young's inequality](Supports.lean) then yields

| Projected terms | Output norms |
|---|---|
| $q+0.085g^2\le1.211$ | $m+0.18v\le1.869-0.329L$ |
| $q+0.185g^2\le1.33$ | $m+0.33v\le2.15-0.41L$ |

For $L\ge2.584$, one has $0\le v\le0.71$. Up to $0.18$ use the direct estimate on $12m^2$. Between $0.18$ and $0.47$ use the first line. Above $0.47$ use the second. The squared affine majorant plus $v^2/2$ is convex, so it suffices to check both endpoints on each interval. Lean checks the inequalities, including boundary values, with rational arithmetic. The constants were selected by exploratory searches.

A direct arithmetic check sets $L=2.584$ and substitutes the indicated upper bound $M(v)$ for $m$ in $M(v)^2+v^2/2+(4-L)^2/8$. The largest of the six endpoint evaluations is $605441027/488281250=1.239943223296$, at $v=0.18$ with the first line. This is less than $497/400=1.2425$. The difference cannot simply be subtracted from the global bound, since [the spectral implication](../Range91/Strong.lean) assumes $W\ge497/400$.

**A failed shortcut.** The proof does not need $W-v^2\le31/27$ or derive all the hypotheses of [PositiveCap.Joint](../../purity/lean/Support91.lean). [Joint91.separate](Separation.lean) proves that $(q,g)=(1.003,1.22)$ satisfies `BFProj.Common` but violates `PositiveCap.Common`. This is a counterexample to a scalar inference. It is not claimed to be realizable as a state. [BFProj.zero_axis](../BFProj/Axis.lean) gives an actual determinant refuting the replacement of the minimum by the mean $1/3$ in the pointwise contraction estimate.

## Attainment and controls

[Chart](Chart.lean), [Pairs](Pairs.lean), [Spectrum](Spectrum.lean) and [Realizes](Realizes.lean) transfer the real paired witness $(3,1,\ldots,1)/\sqrt{18}$ to the same 210 coordinates. Its leading occupation sum is $8/3$. The spectral gap used here holds for this witness. It is absent from both universal bounds. [PairLift.maximum915475](Maximum.lean) uses continuity, compactness and this explicit nonempty example to prove an `IsGreatest` statement. A pointwise strict bound by itself would only imply a weak bound on a supremum.

Run `python3 -B research/transfers/Joint/check_traces.py` to test ordered tensors independently with integer pairs and rational arithmetic. The controls include the Slater endpoint, 64 phase choices at the prescribed first purity, and five dense states for the normalization identity. A four-term test has ordered occupations $(8,6,4,4,3,3,3,2,2,1)/9$, $p_1=7/54$ and $972p_2=190/3$. These occupations cannot be grouped into five equal pairs, even after an orbital unitary. This test exercises the unrestricted domain. These finite checks are separate from the [Lean verification](../README.md#reproduce-the-checks).
