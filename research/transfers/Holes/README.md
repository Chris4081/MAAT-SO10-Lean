# Particle–hole transfer and sharp purity boundaries

These proofs use the complex Fock space of [Fock16](../../../FermionGeometry/Fock16.lean) with increasing determinants orthonormal. They cover the boundary and domain results of Sections 1 and 2 of the [nine-orbital addendum](../../../papers/addendum/source/Addendum.tex). Start with [Maximum.lean](Maximum.lean), which imports all the modules in this directory.

## Main statements

| Lean declaration in `ParticleHole` | Conclusion |
|---|---|
| [`maximum`](Maximum.lean) | For $2\le n\le d\le 9$, the maximum is $q$ if and only if $p$ is in the feasible domain and $q$ is the explicit value `boundary d n p`. |
| [`domain_all`](Domain.lean) | Feasibility is equivalent to $0\le n-n^2p\le \mathrm{cap}(d,k)$, where $k=\min(n,d-n)$. |
| [`sharp8`, `domain8`](Frontier.lean) | For four particles on eight orbitals, every first purity in $[1/8,1/4]$ occurs and the maximum second purity is $2p/3$. |
| [`sharp9`, `domain9`](Frontier.lean) | For four particles on nine orbitals the domain is $[1/9,1/4]$. The maximum is the two-branch function `F9` below. |
| [`StraightWitness.sharp84`](Attain.lean) | For both dimensions the exact maximum at $p=7/54$ is $84/972$. |
| [`sharp5`, `domain5`](Frontier.lean) | For five particles on nine orbitals the domain is $[1/9,1/5]$. The exact maximum is $(36F_9((25p-1)/16)+25p-1)/100$. |
| [`by_purity`, `through_nine`](Transfer.lean) | The two particle–hole invariants follow from the contractions of the state. They give a reduction to four particles whenever both sectors have at least four particles and the dimension is at most nine. |
| [`small_side`](Small.lean), [`singleton`](Frontier.lean) | If the smaller sector has at most three particles, every feasible first purity determines the second purity uniquely. This includes zero or one hole. |
| [`all_sectors`](Nine.lean) | Upper envelope for every normalized state with $2\le n\le d\le9$. |

For $p=p_1$ in the nine-orbital domain the four-particle maximum is

$$
F_9(p)=
\begin{cases}
(32p-2+(5+\sqrt{1152p-128})^2/81)/36 & p\le1/8, \\
2p/3 & p>1/8 .
\end{cases}
$$

The maximum statements use `IsGreatest`. This includes the upper inequality against every competing complex state and a state attaining it. The [curved witness](Design.lean) uses two parity determinants and eight cyclic determinants. [Sharp.lean](Sharp.lean) verifies the signed Hodge component at orbital 8. The [straight witness](Attain.lean) uses two disjoint determinants. These computations use exact real and complex arithmetic throughout.

## Smaller sectors

For $k=\min(n,d-n)\le3$, let $c=n(n-1)/2$ and $D=n-n^2p$. The only possible second purity is $(c-(n-2)D)/c^2$. The allowed interval of $D$ starts at zero and ends at

* zero for $k\le1$,
* $2-2/\lfloor d/2\rfloor$ for $k=2$,
* $3-9/d$ for $k=3$.

[Rank.lean](Rank.lean) proves that a complex skew two-form in odd dimension has a null axis and bounds the trace of the squared one-body matrix on its orthogonal complement. [SmallDesign.lean](SmallDesign.lean) interpolates continuously from a determinant to a balanced configuration. [Intervals.lean](Intervals.lean) supplies disjoint pairs, two disjoint triples or cyclic triples, checking the finite incidence conditions in Lean. [Domain.lean](Domain.lean) transfers these intervals across particle–hole duality. It also recovers the upper endpoints $2$ and $20/9$ for $k=4$ on eight and nine orbitals.

## What the purities mean here

Write $a_i$ for annihilation at axis $i$, and put $c=n(n-1)/2$. The [kernels](Dual.lean) are the Gram matrices of $a_i X$ and $a_j a_i X$. The [squared sums](Invariant.lean) are $S$ and $4Q$ respectively. Both pair indices are ordered, so reversing their order independently counts each squared entry four times. The [normalized purities](Transfer.lean) are $p_1=S/n^2$ and $p_2=Q/c^2$. The latter is used for $n\ge2$. For smaller complementary sectors the unnormalized quantities still make sense.

[Dual.lean](Dual.lean) implements anti-linear Hodge complementation with a fixed sign convention. Normal ordering of the dual two-particle kernel and its contraction give [invariance](Invariant.lean) of $\Delta=n-S$ and $\mathcal R=Q-c+(n-2)\Delta$. This is the identity attributed to Goel in the addendum. [Small.lean](Small.lean) proves $\mathcal R=0$ in sectors of degree at most three by a Gram-matrix identity.

For degree four, [Order.lean](Order.lean) moves annihilation through creation operators. [Expansion.lean](Expansion.lean) evaluates the resulting recurrence. [Wedge.lean](Wedge.lean) identifies $\mathcal R$ with the squared complementary pairing in eight dimensions or the squared norm of the Hodge direction in nine. In particular `Compatible` is proved from grade and normalization, so the final bounds in [Nine.lean](Nine.lean) and [Frontier.lean](Frontier.lean) have no compatibility hypothesis.

The geometric proof uses [a transposed-product estimate](Complement.lean) and the [mixed contraction](Straight.lean) to prove $2W\le\Delta$. This avoids a natural-orbital basis. For $d=9$, [Curve.lean](Curve.lean) controls the occupation $t$ in the normalized Hodge direction and proves $W\le(1-t)^2$ and $S\ge t^2+(4-t)^2/8$. The zero-direction case is treated separately.

## Scope of verification

The theorem uses normalized contraction kernels in subset coordinates. A separate equivalence with a first-quantized partial-trace implementation in other dimensions would require an explicit coordinate map. The upper envelopes and witnesses do not classify every equality state. The argument does not prove a ten-orbital maximum or transport the result across an arbitrary change of one-particle basis in dimension ten.

Each module can be compiled with Lean 4.24.0, using the repository dependencies and `-R research/transfers`. The top-level modules print the axiom dependencies of the named results.
