# Equality in the complex affine bound

[Paper I](../../../papers/01_Affine_Purity.tex) · [Final statement](Classification.lean) · [Endpoint representatives](../Global/README.md)

The input to `CPair.classification` is a list of 210 complex amplitudes with sum of squared moduli one. [Paper16](../../../FermionGeometry/Paper16.lean) uses trace-one partial traces of the antisymmetric tensor. The coefficients in the increasing determinant basis are divided by $\sqrt{24}$ in the ordered tensor.

## From pair creation to the line

For the squared exterior norm $W$ and occupations $t_i$, the [natural-frame lemma](Bound.lean) gives

$$
W=2-32p_1+36p_2,\qquad \sum_i t_i=4,\qquad \sum_i t_i^2=16p_1.
$$

[Pair](Pair.lean) keeps track of complex conjugation in the adjoint annihilator. [Sharp](Sharp.lean) bounds pair creation on a three-form missing an orbital, with squared factor $3/2$. Apply this to the contraction in direction $i$. [Incident](Incident.lean) gives $I_i\le6t_i(1-t_i)$, where $I_i$ counts exterior-square terms **containing** that orbital. Because the coefficient matrix uses the two complementary indices, this is precisely the squared weight after its row and column are omitted. Each term is counted eight times. The summed inequality is $36p_2\le1+20p_1$.

## Where equality is possible

Equality makes every incident estimate tight. Scale one coordinate as in [Scale](Scale.lean). [Endpoints](Endpoints.lean) proves that the coefficient of the linear variation of each nonnegative loss vanishes. Interchanging $i,j$ gives

$$
(t_i-t_j)\,p_{ij}=0,
$$

where $p_{ij}$ is the joint occupation. This identity alone would allow unequal occupations whenever the joint occupation vanishes. The conditional hypothesis of [Rigidity](../Global/Rigidity.lean) is stronger and is **unused** in the final argument.

If one occupation lies strictly between zero and one and another differs from it, the corresponding contraction misses two directions. [Row](Row.lean) reduces $3/2$ to $23/16$ in that case, contradicting tightness. Thus the spectrum is integral or identically $2/5$. [Slater](../Global/Slater.lean) treats the integral case.

At the flat endpoint, [Shape](Shape.lean) recovers a two-form whose square represents the state and whose Hermitian square is $(9/25)I$. [Youla](../Global/Youla.lean) and [Standard](../Global/Standard.lean) rotate it to five equal pairs, retaining the common complex phase. The converse is proved on the full unitary orbit. This is a $U(10)$ classification. An $O(10)$ classification has a different group action.

## Reading the result

The endpoints are $(1/4,1/6)$ and $(1/10,1/12)$. The [two witnesses](../Global/Attainment.lean) force every affine upper bound to dominate this line on the interval. The inequality is strict at every interior point. At $p_1=7/54$, the line gives $97/972$. The [fixed-purity argument](../Global/Proof.md) goes further.
