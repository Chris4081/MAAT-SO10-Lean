# Two stationary branches at fixed four-orbital occupation

[Proof map](README.md) · [Lean equations](SymCheck/PairModel.lean) · [Interval computation](SymCheck/field.py) · [Reference output](../logs/purity-computation.txt)

## Conventions

Let $X$ be a four-form on ten orthonormal orbitals, with the increasing determinant basis orthonormal. Write $N=\|X\|^2$, $S=\operatorname{tr}(T^2)$ and $W=\|X\wedge X\|^2$, where $T$ has trace $4N$. Let $L$ be the sum of its four largest eigenvalues. We impose $N=1$ and $S=56/27$, so $p_1=S/16=7/54$ and $p_2=(W+58/27)/36$. The calculations below concern this constraint surface. For Hessians the constraints are differentiated before substituting their fixed values.

## The ten pair amplitudes

Fix five disjoint orbital pairs and write $x_{ij}$ for the real coefficient of the determinant occupying pairs $i,j$. Index the pairs from 1 to 5 here and from 0 to 4 in the code. Each degree $d_i=\sum_{j\ne i}x_{ij}^2$ occurs twice in the occupation spectrum. Indeed, distinct determinants in this family cannot differ by just one orbital, so $T$ is diagonal. Define the three-term sum on the complement of pair $k$ by

$$
h_k=x_{ij}x_{lm}+x_{il}x_{jm}+x_{im}x_{jl},\qquad
\{i,j,l,m\}=\{1,2,3,4,5\}\setminus\{k\}.
$$

Disjoint edges contribute in both orders with equal sign. Therefore

$$
N=\sum_{i<j}x_{ij}^2,\quad S=2\sum_i d_i^2,\quad
L=2(d_1+d_2),\quad W=4\sum_k h_k^2
$$

when the first two degrees are largest. For complex coefficients, use absolute squares for the masses and $|h_k|^2$ for the exterior square. Aligning the phases by replacing all coefficients with their magnitudes maximizes every $|h_k|$ simultaneously at fixed magnitudes. This argument applies within the pair family.

### The earlier result at fixed occupation

Set $A=x_{12}$, $P=(x_{13},x_{14},x_{15})$, $Q=(x_{23},x_{24},x_{25})$ and $R=(x_{45},x_{35},x_{34})$. Put $c=\|P\|^2+\|Q\|^2$, $e=\|R\|^2$ and $B_i=P_j Q_k+P_k Q_j$ for the complementary two coordinates. In this paragraph $c$ is a mass. Then

$$
W/4=\|AR+B\|^2+(P\cdot R)^2+(Q\cdot R)^2.
$$

Cauchy–Schwarz and $3\sum_i(P_iQ_i)^2\ge(P\cdot Q)^2$ give $3\|B\|^2\le c^2$ and $6A(R\cdot B)\le c(A^2+3e)$. Completing squares with $A^2+c+e=1$ and $4A^2+2c=L$ gives

$$
W\le \frac{(A^2+3e+2c)^2}{3}+4ce
\le \frac{(6-L)^2}{12}+2(1-L/4)^2.
$$

At $L=8/3$ this gives $W\le31/27$. The vector $(3,1,1,1,1,1,1,1,1,1)/\sqrt{18}$ in lexicographic edge order attains the bound. [Lean proves the endpoint](SymCheck/Attained.lean) for real amplitudes. Fixing the degrees alone does not determine the weights. For example, adding a small positive mass to edges 12 and 34 while subtracting it from 13 and 24 preserves each degree.

### Removing the occupation constraint

A [rational sum of squares](FreeL/README.md) gives, with $y_e=|x_e|^2$,

$$
10(31-27W)\ge\sum_e [(18y_e-1)(2y_e-1)]^2.
$$

This holds on the entire pair constraint surface $N=1$, $S=56/27$, including its intersections with all coordinate hyperplanes. At equality in $W\le31/27$, each mass is $1/18$ or $1/2$. Exactly one is $1/2$ by normalization. Its two endpoints have degree $2/3$, and the other three have degree $2/9$. This forces $L=8/3$. The [complex extension](FreeL/Complex.lean) bounds the five three-term sums by their values on the magnitudes. The analysis below keeps $L$ fixed to study local behavior at smaller values.

## The crossing

Use the Lagrangian $F=W-4aN-bS-2cL$ with multipliers $a,b,c$. In [the equations](SymCheck/PairModel.lean), `normal` is the pair gradient of $F$ divided by eight. The search uses the exchange symmetry of pairs 4 and 5, plus the exchange of pairs 1 and 2 on the plus branch. The two amplitude patterns in lexicographic edge order are

```text
minus   A B C C D E E F F G
plus    A B C C B C C D D E
```

Letters are local to each row. This gives 12 amplitude parameters, six multipliers and the shared $L$. The 19 polynomial equations consist of the independent stationarity equations, three constraints per state and equality of $W$. [The formal check](SymCheck/LocalData.lean) verifies all ten amplitude equations per state after the substitution. It also verifies the separation of the two largest degrees from the other three by $1/2$ and the strict inequalities

$$
2.56204556485920824162892578<L<2.56204556485920824162892580,
$$

$$
0.08879461406121816<p_2<0.08879461406121817.
$$

| Branch | First degree | Second degree | Third degree | Fourth and fifth | $c/18$ |
|---|---:|---:|---:|---:|---:|
| Minus | 0.721248 | 0.559775 | 0.383838 | 0.167570 | 0.014752154 |
| Plus | 0.640511 | 0.640511 | 0.067966 | 0.325506 | 0.021572784 |

The spectra differ, so an orbital rotation cannot relate the two states. On a regular stationary branch, differentiating the constraints gives $dW/dL=2c$ and $dp_2/dL=c/18$. The constrained pair Hessians are nonsingular, as checked below. The implicit function theorem gives smooth local continuations. The smaller slope places the minus branch higher immediately to the left, and the plus branch higher immediately to the right. This conclusion concerns these two branches. Both slopes are positive, so these points cannot maximize the purity when $L$ is free.

### What the integer certificate checks

The numerical solve in [root.py](SymCheck/root.py) proposes the center. [Contraction.lean](SymCheck/Contraction.lean) proves a fixed-point criterion in a sup-norm ball. [Crossing.lean](SymCheck/Crossing.lean) checks coefficient bounds for the transformed map on that ball. The substitution is $y=(C+10^8u)/10^{36}$ with $\|u\|_\infty\le1$, so the physical box has radius $10^{-28}$. Each degree-$k$ monomial on the unit ball has magnitude at most one and Lipschitz constant at most $k$. The coefficient sums with weights $1+k$, allowing for the factored nonlinear terms, are below half the common denominator. [The lifting step](SymCheck/Lift.lean) returns to the original equations using verified polynomial identities and injectivity of the integer matrix.

## Full second variation

The rest of this section uses mathematical arguments and interval computations outside Lean. At either state the fourth and fifth eigenvalues are separated. Write $Z=DT[X]Y$ and let $\Pi$ project onto the upper four-dimensional eigenspace. Along $X+sY$ for real $s$, in a natural orbital basis with occupations $t_i$,

$$
\begin{aligned}
D^2N[Y,Y]&=2\|Y\|^2,\\
D^2W[Y,Y]&=8\|X\wedge Y\|^2+4\operatorname{Re}\langle X\wedge X,Y\wedge Y\rangle,\\
D^2S[Y,Y]&=2\operatorname{tr}(Z^2)+4\operatorname{tr}(T(X)T(Y)),\\
D^2L[Y,Y]&=2\operatorname{tr}(\Pi T(Y))
+2\sum_{i\le4<j}\frac{|Z_{ij}|^2}{t_i-t_j}.
\end{aligned}
$$

The last sum accounts for motion of the spectral projector. Differentiating $\Pi^2=\Pi$ eliminates the diagonal blocks of its derivative. Differentiating $T\Pi=\Pi T$ gives $\Pi'_{ij}=Z_{ij}/(t_i-t_j)$ across the gap for upper $i$. Repeated occupations within a group are allowed. Complex conjugation at a real state separates the real and imaginary Hessian blocks. Imaginary variations reverse the sign of the second term in $D^2W$.

Simultaneously reversing both orbitals of any one pair preserves the reference states. Classify determinants by which pairs are singly occupied. Distinct sign characters decouple, giving one block of size 10, ten of size 12 and five of size 16 per real or imaginary part. Invariance makes the first variation vanish on each nontrivial character. Pair stationarity and conjugation handle the remaining derivatives.

[The interval calculation](SymCheck/field.py) uses scaled integer endpoints and outward rounding. It covers the whole root box. Symmetry gives kernel directions because $F$ is invariant and $DF=0$. Each orbital generator acting on the state belongs to a single block. Numerical QR selects columns and coordinates, after which positive Gram pivots certify independence. Interval elimination enforces the three constraints and fixes transverse coordinates. Every divisor must exclude zero. Negative pivots of the restricted form imply negative definiteness on that slice. Its codimension within the constraint tangent space equals the number of independent kernel directions already verified, leaving no additional flat directions. The local slice and orbital coordinates give strict local maximality modulo rotations.

| Tangent space at fixed $N,S,L$ | Branch | Negative | Zero | Positive |
|---|---|---:|---:|---:|
| Real | Minus | 169 | 38 | 0 |
| Real | Plus | 171 | 36 | 0 |
| Complex as a real manifold | Minus | 336 | 81 | 0 |
| Complex as a real manifold | Plus | 340 | 77 | 0 |

The four [NumPy archives](SymCheck/matrices/) store rounded 210-dimensional blocks. `H` denotes the Hessian of $F$, `HL` the Hessian of $L$, `G` the three constraint gradients, `basis` the increasing index tuples, `x` the real base point, `mult` the multipliers $(4a,b,2c)$ and `eig` the constrained spectrum. For complex states combine the real and imaginary blocks. Divide the restricted Hessian by 36 to obtain the variation of $p_2$. [Direct density-matrix tests](SymCheck/probe.py) compare finite differences against these formulas and check 120 perturbations with the three constraints restored.

## Other stationary solutions

[The search](SymCheck/search.py) uses 850 seeded initial points without imposing either amplitude pattern. [The interval test](SymCheck/extra.py) reconstructs the full 13-equation stationary system at prescribed $L$ and checks a root box of radius $10^{-22}$ for each saved candidate across the entire crossing interval. The inertia of the bordered Hessian loses three positive and three negative directions upon restriction to the constraint tangent space. Three additional branches are saddles in the seven-dimensional real pair tangent space.

| Approximate $p_2$ | Negative | Positive |
|---|---:|---:|
| 0.0886182567824 | 6 | 1 |
| 0.0883548641889 | 5 | 2 |
| 0.0871941808533 | 5 | 2 |

The first saddle has five distinct pair degrees. Symmetry of every stationary solution is therefore too strong an assumption. The search cannot establish that all branches have been found. The [six-term example](SymCheck/Cycle.lean) also shows why reducing arbitrary states to pair form is delicate. Its occupation spectrum has odd multiplicities. Proving that some unrestricted maximizer admits a pair representation would require an additional argument.

## Uniform verification on a finite interval

The [continuation and inertia checks](Window/README.md) extend the comparison to every $L$ within $10^{-8}$ of $2.562045564859$. The strict local maximum property modulo rotations persists there on both branches. These new interval checks are outside Lean.
