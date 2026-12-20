# Four fermions on five orbital pairs with free occupation

Christof Krieg · 20 December 2026 · [Deutsch](README.de.md) · [Results and limits](../README.md) · [Reproduction](../README.md#reproduction)

## What is proved

Fix five disjoint pairs of orthonormal orbitals. Use all ten determinants obtained by occupying two entire pairs. Among normalized states in this family with one-particle purity $p_1=7/54$, the sharp two-particle purity is

$$
\boxed{\max p_2=\frac{89}{972}.}
$$

The result holds for real and complex coefficients. The sum $L$ of the four largest natural occupations is free. Every maximizing state has $L=8/3$. The proof covers all supports and uses no stationarity or Hessian assumptions.

The positive vector $x_*=(3,1,1,1,1,1,1,1,1,1)/\sqrt{18}$ attains the maximum. Up to relabeling the five pairs, all maximizers have these magnitudes. Relative phases can decrease the purity.

**Open problem.** A general four-fermion state has 210 amplitudes in the determinant basis. Whether some unrestricted maximizer at this $p_1$ can be put in pair form by changing the orbital basis remains open. See the [separate bound on the full real space](../SymCheck/Global.lean).

### Why this value of the one-particle purity?

One way to see the benchmark is to vary one edge in the positive uniform state. Give it amplitude $\sqrt t$ and the other nine amplitude one, then normalize by $\sqrt{t+9}$. The resulting degrees are $(t+3)/(t+9)$ twice and $4/(t+9)$ three times. Consequently

$$
27D-28=\frac{2(t-9)(13t+27)}{(t+9)^2}.
$$

The only feasible $t\ge0$ at $p_1=7/54$ is $9$, giving the ratio $3:1$. This elementary calculation supplies a witness. The theorem compares it with **all** ten-amplitude states obeying the two constraints. For context the [linear purity bound](../../MAATSO10/Fermion.lean) gives $p_2\le97/972$ at this same $p_1$ for real states. The sharp pair value is lower by $2/243$.

### Lean proof map

The [checked statements](../../logs/purity-free-types.txt) use the namespace `PairBox.Free`.

| Claim | Lean source |
|---|---|
| Constraints, edge ordering and permutation action | [`Feasible`, `rel`, `M`](Base.lean) |
| Constrained sum of squares and real maximum | [`stability`, `boundW`, `sharp_free`](Sharp.lean) |
| Free occupation and degrees at equality | [`all_free_L`, `occupations`](Endpoint.lean) |
| Magnitudes and nonnegative equality case | [`rigid`, `sharp_nonnegative`](Rigid.lean) |
| Complex maximum and necessary magnitudes | [`dominate`, `complex_max`, `complex_shape`](Complex.lean) |
| Purity gap and incomplete supports | [`gap`, `boundary_gap`](Quantitative.lean), [`complex_gap`, `exclude_1023`](Support.lean) |

## 1. Correspondence with the pair equations

Label the pairs $0,\ldots,4$. An edge $e=ij$ labels a determinant occupying pairs $i,j$. Take edges in lexicographic order. Put

$$
y_e=|x_e|^2,\quad N=\sum_e y_e,\quad d_i=\sum_{j\ne i}y_{ij},\quad D=\sum_i d_i^2,\quad S=2D.
$$

Here $D$ denotes the sum of squared degrees, a local convention. For the four vertices $i,j,l,m$ other than $k$, define

$$
h_k=x_{ij}x_{lm}+x_{il}x_{jm}+x_{im}x_{jl},\qquad W=4\sum_k|h_k|^2.
$$

Every $d_i$ occurs twice in the occupation spectrum. The one-particle matrix is diagonal since no two of the ten determinants differ by a single orbital. Disjoint occupied pairs commute in the exterior product, giving the three plus signs. For $N=1$ the reduced density matrices normalized to trace one satisfy

$$
p_1=S/16,\qquad 36p_2=W+2S-2.
$$

Thus `Feasible` requires $N=1$ and $27D=28$, giving $36p_2=W+58/27$. The older `admissible x L` specifies the sum for two designated pairs. Quantifying over $L$ removes this extra constraint. At equality the two largest degrees are identified after relabeling.

[`fock.py`](fock.py) checks the correspondence independently over integer polynomials in the amplitudes and their conjugates. It builds signed contractions in the ten-orbital determinant basis. Their Gram matrices $T$ and $\Gamma_2$ have traces $4N$ and $6N$. The check includes the identity

$$
\operatorname{tr}(\Gamma_2^2)=W+2\operatorname{tr}(T^2)-2N^2.
$$

This calculation is separate from Lean, which starts at the explicit pair equations.

## 2. A quantitative gap

For every feasible state,

$$
\boxed{\sum_e[(18y_e-1)(2y_e-1)]^2
       \le 9720\left(\frac{89}{972}-p_2\right)=10(31-27W).}
$$

Every missing edge contributes one. With $m$ zero amplitudes, $p_2\le 89/972-m/9720$. Each of the 1,023 incomplete masks therefore has upper bound $889/9720$ whenever it is feasible. We make no optimality claim for this gap coefficient.

### Real amplitudes

Let $\mathcal A$ average over all 120 relabelings of the vertices. The [certificate](squares.txt) gives 28 quartics $R_j$ with positive rational weights $w_j$ and an invariant quartic $T_4$. Its homogeneous identity is

$$
(31N^2-27W)N^2-(27D-28N^2)T_4
=\mathcal A\left(\sum_{j=0}^{27}w_jR_j^2\right).
$$

The four coefficients in $T_4$ multiply orbit sums of fourth powers, products of squares on incident edges, products of squares on disjoint edges and four-cycle monomials. Each monomial occurs once in its orbit sum. The first square has $w_0=1$ and $R_0=(18x_{01}^2-N)(2x_{01}^2-N)$.

At $N=1$ and $27D=28$, the multiplier term vanishes. Keeping the first square and using the nonnegativity of the other 27 gives

$$
31-27W\ge \mathcal A(R_0^2)=\frac{1}{10}\sum_e[(18y_e-1)(2y_e-1)]^2,
$$

since each edge occupies the first position in exactly twelve permutations.

**Two checks.** [`check.py`](check.py) clears the denominators and verifies every coefficient of the homogeneous identity over real amplitudes. There are 1,690 possible degree-eight monomials with even vertex degrees. [`Sharp.lean`](Sharp.lean) separately proves the constrained inequality by a linear combination using the two constraints, permutation identities and the remaining nonnegative squares. Lean uses an unnormalized permutation sum, whose positive total cancels. Its proof does not depend on running Python.

**Certificate data.** The search used quartics classified by vertex parity, vanishing on all ten choices of the heavy edge. A numerical search selected a system subsequently solved over the rationals. Verification of the fixed result requires no optimizer. [`sharp.json`](sharp.json) stores the rows and the four multiplier coefficients. Each row gives the block, coefficient vector and weight. Blocks 0, 1, 2 use bitmasks 0, 3, 15 for vertices of odd degree. [`certificate.py`](certificate.py) lists the degree-four monomials in lexicographic order with repetition, filtered by that mask.

### Complex amplitudes

Replacing $x_e$ by $u_e=|x_e|$ preserves both constraints and all ten losses. For each complementary four-set, the triangle inequality gives $|h_k(x)|\le h_k(u)$. Hence $W(x)\le W(u)$ and the same gap holds. The real positive witness attains the complex bound.

## 3. Equality

At the maximum each $y_e$ is $1/18$ or $1/2$. If $r$ edges have mass $1/2$, normalization gives $1=r/2+(10-r)/18$, hence $r=1$. Relabeling that edge as $01$ gives degrees $(2/3,2/3,2/9,2/9,2/9)$ and therefore $L=8/3$. For the positive witness, two of the $h_k$ equal $3/18$ and the remaining three equal $5/18$, yielding $W=31/27$.

For these magnitudes, equality holds precisely when the three products have the same phase on each complementary four-set. This follows analytically from equality in all five triangle inequalities, since every magnitude is positive. Lean proves the necessary magnitudes and attainment by the positive witness. The phase criterion is an additional analytical observation.

## 4. Separate boundary and differential checks

[Regularity](Regular.lean) follows by contradiction. Dependence of the two constraint gradients would force $q_i+q_j=1$ on every occupied edge for $q_i=27d_i/28$. For any occurring value $t\ne1/2$, let $m,n$ count vertices with values $t,1-t$. Comparing their total incident masses yields $mt=n(1-t)$, so $t=n/(m+n)$ with $1\le m+n\le5$. This also covers $t=0$. Hence every $60q_i$ is integral, including when $q_i=1/2$, whereas $60\sum_i q_i=810/7$.

For $F=W-4aN-bS$, the [directional derivatives](Differential.lean) yield the [three-step walk rule](Path.lean) at missing edges for nonnegative stationary amplitudes. Signs could otherwise cancel. A separate integer enumeration classifies the 1,024 masks by the first applicable test. There are 862 walk violations, 106 cases with isolated vertices, 40 disconnected cases on two plus three vertices, 10 complete bipartite graphs on two plus three vertices, five stars and one complete graph. The quantitative gap handles every incomplete mask directly.

At the positive witness the free multipliers are $a=29/18$, $b=-1$. The multiplier for the additional fixed-$L$ term can be set to zero. On the eight-dimensional real pair tangent space, [`hessian.py`](hessian.py) verifies the characteristic polynomial

$$
(t+32/9)^4(t+56/9)^3(t+184/45).
$$

The computation uses a rational orthogonal projector and removes its two normal zeros. This Hessian check is outside Lean. The sharp pair bound does not require classifying stationary points below the maximum.

## 5. Reproduction

From the repository root, run `python3 Fermion/FreeL/reproduce.py` with standard Python and assertions enabled. It verifies the certificate and the Fock formulas, checks the readable expansion and regenerates eleven Lean files byte for byte in a temporary directory. Add `--hessian` for the SymPy calculation.

Follow the [Lean setup](../README.md#reproduction) to build the optional library. The [32 axiom queries](Audit.lean) appear in the [combined audit](../../logs/purity-axioms.txt). Use `lake env lean tools/FreeLStatements.lean` to inspect the hypotheses. The [reference output](../../logs/purity-computation.txt) begins with the free-occupation checks, followed by the separate fixed-occupation crossing study.
