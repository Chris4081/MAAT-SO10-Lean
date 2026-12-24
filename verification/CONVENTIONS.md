# What does the SO(10) proof actually distinguish?

25 December 2026 · [Paper v1.1](../sources/Krieg_Same_Hessian_Different_Ground_States_v1.1_2026.pdf) · [Page map](../PAPER_LEAN_CROSSWALK.md) · [Lean source](Conventions.lean) · [Printed statements](conventions.txt)

The two potentials have different global minima even though their values and derivatives through order three agree at every point of the reference orbit. At order four one unit direction detects the change and a second unit direction misses it. This note explains how to check the quantifiers, signs and directions without relying on the names of the Lean definitions.

## 1. Which minimization problem?

For real $v,a,b,\lambda$ the five hypotheses are

$$
v>0,\quad a>0,\quad \lambda>0,\quad
\frac{\sqrt{14}}4<\frac{|b|}a,\quad \frac{|b|}a<\frac83.
$$

Put $X_0=ve_{1234}$, $V=\lambda(N-v^2)^2+aP+bvC$ and $F=V+(K/v^2)C^2$. Read [`MAAT.paper_v11`](../MAATSO10/Paper.lean) together with [`Review.contract`](Check.lean).

* Both degree claims minimize a total degree cap over invariant real polynomials for which $X_0$ is a global minimizer. The first fixes the full ambient Hessian at $X_0$. The second fixes the ambient derivatives of every order from zero through three at **every** orbit point. Each least cap is six. An unordered list of masses would give weaker data.
* The explicit $F$ has degree exactly six and the reference orbit as its **entire** minimizing set for every $K>K_0$ for some $K_0\ge0$. This additional condition does not restrict the competitors in the lower bound. The threshold may depend on the input parameters.
* The original $V$ is lower at [`XC v b`](../MAATSO10/Witness.lean) than at $X_0$. This is a witness against global minimality. It need not minimize $V$.

## 2. Which group and norm?

`MAAT.blade_card` counts 210 increasing four-subsets of ten axes. [`MAAT.N_coords`](../MAATSO10/Measure.lean) gives $N(X)=\sum_I X_I^2$. A unit vector here has $N=1$. The default norm on a function type would be the wrong normalization for these measurements.

[`Moves`](../MAATSO10/Action.lean) imposes orthogonality **and** determinant one. The name `Special` alone accounts only for the determinant. `ConventionReview.moves_iff` identifies the image with `changeAxes gᵀ x`, the active form of the passive basis change. `active_one` and `active_mul` check identity and order of composition. [`Review.action` and `Review.inv_iff`](contract.txt) give existence, uniqueness and equivalence of the two definitions of invariance.

For $v>0$, `active_orbit` gives both directions of

$$
X\in SO(10)\cdot X_0
\quad\Longleftrightarrow\quad
\sum_I X_I^2=v^2\ \text{ and }\ D(X)=0.
$$

Here the left side in Lean is an explicit existential quantifier over matrices. The right side follows from [`MAAT.orbit_iff`](../MAATSO10/Nearest.lean). Neither stationarity nor a choice of gauge appears among its assumptions.

## 3. Which Cayley form?

Use the four ordered planes $(1,2),(3,4),(5,6),(7,8)$. For $\omega=\sum_{j=1}^4 e_{2j-1}\wedge e_{2j}$ and $\Omega=\bigwedge_{j=1}^4(e_{2j-1}+i e_{2j})$, expand $\Phi=\omega\wedge\omega/2+\mathrm{Re}\,\Omega$ in increasing order.

* Two different whole planes occur in either order with positive sign. Division by two leaves six coefficients $+1$.
* Choosing one axis from each plane contributes $\mathrm{Re}(i^m)$, with $m$ the number of second axes. Eight terms survive. A choice involving axis 9 or 10 contributes zero.

[`planeCoeff`](Conventions.lean) encodes this rule in base four. A digit $0,1,2,3$ means neither, first, second or both axes. `volume_term` checks the complex power on every single-axis choice. `coefficient` proves equality with the [stored rule](../MAATSO10/Coordinates.lean) for **every** natural mask by kernel reduction below 256 and a zero-tail proof above. `cayley_form` lifts this equality to the actual field. `convention_data` gives $(N,C,\mathrm{tr}(Q^4),P)=(14,168,588,588)$. This is a coordinate proof. The expansion of the exterior-algebra notation into that rule is explained above.

The [independent expansion](../tools/cayley_coordinates.py) reads the literal values of both branches and the default. See the [14 signed coefficients](../logs/cayley_coordinates.txt). The [integer tests](controls.py) check all 2,025 entries of $Q^2=2Q+3\Pi_8$ in the increasing pair basis. Here $\Pi_8$ selects the 28 pairs on the first eight axes. On those pairs there are seven blocks $ss^{\mathrm{T}}-I_4$, each with four signs. This gives eigenvalue 3 seven times and −1 twenty-one times. The other 17 dimensions give zero. Lean uses ordered pairs with the [corresponding trace factors](../PAPER_LEAN_CROSSWALK.md).

## 4. Which fourth derivative?

Write $T=D^4F(X_0)-D^4V(X_0)$, $y=e_{5678}$ and $w=(e_{1256}+e_{3456})/\sqrt{2}$. Both have $N=1$. [`MAAT.blind_plane` and `MAAT.signal`](../MAATSO10/Fourth.lean) give, for all real $r,z,t$ and $v>0$,

$$
(F-V)(re_{1234}+zy)=0,\qquad
(F-V)(X_0+tw)=9Kt^4.
$$

The fourth derivative at zero of the second polynomial is $4!\cdot9K=216K$. `diagonal` relates line derivatives to full Fréchet derivatives. `tensor_contrast` proves **both** $T[y,y,y,y]=0$ and $T[w,w,w,w]=216K$. `simultaneous` uses the same $K_0$ from the construction and proves $216K>0$ for every $K>K_0$, alongside the exact ground set and three-jet. This rules out the interpretation that all fourth directional derivatives change. It also distinguishes a potential derivative from a scattering amplitude, which requires further physical conventions.

## 5. What can the independent tests catch?

[The exact tests](controls.txt) compare all 44,100 entries of each of $D'',P'',C''$ at $e_{1234}$ against the sector formulas. For $C''$ each nonzero entry is six times the signed Hodge action on the inner pair. The two outer indices are unchanged. These are independently computed invariant Hessians. The code does not export two potential Hessians from Lean.

Two negative controls were run in isolated copies of the [prior revision](https://github.com/Chris4081/MAAT-SO10-Lean/tree/54ba64d6e0bbdbaf60c7fa727c8d84501ba93c88) and this revision. Both original Python checks accepted their respective alterations. Both updated checks rejected them.

| Alteration in a test copy | Reason it matters |
|---|---|
| Change the first return value of `cayleyCoeff` from $+1$ to $-1$ | The previous reader inferred signs from branch order. |
| Reverse both symmetric entries of the computed $C''$ joining $e_{1278}$ and $e_{3478}$ | Trace, square, magnitudes and four probes can all survive that error. |

These tests concern the sensitivity of the Python checks. The unmodified mathematical inputs passed. The [rounded decimal on page 6](../MATHEMATICAL_AUDIT.md) remains a separate caveat. The [unconditional benchmark](../MAATSO10/TwelveResult.lean) gives sufficient coefficients only. The [spinor and quartic hypotheses](../MAATSO10/CubicMoment.lean), global Cayley optimality and the case $K=0.03$ remain open. No result here selects a physical vacuum or establishes priority.

## 6. Which other claims have separate proofs?

These results have different domains. None is needed for the degree theorem or establishes the physical relevance of its parameters.

| Statement | Exact scope | Limit |
|---|---|---|
| [Complex affine purity](../research/transfers/Affine/Classification.lean) | For four fermions in ten orbitals, normalized pure state, trace-one marginals, $36p_2\le 1+20p_1$ with equality exactly on the Slater and Yang unitary orbits. | The [least affine majorant](../research/transfers/Global/Attainment.lean) need not be the pointwise maximum. |
| [Particle–hole maximum](../research/transfers/Holes/Maximum.lean) | Feasibility and the exact greatest second purity for each fixed first purity for $2\le n\le d\le9$. | This does not classify every maximizing state, or give the ten-orbital maximum. |
| [Ten-orbital maximum](../research/transfers/Joint/Maximum.lean) | For $p_1=7/54$, the unrestricted maximum $m$ exists and satisfies $89\le972m<91.5475$. | The [five-pair maximum](../Fermion/FreeL/Complex.lean) is $89/972$. The unrestricted equality is open. |
| [Pfaffian profile](../ProjectionCompatibility/Exact.lean) | On the unit mass sphere, $r>0$, $D^{\mathrm{T}}=-D$, $\mathrm{rank}(D)\ge2r$. The sharp spherical gradient **squared** concerns positive levels of the modulus. | The [zero level](../ProjectionCompatibility/Zero.lean) has a separate local slope statement. This matrix problem does not require the SO(10) model. |

## Reproduce from a full checkout

Use a fresh checkout with the [pinned Lean toolchain](../lean-toolchain), the locked Mathlib dependencies and Python 3.11. From the repository root run

~~~sh
set -eu
lake exe cache get
lake build MAATSO10.Paper MAATSO10.Fourth
lake env python3 -B verification/check_conventions.py
python3 -B tools/cayley_coordinates.py
python3 -B verification/controls.py
~~~

The [driver](check_conventions.py) recompiles both review files in a temporary directory, compares 15 original and 19 additional axiom reports and their printed statements, then checks the [82-module inventory](conventions-inventory.txt) against the three permitted axioms. The local review rebuilt 80 project dependencies from the archived sources, reusing only the toolchain and pinned external packages. The 1,486 declarations include 1,128 theorem entries, including generated ones. These counts describe the checked dependency set, not the number of independent mathematical results. The [historical minimal kit](KIT.md) is unchanged and covers the original review only.
