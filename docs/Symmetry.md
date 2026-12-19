# Same internal symmetries, same reduced derivatives, different global minimality

Research branch · 19 December 2026 · [German proof guide](Symmetrie.md) · [Lean statement](../MAATSO10/HeavyJets.lean)

## What is proved

Let X and Y be two real four-forms on Euclidean ten-space. With the original normalization of C and P, put U = ∇C/6. The potential at fixed couplings is

$$
E_\kappa(X,Y)=V_0(X)+\tfrac12\|MY-gU(X)\|^2+
\tfrac{\kappa}2\langle X,Y\rangle^2.
$$

1. **No-go result.** For positive a, λ, M, g and nonnegative κ, every surjective Euclidean isometry preserving this potential also preserves its deformation by δ‖U‖²/2 for every real δ. This covers differentiable changes of fields with differentiable inverse preserving the canonical kinetic metric everywhere. See [the metric argument](../MAATSO10/SymmetryMetric.lean) and [the algebraic implication](../MAATSO10/Symmetry.lean). No linearity, fixed origin or classification of the symmetry group is assumed. The coefficients of the heavy square become (M², Mg, g²+δ). Their determinant is M²δ. An internal subgroup cannot force it to vanish.
2. **Channels.** Let J denote the squared norm of the orthogonal projection of X ⊗ X onto the joint eigenspace of L and R. In order of eigenpairs (2,−6), (6,−6), (16,36), the coefficients of P are (10,18,10). Those of ‖U‖² are (−15/4,45/4,75). These are identities for every real input. See [both identities](../MAATSO10/ChannelIdentities.lean), [projection properties](../MAATSO10/ChannelProjection.lean) and [uniqueness](../MAATSO10/ChannelUniqueness.lean). The alternative coefficients after detuning are all positive exactly for −4a/15 < δ < 16a/3 when a > 0.
3. **Separation.** Fix any light sector satisfying the original five inequalities, any M > 0 and any κ₊ > 0. For every sufficiently large g there is a smaller κ₋ > 0 at the same g. The two full potentials have the same internal symmetries. After static minimization in Y they have the same value and Fréchet derivatives of orders one through three along the entire simple orbit. At κ₊ the full ground set is precisely that orbit at Y = 0. At κ₋ a competitor lies strictly below the reference. The theorem is [MAAT.Heavy.same_symmetry_same_light_jet](../MAATSO10/HeavyJets.lean).

The explicit remainder in [square](../MAATSO10/HeavyReduction.lean) proves that the reduced potential is the minimum over Y. On the bounded region where the original potential is nonpositive, one can make the coefficient of C² dominate the known sufficient constant by increasing g. At the smaller κ one takes Y = gU/M at the Cayley witness. See [the proof](../MAATSO10/HeavyGround.lean). The equality of symmetry sets actually holds for **all** strictly positive κ at otherwise fixed couplings under the sign assumptions of item 1.

## Challenges and limitations

[Counterexamples](../MAATSO10/SymmetryChecks.lean) test the sign in the second identity, a factor of 24 in projection normalization and the loss of metric preservation. The full heavy response changes at quadratic order along Y = tX on the simple orbit. The matching of the static light derivatives is therefore essential to the precise claim. A dynamical mass and vertex calculation requires extra work.

## Fixed benchmark at M = 6 and g = 3

[The fixed pair](../MAATSO10/BenchmarkGlobal.lean) now has its own proof. Take v = 1, λ = 3, a = 0.08355109347883612 and b = 0.14786264428575807 as exact reals. At κ = 1/2 the reference is a local minimum with a lower competitor. At κ = 4 the full potential is nonnegative, with equality precisely on the simple orbit at Y = 0. The comparison includes identical internal symmetries and matching static reduced derivatives through order three.

[The constant coefficient proof](../MAATSO10/BenchmarkTenth.lean) uses a nearest simple frame, exact contractions and the original P ≥ D ≥ 0 estimate. For N ≤ 2 the field-dependent coefficient 9/(72+8N) is at least 9/88. For N ≥ 2 completion of the square gives an energy above 2.94645. The direct comparison with constant 1/10 fails at half the Cayley form.

[Additional exact tests](../MAATSO10/BenchmarkChecks.lean) certify success for every κ ≥ 3.56 by moving the split to N = 1.137. The probe −129Φ/500 at its minimizing heavy field certifies failure for 0 ≤ κ ≤ 0.764532. The split and probe were selected after exploration. The [subsequent threshold calculation](KappaStar.md) proves 0.76453729957994237228 < $\kappa_{\rm C}$ ≤ $\kappa_*$ < 1.62236 and a second ground state at $\kappa_*$. Equality of the Cayley and global thresholds remains open. See the [German derivation](Kappa4.md) and [arithmetic checks](../logs/benchmark.txt). There is no inference about radiative protection or a physically preferred coupling.

## How to inspect the formalization

The ordered tensor representation uses the factor 1/(4!)² in the squared norm. [L_planes and R_compression](../MAATSO10/ChannelRotation.lean) connect the contraction operators to the plane-generator sum and the compressed two-slot exchange. [Nine bilinear combinations](../MAATSO10/ChannelSpectrum.lean) resolve the inner product and diagonalize the contractions. The three filters are checked by membership in a joint eigenspace and orthogonality of the residual. Each formula is kernel-checked independently of a classification or a rank table. The numbers 5940, 2100 and 45 label the respective eigenpairs using the [separate exact matrix check](../tools/check_channel_ranks.py). The rank values themselves have no Lean proof here.

Follow the [build instructions](../README.md). The [checked types](../logs/statements.txt) and [axioms](../logs/axioms.txt) include the 104 original queries, 51 symmetry and family queries, 44 fixed benchmark queries, 80 threshold queries 55 initial geometry and transfer queries and 58 additional queries for the [six simultaneous conditions](Six.md). The two builds used separate project output directories, the same toolchain and the same cached dependencies. The build logs include the initial compilation and subsequent stages for the added modules. Reproduction by an independent team remains open.

The local reference drafts are identified by their SHA-256 digests. Neither PDF is required to build the extension.

| Draft | Sections checked | SHA-256 |
|---|---|---|
| Can symmetry fix the heavy-field square? v0.1 | Proposition 1, equation (4), reweighting on the real slice | 0c1f5ad6e724aed4e5ca29bf24e32ef8f5692c1b97cd6257d5b0d793d6ea9aa0 |
| A heavy scalar origin for vacuum stabilization in SO(10) v0.1 | Static reduction, fixed global minimum and comparison of reduced derivatives | 362feb5729d0a70008b48f56d2a9d7e67cf57eb55166a9c3ad74c20dede9e685 |

Christof Krieg proposed the research question. OpenAI Codex developed the local proofs, implementation, checks and documentation. Maatis Cloud contributed scalar proofs and the geometric argument for the sixth condition. These are internal research results beyond release v1.0.1. No priority claim is made.
