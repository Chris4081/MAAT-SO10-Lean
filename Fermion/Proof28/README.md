# Equality, phases and particle coordinates

[Five-pair theorem](../FreeL/README.md) · [59 statements](../../logs/purity-proof28-types.txt) · [Reproduction](../README.md#reproduction)

Assume five disjoint orbital pairs, unit norm and $p_1=7/54$. For each of the five four-vertex sets, form its three perfect matching products $r_s u_s$ with $r_s\ge0$, $|u_s|=1$. The phase of a zero term is immaterial. Write $y_e=|x_e|^2$. The loss estimate is

$$
\sum_e[(18y_e-1)(2y_e-1)]^2 +1080\sum_{k}\sum_{s<t}r_{ks}r_{kt}|u_{ks}-u_{kt}|^2
\le9720(89/972-p_2).
$$

The second term measures the entire loss due to phases. Changing the sign of the heavy edge of the positive maximizer gives $p_2=65/972$ and phase sum $2/9$, proving sharpness of 1080 with this normalization.

| Result | Lean entry points |
|---|---|
| Loss decomposition and sharp coefficient | [enhanced_gap](Defect.lean), [best_1080](Optimal.lean) |
| The phases factor as $u_{ij}=v_i v_j$ at equality | [complex_iff](Phases.lean), [to_canonical](Orbit.lean) |
| Contraction signs and 45 pair coordinates | [fock_gamma](Coordinates.lean), [blocks](Blocks.lean), [purity_trace](Purity.lean) |
| Characteristic polynomial of $108\gamma_2$ | [spectrum108](FullSpectrum.lean), [pair block](PairSpectrum.lean), [masses](Masses.lean) |

The roots at a maximizer are 25 once, 9 five times, 1 thirty-eight times and 0 once. Multiplying one orbital in each pair by the conjugate vertex phase and permuting whole pairs implements the checked coordinate action. This exterior-power interpretation is analytic. A general state unitarily equivalent to a paired state must have ten eigenvalue quartets counted with repetitions. This necessary condition alone does not classify states.

[Moments](Moments.lean) and [Clusters](Clusters.lean) concern a separate, conditional real-space test. Inspect the hypotheses of MAAT.Fock.Cap.AB.real_clusters before using it. In particular the polynomial defect bound is an input. The unrestricted maximum remains open.

Run `python3 tools/check_purity.py --live` from the repository root with the documented Lean environment. This checks [the declarations](Audit.lean) within the complete supplement. The tables of theorem types can also be regenerated using `lake env lean tools/Proof28Statements.lean`.
