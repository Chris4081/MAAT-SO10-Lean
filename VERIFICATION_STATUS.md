# What has actually been checked

## Ten orbitals and the full tangent space · 25 December 2026

For normalized pure four-fermion states in ten orbitals with $p_1=7/54$, put $q=972p_2$. The [proof guide](research/tangent/GUIDE.md) traces each claim to the tensor model. The entries below dated 24 December and earlier describe the limits of those earlier proofs.

| Claim | Evidence and scope |
|---|---|
| Unrestricted maximum | **Formal.** [`Seven.tensorMaximumTight`](research/tangent/Seven/GlobalBound.lean) establishes existence and $89\le\max q<90.69808$. All 210 complex amplitudes are allowed. This settles $\max q<91$ independently of the local test. |
| Second variation | **Formal, necessary condition.** [`FT.tensor_test`](research/tangent/proof/TTest.lean) supplies a common multiplier in every orbital basis at a global maximum. A positive semidefinite reduced matrix alone cannot certify global optimality. |
| Orbit distance $d$ | **Conditional.** [`FT.tensor_near`](research/tangent/proof/TConclusion.lean) assumes [`FT.Entries`](research/tangent/proof/TBridge.lean). It gives $q+24d^2\le89$ for $d\le1/10$ and $q+47d^2\le89$ for $d\le1/200$. |
| Finite comparison | **Formal tables, external identification.** Lean checks the [265 squares](research/tangent/proof/TLedger.lean). The [external checks](research/tangent/checks/README.md) compare the tables with the field Hessian. [`FT.coefficients_iff`](research/tangent/proof/TRawStar.lean) states exactly what remains to prove in Lean. |
| Unrestricted $\max q<90$ and $\max q=89$ | **Open.** Neither follows from the reference spectrum or the local estimate. |

## SO(10) conventions · 25 December 2026

[Conventions.lean](verification/Conventions.lean) adds the active action laws, an equivalence with the orbit in the Euclidean coordinate norm and a signed Cayley expansion by masks. `simultaneous` combines the exact orbit, degree and full three-jet with two evaluations of the fourth derivative at the same $K$. [Printed types and 19 dependency queries](verification/conventions.txt) · [Scope and reproduction](verification/CONVENTIONS.md).

The new [integer controls](verification/controls.txt) check the 45-dimensional pair operator and every entry of the Hessians of $D,P,C$ at the first unit blade. These are external checks, separate from the formal proof.

## Five transfers · 24 December 2026

The [supplement inventory](research/transfers/verification.txt) and [full dependency inventory](research/transfers/verification-full.txt) update the historical snapshots below. The full run includes 251 project modules, 4,804 declarations and 264 named queries. Both reports cover the new global bounds. The [reader guide](research/transfers/README.md) links to the statements and reproduction commands.

| Topic | Current scope |
|---|---|
| Ten orbitals | **Formal.** At norm one and $p_1=7/54$, [First](research/transfers/Joint/First.lean) and [Second](research/transfers/Joint/Second.lean) prove strict upper bounds of $91.885$ and $91.5475$ for $972p_2$ on all complex inputs, with real specializations. [PairLift.maximum915475](research/transfers/Joint/Maximum.lean) proves $89\le972\max p_2<91.5475$. The [new route](research/transfers/Joint/README.md) bypasses the old `PositiveCap.Joint` premise. The exact unrestricted maximum remains open. |
| Complex affine result | **Formal.** [Classification](research/transfers/Affine/Classification.lean) proves equality precisely on the Slater and Yang orbits under the full unitary group. [Attainment](research/transfers/Global/Attainment.lean) proves least affine majorization. |
| Through nine orbitals | **Formal.** [ParticleHole.maximum](research/transfers/Holes/Maximum.lean) proves the exact domains and maxima for normalized complex subset amplitudes at every particle count from two through the dimension. |
| Crossing and second variation | **Formal in part.** [Local crossing](research/transfers/Hessian/PairMatrices.lean) of stationary paired branches and [directional Hessian](research/transfers/Hessian/Intrinsic.lean) in a diagonal frame with strict spectral gap. Inertia, orbit kernel and the stated wide continuation interval remain separate. |
| Fixed mass | **Formal.** [General rows](research/transfers/Mass/General.lean) and [fixed group](research/transfers/Mass/Fixed.lean) with unit-strength free pairs and no cross-pairing. |

## Four-fermion geometry · 24 December 2026

| Claim | What was verified |
|---|---|
| From 210 complex amplitudes to the bound | **Formal.** [Purity identity](FermionGeometry/Paper16.lean), [common geometric data](FermionGeometry/Cases16.lean), [actual spectral parameter](FermionGeometry/KyFan16.lean) and [unitary basis change](FermionGeometry/Cut16.lean). |
| One suitable four-orbital subspace | **Formal implication.** At norm one and $p_1=7/54$, the [mass and projection hypotheses](FermionGeometry/README.md) in one basis give $972p_2\le90.99914$. With the center masses and $K\le c$ this becomes $90.982606$. |
| Scalar tests 15A and 15B | **Formal exclusions for specified data.** [Uniform scaling](FermionGeometry/Uniform16.lean) and [split scaling](FermionGeometry/SplitGeom16.lean) exclude their requested output norms. |
| Nonempty region and obstruction to covering all states | **Analytic and external exact checks.** [Two examples](verification/geometry/RUN.md) with a [formal scalar intermediate-value step](FermionGeometry/Witness15.lean) for the first. |
| Unrestricted problem | **Open on 24 December.** These conditions do not establish the bound 91 or the optimum 89 in units of $972p_2$. The earlier scalar bounds have separate hypotheses. [A later argument](research/tangent/Attack91/Global.lean) proves the bound 91. |

## Projection geometry · 23 December 2026

| Claim | What was verified |
|---|---|
| Exact profile, scaling and projective distance | **Formal**, for real and complex matrices, positive row pair count, skew pairing and sufficient rank. The closed distance interval includes zero. [Exact](ProjectionCompatibility/Exact.lean) |
| Singular and boundary cases | **Formal** local slope maximum, positive-side limit, top gradient and deficient rank, in [Zero](ProjectionCompatibility/Zero.lean) and [Edges](ProjectionCompatibility/Edges.lean). |
| How many linear coordinates suffice to detect vanishing? | **Formal** on the ambient space, [Proposition 2](ProjectionCompatibility/Obstruction.lean). **Analytic** with the norm given, [Appendix C](papers/projection/sphere.tex). |
| Gram completion, masses and weights | **Formal** paired Gram criterion and minimum count. The closed mass criterion is canonical. See [specific premises](ProjectionCompatibility/README.md) for conditional inequalities. |
| Comparison corollaries and examples | **Analytic** convex chord and overlap arguments. [External exact and numerical checks](verification/projection/controls.txt) are separate. Complete classification and priority remain open. |

The [matrix audit](verification/projection/RUN.md) covers 55 modules. The [concordance](papers/projection/CROSSWALK.md) names the checked results. No general fermion bound follows from this component.

## Earlier SO(10) and fermion audit

**22 December 2026 • public baseline 22cbc3a.** Read the [paper crosswalk](PAPER_LEAN_CROSSWALK.md) and [adversarial tests](MATHEMATICAL_AUDIT.md) before quoting a theorem. The archived release, this research snapshot and the new review files have different inventories.

**Evidence labels.** **Formal** means the stated result follows in Lean on the indicated domain with the stated assumptions. **Conditional** means a Lean implication has material geometric or spectral inputs still to supply for the proposed application. **Analytic** means a written mathematical argument separate from the formal chain. **External exact** covers finite arithmetic or interval checks executed outside Lean. **Numerical** covers rounded calculations and searches. **Open** means there is no resolution here.

## The degree theorem and the extensions

| Subject | Evidence | Precise boundary |
|---|---|---|
| Theorem 1 | **Formal** | [paper_v11](MAATSO10/Paper.lean) gives two least degree caps and the eventual exact minimizing orbit with identical three-jet. [Review.contract](verification/Check.lean) adds the lower quartic witness. No premise about a spinor construction, coefficient search or fermion problem. |
| Local geometry | **Formal** and **external exact** | Nonnegativity and the normal estimate are in the original chain. [Review.strict_local](verification/Check.lean) explicitly proves strictness off the orbit. [Integer tests](verification/controls.txt) verify the full local table. The group-theoretic interpretation needs separate reading. |
| Two real four-forms | **Formal** | [HeavyReduction.square](MAATSO10/HeavyReduction.lean) minimizes in Y for M > 0 and κ ≥ 0. The coefficient of C² is κg²/[8(M²+κN)]. [HeavyJets](MAATSO10/HeavyJets.lean) compares **static reduced** jets for fixed light coordinates. The full response to Y = tX changes at quadratic order. |
| Symmetry and coupling | **Formal** within the metric model | [no_go](MAATSO10/Symmetry.lean) uses a,λ,M,g > 0 and κ ≥ 0. Every surjective isometry preserving the energy preserves the stated detuning. This rules out forcing the tuning by these internal symmetries. [Separation](MAATSO10/HeavyJets.lean) fixes κ₊ > 0 and M > 0 and allows sufficiently large g, then chooses a smaller positive κ₋ at that g. No physical choice of couplings or radiative protection is proved. |
| Benchmark | **Formal** | At v = 1, λ = 3, a = 0.08355109347883612 and b = 0.14786264428575807, [Twelve.constant and two_field](MAATSO10/TwelveResult.lean) suffice for K ≥ 0.0351 or, with M = 6 and g = 3, κ ≥ 1.1575. The latter fixes Y = 0. All displayed inputs are exact Lean rationals in ℝ. [Page 6 controls](verification/BenchmarkReview.lean) address the separate point test. |
| K = 0.03 | **Conditional**, **open** | [fixed_003_of_shape](MAATSO10/FixedShape.lean) assumes Shape03 for all X. Negative scalar energies in relaxations are not field counterexamples. |
| Cayley line | **Formal** on the ray, **open** globally | [Root](MAATSO10/CayleyRoot.lean), [line](MAATSO10/CayleyLine.lean), [threshold law](MAATSO10/ThresholdLaw.lean) and [latest bound](MAATSO10/TwelveResult.lean) yield 0.76453729957994237228 < κ_C ≤ κ_* < 1.1575. For κ ≥ 0, the reference minimizes iff κ ≥ κ_*. The exact pair ground set requires κ > κ_*. At equality another ground state ties. |
| Spinor route | **Analytic**, **external exact**, **conditional** | [Moment.sharp](MAATSO10/CubicMoment.lean) consumes spectral data. [Spin checks](tools/spin_check.py) verify finite identities. Neither supplies the full construction for every normalized input in Lean. The second quartic sphere bound remains a separate condition. |
| Real affine purity | **Formal** | For normalized real X, [Fermion](MAATSO10/Fermion.lean) identifies γ₁ = T/4, γ₂ = Q_ordered²/24, with trace one. The bound 36p₂ ≤ 1 + 20p₁ is equivalent to 4W ≤ 3D. [SharpWedge](MAATSO10/SharpWedge.lean) proves this stronger exterior bound. [Endpoints](Fermion/Purity/Endpoints.lean) and [RealEquality](Fermion/Purity/RealEquality.lean) identify equality via Orbit or the explicit skew-form predicate `paired`. |
| General complex states | **Formal** | [CPair.classification](research/transfers/Affine/Classification.lean) proves the affine bound and both directions of equality on the Slater and Yang orbits for normalized complex four-fermion states in ten orbitals. This extends the earlier real theorem by a separate proof. |
| Five disjoint pairs, p₁ = 7/54 | **Formal** in ten amplitudes | [all_free_L](Fermion/FreeL/Endpoint.lean) and [complex_max](Fermion/FreeL/Complex.lean) give an attained maximum 89/972. [Feasible](Fermion/FreeL/Base.lean) means N = 1 and 27D = 28, where the pair D is the sum of squared edge degrees, **different** from the four-form defect. L is free. At equality the two largest degrees give L = 8/3. |
| Phases and spectrum | **Formal** for the coordinate model, **analytic** for the orbital interpretation | [Phases](Fermion/Proof28/Phases.lean), [orbit](Fermion/Proof28/Orbit.lean), [blocks](Fermion/Proof28/Blocks.lean) and [spectrum108](Fermion/Proof28/FullSpectrum.lean) give the phase factorization and characteristic polynomial of 108γ₂ with roots 25,9,1,0 of multiplicities 1,5,38,1. The ten-quartet test is necessary only. [real_clusters](Fermion/Proof28/Clusters.lean) assumes moments and defect45 ≤ 1/12 on supplied levels. |
| All real states, p₁ = 7/54 | **Formal** | [bracket13592](Fermion/SymCheck/Global.lean) gives an attained maximum in [89/972, 118373/1215000). [rangeAt](Fermion/Purity/Maximum.lean) ranges over real four-forms. |
| Ten orbitals over either field | **Formal** for the bound, **conditional** in the original scalar file | The [addendum](papers/addendum/README.md) obtained the strict bound $1157/12150$. The original [scalar_cap](papers/addendum/verification/Bound9256.lean) requires six geometric inputs. The [field proof](research/transfers/Global/Bound.lean) supplies a direct result. The [newer maximum theorem](research/transfers/Joint/Maximum.lean) gives $89\le972\max p_2<91.5475$ at $p_1=7/54$ for complex states. |
| Ten orbitals, 22 December follow-up | **Conditional** in the earlier route, **formal** by a different proof | [FreshCap.scalar_cap](research/purity/lean/FreshGlobal.lean) gives W < 497/400, hence 972p₂ < 91.5475, under [joint scalar hypotheses](research/purity/README.md). This older implication remains conditional. The [24 December proof](research/transfers/Joint/Second.lean) establishes the conclusion independently. [Candidate 7](research/purity/lean/Seventh.lean) satisfies `Axes` and `Extended` with score 91.00736635. An actual four-form realizing it is unknown. |
| Local crossing | **Formal** localization, **external exact**, **analytic**, **numerical** | [LocalData](Fermion/SymCheck/LocalData.lean) treats the stationary equations. [Window](Fermion/Window/README.md) treats continuation and 64 interval blocks. Rounded matrices and probes are regression tests. Local maximality at constrained L requires the separate tangent and orbit argument. |

## Certificate inventory

The inventory groups the substantive positivity arguments by proof family. A weighted product of nonnegative slacks is only certified on the stated region. It need not be a polynomial sum of squares on all real inputs.

| Family | What was verified and what remains |
|---|---|
| Purity follow-up, 22 December | [FreshProducts](research/purity/lean/FreshProducts.lean) and [FreshSupports](research/purity/lean/FreshSupports.lean) are kernel checked on their domains. The [separate driver](research/purity/reproduce.py) regenerates 16 Lean files and six weight tables and runs the two covers with rational arithmetic outside Lean. [Numerical probes](research/purity/logs/calculations.txt) test phases and sectors. |
| Page 5 and alternative stabilizers | [Stability](MAATSO10/Stability.lean) completes the square using the global wedge bound. The different norm-square potential V₆ on p. 7 and V₈ on p. 11 are comparisons in the text. Their full construction is outside the formal degree proof. |
| Heavy square and channel projections | [HeavyReduction](MAATSO10/HeavyReduction.lean) has a nonnegative remainder. [ChannelIdentities](MAATSO10/ChannelIdentities.lean) divides ordered sums by 576. P has coefficients (10,18,10). The U identity has (−15/4,45/4,75), so it is a signed relation between squared projections. [Channel ranks](tools/check_channel_ranks.py) are external exact calculations. |
| Ray and restricted shapes | [CayleyLine](MAATSO10/CayleyLine.lean) factors the remainder at the isolated stationary root. [CayleyFamily.sos](MAATSO10/CayleyFamily.lean) uses 7−8z² ≥ 0 within its argument. Its final theorem applies to Family. The family has no proved full-sphere coverage. |
| Positive products in conditions 7–12 | [Spectral](MAATSO10/SpectralProducts.lean), [ninth](MAATSO10/NinthProducts.lean), [deletion](MAATSO10/ErasedProducts.lean), [tenth](MAATSO10/TenProducts.lean), [eleventh](MAATSO10/ElevenProducts.lean) and [twelfth](MAATSO10/TwelveProducts.lean) contain 2,2,2,4,4,8 exact region certificates. Check the transfer at the final theorem. [TenGap](MAATSO10/TenGap.lean) remains a separate conditional test. |
| Pair sum of squares | [28 weighted quartics](Fermion/FreeL/squares.txt) are squared, symmetrized over 120 permutations and combined with constraint identities in Squares0–3, Linear0–1 and [Sharp](Fermion/FreeL/Sharp.lean). [Reproduction](Fermion/FreeL/reproduce.py) also compares 11 generated Lean files and tests vanishing on ten witnesses. [Table comparison](papers/check_tables.py) finds 1,540 nonzero coefficients in both homogeneous expansions. The external denominator is 2785069321403670731518465. |
| Phase and residual terms | [Defect](Fermion/Proof28/Defect.lean) proves the phase loss, [Optimal](Fermion/Proof28/Optimal.lean) the sharp factor 1080. [Tail](Fermion/TailCheck/Certificate.lean) and [Symmetric](Fermion/SymCheck/Symmetric.lean) use shifted and matrix squares. [Cycle](Fermion/SymCheck/Cycle.lean) defeats strict positivity of the five shifted squares as a standalone argument. |
| Addendum | [Products](papers/addendum/verification/Products.lean) checks the scalar combination. [Generator](papers/addendum/verification/generator.py) and [audit](papers/addendum/verification/audit.py) separately reproduce the 53 weights and check a quadratic on ten vertices and 45 edge midpoints. The six geometric inputs remain visible. |
| Local Hessian certificates | Interval elimination and integer congruences are external. They are distinct from the 28-square bound. Neither a sample eigenvalue list nor the local crossing proves a full-space maximum. |

[Build and audit instructions](REPRODUCIBILITY.md) · [Remaining work](OPEN_PROBLEMS.md) · [AI and review scope](AI_TRANSPARENCY.md)
