# Review guide

## Review the ten-orbital bound and tangent test · 25 December 2026

Use the [proof guide](research/tangent/GUIDE.md) and [reproduction instructions](REPRODUCIBILITY.md) for three separate checks.

1. Read [`Seven.tensorMaximumTight`](research/tangent/Seven/GlobalBound.lean) at the tensor level. Check the normalization of both marginals, the strict upper endpoint $972p_2<90.69808$ at $p_1=7/54$, and the split at $L_4=2.59710$ in a sorted natural basis. Try repeated occupations and equality at the split.
2. In [`FT.tensor_test`](research/tangent/proof/TTest.lean), check the order of quantifiers on the multiplier and the orbital basis. Verify that the removed directions lie in the kernel of the signed Hessian. Check the orbit rank at each state before using the reduced dimension 349 found at the reference.
3. For [`FT.tensor_near`](research/tangent/proof/TConclusion.lean), identify the premise `FT.Entries`. Compare the [direct quartic calculation](research/tangent/checks/entries.py) with the [rational matrix calculation](research/tangent/checks/exact.py), especially the repeated indices and imaginary directions. An independent proof of [`FT.Coefficients`](research/tangent/proof/TRawStar.lean) would complete this step.

## Recheck the conventions · 25 December 2026

Start with [the statement and two controls](verification/CONVENTIONS.md) and [the actual types](verification/conventions.txt). Compare the two unit directions at the *same* value of $K$. Check that the signed expression for the Cayley form selects exactly the axes used in the witness and that det $+1$ is accompanied by orthogonality.

For the other papers the [24 December transfer guide](research/transfers/README.md) lists the [complex equality proof](research/transfers/Affine/Classification.lean), [maximum through nine orbitals](research/transfers/Holes/Maximum.lean) and [earlier unrestricted bracket at fixed purity](research/transfers/Joint/Maximum.lean). Earlier scalar implications retain their original hypotheses.

## Four-fermion geometry · 24 December 2026

Read [Cut16.one_cut](FermionGeometry/Cut16.lean) alongside its [definitions](verification/geometry/statements.txt). Check that all five mass limits and the projection use one basis. Test the zero-output convention in [TopMap16](FermionGeometry/TopMap16.lean), then compare the common test matrix in [Cases16](FermionGeometry/Cases16.lean) with the two distinct frames in [KyFan16](FermionGeometry/KyFan16.lean) and [Adapt16](FermionGeometry/Adapt16.lean). The [external examples](verification/geometry/RUN.md) check attainability and limits of coverage. Neither example settles unrestricted optimality.

## Reviewing the independent matrix paper · 23 December 2026

[Article](output/pdf/05_Pfaffian_Profiles.pdf) · [Build independently](papers/projection/README.md) · [Formal statements by page](papers/projection/CROSSWALK.md) · [Literature](papers/projection/LITERATURE.md)

Start with Theorem 1 and the endpoints. Try disproving Lemma 3 on a compression of deficient rank. Check that the signed expectation acts on the entire alternating form before one common frame is used. Next verify Proposition 2 on all matrices, then read the separate analytic Appendix C with the unit-sphere hypothesis. Neither the matrix proof nor its build requires a physics import. Please distinguish alternative proofs from prior statements of the same result.

## Same Hessian, Different Ground States

Christof Krieg · Paper v1.1 · Research extension of MAAT-SO10-Lean 1.0.1

Start with the [audit of Theorem 1](MATHEMATICAL_AUDIT.md), [page and type map](PAPER_LEAN_CROSSWALK.md) and [clean reproduction instructions](REPRODUCIBILITY.md). The [status table](VERIFICATION_STATUS.md) distinguishes closed proofs from geometric inputs still to supply.

## Four-fermion supplement

[Paper I v1.2](papers/affine/README.md) preserves the ten-page v1.1 argument. Read (11) for both fields and (16) for the real refinement. The exact local maximum in the full space on page 6 and the family maximum on pages 12–13 are distinct results.

For the [addendum](output/pdf/04_Nine_and_Ten.pdf), check the equality cases on page 3 and the use of one common direction in the two inequalities on page 5. The scaled state may have a different natural basis. Check the 53 products on page 6 against the [rational certificate](papers/addendum/verification/weights.json). The [reproduction guide](papers/addendum/README.md) separates these steps from the conditional Lean theorem `DoubleStep.scalar_cap`.

See the [preprints, addendum and verification map](papers/README.md). Check the [uniform continuation](Fermion/Window/README.md) separately from the Lean localization.

Start with the [claim and proof map](Fermion/README.md). The [global real bracket](Fermion/SymCheck/Global.lean) concerns 210 coordinates. The [sharp pair result](Fermion/FreeL/README.md) concerns ten real or complex amplitudes. In the [earlier endpoint theorem](Fermion/SymCheck/Attained.lean), `admissible` fixes the sum for two designated pairs. In [`all_free_L`](Fermion/FreeL/Endpoint.lean), the sum is existentially quantified. Check that `Feasible` imposes only the norm and one-particle purity constraints. The degrees at equality identify the two largest pairs after relabeling.

Check [the constrained sum of squares](Fermion/FreeL/Sharp.lean), the [purity gap](Fermion/FreeL/Quantitative.lean) and [complex domination](Fermion/FreeL/Complex.lean). Run `python3 Fermion/FreeL/reproduce.py` to test the homogeneous identity, regenerate the sources and compare the pair formulas with the exterior algebra calculation. See the [signed contractions and phase criterion](Fermion/Proof28/README.md) in Lean. The exterior-power interpretation and the tangent Hessian require separate review.

For the crossing, [inspect the amplitude equations](Fermion/SymCheck/PairModel.lean) and [the exact localization](Fermion/SymCheck/LocalData.lean). The [second variation](Fermion/Analysis.md) must include the derivative of the moving spectral projector. Verify the orbit directions and the transverse inertia separately. The [207 additional dependency lists](logs/purity-axioms.txt) cover Lean declarations. See the later [stationary branch transfer](research/transfers/Hessian/PairMatrices.lean). Full constrained inertia and the orbital kernel remain separate checks.

## Two-field extension

See [the branch guide](docs/Symmetry.md) for precise quantifiers and exclusions. In particular, check the use of the canonical kinetic metric, joint eigenpairs, the two ordered-block factors of 24, and the difference between reduced and full derivatives.

For the fixed benchmark inspect [the proof of constant 1/10](MAATSO10/BenchmarkTenth.lean), [the transfer to κ = 4](MAATSO10/BenchmarkGlobal.lean) and [the equality case](MAATSO10/BenchmarkChecks.lean). A universal comparison with constant 1/10 fails at half the Cayley form. The transfer only uses the comparison for N ≤ 2.

For the [threshold update](docs/KappaStar.md), distinguish reference minimality at the threshold from the exact ground set strictly above it. Check the [unconditional interval and sufficient benchmark bounds](MAATSO10/TwelveResult.lean) ($K\ge 0.0351$ or $\kappa\ge1.1575$ in the respective models). The [conditional criterion](MAATSO10/CubicMoment.lean) for sharpness requires both spectral data and a quartic estimate at $N=14$. The [spinor argument](docs/CubicMoment.md) still needs a formal bridge to the coordinate space. The quartic inequality on the full sphere is open. The matrix and coordinate checks use SymPy. The searches require NumPy and SciPy.

For the [geometric transfer](docs/Transfer.md), verify the occupied-axis hypothesis, the factor 45 in the cubic bound, and the same projection for all the inequalities. The exact endpoint of the four scalar conditions can be reached by an abstract tuple. The additional residual estimate rules it out in the field space. The two received certificates retain the original bytes. Run `python3 -B tools/check_transfer.py` for the rational checks.

For the [six-condition transfer](docs/Six.md), check [the global maximizer](MAATSO10/SixGeometry.lean), [the orthogonal completion](MAATSO10/Triple.lean), [the count in the eigenframe](MAATSO10/Occupancy.lean), and [the nonmaximal frame control](MAATSO10/SixChecks.lean). The four contractions refer to one common maximum. [The residual estimate](MAATSO10/Residual.lean) is part of the proof. Its [three repeated queries](logs/residual.txt) already appear in the main audit.

For the [seventh condition](docs/Seven.md), trace the signed projection from [the residual](MAATSO10/SevenProjection.lean) to [any global nearest blade](MAATSO10/SevenGeometry.lean). Check [the three- and five-axis caps](MAATSO10/OccupancyFive.lean), [the rational identities](MAATSO10/SpectralProducts.lean) and [the exclusion independent of z](MAATSO10/EightGeometry.lean). The earlier bounds used the spectral estimate at 3/10. The [joint bound](MAATSO10/ProjectionFloor.lean) uses the projection again and still admits negative scalar energy at K = 0.03.

For the [ninth condition](docs/Nine.md), compare [the scalar proof](MAATSO10/NinthScalar.lean) and [the transfer for each global nearest blade](MAATSO10/NinthGeometry.lean). Verify [the factor of two in the local pairing](MAATSO10/WedgeAxis.lean), [the Hodge bound](MAATSO10/WedgeHodge.lean), [the hyperplane estimate](MAATSO10/Hyperplane.lean), [the stronger deletion bound](MAATSO10/ErasedAxis.lean) and [the ordered eigenframe](MAATSO10/NinthAxes.lean). The [two rational identities](MAATSO10/ErasedProducts.lean) cover $r^2\le0.36N$. The [remaining energy estimate](MAATSO10/NinthCost.lean) and [final transfer](MAATSO10/ErasedResult.lean) prove the two sufficient bounds. The [new counterexample](MAATSO10/NinthNext.lean) concerns only the scalar tests. It is now excluded by the scale test below. The optional [coefficient search](tools/derive_ninth.py) uses NumPy, SciPy and SymPy.

For the [tenth condition](docs/Ten.md), check [the five supplied lemmas](MAATSO10/CloudTenth.lean), [the common normal frame](MAATSO10/SimpleScale.lean), [the optimum](MAATSO10/ScaleOptimum.lean), [equality](MAATSO10/ScaleEquality.lean) and [three-axis dilation](MAATSO10/Tenth.lean). The [four rational certificates](MAATSO10/TenProducts.lean) and [global transfer](MAATSO10/TenResult.lean) use both scale families. They do not use the [conditional gap calculation](MAATSO10/TenGap.lean). The proposed block estimate (G) needs independent review. [Further.obstruction](MAATSO10/TenFurther.lean) is a scalar test case excluded by the next result.

For the [eleventh condition](docs/Eleven.md), follow the [six supplied lemmas](MAATSO10/CloudEleven.lean) through [the product bound](MAATSO10/TailSlice.lean), [sector estimates](MAATSO10/TailEstimates.lean), [the improved correction](MAATSO10/Eleven.lean) and [the joint inequality](MAATSO10/ElevenJoint.lean). The [four new certificates](MAATSO10/ElevenProducts.lean) yield the [global bounds](MAATSO10/ElevenResult.lean). Distinguish the [excluded replacement](MAATSO10/ElevenWeighted.lean) from the [remaining scalar example](MAATSO10/ElevenChallenge.lean). The latter is now excluded by the four-axis bound.

For the [twelfth condition](docs/Twelve.md), check the [degree-two block](MAATSO10/FourSector.lean), [transfer](MAATSO10/Twelfth.lean), [37 cases](MAATSO10/CutWeights.lean), [certificates](MAATSO10/TwelveProducts.lean) and [global conclusions](MAATSO10/TwelveResult.lean). The supplementary skew normal form argument for the single-index block is analytic.

For [fermionic purity](output/pdf/Fermion.pdf), check the [ordered trace conventions](MAATSO10/Fermion.lean) and the analytic equality argument separately. Check Section 4.7 of Goel against the contribution claimed in the draft.

Check [the received scalar argument](MAATSO10/Sixth.lean) separately from [the new tangent estimate](MAATSO10/SixTangent.lean). The negative scalar tuples need not be realizable. The type of [the conditional theorem at 0.03](MAATSO10/FixedShape.lean) explicitly requires the unproved polynomial bound. The numerical search has no role in the Lean build.

## The question for a reviewer of the original paper

Please compare Theorem 1 on page 2 of the [paper](sources/Krieg_Same_Hessian_Different_Ground_States_v1.1_2026.pdf) with [MAAT.paper_v11](MAATSO10/Paper.lean). Does the formal statement capture both minimization problems and the intended SO(10) action on real four-forms? Please report any mismatch in quantifiers, normalization, symmetry or degree.

The input space has 210 independent real coordinates. For the parameter range in the theorem, degree six is the least possible degree for a polynomial with the prescribed Hessian and a global minimum at the reference field. The minimum degree remains six when the value and derivatives through order three must agree along the whole orbit. The constructed stabilizer has exactly that orbit as its global minimizers for all sufficiently large K.

## Why this case is useful

Codex assisted in developing and revising the paper and wrote the Lean formalization. Intermediate results compiled while still requiring mathematical hypotheses. The [final proof](MAATSO10/Main.lean) supplies the remaining inequality with [an operator argument](MAATSO10/Total.lean). A compiled conditional theorem can have a clean axiom report. Inspect both the [statement](logs/statements.txt) and the [axiom report](logs/axioms.txt).

The [definitions of the action](MAATSO10/Action.lean), [polynomial degree](MAATSO10/Degree.lean) and [potential](MAATSO10/Four.lean) are the key translation points. The proof counts real O(10) invariants after reflection averaging. The minimization theorem concerns SO(10). The detailed [paper correspondence](docs/PDF-Lean.md) is in German.

## Reproduce the checks

Use Elan, Git, Python 3, SymPy for the regeneration and rank checks, and a network connection for the first dependency download. Run these commands from the extracted directory. Verify checksums before rebuilding, since a build refreshes logs.

```sh
shasum -a 256 -c SHA256SUMS
shasum -a 256 -c docs/paper.sha256
. ./tools/env.sh
lake exe cache get
sh tools/check.sh
lake env lean tools/Residual.lean
python3 -B tools/check_six.py
python3 -B tools/check_seven.py
python3 -B tools/check_ninth.py
python3 -B tools/check_tenth.py
python3 -B tools/check_eleventh.py
python3 -B tools/check_twelfth.py
python3 -B tools/check_fermion.py  # NumPy
python3 -B tools/check_purity.py --live
python3 Fermion/FreeL/reproduce.py
python3 tools/regenerate.py
python3 tools/check_channel_ranks.py
python3 tools/benchmark.py
python3 tools/cayley_coordinates.py
```

The two local builds used the same compiler and Mathlib packages. Independent reproduction and mathematical review of the translation are welcome. Novelty, the exact threshold for K and the later physical interpretation remain outside these proofs.

The sources directory contains the original paper, German reading guide and computational supplement. All three are byte-identical to the source files. This copy uses relative paths in the paper checksums and their verification log. The project checksum list has been regenerated. The existing MAATSO10 library contains 205 source modules. The optional FermionPurity library imports 187 additional source modules through its own entry point.
