# From scalar certificates to complex states

[Deutsch](README.de.md) · [Verification report](verification.txt) · [Repository overview](../../README.md)

**24 December 2026.** This supplement starts from the four Lake libraries at `8a37eaf`. It adds proofs in five areas. It leaves the papers, the earlier certificates and the main SO(10) theorem intact.

## Start here

| Question | Lean result | Domain and limits |
|---|---|---|
| Can an unrestricted four-fermion state attain $92/972$ at $p_1=7/54$? | **No.** [CPair.unrestricted92](Global/Sharper.lean) and `real92` give $972p_2<92$. [CPair.ten_orbitals](Global/Bound.lean) independently closes the earlier $92.56$ step using the addendum. | All 210 complex amplitudes with norm one, including real inputs by inclusion. The later $91.885$ and $91.5475$ arguments have additional proof obligations. |
| When is the affine inequality an equality? | [CPair.classification](Affine/Classification.lean) proves $36p_2\le 1+20p_1$ and equality exactly on the Slater and Yang orbits. [AffineAttainment.least_affine](Global/Attainment.lean) compares all affine majorants. | Four particles, ten orbitals, complex amplitudes. Both marginal traces are one. This leaves the pointwise upper curve in the interior undetermined. |
| What is the greatest second purity for up to nine orbitals? | [ParticleHole.maximum](Holes/Maximum.lean) characterizes both feasibility and the attained value for every $2\le n\le d\le9$. | Complex Fock space. [At $7/54$](Holes/Attain.lean), four particles on eight or nine orbitals give exactly $84/972$. The proof does not classify all attaining states. |
| Do two stationary branches cross? | [BranchTransfer.physical_crossing](Hessian/PairMatrices.lean) proves a local reversal. [FieldHessian.intrinsic_second](Hessian/Intrinsic.lean) gives the second variation with the actual largest-eigenvalue sum. | **Partial.** The variation assumes a natural frame and a strict gap between the selected and remaining occupations. The fixed continuation interval, full inertia, orbit kernel and local maximum claims need more work. |
| When can a prescribed skew target be attained at a fixed mass? | [PCT.MassTransfer.criterion](Mass/General.lean) and [fixed_target](Mass/Fixed.lean) prove equivalences in arbitrary finite row coordinates. | Real or complex matrices with free unit-strength pairs. Fixed columns form a separate uncoupled group. No claim of four-form realization. |

Here $p_i$ denotes the purity of the trace-one $i$-particle marginal. The fixed-purity problem is still open. The [five-pair certificate](../../Fermion/FreeL/Complex.lean) attains $89/972$ in the paired model. Whether any unrestricted state exceeds that value, or even reaches $91/972$, remains unresolved. The conditional [one-basis result](../../FermionGeometry/Cut16.lean) retains its own hypotheses.

## Reproduce the checks

From the repository root, with the [pinned Lean toolchain](../../lean-toolchain), the repository's [Mathlib setup](../../REPRODUCIBILITY.md) and Python 3.11, run

~~~sh
lake build FermionGeometry ProjectionCompatibility.Blocks ProjectionCompatibility.Completion \
  ProjectionCompatibility.Energy ProjectionCompatibility.Mass \
  FreeL.Regular Proof28.Purity SymCheck.Crossing SymCheck.LocalData
python3 -B research/transfers/verify.py -j 3 --report /tmp/transfer-check.txt
~~~

The second command is required. The extra modules are outside the default Lake targets. Starting with an empty temporary output directory, the [driver](verify.py) builds every Lean file here and the four addendum dependencies `Cascade`, `Sectors`, `Products` and `Bound9256`. It uses the prebuilt repository libraries and Mathlib. Choose `-j 1` to reduce peak memory. Each Lean process uses two threads. The source checks, warnings-as-errors build and joint inventory run locally.

The [inventory](../../verification/Inventory.lean.in) checks every declaration of these modules for dependencies outside `propext`, `Classical.choice` and `Quot.sound`. A separate set of named results gets `#check` and `#print axioms`. Inspect the types as well as the dependency lists. The count of theorem entries includes compiler-generated declarations. An import or output path collision is a failed run. The [workflow](../../.github/workflows/verify.yml) runs the supplement after the independent `FermionGeometry` audit and compares the report from line two onward. The first line identifies the local compiler platform. Use the pinned Lean and Mathlib versions for comparison.

The [24 December run](verification.txt) checked 86 new modules and four addendum dependencies. It covered 1,358 declarations and printed the types and axioms of 159 named results. The only dependencies on axioms were `propext`, `Classical.choice` and `Quot.sound`.

The optional `python3 -B research/transfers/spectrum.py` uses SymPy to reconstruct the 54 rational weights and compare the Lean source. The Lean proof checks the polynomial identity and all sign conditions directly. The search for weights and the choice of thresholds are exploratory.

## Read the arguments

* [The affine inequality and its equality cases](Affine/README.md) and [the unitary representatives](Global/README.md)
* [The global bound, the shared deletion and the spectral certificate](Global/Proof.md) and [leading sectors](Global/Support.md)
* [Particle–hole duality and exact domains](Holes/README.md)
* [The crossing, moving projector and remaining tests](Hessian/README.md)
* [The Pfaffian mass criterion](Mass/README.md)

These are AI-assisted mathematical developments using OpenAI ChatGPT and Codex. The original paper numbering is retained for orientation. A successful kernel check establishes the displayed Lean statements. Identification with the papers' conventions and the mathematical significance of the results remain open to independent review.
