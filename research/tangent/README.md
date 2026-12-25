# Four fermions in ten orbitals · 25 December 2026

[Deutsch](README.de.md) · [Proof guide](GUIDE.md) · [Checked theorem statements](audit/statements.txt) · [Local audit and proof boundaries](audit/README.md) · [Repository overview](../../README.md)

How much information about a pair survives when we trace out two of the four fermions? Write $p_j=\mathrm{tr}(\gamma_j^2)$, with trace-one marginals. At fixed $p_1=7/54$, let $q=972p_2$. For normalized pure states in ten orbitals, **Lean proves**

$$
89\le\max q<90.69808.
$$

A paired state attains the lower endpoint. The strict upper bound covers all 210 complex amplitudes. **Whether any state reaches 90, or even exceeds 89, is open.** The papers in the repository retain their original dates and statements.

## Read the result at three levels

1. **Theorem.** [`Seven.tensorMaximumTight`](Seven/GlobalBound.lean) quantifies over normalized alternating tensors. [Its printed type](audit/statements.txt) gives the maximum of $p_2$ itself, so both endpoints are divided by 972. `Seven.tracesTight` uses density matrices directly.
2. **Method.** The [proof guide](GUIDE.md) follows the spectral and projection bounds from 91.5475 through 91 and 90.7 to 90.69808. It also explains the reference spectrum, unitary orbit, support restrictions and common second-order condition.
3. **Boundary of the formal proof.** [`FT.tensor_test`](proof/TTest.lean) gives a necessary tangent test. The additional [local stability theorem](proof/TConclusion.lean) assumes `FT.Entries`. The [44,310 exact comparisons](checks/README.md) support this hypothesis externally. The unrestricted bound above requires no such hypothesis.

## Run the checks

From the repository root with Git, Elan and Python 3.11, start with the source map. This command uses only the Python standard library and does not check proofs.

```sh
python3 -B research/tangent/verify.py --plan
```

For the mathematical verification, use the repository's Lean 4.24.0 toolchain and locked dependencies.

```sh
lake exe cache get
python3 -B research/tangent/verify.py -j 2
```

The [verifier](verify.py) reads one path per module from [sources.txt](sources.txt). The 446 additions share 251 existing sources. Several older supplements use identical file names for different modules. The map selects the intended source explicitly. Compiled output goes into a temporary directory, with only the pinned external packages on its dependency path. Use `-j 1` to reduce peak memory.

After compilation, the verifier checks the axiom dependencies of every declaration and compares [20 queries](audit/Statements.lean) with the stored text. [Kernel replay](audit/Replay.lean) then reconstructs the logical declarations starting from the external imports. A reference inventory contains 9,590 entries including 8,019 theorem entries. Replay checks 9,530 unique declarations after setting aside 11 compiler recursion helpers, merging 48 duplicate entries and checking one declaration already present in the external imports. These are counts of Lean declarations, including generated ones. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

For the [separate calculations](checks/README.md), use a Python virtual environment.

```sh
python3 -m pip install -r research/tangent/checks/requirements.txt
python3 -B research/tangent/checks/run.py
```

The workflow runs the Lean chain as `FermionTangent` and the external checks in `calculations`. See [reproducibility](../../REPRODUCIBILITY.md), [open problems](../../OPEN_PROBLEMS.md) and [AI disclosure](../../AI_TRANSPARENCY.md).
