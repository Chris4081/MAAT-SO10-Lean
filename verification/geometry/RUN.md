# Reproduce the four-fermion geometry results

**24 December 2026 · Lean 4.24.0 and Mathlib v4.24.0** · [Theorem guide](../../FermionGeometry/README.md) · [Deutsch](../../FermionGeometry/README.de.md) · [Workflow](../../.github/workflows/verify.yml)

## Lean verification

Run the following from the root of a clean Git checkout with Git, Elan and Python 3 installed. On macOS use `shasum -a 256` in place of `sha256sum`. Only the external packages in [the locked manifest](../../lake-manifest.json) may be taken from cache.

~~~sh
set -eu
python3 -B verification/tracked.py
sha256sum -c SHA256SUMS
lake exe cache get
export LEAN_NUM_THREADS=2
python3 -B verification/ci_build.py FermionGeometry
reports=$(mktemp -d)
python3 -B verification/geometry/check.py "$reports"
diff -u verification/geometry/types.txt "$reports/types.txt"
diff -u verification/geometry/statements.txt "$reports/statements.txt"
~~~

The [umbrella](../../FermionGeometry.lean) imports all 68 source modules, including the independent CAR lemmas. Lake treats warnings in this target as errors. No other project library is required. [The driver](check.py) checks imports, source restrictions, object names, package revisions and tracked dependency changes. It asks [Lean's axiom collector](../Inventory.lean.in) to visit every imported project declaration, including helper declarations. For each public `theorem` it also issues `#check` and `#print axioms`. The second pass can take several minutes without progress output.

| Evidence | Local result |
|---|---|
| [Declaration inventory](inventory.txt) | 69 modules including the umbrella, 1,051 constants, 818 theorem entries including automatically generated entries |
| [Named declarations](types.txt) | 504 distinct theorem types and axiom lists. These include 113 elementary evaluations in [Enum16](../../FermionGeometry/Enum16.lean). |
| [Definitions and key conclusions](statements.txt) | Generated separately by [Statements.lean](Statements.lean) for comparison with the mathematical text. |
| Axiom union | `propext`, `Classical.choice` and `Quot.sound` |

The local library build began with empty project output on macOS arm64. It reused only the local compiler and locked external dependencies, with the latter checked for tracked changes. The compiler, dependency cache, mathematical definitions and correspondence to the intended problem remain review inputs. The declaration counts measure audit coverage. A local pass gives no independent replication or hosted result.

## Separate mathematical checks

The following programs do not feed a value into any Lean proof. Use a virtual environment with SymPy 1.14.0 for the first. The second uses only the Python standard library. The recorded environment was CPython 3.11.8.

~~~sh
python3 -B -I verification/geometry/verify_witness.py
python3 -B -I verification/geometry/cut_obstruction.py
~~~

### Is the region nonempty?

[The witness](witness.py) uses 13 specified real amplitudes. The string `123456789X` denotes the ten orbitals in increasing order, with `X` the last one. Put $b=0.1694$ and $s\in[b/120,b/104]$. The remaining parameter is the nonnegative square root of $b-104s$. The five sector masses equal the center values throughout. Every two monomials of $C$ intersect, so $C^2=0$ and $K=0$. With $T=4\gamma_1$ the coordinate calculation gives

$$
\mathrm{tr}(T^2)=64s^2-\frac{5869444}{136875}s+\frac{41074072111103}{19184400000000}
-\frac{114009}{45625}\sqrt{\frac{421s}{240000}} .
$$

[The second implementation](verify_witness.py) uses the same input amplitudes and expands all 24 permutations per monomial. It checks both partial traces and reconstructs the exterior square separately. The endpoint margins for $56/27$ are strictly positive in the indicated directions. The polynomial part decreases and the subtracted radical increases, so the target occurs exactly once. At that parameter $64.32<972p_2<64.35$. See the [symbolic log](witness.txt). [Witness15.existence](../../FermionGeometry/Witness15.lean) proves existence and scalar bounds from the formulas. The explicit evaluation of this family and its uniqueness proof are outside Lean.

### Does every state at the target purity admit a suitable split?

**No.** In zero-based notation consider

$$
\psi=\sqrt{4/9}\,e_{0123}+\sqrt{3/9}\,e_{0456}+\sqrt{2/9}\,e_{0789}.
$$

Every pair of distinct monomials shares only orbital 0. No two share a traced pair or triple. The reduced operators are diagonal in the increasing exterior bases. The natural occupations of $T=4\gamma_1$ are one copy of 1 and three copies each of $4/9,3/9,2/9$. Thus $16p_1=1+3(16+9+4)/81=56/27$. The two-particle weights give $p_2=(16+9+4)/(81\cdot6)=58/972$.

For any rank-four orthogonal projection $P$ in the complex orbital space, the diagonal entries $q_i$ in that eigenbasis are in $[0,1]$ and sum to four. Consequently

$$
\mathrm{tr}(PT)\le q_0+\frac49(4-q_0)\le\frac73.
$$

The same expected occupation in the proposed split is $4a+3b+2c+d=4-(b+2c+3d+4e)$. The five mass ceilings in [Cut16.InBox](../../FermionGeometry/Cut16.lean) therefore require at least $2.5156$. The exact gap is $1367/7500$. [The rational check](cut_obstruction.py) verifies the occupations and both endpoints, with [output here](obstruction.txt). The projector argument is analytic. It rules out a coverage claim for all states, while the example itself lies far below the target of 91.
