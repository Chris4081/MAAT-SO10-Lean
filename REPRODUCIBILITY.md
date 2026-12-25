# Reproduce the review

## Full tangent and unrestricted bound · 25 December 2026

For the [proof guide](research/tangent/GUIDE.md), start at the repository root. The first command checks the [source map](research/tangent/sources.txt) and import graph without running Lean. For the second, use Lean 4.24.0 and first prepare the pinned dependencies with `lake exe cache get`. The [driver](research/tangent/verify.py) defaults to `.lake/packages`.

~~~sh
python3 -B research/tangent/verify.py --plan
python3 -B research/tangent/verify.py -j 2
~~~

The full run compiles 697 modules (446 new and 251 shared) into a fresh temporary directory. It checks declarations, compares 20 selected theorem types and axiom lists with the [transcript](research/tangent/audit/statements.txt) and runs the kernel replay. The source plan alone cannot establish that a theorem compiles.

For the [external checks](research/tangent/checks/README.md), use a separate Python 3.11 virtual environment with assertions enabled.

~~~sh
python3 -m pip install -r research/tangent/checks/requirements.txt
python3 -B research/tangent/checks/run.py
~~~

The two coefficient calculations provide external evidence for `FT.Entries` in the local estimate. The unrestricted [`Seven.tensorMaximumTight`](research/tangent/Seven/GlobalBound.lean) needs no such assumption.

## SO(10) convention checks · 25 December 2026

Use a full checkout for the [additional checks](verification/CONVENTIONS.md). They leave the historical 79-module kit intact. After building `MAATSO10.Paper` and `MAATSO10.Fourth`, the [review driver](verification/check_conventions.py) checks both review files against the printed types and axiom lists. It also checks every declaration in their local dependency closure. The independent integer and signed coordinate checks require only the Python standard library.

## Transfer supplement · 24 December 2026

The [supplement guide](research/transfers/README.md) and [statement transcript](research/transfers/verification.txt) cover a separate build. From the repository root run `lake build MAATSO10 FermionPurity ProjectionCompatibility FermionGeometry` and then `python3 -B research/transfers/verify.py --report /tmp/transfer-check.txt`. This rebuilds the supplement, four addendum dependencies and three earlier scalar modules in temporary storage.

For a fresh build of **all local dependencies** of the supplement, use the matching external package cache and run

~~~sh
python3 -B research/transfers/verify.py --packages .lake/packages -j 3 \
  --report /tmp/transfer-check.txt --full-report /tmp/transfer-full.txt
~~~

Compare the two reports with [the supplement inventory](research/transfers/verification.txt) and [the full dependency inventory](research/transfers/verification-full.txt). The [ZIP quick start](README.md#verify-the-new-purity-bounds) compares the full report without requiring repository history. Only the first line identifies the compiler platform.

This mode checks the pinned package revisions and their tracked files. It excludes the repository's existing project objects from the Lean search path. To see the complete source list use `--list-sources`. For independent checks, `python3 -B research/transfers/Joint/check_traces.py` uses the standard library. The reconstructions `python3 -B research/transfers/spectrum.py` and `python3 -B research/transfers/Range91/reconstruct.py` need SymPy.

**Scope.** The original proof inputs are from `22cbc3ac8c60a33e54cf5ab44c8e46e919054bba`. This review revision adds checks and documentation. Use a checkout containing this guide. A checkout of the baseline by itself lacks the new checks. [Run record](verification/RUN.md) · [Theorem crosswalk](PAPER_LEAN_CROSSWALK.md) · [Trust and limitations](AI_TRANSPARENCY.md).

## Four-fermion geometry only · 24 December 2026

The [geometry guide](verification/geometry/RUN.md) gives the commands for the independent target `FermionGeometry`. It includes a declaration audit, the actual types for the one-cut theorem and separate exact controls. The 22 December scalar calculations retain their own build.

## Projection geometry only · 23 December 2026

The [independent verification guide](papers/projection/README.md) covers the matrix library, paper, figures, exact examples and seeded tests. It does not require the SO(10) or fermion targets. A reduced review archive has its own manifest. The following full-repository checks apply to a complete Git checkout.

## Short route for a mathematician

Use the separately supplied Theorem 1 archive or create it from a review checkout with the baseline commit in its Git history. The builder checks original inputs against that commit. It writes the archive outside the checkout.

```sh
python3 verification/kit.py ../MAAT_SO10_Theorem1_Review.zip
unzip ../MAAT_SO10_Theorem1_Review.zip -d ../isolated-proof
cd ../isolated-proof/SO10-Review
sha256sum -c SHA256SUMS
lake exe cache get
python3 verify.py
```

With a supplied archive start at extraction. On macOS replace `sha256sum` with `shasum -a 256`. Use a new destination. The [kit guide](verification/KIT.md) explains the 15 reports. The kit contains the unchanged paper, the 79-module local dependency closure and a small Lean entry point. It excludes later research targets, build products, user files and external dependencies. Network access or a separately prepared toolchain and Mathlib installation are required. No Git history is needed to verify the extracted kit.

## Full source rebuild

Use Git, a POSIX shell, Python 3, Elan and sufficient space for Lean and Mathlib. The recorded local run used Python 3.11.8. The review driver requires Python 3.9 or newer. From a full review checkout, choose an unused directory, record the revision and export only tracked sources.

```sh
set -eu
git rev-parse HEAD
python3 -B verification/tracked.py
work=$(mktemp -d)
git archive HEAD -o "$work/input.tar"
mkdir "$work/source"
tar -xf "$work/input.tar" -C "$work/source"
cd "$work/source"
unset LEAN_PATH LEAN_SRC_PATH PYTHONOPTIMIZE
test ! -e .lake
test -z "$(find . -name '*.olean' -print -quit)"
sha256sum -c SHA256SUMS
sha256sum -c docs/paper.sha256
lean --version
lake --version
lake exe cache get
export LEAN_NUM_THREADS=2
python3 verification/ci_build.py MAATSO10.Exact MAATSO10.TableA MAATSO10.TableB MAATSO10.TableC MAATSO10.TableD MAATSO10.TableRef
python3 verification/ci_build.py MAATSO10
python3 verification/ci_build.py Purity.Rest Purity.Yang Purity.Minus Purity.Trial Upper96.Candidate
python3 verification/ci_build.py Upper96.Stationary FermionPurity
python3 -B verification/ci_build.py ProjectionCompatibility
python3 -B verification/projection/check.py "$work/geometry"
diff -u verification/projection/types.txt "$work/geometry/types.txt"
python3 -B verification/ci_build.py FermionGeometry
python3 -B verification/geometry/check.py "$work/fermion-geometry"
diff -u verification/geometry/types.txt "$work/fermion-geometry/types.txt"
diff -u verification/geometry/statements.txt "$work/fermion-geometry/statements.txt"
python3 -B verification/review.py "$work/reports"
python3 -B research/purity/verify.py --jobs 2
python3 -B research/transfers/verify.py -j 2 --report "$work/transfers.txt"
tail -n +2 research/transfers/verification.txt > "$work/expected-transfers.txt"
tail -n +2 "$work/transfers.txt" > "$work/actual-transfers.txt"
diff -u "$work/expected-transfers.txt" "$work/actual-transfers.txt"
python3 -B research/tangent/verify.py -j 2
python3 -B verification/ci_build.py --direct
lake env python3 -B verification/check_conventions.py
python3 -B verification/controls.py > "$work/controls.txt"
diff -u verification/controls.txt "$work/controls.txt"
python3 -B tools/cayley_coordinates.py > "$work/cayley.txt"
diff -u logs/cayley_coordinates.txt "$work/cayley.txt"
python3 -B tools/check_audit.py
python3 -B tools/check_purity.py
sha256sum -c SHA256SUMS
```

Use a temporary source copy even if a working tree already exists. Never copy a previous project build. The local run reused only the external package directory under `.lake/packages` with pinned revisions and clean tracked content. No project library path was inherited. Downloading Mathlib's external cache is optional. If omitting it, allow time to build dependencies. Do not update the manifest. The driver requires Git-backed dependency directories so it can inspect each revision. The standard target alone omits all three optional libraries. The old `tools/check.sh` refreshes tracked logs. This route writes reports to a separate directory.

The matrix driver traverses all 55 matrix modules separately. The original review driver checks the two physics inventories, compares selected regenerated texts to the archived reports, runs supplementary entry points and builds the eight standalone addendum modules in a temporary directory. It asks for every selected type and traverses **all** imported project constants in [the generated driver](verification/Inventory.lean.in) via Lean's own axiom collector, sharing a visited set. The union includes auxiliary declarations. These counts are not counts of independent mathematical theorems. The [independent direct check](verification/DirectFiltered.lean) recomputes all six integer totals using only the coordinate definitions. The original paper proof uses checked sparse tables.

The inventory is intentionally fixed to this snapshot. A mismatch in source count, printed output or lockfile requires investigation. Read the actual statement before interpreting a successful check. If local formatting differs, keep both files and inspect the diff. Do not repair a failure by overwriting the old log.

The [22 December purity calculations](research/purity/README.md) use a separate temporary build. They add 91 modules and 276 named axiom queries outside the library and addendum inventories. The driver admits only the pinned external packages, the compiler and fresh local objects on its search path. It checks every imported declaration of these 91 modules for additional axioms. On a smaller machine omit `--jobs 2` to run serially.

## External finite checks and numerical comparisons

Use an isolated virtual environment. The full sequence below includes supplemental computations outside Lean. It does not rerun every exploratory optimizer. The Python scripts rely on assertions. Run them with optimization disabled.

```sh
python3 -m venv "$work/venv"
. "$work/venv/bin/activate"
python -m pip install -r Fermion/requirements.txt
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
python -B research/transfers/Joint/check_traces.py
python -B research/transfers/Range91/reconstruct.py
python3 -B research/tangent/checks/run.py
python -B verification/projection/controls.py
python -B verification/projection/rectangular.py
python -B tools/regenerate.py
for tool in benchmark cayley_coordinates cayley_exact spin_check check_channel_ranks \
  check_transfer check_six check_seven check_ninth check_tenth check_eleventh \
  check_twelfth check_fermion
do
  python -B "tools/$tool.py"
done
python -B Fermion/FreeL/reproduce.py
python -B Fermion/reproduce.py
python -B Fermion/Window/window_inertia.py
python -B papers/check_tables.py
python -B papers/affine/verify.py
python -B papers/addendum/verification/audit.py
python -B papers/addendum/verification/witnesses.py
python -B papers/addendum/verification/verify.py --repo .
python -B research/purity/reproduce.py --fields
```

To repeat the v1.1 computational supplement separately, install its own requirements. The following commands assume the project root and the same temporary workspace.

```sh
unzip sources/Krieg_SO10_Supplement_v1.1_2026.zip -d "$work/paper"
cd "$work/paper/Krieg_SO10_v1.1"
python -m pip install -r requirements.txt
python -B reproduce.py
```

The supplement compares its Weyl and integer report exactly, and toleranced scalar results via the comparison code in reproduce.py. The fermion scripts separately use rational identities, interval bounds and numerical regression checks. See [the certificate inventory](VERIFICATION_STATUS.md#certificate-inventory).

## Versions and automation

[lean-toolchain](lean-toolchain) selects Lean 4.24.0. [lake-manifest.json](lake-manifest.json) pins Mathlib and eight further Git dependencies. Their hashes appear in the [run record](verification/RUN.md). The [workflow](.github/workflows/verify.yml) uses the commit for [actions/checkout v6.0.2](https://github.com/actions/checkout/releases/tag/v6.0.2) and the hashed Linux installer from [Elan v4.1.2](https://github.com/leanprover/elan/releases/tag/v4.1.2). The Elan installer version is independent of the selected Lean compiler.

### Hosted verification

The workflow defines five Lean jobs and one separate `calculations` job for external computations. All start with clean checkouts and read-only permissions. Each checks both the manifest inventory and the file hashes. Only locked external packages can use the Mathlib cache. No project object crosses between jobs. The four earlier Lean jobs allow 240 minutes each. `FermionTangent` allows 350 minutes. There is no concurrency cancellation rule. Matrix fail-fast is disabled. A failure still fails the workflow.

* **MAATSO10** compiles all 206 modules and checks 806 archived queries, both review files (15 and 19 queries) and the separate 82-module inventory. The six raw totals have a separate low-memory proof.
* **FermionPurity** compiles the 188 fermion modules and the required SO(10) modules. It completes the original 394-module inventory for the combined audit, rebuilds the eight addendum files and the 91 standalone modules and checks generated addendum inputs. In a combined local build the review driver accepts either or both independent libraries only when each loaded library has its complete object set. Each is audited separately.
* **ProjectionCompatibility** builds only the matrix library, checks the complete declaration inventory, compares 453 named types and axiom lists to the checked transcript, and requires the original source restrictions. No physics target precedes it.
* **FermionGeometry** builds its own 69 modules with warnings treated as errors, checks every declaration, compares 504 theorem types and axiom lists to the reference, and compares a separate selection of definitions and statements. The library itself shares no project imports with the other libraries. After this independent audit, the same job builds the extra dependencies of the [transfer supplement](research/transfers/README.md), rebuilds the 135 modules with two concurrent Lean processes and compares all but the platform line of the report.
* **FermionTangent** uses the [standalone driver](research/tangent/verify.py) to rebuild all 697 modules with up to two concurrent Lean processes and replay the proof inventory.
* **Independent certificates and numerical controls** allows 90 minutes and includes the [tangent checks](research/tangent/checks/run.py). It installs the pinned Python dependencies, checks the integer, rational and interval examples, and runs seeded numerical tests separately from the Lean proofs. The new examples cover the sparse family and the obstruction to placing every state in the mass region. Its output cannot discharge a Lean hypothesis.

The sequential driver records elapsed time, the high-water mark of finished child processes and available Linux cgroup counters. GNU time also reports resource use for the matrix audit and numerical scripts. None of these settings guarantees completion on every runner. The workflow does not publish artifacts or modify a remote branch.

### Six independent integer checks

The [dense reference](tools/Direct.lean) remains unchanged. It can be run separately with `lake env lean tools/Direct.lean` on a machine with sufficient memory. Hosted CI uses `python3 verification/ci_build.py --direct`. This compiles [DirectFiltered.lean](verification/DirectFiltered.lean) with one worker. For arbitrary integer coefficients and ordered pairs, Lean proves that deleting terms with zero first factor preserves the entire inner sum. The two higher moments use this identity before kernel reduction. The norm calculation is unchanged. No precomputed rows or assumed numerical equalities enter the calculation.

The driver compares all six theorem headers with the dense reference, checks the exact queried names and rejects unapproved dependencies. The results are `(336, 1344, 9408)` and `(24, 0, 96)`. The hosted check covers these statements with new proof terms for four of them. A hosted pass does not certify execution of the original high-memory proof terms.

### Diagnosing an interrupted build

The first two [hosted attempts](https://github.com/Chris4081/MAAT-SO10-Lean/actions/runs/51160709315) at `83a374b` ended with code 143 after a successful `BridgeCheck.Bounds` message. The second log mentioned runner shutdown. Neither log establishes its cause. The [build driver](verification/ci_build.py) now runs large reductions sequentially, with two Lean workers requested for the build. Lake may still compile dependencies in parallel within a target. A failed target stops its job.

At target boundaries and every 15 seconds, the driver logs free disk space, available host memory and readable Linux cgroup memory counters. The cgroup may include other processes. The largest completed child RSS is a high-water mark over one driver invocation. It does not measure simultaneous memory use. A shutdown may prevent the final sample. Keep the last samples and the runner diagnostics when reporting a failure. The runner image, downloads and cache remain external trust inputs. A successful hosted run of this revision and independent reproduction remain unconfirmed.

**Local observations, 22 December 2026.** On macOS arm64 with Lean 4.24.0, simultaneous builds of `Purity.Rest` and `Purity.Yang` reached 17,442,880 KiB (16.63 GiB) summed resident set size in a one-second sampling experiment. Summed RSS can count shared pages twice. In separate two-worker builds their individual high-water marks were about 8.0 and 8.6 GiB. Two runs of the dense six-total check reached 37.96 and 38.31 GiB. The filtered check reached about 6.9 GiB. The latter comparison changes both the proof strategy and parallelism. No memory measurements were available for the two hosted Linux attempts.

## Integration run · 23 December 2026

The physics libraries were rebuilt with empty initial project output and the locked external packages. The 14 serial Lake stages took approximately 1,837 seconds in total on the local Mac with five Lean threads. The largest completed child reported 8,969.9 MiB RSS. The six filtered direct reductions took 112 seconds with one worker and 7,013.9 MiB maximum child RSS. These are local observations. The hosted jobs use a lower Lake worker count and have not yet been run on this revision.

The joint checker passed for 394 modules, 7,398 constants, 5,855 theorem entries and 1,013 distinct named types. Both sets of named dependency reports (806 and 207) and the saved statement outputs matched. The eight isolated addendum modules had 21 named queries. Separately, the 91 purity modules passed with 276 named queries, and the external calculations and field tests passed. The [matrix run](verification/projection/RUN.md) records two builds, including an isolated source build, followed by the same inventory and 453 named results.

The original 90-file SO(10) review kit reproduced the SHA-256 recorded in [the earlier run](verification/RUN.md). Its generator accepts the exact additional matrix target in the full configuration but exports only the original baseline configuration for the kit.
