# Reproduce the review

**Scope.** The original proof inputs are from `22cbc3ac8c60a33e54cf5ab44c8e46e919054bba`. This review revision adds checks and documentation. Use a checkout containing this guide. A checkout of the baseline by itself lacks the new checks. [Run record](verification/RUN.md) · [Theorem crosswalk](PAPER_LEAN_CROSSWALK.md) · [Trust and limitations](AI_TRANSPARENCY.md).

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
python3 -B verification/review.py "$work/reports"
python3 -B research/purity/verify.py --jobs 2
python3 -B verification/ci_build.py --direct
python3 -B verification/controls.py
python3 -B tools/check_audit.py
python3 -B tools/check_purity.py
sha256sum -c SHA256SUMS
```

Use a temporary source copy even if a working tree already exists. Never copy a previous project build. The local run reused only the external package directory under `.lake/packages` with pinned revisions and clean tracked content. No project library path was inherited. Downloading Mathlib's external cache is optional. If omitting it, allow time to build dependencies. Do not update the manifest. The driver requires Git-backed dependency directories so it can inspect each revision. The standard target alone does not include FermionPurity. The old `tools/check.sh` refreshes tracked logs. This route writes reports to a separate directory.

The driver checks the two library inventories, compares selected regenerated texts to the archived reports, runs supplementary entry points and builds the eight standalone addendum modules in a temporary directory. It asks for every selected type and traverses **all** imported project constants in [the generated driver](verification/Inventory.lean.in) via Lean's own axiom collector, sharing a visited set. The union includes auxiliary declarations. These counts are not counts of independent mathematical theorems. The [independent direct check](verification/DirectFiltered.lean) recomputes all six integer totals using only the coordinate definitions. The original paper proof uses checked sparse tables.

The inventory is intentionally fixed to this snapshot. A mismatch in source count, printed output or lockfile requires investigation. Read the actual statement before interpreting a successful check. If local formatting differs, keep both files and inspect the diff. Do not repair a failure by overwriting the old log.

The [22 December purity calculations](research/purity/README.md) use a separate temporary build. They add 91 modules and 276 named axiom queries outside the library and addendum inventories. The driver admits only the pinned external packages, the compiler and fresh local objects on its search path. It checks every imported declaration of these 91 modules for additional axioms. On a smaller machine omit `--jobs 2` to run serially.

## External finite checks and numerical comparisons

Use an isolated virtual environment. The full sequence below includes supplemental computations outside Lean. It does not rerun every exploratory optimizer. The Python scripts rely on assertions. Run them with optimization disabled.

```sh
python3 -m venv "$work/venv"
. "$work/venv/bin/activate"
python -m pip install -r Fermion/requirements.txt
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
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

The workflow creates two independent jobs with read-only repository permissions. Each starts from a fresh checkout and verifies its inputs. Only the pinned external dependencies may use a binary cache. No project build products are transferred between runners. Both jobs must pass. Each has a 240-minute timeout. There is no concurrency cancellation rule, and matrix fail-fast is disabled so that one failure leaves the other job running.

* **MAATSO10** compiles all 206 modules, checks the review contract and compares the 806 live axiom reports with the archive. It also proves the six raw totals using the lower-memory calculation below.
* **FermionPurity** compiles all 188 fermion modules and their 190 SO(10) dependencies. It then builds the remaining 16 SO(10) modules for the unchanged [combined audit](verification/review.py). That audit checks the complete set of 394 project objects, both libraries together, the additional eight modules, types, axiom dependencies and saved reports. The same job runs the 91-module check independently, then reproduces the selected external certificates and field tests.

Rebuilding shared inputs costs extra CPU time and gives each job independent source provenance. The local commands above use a single clean directory to avoid that duplication. Both paths run the same proof checks. The original PyTorch calculations and full window run are separate optional commands. There is no publishing step.

### Six independent integer checks

The [dense reference](tools/Direct.lean) remains unchanged. It can be run separately with `lake env lean tools/Direct.lean` on a machine with sufficient memory. Hosted CI uses `python3 verification/ci_build.py --direct`. This compiles [DirectFiltered.lean](verification/DirectFiltered.lean) with one worker. For arbitrary integer coefficients and ordered pairs, Lean proves that deleting terms with zero first factor preserves the entire inner sum. The two higher moments use this identity before kernel reduction. The norm calculation is unchanged. No precomputed rows or assumed numerical equalities enter the calculation.

The driver compares all six theorem headers with the dense reference, checks the exact queried names and rejects unapproved dependencies. The results are `(336, 1344, 9408)` and `(24, 0, 96)`. The hosted check covers these statements with new proof terms for four of them. A hosted pass does not certify execution of the original high-memory proof terms.

### Diagnosing an interrupted build

The first two [hosted attempts](https://github.com/Chris4081/MAAT-SO10-Lean/actions/runs/51160709315) at `83a374b` ended with code 143 after a successful `BridgeCheck.Bounds` message. The second log mentioned runner shutdown. Neither log establishes its cause. The [build driver](verification/ci_build.py) now runs large reductions sequentially, with two Lean workers requested for the build. Lake may still compile dependencies in parallel within a target. A failed target stops its job.

At target boundaries and every 15 seconds, the driver logs free disk space, available host memory and readable Linux cgroup memory counters. The cgroup may include other processes. The largest completed child RSS is a high-water mark over one driver invocation. It does not measure simultaneous memory use. A shutdown may prevent the final sample. Keep the last samples and the runner diagnostics when reporting a failure. The runner image, downloads and cache remain external trust inputs. A successful hosted run of this revision and independent reproduction remain unconfirmed.

**Local observations, 22 December 2026.** On macOS arm64 with Lean 4.24.0, simultaneous builds of `Purity.Rest` and `Purity.Yang` reached 17,442,880 KiB (16.63 GiB) summed resident set size in a one-second sampling experiment. Summed RSS can count shared pages twice. In separate two-worker builds their individual high-water marks were about 8.0 and 8.6 GiB. Two runs of the dense six-total check reached 37.96 and 38.31 GiB. The filtered check reached about 6.9 GiB. The latter comparison changes both the proof strategy and parallelism. No memory measurements were available for the two hosted Linux attempts.
