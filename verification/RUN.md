# Local audit record • 22 December 2026

**Inputs.** The baseline was a clean checkout of `22cbc3ac8c60a33e54cf5ab44c8e46e919054bba` matching the remote main reference when inspected. [Pre-intervention record](FROZEN.md). A separate export from Git contained zero project Lean binaries. All 608 listed checksums and the three source digests passed. All 608 passed again after the library build. The new review files and documentation have their own repository inventory. No manuscript or previously tracked proof was changed.

## Observations

| Operation | Local result |
|---|---|
| Fresh [two-target build](build.txt) | 394 project objects, comprising 205 SO modules and their entry point plus 187 Fermion modules and their entry point. Lake reported 7,746 jobs including dependencies. No warning or error reported. |
| [Library environment](libraries-inventory.txt) | 394 module records, 7,398 constants, 5,855 theorem entries including generated declarations. The union of dependencies was propext, Classical.choice and Quot.sound. |
| [Library types](libraries-types.txt) | 1,013 distinct types requested from the two audit lists. The 806 original-library queries include extensions beyond Theorem 1. The 207 fermion queries include the paired extension. |
| [Standalone inventory](addendum-inventory.txt) and [types](addendum-types.txt) | Eight modules, 54 constants, 46 theorem entries, 21 named reports. Same three foundations. The geometric inputs to scalar_cap remain in its type. |
| [Separate review contract](contract.txt) and [benchmark](benchmark.txt) | 15 and 4 axiom queries respectively. The former includes the stronger local result. The latter exhibits the strict-decimal failure and the distinct point and ray tests. |
| [Minimal review kit](kit-build.txt) | Fresh second compilation of 79 original proof modules and a trimmed root. All 15 checks passed. The exported archive was extracted and the tested inputs compared byte for byte. |
| Additional direct computation | `lake env lean tools/Direct.lean` exited successfully for the six raw totals. This slow control is separate from the table-based proof. |
| [Independent controls](controls.txt) | Integer matrix and exterior checks, three complete Hessian matrices, determinant, page 6 bound and a negative ray value passed. |
| Source and dependency controls | All 410 original Lean sources, two additional Lean files and the driver template were scanned. No flagged declaration, placeholder or evaluation bypass was found. All nine package heads matched the lock and tracked dependency files were clean. |

The constant counts include helper declarations and do not represent a count of scientific results. The source scan supplements the kernel dependency traversal. The latter covers the libraries and standalone addendum modules. The review entry points and auxiliary tools are also compiled separately. The audit does not verify the compiler, kernel implementation or Mathlib from foundational source.

**Negative controls.** In an isolated temporary project the collector rejected both a direct synthetic assumption and a dependency on that assumption in a different module. The report checker rejected a deleted entry, a duplicate, a renamed declaration and an extra dependency. A changed kit input failed before compilation. None of the deliberately invalid inputs is part of this checkout.

## Comparisons with historical output

Seven files matched byte for byte after running the corresponding Lean entry points from the fresh project. The 16 affine and three residual queries overlap the main lists.

| Recompiled input | Unmodified reference |
|---|---|
| tools/Audit.lean | [806 reports](../logs/axioms.txt) |
| tools/Statements.lean | [Definitions and statements](../logs/statements.txt) |
| tools/PurityAudit.lean | [207 reports](../logs/purity-axioms.txt) |
| tools/FreeLStatements.lean | [Free occupation](../logs/purity-free-types.txt) |
| tools/Proof28Statements.lean | [Phase and spectrum](../logs/purity-proof28-types.txt) |
| tools/Residual.lean | [Residual tests](../logs/residual.txt) |
| papers/affine/Audit.lean | [Affine audit](../logs/affine-audit.txt) |

## External calculations

The original v1.1 supplement passed its checksum and reproduction program in a temporary copy. It reported agreement of the arcs and four model rows. This included numerical comparisons with tolerances. The independent character calculation and integer comparisons passed. Reproduction used the supplement pins including torch 2.10.0, threadpoolctl 3.6.0 and ReportLab 4.5.1.

The [documented command list](../REPRODUCIBILITY.md) also passed the 23-file SO generator comparison, the benchmark arithmetic, Cayley coordinate and exact checks, channel ranks, spin tests, transfer and conditions 6–12 checks, and fermion tests. The 28-square regeneration, table comparison, affine regressions, addendum generator, witnesses, crossing and 64-block window checks ran in scratch directories. The two interval routes share a block formula. Search output and approximate Hessian regressions are not inputs to the main theorem. The wider optional optimizer searches and PDF regeneration were outside this run.

## Toolchain and provenance

The host used arm64-apple-darwin23.6.0, Elan 4.5.0, Lean 4.24.0 release commit `797c613eb9b6d4ec95db23e3e00af9ac6657f24b`, Lake 5.0.0-src+797c613 and CPython 3.11.8. The two-library build used six Lean threads. The kit build used three. Both reused the external packages and compiler, with separate empty project output directories. Numerical dependencies included NumPy 2.4.6, SciPy 1.17.1, SymPy 1.14.0 and mpmath 1.3.0.

| Dependency | Git revision |
|---|---|
| mathlib | `f897ebcf72cd16f89ab4577d0c826cd14afaafc7` |
| plausible | `dfd06ebfe8d0e8fa7faba9cb5e5a2e74e7bd2805` |
| LeanSearchClient | `99657ad92e23804e279f77ea6dbdeebaa1317b98` |
| importGraph | `d768126816be17600904726ca7976b185786e6b9` |
| proofwidgets | `556caed0eadb7901e068131d1be208dd907d07a2` |
| aesop | `725ac8cd67acd70a7beaf47c3725e23484c1ef50` |
| Qq | `dea6a3361fa36d5a13f87333dc506ada582e025c` |
| batteries | `8da40b72fece29b7d3fe3d768bac4c8910ce9bee` |
| Cli | `91c18fa62838ad0ab7384c03c9684d99d306e1da` |

* Dependency manifest SHA-256 `65eb7c4054e9b4a55e9942a77024efe950ae804d6f9c7869bb2c0524fe8a26c6`.
* Local kit MAAT_SO10_Theorem1_Review.zip, 90 entries, 387,525 bytes, SHA-256 `0b5134f8ff3d034c0c2add31d803c29ea9b68e0de99dbaa41d9e767deb50a2a9`. The archive contains source and instructions. The Git branch carries the generator. Compression library versions may change ZIP bytes. Compare the internal manifest as well.
* The GitHub workflow was parsed and its shell steps syntax-checked locally. No remote workflow run, independent replica or external peer review is claimed.
