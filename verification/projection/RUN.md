# Local verification record · 23 December 2026

**Inputs.** The source distribution MAAT Pfaffian Profile 1.3 had SHA-256 `77c3744c2a52a10473d419ad2ab772ee2d1e2e95b93cb76fecce0618dc2544a9`. Its 252 manifest entries verified. The 53 retained proof modules match that source collection after normalizing comments, white space and qualified module paths. This revision adds [Obstruction](../../ProjectionCompatibility/Obstruction.lean) and a complete library import. The independent [rebuild guide](../../papers/projection/README.md) is sufficient to repeat the checks. The upstream archive itself is unnecessary.

**Environment.** Lean 4.24.0, release `797c613eb9b6d4ec95db23e3e00af9ac6657f24b`, arm64-apple-darwin23.6.0. Mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. The package check examined revisions and tracked edits in the external Git working trees. Existing compiler and external package objects were reused. Neither initial project output directory contained project Lean objects. The final matrix-only build began afresh after the new dimension theorem was added. It had just one target and no local physics sources. The integrated checkout was updated incrementally for that theorem.

| Test | Result |
|---|---|
| Matrix-only build with two threads | Successful, 203 s. The largest completed child process reported about 4,248 MiB RSS. |
| Isolated audit | Successful, 181 s, about 4,293 MiB maximum child RSS. Both [inventory](inventory.txt) and [type report](types.txt) matched the integrated run byte for byte. |
| Integrated matrix audit | Successful, 187 s, about 4,293 MiB maximum child RSS. |
| Declarations | 55 modules, 774 constants, 653 theorem entries including auxiliaries, 453 named type and axiom pairs. The union contains only `propext`, `Classical.choice` and `Quot.sound`. |
| Adversarial report tests | The checker rejected an omitted primed name, a duplicate report and a synthetic unapproved dependency. All three tests modified text in memory only. |
| Independent calculations | [Exact arithmetic and numerical transcript](controls.txt), CPython 3.11.8. The 144 direct row tests and 1,200 trace tests use distinct methods. The added sphere checks cover 24 exact collisions and 16 quadratic reconstructions. |

A macOS timing wrapper failed on a restricted system counter after the first isolated check had produced its output. The entire isolated audit was rerun successfully with Python process accounting. The numbers above report the largest completed child, not simultaneous memory for an entire process tree. They describe this machine. A local repeat is not a second team's replication. The verification environment does not establish historical priority or accuracy of the prose. In particular Appendix C is a separate analytic result.

The checker also rejects unexpected source forms, mismatched object inventory and project axioms. The [Lean collector](../Inventory.lean.in) visits every constant in the stated modules. The 453 names do not purport to count mathematical claims. The extra audit utilities in the parent directory are shared with other repository targets. Invoke [check.py](check.py) for this target.
