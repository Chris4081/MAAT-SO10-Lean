# Reviewing the proof boundary

[Proof guide](../GUIDE.md) · [Source map](../sources.txt) · [Exact Lean output](statements.txt) · [Kernel transcript](replay.txt)

## Where to start

Run `python3 -B research/tangent/verify.py --plan` from the repository root. This traces the source imports, including the entry module itself. The numbers below are counts for this revision. Individual modules can occur in more than one row.

| Entry module | Module count | What to look for in the printed theorem |
|---|---:|---|
| [Seven.GlobalBound](../Seven/GlobalBound.lean) | 243 | `Seven.tensorMaximumTight` asserts existence of a greatest value among normalized alternating tensors with one-particle purity $7/54$. Its strict upper endpoint is $90.69808/972$. |
| [TTest](../proof/TTest.lean) | 633 | `FT.tensor_test` assumes a maximizer and gives a single multiplier that works for every unitary change of basis. |
| [TConclusion](../proof/TConclusion.lean) | 640 | `FT.tensor_near` requires `FT.Entries`. The bounds for the distance to the reference orbit use this premise. |

Only the third import graph includes [TBridge](../proof/TBridge.lean), which defines `FT.Entries`. An import graph alone cannot establish what a theorem assumes. Inspect [the actual types](statements.txt) alongside it. In particular, `#print axioms` reports dependencies on axioms, while a hypothesis supplied as a theorem argument appears in the type.

## Local packaging check · 25 December 2026

* The source map contains 697 distinct modules. The 251 shared sources match the earlier [transfer verifier](../../transfers/verify.py) source list. The 446 additions include the proof history from the bound below 91 through the full tangent test.
* The packaging check recompiled 57 selected modules, including the 17 latest tangent modules. A separate empty-directory test of the compile driver built 15 modules spanning all seven source roots. The groups overlap in `TSharp`, giving 71 distinct modules. Previously built dependencies were reused for the remaining modules. For a full rebuild from source, follow [the main instructions](../README.md).
* The combined inventory covered 9,590 entries. Its axiom union was `propext`, `Classical.choice` and `Quot.sound`. [The query driver](Statements.lean) prints 20 statements and their individual axiom dependencies. [The replay driver](Replay.lean) checks project declarations again with external imports as its starting environment.
* The [independent calculations](../checks/README.md) include all 22,155 upper-triangular entries per channel, including zeros. Deliberately changing the sign of the curvature or dropping the cross term produces mismatches. These checks are external to Lean.

The [reference replay](replay.txt) records logical checks on the combined module set. It is separate from the GitHub Actions run for any later push. It does not certify the physical interpretation, priority or the conjecture that the global maximum equals $89/972$.
