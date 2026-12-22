# Theorem 1 • source review

Christof Krieg, *Same Hessian, Different Ground States*, v1.1, 2026.
[Public proof snapshot](https://github.com/Chris4081/MAAT-SO10-Lean/tree/22cbc3ac8c60a33e54cf5ab44c8e46e919054bba).
Start with page 2 of the unchanged paper under sources. This kit contains just the 79 original project modules reached by MAATSO10.Paper, a reduced Lake target, dependency lock, license notices and new review code. Lean and Mathlib are external. No project binaries are supplied.

## Recheck

Use a fresh extraction with Git, Elan, Python 3 and internet access for the pinned Lean 4.24.0 and Mathlib dependencies. In this directory run

    sha256sum -c SHA256SUMS
    lake exe cache get
    python3 verify.py

On macOS use shasum -a 256 -c SHA256SUMS for the first command. Mathlib caching is optional. The verifier checks the file hashes, builds the target and invokes lake env lean Check.lean. Expect 15 axiom reports and PASS. Examine those two Lean commands manually if you prefer. Hashes check consistency. Authenticate the archive separately with the digest received from the sender.

## What to try to break

For real four-forms on ten Euclidean axes take v,a,λ positive and √14/4 < |b|/a < 8/3. In the increasing orthonormal basis X₀ = v e₁₂₃₄. Fix V = λ(N−v²)² + aP + bvC as on page 2. Compare the actual type of MAAT.paper_v11 with Review.contract in Check.lean.

1. Can a globally minimizing invariant polynomial of degree at most five preserve the full Hessian at X₀? Repeat for the value and ambient derivatives of orders one through three everywhere on the orbit. Both least degree bounds are six.
2. Check both directions of the ground set equivalence for V + K C²/v² and the order of quantifiers. The threshold may depend on the parameters. The Cayley witness is separately included in the review statement.
3. Check Action, Change and Nearest for the action, its uniqueness and the equivalence with N = v² and D = 0. Check Four for the factors 24, 8, 16 and 6 in N, C, tr4 and T. Check Degree for total polynomial degree.
4. Compare the local nonnegativity in LocalOrbit with strict_local. Check the latter independently. An axiom list does not check the translation from prose.

The code uses the pinned libraries and Lean kernel. AI assistance was used in development and this audit. Independent expert review is welcome. Benchmark thresholds, other fields and additional preprints are outside this kit. See LICENSE and ATTRIBUTION.md. The new guide and tests are additions to the original material.
