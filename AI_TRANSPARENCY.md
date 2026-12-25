# AI assistance and responsibility

## Four-fermion bounds and tangent tests · 25 December 2026

Christof Krieg directed the research. OpenAI ChatGPT and Codex assisted with the mathematical search, counterexamples, curvature calculations, Lean proofs, computational checks and documentation. The [proof guide](research/tangent/GUIDE.md) distinguishes the unrestricted maximum bound from the conditional local result. The [two coefficient checks](research/tangent/checks/README.md) use different calculations but share coordinate conventions. Their agreement supports the proposed identification. Its Lean proof remains open. AI cross-checks do not constitute independent peer review.

## SO(10) convention review · 25 December 2026

Following a further AI critique, Codex compared the archived paper with the formal statements, added [Lean checks](verification/Conventions.lean) for the action, signed coefficients and fourth derivative, tested the sensitivity of the Python controls and updated the reading guides. The [scope note](verification/CONVENTIONS.md) distinguishes the shared definitions in Lean from the separate integer computations. This is an AI-assisted internal audit. Independent expert review and questions of priority remain separate.

## Four-fermion geometry · 24 December 2026

Christof Krieg directed the work. OpenAI ChatGPT and Codex assisted with the mathematical search, proposed inequalities and counterexamples. Codex assisted with formalization, proof review, executable controls, documentation and integration. The [geometry audit](verification/geometry/RUN.md) identifies the kernel-checked declarations and the two examples evaluated separately. Local checks and comparisons of generated outputs do not establish external replication or priority.

## Matrix paper and formalization · 23 December 2026

Christof Krieg initiated and coordinated the research, chose the questions and is responsible for the claims and release decisions. OpenAI ChatGPT (Maatis Cloud) helped formulate ideas, explore derivations and countercheck calculations. OpenAI Codex assisted with the mathematical proofs, the rectangular examples and observation results, literature review, code, Lean development and integration, figures, tests and drafting. Lean 4 and Mathlib provided the formal verification environment. The [statement map](papers/projection/CROSSWALK.md) distinguishes checked results from the analytic additions, including Appendix C. Local reruns used one installation. No independent peer review, priority determination or hosted run is claimed.

## Earlier projects

Christof Krieg initiated the project and is the named author of the accompanying preprints. The [existing attribution](ATTRIBUTION.md) and [repository overview](README.md) identify the project and its release history. OpenAI ChatGPT and Codex assisted with mathematical exploration, alternative derivations, literature work, writing, software and internal verification. The repository credits Maatis Cloud with suggested scalar arguments and counterchecks. Generated code includes both proof scripts and certificate generators.

This audit was requested after an external AI critique. Codex inspected a fixed public revision, compared the paper with Lean types, ran local builds and tests, developed additional checks and prepared these documents. This is an **internal, AI-assisted audit**. Agreement between systems or multiple runs on one installation does not establish independent replication, novelty or peer review. This work does not record an external endorsement.

The [22 December calculations](research/purity/README.md) use the name Cloud for ChatGPT. The notes record analytical arguments and counterexamples to simplified tests. Codex prepared the proof inventory, reran the checks and organized the material. The [local reports](research/purity/logs/) distinguish the Lean run from external calculations. Only the hypotheses in the actual theorem types determine what the proofs establish.

## What supplies evidence

* The kernel checks terms in the actual declarations. The Lean environment, toolchain, package revisions, local machine and integrity of the downloaded dependencies are part of the trust boundary. The collected axiom union is reported in [the run record](verification/RUN.md). Ordinary hypotheses remain in theorem types.
* The [review contract](verification/Check.lean) changes the presentation of the group action and orbit and checks a stronger local conclusion. It shares the library's tensor definitions. [Integer controls](verification/controls.py) separately reconstruct those conventions. Neither automatically establishes that every sentence of the paper says exactly what the code formalizes.
* A rational generator may discover coefficients with an optimizer. A Lean proof of the resulting identity can remove dependence on the optimizer for that identity. A script comparing files, evaluating an interval or testing samples still requires review on its own terms. Arithmetic agreement cannot supply missing geometric hypotheses.
* The original [paper](sources/Krieg_Same_Hessian_Different_Ground_States_v1.1_2026.pdf) explicitly retains the unsuccessful two-loop benchmark, 0.10663485477 against 0.11840. The scalar theorem gives no physical unification result. No new assessment of literature priority or experimental evidence was made here.

## How to challenge the result

Please identify the exact revision, theorem, printed premise and page. For a failed build include the toolchain, lockfile revision, first error and a minimal reproducer. For a counterexample include the basis, normalization, all parameters and either exact coefficients or error bounds. Distinguish an unrestricted field from a tuple satisfying relaxed constraints. The [open problems](OPEN_PROBLEMS.md) identify where a new proof or counterexample would change the status.
