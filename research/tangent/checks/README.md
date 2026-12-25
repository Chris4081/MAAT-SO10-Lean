# Independent checks of the tangent calculation

For four pure fermions in ten orbitals, fix one-particle purity at 7/54 and write the score as `q = 972 p₂`. The reference state has score 89. These scripts check the matrix at that state, a nearby curve and a separate stationary point. The global maximum remains open.

## Reproduce the checks

From the repository root, with Python 3.11 in a virtual environment, run

```bash
python3 -m pip install -r research/tangent/checks/requirements.txt
python3 -B research/tangent/checks/run.py
```

For only the four exact checks, install `sympy==1.14.0` and add `--exact` to the second command. For just the 44,310 coefficient comparisons, `python3 -B research/tangent/checks/entries.py` needs only the Python standard library. Run with assertions enabled. The scripts read the repository files in place and require neither Lean nor network access once dependencies are installed.

## What to inspect

| Calculation | Expected outcome |
|---|---|
| [Rational matrix and certificate](exact.py) via [tables.py](tables.py) | Both 210 by 210 channels agree with the [265 squares](squares.json) in 122 blocks. The 14 distinct block patterns regenerate [TForms](../proof/TForms.lean), [TLaws](../proof/TLaws.lean) and [TLedger](../proof/TLedger.lean) in memory. |
| [Direct quartic evaluation](entries.py) | Zero residuals on 22,155 real and 22,155 imaginary axis sums, including repeated indices. Five deliberate changes produce nonzero residuals. |
| [Symbolic curve](curve.py) | At the reference, the ratio of score loss to squared distance starts at 48 and decreases by `27 t² / 4` to leading order. The script uses distance to the fixed reference. Nearest-orbit identification requires a geometric argument. |
| [Stationary point D](hidden.py) via [interval inertia](inertia.py) | A contraction certifies the solution near `q = 83.912622`. The 418-dimensional tangent form has three negative, 84 zero and 331 positive directions. Two eigenvalues are in the same narrow interval. This alone does not establish exact equality. |
| [Numerical tangent tests](tangent.py) and [point D](saddle.py) | The reference has orbit rank 69, reduced dimension 349 and minimum curvature 16. Tests include complex basis changes and comparisons with reduced density matrices. The control at `q ≈ 83.48886` differs from point D. |

The two coefficient checks share the coordinate conventions and [Gram weights](../Connect/Gram.lean). One uses bit masks and matrix products. The other reads the [axis order](../proof/TIndex.lean) and expanded rows, then evaluates quartics directly using integer real and imaginary parts. The mixed channels vanish by conjugation symmetry in [TBridge](../proof/TBridge.lean). Source text comparisons are sensitive to formatting.

**Proof boundary.** These computations give external evidence for [FT.Coefficients](../proof/TRawStar.lean). The Lean statement [FT.tensor_near](../proof/TConclusion.lean) still takes the equivalent hypothesis `FT.Entries`. No Python result is imported as an axiom. Floating-point eigenvectors and the last digits of numerical output may vary across platforms.

The rational square data and the numerical tangent routine originated in the AI-assisted FullTangent study. The other scripts provide the separate verification and extension described above. See the [project disclosure](../../../AI_TRANSPARENCY.md).
