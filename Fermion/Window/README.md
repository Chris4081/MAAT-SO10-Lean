# Uniform checks around the local crossing

[Crossing problem](../Analysis.md) · [Results](../../logs/purity-window.txt) · [Python environment](../requirements.txt)

Put $L_0=2.562045564859$ and $I=[L_0-10^{-8},L_0+10^{-8}]$. The following checks supplement the Lean result [PairBox.localized](../SymCheck/LocalData.lean). They are separate computer-assisted arguments outside Lean.

From the repository root with assertions enabled, run

~~~sh
python3 -B Fermion/Window/crossing_window.py
python3 -B Fermion/Window/window_inertia.py
~~~

The first program needs only the Python standard library. The second runs the first test internally and uses the dependencies in Fermion/requirements.txt.

**Existence and slopes.** The 13-variable system keeps ten independent amplitudes and three multipliers per branch. Round the original certificate to 12 decimal places. For each center $m$, the inverse of the exact Jacobian at $m$ preconditions a fixed-point map on the cube of radius $10^{-7}$. Monomial bounds control the change in each derivative. The map is a contraction and maps the cube into itself for every $L$ in $I$. Uniqueness in that cube preserves the pair symmetries. The original root lies inside. The two ranges for $c/18$ are disjoint and positive. The order changes exactly once between these branches.

**Local maximality.** The second program evaluates the original [field blocks](../SymCheck/field.py) on boxes of radius $10^{-7}+10^{-12}$ about the unrounded certificate centers. These enclose the rounded cubes on the symmetric solutions. It checks signs both by interval elimination and by interval diagonal dominance after an integer congruence. A definite congruence has full rank. Column choices and trial congruences use floating-point arithmetic. The sign decisions use integer interval endpoints. Both tests share the same Hessian formula and block construction.

**Limits.** The width is sufficient and was selected after testing several radii. Wider enclosures failed some numerical consistency or interval tests. Such failures give no evidence of a change in inertia. The analysis does not exclude higher branches. The stationary points are unique in real pair coordinates within each stated cube at each fixed $L$. Orbital rotations are allowed in the full-space local assertion.
