"""An extra test on the fourth saddle. Numeric eigenspaces are diagnostics.
See hidden.py for rigorous interval bounds at the actual stationary solution."""

from itertools import combinations as choose

import numpy as np
from scipy.linalg import eigh

from tangent import A, analyze, axis_index, build, direct, orbit, real, spectrum

if not __debug__:
    raise RuntimeError("Assertions required")
rng = np.random.default_rng(108918)


def edge(a, b):
    return axis_index[2 * a, 2 * a + 1, 2 * b, 2 * b + 1]


x = np.zeros(210, complex)
x[[edge(i, j) for i, j in [(0, 1), (0, 3), (1, 2), (1, 4), (2, 3), (3, 4)]]] = [
    -0.7507978258865157,
    -0.1993621730991229,
    0.1987050991168392,
    0.0619189596311632,
    0.5896502209192266,
    0.0745137005814726,
]
k = 4.1067988857713127
w = np.zeros_like(x)
w[[edge(0, 2), edge(0, 4), edge(1, 3), edge(2, 4)]] = [1, 1, -1, -1]


def rho(y, r):
    F = np.array(
        [
            [
                0
                if set(a) & set(b)
                else (-1) ** sum(i > j for i in a for j in b)
                * y[axis_index[tuple(sorted(a + b))]]
                for b in choose(range(10), 4 - r)
            ]
            for a in choose(range(10), r)
        ]
    )
    return (F @ F.conj().T) / [0, 4, 6][r]


def purity(y, r):
    return np.linalg.norm(rho(y, r)) ** 2


def lag(y):
    # Homogeneous extension recovered from the two marginal purities.
    return (
        324 * purity(y, 2)
        - (144 + 16 * k) * purity(y, 1)
        + (18 - 18.7864022284573728) * np.vdot(y, y).real ** 2
    )


def orient(a, b):
    return np.vdot(a, b).real


def frame():
    u = np.linalg.qr(
        rng.standard_normal((10, 10)) + 1j * rng.standard_normal((10, 10))
    )[0]
    return np.linalg.det(
        u[np.array(A)[:, None, :, None], np.array(A)[None, :, None, :]]
    )


err = 0
for tag in range(5):
    U = np.eye(210) if tag == 0 else frame()
    y = U @ x
    z = U @ w
    H = analyze(y, k)
    K = H["K"]
    B = H["B"]
    R = H["reduced"]
    s = H["w"]
    ev = eigh(R, eigvals_only=True)
    full = spectrum(H["Q"].T @ K @ H["Q"])
    cut = spectrum(R)
    g = real(H["normal"])[:, None]
    assert full == (3, 84, 331) and cut == (3, 0, 331) and H["rank"] == 84
    assert -3.91711172 < ev[0] <= ev[1] < -3.91711170
    assert -1.69835720 < ev[2] < -1.69835716
    assert spectrum(np.block([[K, g], [g.T, np.zeros((1, 1))]])) == tuple(
        t + 1 for t in full
    )
    assert (
        abs(purity(y, 1) - 7 / 54) < 1e-12 and abs(972 * purity(y, 2) - H["q"]) < 1e-10
    )
    assert np.linalg.norm(build(y, k)[2]) < 1e-10
    if tag == 0:
        ref = ev
        low = s
        print("D, q", H["q"], "orbit rank", H["rank"], "reduced", cut, "full", full)
        print("lowest spectrum", ev[:8])
        print("one numerical unit eigenvector (ascending four-tuples, abs>1e-8)")
        for i, a in enumerate(s):
            if abs(a) > 1e-8:
                print(A[i], a)
    assert np.max(abs(ev - ref)) < 1e-9
    for v in (s, U @ low, z):
        assert abs(orient(y, v)) < 1e-11 and abs(orient(H["normal"], v)) < 1e-11
        assert np.linalg.norm(orbit(y).T @ real(v)) < 1e-10
        a = direct(y, v, k)
        b = lag(y) + lag(v) - (lag(y + v) + lag(y - v)) / 2
        err = max(err, abs(a - b), abs(a - real(v) @ K @ real(v)))
        if v is z:
            assert a < -15.43
        else:
            assert abs(a - ref[0]) < 1e-9
            assert np.linalg.norm(B.T @ K @ real(v) - ref[0] * (B.T @ real(v))) < 1e-9
    # Deliberately break the common phase conjugation of one direction.
    if tag:
        assert abs(orient(y, z.conj())) + abs(orient(H["normal"], z.conj())) > 1e-5
    print("frame", tag, "min", ev[0], "K(w,w)", direct(y, z, k))
assert err < 1e-9
print("Maximum error in the RDM and K checks", err)
