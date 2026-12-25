"""Full real Hessian in ascending exterior coordinates. Numerical diagnostics only.
Use analyze(x,k) for a normalized vector, k in the MatrixAudit convention.
No assumption of a natural frame. Requires numpy, scipy.
"""

import numpy as np

if not __debug__:
    raise RuntimeError("Run without -O")
from itertools import combinations as choose

from scipy.linalg import eigh, null_space, svd

A = list(choose(range(10), 4))
axis_index = {a: i for i, a in enumerate(A)}


def sign(a, b):
    return (-1) ** sum(i > j for i in a for j in b)


D = np.array(
    [
        [
            (axis_index.get(tuple(sorted((i,) + u)), 210), sign((i,), u))
            for u in choose(range(10), 3)
        ]
        for i in range(10)
    ]
)
L = np.array(
    [
        [
            (axis_index[a], axis_index[b], sign(a, b))
            for a in choose(c, 4)
            for b in [tuple(i for i in c if i not in a)]
        ]
        for c in choose(range(10), 8)
    ]
)


def flat(x):
    return np.append(x, 0)[D[:, :, 0]] * D[:, :, 1]


def adj(x):
    return x.conj().T


def sq(x):
    return np.vdot(x, x).real


def wedge(x, u):
    return np.sum(x[L[:, :, 0]] * u[L[:, :, 1]] * L[:, :, 2], axis=1)


def real(x):
    return np.concatenate((x.real, x.imag), axis=0)


def cx(x):
    return x[:210] + 1j * x[210:]


def act(G, x):
    v = np.zeros(211, complex)
    np.add.at(v, D[:, :, 0], (G @ flat(x)) * D[:, :, 1])
    return v[:210]


def orbit(x):
    cols = []
    for i, j in choose(range(10), 2):
        for b in [1, 1j]:
            G = np.zeros((10, 10), complex)
            G[i, j] = b
            G[j, i] = -np.conj(b)
            cols.append(real(act(G, x)))
    for i in range(10):
        G = np.zeros((10, 10), complex)
        G[i, i] = 1j
        cols.append(real(act(G, x)))
    return np.stack(cols, axis=1)


def build(x, k):
    X = flat(x)
    T = X @ adj(X)
    S = sq(T)
    Y = wedge(x, x)
    W = sq(Y)
    a = 9 - k
    J = 9 * W + a * S
    m = act(T, x)
    n = m - S * x
    # complex symmetric wedge pencil and wedge multiplication
    Z = np.zeros((210, 210), complex)
    Z[L[:, :, 0], L[:, :, 1]] = Y.conj()[:, None] * L[:, :, 2]
    C = np.zeros((45, 210), complex)
    C[np.arange(45)[:, None], L[:, :, 0]] = x[L[:, :, 1]] * L[:, :, 2]
    grad = 9 * adj(C) @ Y + a * m - J * x
    E = np.eye(210)
    gamma = np.stack([act(T, e) for e in E], axis=1)
    H = 2 * J * E - 2 * a * gamma - 36 * (adj(C) @ C)

    def herm(M):
        return np.block([[M.real, -M.imag], [M.imag, M.real]])

    def sym(M):
        return np.block([[M.real, -M.imag], [-M.imag, -M.real]])

    U = np.stack([flat(e) @ adj(X) for e in E], axis=0)
    U = np.concatenate((U, 1j * U))
    R = U + U.conj().transpose(0, 2, 1)
    R = R.reshape(420, 100)
    K = (
        herm(H)
        - 18 * sym(Z)
        - a * (R.conj() @ R.T).real
        + 4 * J * np.outer(real(x), real(x))
    )
    assert np.max(abs(K - K.T)) < 1e-10
    return (K + K.T) / 2, n, grad, S, W


def direct(x, u, k):
    X = flat(x)
    U = flat(u)
    T = X @ adj(X)
    Y = wedge(x, x)
    a = 9 - k
    J = 9 * sq(Y) + a * sq(T)
    return (
        J * (2 * sq(u) + 4 * np.vdot(x, u).real ** 2)
        - 9 * (4 * sq(wedge(x, u)) + 2 * np.vdot(Y, wedge(u, u)).real)
        - a * (sq(X @ adj(U) + U @ adj(X)) + 2 * np.vdot(T, U @ adj(U)).real)
    )


def spectrum(M, tol=1e-7):
    e = eigh(M, eigvals_only=True)
    return (int(sum(e < -tol)), int(sum(abs(e) <= tol)), int(sum(e > tol)))


def analyze(x, k, reduce=True):
    x = np.array(x, complex)
    if x.shape != (210,) or abs(sq(x) - 1) > 1e-10:
        raise ValueError("Input must be normalized in 210 ascending coordinates")
    K, n, g, S, W = build(x, k)
    if abs(S - 56 / 27) > 1e-9:
        raise ValueError("Wrong moment")
    if np.linalg.norm(g) > 1e-9:
        raise ValueError("Not stationary for k")
    if np.linalg.norm(n) < 1e-9:
        raise ValueError("Singular normal: check constraints separately")
    normal = np.stack([real(x), real(n) / np.linalg.norm(n)], axis=1)
    Q = null_space(normal.T)
    assert Q.shape == (420, 418)
    V = orbit(x)
    U, s, _ = svd(V, full_matrices=False)
    if np.any((s > 1e-10) & (s < 1e-7)):
        raise ValueError("Ambiguous orbit rank")
    r = int(sum(s > 1e-7))
    U = U[:, :r]
    assert np.linalg.norm(K @ U) < 1e-7 and np.linalg.norm(normal.T @ U) < 1e-8
    B = null_space(np.column_stack((normal, U)).T) if reduce else Q
    R = B.T @ K @ B
    e, v = eigh(R, subset_by_index=[0, 0])
    w = cx(B @ v[:, 0])
    assert (
        abs(direct(x, w, k) - e[0]) < 1e-8 and np.linalg.norm(normal.T @ real(w)) < 1e-8
    )
    return dict(
        q=58 + 27 * W,
        rank=r,
        dim=B.shape[1],
        low=e[0],
        w=w,
        K=K,
        Q=Q,
        B=B,
        reduced=R,
        normal=n,
    )


def pair(a, b, c, r):
    x = np.zeros(210, complex)
    for i, j in choose(range(5), 2):
        x[axis_index[2 * i, 2 * i + 1, 2 * j, 2 * j + 1]] = (
            a if j < r else b if i < r else c
        )
    return x / np.linalg.norm(x)


def cases():
    yield "star", pair(3, 1, 1, 2), 0
    z = (174 + np.sqrt(174**2 + 4 * 23 * 9)) / 46
    yield "81", pair(0, np.sqrt(z), 1, 1), -9
    for label, t, b, k in [
        ("70", -0.664306773620791, 0, 1.8919835407760026),
        ("83", 0.233294627726023, 0, -6.207963390177205),
        ("63", -3.55309917312008, 1, 5.173975626776462),
    ]:
        yield (
            label,
            pair(t, np.sqrt((t * t - 6) / 3 if b else (6 - 13 * t * t) / 33), 1, 2),
            k,
        )


def rotate(x, rng):
    U = np.linalg.qr(rng.normal(size=(10, 10)) + 1j * rng.normal(size=(10, 10)))[0]
    return (
        np.linalg.det(U[np.array(A)[:, None, :, None], np.array(A)[None, :, None, :]])
        @ x
    )


if __name__ == "__main__":
    rng = np.random.default_rng(89123)
    for label, x, k in cases():
        for tag, y in [("base", x), ("dense", rotate(x, rng))]:
            d = analyze(y, k)
            K = d["K"]
            Q = d["Q"]
            R = d["reduced"]
            full = spectrum(Q.T @ K @ Q)
            cut = spectrum(R)
            assert full == (cut[0], cut[1] + d["rank"], cut[2])
            assert (cut[0] == 0) == (label == "star")
            if label == "star":
                assert d["rank"] == 69 and cut == (0, 0, 349)
                assert abs(d["q"] - 89) < 1e-9 and abs(d["low"] - 16) < 1e-8
            h = real(d["normal"])[:, None]
            border = np.block([[K, h], [h.T, np.zeros((1, 1))]])
            assert spectrum(border) == (full[0] + 1, full[1] + 1, full[2] + 1)
            err = 0
            for _ in range(15):
                u = rng.normal(size=210) + 1j * rng.normal(size=210)
                u /= np.linalg.norm(u)
                err = max(err, abs(real(u) @ K @ real(u) - direct(y, u, k)))
            assert err < 1e-9
            print(
                label,
                tag,
                "q %.8f" % d["q"],
                "rank",
                d["rank"],
                "dim",
                d["dim"],
                "(-,0,+)",
                cut,
                "min %.8f" % d["low"],
                "direct %.2g" % err,
            )
            if tag == "base":
                baseline = eigh(R, eigvals_only=True)
            else:
                assert np.max(abs(baseline - eigh(R, eigvals_only=True))) < 1e-7
