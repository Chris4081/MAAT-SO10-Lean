"""Exact controls for Appendix C. These tests are separate from the Lean proof."""
from itertools import product
from sympy import I, Matrix, diag, eye, zeros, Rational, simplify, re, symbols
from rectangular import minors

if not __debug__:
    raise RuntimeError("Enable assertions")


def mass(H):
    return (H.H*H).trace().expand(complex=True)


def collision(H, Z, scale, d):
    # Deleting the line K H gives a concrete test map. A common rescaling
    # to norm one preserves the zero and the nonzero values separately.
    Y = H[:1, :].col_join(scale*Z)
    X = Y-H
    assert mass(X) == mass(Y) != 0
    assert minors(X, d) == 0 and minors(Y, d) != 0
    def observe(A):
        return A-H*((H.H*A).trace()/mass(H))
    assert observe(X) == observe(Y)


def active():
    N = 0
    # The row frames have a deliberately unequal nonzero component of H.
    for n, tail, phase in product((2, 4, 6), (0, 1, 2), (1, I)):
        d = tuple(range(n//2 + tail, 0, -1))
        F = eye(2*len(d))[:n, :]
        H = F.copy()
        H[0, 0] = phase
        H[1, 1] = 2
        Z = F[1:, :]
        c = re((Z.H * H[1:, :]).trace())
        s = (mass(H) - 2*mass(H[:1, :]))/(2*c)
        collision(H, Z, s, d)
        N += 1
        if n == 2:
            collision(F, Z, I, d)
            N += 1
    print(N, "equal-norm collisions, including the balanced complex case.")


def two_real_rows():
    J = Matrix([[0, 1], [-1, 0]])
    # Try distinct strengths, ties, nullity, and equality of kernel sizes.
    for strengths, nullity in product(((1,), (2, 1), (2, 2), (3, 3, 1)), (0, 1, 2, 5)):
        D = diag(*(s*J for s in strengths), zeros(nullity))
        m = D.rows
        A = zeros(m).row_join(D).col_join(D.T.row_join(zeros(m)))
        k = max(strengths.count(s) for s in strengths)
        lam, mult = max(A.eigenvals().items(), key=lambda pair: pair[1])
        assert mult == max(2*nullity, 2*k)
        B = Matrix.hstack(*(A-lam*eye(2*m)).nullspace())
        P = eye(2*m)-B*(B.T*B).inv()*B.T
        assert P.rank() == 2*m-mult
        # Coefficient identity for all vectors, including their unused columns.
        assert P.T*A*P + lam*(eye(2*m)-P.T*P) == A
    a,b,c,d = symbols("a b c d", real=True)
    assert simplify((a+d)**2 + (b-c)**2 - (a*a+b*b+c*c+d*d) - 2*(a*d-b*c)) == 0
    # Equal outputs for the two real measurements do not suffice on the ambient space.
    assert minors(diag(1, 0), (1,)) == 0 and minors(eye(2)/2, (1,)) == Rational(1, 4)
    print("16 exact real quadratic decoders and the two-coordinate example passed.")


if __name__ == "__main__":
    active()
    two_real_rows()
