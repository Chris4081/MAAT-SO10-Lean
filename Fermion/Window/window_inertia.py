"""Interval test of all transverse Hessian blocks over the continuation boxes.

Reuse the reviewable block assembly and constraint elimination in field.py.
For each definite matrix, check plain elimination against a rational congruence
and interval diagonal dominance. Numerical eigenvectors only propose integers.
"""
from pathlib import Path
import contextlib
import io
import sys
import numpy as np
from unittest.mock import patch
from collections import Counter
import crossing_window as win

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'SymCheck'))
import field as fld

plain = fld.inertia

def definite(matrix):
    if not matrix:
        return []
    eig, vec = np.linalg.eigh(fld.arr(matrix))
    # Integer test columns. A definite congruence also proves full column rank.
    P = [[fld.Interval(int(round(10**9 * a))) for a in row] for row in vec]
    form = fld.matmul(fld.tr(P), fld.matmul(matrix, P))
    sign = 1 if eig[0] > 0 else -1
    for i,row in enumerate(form):
        diagonal = (sign * row[i]).lo
        off = sum(max(abs(b.lo),abs(b.hi)) for j,b in enumerate(row) if i != j)
        assert diagonal > off, (i,diagonal,off)
    assert plain(matrix) == [sign]*len(form)
    return [sign]*len(form)


def run():
    assert fld.S == win.scale
    assert fld.lab == [list(m) for m in win.masks]
    slopes = [win.check(i) for i in range(2)]
    assert 0 < slopes[0][0] and slopes[0][1] < slopes[1][0]
    rad = win.scale * (win.radius + win.Q(1,win.p))
    assert rad.denominator == 1
    values = [fld.Interval(x-int(rad), x+int(rad)) for x in win.data['center']]
    expected = [[(169,38), (167,43)], [(171,36), (169,41)]]
    check = fld.slice_check
    def collect(M,G,R):
        signs = check(M,G,R)
        tally[(len(M), *map(int, signs))] += 1
        return signs
    with patch.object(fld, 'inertia', definite), patch.object(fld, 'vec', values), \
         patch.object(fld, 'slice_check', collect):
        for i in range(2):
            for imag in (False,True):
                tally = Counter()
                with contextlib.redirect_stdout(io.StringIO()):
                    fld.field(i, imag, save=False)
                totals = tuple(sum(k[j]*v for k,v in tally.items()) for j in (1,2,3))
                assert totals == (*expected[i][int(imag)],0)
                assert sum(tally.values()) == 16
                print(('minus','plus')[i], ('real','imaginary')[int(imag)], totals,
                      sorted(tally.items()))
    print("All 64 blocks passed uniform interval tests.")


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Enable assertions for these checks.")
    run()
