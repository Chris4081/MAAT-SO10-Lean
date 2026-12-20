"""Evaluate a proposed pure state exactly. Standard Python 3, no Lean required.

Use python3 test_state.py example.csv. The input describes a vector before
normalization. A row is i,j,k,l,re,im with 1 <= i < j < k < l <= 10.
The components re and im are rational numbers (such as -3, 5/7 or 0.125).
"""
import argparse
import csv
from fractions import Fraction as Q
from itertools import combinations
from math import comb

def read_state(filename):
    amplitudes = {}
    with open(filename, encoding='utf-8-sig', newline='') as stream:
        r = csv.reader(stream)
        if next(r, None) != ['i','j','k','l','re','im']:
            raise ValueError('Expected header i,j,k,l,re,im')
        for no, row in enumerate(r, 2):
            if len(row) != 6:
                raise ValueError(f'Line {no} needs six fields')
            t = tuple(map(int, row[:4]))
            if not (1 <= t[0] < t[1] < t[2] < t[3] <= 10) or t in amplitudes:
                raise ValueError(f'Invalid or repeated blade on line {no}')
            amplitudes[t] = tuple(map(Q, row[4:]))
    return amplitudes

def sign(a, b):
    return (-1)**sum(i > j for i in a for j in b)

def purity(state, k, N):
    # Form columns of the k versus 4-k flattening. For each column,
    # add its outer product with its conjugate to the unnormalized Gram matrix.
    cols, gram = {}, {}
    for blade,(re,im) in state.items():
        for a in combinations(blade, k):
            b = tuple(i for i in blade if i not in a)
            s = sign(a,b)
            cols.setdefault(b,[]).append((a,s*re,s*im))
    for col in cols.values():
        for a,x,y in col:
            for b,u,v in col:
                r,i = gram.get((a,b),(0,0))
                gram[a,b] = (r+x*u+y*v,i+y*u-x*v)
    scale = comb(4,k)*N
    if sum(r for (a,b),(r,i) in gram.items() if a==b)!=scale:
        raise ArithmeticError('Trace check failed')
    return sum(r*r+i*i for r,i in gram.values())/scale**2

def evaluate(state):
    N = sum(x*x+y*y for x,y in state.values())
    if not N:
        raise ValueError('The zero vector cannot be normalized')
    p1,p2 = (purity(state,k,N) for k in (1,2))
    octets = {}
    for a,(x,y) in state.items():
        for b,(u,v) in state.items():
            if set(a).isdisjoint(b):
                t = tuple(sorted(a+b))
                s = sign(a,b)
                r,i = octets.get(t,(0,0))
                octets[t] = (r+s*(x*u-y*v),i+s*(x*v+y*u))
    W = sum((x*x+y*y for x,y in octets.values()),Q(0))/N**2
    if W != 2-32*p1+36*p2:
        raise ArithmeticError('Exterior-square identity failed')
    return p1,p2,W

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('csv')
    args=parser.parse_args()
    p1,p2,W = evaluate(read_state(args.csv))
    print('Normalized p1 =', p1, 'p2 =', p2, 'W =', W)
    print('Affine slack =', 1+20*p1-36*p2)
    if p1 != Q(7,54):
        print('Outside the challenge. Exact difference in p1 =', p1-Q(7,54))
        return
    print('At the target purity. Exact difference from 89/972 =',p2-Q(89,972))
    if p2>Q(89,972):
        print('Above the candidate. Verify this input independently.')
    else:
        print('This state does not exceed the candidate.')

if __name__ == '__main__':
    main()
