"""Generate candidate certificates. Their correctness is checked in Lean."""
from itertools import product, combinations
from pathlib import Path
src = Path(__file__).resolve().parents[1] / 'MAATSO10' / 'Tables.lean'
with src.open('w') as f:
    print('import MAATSO10.Sparse\nnamespace MAAT', file=f)
    for name, pos, neg in (('phi', [15,51,195,85,170,60,204,240], [165,153,105,150,102,90]),
                           ('unit', [15], [])):
        print(f'def {name}Rows (i : PairIx) : Row :=', file=f)
        print('  match i.1.val * 10 + i.2.val with', file=f)
        for a,b in product(range(10),repeat=2):
            row=[]
            for c,d in product(range(10),repeat=2):
                v=[a,b,c,d]
                if len(set(v))!=4: continue
                tag=sum(2**j for j in v)
                z=((tag in pos)-(tag in neg))*(-1)**sum(x>y for x,y in combinations(v,2))
                if z: row.append(f'(({c},{d}),{z})')
            if row:
                print(f'  | {10*a+b} => [{", ".join(row)}]',file=f)
        print('  | _ => []\n',file=f)
    print('end MAAT',file=f)
