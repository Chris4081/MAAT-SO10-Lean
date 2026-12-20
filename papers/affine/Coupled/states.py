"""Direct full real and complex constrained searches with a fresh seed."""
import sys
from pathlib import Path
import numpy as np
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"tools"))
import base
if not __debug__: raise RuntimeError("Enable assertions")
base.rng=np.random.default_rng(411027)
print("SLSQP, seed 411027. Constraint norm tolerance 1e-10.")
for mode,count in ((2,10),(3,5)):
    results=[]
    for j in range(count):
        W,err,ok,x=base.trial(mode)
        Q=base.F.pairs(x)
        p2=base.F.norm(Q@Q.conj().T)/36
        print("complex" if mode==3 else "real",j,"success",ok,"residual",err,"p2",p2,flush=True)
        if ok and err<=1e-10:
            assert abs(W-(36*p2-58/27))<1e-8
            results.append(p2)
    if results:print("valid",len(results),"best",max(results),"delta from 89/972",max(results)-89/972,flush=True)
