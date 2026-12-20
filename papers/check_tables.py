"""Cross-check certificate counts, printed coefficients and continuation data."""
from pathlib import Path
import runpy
import subprocess
import sys
import re
import sympy as sp

if not __debug__:
    raise SystemExit("Run Python with assertions enabled.")
base = Path(__file__).resolve().parents[1]
here = base / "papers"
sys.path[:0] = [str(base / "Fermion" / d) for d in ("Window", "SymCheck")]
import crossing_window as w
import root

subprocess.run([sys.executable, "-B", str(here / "quartics.py"), "--check"], check=True)
result = runpy.run_path(str(base / "Fermion/FreeL/check.py"))
assert sum(x != 0 for x in result["left"].values()) == 1540
assert sum(x != 0 for x in result["expanded"].values()) == 1540
print("Both homogeneous expansions have 1540 nonzero coefficients.")

text = (here / "03_Local_Crossing.tex").read_text()
table = text.split('Coordinate of $10^{12}m$')[1].split(r'\bottomrule')[0]
rows = [line.split('&')[1:] for line in table.splitlines() if line.startswith('$')]
assert len(rows) == 9
v, F, _ = root.model()
cursor = 0
for b, mask in enumerate(w.masks):
    k = max(mask)+1
    printed = [int(x) for row in rows for x in re.findall(r'-?\d{12,13}',row[b])]
    assert printed == [round(w.X[b*10+i]*w.p) for i in range(k+3)]
    y = [v[10*b+i] for i in list(mask)+list(range(k,k+3))]
    out = [sum(c*sp.prod(y[i] for i in mon) for mon,c in row.items()) for row in w.equations()]
    out[-1] += w.L0-v[-1]
    for i,eq in enumerate(out):
        j = mask[i] if i<10 else k+(i-10)
        assert not sp.expand(F[cursor+j]-eq)
    cursor += k+3
print("Both printed centers and all 26 stationary and constraint equations match.")
