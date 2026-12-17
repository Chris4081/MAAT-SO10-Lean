"""Independent convention check, not a premise of any Lean proof."""
from itertools import combinations, product
from pathlib import Path
import re

# The six unordered pairs in omega^2/2 have positive sign.
terms = {3*4**j + 3*4**k: 1 for j,k in combinations(range(4),2)}
# In Re Omega choose one axis in each two-plane and keep even powers of i.
for t in product(range(2), repeat=4):
    if sum(t) % 2 == 0:
        terms[sum((2**b) * 4**j for j,b in enumerate(t))] = (-1)**(sum(t)//2)

source = (Path(__file__).resolve().parents[1]/'MAATSO10'/'Coordinates.lean').read_text()
definition = source.split('def cayleyCoeff')[1].split('noncomputable def')[0]
positive, negative = definition.split('else if')
masks = {int(x): sign for part, sign in [(positive,1),(negative,-1)]
         for x in re.findall(r'k == (\d+)',part)}
if len(terms) != 14 or masks != terms:
    raise SystemExit('Mismatch between the paper expansion and the listed masks')
for mask,sign in sorted(terms.items()):
    indices = ''.join(str(i+1) for i in range(10) if mask & 2**i)
    print(f'{sign:+d} e_{indices}   mask {mask}')
print('All 14 signed masks agree with the expansion of omega^2/2 + Re Omega.')
