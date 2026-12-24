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


def read_masks(source):
    """Accept only the two literal branches used in Coordinates.lean."""
    definitions = re.findall(r'^def cayleyCoeff\b(.*?)(?=^noncomputable def\b)',
                             source, re.MULTILINE | re.DOTALL)
    if len(definitions) != 1:
        raise SystemExit('Expected exactly one cayleyCoeff definition')
    parsed = re.fullmatch(
        r'\s*\(k\s*:\s*ℕ\)\s*:\s*ℤ\s*:=\s*'
        r'if\s+(.+?)\s+then\s+(-?[0-9]+)\s+'
        r'else\s+if\s+(.+?)\s+then\s+(-?[0-9]+)\s+else\s+(-?[0-9]+)\s*',
        definitions[0], re.DOTALL)
    if not parsed:
        raise SystemExit('Unexpected cayleyCoeff syntax. Review the source convention.')
    first, a, second, b, default = parsed.groups()
    if int(default) != 0:
        raise SystemExit('Expected zero outside the listed Cayley masks')
    masks = {}
    for clause, value in [(first, int(a)), (second, int(b))]:
        for guard in clause.split('||'):
            literal = re.fullmatch(r'k\s*==\s*([0-9]+)', guard.strip())
            if not literal:
                raise SystemExit(f'Unexpected Cayley guard {guard!r}')
            mask = int(literal[1])
            if mask in masks:
                raise SystemExit(f'Duplicate Cayley mask {mask}')
            masks[mask] = value
    return masks


source = (Path(__file__).resolve().parents[1]/'MAATSO10'/'Coordinates.lean').read_text(encoding='utf-8')
if not re.search(r'^noncomputable def phi : Four := integerForm cayleyCoeff$', source, re.MULTILINE):
    raise SystemExit('Expected phi to use integerForm cayleyCoeff directly')
masks = read_masks(source)
if len(terms) != 14 or masks != terms:
    raise SystemExit('Mismatch between the paper expansion and the listed masks')
for mask,sign in sorted(terms.items()):
    indices = ''.join(str(i+1) for i in range(10) if mask & 2**i)
    print(f'{sign:+d} e_{indices}   mask {mask}')
print('All 14 signed masks agree with the expansion of omega^2/2 + Re Omega.')
