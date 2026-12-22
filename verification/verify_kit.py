"""Run from the extracted kit. Lean and the pinned external packages must be available."""
from pathlib import Path
import hashlib, os, re, subprocess
os.chdir(Path(__file__).resolve().parent)
for row in Path('SHA256SUMS').read_text().splitlines():
    digest, path = row.split('  ',1)
    if hashlib.sha256(Path(path).read_bytes()).hexdigest() != digest:
        raise SystemExit('Changed file: '+path)
print('Input digests OK',flush=True)
subprocess.run(['lake','build'],check=True)
res = subprocess.run(['lake','env','lean','Check.lean'],stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
print(res.stdout)
res.check_returncode()
queries = re.findall(r'^#print axioms (\S+)',Path('Check.lean').read_text(),re.M)
actual = re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",res.stdout)
if len(queries)!=15 or sorted(queries)!=sorted(k for k,_ in actual) or 'warning:' in res.stdout:
    raise SystemExit('Review output mismatch')
for name,body in actual:
    if set(body.replace(' ','').split(',')) - {'','propext','Classical.choice','Quot.sound'}:
        raise SystemExit('Unexpected dependency: '+name)
print('PASS: 15 reports including the separate statement and strictness tests.')
