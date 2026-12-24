"""Fresh compilation and kernel dependency audit of the transfer supplement."""
import argparse
import concurrent.futures as cf
import graphlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

root = Path(__file__).resolve().parents[2]
os.chdir(root)
sys.dont_write_bytecode = True
sys.path.insert(0, str(root / 'verification'))
import review

here = Path('research/transfers')
old = Path('papers/addendum/verification')
args = argparse.ArgumentParser(description=__doc__)
args.add_argument('-j', type=int, default=3, help='maximum concurrent Lean processes')
args.add_argument('--report', type=Path, help='write text inventory, statement types and axiom checks')
options = args.parse_args()
files = {'.'.join(p.relative_to(here).with_suffix('').parts): (p, here)
         for p in sorted(here.rglob('*.lean'))}
for m in ('Cascade', 'Products', 'Sectors', 'Bound9256'):
    files[m] = (old / (m + '.lean'), old)
sources = {m: p.read_text(encoding='utf-8') for m, (p, _) in files.items()}
graph = graphlib.TopologicalSorter()
for m, code in sources.items():
    review.need(not review.forbidden.search(code), 'Unexpected source form in ' + m)
    graph.add(m, *(i for i in re.findall(r'^import (\S+)', code, re.M) if i in files))
graph.prepare()
version = review.out('lean', '--version')
print(version, flush=True)
leanpath = review.out('lake', 'env', 'printenv', 'LEAN_PATH')


def run(*arguments):
    result = subprocess.run(['lean', '-j2', '-DwarningAsError=true', *arguments],
                            env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    review.need(result.returncode == 0, 'Lean failed: ' + str(arguments[-1]) + '\n' + result.stdout)
    return result.stdout


def build(name):
    p, base = files[name]
    target = tmp / (name.replace('.', '/') + '.olean')
    target.parent.mkdir(parents=True, exist_ok=True)
    msg = run('-R', base, '-o', target, p)
    names = review.dependencies(msg)
    review.need(len(names) == len(re.findall(r'^#print axioms ', sources[name], re.M)),
                'Missing local dependency output for ' + name)
    return names


with tempfile.TemporaryDirectory(prefix='maat-transfer-') as home:
    tmp = Path(home)
    env = dict(os.environ, LEAN_PATH=str(tmp) + os.pathsep + leanpath)
    names = set()
    jobs = {}
    with cf.ThreadPoolExecutor(max_workers=options.j) as pool:
        while graph.is_active():
            for m in graph.get_ready():
                jobs[pool.submit(build, m)] = m
            for job in cf.wait(jobs, return_when=cf.FIRST_COMPLETED).done:
                m = jobs.pop(job)
                names.update(job.result())
                graph.done(m)
                print('checked', m, flush=True)
    review.need(all(sources[m] == p.read_text(encoding='utf-8') for m, (p, _) in files.items()),
                'Sources changed during the build')
    review.need({p for p, d in files.values() if d == here} == set(here.rglob('*.lean')),
                'Module list changed during the build')
    modules = sorted(files)
    prelude = ''.join('import ' + m + '\n' for m in modules) + 'import Lean\n'
    driver = tmp / 'Audit.lean'
    inventory = 'def reviewModules : Array String := #' + json.dumps(modules) + '\n'
    queries = ''.join('#check ' + n + '\n#print axioms ' + n + '\n' for n in sorted(names))
    driver.write_text(prelude + inventory + review.read('verification/Inventory.lean.in') +
                      '\n' + queries, encoding='utf-8')
    msg = run(driver)
    review.need(sorted(re.findall(r'^module (\S+) \d+$', msg, re.M)) == modules,
                'Incomplete import inventory')
    review.validate(queries, msg, len(names))
    summary = next(line for line in msg.splitlines() if line.startswith('checked '))
    summary += '\n' + str(len(names)) + ' distinct statement and axiom queries.'
    print(summary)
    if options.report:
        options.report.write_text(version + '\n' + summary + '\n\n' + msg, encoding='utf-8')
