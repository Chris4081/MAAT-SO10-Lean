"""Rebuild the 91 standalone modules in an empty project directory."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / 'verification'))
import review


def command(*args):
    return subprocess.check_output(args, cwd=ROOT, text=True).strip()


def catalog():
    files = {f.stem: f for f in (HERE / 'lean').glob('*.lean')}
    rows = [line.split() for line in (HERE / 'queries.txt').read_text().splitlines()]
    names = [name for row in rows for name in row[1:]]
    review.need(len(rows) == len(files) == 91 and set(files) == {r[0] for r in rows},
                'Expected the complete 91-module inventory')
    review.need(len(set(names)) == len(names) == 276, 'Expected 276 distinct reports')
    order = {}
    for module, *queries in rows:
        source = review.read(files[module])
        review.need(not review.forbidden.search(source), 'Unexpected source form in ' + module)
        printed = re.findall(r'^#print axioms (\S+)\s*$', source, re.M)
        review.need(queries and len(queries) == len(printed) and
                    all(a == b or a.endswith('.' + b) for a, b in zip(queries, printed)),
                    'Unexpected queries in ' + module)
        imports = re.findall(r'^import (\S+)\s*$', source, re.M)
        deps = [x for x in imports if x.split('.')[0] != 'Mathlib']
        review.need(set(deps) <= order.keys(), 'Unknown or out-of-order imports in ' + module)
        order[module] = (files[module], queries, deps)
    return order, names


def verify(jobs):
    modules, names = catalog()
    lean = command('lake', 'env', 'which', 'lean')
    version = command(lean, '--version')
    review.need('version 4.24.0' in version, 'Unexpected Lean version')
    print(version, flush=True)
    for dep in json.loads(review.read(ROOT / 'lake-manifest.json'))['packages']:
        path = ROOT / '.lake/packages' / dep['name']
        review.need(command('git', '-C', path, 'rev-parse', 'HEAD') == dep['rev'], dep['name'])
        review.need(not command('git', '-C', path, 'status', '--porcelain', '--untracked-files=no'),
                    dep['name'] + ' has tracked edits')
    # Exclude the root project's build directory, including old objects with short names.
    paths = [Path(p).resolve() for p in command('lake', 'env', 'printenv', 'LEAN_PATH').split(os.pathsep) if p]
    allowed = [(ROOT / '.lake/packages').resolve(), Path(command(lean, '--print-prefix')).resolve()]
    external = [str(p) for p in paths if any(p.is_relative_to(base) for base in allowed)]
    with tempfile.TemporaryDirectory() as tmp:
        d = Path(tmp)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([tmp] + external))
        env.pop('LEAN_SRC_PATH', None)
        futures = {}

        def compile_one(module, source, expected, deps):
            for dep in deps:
                futures[dep].result()
            shutil.copyfile(source, d / source.name)
            p = subprocess.run([lean, '-j1', '-DwarningAsError=true', '-o', module + '.olean', source.name],
                               cwd=d, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            if p.returncode or re.search(r'warning:|error:|sorryAx', p.stdout):
                raise RuntimeError(f'{module} exited with {p.returncode}\n{p.stdout[-3000:]}')
            found = review.dependencies(p.stdout)
            review.need(found == expected, f'{module} expected {expected}, received {found}')
            return p.stdout

        with ThreadPoolExecutor(max_workers=jobs) as pool:
            for mod, args in modules.items():
                futures[mod] = pool.submit(compile_one, mod, *args)
            for mod, result in futures.items():
                print(result.result().strip())
                print('Checked', mod + '.lean', flush=True)
        review.need({f.stem for f in d.glob('*.olean')} == set(modules), 'Incomplete build')
        imports = ''.join('import ' + m + '\n' for m in modules)
        inventory = 'def reviewModules : Array String := #' + json.dumps(list(modules)) + '\n'
        driver = d / 'Inspect.lean'
        driver.write_text(imports + 'import Lean\n' + inventory + review.read(ROOT / 'verification/Inventory.lean.in'))
        result = subprocess.run([lean, '-j1', '-DwarningAsError=true', driver.name],
                                cwd=d, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        seen = re.findall(r'^module (\S+) \d+$', result.stdout, re.M)
        review.need(result.returncode == 0 and sorted(seen) == sorted(modules),
                    'Combined inventory failed\n' + result.stdout[-2000:])
        print(result.stdout.strip().splitlines()[-1])
        print(f'PASS: {len(modules)} modules, {len(names)} distinct named axiom reports.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--jobs', type=int, default=1, choices=range(1, 7))
    verify(parser.parse_args().jobs)
