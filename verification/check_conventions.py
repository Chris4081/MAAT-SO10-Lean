"""From the repository root, after building Paper and Fourth, use
lake env python3 -B verification/check_conventions.py
"""
import difflib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

import review

here = Path('verification')
checks = [('Check', 15, 'contract.txt'), ('Conventions', 19, 'conventions.txt')]


def sources():
    """Recover the local imports of the two small entry points."""
    found = {}
    pending = [(name, here / (name + '.lean')) for name, _, _ in checks]
    while pending:
        name, path = pending.pop()
        if name in found:
            continue
        code = review.read(path)
        review.need(not review.forbidden.search(code), f'Unexpected source form in {path}')
        found[name] = code
        for mod in re.findall(r'^import (\S+)', code, re.M):
            if mod.startswith('MAATSO10.'):
                pending.append((mod, Path(mod.replace('.', '/') + '.lean')))
            else:
                review.need(mod.startswith(('Mathlib.', 'Lean.', 'Std.', 'Batteries.')),
                            f'Inspect unexpected import {mod} in {path}')
    review.need(len(found) == 82, 'Review the changed local dependency inventory')
    return found


def compare(name, output):
    original = review.read(here / name)
    if output != original:
        raise SystemExit(''.join(difflib.unified_diff(
            original.splitlines(True), output.splitlines(True), name, 'live')))


def main():
    code = sources()
    review.need('version 4.24.0' in review.out('lean', '--version'), 'Check lean-toolchain')
    review.need(os.environ.get('LEAN_PATH'), 'Use lake env to load the two build targets')
    with tempfile.TemporaryDirectory() as tmp:
        env = dict(os.environ, LEAN_PATH=tmp + os.pathsep + os.environ['LEAN_PATH'])

        def run(*args):
            p = subprocess.run(['lean', '-j2', '-DwarningAsError=true', *args], env=env,
                               stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
            review.need(p.returncode == 0, p.stdout)
            return p.stdout

        for name, count, filename in checks:
            output = run('-R', here, '-o', Path(tmp) / (name + '.olean'), here / (name + '.lean'))
            review.validate(code[name], output, count)
            compare(filename, output)
            print(f'{name} matched the saved statements and {count} dependency reports.', flush=True)

        driver = Path(tmp) / 'Inspect.lean'
        driver.write_text('import Check\nimport Conventions\nimport Lean\n'
                          'def reviewModules : Array String := #' + json.dumps(sorted(code)) +
                          '\n' + review.read(here / 'Inventory.lean.in'), encoding='utf-8')
        output = run(driver)
        names = re.findall(r'^module (\S+) \d+$', output, re.M)
        review.need(sorted(names) == sorted(code), 'Unexpected compiled module inventory')
        compare('conventions-inventory.txt', output)
        print(output.splitlines()[-1])


if __name__ == '__main__':
    main()
