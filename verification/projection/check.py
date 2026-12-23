"""Audit one independent Lake target, including auxiliary declarations."""
from pathlib import Path
import json
import os
import re
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import review

root = Path("ProjectionCompatibility")
driver = Path("verification/projection/Types.lean")


def check_reports(log):
    code = review.read(driver)
    names = review.validate(code, log, 453)
    review.need(names == re.findall(r"^#check (\S+)$", code, re.M), "Type and axiom lists disagree")
    for name in names:
        review.need(re.search(r'^'+re.escape(name)+r'(?=\s|\.|$)', log, re.M), "Missing type "+name)
    print("Checked all 453 type and axiom queries.")


def main():
    if len(sys.argv) != 2:
        raise SystemExit("Run from project root with an output directory argument.")
    dest = Path(sys.argv[1]).resolve()
    dest.mkdir(parents=True, exist_ok=True)
    name = root.name
    files = [root.with_suffix('.lean'), *sorted(root.rglob('*.lean'))]
    modules = ['.'.join(f.with_suffix('').parts) for f in files]
    review.need(len(modules) == 55, 'Expected one umbrella and 54 proof modules')
    imports = re.findall(r'^import (\S+)', review.read(files[0]), re.M)
    review.need(sorted(imports) == sorted(modules[1:]), 'Check the umbrella imports')
    for f in files + [driver, Path('verification/Inventory.lean.in')]:
        code = review.read(f)
        review.need(not review.forbidden.search(code), f"Forbidden source form in {f}")
        for imp in re.findall(r'^import (\S+)', code, re.M):
            review.need(imp in modules or imp.split('.')[0] == 'Mathlib', f"Unexpected import {imp}")
    for pkg in json.loads(review.read('lake-manifest.json'))['packages']:
        d = Path('.lake/packages') / pkg['name']
        review.need(review.out('git','-C',str(d),'rev-parse','HEAD') == pkg['rev'], str(d))
        review.need(not review.out('git','-C',str(d),'status','--porcelain','--untracked-files=no'),
                    f"Tracked edits in {d}")
    built = Path('.lake/build/lib/lean')
    objs = [p for p in (built/name).rglob('*.olean')] + [built/(name+'.olean')]
    review.need(all(p.is_file() for p in objs) and
                sorted('.'.join(p.relative_to(built).with_suffix('').parts) for p in objs)
                == sorted(modules), 'Wrong object inventory')
    env = dict(os.environ, LEAN_PATH=review.out('lake','env','printenv','LEAN_PATH'))
    lean = review.out('lake','env','which','lean')
    version = review.out(lean,'--version')
    review.need('version 4.24.0' in version, version)
    print(version, flush=True)

    def run(file, target):
        result = subprocess.run([lean,'-j2','-DwarningAsError=true',str(file)],
                                env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        (dest/target).write_text(result.stdout, encoding='utf-8')
        review.need(not result.returncode and not re.search(r'warning:|error:|sorryAx',result.stdout),
                    f"Failure in {target}\n"+result.stdout[-1400:])
        return result.stdout

    with tempfile.TemporaryDirectory() as d:
        p = Path(d)/'Inspect.lean'
        p.write_text("import ProjectionCompatibility\nimport Lean\n"
                     "def reviewModules : Array String := #" + json.dumps(modules) + "\n"
                     + review.read('verification/Inventory.lean.in'))
        msg = run(p,'inventory.txt')
        review.need(sorted(re.findall(r'^module (\S+) \d+$',msg,re.M)) == sorted(modules),
                    'Not all modules were audited')
        print(msg.strip().splitlines()[-1], flush=True)
    check_reports(run(driver, 'types.txt'))


if __name__ == '__main__':
    main()
