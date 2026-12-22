"""Reproduce the 21–22 December certificates without writing into the source tree."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
# Each generator runs with a clean output path. Never compare a file with itself.
GENERATORS = {
    'zero': {
        'generator': ('Products.lean', 'weights.json'),
        'make_cuts': ('Shared.lean',),
        'new_cuts': ('NewCuts.lean',),
        'new_products': ('NewProducts.lean', 'new_weights.json'),
        'new_supports': ('NewSupports.lean',),
        'occ_products': ('Occupations.lean', 'occ_weights.json'),
        'eighth': ('Eighth.lean',),
        'cells': ('Cells.lean',),
    },
    'positive': {'cuts91': ('Cuts91.lean',), 'products91': ('Products91.lean', 'weights91.json')},
    'shared': {'cuts': ('Cuts.lean',), 'factors': ('Factors.lean',),
               'generator': ('Products.lean', 'weights.json')},
    'bessel': {'adjust': ('FreshCuts.lean',), 'spectral': ('FreshProducts.lean', 'weights.json')},
    'columns': {'generate': ('Certificates.lean',)},
}
CHECKS = {
    'zero': ('check', 'certificate', 'challenge', 'cancellation'),
    'positive': ('certificate', 'crosscheck'),
    'shared': ('check', 'rational'),
    'bessel': ('check', 'rational'),
    'columns': ('exact', 'audit', 'rational'),
    'polar': ('exact', 'rational'),
}
NUMERICAL = {
    'shared': ('Test', 'stress'), 'bessel': ('field', 'stress'),
    'columns': ('stress5', 'stress'), 'polar': ('check', 'stress'),
}


def reproduce(fields):
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    with tempfile.TemporaryDirectory() as tmp:
        base = Path(tmp) / 'checks'
        shutil.copytree(HERE / 'checks', base)
        env = dict(os.environ, PYTHONPATH=str(base), OPENBLAS_NUM_THREADS='1',
                   OMP_NUM_THREADS='1', VECLIB_MAXIMUM_THREADS='1')
        env.pop('PYTHONOPTIMIZE', None)

        def run(stage, script):
            print(f'--- {stage}/{script}.py', flush=True)
            subprocess.run([sys.executable, '-B', script + '.py'], cwd=base / stage,
                           check=True, env=env)

        for stage, group in GENERATORS.items():
            for script, outputs in group.items():
                for name in outputs:
                    (base / stage / name).unlink(missing_ok=True)
                run(stage, script)
                for name in outputs:
                    data = (base / stage / name).read_bytes()
                    ref = HERE / 'lean' / name if name.endswith('.lean') else HERE / 'checks' / stage / name
                    if stage == 'shared' and name == 'Products.lean':
                        # Keep this stage's algebra separate from the preceding SharedR namespace.
                        ref = HERE / 'lean' / 'CloudProducts.lean'
                        data = data.replace(b'SharedR', b'CloudProducts')
                    if data != ref.read_bytes():
                        raise ValueError(f'Generated file differs: {stage}/{ref.name}')
                    print('Verified', stage, ref.name, flush=True)
        for stage, group in CHECKS.items():
            for script in group:
                run(stage, script)
        if fields:
            print('Numerical tests for falsification only', flush=True)
            for stage, group in NUMERICAL.items():
                for script in group:
                    run(stage, script)
        print('PASS: generators and certificate checks' + (' plus numerical tests' if fields else ''))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--fields', action='store_true', help='also run eight numerical stress tests')
    reproduce(parser.parse_args().fields)
