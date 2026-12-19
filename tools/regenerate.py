"""Reproduce the generated .lean files in isolation and compare them byte for byte."""
import subprocess
import sys
import tempfile
from pathlib import Path
from shutil import copyfile

root = Path(__file__).resolve().parents[1]
with tempfile.TemporaryDirectory() as tmp:
    test = Path(tmp)
    (test / 'tools').mkdir()
    (test / 'MAATSO10').mkdir()
    for name in ['rows.py', 'probes.py', 'wedge.py', 'encode.py', 'diagrams.py']:
        script = test / 'tools' / name
        copyfile(root / 'tools' / name, script)
        subprocess.run([sys.executable, str(script)], cwd=test, check=True)
    made = sorted((test / 'MAATSO10').glob('*.lean'))
    if len(made) != 23:
        sys.exit(f'Expected 23 generated files, received {len(made)}')
    for f in made:
        if f.read_bytes() != (root / 'MAATSO10' / f.name).read_bytes():
            sys.exit('Different file: '+f.name)
        print(f.name, 'identical')

