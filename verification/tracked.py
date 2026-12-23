"""Verify the checksum inventory, not just the entries it happens to contain."""
from pathlib import Path
import re
import subprocess

paths = subprocess.check_output(['git', 'ls-files', '-z']).decode().split('\0')[:-1]
rows = Path('SHA256SUMS').read_text(encoding='utf-8').splitlines()
if any(not re.fullmatch('[a-f0-9]{64}  .+', line) for line in rows):
    raise SystemExit('Malformed SHA256SUMS entry')
if sorted(line[66:] for line in rows) != sorted(name for name in paths if name != 'SHA256SUMS'):
    raise SystemExit('Manifest must cover every tracked file except SHA256SUMS exactly once')
print(f'Manifest covers {len(rows)} tracked inputs.')
