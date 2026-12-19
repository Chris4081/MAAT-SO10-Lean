"""Repack the tracked release inventory only. Rebuild logs first if appropriate."""
from pathlib import Path
import hashlib, zipfile
base=Path(__file__).resolve().parents[1]
sums=base/'SHA256SUMS'
names=[s[66:] for s in sums.read_text().splitlines()]
if len(names)!=len(set(names)) or any(not (base/name).resolve().is_relative_to(base) for name in names):
    raise ValueError('Invalid release inventory')
files={name:(base/name).read_bytes() for name in names}
files['SHA256SUMS']=''.join(hashlib.sha256(blob).hexdigest()+'  '+name+'\n'
    for name,blob in files.items()).encode()
out=base.parent/'MAAT-SO10-Lean_threshold_repacked.zip'
with zipfile.ZipFile(out,'x',compression=zipfile.ZIP_DEFLATED) as z:
    for name,blob in files.items():
        z.writestr('MAAT-SO10-Lean/'+name,blob)
with zipfile.ZipFile(out) as z:
    assert z.testzip() is None
    assert all(z.read('MAAT-SO10-Lean/'+p)==b for p,b in files.items())
print(len(files),'checked files in',out.name)
