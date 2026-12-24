"""Reproducible, source-only review kit. Use a single-commit baseline for proof sources."""
import hashlib, io, re, subprocess, sys, zipfile
from pathlib import Path
ROOT = Path(__file__).resolve().parents[1]
BASE = '22cbc3ac8c60a33e54cf5ab44c8e46e919054bba'
PDF = 'sources/Krieg_Same_Hessian_Different_Ground_States_v1.1_2026.pdf'
def take(name):
    data = (ROOT/name).read_bytes()
    expected = subprocess.check_output(['git', 'show', BASE+':'+name], cwd=ROOT)
    if name == 'lakefile.toml':
        # The old kit must export the same historical input. Permit only
        # the exact standalone library additions in the current repository.
        suffix = (b'\n# Standalone matrix geometry. No imports from the two physics libraries.\n'
                  b'[[lean_lib]]\nname = "ProjectionCompatibility"\n')
        geom = (b'\n# Four-fermion geometry from complex amplitudes. Depends only on Mathlib.\n'
                b'[[lean_lib]]\nname = "FermionGeometry"\nmoreLeanArgs = ["-DwarningAsError=true"]\n')
        if data in (expected + suffix, expected + suffix + geom):
            return expected
    if data != expected:
        raise SystemExit('Changed baseline input: '+name)
    return data
def gather(files, name):
    if name in files: return
    files[name] = take(name)
    for m in re.findall(r'^import (MAATSO10\.[\w.]+)',files[name].decode(),re.M):
        gather(files,m.replace('.','/')+'.lean')
def main(out):
    files = {f:take(f) for f in ['lean-toolchain','lake-manifest.json','LICENSE','ATTRIBUTION.md',PDF]}
    gather(files,'MAATSO10/Paper.lean')
    files['lakefile.toml'] = take('lakefile.toml').split(b'# Optional')[0].rstrip()+b'\n'
    files['MAATSO10.lean'] = b'import MAATSO10.Paper\n'
    for f, target in [('Check.lean','Check.lean'),('KIT.md','README.md'),('verify_kit.py','verify.py')]:
        files[target] = (ROOT/'verification'/f).read_bytes()
    files['SHA256SUMS'] = ''.join(hashlib.sha256(files[f]).hexdigest()+'  '+f+'\n'
                                    for f in sorted(files)).encode()
    buf = io.BytesIO()
    with zipfile.ZipFile(buf,'w') as archive:
        for name, data in sorted(files.items()):
            item = zipfile.ZipInfo('SO10-Review/'+name,(2026,12,22,0,0,0))
            item.create_system = 3
            item.external_attr = 0o100644 << 16
            archive.writestr(item,data,compress_type=zipfile.ZIP_DEFLATED,compresslevel=9)
    Path(out).write_bytes(buf.getvalue())
    print(len(files),'files,',len(buf.getvalue()),'bytes, SHA-256',hashlib.sha256(buf.getvalue()).hexdigest())
if __name__ == '__main__': main(sys.argv[1])
