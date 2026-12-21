"""Check eight Lean modules from source and regenerate the coefficient certificate."""
import argparse, os, re, shutil, subprocess, sys, tempfile
from pathlib import Path
src=Path(__file__).resolve().parent
def run(args,cwd,env=None):
    r=subprocess.run(args,cwd=cwd,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    if r.returncode:raise RuntimeError(r.stdout)
    return r.stdout.strip()
def main():
    if not __debug__ or os.environ.get('PYTHONOPTIMIZE'):raise RuntimeError('Assertions required')
    arg=argparse.ArgumentParser()
    arg.add_argument('--repo',type=Path,default=src)
    repo=arg.parse_args().repo.resolve()
    for f in ['lean-toolchain','lake-manifest.json']:
        assert (src/f).read_bytes()==(repo/f).read_bytes(),f
    path=run(['lake','env','printenv','LEAN_PATH'],repo)
    lean=run(['lake','env','which','lean'],repo)
    version=run([lean,'--version'],repo)
    assert 'version 4.24.0' in version
    print(version,flush=True)
    with tempfile.TemporaryDirectory() as name:
        d=Path(name)
        env=dict(os.environ,LEAN_PATH=os.pathsep.join([str(d)]+[str((repo/p).resolve()) for p in path.split(os.pathsep) if p]))
        for source,gen,expected in [(src,'generator.py',['Products.lean','weights.json'])]:
            shutil.copyfile(source/gen,d/gen)
            result=run([sys.executable,'-B',gen],d)
            for file in expected:assert (d/file).read_bytes()==(source/file).read_bytes(),file
            print(gen,'regeneration identical',flush=True)
        counts=[0,0]
        for group,source,names in [
             (0,src,'Gain Station'),
             (1,src,'Products Cascade Sectors Bound9256 Multiplier Coupling')]:
            for mod in names.split():
                f=mod+'.lean'
                shutil.copyfile(source/f,d/f)
                code=(d/f).read_text()
                assert not re.search(r'\b(sorry|axiom|admit|native_decide|unsafe)\b',code)
                msg=run([lean,'-j','4','-o',mod+'.olean',f],d,env)
                assert 'warning:' not in msg and 'error:' not in msg
                rows=[l for l in msg.splitlines() if 'depends on axioms:' in l]
                assert len(rows)==code.count('#print axioms')>0
                assert all(l.endswith('[propext, Classical.choice, Quot.sound]') for l in rows)
                print(msg,flush=True)
                counts[group]+=len(rows)
                print('Checked',f,flush=True)
        assert counts==[6,15],counts
        print('Axiom reports: prerequisites and extensions',counts,'total',sum(counts))
if __name__=='__main__':main()
