"""Audit the two built Lake libraries, eight independent modules and review entry points.
Call from the project root after lake build MAATSO10 FermionPurity. No tracked output.
"""
import json, os, re, shutil, subprocess, sys, tempfile
from pathlib import Path
src = Path(__file__).resolve().parent
repo = Path.cwd()
allowed = {'propext','Classical.choice','Quot.sound'}
reports = re.compile(r"'([^\s]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)")
forbidden = re.compile(r'\b(?:sorry|sorryAx|admit|axiom|unsafe|native_decide|implemented_by|extern|opaque|ofReduceBool|ofReduceNat|admitAx)\b|^\s*(?:partial\s+def|set_option\s+(?:debug\.skipKernelTC|allowUnsafeReducibility))',re.M)
def need(p,msg):
    if not p: raise SystemExit(msg)
def read(p): return Path(p).read_text(encoding='utf-8')
def out(*cmd): return subprocess.check_output(cmd,text=True).strip()
def run(path, dest, env, cwd, *extra):
    result = subprocess.run([lean,'-j','4',*extra,str(path)],cwd=cwd,env=env,
        stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    (log/(dest+'.txt')).write_text(result.stdout)
    need(result.returncode == 0 and not re.search(r'(?:warning:|error:|sorryAx)',result.stdout),dest+' failed. See '+str(log)+'\n'+result.stdout[-1400:])
    return result.stdout
def dependencies(msg):
    rows = reports.findall(msg)
    for name,deps in rows:
        unexpected = {a.strip() for a in deps.split(',') if a.strip()}-allowed
        need(not unexpected, f'{name} uses {unexpected}')
    return [k for k,_ in rows]
def validate(code,msg,count):
    want = re.findall(r'^#print axioms (\S+)\s*$',code,re.M)
    got = dependencies(msg)
    need(len(want)==count and len(set(want))==count and sorted(got)==sorted(want),f'bad query inventory {len(got)}/{count}')
    return got
def scan():
    paths = sorted([Path('MAATSO10.lean')]+[p for d in ['MAATSO10','Fermion','papers','tools'] for p in Path(d).rglob('*.lean')])
    need(len(paths)==410, 'Review source inventory changed')
    for p in paths+[src/'Check.lean',src/'Conventions.lean',src/'Inventory.lean.in',src/'BenchmarkReview.lean']:
        hit=forbidden.search(read(p))
        need(not hit,f'Unexpected source form in {p}: {hit}')
    print('Source scan passed for 410 original files and three review files and the generated-driver template.',flush=True)
def inventory(d, env, imports, mods, tag, names):
    prelude = ''.join('import '+m+'\n' for m in imports)+'import Lean\n'
    driver=d/'Inspect.lean'
    driver.write_text(prelude+'def reviewModules : Array String := #'+json.dumps(mods)+'\n'+read(src/'Inventory.lean.in'))
    msg = run(driver,tag+'-inventory',env,d)
    seen = re.findall(r'^module (\S+) \d+$',msg,re.M)
    need(sorted(mods)==sorted(seen),'Missing modules in '+tag)
    print(msg.strip().splitlines()[-1],flush=True)
    driver.write_text(prelude+'\n'+''.join('#check '+name+'\n' for name in sorted(set(names))))
    msg=run(driver,tag+'-types',env,d)
    for name in names:
        need(re.search(r'^'+re.escape(name)+r'(?=\s|\.|$)',msg,re.M),f'Missing type {name}')
    print(tag,'types checked',len(set(names)),flush=True)
def standalone(d,env):
    names=[]
    mods='Gain Station Products Cascade Sectors Bound9256 Multiplier Coupling'.split()
    for mod in mods:
        f=mod+'.lean'
        shutil.copyfile(repo/'papers/addendum/verification'/f,d/f)
        msg=run(f,mod,env,d,'-o',mod+'.olean')
        rows=dependencies(msg)
        want=re.findall(r'^#print axioms (\S+)',read(d/f),re.M)
        need(len(rows)>0 and sorted(n.split('.')[-1] for n in rows)==sorted(want),mod)
        names+=rows
    need(len(set(names))==len(names)==21,'Expected 21 isolated reports')
    inventory(d,env,mods,mods,'addendum',names)
def check_objects(required, built):
    expected = set(required)
    for name, count in [('ProjectionCompatibility', 55), ('FermionGeometry', 69)]:
        modules = {name} | {'.'.join(p.with_suffix('').parts) for p in Path(name).rglob('*.lean')}
        need(len(modules) == count, 'Source inventory changed for ' + name)
        if modules.intersection(built):
            expected.update(modules)
    need(sorted(expected) == sorted(built), 'Incomplete build or unexpected project object')

if __name__=='__main__':
    need(len(sys.argv)==2,'Use python3 verification/review.py OUTPUT_DIRECTORY')
    log=Path(sys.argv[1]).resolve()
    log.mkdir(parents=True,exist_ok=True)
    scan()
    lean=out('lake','env','which','lean')
    print(out(lean,'--version'),flush=True)
    need('version 4.24.0' in out(lean,'--version'),'Lean version')
    for dep in json.loads(read('lake-manifest.json'))['packages']:
        path=repo/'.lake/packages'/dep['name']
        need(out('git','-C',str(path),'rev-parse','HEAD')==dep['rev'],dep['name']+' revision')
        need(not out('git','-C',str(path),'status','--porcelain','--untracked-files=no'),dep['name']+' tracked edits')
        print(dep['name'],dep['rev'])
    external=out('lake','env','printenv','LEAN_PATH').split(os.pathsep)
    paths=[str(Path(p).resolve()) for p in external if p]
    env=dict(os.environ,LEAN_PATH=os.pathsep.join(paths))
    main=['MAATSO10']+['.'.join(p.with_suffix('').parts) for p in Path('MAATSO10').rglob('*.lean')]
    ferm=['.'.join(p.relative_to('Fermion').with_suffix('').parts) for p in Path('Fermion').rglob('*.lean')]
    mods=sorted(main+ferm)
    objs=sorted('.'.join(p.relative_to('.lake/build/lib/lean').with_suffix('').parts) for p in Path('.lake/build/lib/lean').rglob('*.olean'))
    # CI builds the two original libraries together. A local checkout may also
    # have complete independent libraries, each checked by its own driver.
    need(len(main)==206 and len(ferm)==188, 'Original module inventory changed')
    check_objects(mods, objs)
    allnames=[]
    for tool,total,baseline in [('Audit',806,'axioms'),('PurityAudit',207,'purity-axioms'),
            ('Statements',0,'statements'),('Proof28Statements',0,'purity-proof28-types'),
            ('FreeLStatements',0,'purity-free-types'),('Residual',3,None),('Affine',16,None),('Check',15,None),('Conventions',19,None),('BenchmarkReview',4,None)]:
        path={'Affine':repo/'papers/affine/Audit.lean','Check':src/'Check.lean',
              'Conventions':src/'Conventions.lean','BenchmarkReview':src/'BenchmarkReview.lean'}.get(tool,repo/'tools'/(tool+'.lean'))
        msg=run(path,tool,env,repo)
        rows=validate(read(path),msg,total)
        if tool=='Conventions':
            need(msg==read(src/'conventions.txt'),'Inspect the changed convention statements and dependencies.')
        if tool in ('Audit','PurityAudit'): allnames+=rows
        if baseline:
            old=read('logs/'+baseline+'.txt')
            need(old.strip()==msg.strip(),tool+' differs from saved output. Inspect and explain before updating.')
        print(tool,'reports',len(rows),'saved text matched' if baseline else 'live',flush=True)
    with tempfile.TemporaryDirectory() as tmp:
        d=Path(tmp)
        inventory(d,env,['MAATSO10','FermionPurity'],mods,'libraries',allnames)
        standalone(d,dict(env,LEAN_PATH=os.pathsep.join([tmp]+paths)))
    print('PASS. Auxiliary tools/Direct.lean and external computations have separate commands.')
