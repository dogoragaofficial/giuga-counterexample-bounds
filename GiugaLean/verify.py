"""Re-elaborate the proof from source. Run with lake env python3 verify.py."""
from pathlib import Path
import concurrent.futures, tempfile, subprocess, sys, os, re, time, argparse, threading
root = Path(__file__).resolve().parent
os.chdir(root)
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--jobs', type=int, default=2)
parser.add_argument('--target', default='Bounds', help='Lean module with no extension')
opts = parser.parse_args()
sources = {'.'.join(p.with_suffix('').parts):p for p in [*Path('.').glob('*.lean'), *Path('Giuga').glob('*.lean')]}
deps={}
def add(m):
    if m in deps:return
    src = sources[m].read_text(encoding='utf-8')
    ds = set(i for i in re.findall(r'^(?:public )?import ([\w.]+)',src,re.M) if i in sources)
    deps[m]=ds
    for d in ds:add(d)
for tgt in opts.target.split(','): add(tgt)
print(subprocess.check_output(['lean','--version'],text=True).strip(),flush=True)
def build(module):
    p=sources[module]
    obj=base/p.with_suffix('.olean')
    obj.parent.mkdir(exist_ok=True,parents=True)
    t=time.monotonic()
    out=subprocess.run(['lean','-j1','-s','256000','-o',str(obj),str(p)],stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,encoding='utf-8')
    with mutex:
        print(('[FAIL]' if out.returncode else '[OK]')+f' {p} ({time.monotonic()-t:.1f} s)',flush=True)
        if out.returncode or 'depends on axioms:' in out.stdout or 'uses `sorry`' in out.stdout or module in ('Bounds','Audit'):
            print(out.stdout,flush=True)
    out.check_returncode()
    if 'uses `sorry`' in out.stdout: raise RuntimeError(f'Incomplete proof in {p}')
    return module
with tempfile.TemporaryDirectory(dir=root,prefix='.verify-') as tmp:
    base=Path(tmp)
    os.environ['LEAN_PATH']=str(base)+os.pathsep+os.environ.get('LEAN_PATH','')
    start=time.monotonic()
    mutex=threading.Lock()
    done=set()
    running={}
    with concurrent.futures.ThreadPoolExecutor(max_workers=opts.jobs) as executor:
        while deps or running:
            ready=sorted((m for m,v in deps.items() if v <= done),key=lambda m:(not m.startswith('Giuga.'),-sources[m].stat().st_size,m))
            for m in ready[:opts.jobs-len(running)]:
                running[executor.submit(build,m)]=m
                del deps[m]
            if not running:raise RuntimeError('No independent modules remaining')
            for task in concurrent.futures.wait(running,return_when=concurrent.futures.FIRST_COMPLETED).done:
                done.add(task.result())
                running.pop(task)
    print(f'Checked {len(done)} source modules in {time.monotonic()-start:.1f} seconds.',flush=True)
