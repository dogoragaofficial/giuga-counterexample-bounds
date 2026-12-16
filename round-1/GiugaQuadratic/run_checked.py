"""Run both complete C# sweeps and enforce the audited interval count.
Use Python 3.11 on Windows with .NET Framework 4.x. The original source
stays byte-for-byte identical to the one examined by the independent audit.
"""
import hashlib
import os
from pathlib import Path
import subprocess
import tempfile

folder = Path(__file__).resolve().parent
src = folder / 'GiugaSplit.cs'
digest = hashlib.sha256(src.read_bytes()).hexdigest()
if digest != 'b387cc54b0b5be99f73e0b389861e85e42026d9a13924559cf8178b17c27847d':
    raise ValueError('The audited C# source has changed.')
csc = Path(os.environ['WINDIR']) / 'Microsoft.NET/Framework64/v4.0.30319/csc.exe'
expected = (folder/'output.txt').read_text(encoding='utf-8-sig').strip().splitlines()
with tempfile.TemporaryDirectory(prefix='giuga-check-') as tmp:
    exe = Path(tmp) / 'GiugaSplit.exe'
    subprocess.run([str(csc), '/nologo', '/checked+', '/optimize+', '/out:'+str(exe), str(src)], check=True)
    lines = []
    for mode, bound in [('d',10**8), ('t',10**9)]:
        output = subprocess.check_output([str(exe), str(bound), mode], text=True)
        actual = output.strip().splitlines()
        if (len(actual)!=4 or not actual[0].endswith(' required=1584') or
            not actual[1].startswith('mode='+mode+' limit='+str(bound)+' ') or
            not actual[2].endswith(' unresolved=0')):
            raise ValueError('Full-range and interval checks failed.')
        print(output, end='', flush=True)
        lines.extend(actual)
    if lines != expected:
        raise ValueError('Output differs from the audited transcript.')
    print('Both full parameter sweeps and the 1584 interval check passed.')
