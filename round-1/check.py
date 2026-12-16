"""Run all published-in-this-packet integer checks. See README.md for requirements."""
import os
import subprocess
import sys
import importlib.util
from pathlib import Path

base = Path(__file__).resolve().parent
if not __debug__ or os.environ.get('PYTHONOPTIMIZE'):
    sys.exit('Please enable assertions, including in child processes.')
if importlib.util.find_spec('gmpy2') is None:
    sys.exit('The two independent prime-product checks need gmpy2. See README.md.')
if os.name != 'nt':
    sys.exit('The full replay uses Windows .NET Framework. See README.md for individual runs.')

def check(folder, script, transcript, *args):
    print('Checking', script, flush=True)
    path = base / folder
    text = subprocess.check_output([sys.executable, '-B', script, *args], cwd=path, text=True)
    reference = (path/transcript).read_text(encoding='utf-8-sig')
    if text.strip().splitlines() != reference.strip().splitlines():
        raise ValueError('Different output for '+script)
    print('  Matched', len(reference.strip().splitlines()), 'lines.', flush=True)

check('Giuga-8146', 'verify_refinements.py', 'expected_refinements.txt')
check('Giuga-8146-audit', 'audit_8146.py', 'audit_output.txt')
check('Giuga-740000', 'verify_740000.py', 'expected.txt')
for part in ('crt','bounds'):
    check('Giuga-740000-audit', 'audit740_'+part+'.py', part+'_checks.txt', '../Giuga-740000')
check('GiugaQuadratic-audit', 'quadratic_check.py', 'independent_output.txt')
subprocess.run([sys.executable, '-B', 'run_checked.py'], cwd=base/'GiugaQuadratic', check=True)
print('All integer checks and both complete parameter scans passed.')
