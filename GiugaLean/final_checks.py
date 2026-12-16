"""Audit the exact dependency sets printed by FinalAudit.lean."""
from compare_proofs import reports, STANDARD
from audit_supplement import COMPILED

PURE = {'Giuga.' + k for k in (
    'AppendixA.Enlarged.cert8146', 'AppendixA.Enlarged.cert8266',
    'AppendixA.enlarged8146', 'AppendixA.enlarged8266',
    'AppendixA.bridge8146', 'AppendixA.bridge8273',
    'Final.exact_count', 'Final.low_count', 'Final.count_of_size', 'Final.missing_core',
    'AppendixC.Sieve.Packing.certified', 'AppendixC.Sieve.Packing.covered',
    'AppendixC.Sieve.accept_sound', 'AppendixC.Sieve.excludesSmall')}
SCAN = {'Giuga.' + k for k in ('AppendixC.Sieve.solo_bound', 'AppendixC.power_sum_excludesSmall',
                                'AppendixC.power_sum_cube', 'Final.conditional')}
NATIVE_SCAN = {'Giuga.AppendixC.Sieve.scanned._native.native_decide.ax_1_1'}
ALL = 'Giuga.Final.all_bounds'
BEGIN = 'GIUGA_FINAL_BEGIN'
END = 'GIUGA_FINAL_END'


def check(text):
    if any(w in text for w in ('sorryAx', 'uses `sorry`', '[FAIL]', 'error:')):
        raise ValueError('incomplete proof in final report')
    if any(text.splitlines().count(k) != 1 for k in (BEGIN,END)) or text.index(END)<text.index(BEGIN):
        raise ValueError('missing or misplaced final markers')
    data = reports(text.split(BEGIN)[1].split(END)[0], (*sorted(PURE), *sorted(SCAN), ALL))
    for k in PURE:
        if not data[k] <= STANDARD:
            raise ValueError(f'{k} has additional axioms {sorted(data[k]-STANDARD)}')
    for k in SCAN | {ALL}:
        expected = STANDARD | NATIVE_SCAN | (COMPILED if k == ALL else set())
        if data[k] != expected:
            raise ValueError(f'{k} differs by {sorted(data[k]^expected)}')
    print(f'Matched {len(data)} final assumption reports.')
    print('Appendix A and the missing-core results use only standard axioms.')
    print('The Appendix C.1 bound uses one compiled quotient check.')
    print(f'The conjunction uses {len(COMPILED|NATIVE_SCAN)} named compiled checks.')


if __name__ == '__main__':
    import sys
    from pathlib import Path
    if len(sys.argv) != 2:
        raise SystemExit('Pass a saved FinalAudit transcript or full replay log.')
    check(Path(sys.argv[1]).read_text(encoding='utf-8-sig'))
