#!/usr/bin/env python3
"""Compare the bundled third-party inputs with two archives supplied by the reader.

Uses the Python 3.11 standard library. The archives are read as data. Nothing
is extracted, downloaded or executed. See LICENSES.md for credits and links.
"""
import argparse
from hashlib import file_digest, sha256
from pathlib import Path
from zipfile import ZipFile

from check_tables import POLYNOMIALS, inputs, require

ROOT = Path(__file__).resolve().parents[1]
HUGHES = 'a09f71155ebfe10277546ddc91e1b755fe3afd24'
GRAU = '4cb4cdd9e6f14d46bffee10a63f8b5a8e45228c61bdac943a301aa8d3a1b4e88'
PRICE_FILE = '640adca0499c9e7970223143c3a03246673bb61d3e95fc1b7fd5198cc2ff7fad'


def compare(z, member, expected):
    require(z.namelist().count(member) == 1, f'Missing or duplicate {member}')
    require(z.getinfo(member).file_size == len(expected), f'Length mismatch in {member}')
    require(z.read(member) == expected, f'Byte mismatch in {member}')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('grau_zip', type=Path, help='Zenodo v1 Giuga.zip')
    parser.add_argument('hughes_zip', type=Path, help='Pinned GitHub archive for Hughes')
    args = parser.parse_args()
    with args.grau_zip.open('rb') as f:
        require(file_digest(f, 'sha256').hexdigest() == GRAU, 'Unexpected Zenodo archive digest')
    with ZipFile(args.grau_zip) as z:
        prefix = 'Giuga_MathComp/supplement/digits/'
        for i, (polynomial, rules) in enumerate(inputs()):
            compare(z, prefix + POLYNOMIALS[i], polynomial)
            compare(z, prefix + f'rules_0{i}.txt', rules)
    print('PASS  All four embedded data files match Zenodo 10.5281/zenodo.24840798.')
    with ZipFile(args.hughes_zip) as z:
        prefix = f'giuga-conjecture-counterexample-{HUGHES}/'
        project = ROOT / 'GiugaLean'
        files = [project / 'Giuga.lean', *sorted((project / 'Giuga').glob('*.lean'))]
        require(len(files) == 13, 'Expected 13 imported Lean files')
        for path in [*files, project / 'LICENSE']:
            compare(z, prefix + path.relative_to(project).as_posix(), path.read_bytes())
        name = prefix + 'Giuga/MaxLeanCertL5.lean'
        require(z.namelist().count(name) == 1 and z.getinfo(name).file_size == 350894,
                'Unexpected fifth certificate')
        require(sha256(z.read(name)).hexdigest() == PRICE_FILE, 'Unexpected fifth certificate digest')
        require(not any(Path(n).name.lower().split('.')[0] == 'notice' for n in z.namelist()),
                'Upstream notice found. Inspect it before redistributing.')
    print('PASS  13 Hughes sources and LICENSE match. Fifth certificate digest confirmed.')
    print('This checks provenance only. It does not check the modified Prefix.lean or run Lean.')


if __name__ == '__main__':
    main()
