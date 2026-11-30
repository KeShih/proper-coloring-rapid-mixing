"""Check the signed-off integer inputs and rerun the finite-box proof."""
import argparse
import hashlib
import json
import os
import subprocess
import tempfile
from pathlib import Path

import verify

ROOT = Path(__file__).resolve().parent


def sha256(path):
    sha = hashlib.sha256()
    with path.open('rb') as data:
        for chunk in iter(lambda: data.read(1 << 20), b''):
            sha.update(chunk)
    return sha.hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--first', type=int, default=0, help='initial slab, a multiple of three')
    parser.add_argument('--end', type=int, default=720, help='end slab, a multiple of three')
    args = parser.parse_args()
    if not (0 <= args.first < args.end <= 720 and args.first % 3 == args.end % 3 == 0):
        parser.error('The endpoints must select one or more whole three-slab batches.')
    manifest = json.loads((ROOT/'manifest.json').read_bytes())
    if any(sha256(ROOT/name) != value for name, value in manifest['sha256'].items()):
        raise RuntimeError('A verifier source file or the witness has changed.')
    batches = manifest['batches']
    if (manifest.get('certified') is not True or manifest.get('s') != '.1555'
            or any(b.get('certified') is not True or type(b.get('boxes')) is not int or b['boxes'] <= 0
                for b in batches) or sum(b['boxes'] for b in batches) != manifest['covered_boxes']):
        raise ValueError('The manifest does not describe a successful complete calculation.')
    if [(b['first'],b['end']) for b in batches] != [(i,i+3) for i in range(0,720,3)]:
        raise ValueError('Batch list does not partition the slab range.')
    policy = json.loads((ROOT/'witness.json').read_bytes())
    with tempfile.TemporaryDirectory() as directory:
        table = Path(directory)/'input'
        binary = Path(directory)/'cover'
        subprocess.run([os.environ.get('CXX','c++'),'-std=c++17','-O3','-ftrapv',
                        str(ROOT/'cover.cpp'),'-o',str(binary)], check=True)
        for b in batches[args.first//3:args.end//3]:
            with table.open('w') as out:
                verify.write_table(out,policy,b['first'],b['end'])
            if sha256(table) != b['input_sha256']:
                raise RuntimeError(f"Input digest differs on [{b['first']},{b['end']}).")
            with table.open('rb') as data:
                output = subprocess.check_output([str(binary)], stdin=data, text=True)
            expected = f"Certified {b['boxes']} boxes on slabs [{b['first']},{b['end']}) with margin >2e-7."
            if output.strip() != expected:
                raise RuntimeError(f'Unexpected cover result {output!r}.')
            print(output.strip(),flush=True)


if __name__ == '__main__':
    main()
