#!/usr/bin/env python3
"""Verify the bundled sources, local PDF and saved finite probes without rerunning them."""
from hashlib import sha256
import json
from pathlib import Path
import re
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parents[1]
PAPER = ROOT / 'preprint'
RESULTS = ROOT / 'results/preprint'
PROBES = {'balls', 'capacity', 'directions', 'portal', 'strict', 'switches',
          'ties', 'ties-threshold'}
ARCHIVES = {'balls-v0', 'capacity-v0', 'directions-v0', 'portal-v0', 'strict-v0'}


def require(condition, description):
    if not condition:
        raise ValueError(description)


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def probe(name):
    d = json.loads((RESULTS / (name + '.json')).read_text())
    source = RESULTS / (name + '.py') if name in ARCHIVES else ROOT / d['command'].split()[-1]
    require(d['source_sha256'] == digest(source), f'{name}: source')
    if 'strict_dependency_sha256' in d:
        require(d['strict_dependency_sha256'] == digest(ROOT / 'src/strict_experiment.py'),
                f'{name}: strict dependency')
    if name == 'balls':
        require(d['balls_tex_sha256'] == digest(PAPER / 'balls.tex'), 'balls: text')
    if name.startswith('balls'):
        payload = {'cases': d['cases']}
    elif name == 'switches':
        payload = d['results']
    else:
        # These programs serialize run() first, then append metadata starting at status.
        payload = {key: d[key] for key in list(d)[:list(d).index('status')]}
    if name == 'portal-v0':
        # Original run() keyed parent pointers by integer vertex, before JSON key conversion.
        for failure in payload['failures']:
            failure['parents'] = {int(k): v for k, v in failure['parents'].items()}
    raw = json.dumps(payload, sort_keys=True, separators=(',', ':')).encode()
    require(sha256(raw).hexdigest() == d['replay_sha256'], f'{name}: replay payload')
    if name in PROBES:
        require(d['status'] == 'passed' and not d.get('failures'), f'{name}: status')
    print(name, d['status'], d['replay_sha256'][:12])


def main():
    for name in sorted(PROBES | ARCHIVES):
        probe(name)
    entries = [*PAPER.glob('*.tex'), PAPER / 'sources.bib', PAPER / 'Makefile', PAPER / 'README.md']
    archive = PAPER / 'paths-source.zip'
    with ZipFile(archive) as bundle:
        require(bundle.testzip() is None, 'archive CRC')
        require(sorted(bundle.namelist()) == sorted('paths/' + p.name for p in entries), 'members')
        for p in entries:
            require(bundle.read('paths/' + p.name) == p.read_bytes(), str(p))
    tex = '\n'.join(p.read_text() for p in entries if p.suffix == '.tex')
    keys = set(re.findall(r'@\w+\{(\w+),', (PAPER / 'sources.bib').read_text()))
    cites = {key.strip() for group in re.findall(r'\\cite(?:\[[^]]*\])?\{([^}]+)\}', tex)
             for key in group.split(',')}
    require(cites and cites <= keys, f'missing citation keys: {cites-keys}')
    pdf = PAPER / 'paths.pdf'
    require(pdf.read_bytes().startswith(b'%PDF-') and pdf.read_bytes().rstrip().endswith(b'%%EOF'),
            'PDF envelope')
    print(f'{len(PROBES)} current records, {len(ARCHIVES)} archived, '
          f'{len(entries)} source files, {len(cites)} cited keys')
    for p in [pdf, archive]:
        print(p.name, p.stat().st_size, digest(p))


if __name__ == '__main__':
    main()
