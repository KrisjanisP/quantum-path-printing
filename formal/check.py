#!/usr/bin/env python3
"""Build and audit catalogue results, or inspect a source-bound receipt."""
import argparse
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
PIN = '4dcd48f9a8a6bc61472af7148f179a36c4b47c75'
TOOLCHAIN = 'leanprover/lean4:v4.36.0-rc2'
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
NAME = re.compile(r'[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*\Z')

# Ask Lean itself for the names, types and source locations. Parsing source
# headers would miss nested namespaces, attributes and section variables.
API_SCRIPT = r'''
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  for i in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    unless mod.toString.startsWith "PathPrinting." do continue
    for name in env.header.moduleData[i]!.constNames do
      -- The audit is a non-module import: private proof auxiliaries are
      -- present in the kernel environment, even when not exported.
      let some raw := env.checked.get.find? name | throwError "Missing kernel declaration {name}"
      let mut localUses := #[]
      if let some v := raw.value? (allowOpaque := true) then
        for ref in v.getUsedConstants do
          let some j := env.getModuleIdxFor? ref | throwError "Missing module for {ref} in {name}"
          if env.header.moduleNames[j.toNat]!.toString.startsWith "PathPrinting." then
            localUses := localUses.push ref.toString
      IO.println s!"TERM {(toJson (name.toString, localUses)).compress}"
      if (← liftCoreM <| isAutoDeclOrPrivate_Internal name) || name.isInternalDetail then continue
      let some info := (env.setExporting true).find? name | continue
      let kind ← match info with
        | .thmInfo _ => pure "theorem"
        | .defnInfo _ => pure "def"
        | .inductInfo _ => pure "inductive"
        | _ => continue
      let some r ← findDeclarationRanges? name | continue
      let axioms ← collectAxioms name
      let type ← liftTermElabM do
        return (← Lean.Meta.ppExpr info.type).pretty
      let refs := info.type.getUsedConstants.filter fun n => n.toString.startsWith "PathPrinting."
      let bodyRefs := match info with
        | .defnInfo d => d.value.getUsedConstants.filter fun n =>
            n != name && n.toString.startsWith "PathPrinting."
        | _ => #[]
      let j := Json.mkObj [
        ("name", toJson name.toString), ("module", toJson mod.toString),
        ("kind", toJson kind), ("type", toJson type),
        ("axioms", toJson (axioms.map Name.toString)), ("refs", toJson (refs.map Name.toString)),
        ("body_refs", toJson (bodyRefs.map Name.toString)),
        ("line", toJson r.range.pos.line), ("end_line", toJson r.range.endPos.line)]
      IO.println s!"API {j.compress}"
'''


def need(condition, message):
    if not condition:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def object_digest(value):
    return digest(json.dumps(value, sort_keys=True, ensure_ascii=False).encode())


def catalogue(include_topics=False, include_resume=False):
    data = json.loads((ROOT / 'catalogue.json').read_text())
    results = data['results']
    need(isinstance(results, list) and results, 'Catalogue must contain results')
    names, ids = set(), set()
    for r in results:
        need(isinstance(r, dict), 'Invalid catalogue result')
        for field in ('id', 'name', 'module', 'paper', 'scope'):
            need(isinstance(r.get(field), str) and r[field].strip(), f'Invalid {field}')
        need(NAME.fullmatch(r['name']) and NAME.fullmatch(r['module']), 'Invalid Lean name or module')
        need(r['name'] not in names and r['id'] not in ids, 'Duplicate name or id')
        names.add(r['name']); ids.add(r['id'])
        need(Path(r['paper']).name == r['paper'] and r['paper'] not in ('.', '..'), 'Invalid paper path')
        lines = r.get('lines')
        need(isinstance(lines, list) and len(lines) == 2 and
             all(type(n) is int for n in lines) and 1 <= lines[0] <= lines[1], 'Invalid line span')
    topics = data.get('topics', {})
    need(isinstance(topics, dict), 'Topics must be an object')
    for topic, refs in topics.items():
        need(isinstance(topic, str) and topic.strip() == topic and bool(topic), 'Invalid topic key')
        need(isinstance(refs, list) and all(isinstance(ref, str) and ref in ids for ref in refs)
             and len(refs) == len(set(refs)), f'Invalid or duplicate result IDs in topic: {topic}')
    resume = data.get('resume')
    need(isinstance(resume, dict) and set(resume) == {k for k in topics if k.startswith('thm:')},
         'Resume keys must match theorem topic keys')
    for topic, guidance in resume.items():
        need(isinstance(guidance, dict) and {'use', 'next'} <= set(guidance) <= {'use', 'next', 'trace', 'uses'},
             f'Invalid resume guidance: {topic}')
        use = guidance['use']
        need(isinstance(use, list) and use and
             all(isinstance(ref, str) and ref in topics[topic] for ref in use) and
             len(use) == len(set(use)), f'Invalid resume result IDs: {topic}')
        need(isinstance(guidance['next'], str) and guidance['next'].strip(),
             f'Invalid resume next obligation: {topic}')
        for action in ('trace', 'uses'):
            groups = guidance.get(action, {})
            need(isinstance(groups, dict), f'Invalid {action} groups: {topic}')
            for start, targets in groups.items():
                need(isinstance(targets, list) and targets and
                     all(isinstance(t, str) and t != start for t in targets) and
                     len(set(targets)) == len(targets), f'Invalid {action} targets: {start}')
                for key in [start, *targets]:
                    need(key in ids if action == 'trace' else NAME.fullmatch(key),
                         f'Invalid {action} endpoint: {key}')
    if include_resume:
        return results, topics, resume
    return (results, topics) if include_topics else results


def paper_labels():
    labels = {}
    for path in sorted((ROOT.parent / 'preprint').glob('*.tex')):
        for number, line in enumerate(path.read_text().splitlines(), 1):
            for match in re.finditer(r'\\label\{((?:lem|eq|thm):[^}]+)\}', line):
                key = match[1]
                location = f'{path.name}:{number}'
                need(key not in labels, f'Duplicate paper label {key}: {labels.get(key)} and {location}')
                labels[key] = location
    return labels


def topic_mismatch(topics, labels):
    missing = sorted(labels.keys() - topics.keys())
    extra = sorted(topics.keys() - labels.keys())
    return missing, extra


def list_topics():
    _, topics = catalogue(include_topics=True)
    labels = paper_labels()
    print('Related statements only; mappings do not certify manuscript claims.')
    for key, location in sorted(labels.items()):
        refs = topics.get(key, [])
        print(f"{key}  {location}  {', '.join(refs) if refs else 'OPEN'}")
    missing, extra = topic_mismatch(topics, labels)
    if missing or extra:
        print(f"WARNING: missing topic keys: {', '.join(missing) or 'none'}; "
              f"extra topic keys: {', '.join(extra) or 'none'}", file=sys.stderr)
        return 2
    return 0


def pins():
    need((ROOT / 'lean-toolchain').read_text().strip() == TOOLCHAIN, 'Lean toolchain pin differs')
    manifest = json.loads((ROOT / 'lake-manifest.json').read_text())
    mathlibs = [p for p in manifest['packages'] if p['name'] == 'mathlib']
    need(len(mathlibs) == 1 and mathlibs[0].get('type') == 'git' and
         mathlibs[0].get('rev') == PIN, 'Mathlib manifest pin differs')
    return manifest


def fingerprints(results):
    paths = []
    for directory, dirs, files in os.walk(ROOT):
        dirs[:] = sorted(d for d in dirs if d != '.lake')
        paths.extend(Path(directory) / f for f in files if f.endswith('.lean'))
    need((ROOT / 'PathPrinting.lean') in paths, 'Missing aggregate PathPrinting.lean')
    for r in results:
        module_path = ROOT.joinpath(*r['module'].split('.')).with_suffix('.lean')
        need(module_path in paths, f"Missing local module for {r['name']}: {r['module']}")
    configs = [ROOT / n for n in ('lakefile.toml', 'lakefile.lean') if (ROOT / n).is_file()]
    need(len(configs) == 1, 'Expected exactly one lakefile.toml or lakefile.lean')
    paths += configs + [ROOT / n for n in ('lean-toolchain', 'lake-manifest.json', 'catalogue.json', 'check.py')]
    sources = {p.relative_to(ROOT).as_posix(): digest(p.read_bytes()) for p in sorted(set(paths))}
    spans = {}
    for r in results:
        paper = ROOT.parent / 'preprint' / r['paper']
        lines = paper.read_bytes().splitlines(keepends=True)
        start, end = r['lines']
        need(end <= len(lines), f"Paper span out of range: {r['id']}")
        spans[r['id']] = digest(b''.join(lines[start - 1:end]))
    return sources, spans


def closure(module, sources, resolved=None):
    """Conservative header grammar: module, simple imports, then public section."""
    # One cache per fingerprint snapshot. Overlapping import paths only need
    # to be read and parsed once; an unsuccessful visit never enters the cache.
    if resolved is None:
        resolved = {}
    need(all(p == 'PathPrinting.lean' or p.startswith('PathPrinting/')
              for p in sources if p.endswith('.lean') and p != 'lakefile.lean'),
         'Local sources outside PathPrinting prevent isolated caching')
    active = set()

    def visit(name):
        need(name.startswith('PathPrinting.'), f'Unsupported local module: {name}')
        if name in resolved:
            return resolved[name]
        need(name not in active, f'Import cycle at {name}')
        active.add(name)
        path = name.replace('.', '/') + '.lean'
        need(path in sources, f'Missing local import: {name}')
        text = (ROOT / path).read_bytes()
        need(digest(text) == sources[path], f'Source changed while reading: {path}')
        found = {path: sources[path]}
        lines = [line.strip() for line in text.decode('utf-8').splitlines() if line.strip()]
        need(lines and lines[0] == 'module', f'Unsupported module header: {name}')
        i = 1
        while i < len(lines):
            m = re.fullmatch(r'(?:public )?import ([A-Za-z_][A-Za-z0-9_.]*)', lines[i])
            if not m:
                break
            dep = m[1]
            need(NAME.fullmatch(dep) is not None, f'Unsupported import: {dep}')
            if dep.startswith('PathPrinting.'):
                found.update(visit(dep))
            else:
                need(dep == 'Mathlib' or dep.startswith('Mathlib.') or
                     dep == 'Lean' or dep.startswith('Lean.'),
                     f'Unsupported external import: {dep}')
            i += 1
        need(i > 1 and i < len(lines) and lines[i] == '@[expose] public section',
             f'Unsupported import header: {name}')
        active.remove(name)
        resolved[name] = dict(sorted(found.items()))
        return resolved[name]

    return visit(module)


def validate_entry(entry, result):
    need(isinstance(entry, dict) and entry.get('claim') == result, 'Receipt claim differs from catalogue')
    need(isinstance(entry.get('type'), str) and entry['type'].strip() and
         '⋯' not in entry['type'], 'Missing or truncated printed type')
    axioms = entry.get('axioms')
    need(isinstance(axioms, list) and all(isinstance(a, str) for a in axioms) and
         len(set(axioms)) == len(axioms) and set(axioms) <= ALLOWED,
          f"Invalid axioms for {result['name']}")


def api_records(receipt):
    api = receipt.get('api')
    need(isinstance(api, list) and api and receipt.get('api_sha256') == object_digest(api),
         'Missing or changed public API index')
    records = {row['name']: row for row in api}
    need(len(records) == len(api), 'Duplicate API names')
    return records


def checked_refs(row, rows, field, imported=None):
    """Validate a sorted public frontier, optionally against its source closure."""
    values = field == 'value_refs'
    refs = row.get(field)
    kinds = ('def', 'theorem', 'inductive') if values else ('theorem',)
    need(isinstance(refs, list) and all(isinstance(ref, str) for ref in refs)
         and refs == sorted(set(refs)) and (not refs or row['kind'] == ('def' if values else 'theorem'))
         and all(ref != row['name'] and ref in rows and rows[ref]['kind'] in kinds
                 and (imported is None or rows[ref]['module'].replace('.', '/') + '.lean' in imported)
                 for ref in refs), f"Invalid {field} for {row['name']}")
    return refs


def check_routes(rows, results, guidance):
    """Keep the saved resume questions true of the validated kernel-value graph."""
    names = {r['id']: r['name'] for r in results}
    for guide in guidance.values():
        for action, field in (('trace', 'proof_refs'), ('uses', 'value_refs')):
            for start, targets in guide.get(action, {}).items():
                def resolve(key):
                    return names[key] if action == 'trace' else 'PathPrinting.' + key
                root = resolve(start)
                need(root in rows, f'Missing --{action} start: {start}')
                queue = [root]
                seen = {root}
                for name in queue:
                    for child in rows[name][field]:
                        if child not in seen:
                            queue.append(child)
                            seen.add(child)
                for target in targets:
                    need(resolve(target) in seen, f'Missing resume path: --{action} {start} {target}')


def validate_api(receipt, sources, results, closures):
    rows = api_records(receipt)
    modules = {}
    for name, row in rows.items():
        module = row['module']
        path = module.replace('.', '/') + '.lean'
        need(module.startswith('PathPrinting.') and NAME.fullmatch(module) and path in sources,
             f'Invalid API module for {name}')
        if module not in modules:
            modules[module] = (len((ROOT / path).read_text().splitlines()),
                               object_digest(closure(module, sources, closures)))
        n, fingerprint = modules[module]
        need(row['closure'] == fingerprint, f'API closure changed for {name}')
        need(1 <= row['line'] <= row['end_line'] <= n, f'Invalid source range for {name}')
        need(row['kind'] in ('theorem', 'def', 'inductive') and row['type'].strip()
             and '⋯' not in row['type'], f'Invalid API type for {name}')
        need(set(row['axioms']) <= ALLOWED, f"Unreviewed axioms for {name}: {row['axioms']}")
        need(all(ref in rows for ref in row['refs'] + row['body_refs']), f'Unknown API reference for {name}')
        for field in ('proof_refs', 'value_refs'):
            checked_refs(row, rows, field, closures[module])
    for r, entry in zip(results, receipt['results']):
        row = rows.get(r['name'])
        need(row and row['kind'] == 'theorem' and row['module'] == r['module']
             and set(row['axioms']) == set(entry['axioms']), f"API disagrees with audit for {r['name']}")
    check_routes(rows, results, catalogue(include_resume=True)[2])


def validate(receipt, results, sources, spans):
    need(receipt.get('status') == 'kernel_checked', 'No successful receipt')
    need(receipt.get('lean_toolchain') == TOOLCHAIN and receipt.get('mathlib_revision') == PIN,
         'Receipt pins differ')
    need(re.search(r'\bversion 4\.36\.0-rc2,', receipt.get('lean_version', '')) is not None,
         'Receipt Lean version differs')
    need(receipt.get('source_sha256') == sources, 'Source/configuration/checker/catalogue hashes changed')
    need(receipt.get('paper_spans_sha256') == spans, 'Referenced paper lines changed')
    records = receipt.get('results')
    need(isinstance(records, list) and len(records) == len(results), 'Receipt result list differs')
    closures = {}
    for entry, result in zip(records, results):
        validate_entry(entry, result)
        module = result['module']
        need(entry.get('closure_sha256') == closure(module, sources, closures),
             f"Module closure differs for {result['name']}")
    validate_api(receipt, sources, results, closures)


def command(args):
    p = subprocess.run(args, cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if p.returncode:
        raise ValueError(f"Command failed ({p.returncode}): {' '.join(map(str, args))}\n{p.stdout}")
    return p.stdout


def check_packages(manifest):
    need(manifest.get('packagesDir') == '.lake/packages', 'Unexpected packages directory')
    seen = set()
    for package in manifest['packages']:
        name, rev = package['name'], package['rev']
        need(isinstance(name, str) and re.fullmatch(r'[A-Za-z0-9_-]+', name) and
             name not in seen, 'Invalid or duplicate package name')
        seen.add(name)
        need(package.get('type') == 'git' and isinstance(rev, str) and
             re.fullmatch(r'[0-9a-f]{40}', rev), f'Unpinned package: {name}')
        directory = ROOT / '.lake' / 'packages' / name
        top = command(['git', '-C', str(directory), 'rev-parse', '--show-toplevel']).strip()
        need(Path(top).resolve() == directory.resolve(), f'Wrong checkout directory for {name}')
        head = command(['git', '-C', str(directory), 'rev-parse', 'HEAD']).strip()
        need(head == rev, f'Wrong checkout revision for {name}: {head}')
        dirty = command(['git', '-C', str(directory), 'status', '--porcelain', '--untracked-files=no'])
        need(not dirty.strip(), f'Modified tracked dependency files: {name}')


def proof_index(api, terms):
    """Follow private helpers to the first public kernel declarations.

    Definitions record all public value references. Theorems record only
    theorem references: proofs embedded in a public definition do not
    constitute a direct proof step by its caller.
    """
    kinds = {row['name']: row['kind'] for row in api}
    need(len(kinds) == len(api) and all(kind in ('def', 'theorem', 'inductive')
                                        for kind in kinds.values()), 'Invalid public index kinds or names')
    need(kinds.keys() <= terms.keys(), 'Missing kernel terms in public index')
    need(all(t in terms for refs in terms.values() for t in refs), 'Unresolved local kernel reference')
    for row in api:
        root = row['name']
        todo = terms[root].copy() if row['kind'] in ('theorem', 'def') else []
        seen, refs = {root}, []
        while todo:
            name = todo.pop()
            if name in seen:
                continue
            seen.add(name)
            if name not in kinds:
                todo.extend(terms[name])
            elif row['kind'] == 'def' or kinds[name] == 'theorem':
                refs.append(name)
        row['proof_refs'] = sorted(refs) if row['kind'] == 'theorem' else []
        row['value_refs'] = sorted(refs) if row['kind'] == 'def' else []


def check_names(module, results, verbose):
    # The markers make multiline #check output unambiguous without interpreting Lean syntax.
    script = [f'import {module}', 'import Lean', 'open Lean Elab Command',
              'set_option pp.universes false',
              'set_option pp.deepTerms true', 'set_option pp.proofs true',
              'set_option pp.maxSteps 1000000',
              # Delaboration of qualified constants (e.g. Ten.Readings.positive)
              # can overflow Lean's default depth before printing the name.
              'set_option maxRecDepth 4096']
    for r in results:
        script.append(
            f"run_cmd do\n"
            f"  let env ← getEnv\n"
            f"  unless (match env.find? `{r['name']} with | some (.thmInfo _) => true | _ => false) do\n"
            f"    throwError \"Not a theorem: {r['name']}\"\n"
            f"  let some idx := env.getModuleIdxFor? `{r['name']} | throwError \"Missing declaring module: {r['name']}\"\n"
            f"  unless env.header.moduleNames[idx.toNat]! == `{r['module']} do\n"
            f"    throwError \"Wrong declaring module: {r['name']} (expected {r['module']})\"")
    for i, r in enumerate(results):
        script += [f'#eval IO.println "AUDIT_TYPE_{i}"', f"#check @{r['name']}",
                   f'#eval IO.println "AUDIT_AXIOMS_{i}"', f"#print axioms {r['name']}"]
    script.append('#eval IO.println "AUDIT_END"')
    script.append(API_SCRIPT)
    scratch = Path('/tmp/opencode-runtime/opencode')
    with tempfile.TemporaryDirectory(prefix='path-audit-', dir=scratch) as tmp:
        file = Path(tmp) / 'Audit.lean'
        file.write_text('\n'.join(script) + '\n')
        output = command(['lake', 'env', 'lean', str(file)])
    if verbose:
        print(output, end='')
    api = [json.loads(line[4:]) for line in output.splitlines() if line.startswith('API ')]
    term_rows = [json.loads(line[5:]) for line in output.splitlines() if line.startswith('TERM ')]
    terms = dict(term_rows)
    # Different modules can request the same lazily-generated equation lemma.
    need(all(terms[name] == refs for name, refs in term_rows), 'Conflicting kernel references')
    proof_index(api, terms)
    names = {row['name'] for row in api}
    for row in api:
        row['refs'] = sorted(set(row['refs']) & names)
        row['body_refs'] = sorted((set(row['body_refs']) & names) - set(row['refs']))
    api.sort(key=lambda row: (row['module'], row['line'], row['name']))
    entries = []
    for i, r in enumerate(results):
        end = f'AUDIT_TYPE_{i + 1}' if i + 1 < len(results) else 'AUDIT_END'
        pattern = (rf'(?m)^AUDIT_TYPE_{i}\r?\n(.*?)^AUDIT_AXIOMS_{i}\r?\n(.*?)^{end}\s*$')
        match = re.search(pattern, output, re.S)
        need(match is not None, f"Missing or ambiguous audit output for {r['name']}")
        printed = match[1].strip()
        # With no implicit parameters Lean omits the explicit-argument marker.
        need(re.match('@?' + re.escape(r['name']) + r'\s*:', printed) is not None and
             '⋯' not in printed,
             f"Missing #check output for {r['name']}")
        axiom_output = match[2].strip()
        ax = re.fullmatch(r"'" + re.escape(r['name']) + r"' depends on axioms: \[([^\]]*)\]", axiom_output, re.S)
        if ax:
            axioms = [a.strip() for a in ax[1].split(',') if a.strip()]
        else:
            need(axiom_output == f"'{r['name']}' does not depend on any axioms",
                 f"Missing axiom report for {r['name']}: {axiom_output}")
            axioms = []
        need(set(axioms) <= ALLOWED, f"Unreviewed axioms for {r['name']}: {axioms}")
        entries.append({'claim': r, 'type': printed, 'axioms': axioms})
    return entries, api


def audit(results, verbose=False):
    _, topics = catalogue(include_topics=True)
    labels = paper_labels()
    missing, extra = topic_mismatch(topics, labels)
    need(not missing and not extra, f'Topic keys differ from paper labels: missing {missing}; extra {extra}')
    manifest = pins()
    check_packages(manifest)
    before = fingerprints(results)
    closures = {}
    for module in {r['module'] for r in results}:
        closure(module, before[0], closures)
    covered = set().union(*(set(c) for c in closures.values()))
    orphans = sorted(name for name in before[0] if name.endswith('.lean') and
                     name not in covered and name not in ('PathPrinting.lean', 'lakefile.lean'))
    need(not orphans, f'Local proof files outside catalogue import closures: {orphans}')
    for name in before[0]:
        if name.endswith('.lean'):
            need(not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide)\b', (ROOT / name).read_text()),
                 f'Unreviewed proof escape or custom axiom in {name}')
    version = command(['lake', 'env', 'lean', '--version']).strip()
    need(re.search(r'\bversion 4\.36\.0-rc2,', version) is not None, f'Wrong Lean executable: {version}')
    print(command(['lake', 'build']), end='')
    entries, api = check_names('PathPrinting', results, verbose)
    for entry in entries:
        entry['closure_sha256'] = closures[entry['claim']['module']]
    api_hashes = {m: object_digest(closure(m, before[0], closures)) for m in {row['module'] for row in api}}
    for row in api:
        row['closure'] = api_hashes[row['module']]
    need(pins() == manifest, 'Manifest changed during audit')
    check_packages(manifest)
    need(before == fingerprints(results), 'Sources or paper changed during audit')
    need(labels == paper_labels(), 'Paper labels changed during audit')
    receipt = {'status': 'kernel_checked', 'lean_toolchain': TOOLCHAIN, 'lean_version': version,
               'mathlib_revision': PIN, 'source_sha256': before[0], 'paper_spans_sha256': before[1],
               'results': entries, 'api': api, 'api_sha256': object_digest(api)}
    validate(receipt, results, *before)
    counts = Counter(tuple(sorted(entry['axioms'])) for entry in entries)
    print('#check and #print axioms:', '; '.join(
        f"{count} [{', '.join(axioms)}]" for axioms, count in counts.most_common()))
    print(f"API: {len(api)} exported declarations with source ranges and axiom checks "
          f"across {len(api_hashes)} modules.")
    print(f"Proof index: {sum(len(row['proof_refs']) for row in api)} local theorem references.")
    print(f"Definition value index: {sum(len(row['value_refs']) for row in api)} local references.")
    return receipt


def save(receipt):
    temp = None
    try:
        with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=ROOT, prefix='.verification-', delete=False) as f:
            temp = f.name
            json.dump(receipt, f, indent=2, ensure_ascii=False)
            f.write('\n')
        os.replace(temp, ROOT / 'verification.json')
    finally:
        if temp and os.path.exists(temp):
            os.unlink(temp)


def snapshot(results):
    reason = None
    receipt = None
    sources = spans = None
    try:
        receipt = json.loads((ROOT / 'verification.json').read_text())
        pins()
        sources, spans = fingerprints(results)
        validate(receipt, results, sources, spans)
    except (OSError, ValueError, KeyError, TypeError) as e:
        reason = str(e)
    return receipt, sources, spans, reason


def cache_header(receipt, sources):
    need(isinstance(receipt, dict) and receipt.get('status') == 'kernel_checked', 'No successful receipt')
    need(receipt.get('lean_toolchain') == TOOLCHAIN and receipt.get('mathlib_revision') == PIN and
         re.search(r'\bversion 4\.36\.0-rc2,', receipt.get('lean_version', '')), 'Receipt pins differ')
    pins()
    old_sources = receipt['source_sha256']
    configs = ('lakefile.toml', 'lakefile.lean', 'lean-toolchain', 'lake-manifest.json', 'check.py')
    need({k: sources[k] for k in configs if k in sources} ==
         {k: old_sources[k] for k in configs if k in old_sources}, 'Configuration/checker changed')


def source_location(row):
    return f"{row['module'].replace('.', '/')}.lean:{row['line']}-{row['end_line']}"


def print_refs(row):
    for label, key in [('in type', 'refs'), ('in definition', 'body_refs'), ('in proof', 'proof_refs')]:
        if row[key]:
            print(f"  {label}: " + ', '.join(n.removeprefix('PathPrinting.') for n in row[key]))


SOURCE_HEADER = re.compile(
    r'^(?:@\[[^\]\n]*\]\s+)*(?:(?:noncomputable|private|protected|public|'
    r'partial|unsafe|local|scoped)\s+)*(?:def|abbrev|inductive|structure|theorem|lemma)'
    r'\s+([A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*)'
    r'(?=\s|:|\{|\(|\[|$)')


def source_matches(key, results, sources, old_sources):
    """Heuristic only: no namespace or Lean syntax elaboration."""
    catalogued = [r for r in results if key in (r['id'].casefold(), r['name'].casefold())]
    search_key = catalogued[0]['name'].casefold() if catalogued else key
    matches = []
    for path, fingerprint in sorted(sources.items()):
        if not path.startswith('PathPrinting/') or not path.endswith('.lean'):
            continue
        if old_sources.get(path) == fingerprint:
            continue
        text = (ROOT / path).read_bytes()
        need(digest(text) == fingerprint, f'Source changed while reading: {path}')
        module = path[:-5].replace('/', '.')
        for line, header in enumerate(text.decode('utf-8').splitlines(), 1):
            match = SOURCE_HEADER.match(header)
            if not match:
                continue
            name = match[1]
            local = name.casefold()
            if catalogued:
                hit = any(r['module'] == module and
                          (r['name'].casefold() == local or
                           r['name'].casefold().endswith('.' + local)) for r in catalogued)
            else:
                hit = (local == search_key or local.endswith('.' + search_key) or
                       search_key.endswith('.' + local) or
                       all(word in f'{module} {name}'.casefold() for word in search_key.split()))
            if hit:
                matches.append((path, line, name))
    return matches


def find_api(query, brief):
    results = catalogue()
    receipt, sources, _, reason = snapshot(results)
    need(sources is not None, reason or 'No source fingerprints')
    cache_header(receipt, sources)
    rows = api_records(receipt)
    ids = {r['name']: r['id'] for r in results}
    key = query.strip().casefold()
    need(key, 'Expected a name or search terms')
    catalogued = [r for r in results if key in (r['id'].casefold(), r['name'].casefold())]
    exact = [r for n, r in rows.items() if key == n.casefold() or ids.get(n, '').casefold() == key]
    suffix = [r for n, r in rows.items() if n.casefold().endswith('.' + key)]
    matches = exact if catalogued else exact or suffix or [r for r in rows.values() if all(
        word in f"{r['name']} {r['module']} {r['type']} {' '.join(r['body_refs'])}".casefold()
        for word in key.split())]
    print('Lean API from last audit. Paper scopes are listed separately by --status ID.')
    if reason:
        print(f'Overall audit stale: {reason}', file=sys.stderr)
    stale = False
    fresh_count = 0
    hashes = {}
    closures = {}
    for row in matches:
        name, module = row['name'], row['module']
        if module not in hashes:
            try:
                hashes[module] = object_digest(closure(module, sources, closures))
            except (OSError, ValueError):
                hashes[module] = None
        fresh = hashes[module] == row['closure']
        fresh_count += fresh
        status = ('CACHED' if reason else 'OK') if fresh else 'STALE'
        tag = f"  [{ids[name]}]" if name in ids else ''
        print(f"{status}  {row['kind']} {name}{tag}  {source_location(row)}")
        if not fresh:
            stale = True
            print('  module import closure changed; old type withheld')
        elif not brief:
            print(f"  import {module}\n  type: {row['type']}")
            print(f"  axioms: {', '.join(row['axioms']) or 'none'}")
            print_refs(row)
            if row['kind'] != 'theorem':
                path = ROOT / (module.replace('.', '/') + '.lean')
                lines = path.read_text().splitlines()
                print('\n'.join(lines[row['line']-1:row['end_line']]))
    source_only = []
    if reason and not fresh_count:
        source_only = source_matches(key, results, sources, receipt['source_sha256'])
        if source_only:
            print('Source-only heuristic: changed/new files, single-line headers; '
                  'namespaces and Lean syntax are not resolved.')
            for path, line, name in source_only:
                print(f'SOURCE ONLY  {path}:{line}  {name}')
    print(f"Audit rows: {len(matches)}; source-only candidates: {len(source_only)}; "
          'no Lean or Git invocation.')
    return 2 if not matches or stale else 0


def proof_lookup(start, target=None, used_by=False, uses=False):
    results = catalogue()
    receipt, sources, spans, reason = snapshot(results)
    need(sources is not None, f"STALE: {reason or 'No source fingerprints'}")
    try:
        cache_header(receipt, sources)
    except (OSError, ValueError, KeyError, TypeError) as e:
        raise ValueError(f'STALE: {e}') from e
    rows = api_records(receipt)
    field = 'value_refs' if uses else 'proof_refs'
    for row in rows.values():
        checked_refs(row, rows, field)
    claims = [entry.get('claim') for entry in receipt.get('results', [])
              if isinstance(entry, dict) and isinstance(entry.get('claim'), dict)]
    old_claims = {c['name']: c for c in claims}
    old_ids = {c['id'] for c in claims}
    need(len(old_claims) == len(old_ids) == len(claims), 'Duplicate audited claim')
    ids = {r['name']: r['id'] for r in results if old_claims.get(r['name']) == r
           and spans[r['id']] == receipt['paper_spans_sha256'].get(r['id'])}
    by_id = {r['id']: r for r in results}
    hashes, closures = {}, {}

    def resolve(query, target_lookup=False):
        key = query.strip()
        label = 'declaration' if uses and target_lookup else ('definition' if uses else 'theorem')
        need(key, f'Expected a {label} name or stable ID')
        if key in by_id:
            result = by_id[key]
            need(ids.get(result['name']) == key, f'STALE: claim or paper span differs for ID {key}')
            matches = [rows[result['name']]] if result['name'] in rows else []
        elif key in rows:
            matches = [rows[key]]
        else:
            matches = [row for name, row in rows.items()
                       if name.casefold().endswith('.' + key.casefold())]
        need(len(matches) == 1, f"{label.capitalize()} lookup {'ambiguous' if matches else 'not found'}: {key}")
        allowed = ('def', 'theorem', 'inductive') if uses and target_lookup else (('def',) if uses else ('theorem',))
        need(matches[0]['kind'] in allowed, f'Not a {label}: {key}')
        return matches[0]

    def fresh(row):
        module = row['module']
        if module not in hashes:
            try:
                hashes[module] = object_digest(closure(module, sources, closures))
            except (OSError, ValueError):
                hashes[module] = None
        return hashes[module] is not None and hashes[module] == row['closure']

    def checked(row):
        need(fresh(row), f"STALE: {'definition value' if uses else 'proof'} withheld for {row['name']}")

    def refs(row):
        found = []
        for name in checked_refs(row, rows, field, closures[row['module']]):
            checked(rows[name])
            found.append(rows[name])
        return found

    def show(row):
        tag = f"  [{ids[row['name']]}]" if row['name'] in ids else ''
        print(f"{'CACHED' if reason else 'OK'}  {row['kind']} {row['name']}{tag}  {source_location(row)}")

    root = resolve(start)
    checked(root)
    end = resolve(target, target_lookup=True) if target is not None else None
    if end is not None:
        checked(end)
    if used_by:
        users, stale = [], 0
        for row in rows.values():
            if row['kind'] != 'theorem' or root['name'] not in row['proof_refs']:
                continue
            if not fresh(row):
                stale += 1
            else:
                users.append(row)
        print('Direct proof users from the last audit; not a certification of paper claims.')
        show(root)
        for row in sorted(users, key=lambda r: r['name']):
            show(row)
        print(f'{len(users)} users; {stale} stale matches withheld.')
        print('No Lean or Git invocation; rerun the audit to refresh the receipt.')
        return 2 if stale else 0
    if end is None:
        chain = [root] + refs(root)
        heading = 'Direct definition value references' if uses else 'Direct proof references'
    else:
        # A stale explored node or edge cannot safely establish a shortest path.
        queue = [root['name']]
        previous = {root['name']: None}
        for name in queue:
            if name == end['name']:
                break
            for row in refs(rows[name]):
                if row['name'] not in previous:
                    previous[row['name']] = name
                    queue.append(row['name'])
        need(end['name'] in previous, 'No definition value reference path found' if uses else 'No proof chain found')
        names, name = [], end['name']
        while name is not None:
            names.append(name)
            name = previous[name]
        chain = [rows[name] for name in reversed(names)]
        heading = 'Shortest definition value reference path' if uses else 'Shortest proof chain'
    if uses:
        print(f'{heading} from the last audit; syntactic references can include proofs and type arguments, '
              'not a runtime call graph.')
    else:
        print(f'{heading} from the last audit; not a certification of paper claims.')
    for row in chain:
        show(row)
    print('No Lean or Git invocation; rerun the audit to refresh the receipt.')
    return 0


def result_status(r, receipt, sources, spans, reason, closures=None):
    entry = None
    issue = None
    try:
        local_sources, local_spans = (sources, spans) if sources is not None else fingerprints([r])
        cache_header(receipt, local_sources)
        need(r['id'] in receipt['paper_spans_sha256'], 'New ID, absent from the last audit')
        need(local_spans[r['id']] == receipt['paper_spans_sha256'][r['id']],
             'Referenced paper lines changed')
        candidates = [e for e in receipt['results'] if e.get('claim', {}).get('name') == r['name']]
        need(len(candidates) == 1, 'No unique audited entry')
        entry = candidates[0]
        validate_entry(entry, r)
        need(entry.get('closure_sha256') == closure(r['module'], local_sources,
                                                   closures if sources is not None else None),
             'Module import closure changed or was not audited')
    except (OSError, ValueError, KeyError, TypeError, AttributeError) as e:
        issue = str(e) or type(e).__name__
    return ('STALE' if issue else ('CACHED' if reason else 'OK')), entry, issue


def show_routes(guide, brief):
    for action, label in (('trace', 'proof'), ('uses', 'definition value')):
        for start, targets in guide.get(action, {}).items():
            end = f'{len(targets)} targets' if brief else ', '.join(targets)
            print(f'  OK {label} paths: --{action} {start} -> {end}')


def resume_lookup(query, brief=False):
    results, _, guidance = catalogue(include_resume=True)
    if query and query not in guidance:
        print(f'Unknown theorem label: {query}', file=sys.stderr)
        return 2
    labels = paper_labels()
    selected = [query] if query else sorted(guidance)
    need(all(label in labels for label in selected), 'Theorem label missing from paper')
    receipt, sources, spans, reason = snapshot(results)
    by_id = {r['id']: r for r in results}
    stale = False
    closures = {}
    print('Related statements only; this does not certify whole manuscript theorems.')
    for label in selected:
        refs = guidance[label]['use']
        counts = Counter()
        issues = []
        if not brief:
            print(f'{label}  {labels[label]}')
        for ref in refs:
            r = by_id[ref]
            state, _, issue = result_status(r, receipt, sources, spans, reason, closures)
            counts[state] += 1
            if not brief:
                print(f"{state} {r['id']} [{r['module']}] {r['name']}")
            if issue:
                stale = True
                issues.append(f"{ref}: {issue}")
                if not brief:
                    print(f'  reason: {issue}')
        if brief:
            print(f"{label}  {labels[label]}  OK={counts['OK']} CACHED={counts['CACHED']} "
                  f"STALE={counts['STALE']}  first: {refs[0]} [{by_id[refs[0]]['module']}]")
            if issues:
                print(f'  reason: {issues[0]}')
        if not reason:
            show_routes(guidance[label], brief)
        print(f"  Editorial guidance - next obligation: {guidance[label]['next']}")
    if reason:
        print('Saved paths withheld: overall receipt stale. Use --trace or --uses for individual cached paths.')
    else:
        print('Paths are syntactic references. Definition values can include proofs and type arguments.')
    print('Use --status ID for scope and --find for helpers; no Lean or Git invocation.')
    return 2 if stale else 0


def status(query, brief=False):
    results, topics = catalogue(include_topics=True)
    receipt, sources, spans, reason = snapshot(results)
    try:
        rows = api_records(receipt) if receipt else {}
    except (ValueError, KeyError, TypeError, AttributeError):
        rows = {}
    lookup = query.casefold() if query else ''
    if query in topics:
        refs = topics[query]
        location = paper_labels().get(query, 'location unavailable')
        print(f"Topic {query} ({location}): related statements only; this does not certify the entire manuscript claim.")
        if not refs:
            print('Known open topic: no related audited statements listed.')
            return 2
        by_id = {r['id']: r for r in results}
        matches = [by_id[ref] for ref in refs]
    else:
        exact = [r for r in results if lookup and
                 any(lookup == r[k].casefold() for k in ('id', 'name'))]
        matches = exact or [r for r in results if not lookup or any(lookup in r[k].casefold()
                            for k in ('id', 'name', 'module', 'scope', 'paper'))]
    stale = False
    closures = {}
    if brief and not query:
        counts = {'OK': 0, 'CACHED': 0, 'STALE': 0}
        issues = []
        for r in matches:
            label, _, issue = result_status(r, receipt, sources, spans, reason, closures)
            counts[label] += 1
            if issue and len(issues) < 3:
                issues.append(f"{r['id']}: {issue}")
        summary = f"OK={counts['OK']} CACHED={counts['CACHED']} STALE={counts['STALE']}"
        if issues:
            summary += '; first stale: ' + '; '.join(issues)
        if reason:
            summary += f'; overall audit stale: {reason}'
        print(summary)
        return 2 if not matches or counts['STALE'] or reason else 0
    for r in matches:
        label, entry, issue = result_status(r, receipt, sources, spans, reason, closures)
        if issue:
            stale = True
        print(f"{label}  {r['id']}  {r['name']}  [{r['module']}]")
        if issue:
            print(f'  reason: {issue}')
        elif reason:
            print('  CACHED exact inputs, overall audit stale')
        if lookup:
            print(f"  scope: {r['scope']}\n  paper: {r['paper']}:{r['lines'][0]}-{r['lines'][1]}")
            if not brief:
                print(f"  type: {entry['type']}" if not issue else '  type: unavailable (stale)')
                if not issue:
                    axioms = entry['axioms']
                    print(f"  axioms: {', '.join(axioms) if axioms else 'none'}")
                    if r['name'] in rows:
                        row = rows[r['name']]
                        print(f"  source: {source_location(row)}")
                        print_refs(row)
                else:
                    print('  axioms: unavailable (stale)')
    if not matches:
        print('No matching catalogue results. Try --find to include unindexed Lean declarations.')
    if reason:
        print(f'Overall audit stale: {reason}', file=sys.stderr)
    if not matches or stale or (reason and not lookup):
        return 2
    print('No Lean or Git invocation; package checkout cleanliness is not rechecked.')
    return 0


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    actions = parser.add_mutually_exclusive_group()
    actions.add_argument('--status', nargs='?', const='', metavar='LOOKUP', help='inspect receipt without invoking Lean')
    actions.add_argument('--topics', action='store_true', help='list manuscript labels and related statement IDs')
    actions.add_argument('--find', metavar='TERMS', help='search public Lean names and types, including helpers')
    actions.add_argument('--resume', nargs='?', const='', metavar='THM:LABEL',
                         help='show concise source-bound theorem resumption guidance')
    actions.add_argument('--trace', nargs='+', metavar='THEOREM',
                         help='show direct proof references or a shortest proof chain')
    actions.add_argument('--used-by', metavar='THEOREM', help='show direct proof users')
    actions.add_argument('--uses', nargs='+', metavar='DECLARATION',
                         help='show direct definition value references or a shortest path (syntactic, not a call graph)')
    parser.add_argument('--brief', action='store_true', help='summarize status or resume; omit lookup details')
    parser.add_argument('--verbose', action='store_true', help='print complete Lean audit output')
    args = parser.parse_args()
    if args.trace and len(args.trace) > 2:
        parser.error('--trace accepts START and optional TARGET')
    if args.uses and len(args.uses) > 2:
        parser.error('--uses accepts START and optional TARGET')
    if args.brief and args.status is None and args.find is None and args.resume is None:
        parser.error('--brief requires --status, --resume or --find TERMS')
    try:
        if args.topics:
            return list_topics()
        if args.find is not None:
            return find_api(args.find, args.brief)
        if args.trace is not None:
            return proof_lookup(*args.trace)
        if args.used_by is not None:
            return proof_lookup(args.used_by, used_by=True)
        if args.uses is not None:
            return proof_lookup(*args.uses, uses=True)
        if args.resume is not None:
            return resume_lookup(args.resume, args.brief)
        if args.status is not None:
            return status(args.status, args.brief)
        receipt = audit(catalogue(), args.verbose)
        save(receipt)
        print(f"PASS: {len(receipt['results'])} results built and audited; verification.json written")
        return 0
    except (OSError, ValueError, KeyError, TypeError) as e:
        print(f'FAILED: {e}', file=sys.stderr)
        return 2


if __name__ == '__main__':
    raise SystemExit(main())
