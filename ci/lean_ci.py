#!/usr/bin/env python3
"""Fresh Lean build, split only at imports. No previous project cache is used."""
import concurrent.futures as cf
import functools
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess as sp
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
LAYERS = (ROOT / 'formal', ROOT / 'additional')
FILES = {p.stem: p for layer in LAYERS for p in layer.glob('*.lean')}
PINS = json.loads((LAYERS[0] / 'lake-manifest.json').read_text())['packages']
SOURCES = {k: v['source'] for name in ('verification.json', 'verification7.json')
           for k, v in json.loads((ROOT / name).read_text())['evidence'].items()}
EXPECTED = set().union(*((layer / 'Axiomas.txt').read_text().splitlines() for layer in LAYERS))
REPORT = re.compile(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$")
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
HEADS = ['Impia', 'Impib', 'Impob', 'ImpoutCPlus', 'ImpinAPlus', 'ImpinCPlus',
         'ImpoutBPlus', 'Caso6', 'PresentResult', 'AbsentResult']
CUTS = {'Impia': 'Impia_33', 'Impib': 'Impib_21', 'Impob': 'Impob_16',
        'ImpoutCPlus': 'ImpoutCPlus_27'}
REF = 'Four.Article.'
RANK7 = ['seven_literal', 'erdos_1020_7_4', 'seven_cases']


def require(test, message):
    if not test:
        raise RuntimeError(message)


def sha(path):
    with path.open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()


def imports(path):
    with path.open('rb') as src:
        lines = src.read(32768).decode('utf-8', 'ignore')
    return set(re.findall(r'^import[ \t]+([\w.]+)\s*$', lines, re.M))


DEPS = {n: imports(p) & FILES.keys() for n, p in FILES.items()}


@functools.cache
def closure(name):
    return {name}.union(*(closure(i) for i in DEPS[name]))


def union(names):
    return set().union(*(closure(n) for n in names))


def plan():
    """Disjoint sets. Every input comes from a named earlier stage of this run."""
    common = union(['Escalon', 'GridStart', 'MargenTestigo', 'SixGridStart'])
    work = {'common': common}
    needs = {'common': []}
    cuts = {name: closure(m) for name, m in CUTS.items()}
    for group, last in [('Present', 55), ('Absent', 72)]:
        cuts[group + 'Result'] = union([group + 'Adjustment'] +
                                       [f'{group}Walk{i}' for i in range(1, last + 1)])
    branches = {g: closure(g) for g in HEADS}
    branches['links'] = union(['LinkLowResult', 'LinkHighResult'])
    covered = set().union(*branches.values())
    branches['auxiliary'] = {n for n in FILES.keys() - covered
                             if not closure(n).intersection(HEADS + ['LinkLowResult', 'LinkHighResult'])}
    for group, members in branches.items():
        first = group + '-first'
        work[group] = members - common
        needs[group] = ['common']
        if group in cuts:
            work[first] = cuts[group] - common
            needs[first] = ['common']
            work[group] -= work[first]
            needs[group].append(first)
    needs['report'] = list(work)
    work['report'] = FILES.keys() - set().union(*work.values())
    require(len(FILES) == sum(map(len, work.values())) == 1502, 'overlapping groups or source count')
    require(FILES.keys() == SOURCES.keys(), 'source inventory mismatch')
    for group, members in work.items():
        available = members.union(*(work[g] for g in needs[group]))
        require(not union(members) - available, 'missing inputs for ' + group)
    require({'Conclusion', 'Remate31'} <= work['report'], 'final statements must be rebuilt')
    return work, needs


def reports(text):
    lines = []
    for line in text.splitlines():
        if match := REPORT.fullmatch(line):
            names = set((match[2] or '').split(', ')) - {''}
            require(names <= ALLOWED and line in EXPECTED, f'unknown axiom report: {line}')
            lines.append(line)
    return lines


def batch(names, work, env, jobs):
    # Never substitute a downloaded project build for any file owned by this batch.
    def build(name):
        start = time.monotonic()
        path = FILES[name]
        obj = work / (name + '.olean')
        require(not obj.exists(), f'pre-existing object {name}')
        dest = work / path.name
        shutil.copyfile(path, dest)
        require(sha(dest) == SOURCES[name], 'changed source ' + name)
        cmd = ['lean', '-t0', '-j2', '-s65536', '-o', obj.name, dest.name]
        result = sp.run(cmd, cwd=work, env=env, stdout=sp.PIPE, stderr=sp.STDOUT, text=True)
        if result.returncode or name in ('Cierre', 'Conclusion', 'Remate31'):
            print(result.stdout, flush=True)
        result.check_returncode()
        lines = reports(result.stdout)
        count = len(re.findall(rb'^#print axioms ', dest.read_bytes(), re.M))
        require(len(lines) == count, 'missing axiom reports for ' + name)
        return dict(source=SOURCES[name], olean=sha(obj), axioms=lines,
                    seconds=round(time.monotonic() - start, 2))

    pending, running, done = set(names), {}, {}
    with cf.ThreadPoolExecutor(max_workers=jobs) as pool:
        while pending or running:
            ready = [n for n in pending if not (DEPS[n] & names) - done.keys()]
            for n in sorted(ready)[:jobs - len(running)]:
                pending.remove(n)
                running[pool.submit(build, n)] = n
            require(running, 'cyclic imports')
            for task in cf.wait(running, return_when=cf.FIRST_COMPLETED)[0]:
                name = running.pop(task)
                done[name] = task.result()
                print(f"{len(done)}/{len(names)}  {name}  {done[name]['seconds']:.2f} s", flush=True)
    return done


def final_check(work, env, all_data, out):
    require(all_data.keys() == FILES.keys(), 'incomplete project')
    lines = [line for n in sorted(all_data) for line in all_data[n]['axioms']]
    require(len(lines) == 539 and set(lines) == EXPECTED, 'axiom inventory mismatch')
    for n in ('Conclusion', 'Remate31'):
        sp.run(['leanchecker', '-v', n], cwd=work, env=env, check=True)
    # Query the actual imported declarations again, including every Remate31 theorem.
    remate = FILES['Remate31'].read_text()
    theorems = re.findall(r'^theorem (\w+)', remate, re.M)
    require(len(theorems) == 12, 'unexpected Remate31 theorem inventory')
    names = [REF + n for n in RANK7 + theorems]
    audit = work / 'CheckPublished.lean'
    audit.write_text('import Remate31\n' + ''.join(f'#check {n}\n#print axioms {n}\n' for n in names))
    check = sp.run(['lean', '-j2', '-s65536', audit.name], cwd=work, env=env,
                   stdout=sp.PIPE, stderr=sp.STDOUT, text=True)
    print(check.stdout, flush=True)
    check.check_returncode()
    focus = reports(check.stdout)
    require([REPORT.fullmatch(line)[1] for line in focus] == names, 'missing final queries')
    (out / 'rank-seven.txt').write_text(check.stdout)
    (out / 'all-axioms.txt').write_text('\n'.join(lines) + '\n')
    header = (f"Commit {os.environ['GITHUB_SHA']}\nRun {os.environ['GITHUB_RUN_ID']}\n"
              f"{len(all_data)} project modules built from source, {len(lines)} axiom queries, "
              f"{len(EXPECTED)} distinct reports.\n"
              "Kernel replay of Conclusion and Remate31 passed.\n")
    print(header, flush=True)
    with open(os.environ['GITHUB_STEP_SUMMARY'], 'a') as summary:
        summary.write('## Rank seven\n\n' + header + '\n~~~text\n' + '\n'.join(focus) + '\n~~~\n')
    (out / 'summary.txt').write_text(header)
    (out / 'build.json').write_text(json.dumps(all_data, sort_keys=True, indent=2) + '\n')


def pack(folder, members, target):
    sp.run(['tar', '-I', 'zstd -T2 -3', '-cf', str(target), '--', *sorted(members)],
           cwd=folder, check=True)


def unpack(archive, folder):
    sp.run(['tar', '--zstd', '-xf', str(archive), '--no-same-owner', '--no-same-permissions'],
           cwd=folder, check=True)
    archive.unlink()  # only this job's private download


def libraries(folder, outgoing, incoming, is_common):
    """Use only the libraries obtained from pinned dependencies by the first job."""
    folder.mkdir()
    if is_common:
        for pkg in PINS:
            name = pkg['name']
            repo = LAYERS[0] / '.lake/packages' / name
            revision = sp.check_output(['git', 'rev-parse', 'HEAD'], cwd=repo, text=True).strip()
            require(revision == pkg['rev'], f'wrong revision of {name}')
            sp.run(['git', 'diff', '--exit-code', '--quiet', 'HEAD'], cwd=repo, check=True)
            print(name, revision, flush=True)
            lib = repo / '.lake/build/lib/lean'
            if lib.is_dir():
                shutil.copytree(lib, folder / name)
        pack(folder, [p.name for p in folder.iterdir()], outgoing / 'libraries.tar.zst')
    else:
        unpack(incoming / 'libraries.tar.zst', folder)
    libs = [folder / p['name'] for p in PINS if (folder / p['name']).is_dir()]
    require(folder / 'mathlib' in libs, 'Mathlib missing')
    prefix = Path(sp.check_output(['lean', '--print-prefix'], text=True).strip())
    return libs + [prefix / 'lib/lean']


def main(group):
    groups, needs = plan()
    if group == 'plan':
        for name, members in groups.items():
            print(name, len(members), 'needs', ', '.join(needs[name]) or 'no local objects')
        return
    base = Path(os.environ['RUNNER_TEMP']).resolve()
    incoming, work, outgoing = (base / n for n in ('incoming', 'work', 'outgoing'))
    work.mkdir()
    outgoing.mkdir()
    version = sp.check_output(['lean', '--version'], text=True).strip()
    require('version 4.33.1,' in version and '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in version,
            'unexpected Lean version ' + version)
    print(group, version, os.environ['GITHUB_SHA'], flush=True)
    libraries_dir = base / 'deps'
    libraries_path = libraries(libraries_dir, outgoing, incoming, group == 'common')
    env = dict(os.environ, LEAN_NUM_THREADS='2',
               LEAN_PATH=os.pathsep.join(map(str, [work, *libraries_path])))
    identity = dict(sha=os.environ['GITHUB_SHA'], run=os.environ['GITHUB_RUN_ID'], lean=version)
    data = {}
    for g in needs[group]:
        doc = json.loads((incoming / (g + '.json')).read_text())
        archive = incoming / (g + '.tar.zst')
        require(doc['identity'] == identity and doc['archive'] == sha(archive), 'wrong input ' + g)
        require(doc['modules'].keys() == groups[g], 'wrong module list ' + g)
        unpack(archive, work)
        data.update(doc['modules'])
    require({p.name for p in work.iterdir()} == {n + '.olean' for n in data}, 'unexpected inputs')
    for n, entry in data.items():
        require(entry['source'] == SOURCES[n] and entry['olean'] == sha(work / (n + '.olean')),
                f'wrong source or object digest for {n}')
    print(f'Checked {len(data)} inputs. Building {len(groups[group])} modules.', flush=True)
    # Large imported environments share memory. Assemble the final modules one at a time.
    fresh = batch(groups[group], work, env, 1 if group == 'report' else 3)
    if group == 'report':
        final_check(work, env, {**data, **fresh}, outgoing)
    else:
        target = outgoing / (group + '.tar.zst')
        pack(work, [n + '.olean' for n in fresh], target)
        doc = dict(identity=identity, archive=sha(target), modules=fresh)
        (outgoing / (group + '.json')).write_text(json.dumps(doc, sort_keys=True) + '\n')


if __name__ == '__main__':
    main(sys.argv[1])
