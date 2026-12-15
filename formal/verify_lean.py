#!/usr/bin/env python3
"""Check this source release, or rebuild it in a fresh directory.
Python 3.11+. No network, no solver. Run after obtaining the pinned Lake
dependencies. All project sources are recompiled when starting a build.
"""
import argparse
import concurrent.futures as cf
import datetime as dt
import functools
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess as sp
import sys
import time
import tomllib

ROOT = Path(__file__).resolve().parent
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
BLOCK = re.compile(rb"\b(sorry|sorryAx|admit|axiom|unsafe|partial|opaque|native_decide|"
                   rb"ofReduceBool|ofReduceNat|implemented_by|extern|elab|macro|initialize|"
                   rb"run_tac|run_elab|syntax|attribute|proof_wanted|allowUnsafe)\b")
OPTS = {b"maxHeartbeats", b"maxRecDepth", b"Elab.async", b"exponentiation.threshold"}
AX = re.compile(r"'([^']+)' depends on axioms: \[([^\]]*)\]")
SPECIAL = {"Four.ordinary", "Four.ordinary_reference", "Four.ordinary_equality",
           "Four.preliminary", "Four.sharp_stability", "Four.restricted_matching",
           "Four.stability_equality", "Four.top_layer_size", "Four.support25",
           "Four.band25", "Four.layers25", "Four.count25", "Four.second25", "Four.frankl_kupavskii", "Four.six_table",
           "Four.six_pair", "Four.six_classification", "Four.erdos_1020_6_4",
           "Four.LP.fractional", "Four.LP.exact_local", "Four.LP.indicator_feasible",
           "Four.LP.indicator_free", "Four.LP.Local.long", "Four.LP.envelope",
           "Four.five_question", "Four.five_value", "Four.five_counts",
           "Four.count_ordinary", "Four.restricted_counts", "Four.count26",
           "Four.conjecture_three", "Four.exact_matching_number", "Four.models_three", "Four.blockers",
           "Four.LP.global_stability", "Four.LP.partition_stability", "Four.LP.partition_rate",
           "Four.LP.quiet_count", "Four.LP.anchored_count", "Four.LP.tests_stability",
           "Four.real_factor", "Four.real_equality", "Four.LP.polynomial_stability",
           "Four.LP.partition_unique", "Four.LP.near_ratio", "Four.LP.optimal_partition",
           "Four.LP.upper_partition", "Four.LP.attain_partition", "Four.LP.Blocks.certificate",
           "Four.LP.Twelve.witness", "Four.LP.Blocks.Partition6.upper",
           "Four.LP.Blocks.Partition7.upper", "StatementCheck.overlap_iff",
           "StatementCheck.six_sets", "StatementCheck.equality", "StatementCheck.no_three_iff",
           "StatementCheck.six_restricted"}

def require(ok, msg):
    if not ok:
        raise RuntimeError(msg)

def digest(path):
    with path.open('rb') as f:
        h = sha256()
        for block in iter(lambda: f.read(1024 * 1024), b''):
            h.update(block)
    return h.hexdigest()

def read_ax(text):
    got = {}
    for decl, raw in AX.findall(text):
        ax = set(raw.split(', ')) if raw else set()
        require(ax <= STANDARD, f'{decl} depends on {ax - STANDARD}')
        require(decl not in got or ax == got[decl], 'inconsistent axioms for ' + decl)
        got[decl] = ax
    return got

def sources():
    files = {}
    for line in (ROOT/'Fuentes.txt').read_text(encoding="utf-8").splitlines():
        h, name = line.split('  ', 1)
        p = ROOT/name
        require(Path(name).name == name and name not in files and not p.is_symlink(),
                'bad manifest entry ' + name)
        require(re.fullmatch(r'[a-f0-9]{64}', h) and digest(p) == h, 'bad digest ' + name)
        files[name] = h
    cfg = tomllib.loads((ROOT/'lakefile.toml').read_text(encoding="utf-8"))
    mods = cfg['lean_lib'][0]['roots']
    lean_files = {m+'.lean' for m in mods}
    require(len(mods) == len(set(mods)) and all(re.fullmatch(r'[A-Za-z0-9_]+', m) for m in mods),
            'duplicate or malformed module')
    require(lean_files == {p.name for p in ROOT.glob('*.lean')}, 'source list mismatch')
    require(lean_files == {p for p in files if p.endswith('.lean')}, 'Lean manifest mismatch')
    require({'lakefile.toml','lake-manifest.json','lean-toolchain','cotejar.py',
             'LICENCIA-Bence-Muk.txt','LICENCIA-Formal-Conjectures.txt'} <= files.keys(), 'missing files')
    deps = {}
    direct_imports = set()
    counts = {}
    for m in mods:
        data = (ROOT/(m+'.lean')).read_bytes()
        require(not BLOCK.search(data), 'review forbidden token in ' + m)
        require(set(re.findall(rb'\bset_option\s+(\S+)', data)) <= OPTS, 'review options in ' + m)
        require(not re.search(rb'^#(?!print axioms )', data, re.M), 'review commands in ' + m)
        counts[m] = len(re.findall(rb'^#print axioms ', data, re.M))
        imports = [s.decode() for s in re.findall(rb'^(?:public )?import (\S+)', data, re.M)]
        direct_imports.update(d for d in imports if d.startswith("Mathlib."))
        deps[m] = {d for d in imports if not d.startswith("Mathlib.")}
        require(deps[m] <= deps.keys() - {m}, 'missing or out-of-order imports: ' + m)
    require('MathlibModules.txt' in files and
            (ROOT/'MathlibModules.txt').read_text(encoding="utf-8").splitlines()==sorted(direct_imports),
            'Mathlib import list mismatch')
    needed = set()
    def visit(m):
        if m not in needed:
            needed.add(m)
            for d in deps[m]:
                visit(d)
    require('Completo' in deps, 'missing final module')
    visit('Completo')
    require(needed == deps.keys(), 'unreachable project files')
    listed = (ROOT/'Axiomas.txt').read_text(encoding='utf-8').strip().splitlines()
    require(all(AX.fullmatch(line) for line in listed), 'malformed axiom output')
    expected = read_ax('\n'.join(listed))
    require(len(listed) == len(expected) and SPECIAL <= expected.keys(), 'incomplete declaration list')
    print(f'{len(mods)} modules, {sum(counts.values())} axiom reports, '
          f'{len(expected)} distinct declarations, source checks passed', flush=True)
    return mods, deps, counts, expected, files

def check_toolchain(packages, work):
    lean = shutil.which('lean')
    require(lean, 'lean not on PATH')
    version = sp.check_output([lean, '--version'], text=True).strip()
    pin = (ROOT/'lean-toolchain').read_text().strip().split(':v')[-1]
    require('version '+pin+',' in version or 'version '+pin+' ' in version, 'Lean version mismatch: '+version)
    meta = json.loads((ROOT/'lake-manifest.json').read_text(encoding="utf-8"))
    folders = []
    versions = {}
    for pkg in meta['packages']:
        name = pkg['name']
        repo = packages / name
        rev = sp.check_output(['git', '-C', str(repo), 'rev-parse', 'HEAD'], text=True).strip()
        require(rev == pkg['rev'], 'dependency revision mismatch: ' + name)
        state = sp.check_output(['git','-C',str(repo),'status','--porcelain','--untracked-files=no'])
        require(not state.strip(), 'tracked changes in dependency: ' + name)
        versions[name] = rev
        folder = repo/'.lake/build/lib/lean'
        if folder.is_dir():
            folders.append(str(folder.resolve()))
    require('mathlib' in versions, 'mathlib not found')
    prefix = Path(sp.check_output([lean, '--print-prefix'], text=True).strip())
    folders.append(str(prefix/'lib/lean'))
    env = os.environ.copy()
    env['LEAN_PATH'] = os.pathsep.join([str(work)] + folders)
    env['LEAN_NUM_THREADS'] = '2'
    print(version + ', ' + str(len(versions)) + ' pinned packages', flush=True)
    return env, {'lean':version, 'packages':versions}

def atomic(path, obj):
    tmp = path.with_suffix(path.suffix + '.new')
    tmp.write_text(json.dumps(obj, sort_keys=True, indent=2)+'\n', encoding='utf-8')
    tmp.replace(path)

def now():
    return dt.datetime.now(dt.timezone.utc).isoformat(timespec='seconds')

def build(work, packages, jobs, resume):
    mods, deps, counts, expected, files = sources()
    env, pins = check_toolchain(packages, work)
    identity = {'dependencies':pins, 'manifest':digest(ROOT/'Fuentes.txt'),
                'axioms':digest(ROOT/'Axiomas.txt'), 'script':digest(Path(__file__))}
    if resume:
        require(work.is_dir() and json.loads((work/'inputs.json').read_text()) == identity,
                'resume requires identical sources, obligations, script and toolchain')
        require(not (work/'active').exists(), 'build lock present: check for running processes')
    else:
        require(not work.exists(), 'use a new path or --resume')
        work.mkdir(parents=True)
        for name in files:
            shutil.copyfile(ROOT/name, work/name)
        atomic(work/'inputs.json', identity)
    for name, h in files.items():
        require(digest(work/name) == h, 'copied file mismatch ' + name)
    require(not any(work.rglob('*.olean')) or resume, 'expected a clean output directory')
    require(not any((Path(d)/(m+'.olean')).exists() for d in env['LEAN_PATH'].split(os.pathsep)[1:]
                    for m in mods), 'local module would shadow a dependency')
    logs = work/'logs'
    logs.mkdir(exist_ok=True)
    leaves = {m:[] for m in mods}
    for m in mods:
        for dep in deps[m]:
            leaves[dep].append(m)

    @functools.lru_cache(None)
    def weight(m):
        return 60000 + (work/(m+'.lean')).stat().st_size + max([weight(t) for t in leaves[m]] or [0])

    def accept_log(m, path):
        data = path.read_text(encoding="utf-8")
        require('sorryAx' not in data and "declaration uses 'sorry'" not in data and
                ': error' not in data, 'error or placeholder in '+m)
        declarations = read_ax(data)
        require(len(declarations) == counts[m], 'axiom query count mismatch in '+m)
        return declarations

    done, answers = {}, {}
    stamp = now()
    if resume:
        prev = json.loads((work/'progress.json').read_text())
        stamp = prev['started']
        for m in mods:
            if m in prev['done']:
                item = prev['done'][m]
                obj, log = work/(m+'.olean'), logs/(m+'.log')
                require(deps[m] <= done.keys() and digest(obj) == item['olean'] and
                        digest(log) == item['log'], 'resume output changed: '+m)
                answers.update(accept_log(m, log))
                done[m] = item

    def compile_one(m):
        obj = work/(m+'.olean')
        log = logs/(m+'.log')
        cmd = ['lean','-t0','-j2','-s32768','-o',obj.name,m+'.lean']
        start = time.monotonic()
        with log.open('wb') as stream:
            status = sp.run(cmd, stdout=stream, stderr=sp.STDOUT, cwd=work, env=env)
        require(status.returncode == 0 and obj.is_file(), f'Lean exit {status.returncode} in {m}, see logs/{m}.log')
        result = accept_log(m, log)
        return result, {'olean':digest(obj), 'log':digest(log),
                        'seconds':round(time.monotonic()-start,2), 'finished':now()}

    pending = set(mods)-done.keys()
    active = {}
    def progress(status):
        atomic(work/'progress.json', {'started':stamp, 'updated':now(), 'total':len(mods),
             'done':done, 'running':sorted(active.values()), 'status':status})
    with (work/'active').open('x') as lock:
        lock.write(str(os.getpid())+'\n')
    try:
        with cf.ThreadPoolExecutor(max_workers=jobs) as pool:
            progress("building")
            while pending or active:
                ready = sorted((m for m in pending if deps[m] <= done.keys()),
                               key=lambda m: (-weight(m),m))
                for m in ready[:jobs-len(active)]:
                    pending.remove(m)
                    active[pool.submit(compile_one,m)] = m
                    print(now(), 'START', m, flush=True)
                require(active, 'dependency cycle')
                progress("building")
                complete, _ = cf.wait(active, return_when=cf.FIRST_COMPLETED)
                for task in complete:
                    m = active.pop(task)
                    result, item = task.result()
                    answers.update(result)
                    done[m] = item
                    print(now(), 'OK', m, item['seconds'], f'{len(done)}/{len(mods)}', flush=True)
                progress("building")
        require(set(done) == set(mods), 'unfinished build')
        require(answers == expected, 'declarations or axioms differ from stored report: '
                + str(set(answers.keys()) ^ set(expected.keys())))
        for name, h in files.items():
            require(digest(work/name) == h and digest(ROOT/name) == h, 'source changed ' + name)
        for m, info in done.items():
            require(digest(work/(m+'.olean')) == info['olean'], 'object changed: ' + m)
        progress("verified")
        print('Rebuild passed. All reported axiom dependencies matched.', flush=True)
    except BaseException as exc:
        progress('stopped: ' + str(exc))
        raise
    finally:
        (work/'active').unlink(missing_ok=True)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--build', type=Path, help='fresh, non-existent directory for a full rebuild')
    parser.add_argument('--resume', action='store_true', help='resume a stopped build in a trusted directory')
    parser.add_argument('--packages', type=Path, default=ROOT/'.lake/packages',
                        help='root of pinned packages, with Mathlib cache already downloaded')
    parser.add_argument('--jobs', type=int, default=2, help='simultaneous modules, default 2')
    args = parser.parse_args()
    require(args.jobs >= 1, 'jobs must be positive')
    if args.build:
        build(args.build.resolve(), args.packages.resolve(), args.jobs, args.resume)
    else:
        require(not args.resume, '--resume also requires --build')
        sources()

if __name__ == '__main__':
    main()
