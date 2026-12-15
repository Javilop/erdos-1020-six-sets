#!/usr/bin/env python3
"""Replay each project module in the Lean kernel against its imports.

Use with a successful fresh build from verify_lean.py. This is the ordinary
module-by-module mode of leanchecker. Each call processes one module. This
is a second pass of the same kernel, not an independent proof assistant.
"""
import argparse
import concurrent.futures as cf
import json
from pathlib import Path
import shutil
import subprocess as sp
import time

import verify_lean as v

def replay(work, packages, jobs, resume):
    mods, _, _, _, files = v.sources()
    env, pins = v.check_toolchain(packages, work)
    exe = shutil.which('leanchecker')
    v.require(exe and Path(exe).resolve().parent == Path(shutil.which('lean')).resolve().parent,
              'put the pinned toolchain first on PATH, e.g. via lake env')
    inputs = json.loads((work/'inputs.json').read_text())
    v.require(inputs == {'dependencies':pins, 'manifest':v.digest(v.ROOT/'Fuentes.txt'),
                         'axioms':v.digest(v.ROOT/'Axiomas.txt'),
                         'script':v.digest(v.ROOT/'verify_lean.py')}, 'different build inputs')
    build = json.loads((work/'progress.json').read_text())
    objects = build['done']
    v.require(build['status']=='verified' and set(objects)==set(mods), 'expected a complete rebuild')

    def intact():
        v.require({p.stem for p in work.glob('*.olean')} == set(mods), 'unexpected module')
        for name, h in files.items():
            v.require(v.digest(work/name) == h, 'modified source '+name)
        for m in mods:
            v.require(v.digest(work/(m+'.olean'))==objects[m]['olean'], 'modified object '+m)
    intact()
    env['LEAN_NUM_THREADS'] = '1'
    logs = work/'replays'
    state = work/'replay.json'
    lock = work/'replay-active'
    done = {}
    identity = {'build':v.digest(work/'progress.json'), 'script':v.digest(Path(__file__)),
                'leanchecker':v.digest(Path(exe).resolve())}
    started = v.now()
    if resume:
        old = json.loads(state.read_text())
        v.require(old['identity']==identity and old['done'].keys()<=objects.keys(),
                  'replay inputs changed')
        done = old['done']
        started = old['started']
        for m,h in done.items():
            v.require(v.digest(logs/(m+'.log'))==h['log'], 'changed replay log '+m)
    else:
        v.require(not state.exists(), 'use --resume or a new build')
        logs.mkdir(exist_ok=False)

    def one(m):
        start = time.monotonic()
        result = sp.run([exe,'-v',m], cwd=work, env=env, stdout=sp.PIPE, stderr=sp.STDOUT)
        output = logs/(m+'.log')
        output.write_bytes(result.stdout)
        v.require(result.returncode == 0 and result.stdout.decode().strip()=='replaying '+m,
                  f'check replays/{m}.log, exit {result.returncode}')
        return {'seconds':round(time.monotonic()-start,2), 'log':v.digest(output), 'finished':v.now()}

    # Long modules go first to avoid leaving one expensive task at the end.
    queue = sorted((m for m in mods if m not in done), key=lambda m:(objects[m]['seconds'],m))
    active = {}
    def progress(status):
        v.atomic(state, {'started':started, 'updated':v.now(), 'total':len(mods), 'done':done,
                         'running':sorted(active.values()), 'status':status, 'identity':identity})
    lock.touch(exist_ok=False)
    try:
        with cf.ThreadPoolExecutor(max_workers=jobs) as pool:
            progress('replaying')
            while queue or active:
                while queue and len(active) < jobs:
                    m = queue.pop()
                    active[pool.submit(one,m)] = m
                    print(v.now(), 'START', m, flush=True)
                progress('replaying')
                complete, _ = cf.wait(active, return_when=cf.FIRST_COMPLETED)
                for task in complete:
                    m = active.pop(task)
                    done[m] = task.result()
                    print(v.now(), 'OK', m, done[m]['seconds'], f'{len(done)}/{len(mods)}', flush=True)
                progress('replaying')
        v.require(set(done)==set(mods), 'missing replays')
        intact()
        progress('verified')
        print('Kernel replay passed on every project module.',flush=True)
    except BaseException as e:
        progress('stopped: '+str(e))
        raise
    finally:
        lock.unlink(missing_ok=True)

if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--build',type=Path,required=True)
    p.add_argument('--packages',type=Path,default=v.ROOT/'.lake/packages')
    p.add_argument('--resume',action='store_true')
    p.add_argument('--jobs',type=int,default=2)
    a = p.parse_args()
    v.require(a.jobs>=1,'jobs must be positive')
    replay(a.build.resolve(),a.packages.resolve(),a.jobs,a.resume)
