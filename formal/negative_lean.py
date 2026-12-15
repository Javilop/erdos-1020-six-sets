#!/usr/bin/env python3
"""Falsification tests for the proof inputs. Run after verify_lean.py --build."""
import argparse, json, re, subprocess as sp, tempfile
from pathlib import Path
import verify_lean as v

# Change one part of a small certificate at a time. Every replacement uses
# the same Lean grammar as the original. The untouched file must check first.
def variants(text):
    def edit(key, a, b):
        v.require(text.count(a) == 1, 'ambiguous edit: ' + key)
        return key, text.replace(a, b)
    yield 'positive', text
    yield edit('profile', 'pos2_0 : ℕ := 0x', 'pos2_0 : ℕ := 0xf')
    yield edit('coefficient', '.three 33828150 11 3 63,', '.three 33828151 11 3 63,')
    yield edit('cell', '.three 33828150 11 3 63,', '.three 33828150 11 3 163,')
    # The low bit is masked out. This is intentionally a second positive control.
    yield edit('masked_bit', '27 262144 0 1073741824,', '27 262145 0 1073741824,')
    yield edit('orientation', '27 262144 0 1073741824,', '27 0 0 0,')
    yield edit('award', 'award s2_1 39 9010000001', 'award s2_1 39 9010000002')
    # Tighten both mentions of the cap. This tests the final arithmetic
    # rather than making two type annotations disagree with each other.
    key, src = edit('cap', '1000000000 32 result = true', '1000000000 31 result = true')
    yield key, src.replace(': F.card ≤ 32 := by', ': F.card ≤ 31 := by')
    yield edit('hypothesis', 'face 16 2515179762357598018842394624 ∈ F',
               'face 16 2515179762357598018842394624 ∉ F')
    # A reader might incorrectly claim 31 from the original theorem.
    yield 'conclusion', text + """
namespace Four
example {F : Family 16} (G : Game F 2) (u : face 16 2515179762357598018842394624 ∈ F) :
    F.card ≤ 31 := Impl2.solve G u
end Four
"""

def run(text, env, root):
    root.mkdir(exist_ok=False)
    for name, data in variants(text):
        file = root/('Check_' + name + '.lean')
        file.write_text(data,encoding='utf-8')
        result = sp.run(['lean','-t0','-j2','-s32768',file.name], cwd=root,
                        env=env,stdout=sp.PIPE,stderr=sp.STDOUT,text=True)
        log = result.stdout
        (root/(name+'.log')).write_text(log,encoding='utf-8')
        if name in ('positive','masked_bit'):
            v.require(result.returncode == 0 and 'sorryAx' not in log and
                      'Four.Impl2.solve' in v.read_ax(log), 'valid control did not check')
        else:
            v.require(result.returncode == 1 and 'error' in log, 'unexpected status: ' + name)
            v.require(not any(x in log for x in ('unknown module','file not found','unexpected token',
                'object file','unknown identifier','maximum recursion depth','out of memory','Stack overflow',
                'maximum number of heartbeats','unknown constant','panic')),
                'unrelated failure, inspect ' + name)
            v.require(re.search(r'(rfl|decide|mismatch|invalid|definitionally equal|false|failed)',log,re.I),
                      'inspect rejection manually: ' + name)
        print(name, 'accepted' if result.returncode == 0 else 'rejected',flush=True)

if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--build',type=Path,required=True)
    p.add_argument('--packages',type=Path,default=v.ROOT/'.lake/packages')
    a = p.parse_args()
    work = a.build.resolve()
    s = json.loads((work/'progress.json').read_text())
    v.require(s['status']=='verified','use a verified build')
    v.require(v.digest(work/'Impl2.lean') == v.digest(v.ROOT/'Impl2.lean'),'source mismatch')
    env, _ = v.check_toolchain(a.packages.resolve(), work)
    target = Path(tempfile.mkdtemp(prefix='negative-', dir=work))/'tests'
    print('Logs in',target,flush=True)
    run((work/'Impl2.lean').read_text(encoding="utf-8"),env,target)
