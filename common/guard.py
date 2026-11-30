"""Run guard: record the commit a run used, and refuse a dirty tree (files under any results/ directory excepted)."""
import json, os, subprocess, sys, time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

def head():
    out = subprocess.run(['git', '-C', ROOT, 'status', '--porcelain', '--untracked-files=all'],
                         capture_output=True, text=True, check=True).stdout
    dirty = [l for l in out.splitlines() if '/results/' not in l and not l[3:].startswith('results/')]
    if dirty and os.environ.get('SPIKE_ALLOW_DIRTY') != '1':
        sys.exit('refusing to run on a dirty tree:\n' + '\n'.join(dirty))
    sha = subprocess.run(['git', '-C', ROOT, 'rev-parse', 'HEAD'], capture_output=True, text=True, check=True).stdout.strip()
    return sha + ('-dirty' if dirty else '')

def write(spike_dir, name, obj):
    d = os.path.join(spike_dir, 'results'); os.makedirs(d, exist_ok=True)
    obj = dict(obj); obj.setdefault('written', time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime()))
    with open(os.path.join(d, name), 'w') as f:
        json.dump(obj, f, indent=1, sort_keys=True)
