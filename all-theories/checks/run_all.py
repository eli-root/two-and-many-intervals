"""Runs all checks in parallel and prints their output."""
import subprocess, sys, pathlib
from concurrent.futures import ThreadPoolExecutor
here = pathlib.Path(__file__).parent
files = sorted(p for p in here.glob("*.py") if p.name != "run_all.py")
def run(p):
    r = subprocess.run([sys.executable, str(p)], capture_output=True, text=True, cwd=here)
    return p.name, r.returncode, r.stdout + r.stderr
with ThreadPoolExecutor(4) as ex:
    for name, code, out in ex.map(run, files):
        print(f"== {name}: {'ran' if code == 0 else 'ERROR'}\n{out}")
