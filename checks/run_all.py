"""Run every check and print PASS or FAIL with the time taken."""
import pathlib
import subprocess
import sys
import time

CHECKS = ["theorem1_identity.py", "lemmas6_7_torus.py",
          "proposition8_distances.py", "theorem2_contractions.py",
          "theorem2_exact_coefficient.py", "section8_dimensions.py",
          "section7_three_intervals.py", "theorem2_numerical.py"]

here = pathlib.Path(__file__).resolve().parent
failed = []
for name in CHECKS:
    start = time.time()
    run = subprocess.run([sys.executable, str(here/name)], cwd=here,
                         capture_output=True, text=True)
    ok = run.returncode == 0
    print(f"{'PASS' if ok else 'FAIL'}  {name}  ({time.time() - start:.0f} s)")
    print("\n".join("      " + line for line in run.stdout.splitlines()))
    if not ok:
        print(run.stderr)
        failed.append(name)
print("All checks passed." if not failed else f"Failed: {', '.join(failed)}")
sys.exit(bool(failed))
