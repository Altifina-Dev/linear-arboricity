"""Check selected Lean modules against an installed mathlib. Lake is the portable build."""
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parent
if not os.environ.get("LEAN_BIN") or not os.environ.get("MATHLIB_DIR"):
    sys.exit("Set LEAN_BIN and MATHLIB_DIR for an isolated build. See VERIFY.md.")
LEAN = Path(os.environ["LEAN_BIN"]).resolve()
MATHLIB = Path(os.environ["MATHLIB_DIR"]).resolve()
BUILD = Path(os.environ.get("LINEAR_BUILD", ROOT / ".lake" / "isolated")).resolve()
env = os.environ.copy()
env["PATH"] = str(LEAN) + os.pathsep + env["PATH"]
packages = [MATHLIB, *sorted((MATHLIB / ".lake/packages").iterdir())]
env["LEAN_PATH"] = os.pathsep.join(map(str, [BUILD] + [
    p / ".lake/build/lib/lean" for p in packages if p.is_dir()]))
exe = LEAN / ("lean.exe" if os.name == "nt" else "lean")


def check(name):
    src = (ROOT / name).resolve().relative_to(ROOT)
    if src.suffix != ".lean":
        raise ValueError(src)
    obj = BUILD / src.with_suffix(".olean")
    obj.parent.mkdir(exist_ok=True, parents=True)
    print("Checking", src, flush=True)
    with tempfile.TemporaryDirectory(dir=obj.parent) as tmp:
        target = Path(tmp) / obj.name
        proc = subprocess.run([exe, "-j2", "-DwarningAsError=true", "-o", target, src],
                              cwd=ROOT, env=env)
        if proc.returncode:
            sys.exit(proc.returncode)
        for attempt in range(120):
            try:
                os.replace(target, obj)
                return
            except PermissionError:
                if attempt == 119:
                    raise
                time.sleep(0.5)


if __name__ == "__main__":
    if not sys.argv[1:]:
        sys.exit("Pass module source paths in dependency order, relative to this project.")
    for arg in sys.argv[1:]:
        check(arg)
