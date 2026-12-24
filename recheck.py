"""Verify the Lean source manifest and all three axiom reports.

Default: use the library built by 'lake build LinearArboricity.Full'.
With --clean: use LEAN_BIN and MATHLIB_DIR for an isolated local build.
"""
import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parent
AUDITS = ("MainAudit.lean", "Audit.lean", "FullAudit.lean")
ALLOW = {"propext", "Classical.choice", "Quot.sound"}
DIGEST = "5041efaeba2a894b3b8739aa4f9c48ec91bf68519c286c4219142fd1da32600f"


def manifest():
    files = list(ROOT.glob("*.lean")) + list((ROOT / "LinearArboricity").glob("*.lean"))
    names = {path.relative_to(ROOT).as_posix(): path.read_bytes() for path in files}
    data = "".join(f"{hashlib.sha256(v).hexdigest()}  {n}\n" for n, v in sorted(names.items()))
    if hashlib.sha256(data.encode()).hexdigest() != DIGEST:
        raise SystemExit("Lean sources differ from the recorded release.")
    if data.encode() != (ROOT / "SOURCES.sha256").read_bytes():
        raise SystemExit("SOURCES.sha256 differs from the computed manifest.")
    pending = set(AUDITS)
    seen = set()
    while pending:
        src = pending.pop()
        seen.add(src)
        imports = re.findall(r"^import (LinearArboricity(?:\.\w+)*)\s*$",
                             names[src].decode("utf-8"), re.M)
        pending.update({n.replace(".", "/") + ".lean" for n in imports} - seen)
    if set(names) != seen:
        raise SystemExit(f"Files outside the audited import closure: {set(names) - seen}")
    return len(names), sum(len(v.splitlines()) for v in names.values())


def validate(name, output):
    wanted = re.findall(r"^#print axioms (\S+)", (ROOT / name).read_text(encoding="utf-8"), re.M)
    found = re.findall(r"'([^'\n]+)' (?:depends on axioms:\s*\[([^\]]*)\]|"
                       r"does not depend on any axioms)", output)
    if len(found) != len(wanted):
        raise SystemExit(f"{name}: expected {len(wanted)} reports, saw {len(found)}")
    used = set()
    for target, (actual, raw) in zip(wanted, found):
        if not (actual == target or actual == "LinearArboricity." + target):
            raise SystemExit(f"Unexpected declaration {actual} for {target}")
        axioms = {x.strip() for x in raw.split(",") if x.strip()}
        if axioms - ALLOW:
            raise SystemExit(f"{actual}: unexpected dependencies {axioms - ALLOW}")
        used.update(axioms)
    print(f"{name} passed, {len(found)} reports, axioms {sorted(used)}", flush=True)
    return len(found)


def audit(command, env):
    total = 0
    for name in AUDITS:
        print("Checking", name, flush=True)
        result = subprocess.run([*command, "-j2", "-DwarningAsError=true", name],
                                cwd=ROOT, env=env, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT, encoding="utf-8", errors="replace")
        if result.returncode:
            print(result.stdout)
            raise SystemExit(result.returncode)
        total += validate(name, result.stdout)
    print(f"Passed all {total} axiom reports.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--clean", action="store_true", help="use a fresh directory with verify.py")
    group.add_argument("--sources", action="store_true", help="only check source integrity")
    parser.add_argument("-j", "--jobs", type=int, default=2)
    args = parser.parse_args()
    count, lines = manifest()
    print(f"Manifest matches, {count} sources and {lines} lines, SHA256 {DIGEST}", flush=True)
    if args.sources:
        return
    if args.clean:
        missing = [v for v in ("LEAN_BIN", "MATHLIB_DIR") if not os.environ.get(v)]
        if missing:
            parser.error("Provide directories in " + " and ".join(missing))
        os.environ.setdefault("LINEAR_BUILD", tempfile.gettempdir())
        import check
        import verify
        base = check.BUILD.resolve()
        base.mkdir(exist_ok=True, parents=True)
        with tempfile.TemporaryDirectory(prefix="v44-", dir=base) as temp:
            verify.run(["LinearArboricity/Full.lean"], args.jobs, Path(temp))
            audit([check.exe], check.env)
    else:
        audit(["lake", "env", "lean"], os.environ.copy())
    manifest()


if __name__ == "__main__":
    main()
