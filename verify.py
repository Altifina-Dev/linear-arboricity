"""Recheck the project from source with no previously compiled local imports."""
import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
import hashlib
import os
from pathlib import Path
import re
import subprocess
import tempfile

import check


def digest(s):
    return hashlib.sha256(s).hexdigest()


def dependencies(data):
    src = data.decode("utf-8")
    # Local modules use single-line imports. Unknown or absent imports fail in Lean.
    return {name.replace(".", "/") + ".lean" for name in re.findall(
        r"^import (LinearArboricity(?:\.\w+)*)\s*$", src, re.M)}


def run(roots, jobs, output):
    contents = {}
    pending = set(roots)
    graph = TopologicalSorter()
    while pending:
        src = pending.pop()
        data = (check.ROOT / src).read_bytes()
        contents[src] = data
        imports = dependencies(data)
        graph.add(src, *imports)
        pending.update(imports - contents.keys())
    graph.prepare()
    print(len(contents), "sources in closure", flush=True)
    (output / "LinearArboricity").mkdir()
    check.BUILD = output
    check.env["LEAN_PATH"] = os.pathsep.join(
        [str(output)] + check.env["LEAN_PATH"].split(os.pathsep)[1:])
    subprocess.run([check.exe, "--version"], env=check.env, check=True)
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        running = {}
        while graph.is_active():
            for src in graph.get_ready():
                running[pool.submit(check.check, src)] = src
            done, _ = wait(running, return_when=FIRST_COMPLETED)
            for future in done:
                src = running.pop(future)
                future.result()
                graph.done(src)
    for src, data in contents.items():
        if data != (check.ROOT / src).read_bytes():
            raise SystemExit("Source changed during build: " + src)
    manifest = "".join(f"{digest(data)}  {src}\n" for src, data in sorted(contents.items()))
    print("Clean build passed for", len(contents), "sources")
    print("Source manifest SHA256", digest(manifest.encode()))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("sources", nargs="*", default=["Audit.lean"])
    parser.add_argument("-j", "--jobs", type=int, default=2)
    args = parser.parse_args()
    base = check.BUILD.resolve()
    base.mkdir(exist_ok=True, parents=True)
    with tempfile.TemporaryDirectory(prefix="recheck-", dir=base) as temp:
        run(args.sources, args.jobs, Path(temp))
