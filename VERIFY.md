# Verifying manuscript v44

The manuscript and the formalization build independently. Lean reads the
proof sources and their dependencies. The PDF and TeX file are included
so readers can compare the mathematical statements with the [proof guide](PROOF.md).

## Quick integrity check

Run the following command at the repository root with Python 3.10 or later.
It uses only the standard library.

```sh
python -B recheck.py --sources
```

This checks the [manifest](SOURCES.sha256) for all 1,567 Lean files
(137,417 lines) and verifies that the three audits import them all,
directly or indirectly. It does no proof checking. The manifest has SHA-256
`5041efaeba2a894b3b8739aa4f9c48ec91bf68519c286c4219142fd1da32600f`.
The repository preserves LF endings for the source files.

The [paper checksums](paper/SHA256SUMS) cover the original TeX and PDF.
On systems with GNU coreutils, run `sha256sum --check paper/SHA256SUMS`
from the repository root.

## Build and audit with Lake

Use a fresh checkout with Git and [elan](https://github.com/leanprover/elan)
or an existing Lean 4.24.0 installation. Use a short path on Windows.
[The toolchain file](lean-toolchain) selects Lean 4.24.0 and
[the Lake manifest](lake-manifest.json) pins mathlib v4.24.0 and its
dependencies. A first installation needs network access. The full build
can take several hours.

```sh
lake exe cache get
lake build
python -B recheck.py
```

The first command fetches compiled dependencies. The second builds
`LinearArboricity.Full` with warnings treated as errors. To request the
same module explicitly, use `lake build +LinearArboricity.Full`.
The final command runs Lean on the following audits.

| File | Axiom reports | Scope |
|---|---:|---|
| [MainAudit.lean](MainAudit.lean) | 6 | Earlier main proof and its supporting results |
| [Audit.lean](Audit.lean) | 109 | Earlier route and auxiliary results |
| [FullAudit.lean](FullAudit.lean) | 165 | Manuscript route, supporting results and explicit statement checks |

[The verifier](recheck.py) matches each report to the declaration requested
in the audit and allows only `propext`, `Classical.choice` and `Quot.sound`.
The expected total is 280 reports. Some declarations appear in more than one
audit. To see the complete output for the manuscript route, run
`lake env lean -DwarningAsError=true FullAudit.lean`.

The [verification record](VERIFICATION.txt) describes the original check of
these exact Lean sources. It reused 935 compiled files after matching their
sources and full import closures. The other 632 files were checked against
those outputs. The [dependency inspection](TRACE.md) follows 25 selected
steps in the proof of the explicit partition statement.

## Using the library

Use the full import and the `LinearArboricity.Manuscript` namespace for
v44. The shorter import `LinearArboricity` exposes an earlier specialization.

```lean
import LinearArboricity.Full

#check LinearArboricity.Manuscript.regular_linear_arboricity
#check LinearArboricity.Manuscript.large_maximum_degree
#check LinearArboricity.Manuscript.partition_into_linear_forests
#print axioms LinearArboricity.Manuscript.main
```

To try this example, save it outside the repository as `Example.lean`
and run `lake env lean /path/to/Example.lean` from the repository root.
Additional Lean files in the root would change the source manifest.

## Isolated build with an existing mathlib installation

This option rebuilds the local proof modules in an empty directory.
Set the following environment variables to absolute paths.

| Variable | Directory |
|---|---|
| `LEAN_BIN` | Directory containing the Lean 4.24.0 executable |
| `MATHLIB_DIR` | Built mathlib v4.24.0 checkout with its own `.lake/packages` |
| `LINEAR_BUILD` | Optional parent for the temporary build directory |

```sh
python -B recheck.py --clean -j 3
```

[verify.py](verify.py) works in import order and [check.py](check.py)
invokes Lean on individual modules. The audits run against the resulting
library before the temporary directory is removed. Reduce `-j` if memory is
limited.

## Rebuild the paper

The [single TeX file](paper/LinearArboricity-2026-12-22-v44.tex) contains
the figures and bibliography. With Tectonic 0.17.0, use a separate output
directory to preserve the [original PDF](paper/LinearArboricity-2026-12-22-v44.pdf).

```sh
mkdir paper/build
tectonic --outdir paper/build paper/LinearArboricity-2026-12-22-v44.tex
```

The supplied PDF was made with pdfTeX. Fonts, line breaks and PDF metadata
can differ across engines. Page references in the guide use the supplied PDF.

## GitHub Actions

The [workflow](.github/workflows/check.yml) checks the manuscript hashes
and the Lean source manifest on pushes and pull requests. A manual run
also builds the full library and runs all three axiom audits. The source
check alone establishes file integrity.
