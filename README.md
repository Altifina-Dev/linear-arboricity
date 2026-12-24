# Linear arboricity for large maximum degree

**[Manuscript (PDF)](paper/LinearArboricity-2026-12-22-v44.pdf)** · [TeX](paper/LinearArboricity-2026-12-22-v44.tex) · [Proof guide](PROOF.md) · [Main Lean file](LinearArboricity/Manuscript.lean) · [Verification](VERIFY.md)

*A Proof of the Linear Arboricity Conjecture for Graphs with Large Constant Maximum Degree*

Guantao Chen, Frederic Folz and Songling Shan

Manuscript v44, 22 December 2026 · [BibTeX](paper/citation.bib)

A **linear forest** is a graph whose components are paths. A single vertex
counts as a path. The linear arboricity $\operatorname{la}(G)$ is the least
number of linear forests whose edge sets partition the edges of $G$.

There is an absolute constant $d_0$ such that every finite simple graph $G$
of maximum degree $\Delta \ge d_0$ satisfies

$$
\operatorname{la}(G) \le \left\lceil \frac{\Delta+1}{2} \right\rceil .
$$

The threshold is independent of the number of vertices. For nonempty
regular graphs in this range, equality holds. The proof leaves the
conjecture for arbitrary degrees open.

## From the paper to Lean

[Theorem 1.2](paper/LinearArboricity-2026-12-22-v44.tex#L163) gives the regular
case. The short reduction that follows explains why it suffices. Take two
copies of the graph and join corresponding vertices of degree below $\Delta$.
Repeat until the graph is regular. Restricting the resulting linear forests
to the original graph gives the desired partition.

| Statement | Declaration in `LinearArboricity.Manuscript` |
|---|---|
| Theorem 1.2, exact value for regular graphs | [`regular_linear_arboricity`](LinearArboricity/Manuscript.lean#L36) |
| The upper bound for general graphs | [`large_maximum_degree`](LinearArboricity/Manuscript.lean#L43) |
| The edge partition, with a path for every component | [`partition_into_linear_forests`](LinearArboricity/Manuscript.lean#L69) |

The [proof guide](PROOF.md#correspondence-with-the-numbered-results) matches
all 61 numbered results to PDF pages, TeX lines and Lean declarations.
For the argument as a whole, start with [`Manuscript.main`](LinearArboricity/Manuscript.lean#L32)
and the [proof outline](PROOF.md#how-the-proof-fits-together).

## Check the proof

With Lean 4.24.0, Lake, Git and Python 3.10 or later, run these commands
from the repository root.

```sh
lake exe cache get
lake build
python -B recheck.py
```

The default build includes [`LinearArboricity.Full`](LinearArboricity/Full.lean).
The last command checks the source manifest and runs all three axiom audits.
See [verification instructions](VERIFY.md) for a quick source check, a clean
build and the [recorded results](VERIFICATION.txt).

Lean verifies the formal propositions. The [internal AI review](REVIEW.md)
compares them with the manuscript and explains where the formalization
reorganizes the argument. The separate paper on path partitions is outside
this repository.
