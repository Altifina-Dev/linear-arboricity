# Internal review of the v44 formalization

The comparison source is `LinearArboricity-2026-12-22-v44.tex`.
Its SHA-256 is
`7909b9c6a06e915118cd82d17e2bb5fbfa7aad418cab9d605b4e40bb4a6d0973`.
The corresponding formal entry point is
[Manuscript.lean](LinearArboricity/Manuscript.lean), SHA-256
`0c22272b2d3a02c6f4deda3760b1fca684eda98cbfdc7f39b854ef6f1e405f45`.

## Scope of the review

The internal checks on 24 December 2026 used separate AI readers
for the statement comparison, the splitting argument in §9, the
repairs, and the final assembly. They compared the graph predicates,
parameter order, hypotheses and conclusions with v44. They read the
sources independently of the build checks. The reviews found no
remaining missing premise for the two marked theorems, the regular
equality, or the large maximum degree bound.

The source comparison and Lean verification answer different questions.
Lean checks proofs of the stated formal propositions. Identifying those
propositions with a paper requires mathematical judgment. The review
gives no external peer assessment, publication clearance or priority claim.

## Findings and resolutions

| Review finding | Resolution |
|---|---|
| A specialized construction omitted detachable edges and a full path-list statement. | [Marked host](LinearArboricity/FullDetachStatements.lean), [arbitrary paths](LinearArboricity/FullListTheorem.lean) and [ranks](LinearArboricity/FullListRanks.lean) supply the broader statements. |
| The expander extraction took a different maximizer. | [The extraction](LinearArboricity/FullRatioFinal.lean) now uses both maximizations and passes the chosen family to the construction. |
| Two tests were missing from the simultaneous choices. | [The original neighborhood](LinearArboricity/FullNeighborhood.lean) and [whole-family tests](LinearArboricity/WaitingHalveTests.lean) participate in the corresponding sign choices. |
| The first join initially tested only some path endpoints. | [The strict labels](LinearArboricity/FullStrictTriples.lean) and [stage completion](LinearArboricity/FullExactRoute.lean) apply the full exclusion. |
| A smaller archive kept one window per long path. | [The overlap calculation](LinearArboricity/FullSaved.lean) puts every window into the [actual run](LinearArboricity/FullStoredRun.lean), together with the pool endpoint sets. |
| Some loss bounds used a combined allowance for two sides. | [Terminal transfers](LinearArboricity/FullProtectDescent.lean) test individual sides at their actual masses. [Payments](LinearArboricity/FullStoredOutput.lean) also protect both sides individually. |
| The original interface for payments recorded block counts and mass estimates. | [Ordered intervals](LinearArboricity/FullOrderedList.lean) and [the ordered run](LinearArboricity/FullOrderedRun.lean) also retain sorted enumerations of the supports. |
| Two independent modules declared the same name for a pool identity. | The later proof is [pool_intersection_edges](LinearArboricity/FullWatchEndpoints.lean). The original declaration remains in [CutTransferWalkExact](LinearArboricity/CutTransferWalkExact.lean). The combined import includes both. |

## Interpretation

The final scope review passed for the integrated route. In particular,
a single batch record ties the refinement, payments, matches, joined
circuits and colors to the same run. The ordinary marked construction
uses `stored_batches`. The stronger conclusion retaining the sorted
lists is available in `ordered_batches`. It also uses one simultaneous
run. These results assert no fixed tie-breaking order for all stages.

The [proof guide](PROOF.md) records the variable exponent in Lemma 9.15,
the two different ambient graphs, the use of aggregate estimates
at earlier levels, and the formulation of independent inputs. Section
numbers describe mathematical correspondence. Several arguments have
been reorganized, and the full library contains alternative routes.
