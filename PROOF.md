# Linear arboricity in Lean

This guide follows the [v44 manuscript](paper/LinearArboricity-2026-12-22-v44.pdf).
The [main declarations](LinearArboricity/Manuscript.lean) need no input
files from the manuscript. The [full library](LinearArboricity/Full.lean)
also imports the auxiliary results proved in greater generality than the
main argument requires.

## What is proved

For all sufficiently large $d$, every nonempty finite simple $d$-regular
graph has linear arboricity $\lceil(d+1)/2\rceil$. For every finite
simple graph with sufficiently large maximum degree $\Delta$, the upper
bound is $\lceil(\Delta+1)/2\rceil$. In each statement the threshold
comes before the choice of graph and order. The proof gives no useful
numerical threshold. Conjecture 1.1 at arbitrary degrees remains outside
this result.

The public names below begin with `LinearArboricity.Manuscript.`

| Declaration | What to check |
|---|---|
| `regular_linear_arboricity` | Exact minimum in Theorem 1.2 |
| `large_maximum_degree` | Upper bound following Theorem 1.2 |
| `partition_at_bound` | For every sufficiently large $d$, the same palette works for every graph with maximum degree at most $d$ |
| `partition_into_linear_forests` | Each edge lies in exactly one class. For each vertex, a single simple path has precisely the vertices and edges of its component in that class. |

[Basic](LinearArboricity/Basic.lean) defines the spanning classes and
edge partition. [Minimum](LinearArboricity/Minimum.lean) takes the least
possible number of classes. [ComponentPaths](LinearArboricity/ComponentPaths.lean)
identifies the acyclic degree-two condition with the path description,
including isolated vertices. The [audit](FullAudit.lean) checks the
four statements above with the quantifiers written out.

## How the proof fits together

Start at [Manuscript.main](LinearArboricity/Manuscript.lean#L32) and
read the previous three declarations backwards. The dense extension
and the exterior coloring suffice for the main reduction. The exterior
coloring comes from the list host by opening each remaining cycle.
The main construction produces this host on a regular completion.

1. **The reduction.** The proof first treats odd regular degree.
   The [completion and restriction](LinearArboricity/Manuscript.lean#L51)
   also show why the vertex count never enters the threshold.
   Compression can be reversed while preserving the coloring away
   from the compressed vertices. A dense cluster is filled without
   changing the colors of previously colored edges.
2. **The exterior problem.** In [the two statements](LinearArboricity/FullDetachStatements.lean),
   `E` is the set of marked edges, `R` is the subset detached,
   and `E \ R` stays in the distinguished color. The new leaves
   are indexed by edges of `R`. The chosen injection identifies the
   original graph inside the larger graph. The class code records which
   marks must receive distinct colors. The distinguished color can be
   renamed zero. Taking the empty marked set recovers the version
   needed for the main reduction.
3. **Lists and ranks.** A list specifies possible pairs of ends of
   different paths. The [path reduction](LinearArboricity/FullListExpand.lean)
   replaces each path by its pair of ends, makes the choices, and
   expands the paths again. This gives the arbitrary-path assertions
   in Theorem 4.1 and Lemma 6.1. The proof of the list host keeps a
   separate index for every cycle edge set, avoiding a choice of base
   vertex or orientation.
4. **The main construction.** In §7 the
   [hypercube argument](LinearArboricity/FullCubeCompletion.lean)
   controls the edges used to complete the graph. The proof chooses
   a fixed positive allowance for marks before the degree threshold.
   The [diagonal implication](LinearArboricity/FullDiagonal.lean)
   is also available on its own. In §8 the
   [two maximizations](LinearArboricity/FullRatioFinal.lean) produce
   the expander family, the sparse remainder and the pools.
5. **One stage.** A [refinement](LinearArboricity/FullStoredDivision.lean)
   remembers the groups of cost $k_{\rm fin}$ and the map from colors
   to groups. It uses this same map for the real edges, tag counts,
   socket names and side differences. The [stage record](LinearArboricity/FullStoredRecord.lean)
   relates the choice of payments and the strict first matching to
   the resulting color classes. The [induction](LinearArboricity/FullStoredRun.lean)
   keeps every previous record and saves all windows and pool ends.
6. **Finishing the construction.** The
   [output](LinearArboricity/FullStoredOutput.lean) uses this run for
   the remainder. The [regular construction](LinearArboricity/FullStoredRegular.lean)
   then produces the marked host. Its threshold is uniform by the
   [parameter choice](LinearArboricity/FullStoredScales.lean).
   The separate paper on path partitions plays no part in this proof.

## Correspondence with the numbered results

The table covers all five theorems, 28 lemmas, four propositions
and 24 local claims. Pages refer to the [PDF](paper/LinearArboricity-2026-12-22-v44.pdf).
Each line number links to the statement in the [TeX source](paper/LinearArboricity-2026-12-22-v44.tex).
Lean names omit the common prefix `LinearArboricity.` Some assertions
have several parts or are proved together with others. Sections 7
and 12 contain steps of the proof without a separate numbered statement.

### §1  The main theorem

| Result | PDF page | TeX line | Subject | Lean declarations |
|---|---:|---:|---|---|
| Theorem 1.2 | 2 | [163](paper/LinearArboricity-2026-12-22-v44.tex#L163) | Regular equality and its consequence for general graphs | [`Manuscript.regular_linear_arboricity`](LinearArboricity/Manuscript.lean#L36) · [`Manuscript.large_maximum_degree`](LinearArboricity/Manuscript.lean#L43) · [`Manuscript.partition_into_linear_forests`](LinearArboricity/Manuscript.lean#L69) |

### §2  The reduction

| Result | PDF page | TeX line | Subject | Lean declarations |
|---|---:|---:|---|---|
| Theorem 2.1 | 5 | [264](paper/LinearArboricity-2026-12-22-v44.tex#L264) | Coloring with detachable edges | [`Manuscript.exterior`](LinearArboricity/Manuscript.lean#L29) |
| Theorem 2.2 | 6 | [302](paper/LinearArboricity-2026-12-22-v44.tex#L302) | Extension over dense clusters | [`FullDense.extension`](LinearArboricity/FullDenseExtension.lean#L16) |
| Lemma 2.3 | 7 | [326](paper/LinearArboricity-2026-12-22-v44.tex#L326) | Disjoint clusters with prescribed members | [`Cluster.full_clusters`](LinearArboricity/FullCluster.lean#L21) |
| Lemma 2.4 | 8 | [431](paper/LinearArboricity-2026-12-22-v44.tex#L431) | Reversing one compression | [`full_reversal`](LinearArboricity/FullCluster.lean#L47) |
| Lemma 2.5 | 9 | [476](paper/LinearArboricity-2026-12-22-v44.tex#L476) | Compressing an independent set | [`full_compression`](LinearArboricity/FullCluster.lean#L79) |

### §3  Auxiliary lemmas

| Result | PDF page | TeX line | Subject | Lean declarations |
|---|---:|---:|---|---|
| Lemma 3.1 | 16 | [856](paper/LinearArboricity-2026-12-22-v44.tex#L856) | Bounded differences | [`FullProb.bounded_differences`](LinearArboricity/FullProbProduct.lean#L92) |
| Lemma 3.2 | 16 | [868](paper/LinearArboricity-2026-12-22-v44.tex#L868) | A uniform bijection | [`FullProb.bijection`](LinearArboricity/FullProbBijection.lean#L58) |
| Lemma 3.3 | 16 | [878](paper/LinearArboricity-2026-12-22-v44.tex#L878) | Rare inputs | [`FullProb.rare`](LinearArboricity/FullProbRare.lean#L69) |
| Lemma 3.4 | 16 | [888](paper/LinearArboricity-2026-12-22-v44.tex#L888) | Two Chernoff inequalities in each model | [`FullProb.Inputs.chernoff`](LinearArboricity/FullProbSum.lean#L49) · [`FullProb.subset_chernoff`](LinearArboricity/FullProbSubset.lean#L15) |
| Lemma 3.5 | 17 | [903](paper/LinearArboricity-2026-12-22-v44.tex#L903) | The local lemma for sums | [`FullProb.local_for_sums`](LinearArboricity/FullProbLocal.lean#L46) |
| Lemma 3.6 | 18 | [963](paper/LinearArboricity-2026-12-22-v44.tex#L963) | Minimum degree, girth and connected sets | [`FullProb.minimum_subgraph`](LinearArboricity/FullProbPeel.lean#L51) · [`FullProb.multigraph_bound`](LinearArboricity/FullProbShadow.lean#L75) · [`FullProb.connected_sets`](LinearArboricity/FullProbSets.lean#L56) |
| Lemma 3.7 | 19 | [997](paper/LinearArboricity-2026-12-22-v44.tex#L997) | Signs on a component and reversible walks | [`FullProb.sign_component`](LinearArboricity/FullProbSigns.lean#L18) |
| Lemma 3.8 | 19 | [1031](paper/LinearArboricity-2026-12-22-v44.tex#L1031) | Integral rounding with prescribed differences | [`Balance.round_arcs`](LinearArboricity/RoundArcs.lean#L15) |
| Lemma 3.9 | 20 | [1044](paper/LinearArboricity-2026-12-22-v44.tex#L1044) | Balanced choice | [`FullProb.balanced_choice`](LinearArboricity/FullProbChoice.lean#L26) |
| Lemma 3.10 | 21 | [1090](paper/LinearArboricity-2026-12-22-v44.tex#L1090) | Changing one side of a weighted matrix | [`FullProb.changing_side`](LinearArboricity/FullProbCuts.lean#L50) |
| Lemma 3.11 | 22 | [1160](paper/LinearArboricity-2026-12-22-v44.tex#L1160) | Sampling tests for cuts | [`FullProb.sampling`](LinearArboricity/FullProbCuts.lean#L64) |

### §4  Lists and the exterior problem

| Result | PDF page | TeX line | Subject | Lean declarations |
|---|---:|---:|---|---|
| Theorem 4.1 | 24 | [1231](paper/LinearArboricity-2026-12-22-v44.tex#L1231) | Choosing pairs from lists of path ends | [`Cycles.full_list_theorem`](LinearArboricity/FullListTheorem.lean#L71) |
| Theorem 4.2 | 24 | [1249](paper/LinearArboricity-2026-12-22-v44.tex#L1249) | Coloring with a list system and detachable edges | [`Manuscript.list_host`](LinearArboricity/Manuscript.lean#L25) |

### §5  Dense clusters

| Result | PDF page | TeX line | Subject | Lean declarations |
|---|---:|---:|---|---|
| Lemma 5.1 | 26 | [1314](paper/LinearArboricity-2026-12-22-v44.tex#L1314) | Layouts in the dense extension | [`FullDense.layouts`](LinearArboricity/FullDenseLayout.lean#L49) |
| Claim 5.2 | 29 | [1487](paper/LinearArboricity-2026-12-22-v44.tex#L1487) | Hamilton paths in the template | [`Dense.Template.template`](LinearArboricity/FullClaimTemplate.lean#L19) |
| Claim 5.3 | 31 | [1571](paper/LinearArboricity-2026-12-22-v44.tex#L1571) | Sparse marks and requests | [`Dense.Template.Prepared.balanced`](LinearArboricity/DenseBalanced.lean#L87) |
| Claim 5.4 | 37 | [1792](paper/LinearArboricity-2026-12-22-v44.tex#L1792) | Intact segments | [`Dense.Template.DegreeState.runs`](LinearArboricity/DenseCycleGraph.lean#L346) |
| Claim 5.5 | 39 | [1863](paper/LinearArboricity-2026-12-22-v44.tex#L1863) | Merging components by four switches | [`Dense.Template.Selection.threecycle`](LinearArboricity/FullClaimTemplate.lean#L91) |

### §6  Rank matching

| Result | PDF page | TeX line | Subject | Lean declarations |
|---|---:|---:|---|---|
| Lemma 6.1 | 40 | [1907](paper/LinearArboricity-2026-12-22-v44.tex#L1907) | Matching with ranks | [`Cycles.full_rank_matching`](LinearArboricity/FullListRanks.lean#L21) |

### §8  The initial construction

| Result | PDF page | TeX line | Subject | Lean declarations |
|---|---:|---:|---|---|
| Lemma 8.1 | 47 | [2210](paper/LinearArboricity-2026-12-22-v44.tex#L2210) | The initial short-path cover | [`Cover.cover`](LinearArboricity/FullBodyCover.lean#L101) |
| Lemma 8.2 | 49 | [2289](paper/LinearArboricity-2026-12-22-v44.tex#L2289) | Bipartite expanders and the sparse remainder | [`Body.Ratio.bodies`](LinearArboricity/FullRatioFinal.lean#L73) · [`Body.Prepared.bounds`](LinearArboricity/FullBodyBounds.lean#L38) |
| Lemma 8.3 | 50 | [2334](paper/LinearArboricity-2026-12-22-v44.tex#L2334) | Escape from a small family | [`Body.Family.escape`](LinearArboricity/BodyEscape.lean#L49) |
| Lemma 8.4 | 53 | [2438](paper/LinearArboricity-2026-12-22-v44.tex#L2438) | The pools | [`Body.Prepared.pools`](LinearArboricity/FullBodyBounds.lean#L52) |

### §9  Splitting

| Result | PDF page | TeX line | Subject | Lean declarations |
|---|---:|---:|---|---|
| Lemma 9.1 | 63 | [2778](paper/LinearArboricity-2026-12-22-v44.tex#L2778) | Separation and protected intervals | [`Transfer.separation`](LinearArboricity/FullTerminalSeparation.lean#L18) |
| Proposition 9.2 | 65 | [2850](paper/LinearArboricity-2026-12-22-v44.tex#L2850) | Coarse groups, orientations and the main division | [`Sockets.ambient_groups`](LinearArboricity/FullBodyAmbient.lean#L88) · [`Splitting.setup_orientations`](LinearArboricity/FullBodyOrientationHistory.lean#L70) · [`Channel.refine_stage`](LinearArboricity/FullStoredDivision.lean#L52) · [`Channel.Turn.counted_split`](LinearArboricity/FullCountedFree.lean#L52) · [`Sockets.Bind.counted_split`](LinearArboricity/FullCountedTied.lean#L59) |
| Proposition 9.3 | 66 | [2880](paper/LinearArboricity-2026-12-22-v44.tex#L2880) | Division for the remainder | [`Payment.Prime.Marked.primed`](LinearArboricity/FullTerminalPrimed.lean#L35) · [`Payment.Prime.Marked.refine_groups`](LinearArboricity/FullPrimeContextRefine.lean#L39) |
| Claim 9.4 | 67 | [2932](paper/LinearArboricity-2026-12-22-v44.tex#L2932) | Witnesses | [`Potential.full_witness`](LinearArboricity/FullLocalWitness.lean#L103) |
| Claim 9.5 | 68 | [2945](paper/LinearArboricity-2026-12-22-v44.tex#L2945) | Counting witnesses | [`Potential.count_full_witness`](LinearArboricity/FullLocalCount.lean#L48) |
| Claim 9.6 | 70 | [3033](paper/LinearArboricity-2026-12-22-v44.tex#L3033) | Spread of walks | [`Splitting.SparseCopies.spread`](LinearArboricity/CopySpread.lean#L49) |
| Claim 9.7 | 71 | [3045](paper/LinearArboricity-2026-12-22-v44.tex#L3045) | Loss when transferring walks | [`Diffusion.Before.transfer`](LinearArboricity/WalkTransfer.lean#L34) |
| Claim 9.8 | 75 | [3135](paper/LinearArboricity-2026-12-22-v44.tex#L3135) | Separation of critical edges | [`Separation.Separated.girth`](LinearArboricity/Critical.lean#L90) · [`Separation.Separated.distance`](LinearArboricity/Critical.lean#L109) · [`Separation.Separated.four`](LinearArboricity/Critical.lean#L117) |
| Claim 9.9 | 76 | [3165](paper/LinearArboricity-2026-12-22-v44.tex#L3165) | Bounds on requests | [`Separation.request_bounds`](LinearArboricity/FullLocal.lean#L23) |
| Claim 9.10 | 77 | [3194](paper/LinearArboricity-2026-12-22-v44.tex#L3194) | Clean edges in a component | [`Separation.full_component`](LinearArboricity/FullLocalComponent.lean#L24) · [`Payment.Prime.Marked.Tight.many_plain`](LinearArboricity/FullLocalComponent.lean#L70) |
| Proposition 9.11 | 80 | [3289](paper/LinearArboricity-2026-12-22-v44.tex#L3289) | Terminal division, exits, loss and side differences | [`Channel.Activated.final_split_with`](LinearArboricity/FullProtectTerminal.lean#L72) · [`Channel.Activated.Protected.parents`](LinearArboricity/FullProtectParent.lean#L29) · [`Channel.refine_stage`](LinearArboricity/FullStoredDivision.lean#L52) |
| Proposition 9.12 | 80 | [3309](paper/LinearArboricity-2026-12-22-v44.tex#L3309) | Terminal division for the remainder | [`Payment.Prime.Marked.final_split`](LinearArboricity/FullPrimeContextLast.lean#L26) · [`Payment.Prime.Marked.primed`](LinearArboricity/FullTerminalPrimed.lean#L35) |
| Lemma 9.13 | 81 | [3334](paper/LinearArboricity-2026-12-22-v44.tex#L3334) | Directions in a multigraph | [`Terminal.Multi.directions_sum`](LinearArboricity/FullTerminalDirections.lean#L73) |
| Claim 9.14 | 84 | [3446](paper/LinearArboricity-2026-12-22-v44.tex#L3446) | Permitted pairs | [`Terminal.Project.Input.permit`](LinearArboricity/FullLocalPermit.lean#L16) |
| Lemma 9.15 | 85 | [3473](paper/LinearArboricity-2026-12-22-v44.tex#L3473) | Return probabilities | [`Terminal.Multi.returns_inclusive`](LinearArboricity/FullTerminalInclusive.lean#L171) · [`Terminal.Multi.returns`](LinearArboricity/FullTerminalReturn.lean#L71) |
| Claim 9.16 | 87 | [3510](paper/LinearArboricity-2026-12-22-v44.tex#L3510) | Distinct raw fragments | [`Terminal.Trace.Raw.distinct_on`](LinearArboricity/FullLocalSigns.lean#L18) |
| Claim 9.17 | 87 | [3529](paper/LinearArboricity-2026-12-22-v44.tex#L3529) | Negative cycles | [`Terminal.Links.Reduced.negative`](LinearArboricity/WaitingThird.lean#L52) · [`Terminal.Links.Reduced.vertex_disjoint`](LinearArboricity/WaitingThird.lean#L73) |
| Claim 9.18 | 89 | [3589](paper/LinearArboricity-2026-12-22-v44.tex#L3589) | The fragment decomposition | [`Terminal.Links.full_fragments`](LinearArboricity/FullLocalFragments.lean#L54) · [`Terminal.Links.removed_bounds`](LinearArboricity/FullLocalEnds.lean#L89) |
| Claim 9.19 | 90 | [3603](paper/LinearArboricity-2026-12-22-v44.tex#L3603) | Many independent signs | [`Terminal.Trace.Fragments.many_eligible`](LinearArboricity/FullLocalSigns.lean#L72) · [`Terminal.Trace.Raw.many_free`](LinearArboricity/FullLocal.lean#L53) |
| Lemma 9.20 | 90 | [3620](paper/LinearArboricity-2026-12-22-v44.tex#L3620) | Tracing a short monochromatic cycle | [`Terminal.Trace.trace`](LinearArboricity/FullTerminalTrace.lean#L43) |

### §10  Payments

| Result | PDF page | TeX line | Subject | Lean declarations |
|---|---:|---:|---|---|
| Lemma 10.1 | 93 | [3715](paper/LinearArboricity-2026-12-22-v44.tex#L3715) | Simultaneous payments | [`Payment.ordered_payments`](LinearArboricity/FullOrderedPayments.lean#L70) · [`Protect.OrderedIntervals.list`](LinearArboricity/FullOrderedList.lean#L65) · [`Payment.ordered_batches`](LinearArboricity/FullOrderedRun.lean#L29) |
| Claim 10.2 | 95 | [3766](paper/LinearArboricity-2026-12-22-v44.tex#L3766) | Excluded choices | [`Payment.Task.Data.excluded_sharp`](LinearArboricity/FullClaimExcluded.lean#L112) |
| Claim 10.3 | 96 | [3807](paper/LinearArboricity-2026-12-22-v44.tex#L3807) | The local lemma for payments | [`Payment.Job.paylocal`](LinearArboricity/FullClaimPay.lean#L78) |

### §11  Joining paths

| Result | PDF page | TeX line | Subject | Lean declarations |
|---|---:|---:|---|---|
| Lemma 11.1 | 98 | [3881](paper/LinearArboricity-2026-12-22-v44.tex#L3881) | Directed Hamilton cycle | [`FullWire.directed_hamilton`](LinearArboricity/FullWireHamilton.lean#L16) |
| Claim 11.2 | 99 | [3920](paper/LinearArboricity-2026-12-22-v44.tex#L3920) | Choosing layers | [`Cut.ArcHypotheses.layers_claim`](LinearArboricity/FullClaimLayers.lean#L38) |
| Claim 11.3 | 100 | [3956](paper/LinearArboricity-2026-12-22-v44.tex#L3956) | Connecting the layers | [`Cut.Zones.connect_claim`](LinearArboricity/FullClaimRoutes.lean#L30) |
| Claim 11.4 | 102 | [4020](paper/LinearArboricity-2026-12-22-v44.tex#L4020) | Short cycles of length divisible by four | [`Cut.Zones.cycles4`](LinearArboricity/FullClaimRoutes.lean#L54) |
| Claim 11.5 | 103 | [4082](paper/LinearArboricity-2026-12-22-v44.tex#L4082) | Settings for the switches | [`Cut.Router.Kit.settings`](LinearArboricity/FullClaimSettings.lean#L15) |
| Claim 11.6 | 104 | [4097](paper/LinearArboricity-2026-12-22-v44.tex#L4097) | Degrees and cut ratios on the return layers | [`Cut.ArcHypotheses.return_claim`](LinearArboricity/FullClaimLayers.lean#L88) |
| Claim 11.7 | 105 | [4142](paper/LinearArboricity-2026-12-22-v44.tex#L4142) | Degrees of triples for the first matching | [`Payment.Moves.Assigned.label_iff`](LinearArboricity/FullStrictTriples.lean#L56) · [`Payment.Moves.Assigned.tripledegrees`](LinearArboricity/FullStrictTriples.lean#L73) · [`Payment.Moves.Assigned.match_exits`](LinearArboricity/FullExactPaid.lean#L46) |
| Lemma 11.8 | 108 | [4219](paper/LinearArboricity-2026-12-22-v44.tex#L4219) | Replacement and rejoining | [`Payment.Moves.reconnect`](LinearArboricity/PaymentEdges.lean#L71) · [`FullWire.one_circuit`](LinearArboricity/FullWireCircuit.lean#L36) · [`Payment.stage_replacement`](LinearArboricity/FullWireReplace.lean#L28) · [`Payment.Route.circuits`](LinearArboricity/FullWireStage.lean#L52) |
| Lemma 11.9 | 111 | [4322](paper/LinearArboricity-2026-12-22-v44.tex#L4322) | Joined cycles, ports and counts | [`Payment.Route.has_port`](LinearArboricity/FullWireStage.lean#L27) · [`Payment.Route.port_iff`](LinearArboricity/FullWireJoined.lean#L54) · [`Payment.Route.joined_counts`](LinearArboricity/FullWireJoined.lean#L87) · [`Payment.stage_completion_exact`](LinearArboricity/FullExactRoute.lean#L79) |

## Details that matter when comparing the proofs

**Probability.** The product-space results use finite distributions.
For Lemmas 3.4 and 3.5, [Inputs](LinearArboricity/FullProbExpectation.lean)
states the expectation and independence rules on an arbitrary outcome
type. [The finite instance](LinearArboricity/FullProbConcrete.lean)
constructs those rules for the product model. This formulation leaves
the choice of a measure-theory library to the reader. The finite proof
of the graph theorem needs no assumption about such a library.

**Which graph is in use.** The initial cover and the orientations on
balls in Proposition 9.2(2) refer to the regular completion. The
[ambient construction](LinearArboricity/FullBodyAmbient.lean) keeps the
same groups when the detachable edges are deleted. Later transfers
use the graph with those edges removed. Separation in that graph does
not imply separation at the same radius in the original metric.
The primed construction uses the graph together with its receiver for
distances and allows two extra degrees in the internal estimates.

**Tests and losses.** At the start of a stage the
[six conditions](LinearArboricity/FullStageState.lean) are available.
The [original expander neighborhood](LinearArboricity/FullNeighborhood.lean)
is tested alongside the other regions. The
[simultaneous choice](LinearArboricity/WaitingHalveTests.lean) tests
whole families, samples, scalar quantities, pairs and cuts on the same
signs. The blocked set in these tests is the one at level entry.
The next step charges the new vertices. The intermediate sign choices
are made in the proofs of the individual splits. The public theorem
keeps their consequences.

For Proposition 9.11(3), the relative loss $4/(\log d)^3$ concerns
the two terminal transfers. The [side bound](LinearArboricity/FullProtectSide.lean)
uses the actual mass on each side. The estimate
[adds over pairs](LinearArboricity/FullProtectLoss.lean) and hence
applies to the original parent groups. The earlier permanent estimates
may use larger reference masses, as allowed by the convention at
[TeX line 2767](paper/LinearArboricity-2026-12-22-v44.tex#L2767). In particular, the aggregate estimates at earlier
rounds do not assert identical interval partitions in every round.

**The exponent in Lemma 9.15.** [Line 2183](paper/LinearArboricity-2026-12-22-v44.tex#L2183) lets $K$ change between
occurrences. If both input bounds are $d^K$, then the
[inclusive form](LinearArboricity/FullTerminalInclusive.lean)
gives $d^{3K+2} n\delta^{s/2}$. The exponent change matters. The
[fixed-exponent example](LinearArboricity/FullTerminalFixed.lean)
takes $d=2m$, $s=2$ and $K=n=\delta=1$. For every $m\ge 2$ it
satisfies the hypotheses and violates the conclusion with the same
exponent on both sides. The proof of v44 uses the stated convention.

**Payments.** The [stored run](LinearArboricity/FullStoredOutput.lean)
tests actual color sides, old and new windows, both sides of waiting
groups and the other protected sets. The interval constant is
$40960C$, where the construction fixes $C=100000$.
[The ordered variant](LinearArboricity/FullOrderedRun.lean) also
retains a nonincreasing enumeration of each positive support. Only a
short suffix can be omitted. Ties are allowed. The ordinary route
retains the interval and mass estimates. The ordered variant records
the extra information for its own simultaneous run. Neither formulation
requires a single choice of tie order throughout the construction.

**Labels and joins.** The [strict test](LinearArboricity/FullStrictTriples.lean)
counts every real path with the specified ends, including paths whose
ends are permanent or belong to another expander. The
[filtered matching](LinearArboricity/FullExactMatching.lean) uses these
labels. [Reindexing](LinearArboricity/FullExactExtend.lean) preserves
the chosen triples and leaves the discarded labels unused.
[Reassembly](LinearArboricity/FullExactRoute.lean) uses these same
choices. The proof of Theorem 4.2 retains the conclusions needed for
the host. The intermediate records give the extra matching details.

## Checking the package

See [verification instructions](VERIFY.md) for reproduction and
[the review record](REVIEW.md) for scope. The audit imports the
complete library. Its section headings and the table above follow
the order of the numbered statements in v44.
