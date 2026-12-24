import LinearArboricity.Full

/-! Source audit for LinearArboricity-2026-12-22-v44.tex.
See PROOF.md for the manuscript-to-Lean correspondence. -/

open LinearArboricity SimpleGraph
open scoped Classical

universe u

#print LinearArboricity.IsLinearForest
#print LinearArboricity.Partitions
#print LinearArboricity.la
#print LinearArboricity.Cycles.Detach.ExteriorTheorem
#print LinearArboricity.Cycles.Detach.ListHostTheorem
#print LinearArboricity.Manuscript.main

example :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ {V : Type u} [Fintype V] [Nonempty V] (G : SimpleGraph V),
      G.IsRegularOfDegree d → la G = ⌈((d : ℝ) + 1) / 2⌉₊ :=
  LinearArboricity.Manuscript.regular_linear_arboricity.{u}

example :
    ∃ d₀ : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
      d₀ ≤ G.maxDegree → la G ≤ ⌈((G.maxDegree : ℝ) + 1) / 2⌉₊ :=
  LinearArboricity.Manuscript.large_maximum_degree.{u}

example :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
      G.maxDegree ≤ d → HasPartition G ⌈((d : ℝ) + 1) / 2⌉₊ :=
  LinearArboricity.Manuscript.partition_at_bound.{u}

example :
    ∃ d₀ : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V), d₀ ≤ G.maxDegree →
      ∃ (F : Fin ⌈((G.maxDegree : ℝ) + 1) / 2⌉₊ → SimpleGraph V),
        (∀ i, F i ≤ G) ∧ (∀ x y, G.Adj x y ↔ ∃! i, (F i).Adj x y) ∧
        ∀ i v, ∃ (x y : V) (p : (F i).Walk x y), p.IsPath ∧
          (∀ z, z ∈ p.support ↔ (F i).Reachable v z) ∧
          ∀ z w, s(z,w) ∈ p.edges ↔ (F i).Reachable v z ∧ (F i).Adj z w :=
  LinearArboricity.Manuscript.partition_into_linear_forests.{u}

/- 1.2  Regular equality and the uniform bound -/
#print axioms LinearArboricity.Manuscript.regular_linear_arboricity
#print axioms LinearArboricity.Manuscript.large_maximum_degree
#print axioms LinearArboricity.Manuscript.partition_into_linear_forests

/- 2.1  Coloring with detachable edges -/
#print axioms LinearArboricity.Manuscript.exterior

/- 2.2  Extension over dense clusters -/
#print axioms LinearArboricity.FullDense.extension

/- 2.3  Disjoint clusters with prescribed members -/
#print axioms LinearArboricity.Cluster.full_clusters

/- 2.4  Reversing one compression -/
#print axioms LinearArboricity.full_reversal

/- 2.5  Compressing an independent set -/
#print axioms LinearArboricity.full_compression

/- 3.1  Bounded differences -/
#print axioms LinearArboricity.FullProb.bounded_differences

/- 3.2  A uniform bijection -/
#print axioms LinearArboricity.FullProb.bijection

/- 3.3  Rare inputs -/
#print axioms LinearArboricity.FullProb.rare

/- 3.4  Two Chernoff inequalities in each model -/
#print axioms LinearArboricity.FullProb.Inputs.chernoff
#print axioms LinearArboricity.FullProb.subset_chernoff

/- 3.5  The local lemma for sums -/
#print axioms LinearArboricity.FullProb.local_for_sums

/- 3.6  Minimum degree, girth and connected sets -/
#print axioms LinearArboricity.FullProb.minimum_subgraph
#print axioms LinearArboricity.FullProb.multigraph_bound
#print axioms LinearArboricity.FullProb.connected_sets

/- 3.7  Signs on a component and reversible walks -/
#print axioms LinearArboricity.FullProb.sign_component

/- 3.8  Integral rounding with prescribed differences -/
#print axioms LinearArboricity.Balance.round_arcs

/- 3.9  Balanced choice -/
#print axioms LinearArboricity.FullProb.balanced_choice

/- 3.10  Changing one side of a weighted matrix -/
#print axioms LinearArboricity.FullProb.changing_side

/- 3.11  Sampling tests for cuts -/
#print axioms LinearArboricity.FullProb.sampling

/- 4.1  Selecting edges from lists of paths -/
#print axioms LinearArboricity.Cycles.full_list_theorem

/- 4.2  Coloring with a list system and detachable edges -/
#print axioms LinearArboricity.Manuscript.list_host

/- 5.1  Layouts in the dense extension -/
#print axioms LinearArboricity.FullDense.layouts

/- 5.2  Hamilton paths in the template -/
#print axioms LinearArboricity.Dense.Template.template

/- 5.3  Sparse marks and requests -/
#print axioms LinearArboricity.Dense.Template.Prepared.balanced

/- 5.4  Intact segments -/
#print axioms LinearArboricity.Dense.Template.DegreeState.runs

/- 5.5  Merging components by four switches -/
#print axioms LinearArboricity.Dense.Template.Selection.threecycle

/- 6.1  Matching with ranks -/
#print axioms LinearArboricity.Cycles.full_rank_matching

/- 8.1  The initial short-path cover -/
#print axioms LinearArboricity.Cover.cover

/- 8.2  Bipartite expanders and the sparse remainder -/
#print axioms LinearArboricity.Body.Ratio.bodies
#print axioms LinearArboricity.Body.Prepared.bounds

/- 8.3  Escape from a small family -/
#print axioms LinearArboricity.Body.Family.escape

/- 8.4  The pools -/
#print axioms LinearArboricity.Body.Prepared.pools

/- 9.1  Separation and protected intervals -/
#print axioms LinearArboricity.Transfer.separation

/- 9.2  Coarse groups, orientations and the main division -/
#print axioms LinearArboricity.Sockets.ambient_groups
#print axioms LinearArboricity.Splitting.setup_orientations
#print axioms LinearArboricity.Channel.refine_stage
#print axioms LinearArboricity.Channel.Turn.counted_split
#print axioms LinearArboricity.Sockets.Bind.counted_split

/- 9.3  Division for the remainder -/
#print axioms LinearArboricity.Payment.Prime.Marked.primed
#print axioms LinearArboricity.Payment.Prime.Marked.refine_groups

/- 9.4  Witnesses -/
#print axioms LinearArboricity.Potential.full_witness

/- 9.5  Counting witnesses -/
#print axioms LinearArboricity.Potential.count_full_witness

/- 9.6  Spread of walks -/
#print axioms LinearArboricity.Splitting.SparseCopies.spread

/- 9.7  Loss when transferring walks -/
#print axioms LinearArboricity.Diffusion.Before.transfer

/- 9.8  Separation of critical edges -/
#print axioms LinearArboricity.Separation.Separated.girth
#print axioms LinearArboricity.Separation.Separated.distance
#print axioms LinearArboricity.Separation.Separated.four

/- 9.9  Bounds on requests -/
#print axioms LinearArboricity.Separation.request_bounds

/- 9.10  Clean edges in a component -/
#print axioms LinearArboricity.Separation.full_component
#print axioms LinearArboricity.Payment.Prime.Marked.Tight.many_plain

/- 9.11  Terminal division, exits, loss and side differences -/
#print axioms LinearArboricity.Channel.Activated.final_split_with
#print axioms LinearArboricity.Channel.Activated.Protected.parents

/- 9.12  Terminal division for the remainder -/
#print axioms LinearArboricity.Payment.Prime.Marked.final_split

/- 9.13  Directions in a multigraph -/
#print axioms LinearArboricity.Terminal.Multi.directions_sum

/- 9.14  Permitted pairs -/
#print axioms LinearArboricity.Terminal.Project.Input.permit

/- 9.15  Return probabilities -/
#print axioms LinearArboricity.Terminal.Multi.returns_inclusive
#print axioms LinearArboricity.Terminal.Multi.returns

/- 9.16  Distinct raw fragments -/
#print axioms LinearArboricity.Terminal.Trace.Raw.distinct_on

/- 9.17  Negative cycles -/
#print axioms LinearArboricity.Terminal.Links.Reduced.negative
#print axioms LinearArboricity.Terminal.Links.Reduced.vertex_disjoint

/- 9.18  The fragment decomposition -/
#print axioms LinearArboricity.Terminal.Links.full_fragments
#print axioms LinearArboricity.Terminal.Links.removed_bounds

/- 9.19  Many independent signs -/
#print axioms LinearArboricity.Terminal.Trace.Fragments.many_eligible
#print axioms LinearArboricity.Terminal.Trace.Raw.many_free

/- 9.20  Tracing a short monochromatic cycle -/
#print axioms LinearArboricity.Terminal.Trace.trace

/- 10.1  Simultaneous payments -/
#print axioms LinearArboricity.Payment.ordered_payments
#print axioms LinearArboricity.Protect.OrderedIntervals.list
#print axioms LinearArboricity.Payment.ordered_batches

/- 10.2  Excluded choices -/
#print axioms LinearArboricity.Payment.Task.Data.excluded_sharp

/- 10.3  The local lemma for payments -/
#print axioms LinearArboricity.Payment.Job.paylocal

/- 11.1  Directed Hamilton cycle -/
#print axioms LinearArboricity.FullWire.directed_hamilton

/- 11.2  Choosing layers -/
#print axioms LinearArboricity.Cut.ArcHypotheses.layers_claim

/- 11.3  Connecting the layers -/
#print axioms LinearArboricity.Cut.Zones.connect_claim

/- 11.4  Short cycles of length divisible by four -/
#print axioms LinearArboricity.Cut.Zones.cycles4

/- 11.5  Settings for the switches -/
#print axioms LinearArboricity.Cut.Router.Kit.settings

/- 11.6  Degrees and cut ratios on the return layers -/
#print axioms LinearArboricity.Cut.ArcHypotheses.return_claim

/- 11.7  Degrees of triples for the first matching -/
#print axioms LinearArboricity.Payment.Moves.Assigned.label_iff
#print axioms LinearArboricity.Payment.Moves.Assigned.tripledegrees
#print axioms LinearArboricity.Payment.Moves.Assigned.match_exits

/- 11.8  Replacement and rejoining -/
#print axioms LinearArboricity.Payment.Moves.reconnect
#print axioms LinearArboricity.FullWire.one_circuit
#print axioms LinearArboricity.Payment.stage_replacement
#print axioms LinearArboricity.Payment.Route.circuits

/- 11.9  Joined cycles, ports and counts -/
#print axioms LinearArboricity.Payment.Route.has_port
#print axioms LinearArboricity.Payment.Route.port_iff
#print axioms LinearArboricity.Payment.Route.joined_counts
#print axioms LinearArboricity.Payment.stage_completion_exact

/- Additional checks -/
#print axioms LinearArboricity.V44.main
#print axioms LinearArboricity.V44.stages
#print axioms LinearArboricity.V44.regular_construction
#print axioms LinearArboricity.V44.partition_at_bound
#print axioms LinearArboricity.FullProb.avoid
#print axioms LinearArboricity.FullProb.Inputs.finite
#print axioms LinearArboricity.FullProb.Inputs.single
#print axioms LinearArboricity.FullProb.Inputs.separate
#print axioms LinearArboricity.Cycles.StageRanks.full_matching
#print axioms LinearArboricity.Cycles.Detach.diagonal
#print axioms LinearArboricity.Cube.Splits.min_degree
#print axioms LinearArboricity.Cube.Splits.real_bound
#print axioms LinearArboricity.Cube.regular
#print axioms LinearArboricity.Body.Ratio.Step.cut
#print axioms LinearArboricity.FullInitial.choose
#print axioms LinearArboricity.Cover.initial_interval
#print axioms LinearArboricity.Sockets.opening
#print axioms LinearArboricity.Body.Prepared.local_sparse_ambient
#print axioms LinearArboricity.Payment.Position.conditions
#print axioms LinearArboricity.Channel.Course.test_degree
#print axioms LinearArboricity.Payment.separation_rate
#print axioms LinearArboricity.Fragments.Law.physical_scalars
#print axioms LinearArboricity.Fragments.Law.five
#print axioms LinearArboricity.Terminal.Project.Saved.select_signs
#print axioms LinearArboricity.Channel.Turn.level_bound
#print axioms LinearArboricity.Channel.Turn.Counted.costs
#print axioms LinearArboricity.Sockets.Line.Broad.reach
#print axioms LinearArboricity.Sockets.Line.groups
#print axioms LinearArboricity.Terminal.Project.finish_compare
#print axioms LinearArboricity.Fragments.Book.guard_side
#print axioms LinearArboricity.Fragments.SideLoss.weighted
#print axioms LinearArboricity.Payment.Endgame.Supply.descend_with
#print axioms LinearArboricity.Channel.division_protected
#print axioms LinearArboricity.Payment.Setup.guard_all
#print axioms LinearArboricity.Terminal.FixedExponent.counterexample
#print axioms LinearArboricity.Sockets.connect
#print axioms LinearArboricity.Payment.Prime.Marked.splits
#print axioms LinearArboricity.Cycles.StageRanks.filtered_stage_matching
#print axioms LinearArboricity.Cycles.StageRanks.FilteredMatching.degrees
#print axioms LinearArboricity.Cycles.StageRanks.FilteredMatching.local_loss
#print axioms LinearArboricity.Cycles.StageRanks.FilteredMatching.unused
#print axioms LinearArboricity.Payment.Route.Exact.all_paths
#print axioms LinearArboricity.Payment.Route.Exact.first_allowed
#print axioms LinearArboricity.Payment.marked_run_exact
#print axioms LinearArboricity.Payment.eventually_marked_exact
#print axioms LinearArboricity.Sockets.regular_exact
#print axioms LinearArboricity.Cycles.Detach.list_host_of_regular
#print axioms LinearArboricity.Cycles.Detach.exterior_of_list_host
#print axioms LinearArboricity.no_marks
#print axioms LinearArboricity.FullDense.components
#print axioms LinearArboricity.Manuscript.main
#print axioms LinearArboricity.Manuscript.regular_construction
#print axioms LinearArboricity.Manuscript.partition_at_bound
#print axioms LinearArboricity.Payment.WindowSets.overlap
#print axioms LinearArboricity.Payment.ColorsAt.all_windows
#print axioms LinearArboricity.Payment.Joins.retain
#print axioms LinearArboricity.Payment.Route.cycle_ends
#print axioms LinearArboricity.Payment.Moves.new_side_tags
#print axioms LinearArboricity.Payment.Route.watch_every
#print axioms LinearArboricity.Payment.run_stored
#print axioms LinearArboricity.Payment.stored_batches
#print axioms LinearArboricity.Payment.eventually_stored
#print axioms LinearArboricity.Sockets.regular_stored
#print axioms LinearArboricity.Channel.division_all
#print axioms LinearArboricity.Payment.stage_payments
#print axioms LinearArboricity.Payment.stage_payments_with_seven
#print axioms LinearArboricity.Payment.protected_payments
#print axioms LinearArboricity.Payment.ordered_side
#print axioms LinearArboricity.Payment.ordered_payments_seven
#print axioms LinearArboricity.Payment.OrderedPayment.toProtected
#print axioms LinearArboricity.Payment.Setup.guard_payment
#print axioms LinearArboricity.Payment.Setup.guard_stored
#print axioms LinearArboricity.Payment.Route.cycle_pool
#print axioms LinearArboricity.Payment.Route.pool_intersection_edges
#print axioms LinearArboricity.Payment.Route.record_report
