import LinearArboricity
import LinearArboricity.MainReduction
import LinearArboricity.ClusterChoices
import LinearArboricity.CutTransferWalkExact

/-! The supplementary imports retain earlier reductions and
alternative lemmas. The main library needs only Statement. -/

open LinearArboricity

#print RegularEquality
#print LargeMaximumDegree
#check conditional_main
#print axioms conditional_main
#print axioms la_regular_lower
#print axioms LocalLemma.for_sums
#print axioms Dense.Template.hamilton_partition
#print axioms Cycles.Table.budget
#print axioms Sampling.reserve_low
#print axioms Completion.sparse_completion
#check reduction_v44
#print axioms reduction_v44
#print axioms Cover.vizing
#print axioms Cover.initial
#print axioms Stage.start
#print axioms Cycles.finalize
#print axioms Cycles.derive_table
#print axioms Balance.round_arcs
#print axioms Balance.balanced_choice
#print axioms Signs.euler
#print axioms Signs.even_signs
#print axioms Signs.free_signs
#print axioms Body.prepare
#print axioms Cycles.stages_of_bodies
#check large_degree_of_requests_and_stages
#print axioms large_degree_of_requests_and_stages
#print axioms Cycles.list_theorem
#print axioms Dense.Template.layouts_of_requests
#print axioms Signs.balanced_orientation
#print axioms Marks.Marked.cyclic
#print axioms Balance.Split.after_cuts
#print axioms Cut.two_sides
#print axioms Cut.Bounds.fails
#print axioms Cut.Bounds.fixed_size
#print axioms Pool.exists_pools
#print axioms Waiting.estimate
#print axioms Transfer.exists_transfer
#print axioms Potential.extract
#print axioms Potential.count_witness
#print axioms Potential.start
#check large_degree_of_interchanges_and_stages
#print axioms large_degree_of_interchanges_and_stages
#print axioms Dense.Template.layouts_of_interchanges
#print axioms Balance.coarse
#print axioms Balance.in_stage
#print axioms Diffusion.spread
#print axioms Diffusion.Flexible.assign_stage
#print axioms Splitting.level
#print axioms Splitting.scarce
#print axioms Splitting.split_packets
#print axioms Splitting.opening
#print axioms Splitting.Allowed.last
#print axioms TagTest.Scheduled.choose
#print axioms Terminal.divisions
#print axioms Terminal.Directions.directions_bound
#print axioms Terminal.Sequence.distinct_raw
#print axioms Cut.tag_failure
#print axioms Cut.Expands.cheeger
#print axioms Cut.ArcHypotheses.zones
#print axioms Cut.Zones.connect
#print axioms Cut.Zones.fill
#check large_degree_of_stages
#print Cycles.RunStages
#print axioms large_degree_of_stages
#print axioms Dense.Template.template_layouts
#print axioms Dense.extension
#print axioms Splitting.ready_groups
#print axioms Splitting.build_chain
#print axioms Separation.Conflicts.schedule
#print axioms Separation.component
#print axioms Separation.allocate
#print axioms Separation.hit_components
#print axioms Separation.Separated.clean_window
#print axioms Signs.close_all
#print axioms Balance.local_level
#print axioms Fragments.decide_level
#print axioms Fragments.Incidence.law
#print axioms Fragments.Law.allFamilies
#print axioms Fragments.Law.matrix_ok
#print axioms Fragments.four
#print axioms Fragments.scale_range
#print axioms Cut.directed_hamilton
#print axioms Cycles.StageRanks.stage_matching
#print axioms Payment.Frame.pay
#print axioms Payment.Groups.neighbors
#print axioms Fragments.Panel.choose
#print axioms Balance.nested_level
#print axioms Payment.HubSplit.of_signs
#print axioms Channel.panel
#print axioms Channel.Plan.fair
#print axioms Channel.Plan.whole_true
#print axioms Payment.Frame.match_all
#print axioms Terminal.Free.Slots.Ready.choose
#print axioms Channel.split_level
#print axioms Channel.Data.advance
#print axioms Channel.High.run
#print axioms Channel.reach_middle
#print axioms Channel.Middle.two
#print axioms Terminal.Project.finish_split
#print axioms Payment.Prime.Input.prepare
#print axioms Payment.Prime.Books.finish
#print axioms Payment.eventually_output
#print Payment.MainSplits
#print Payment.Prime.Splits
#check large_degree_of_splits
#print axioms large_degree_of_splits
#print axioms Channel.to_separation
#print axioms Channel.Turn.transfer
#print axioms Channel.Turn.decide_all
#print axioms Channel.RoundBoard.three
#print axioms Channel.RoundBoard.down
#print axioms Terminal.Project.halve
#print axioms Payment.Endgame.execution
#print axioms Payment.Endgame.prepared
#print axioms isLinearForest_iff_component_paths
#check regular_linear_arboricity
#check large_maximum_degree
#check partition_at_bound
#check partition_into_linear_forests
#print axioms regular_linear_arboricity
#print axioms large_maximum_degree
#print axioms partition_at_bound
#print axioms partition_into_linear_forests
#print axioms linear_arboricity
