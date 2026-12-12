import Endpoint

universe u

-- These terms must inhabit the stated types with no additional assumptions.
example : Endpoint.Statement.{u} := Endpoint.polynomial_mixing
example : Endpoint.TheoremA.{u} := Endpoint.theoremA
example : Endpoint.RecordBound.{u} := Endpoint.record_bound
example : Endpoint.Statement.{u} := Endpoint.endpoint_via_records

#check Endpoint.polynomial_mixing
#check Endpoint.theoremA
#print Endpoint.distance
#print Endpoint.worstDistance
#print Endpoint.mixingTime
#print ColoringFiveQuarters.tvDist
#print ColoringFiveQuarters.markovPow
#print ColoringFiveQuarters.heatBathKernel
#print ColoringFiveQuarters.HasChainGap

-- Display the logical surface separately from the trusted axiom set.
#print Endpoint.Statement
#print axioms Endpoint.polynomial_mixing
#print axioms Endpoint.theoremA
#print axioms Endpoint.record_bound
#print axioms Endpoint.endpoint_via_records
#print axioms Endpoint.ActualScales.record_estimate
#print axioms Endpoint.ActualScales.routing
#print axioms Endpoint.History.Frame.actual_canonical
#print axioms Endpoint.External.RouteVisits.psi_sum
#print axioms Endpoint.External.RouteVisits.psi_hidden
#print axioms Endpoint.External.RouteVisits.keyOf_mem
#print axioms Endpoint.External.RouteVisits.keyWeight_nonneg
#print axioms Endpoint.External.RouteVisits.keyOf_mem_verified
#print axioms Endpoint.External.RouteVisits.factor_step
#print axioms Endpoint.External.RouteVisits.factorProd_bound
#print axioms Endpoint.External.RouteVisits.first_determined
#print axioms Endpoint.External.RouteVisits.second_determined
#print axioms Endpoint.External.RouteVisits.factor_first
#print axioms Endpoint.External.RouteVisits.factor_second
#print axioms Endpoint.External.RouteVisits.pot_le
#print axioms Endpoint.External.RouteVisits.visit_sum
#print axioms Endpoint.External.RouteIntegrate.tags_card
#print axioms Endpoint.External.RouteIntegrate.route_visits
#print axioms Endpoint.External.RouteIntegrate.recordSum_le
#print axioms Endpoint.External.RouteIntegrate.visits_poly
#print axioms Endpoint.External.RouteIntegrate.tail_poly
#print axioms Endpoint.External.RouteIntegrate.route_inputs
#print Endpoint.TheoremA
#print Endpoint.RecordBound
#print Endpoint.ActualScales.RecordEstimate
#print axioms Endpoint.endpoint_of_records
#print axioms Endpoint.ActualScales.comparison_of_records
#print axioms Endpoint.History.Frame.actual_recorded
#print axioms Endpoint.External.RouteExplore.setupOf_valid
#print axioms Endpoint.External.RouteExplore.setupOf_numeric
#print axioms Endpoint.External.RouteExplore.setupOf_donor
#print axioms Endpoint.theoremA_of_statement
#print Endpoint.ActualScales.RoutingBound
#print axioms Endpoint.ActualScales.endpoint_of_routing
#print axioms Endpoint.ActualScales.comparison
#print axioms Endpoint.ActualScales.nonempty
#print axioms Endpoint.ActualScales.choice
#print axioms Endpoint.ActualScales.discovery_budget
#print axioms Endpoint.ActualExplore.Setup.bad_mass
#print axioms Endpoint.ActualExplore.Setup.good_of_not_bad
#print axioms Endpoint.Sweep.discovery_tail
#print axioms Endpoint.History.Frame.actual_tree_source
#print axioms Endpoint.TerminalForest.Model.oriented_prices
#print axioms Endpoint.VisitPrices.bounds
#print Endpoint.TerminalScales
#print Endpoint.TerminalComparison
#print axioms Endpoint.External.JointSupport.nuPrime_close
#print axioms Endpoint.External.JointSupport.support_bound
#print axioms Endpoint.External.JointSupport.badmass
#print axioms Endpoint.Sweep.bad_estimate
#print axioms Endpoint.Sweep.crowded_precision
#print axioms Endpoint.endpoint_of_terminal_scales
#print axioms Endpoint.TerminalForest.Model.route_family
#print axioms Endpoint.History.Frame.actual_oriented
#print axioms Endpoint.History.Frame.actual_route_local
#print axioms Endpoint.History.Frame.actual_run_tests
#print axioms Endpoint.History.Frame.actual_run_lift
#print axioms Endpoint.History.Frame.actual_tree_connected
#print axioms Endpoint.History.Frame.actual_tree_exception_bound
#print axioms Endpoint.History.Frame.actual_boundary_erased
#print axioms Endpoint.History.Frame.actual_forbid_card
#print axioms Endpoint.History.Frame.actual_run_negB
#print axioms Endpoint.TerminalEdges.assemble
#print axioms Endpoint.TerminalEdges.same_history
#print axioms Endpoint.TerminalForest.Model.endpoint_pairFlip
#print axioms Endpoint.TerminalForest.Model.edge_decode
#print axioms Endpoint.TerminalForest.Model.routeTree
#print axioms Endpoint.TerminalForest.Model.routeIdent
#print axioms Endpoint.External.RouteModel.RouteFamily.length_bound
#print axioms Endpoint.External.Fine.Setting.route_covers
#print axioms Endpoint.Explore.Plan.simultaneous
#print axioms Endpoint.Explore.Search.terminal_existsUnique
#print axioms Endpoint.Sweep.terminal_bad_tail
#print axioms Endpoint.Sweep.terminal_union
#print axioms Endpoint.endpoint_of_sweep
#print axioms Endpoint.External.Discovery.Explorer.explore_tail
#print axioms Endpoint.External.RouteModel.RouteFamily.visits_le_records
#print axioms Endpoint.endpoint_of_terminal_comparison
#print axioms Endpoint.join_inputs
#print axioms Endpoint.route_prices
#print axioms Endpoint.External.RouteModel.ofRoutes
#print axioms Endpoint.External.RouteModel.RouteFamily.normalized
#print axioms Endpoint.External.RouteModel.RouteFamily.draw
#print axioms Endpoint.History.Frame.actual_replace
#print axioms Endpoint.History.Frame.actual_unique
#print axioms Endpoint.History.Frame.actual_likelihood
#print axioms Endpoint.History.Frame.actual_history_factor
#print axioms Endpoint.History.Frame.actual_opposite_lift
#print axioms Endpoint.PaletteFloor.Joint.fine_energy
#print axioms Endpoint.Explore.BlockLayout.coloring_tail
#print axioms Endpoint.Explore.GraphTests.marked_tail
#print Endpoint.LastInputs
#check Endpoint.endpoint_of_last_inputs
#print axioms Endpoint.endpoint_of_last_inputs
#print axioms Endpoint.local_of_last_inputs
#print axioms Endpoint.exceptions_bound
#print axioms Endpoint.PaletteFloor.reveal_floor
#print axioms Endpoint.PaletteFloor.two_scales
#print axioms Endpoint.History.Frame.scheduled_local_of_exception
#print axioms Endpoint.History.Frame.score_from_threshold
#print axioms Endpoint.TerminalEdges.meeting_terminal
#print axioms Endpoint.TerminalPrices.bounds
#check Endpoint.endpoint_of_schedule
#print Endpoint.ScheduledEstimates
#print axioms Endpoint.reveal_budget
#print axioms Endpoint.ScheduledEstimates.localEstimates
#print axioms Endpoint.endpoint_of_schedule
#print axioms Endpoint.History.Frame.eight_tree_budget
#print axioms Endpoint.History.Frame.eight_score_of_error
#print axioms Endpoint.PaletteFloor.coefficients_exist
#print axioms Endpoint.PaletteFloor.coarse_floor
#print axioms Endpoint.PaletteFloor.coarse_bound
#print axioms Endpoint.PaletteFloor.incoming_bound
#print axioms Endpoint.History.Frame.actual_load
#print axioms Endpoint.History.Frame.actual_outcome
#print axioms Endpoint.History.Frame.actual_incidence
#print axioms Endpoint.History.Frame.jointLift_loss
#print axioms Endpoint.History.Frame.pin_conditional
#print axioms Endpoint.History.Frame.pinMass_variance
#print axioms Endpoint.TerminalForest.Model.curvature
#print axioms Endpoint.IndexedLaw.uniform_outcome
#print axioms Endpoint.ScheduleParams.choose
#print axioms Endpoint.ScheduleParams.bounds
#print axioms Endpoint.History.Frame.scheduled_local
#print axioms Endpoint.History.Frame.eight_budget
#print axioms Endpoint.History.Frame.score_of_local_costs
#print axioms Endpoint.Thinning.restricted_moment_eight
#print axioms Endpoint.Thinning.common_mass_lower
#print axioms Endpoint.PaletteFloor.partition_floor
#print axioms Endpoint.History.Frame.concrete_local
#print axioms Endpoint.External.Avoidance.avoid_all_exp
#print axioms Endpoint.External.Avoidance.island_sum_le
#print axioms Endpoint.External.Reconstruction.compress_dominated
#print axioms Endpoint.External.Reconstruction.draw_dominated
#print axioms Endpoint.History.Frame.eight_score_bounds
#print axioms Endpoint.History.Frame.Draws.toScoreBounds
#print axioms Endpoint.History.Frame.Draws.covariance
#print axioms Endpoint.History.Frame.Draws.cost_Q
#print axioms Endpoint.History.Frame.Draws.weighted_tree
#print axioms Endpoint.History.Frame.accepted_rejection
#print axioms Endpoint.History.Frame.acceptedProfile_pin
#print axioms Endpoint.History.Frame.accepted_pin_retention
#print axioms Endpoint.History.Frame.initial_energy
#print axioms Endpoint.History.Frame.initial_availCard
#print axioms Endpoint.Slack.sparse_mixing
#print axioms Endpoint.Slack.sparse_slack
#print axioms Endpoint.TwoHop.partition_paths
#print axioms Endpoint.TwoHop.all_sparse
#print axioms Endpoint.PaletteFloor.graph_estimates
#print axioms Endpoint.External.Compression.global_retain
#print axioms Endpoint.External.Donor.donorSwap_user
#print axioms Endpoint.External.Route.ofMeetings
#print axioms Endpoint.External.Route.meetings_decode
#print axioms Endpoint.External.Route.pathsOfMeetings
#print axioms Endpoint.External.Route.like_of_ratio
#print axioms Endpoint.External.Route.route_ratio_le
#print axioms Endpoint.External.Route.opposite_decode
#print axioms Endpoint.External.Route.MeetingData.meeting
#print axioms Endpoint.External.Route.MeetingData.routeLen_le
#print axioms Endpoint.External.Reconstruction.route_hidden
#print axioms Endpoint.External.Reconstruction.route_visits
#print axioms Endpoint.External.Compression.retain
#print axioms Endpoint.External.Compression.route_reverse_island
#print axioms Endpoint.External.Donor.test4_fail
#print axioms Endpoint.External.Avoidance.prob_agree_le
#print axioms Endpoint.PaletteFloor.rho_fixed
#print axioms Endpoint.PaletteFloor.weights_sensitivity
#print axioms Endpoint.PaletteFloor.boundary_estimates
#print axioms Endpoint.PaletteFloor.low_incoming_quarter
#print axioms Endpoint.PaletteFloor.all_high_test
#print axioms Endpoint.Slack.fixed_slack
#print axioms Endpoint.Slack.mixing
#print axioms Endpoint.Slack.unit_rate
#print axioms Endpoint.Slack.variance_with_exceptions
#print axioms Endpoint.log_degree_gap
#print axioms Endpoint.log_degree_mixing
#print axioms Endpoint.dense_island_mixing
#print axioms Endpoint.known_ranges
#print axioms Endpoint.statement_of_remaining_tests
#print axioms Endpoint.History.Frame.one_step_data
#print axioms Endpoint.History.Frame.marked_Vnext
#print axioms Endpoint.History.Frame.bracket_snoc
#print axioms Endpoint.History.Frame.Q_snoc
#print axioms Endpoint.History.Frame.projection_step
#print axioms Endpoint.History.Frame.omitted_le
#print axioms Endpoint.History.Frame.one_step_losses
#print axioms Endpoint.History.Frame.varianceSeq_initial
#print axioms Endpoint.History.Frame.historyError_sum
#print axioms Endpoint.History.Frame.terminal_projection
#check Endpoint.double_energy
#check Endpoint.ordinary_tree_bound
#check Endpoint.dense_island_gap
#check Endpoint.pin_retention
#check Endpoint.block_comparison
#check Endpoint.endpoint_of_local
#check Endpoint.endpoint_of_reveal
#print axioms Endpoint.Multi.induction_step
#print axioms Endpoint.Multi.TwoNeighbors.atVertex
#print axioms Endpoint.Multi.ParallelNeighbor.atVertex
#print axioms Endpoint.Multi.signs
#print axioms Endpoint.Multi.parallel_signs
#print axioms Endpoint.Multi.twoLeaf_bracket
#print axioms Endpoint.Multi.leaf_bracket
#print axioms Endpoint.Multi.InductionStep.doubleEnergy
#print axioms Endpoint.double_energy
#print axioms Endpoint.canonical_curvature
#print axioms Endpoint.ordinary_tree_bound
#print axioms Endpoint.list_tree_bound
#print axioms Endpoint.root_tree_bound
#print axioms Endpoint.pin_retention
#print axioms Endpoint.dense_island_gap
#print axioms Endpoint.block_comparison
#print axioms Endpoint.endpoint_of_local
#print axioms Endpoint.endpoint_of_reveal
#print axioms Endpoint.History.Frame.variance_decomposition
#print axioms Endpoint.History.Frame.split_decomposition
#print axioms Endpoint.Support.positiveRelease
#print axioms Endpoint.Support.dense_broad_probability
#print axioms Endpoint.Support.exact_release
#print axioms Endpoint.Support.retained_support
#print axioms Endpoint.Support.retained_nonempty
#print axioms Endpoint.Release.Dense.rare_quarter
#print axioms Endpoint.Release.Dense.rare_free
#print axioms Endpoint.External.exists_block_move
#print axioms Endpoint.External.nested_blocks_scales
#print axioms Endpoint.External.terminal_block_multi
#print axioms Endpoint.External.terminal_block_canonical
#print axioms Endpoint.External.block_bound_exists
#print axioms Endpoint.External.terminal_block
#print axioms Endpoint.External.nested_blocks
#print axioms Endpoint.External.ofConditionalPathsBlocks
#print axioms Endpoint.External.ofConditionalPathsBlocks_block
#print axioms Endpoint.DoubleEnergy.terminal_block
#print axioms Endpoint.DoubleEnergy.nested_blocks
#print Endpoint.DoubleEnergy
#check Endpoint.endpoint_of_double_energy_and_local
#print axioms Endpoint.Palette.TwoLeaf.energyAt
#print axioms Endpoint.DoubleEnergy.tree
#print axioms Endpoint.endpoint_of_double_energy_and_local
#print axioms Endpoint.Palette.RemainingEnergy.listTreeBound
#print axioms Endpoint.Palette.RemainingEnergy.island
#print axioms Endpoint.Multi.joined_mix
#check Endpoint.External.island_gap
#print axioms Endpoint.External.island_gap
#print axioms Endpoint.External.variance_le_large
#print axioms Endpoint.External.large_visits
#print axioms Endpoint.Multi.combine
#print axioms Endpoint.Multi.before_contract
#print Endpoint.Palette.RemainingEnergy
#print Endpoint.Palette.RemainingCase
#check Endpoint.endpoint_of_remaining_energy_and_local
#print axioms Endpoint.History.Frame.order_bound
#print axioms Endpoint.History.Frame.finish_lists
#print axioms Endpoint.History.Frame.order_curvature
#print axioms Endpoint.Palette.RemainingEnergy.rootTreeBound
#print axioms Endpoint.Multi.activeJoinedEquiv
#print axioms Endpoint.endpoint_of_remaining_energy_and_local
#print axioms Endpoint.endpoint_of_multigraph_step_and_local
#print axioms Endpoint.Palette.RemainingEnergy.tripleEnergy
#print axioms Endpoint.Palette.LeafEnergy.deletion_step
#print axioms Endpoint.Multi.InductionStep.canonical
#print axioms Endpoint.Multi.bound_of_induction
#print axioms Endpoint.Forest.Energy.transport
#print axioms Endpoint.Palette.sector_of_induction
#print axioms Endpoint.History.Frame.marked_covariance
#print axioms Endpoint.ScoreSlots.full_variation
#print axioms Endpoint.History.Frame.marked_reorderable
#print axioms Endpoint.Link.original_missing_test
#print axioms Endpoint.Routing.likelihood_le
#print axioms Endpoint.Support.broad_probability
#print axioms Endpoint.TerminalEdges.ofConditionalPaths
#print axioms Endpoint.Explore.pattern_sum
#print Endpoint.TripleEnergy
#print Endpoint.Palette.DeletionEnergy
#check Endpoint.endpoint_of_energy_and_local
#print axioms Endpoint.endpoint_of_energy_and_local
#print axioms Endpoint.Palette.Leaf.constant
#print axioms Endpoint.Palette.full_leaf
#print axioms Endpoint.Multi.moveEquiv
#print axioms Endpoint.Multi.inversions_ofSimple
#print axioms Endpoint.Release.doubleton_inverse
#print axioms Endpoint.Link.island_missing_test
#print axioms Endpoint.Geometry.Partition.low_auxiliary
#print axioms Endpoint.Support.broad_pin
#print axioms Endpoint.Explore.tail65
#print axioms Endpoint.History.Frame.reverse_possible
#print axioms Endpoint.Palette.step_of_energy
#print axioms Endpoint.Palette.Isolated.constant
#print axioms Endpoint.Palette.card_project_fiber_cases
#print axioms Endpoint.Forest.bracket_of_energy
#print axioms Endpoint.Multi.active_iff
#print axioms Endpoint.Multi.contractEquiv
#print axioms Endpoint.Multi.joined_spare_le_two
#print axioms Endpoint.Identify.signs
#print axioms Endpoint.Identify.pin_both
#print axioms Endpoint.History.Frame.ord_sum
#print axioms Endpoint.History.Frame.joint_mean
#print axioms Endpoint.History.Frame.observation
#print axioms Endpoint.Order.Channel.covariance
#print axioms Endpoint.JointReport.Draw.H_cost_tree
#print axioms Endpoint.Geometry.nested_islands
#print axioms Endpoint.Release.Dense.doubleton_choices
#print axioms Endpoint.Release.all_extras_hit
#print axioms Endpoint.Link.weighted_missing
#print axioms Endpoint.Routing.EdgeLifts.destinations
#print Endpoint.TripleDeletion
#print Endpoint.Palette.SectorStep
#check Endpoint.endpoint_of_deletion_and_local
#print axioms Endpoint.endpoint_of_deletion_and_local
#print axioms Endpoint.TripleDeletion.canonical
#print axioms Endpoint.Palette.curvature_of_sectors
#print axioms Endpoint.Palette.sectorBound_of_step
#print axioms Endpoint.Palette.singletonFrame
#print axioms Endpoint.Palette.exists_depletion
#print axioms Endpoint.Palette.dense_generic_depleted
#print axioms Endpoint.Palette.spare_limit
#print axioms Endpoint.Palette.disjoint_mass
#print axioms Endpoint.Palette.orthogonal
#print axioms Endpoint.Palette.triple_bound
#print axioms Endpoint.Pinning.sum_tripleSpare
#print axioms Endpoint.paletteSum
#print axioms Endpoint.Order.ordinary_projection
#print axioms Endpoint.Order.observed_projection
#print axioms Endpoint.JointReport.Draw.reconstruction
#print axioms Endpoint.JointReport.categorical_disjoint
#print axioms Endpoint.JointReport.parentEight
#print axioms Endpoint.JointReport.Draw.parent_cost
#print axioms Endpoint.Masks.Parent.exceptional_bound
#print Endpoint.CanonicalCurvature
#check Endpoint.endpoint_of_curvature_and_local
#print axioms Endpoint.endpoint_of_curvature_and_local
#print axioms Endpoint.Pinning.orientationCubes
#print Endpoint.guarantee
#print Endpoint.OrdinaryWalshCurvature
#print Endpoint.LocalEstimates
#check Endpoint.endpoint_of_local_estimates
#check Endpoint.endpoint_of_tree_and_reveal
#check Endpoint.above_twice_degree
#print axioms Endpoint.endpoint_of_local_estimates
#print axioms Endpoint.endpoint_of_tree_and_reveal
#print axioms Endpoint.statement_of_estimates
#print axioms Endpoint.above_twice_degree
#print axioms Endpoint.largePalette
#print axioms Endpoint.dobrushin
#print axioms Endpoint.Forest.curvature_of_bracket
#print axioms Endpoint.Forest.two_bit
#print axioms Endpoint.Pinning.treeBound_of_walshCurvature
#print axioms Endpoint.Pinning.pairBound_of_treeBound
#print axioms Endpoint.Pinning.hereditarySI_of_pairBound
#print axioms Endpoint.Pinning.gap_of_hereditarySI
#print axioms Endpoint.Reports.normalization
#print axioms Endpoint.ReportLaw.chance_sum
#print axioms Endpoint.ReportLaw.uniform_child
#print axioms Endpoint.ReportLaw.survivor_spare
#print axioms Endpoint.ReportLaw.fixed_weight_mass
#print axioms Endpoint.Erasure.State.history_mass
#print axioms Endpoint.Erasure.Raw.insert
#print axioms Endpoint.Insertion.Forest.order_averaging
#print axioms Endpoint.Masks.reconstruction
#print axioms Endpoint.Masks.Parent.report_loss
#print axioms Endpoint.OneStepData.step
#print axioms Endpoint.Recurrence.reveal
#print axioms Endpoint.Routing.comparison64
#print axioms Endpoint.TerminalData.terminal
#print axioms Endpoint.Thinning.full_representation
#print axioms Endpoint.Thinning.restricted_bounds
#print axioms Endpoint.Walsh.walshCurvature_of_cubes
