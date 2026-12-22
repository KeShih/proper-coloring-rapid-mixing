import Announcement
import Endpoint.External.BlockScales
import SpareOne
import SpareOne.Mixing
import NoSpare.Cost
import Thermal.Uniform
import Thermal.Exceptions
import Potts.Counting.FinalRelabel
import Potts.Mixing.HeatBath
import Comparisons
import FieldMixing
import OverlapTilt
import GroupLift
import MatrixContraction
import MatrixLoss
import MatrixTerminal
import FactorWalk
import FieldReduction
import RowProjection
import ReportComparison
import BoundaryTilt
import FactorRadius
import GroupObstruction
import LinearFraction
import BalancedPath
import BalancedCompare
import FormalLoop
import ClassTrace
import ClassBounds
import BinaryEncoding
import IndependentScore
import ThreeState
import TreeClasses
import PenaltyTrace
import PenaltyPrune
import RankCut
import RankSeries
import RankMarked
import SplitLevel
import WeightedClass
import BinaryGram
import WalkTrace
import RatioTuning
import BundleTransfer
import BundleRates
import Discounted
import CoreEntropy
import Window
import LogWindow
import PositiveSpread
import Claims

/-! The axiom audit for the combined manuscript. -/

-- Main statements and the supporting comparison
#print axioms Endpoint.External.island_gap
#print axioms Endpoint.External.exists_block_move
#print axioms Endpoint.External.nested_blocks_scales
#print axioms Endpoint.polynomial_mixing
#print axioms Endpoint.theoremA
#print axioms Potts.Jerrum.jerrum_polynomial_mixing
#print axioms Optimal.polynomial_mixing
#print axioms Optimal.polynomial_mixing_time
#print axioms Optimal.optimal_mixing_time
#print axioms Optimal.uniform_tensorization
#print axioms NoSpare.Ordinary.ordinary_target
#print axioms NoSpare.Tape.fair_bits
#print axioms NoSpare.Cost.graph_tickets_le
#print axioms SpareOne.sampler_gap
#print axioms SpareOne.sampler_mixing
#print axioms SpareOne.delta_plus_one_fpras
#print axioms Potts.Final.list_potts_fpras_names
#print axioms Potts.list_potts_mixing
#print axioms Thermal.theoremG
#print axioms Thermal.Exceptions.corollary_1_1

-- Entropy, exchanges, low temperature and external fields
#print axioms Rising.relative_entropy
#print axioms Rising.serial_chains
#print axioms Rising.Serial.tree_mixing
#print axioms Rising.Nearby.mixing
#print axioms Rising.Parallel.colorwise
#print axioms Rising.Parallel.colorwise_full
#print axioms Rising.Parallel.mixing
#print axioms Rising.Parallel.wsk_logarithmic
#print axioms Rising.Low.upper
#print axioms Rising.Low.uniform
#print axioms Rising.Low.slack
#print axioms Rising.Low.lower
#print axioms Rising.Low.theoremJ
#print axioms Rising.Matching.lower
#print axioms Rising.Matching.wsk_lower
#print axioms Rising.Matching.clock
#print axioms Rising.Parallel.one_round
#print axioms Rising.Soft.unequal_temperatures
#print axioms Rising.Soft.default_pair
#print axioms Rising.Soft.proposal_mixing
#print axioms Rising.Soft.proposal_law
#print axioms Rising.Soft.two_slack_proposals
#print axioms Rising.Soft.support_ne
#print axioms Rising.Soft.entropy_with_exchanges
#print axioms Rising.Soft.pinned_one_site
#print axioms Rising.Soft.pair_reversible
#print axioms Rising.Soft.proposal_reversible
#print axioms Rising.Soft.expected_edge
#print axioms Rising.Sharp.sharp_variance
#print axioms Rising.Sharp.cost_of_size_limit
#print axioms Rising.Sharp.serial_lower
#print axioms Rising.Sharp.capped_lower
#print axioms Rising.Sharp.Cap.limited
#print axioms Rising.Sharp.Linked.factors
#print axioms Rising.Sharp.sharp_mixing
#print axioms Rising.Comparison.colorings
#print axioms Rising.Comparison.list_heat_bath
#print axioms Rising.Comparison.potts
#print axioms Rising.Comparison.weighted_parameters
#print axioms Rising.Fields.partition_eq
#print axioms Rising.Fields.linear_size
#print axioms Rising.Fields.exceptional_product
#print axioms Rising.Fields.polynomial_exceptions
#print axioms Rising.Fields.field_fpras
#print axioms Rising.Fields.Warm.field_variance
#print axioms Rising.Fields.Warm.field_mixing
#print axioms Rising.Fields.Warm.fieldD_bound

-- Overlapping observations and forbidden groups
#print axioms Rising.Shift.Hereditary.perturb
#print axioms Rising.Shift.perturb_visible
#print axioms Rising.Groups.extension_count
#print axioms Rising.Groups.extension_cancel
#print axioms Rising.Groups.activity_sum
#print axioms Rising.Groups.visible_weight
#print axioms Rising.Groups.endpoint_obstruction
#print axioms Rising.Groups.pinned_obstruction

-- Factors and walks
#print axioms Rising.MatrixHeat.affine_log
#print axioms Rising.MatrixHeat.diameter_warm
#print axioms Rising.MatrixHeat.cross_ratio_contract
#print axioms Rising.MatrixHeat.report_fiber
#print axioms Rising.MatrixHeat.hazard_difference
#print axioms Rising.MatrixHeat.hazard_scale
#print axioms Rising.MatrixHeat.report_loss
#print axioms Rising.MatrixHeat.Heights.forest
#print axioms Rising.MatrixHeat.Heights.report_cost
#print axioms Rising.MatrixHeat.Heights.walk_envelope
#print axioms Rising.MatrixHeat.Heights.report_envelope
#print axioms Rising.Factors.Data.Valid.forest
#print axioms Rising.Factors.Data.Valid.future
#print axioms Rising.Factors.Data.Valid.plan
#print axioms Rising.Factors.Data.Valid.lambda_bounds
#print axioms Rising.Factors.Data.Valid.charge_bound
#print axioms Rising.Factors.Data.Valid.one_step
#print axioms Rising.Factors.Data.Valid.walk_envelope
#print axioms Rising.Factors.Data.Valid.start_envelope
#print axioms Rising.Resolvent.heights
#print axioms Rising.Factors.Data.Geometry.walk_bound

-- Fixed fields
#print axioms Rising.Amplifier.tree_amplifies
#print axioms Rising.Amplifier.subdivision
#print axioms Rising.Amplifier.transfer_pos
#print axioms Rising.Amplifier.transfer_symm
#print axioms Rising.Amplifier.transfer_limit
#print axioms Rising.Amplifier.attainable
#print axioms Rising.Amplifier.suppression
#print axioms Rising.Amplifier.two_fields

-- Projections and report kernels
#print axioms Rising.Rows.power_bound
#print axioms Rising.Rows.Law.projection
#print axioms Rising.Flow.derivative
#print axioms Rising.Flow.polynomial_bound
#print axioms Rising.Flow.Channel.stochastic
#print axioms Rising.Flow.reversible
#print axioms Rising.Flow.Channel.psd
#print axioms Rising.Flow.Channel.energy_eq
#print axioms Rising.Flow.Channel.comparison
#print axioms Rising.Rows.Law.variation
#print axioms Rising.Rows.Law.change_osc

-- Deterministic ratio intervals
#print axioms Rising.Intervals.telescope
#print axioms Rising.Intervals.joint
#print axioms Rising.Intervals.log_deriv
#print axioms Rising.Intervals.contraction

-- Balanced interactions, complex moments and formal series
#print axioms Rising.Balanced.Edge.contract
#print axioms Rising.Balanced.Path.bound
#print axioms Rising.Polymer.delete_set
#print axioms Rising.Polymer.Gas.Rules.ratios
#print axioms Rising.Polymer.Gas.Bounds.zero_free
#print axioms Rising.PositiveProbe.marked_moment
#print axioms Rising.PositiveProbe.moments
#print axioms Rising.PositiveProbe.short_count
#print axioms Rising.PositiveProbe.positive_edge
#print axioms Rising.PositiveProbe.positive_series
#print axioms Rising.PositiveProbe.dominated
#print axioms Rising.PositiveProbe.marked
#print axioms Rising.FormalLoop.normalized
#print axioms Rising.FormalLoop.centered
#print axioms Rising.FormalLoop.first_order
#print axioms Rising.FormalLoop.cancellation

-- Class transitions, independence encodings and weighted triples
#print axioms Rising.Classes.by_class
#print axioms Rising.Classes.Channel.contract
#print axioms Rising.Classes.Channel.path_contract
#print axioms Rising.Classes.Channel.cycle
#print axioms Rising.Polymer.Gas.grouped_sum
#print axioms Rising.Binary.parity
#print axioms Rising.Binary.mate
#print axioms Rising.Binary.sync
#print axioms Rising.Binary.choices
#print axioms Rising.Binary.clauses
#print axioms Rising.SingleColor.independent
#print axioms Rising.SingleColor.penalized
#print axioms Rising.Three.cycle_balance
#print axioms Rising.Three.roots
#print axioms Rising.Three.power_trace
#print axioms Rising.Three.cycles

-- Weighted tree functions and fractional penalties
#print axioms Rising.TreeClasses.Family.product
#print axioms Rising.TreeClasses.Family.indicator
#print axioms Rising.TreeClasses.Family.stable
#print axioms Rising.Penalty.Edge.bounds
#print axioms Rising.Penalty.Edge.closed
#print axioms Rising.Penalty.Edge.contract
#print axioms Rising.Penalty.Edge.row_change
#print axioms Rising.Penalty.Edge.path_contract
#print axioms Rising.Penalty.Edge.cycle
#print axioms Rising.Prefix.extension
#print axioms Rising.Prefix.count
#print axioms Rising.Prefix.discarded

-- Rank estimates, interpolation, deletion and marked products
#print axioms Rising.RankCut.bessel
#print axioms Rising.RankCut.energy
#print axioms Rising.RankCut.dimension
#print axioms Rising.RankCut.projection
#print axioms Rising.RankSeries.absolute
#print axioms Rising.RankSeries.close
#print axioms Rising.RankSeries.endpoint
#print axioms Rising.RankPrice.cuts
#print axioms Rising.RankPrice.term
#print axioms Rising.RankPrice.dilute
#print axioms Rising.RankPrice.after_sum
#print axioms Rising.Polymer.Gas.rank_sum
#print axioms Rising.Polymer.Gas.RankEstimates.zero_free
#print axioms Rising.Marked.dominated
#print axioms Rising.Marked.marked
#print axioms Rising.RankPrice.final_constant

-- Splitting a weight level
#print axioms Rising.Slopes.leaf_difference
#print axioms Rising.Slopes.leaf_distinguishes
#print axioms Rising.Slopes.avoid
#print axioms Rising.Slopes.amplify

-- Rows, products and returns with a general weighted table
#print axioms Rising.WeightedClass.Edge.lower
#print axioms Rising.WeightedClass.Edge.upper
#print axioms Rising.WeightedClass.Edge.stochastic
#print axioms Rising.WeightedClass.Edge.common
#print axioms Rising.WeightedClass.Edge.contract
#print axioms Rising.WeightedClass.Edge.pair
#print axioms Rising.WeightedClass.Edge.along
#print axioms Rising.WeightedClass.Edge.trace

-- Rank two and antiferromagnetic Ising interactions
#print axioms Rising.BinaryGram.from_minor
#print axioms Rising.BinaryGram.spread_injective
#print axioms Rising.BinaryGram.overlap
#print axioms Rising.BinaryGram.gram_det
#print axioms Rising.BinaryGram.effective
#print axioms Rising.BinaryGram.parallel
#print axioms Rising.BinaryGram.pressure
#print axioms Rising.BinaryGram.wrapped_leaf

-- Paths, closed walks and fixed targets
#print axioms Rising.WalkTrace.Chain.walks
#print axioms Rising.WalkTrace.Chain.closed
#print axioms Rising.WalkTrace.Chain.concat
#print axioms Rising.WalkTrace.Chain.minorization
#print axioms Rising.WalkTrace.Chain.damp
#print axioms Rising.WalkTrace.Chain.decay
#print axioms Rising.WalkTrace.Chain.trace_floor

-- Approximating a prescribed log ratio
#print axioms Rising.Tuning.grid
#print axioms Rising.Tuning.shift
#print axioms Rising.Tuning.tune
#print axioms Rising.Tuning.dense

-- One distinguished color and an unresolved class
#print axioms Rising.Bundle.orthogonal
#print axioms Rising.Bundle.Table.product
#print axioms Rising.Bundle.Table.interaction
#print axioms Rising.Bundle.Table.residual
#print axioms Rising.Bundle.Table.determinant
#print axioms Rising.Bundle.Table.negative
#print axioms Rising.Bundle.split_eigenvalues
#print axioms Rising.Bundle.residual_smaller
#print axioms Rising.Bundle.threshold

-- Parallel paths and accumulated errors
#print axioms Rising.Bundle.rounding
#print axioms Rising.Bundle.count_bound
#print axioms Rising.Bundle.interaction_limit
#print axioms Rising.Bundle.negligible
#print axioms Rising.Bundle.radius
#print axioms Rising.Bundle.odd_choice

-- Walks with site and factor discounts
#print axioms Rising.Discount.keep
#print axioms Rising.Discount.Report.top
#print axioms Rising.Discount.Report.coarse
#print axioms Rising.Discount.Report.sharp
#print axioms Rising.Discount.Report.balance
#print axioms Rising.Discount.Report.stop
#print axioms Rising.Discount.Report.other
#print axioms Rising.Discount.siblings
#print axioms Rising.Discount.continue_bound

-- Entropy and the total loss along a simple path
#print axioms Rising.Discount.local_cost
#print axioms Rising.Discount.cost_nn
#print axioms Rising.Discount.budget
#print axioms Rising.Discount.log_product
#print axioms Rising.Discount.path_budget
#print axioms Rising.Discount.uniform
#print axioms Rising.Discount.return_to_strengths

-- Subdivision and the two-color error
#print axioms Rising.Window.equality_chain
#print axioms Rising.Window.flip
#print axioms Rising.Window.even_chain
#print axioms Rising.Window.radius
#print axioms Rising.Window.excess
#print axioms Rising.Window.delete_edges
#print axioms Rising.Window.log_error

-- The logarithmic windows for positive factors and hard constraints
#print axioms Rising.LogWindow.core
#print axioms Rising.LogWindow.total
#print axioms Rising.LogWindow.heat_bound
#print axioms Rising.LogWindow.price
#print axioms Rising.LogWindow.product
#print axioms Rising.LogWindow.return_law
#print axioms Rising.LogWindow.retries
#print axioms Rising.LogWindow.packed

-- Propagation through a prescribed Potts edge
#print axioms Rising.BinaryGram.potts_ge
#print axioms Rising.BinaryGram.potts_injective
#print axioms Rising.BinaryGram.potts_gram

-- The seven explicit statements of the original announcement
#print axioms PaperClaims.A
#print axioms PaperClaims.B
#print axioms CountClaims.C
#print axioms TreeClaims.D
#print axioms PaperClaims.E
#print axioms CountClaims.F_count
#print axioms PottsClaims.F_mix
