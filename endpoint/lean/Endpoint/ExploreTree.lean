import Endpoint.ExploreTreePlanTail
import Endpoint.ExploreTreeTranscript

/-! # Ordered discovery and the simultaneous tail estimate

`Endpoint.Explore.Plan.simultaneous` gives the joint conclusion for
all admissible choices of the marked vertex, exceptions and distinct
color pair. `Plan.Prescriptions` isolates the input of the prescribing
sweep. `Plan.Valid` collects geometric conditions and local inequalities.
`BlockLayout.LocalPrices.of_satellites` reduces the block inequality
to the island moments and singleton prices.

The proof sums all possible replies to each pending test. A failed
test has exactly one empty response. A successful bin receives an
exponential discount through its trigger. This argument works for
every schedule that consults only the transcript so far. The concrete
ordered process uses `Search.queueSchedule`.
-/
