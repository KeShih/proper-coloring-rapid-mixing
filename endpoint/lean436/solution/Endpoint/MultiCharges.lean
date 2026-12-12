import Endpoint.MultiChargesSum
import Endpoint.MultiChargesPin

/-! # Spare transfer for the three degree-two reductions

The exact identities are `TwoNeighbors.charge_eq`, `TwoNeighbors.charge_adj_eq`
and `ParallelNeighbor.charge_eq`. In the nonadjacent case, the coefficient of
the merged endpoint is the size of the list union minus one. The uniform
bound `TwoNeighbors.charge_upper` replaces this coefficient by two.
-/
