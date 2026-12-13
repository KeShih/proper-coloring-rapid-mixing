import NoSpare.Ordinary
import NoSpare.Tape
import NoSpare.Cost

/-! # Approximate counting of list and ordinary colorings with zero spare

Entry points:
* `NoSpare.blank_poincare`: Poincaré inequality for the private-blank model
  with lists `|A v| ≥ deg v` at every activity `0 < a ≤ 1`.
* `NoSpare.Chain.gap`, `NoSpare.Chain.event_bound`: spectral gap and event
  bound of the sampleable blank chain.
* `NoSpare.Estimate.median_success`: estimation of the weighted partition
  function for arbitrary lists with `|A v| ≥ deg v`.
* `NoSpare.Estimate.list_count`: counting list colorings under bounded
  blank proliferation.
* `NoSpare.Brooks.ord_proliferation`: bounded proliferation of ordinary
  colorings from the Brooks repair.
* `NoSpare.Ordinary.ordinary_target`: every `q ≥ Δ`.
* `NoSpare.Tape.tape_count`, `NoSpare.Tape.fair_bits`,
  `NoSpare.Cost.graph_tickets_le`: implementation and polynomial cost.
-/
