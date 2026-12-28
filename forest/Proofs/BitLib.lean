import Proofs.BitReduce
import Proofs.BitDecode

/-!
Entry point of the bit-complexity library.

* `Code α` is a type with a binary encoding `enc`. Instances: `Word` (raw bits), `Bool`,
  `Unit`, `ℕ` (`Bit.nat`), `ℤ`, `ℚ` (`Bit.rat`), `α × β` (first component framed), `List α`
  (`Bit.seq`), `Option α`, `Fin n`, subtypes, and `RawFormula`, `RawGraph`.
* `PT f` : one fixed program maps `enc a` to `enc (f a)` in polynomial time. Prove it with
  `fun_prop`, or with `PT.iterate`, `PT.foldl` and their `_growth`, `_inv` variants for loops.
* `Calc orc sz u v` : the same for families indexed by any type, with an oracle and a size
  measure per index. Use `PT.calc` to apply a `PT` function, and `Calc.loop`,
  `Calc.iterate`, `Calc.iterate_pt`, `Calc.ask`, `Calc.unary` for the rest.
* `PB sz g` : polynomial bounds. The tactic `pb` handles sums, products and powers.
* Exits: `PT.program`, `PT.program_coins`, `PT.oracle_program`, `PT.toFP`, and the targets
  `exactCount_of_pt`, `zeroTest_of_pt`, `fptas_of_pt`, `randomizedCount_of_pt`, `sampler_of_pt`,
  `fieldTime_of_calc`, `polyLogApprox_of_calc`, `hard_det_of_pt`, `hard_rand_of_pt`.
-/
