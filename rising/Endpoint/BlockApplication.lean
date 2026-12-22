import Endpoint.DoubleReduction
import Endpoint.External.BlockTerminal

/-! # Block comparison under the two-neighbor energy hypothesis -/

namespace Endpoint

open ColoringFiveQuarters Finset External
open scoped Classical

universe u

variable {W : Type u} [Fintype W] [DecidableEq W] {G : SimpleGraph W}
  [DecidableRel G.Adj] {q : ℕ}

theorem DoubleEnergy.terminal_block (h : DoubleEnergy.{u}) (P : BlockPartition G q)
    (hdeg : ∀ v, G.degree v + 2 ≤ q) (f : (W → ℕ) → ℝ) :
    ∑ x : ↥(Ω G (unifList q)), (1 / ((Ω G (unifList q)).card : ℝ)) *
        Routing.departure (fun y : ↥(Ω G (unifList q)) => f y) (blockMean P f) x ≤
      blockC.{u} * (q : ℝ) ^ 80 * finInner (Ω G (unifList q)) f (Lop G (unifList q) f) :=
  External.terminal_block P hdeg (h.tree G (unifList q) (by simpa [unifList])) f

theorem DoubleEnergy.nested_blocks (h : DoubleEnergy.{u})
    (hdeg : ∀ v, G.degree v + 2 ≤ q) (hq : 0 < q)
    {t a b : ℝ} (ht : 0 < t) (hta : t ≤ a / 100)
    (hab : a ≤ b) (hb : b < 1 / 10) (ha : a ≤ 1 / 2000) :
    ∃ I : Finset W, ∃ hP : Geometry.Partition G q t a I,
      Geometry.Partition G q t b I ∧
      (∀ v, ∃ c, v ∈ (ofPartition t a I hP ha).part c) ∧
      ∀ f : (W → ℕ) → ℝ,
        ∑ x : ↥(Ω G (unifList q)), (1 / ((Ω G (unifList q)).card : ℝ)) *
            Routing.departure (fun y : ↥(Ω G (unifList q)) => f y)
              (blockMean (ofPartition t a I hP ha) f) x ≤
          blockC.{u} * (q : ℝ) ^ 80 * finInner (Ω G (unifList q)) f (Lop G (unifList q) f) :=
  External.nested_blocks hdeg hq (h.tree G (unifList q) (by simpa [unifList])) ht hta hab hb ha

end Endpoint
