import Endpoint.LeafEnergyGraph
import Endpoint.LeafEnergyCharge
import Endpoint.LeafEnergySpectrum

/-! # Cancellation of the leaf correction over a reduction fiber -/

open Finset ColoringFiveQuarters Endpoint.Pinning Endpoint.Forest

namespace Endpoint.Palette.LeafEnergy

variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset ℕ}
  {s : Finset V} {σ : V → ℕ} {T : Finset ℕ} {e : V → Option ℕ} {v : V} {c : ℕ}

local notation "P" => {x // x ∈ sector G L s σ T e}
local notation "Y" => {y // y ∈ child G L s σ T e v c}
local notation "W" => B (G.deleteIncidenceSet v) L (s.erase v) (Function.update σ v c)

/-- Every surviving neighbor charged by a nonzero child row uses a color
of its pair. The two extensions contribute opposite signs. -/
theorem cancel (hv : e v = none) (hvs : v ∈ s) (hc : c ∈ L v)
    (hT : T.card = 3)
    (hcase : sectorNeighbors G s e v = ∅ ∨ (T ⊆ residual G L s σ v ∧ Leaf.Thin G s e v))
    (w : V → ℝ) (y : Y) (k : Walsh.Mode W) (hp : pair k ⊆ T)
    (hy : Walsh.rows W k y.val ≠ 0) :
    ∑ x ∈ fiber (reduce hc : P → Y) y,
      correction G s e v (pair k) (chooseMin w (Walsh.trees W k)) x.val.val = 0 := by
  have hd := active_at hy (choose_spec w (Walsh.trees_nonempty W k)).1
  unfold correction
  rw [sum_comm]
  refine sum_eq_zero fun i hi => ?_
  obtain ⟨hi,hvi⟩ := mem_filter.mp hi
  have hcolor : y.val.val i ∈ pair k := by simpa [pair] using (hd.2.2.1 i hi).1
  have hfree := Isolated.free_of_active (x := y.val) (mem_sector.mp y.property) hp hd i hi
  rw [Function.update_of_ne hvi.ne.symm] at hfree
  have hn : i ∈ sectorNeighbors G s e v :=
    mem_filter.mpr ⟨(mem_erase.mp (hd.1 hi)).2,hvi,hfree⟩
  obtain ⟨hl, ha⟩ := hcase.resolve_left (ne_empty_of_mem hn)
  exact sum_reduce_zero hv hvs hc hT hl ha hn hp (pair_card k) y hcolor

end Endpoint.Palette.LeafEnergy
