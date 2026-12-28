import Proofs.RRAbsorb
import Proofs.RRKeep
import Proofs.RRMix

/-! The restriction criterion: local hypotheses under every pinning give entropy
tensorization and mixing with constants independent of the size of the system. -/
set_option autoImplicit false
noncomputable section
namespace Forest.RR

theorem criterion : Criterion := by
  intro T K b L hT hK hb hb1 hL
  have hA : 0 ≤ eiCost T K := by unfold eiCost; positivity
  obtain ⟨C, hC, hten⟩ := tensor_uniform T K b L hb hb1 hL hA
  obtain ⟨C', hC', hmix⟩ := mix K C hK hC
  refine ⟨C', hC', ?_⟩
  intro n q W J h
  exact hmix n q W h.nn h.pos h.dom
    (hten n q W J h fun I p hp hp1 f hf => keep h hT hK I hf hp hp1)

end Forest.RR
