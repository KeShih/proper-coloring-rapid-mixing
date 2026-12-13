import Potts

/-! Axioms of the main declarations in the release. -/

-- M1
#print axioms Potts.toggle
#print axioms Potts.fc
#print axioms Potts.averaged_curvature
#print axioms Potts.averaged_gap
#print axioms Potts.dirichlet_kernel
#print axioms Potts.poincare_of_gap
#print axioms Potts.efron_stein
#print axioms Potts.edge_projection
#print axioms Potts.weight_eq_potts
-- M0
#print axioms Potts.Jerrum.jerrum_polynomial_mixing
#print axioms Potts.Jerrum.jerrum_gap
#print axioms Potts.Jerrum.potts_metropolis_mixing
#print axioms Potts.Jerrum.hb_gap_critical
#print axioms Potts.Jerrum.potts_metropolis_critical
-- M2
#print axioms Potts.list_potts_mixing
#print axioms Potts.critical_potts_mixing
-- M3a
#print axioms Potts.Rotor.rotorTest_iff_nonempty
#print axioms Potts.Rotor.rotor_lemma
#print axioms Potts.Rotor.rotor_proliferation
#print axioms Potts.Rotor.zstar_spec
#print axioms Potts.Rotor.zpart_deleteEdges_le_sharp
#print axioms Potts.Backfill.degree_list_count
-- M4 (conditional on PortEstimate) and M4s
#print axioms Potts.Hardness.maxCut_gap_reduction
#print axioms Potts.Hardness.maxCut_gap_reduction_of_claim
#print axioms Potts.Hardness.gapMaxCut_to_pottsThreshold
#print axioms Potts.Hardness.Samp.gapMaxCut_to_sampler
#print axioms Potts.Hardness.Samp.gapMaxCut_to_sampler_strong
#print axioms Potts.Hardness.ReductionData.graph_colorable_three
-- WSK
#print axioms Potts.WSK.wsk_mixing
#print axioms Potts.WSK.wsk_gap
