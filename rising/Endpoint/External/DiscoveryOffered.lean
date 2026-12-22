import Endpoint.External.DiscoveryHit
import Endpoint.External.DiscoveryTested
import Endpoint.External.DiscoveryReplay

/-! # The possible children of a stage and the stage allowances (Step 1 of `explore:tail`)

In the relaxed sum of Step 1 the children of a stage of `β` with support `z`
range over all core blocks other than `β` with any support meeting the test
set of the stage (`offered`; previously discovered blocks are allowed). By
`hit_block` their prices sum to at most `Σ_{v ∈ test set} r_v / q`
(`offered_sum`), which is at most the allowance of the stage:
`Σ_{u ∈ users} L_u` for a direct stage (`test_direct`), `R λ_∂/ξ ≤ 1` for a
large-incidence stage (`test_large`) and `R |V_{iℓ}|/q ≤ s_{iℓ}` for a bin
(`test_bin`, using `Q ≥ R`).
-/

open Finset

namespace Endpoint.External.Discovery

open Endpoint.External.Fine Endpoint.Explore

variable {W : Type*} [Fintype W] [DecidableEq W]

namespace Explorer

variable {G : SimpleGraph W} [DecidableRel G.Adj] {q : ℕ} (E : Explorer G q) (K : Constants)

/-- The possible children of stage `σ` of `β` with support `z`: core blocks other
than `β` with a support hitting the test set (the relaxation of Step 1). -/
noncomputable def offered (β : Fin E.F.N ⊕ W) (z : Finset W × Finset W) (σ : Stage) :
    Finset (Node E.F.N W) :=
  (E.coreBlocks ×ˢ (univ : Finset (Finset W × Finset W))).filter fun nd =>
    nd.1 ≠ β ∧ (rows nd.2 ∩ E.testSet β (rows z) σ).Nonempty

variable {E K}

/-- Every test set lies in the core. -/
private theorem testSet_in_core (β : Fin E.F.N ⊕ W) (us : Finset W) (σ : Stage) :
    E.testSet β us σ ⊆ E.core := by
  cases σ with
  | direct => exact filter_subset _ _
  | large =>
    cases β with
    | inl i => exact filter_subset _ _
    | inr _ => exact empty_subset _
  | bin ℓ =>
    cases β with
    | inl i => exact filter_subset _ _
    | inr _ => exact empty_subset _

/-- A nonzero price forces the rows of the support into the block. -/
private theorem rows_sub_of_price_ne (β : Fin E.F.N ⊕ W) (z : Finset W × Finset W)
    (h : E.price K β z ≠ 0) : rows z ⊆ E.bset β := by
  have hw : E.wtD K β z ≠ 0 := by
    intro h0
    apply h
    simp only [price, h0, zero_mul]
  cases β with
  | inl i =>
    simp only [wtD, wtB] at hw
    split_ifs at hw with hc
    · intro v hv
      simp only [rows, mem_union] at hv
      rcases hv with hv | hv
      · exact hc.1 hv
      · exact hc.2.1 hv
    · exact absurd rfl hw
  | inr s =>
    have hw' : E.wtB K (Sum.inr s) z ≠ 0 := by
      intro h0
      apply hw
      simp only [wtD, h0, mul_zero]
    simp only [wtB] at hw'
    split_ifs at hw' with hc
    · rcases hc with rfl | rfl <;> simp [rows, bset]
    · exact absurd rfl hw'

/-- A sum over a set covered by a family of sets is at most the sum of the family sums. -/
private theorem sum_le_sum_cover {α ι : Type*} [DecidableEq α] (T : Finset α) (I : Finset ι)
    (S : ι → Finset α) (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) (hT : ∀ a ∈ T, ∃ i ∈ I, a ∈ S i) :
    ∑ a ∈ T, f a ≤ ∑ i ∈ I, ∑ a ∈ S i, f a := by
  calc ∑ a ∈ T, f a ≤ ∑ a ∈ T, ∑ i ∈ I, if a ∈ S i then f a else 0 := by
        refine sum_le_sum fun a ha => ?_
        obtain ⟨i, hi, hai⟩ := hT a ha
        have h1 : (if a ∈ S i then f a else 0) = f a := if_pos hai
        exact h1.ge.trans (single_le_sum (f := fun j => if a ∈ S j then f a else 0)
          (fun j _ => by split_ifs <;> simp [hf]) hi)
    _ = ∑ i ∈ I, ∑ a ∈ T, if a ∈ S i then f a else 0 := sum_comm
    _ ≤ ∑ i ∈ I, ∑ a ∈ S i, f a := by
        refine sum_le_sum fun i _ => ?_
        rw [← sum_filter]
        exact sum_le_sum_of_subset_of_nonneg (fun a ha => (mem_filter.mp ha).2)
          (fun a _ _ => hf a)

/-- The prices of the possible children are bounded by the test positions. -/
theorem offered_sum (hK : Choice E K) {β : Fin E.F.N ⊕ W} (hβ : β ∈ E.coreBlocks)
    (z : Finset W × Finset W) (σ : Stage) :
    ∑ nd ∈ E.offered β z σ, E.price K nd.1 nd.2 ≤
      ∑ v ∈ E.testSet β (rows z) σ, E.rr K v / q := by
  set T := E.testSet β (rows z) σ with hT
  have hpn : ∀ nd : Node E.F.N W, 0 ≤ E.price K nd.1 nd.2 := fun nd =>
    (E.price_nonneg hK nd.1 nd.2).1
  calc ∑ nd ∈ E.offered β z σ, E.price K nd.1 nd.2
      ≤ ∑ nd ∈ E.offered β z σ, ∑ v ∈ T,
          if v ∈ rows nd.2 ∧ nd.1 = E.blk v then E.price K nd.1 nd.2 else 0 := by
        refine sum_le_sum fun nd hnd => ?_
        have hnn : 0 ≤ ∑ v ∈ T,
            (if v ∈ rows nd.2 ∧ nd.1 = E.blk v then E.price K nd.1 nd.2 else 0) :=
          sum_nonneg fun v _ => by split_ifs <;> simp [hpn nd]
        by_cases hp : E.price K nd.1 nd.2 = 0
        · exact hp.le.trans hnn
        simp only [offered, mem_filter, mem_product] at hnd
        obtain ⟨⟨hcore, -⟩, -, hne⟩ := hnd
        obtain ⟨v, hv⟩ := hne
        rw [mem_inter] at hv
        have hvb : v ∈ E.bset nd.1 := E.rows_sub_of_price_ne nd.1 nd.2 hp hv.1
        have hbl : E.blk v = nd.1 := E.blk_eq hcore hvb
        have h1 : (if v ∈ rows nd.2 ∧ nd.1 = E.blk v then E.price K nd.1 nd.2 else 0) =
            E.price K nd.1 nd.2 := if_pos ⟨hv.1, hbl.symm⟩
        exact h1.ge.trans (single_le_sum (f := fun v =>
            if v ∈ rows nd.2 ∧ nd.1 = E.blk v then E.price K nd.1 nd.2 else 0)
          (fun w _ => by split_ifs <;> simp [hpn nd]) hv.2)
    _ = ∑ v ∈ T, ∑ nd ∈ E.offered β z σ,
          if v ∈ rows nd.2 ∧ nd.1 = E.blk v then E.price K nd.1 nd.2 else 0 := sum_comm
    _ ≤ ∑ v ∈ T, ∑ z' ∈ univ.filter (fun z' : Finset W × Finset W => v ∈ rows z'),
          E.price K (E.blk v) z' := by
        refine sum_le_sum fun v _ => ?_
        rw [← sum_filter]
        have hsub : (E.offered β z σ).filter (fun nd => v ∈ rows nd.2 ∧ nd.1 = E.blk v) ⊆
            ({E.blk v} : Finset (Fin E.F.N ⊕ W)) ×ˢ
              univ.filter (fun z' : Finset W × Finset W => v ∈ rows z') := by
          intro nd hnd
          rw [mem_filter] at hnd
          rw [mem_product, mem_singleton, mem_filter]
          exact ⟨hnd.2.2, mem_univ _, hnd.2.1⟩
        refine (sum_le_sum_of_subset_of_nonneg hsub fun nd _ _ => hpn nd).trans (le_of_eq ?_)
        rw [sum_product, sum_singleton]
    _ ≤ ∑ v ∈ T, E.rr K v / q := by
        refine sum_le_sum fun v hv => ?_
        have hc := E.blk_mem (E.testSet_in_core β (rows z) σ hv)
        exact E.hit_block hK hc.1 hc.2

/-- Direct stage: `Σ_{v tested} r_v/q ≤ Σ_{u ∈ users} L_u`. -/
theorem test_direct (hK : Choice E K) {β : Fin E.F.N ⊕ W} (hβ : β ∈ E.coreBlocks)
    {us : Finset W} (hus : us ⊆ E.bset β) :
    ∑ v ∈ E.testSet β us Stage.direct, E.rr K v / q ≤ ∑ u ∈ us, E.Lc K u := by
  have hf : ∀ v, 0 ≤ E.rr K v / q := fun v =>
    div_nonneg (E.rr_mem hK v).1 (Nat.cast_nonneg _)
  refine sum_le_sum_cover _ us (fun u => (G.neighborFinset u ∩ E.core) \ E.bset (E.blk u))
    (fun v => E.rr K v / q) hf ?_
  intro v hv
  simp only [testSet, mem_filter] at hv
  obtain ⟨hvc, hvb, u, hu, hadj⟩ := hv
  refine ⟨u, hu, ?_⟩
  rw [E.blk_eq hβ (hus hu)]
  exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hadj, hvc⟩, hvb⟩

/-- Large-incidence stage: `Σ r_v/q ≤ R λ_∂ / ξ ≤ 1`. -/
theorem test_large (hK : Choice E K) (i : Fin E.F.N) :
    ∑ v ∈ E.largeSet i, E.rr K v / q ≤ 1 := by
  rcases Nat.eq_zero_or_pos q with hq | hq
  · subst hq
    simp
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hξ := E.ξpos
  have hR : 0 ≤ K.R E.F.η / q := div_nonneg (by linarith [hK.R_ge_one]) hq'.le
  have h1 : ∑ v ∈ E.largeSet i, E.rr K v / q ≤ ∑ _v ∈ E.largeSet i, K.R E.F.η / q :=
    sum_le_sum fun v _ => by gcongr; exact (E.rr_mem hK v).2
  rw [sum_const, nsmul_eq_mul] at h1
  calc ∑ v ∈ E.largeSet i, E.rr K v / q ≤ ((E.largeSet i).card : ℝ) * (K.R E.F.η / q) := h1
    _ ≤ E.lam * q / E.ξ * (K.R E.F.η / q) := mul_le_mul_of_nonneg_right (E.large_card i) hR
    _ = E.lam * K.R E.F.η / E.ξ := by field_simp
    _ ≤ 1 := hK.lamξ

/-- Bin: `Σ r_v/q ≤ R |V_{iℓ}|/q ≤ Q |V_{iℓ}|/q ≤ s_{iℓ}`. -/
theorem test_bin (hK : Choice E K) (i : Fin E.F.N) (ℓ : ℕ) :
    ∑ v ∈ E.binSet i ℓ, E.rr K v / q ≤ E.need (Sum.inl i) (Stage.bin ℓ) := by
  have hQ : (1 : ℝ) ≤ E.Q := E.Qge
  have hRQ : K.R E.F.η ≤ E.Q := hK.Q
  have h1 : ∑ v ∈ E.binSet i ℓ, E.rr K v / q ≤ ∑ _v ∈ E.binSet i ℓ, E.Q / q :=
    sum_le_sum fun v _ => by gcongr; exact (E.rr_mem hK v).2.trans hRQ
  rw [sum_const, nsmul_eq_mul] at h1
  have hneed : E.need (Sum.inl i) (Stage.bin ℓ) = max 1 (E.thresh i ℓ) := rfl
  have h2 : ((E.binSet i ℓ).card : ℝ) * (E.Q / q) ≤
      E.Q * ((E.binSet i ℓ).card / (q : ℝ) + ℓ + 1) := by
    have h3 : ((E.binSet i ℓ).card : ℝ) * (E.Q / q) = E.Q * ((E.binSet i ℓ).card / (q : ℝ)) := by
      ring
    rw [h3]
    have : (0 : ℝ) ≤ (ℓ : ℝ) + 1 := by positivity
    nlinarith
  have h4 : E.Q * ((E.binSet i ℓ).card / (q : ℝ) + ℓ + 1) ≤ (E.thresh i ℓ : ℝ) :=
    Nat.le_ceil _
  have h5 : (E.thresh i ℓ : ℝ) ≤ (E.need (Sum.inl i) (Stage.bin ℓ) : ℝ) := by
    rw [hneed]
    exact_mod_cast le_max_right _ _
  linarith

end Explorer

end Endpoint.External.Discovery
