import Proofs.EstTight
import Proofs.EstSplit

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Forest.Est
open Forest Forest.Estimator

/-!
# Est: the failed components separate (§11, first half of `eq:separate`)

Setting `β_e = 1` on the edges outside `F` that are incident to a tight vertex
makes every modified edge internal to a part: each failed component, and the
colourable remainder, is a union of connected components of the modified edge
set.  Consequently the modified partition function factors as the product of the
partition functions of the parts.
-/

/-! ## Dropping the unit edges -/

/-- **Unit edges can be dropped.**  If every edge of `onSet E V` outside `E'`
carries the weight `1`, the partition function does not see them. -/
theorem pfOn_sub {n : ℕ} (Lst : Fin n → Finset ℕ) {E E' : Finset (Fin n × Fin n)}
    (w : Fin n × Fin n → ℕ → ℕ → ℚ) (V : Finset (Fin n)) (hsub : E' ⊆ E)
    (hone : ∀ e ∈ onSet E V, e ∉ E' → ∀ a b, w e a b = 1) :
    pfOn Lst E w V = pfOn Lst E' w V := by
  have hsub' : onSet E' V ⊆ onSet E V := by
    intro e he
    obtain ⟨heE, h1, h2⟩ := (pf_mem_onSet E' V e).mp he
    exact (pf_mem_onSet E V e).mpr ⟨hsub heE, h1, h2⟩
  unfold pfOn
  refine Finset.sum_congr rfl ?_
  intro x _
  refine (Finset.prod_subset hsub' ?_).symm
  intro e he hnotmem
  obtain ⟨-, h1, h2⟩ := (pf_mem_onSet E V e).mp he
  refine hone e he ?_ _ _
  intro heE'
  exact hnotmem ((pf_mem_onSet E' V e).mpr ⟨heE', h1, h2⟩)

/-! ## Tightness in the target's spelling -/

/-- A helper that is agnostic in the decidability instance carried by the
`Finset.filter` of `Setup.tight`. -/
theorem sep_tight_card (s : Estimator.Setup) (v : Fin s.g.n)
    (inst : DecidablePred (adjacent s.hardEdges v))
    (h : (s.g.L v).card = hardDeg s v) :
    (s.g.L v).card = (@Finset.filter _ (adjacent s.hardEdges v) inst Finset.univ).card := by
  rw [h, hardDeg_eq]
  congr 1
  ext j
  simp only [mem_hardNbr, Finset.mem_filter, Finset.mem_univ, true_and]

/-- **Every vertex of a failed component is tight**, in the spelling used by
`Setup.target`. -/
theorem tight_of_mem_failed (s : Estimator.Setup) (hvalid : s.g.valid) (hη0 : 0 < s.η)
    (hη1 : s.η < 1) {C : Finset (Fin s.g.n)} (hC : C ∈ s.failed) {v : Fin s.g.n} (hv : v ∈ C) :
    s.tight v :=
  sep_tight_card s v _ (tight_of_failed s hvalid hη0 hη1 hC hv)

/-! ## Distinct components are disjoint -/

/-- **Distinct hard components are disjoint.** -/
theorem components_disjoint (s : Estimator.Setup) {C D : Finset (Fin s.g.n)}
    (hC : C ∈ components Finset.univ s.hardEdges) (hD : D ∈ components Finset.univ s.hardEdges)
    (hne : C ≠ D) : Disjoint C D := by
  rw [Finset.disjoint_left]
  intro v hvC hvD
  obtain ⟨i, rfl⟩ := exists_cls_of_mem_components s hC
  obtain ⟨j, rfl⟩ := exists_cls_of_mem_components s hD
  exact hne ((cls_eq_of_reach s (mem_cls.mp hvC)).trans
    (cls_eq_of_reach s (mem_cls.mp hvD)).symm)

/-! ## No modified edge crosses a part -/

/-- **No modified edge crosses a failed component.** -/
theorem target_not_cross (s : Estimator.Setup) (hvalid : s.g.valid) (hη0 : 0 < s.η) (hη1 : s.η < 1)
    {e : Fin s.g.n × Fin s.g.n} (he : e ∈ s.g.activeEdges) (hne : s.target e.1 e.2 ≠ 1)
    {C : Finset (Fin s.g.n)} (hC : C ∈ s.failed) : (e.1 ∈ C ↔ e.2 ∈ C) := by
  by_cases hadj : adjacent s.hardEdges e.1 e.2
  · obtain ⟨hCcomp, -⟩ := Finset.mem_filter.mp hC
    constructor
    · intro h1
      exact hardNbr_subset_component s hCcomp h1 (mem_hardNbr.mpr hadj)
    · intro h2
      exact hardNbr_subset_component s hCcomp h2 (mem_hardNbr.mpr (hard_adj_symm s hadj))
  · have hnt : ¬ (s.tight e.1 ∨ s.tight e.2) := by
      intro ht
      refine hne ?_
      unfold Estimator.Setup.target
      rw [if_pos (And.intro hadj ht)]
    constructor
    · intro h1
      exact absurd (Or.inl (tight_of_mem_failed s hvalid hη0 hη1 hC h1)) hnt
    · intro h2
      exact absurd (Or.inr (tight_of_mem_failed s hvalid hη0 hη1 hC h2)) hnt

/-- Membership in the colourable remainder: belonging to no failed component. -/
theorem sep_mem_remainder (s : Estimator.Setup) (v : Fin s.g.n) :
    v ∈ s.remainder ↔ ∀ C ∈ s.failed, v ∉ C := by
  constructor
  · intro hv C hC hvC
    exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_biUnion.mpr ⟨C, hC, hvC⟩)
  · intro h
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, ?_⟩
    intro hmem
    obtain ⟨C, hC, hvC⟩ := Finset.mem_biUnion.mp hmem
    exact h C hC hvC

/-- **No modified edge crosses the colourable remainder.** -/
theorem target_not_cross_remainder (s : Estimator.Setup) (hvalid : s.g.valid) (hη0 : 0 < s.η)
    (hη1 : s.η < 1) {e : Fin s.g.n × Fin s.g.n} (he : e ∈ s.g.activeEdges)
    (hne : s.target e.1 e.2 ≠ 1) : (e.1 ∈ s.remainder ↔ e.2 ∈ s.remainder) := by
  rw [sep_mem_remainder, sep_mem_remainder]
  constructor
  · intro h C hC h2
    exact h C hC ((target_not_cross s hvalid hη0 hη1 he hne hC).mpr h2)
  · intro h C hC h1
    exact h C hC ((target_not_cross s hvalid hη0 hη1 he hne hC).mp h1)

/-! ## The parts -/

/-- The parts of the separation: the colourable remainder together with the
failed components. -/
def parts (s : Estimator.Setup) : Finset (Finset (Fin s.g.n)) :=
  insert s.remainder s.failed

theorem parts_def (s : Estimator.Setup) : parts s = insert s.remainder s.failed := rfl

theorem mem_parts {s : Estimator.Setup} {S : Finset (Fin s.g.n)} :
    S ∈ parts s ↔ S = s.remainder ∨ S ∈ s.failed := by
  rw [parts_def, Finset.mem_insert]

/-- The remainder is not itself a failed component: it meets no failed component,
while every hard component contains a vertex. -/
theorem remainder_notMem_failed (s : Estimator.Setup) : s.remainder ∉ s.failed := by
  intro hmem
  obtain ⟨hcomp, -⟩ := Finset.mem_filter.mp hmem
  obtain ⟨i, hi⟩ := exists_cls_of_mem_components s hcomp
  have hiR : i ∈ s.remainder := by rw [hi]; exact mem_cls_self s i
  exact (sep_mem_remainder s i).mp hiR s.remainder hmem hiR

theorem parts_biUnion (s : Estimator.Setup) : (parts s).biUnion id = Finset.univ := by
  refine Finset.eq_univ_of_forall ?_
  intro v
  by_cases h : ∃ C ∈ s.failed, v ∈ C
  · obtain ⟨C, hC, hvC⟩ := h
    exact Finset.mem_biUnion.mpr ⟨C, mem_parts.mpr (Or.inr hC), hvC⟩
  · refine Finset.mem_biUnion.mpr ⟨s.remainder, mem_parts.mpr (Or.inl rfl), ?_⟩
    refine (sep_mem_remainder s v).mpr ?_
    intro C hC hvC
    exact h ⟨C, hC, hvC⟩

/-- The remainder is disjoint from each failed component. -/
theorem sep_remainder_disjoint (s : Estimator.Setup) {C : Finset (Fin s.g.n)}
    (hC : C ∈ s.failed) : Disjoint s.remainder C := by
  rw [Finset.disjoint_left]
  intro v hv hvC
  exact (sep_mem_remainder s v).mp hv C hC hvC

theorem parts_pairwiseDisjoint (s : Estimator.Setup) :
    (↑(parts s) : Set (Finset (Fin s.g.n))).PairwiseDisjoint id := by
  intro A hA B hB hAB
  have hA' := mem_parts.mp (Finset.mem_coe.mp hA)
  have hB' := mem_parts.mp (Finset.mem_coe.mp hB)
  show Disjoint A B
  rcases hA' with rfl | hA'
  · rcases hB' with rfl | hB'
    · exact absurd rfl hAB
    · exact sep_remainder_disjoint s hB'
  · rcases hB' with rfl | hB'
    · exact (sep_remainder_disjoint s hA').symm
    · exact components_disjoint s (Finset.mem_filter.mp hA').1 (Finset.mem_filter.mp hB').1 hAB

/-! ## The decomposition -/

/-- The modified edge weight of §11: on a modified edge the usual soft factor,
and `1` everywhere else. -/
def sep_w (s : Estimator.Setup) : Fin s.g.n × Fin s.g.n → ℕ → ℕ → ℚ :=
  fun e a b => if a = b then s.target e.1 e.2 else 1

/-- The active edges whose target weight is not `1`. -/
def sep_modEdges (s : Estimator.Setup) : EdgeSet s.g.n :=
  s.g.activeEdges.filter fun e => s.target e.1 e.2 ≠ 1

theorem sep_mem_modEdges {s : Estimator.Setup} {e : Fin s.g.n × Fin s.g.n} :
    e ∈ sep_modEdges s ↔ e ∈ s.g.activeEdges ∧ s.target e.1 e.2 ≠ 1 := by
  simp only [sep_modEdges, Finset.mem_filter]

/-- Restricting to the modified edges changes nothing. -/
theorem sep_pfOn_mod (s : Estimator.Setup) (V : Finset (Fin s.g.n)) :
    pfOn s.g.L s.g.activeEdges (sep_w s) V = pfOn s.g.L (sep_modEdges s) (sep_w s) V := by
  refine pfOn_sub s.g.L (sep_w s) V ?_ ?_
  · intro e he
    exact (sep_mem_modEdges.mp he).1
  · intro e he hnotmem a b
    have heE : e ∈ s.g.activeEdges := ((pf_mem_onSet _ _ e).mp he).1
    have h1 : s.target e.1 e.2 = 1 := by
      by_contra hcon
      exact hnotmem (sep_mem_modEdges.mpr ⟨heE, hcon⟩)
    unfold sep_w
    by_cases hab : a = b
    · rw [if_pos hab, h1]
    · rw [if_neg hab]

/-- Every modified edge is internal to each part. -/
theorem sep_cross (s : Estimator.Setup) (hvalid : s.g.valid) (hη0 : 0 < s.η) (hη1 : s.η < 1)
    {S : Finset (Fin s.g.n)} (hS : S ∈ parts s) {e : Fin s.g.n × Fin s.g.n}
    (he : e ∈ sep_modEdges s) : (e.1 ∈ S ↔ e.2 ∈ S) := by
  obtain ⟨heE, hne⟩ := sep_mem_modEdges.mp he
  rcases mem_parts.mp hS with rfl | hS'
  · exact target_not_cross_remainder s hvalid hη0 hη1 heE hne
  · exact target_not_cross s hvalid hη0 hη1 heE hne hS'

/-- **The product formula over the parts.** -/
theorem pfOn_parts' (s : Estimator.Setup) (hvalid : s.g.valid) (hη0 : 0 < s.η) (hη1 : s.η < 1) :
    pfOn s.g.L s.g.activeEdges (sep_w s) Finset.univ
      = ∏ S ∈ parts s, pfOn s.g.L s.g.activeEdges (sep_w s) S := by
  have hcross : ∀ S ∈ parts s, ∀ e ∈ onSet (sep_modEdges s) ((parts s).biUnion id),
      (e.1 ∈ S ↔ e.2 ∈ S) := by
    intro S hS e he
    exact sep_cross s hvalid hη0 hη1 hS ((pf_mem_onSet _ _ e).mp he).1
  calc pfOn s.g.L s.g.activeEdges (sep_w s) Finset.univ
      = pfOn s.g.L (sep_modEdges s) (sep_w s) Finset.univ := sep_pfOn_mod s Finset.univ
    _ = pfOn s.g.L (sep_modEdges s) (sep_w s) ((parts s).biUnion id) := by
        rw [parts_biUnion s]
    _ = ∏ S ∈ parts s, pfOn s.g.L (sep_modEdges s) (sep_w s) S :=
        pfOn_biUnion s.g.L (sep_modEdges s) (sep_w s) (parts s)
          (parts_pairwiseDisjoint s) hcross
    _ = ∏ S ∈ parts s, pfOn s.g.L s.g.activeEdges (sep_w s) S :=
        Finset.prod_congr rfl fun S _ => (sep_pfOn_mod s S).symm

/-- **The separation of the modified partition function** (§11, the first half of
`eq:separate`): the colourable remainder and the failed components separate. -/
theorem pfOn_parts (s : Estimator.Setup) (hvalid : s.g.valid) (hη0 : 0 < s.η) (hη1 : s.η < 1) :
    pfOn s.g.L s.g.activeEdges (fun e a b => if a = b then s.target e.1 e.2 else 1) Finset.univ
      = pfOn s.g.L s.g.activeEdges (fun e a b => if a = b then s.target e.1 e.2 else 1) s.remainder
        * ∏ C ∈ s.failed,
            pfOn s.g.L s.g.activeEdges (fun e a b => if a = b then s.target e.1 e.2 else 1) C := by
  have hw : (fun (e : Fin s.g.n × Fin s.g.n) (a b : ℕ) =>
      if a = b then s.target e.1 e.2 else 1) = sep_w s := rfl
  rw [hw, pfOn_parts' s hvalid hη0 hη1, parts_def]
  exact Finset.prod_insert (remainder_notMem_failed s)

end Forest.Est
