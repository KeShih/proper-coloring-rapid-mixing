import Targets.Mixing
import Rising

/-! The degree and chain conventions in Theorem J. The representation
equivalence used by transfer is proved in Proofs.Transport. -/
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace Forest.Archive

theorem allowed_iff (ε : ℝ) (d q : ℕ) (β : ℝ) :
    Forest.allowed ε d q β ↔ Thermal.Allowed ε d q β := by
  constructor
  · rintro ⟨⟨h₁,h₂,h₃,h₄⟩,h₅⟩
    exact ⟨h₁,h₂,h₃,h₄,h₅⟩
  · rintro ⟨h₁,h₂,h₃,h₄,h₅⟩
    exact ⟨⟨h₁,h₂,h₃,h₄⟩,h₅⟩

variable {n : ℕ} (G : Graph n) [DecidableRel G.Adj]

theorem nbr_eq (i : Fin n) : nbr G i = G.neighborFinset i := by
  ext j
  simp [nbr]

theorem degree_eq : degMax G = G.maxDegree := by
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    rw [nbr_eq]
    exact G.degree_le_maxDegree i
  · apply G.maxDegree_le_of_forall_degree_le
    intro i
    rw [SimpleGraph.degree, ← nbr_eq]
    exact Finset.le_sup (f := fun j => (nbr G j).card) (Finset.mem_univ i)

/-- One can discharge this by reindexing the support along Fin.val,
checking zero-weight columns and transporting finite matrix powers. -/
def MatchingTV (q : ℕ) (β η : ℝ) : Prop :=
  ∀ (δ : ℝ) (t : ℕ),
    near (pottsWeight G q β) (pairStep G q β η) δ t ↔ Rising.Low.near G q β η δ t

theorem transfer [Nonempty (Fin n)] {q : ℕ} {β η r δ : ℝ}
    (htv : MatchingTV G q β η) (hf : Rising.Low.Fast G q β η r)
    (hr : 0 < r) (hd : 0 < δ) (hd1 : δ ≤ 1/2) :
    mixesBy (pottsWeight G q β) (pairStep G q β η) δ ((r+2) * nlog n δ) := by
  obtain ⟨t,h,hb⟩ := Rising.Low.least_time hf hr hd hd1
  refine ⟨t, ⟨(htv δ t).mpr h.1, ?_⟩, ?_⟩
  · intro s hs
    exact h.2 ((htv δ s).mp hs)
  · simpa only [nlog, Fintype.card_fin, mul_assoc] using hb

end Forest.Archive
