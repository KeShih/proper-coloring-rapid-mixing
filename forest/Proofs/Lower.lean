import Targets.Mixing
import Proofs.LowerTime
import Proofs.LowerBlock
import Proofs.LowerProposal

/-! Section 15, pp. 45–46. A lower bound on every graph, for Jerrum's chain and for every
allowed block law, including the exceptional parameter pairs.

The proof compares two starts of the same chain. Hence it uses neither a variance
bound for the stationary law nor positive semidefiniteness of the transition matrix. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Forest.Solutions

open Finset Forest.Low in
/-- The uniform choice of one site is a legal block law. -/
theorem single_eq_block {n q : ℕ} (hn : 1 ≤ n) (G : Graph n) (W : Weight n q) :
    ∃ b : BlockLaw n, legalBlocks G b ∧ single W univ = blockStep W b := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  let b : BlockLaw n := fun s => ∑ i : Fin n, if s = {i} then (1:ℝ)/n else 0
  have hb : ∀ φ : Finset (Fin n) → ℝ, ∑ s, b s * φ s = (∑ i : Fin n, φ {i}) / n := by
    intro φ
    simp only [b, sum_mul, ite_mul, zero_mul]
    rw [sum_comm, sum_div]
    refine sum_congr rfl fun i _ => ?_
    refine (sum_eq_single ({i} : Finset (Fin n)) (fun s _ hs => if_neg hs)
      (fun h => absurd (mem_univ _) h)).trans ?_
    rw [if_pos rfl]; ring
  refine ⟨b, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact fun s => sum_nonneg fun i _ => by split_ifs <;> positivity
  · have := hb fun _ => 1
    simp only [mul_one, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    rw [this, div_self hn0.ne']
  · intro s hs
    obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero hs.ne'
    exact Or.inl ⟨i, by by_contra hc; exact hi (if_neg hc)⟩
  · intro i
    have := hb fun s => if i ∈ s then 1 else 0
    simp only [mul_ite, mul_one, mul_zero, mem_singleton, sum_ite_eq, mem_univ, if_true] at this
    rw [this]
    exact div_le_div_of_nonneg_right (by norm_num) hn0.le
  · funext x y
    simp only [single, blockStep, card_univ, Fintype.card_fin]
    exact (hb fun s => redraw W s x y).symm

theorem lower : Forest.GraphwiseLower := by
  unfold Forest.GraphwiseLower
  intro ε hε
  obtain ⟨c₁, n₁, hc₁, h₁⟩ := Low.lower_model 2 (by norm_num)
  obtain ⟨c₂, n₂, hc₂, h₂⟩ := Low.lower_model (8/ε) (by positivity)
  refine ⟨min c₁ c₂, max n₁ n₂, lt_min hc₁ hc₂, ?_⟩
  intro n q hn hn1 G δ hδ hδ1
  have hlog : 0 ≤ nlog n δ := by
    have h3 : (1:ℝ) ≤ n := by exact_mod_cast hn1
    refine mul_nonneg (by linarith) (Real.log_nonneg ?_)
    rw [one_le_div hδ]; linarith
  have weaken : ∀ {W : Weight n q} {K : Transition n q} {c : ℝ}, min c₁ c₂ ≤ c →
      needsTime W K δ (c * nlog n δ) → needsTime W K δ (min c₁ c₂ * nlog n δ) :=
    fun hc h t ht => (mul_le_mul_of_nonneg_right hc hlog).trans (h t ht)
  refine ⟨fun hq => ?_, fun β hs => ?_⟩
  · exact weaken (min_le_left _ _) (h₁ n q ((le_max_left _ _).trans hn) (by omega) _ _
      (Low.proposal_model G hn1 hq.1) δ hδ hδ1)
  · have key : ∀ b : BlockLaw n, legalBlocks G b →
        needsTime (pottsWeight G q β) (blockStep (pottsWeight G q β) b) δ
          (min c₁ c₂ * nlog n δ) := fun b hb =>
      weaken (min_le_right _ _) (h₂ n q ((le_max_right _ _).trans hn) hs.1 _ _
        (Low.block_model hε G hs hb) δ hδ hδ1)
    refine ⟨?_, key⟩
    obtain ⟨b, hb, he⟩ := single_eq_block hn1 G (pottsWeight G q β)
    rw [he]
    exact key b hb

end Forest.Solutions
