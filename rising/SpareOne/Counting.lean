import SpareOne.Mixing
import SpareOne.KernelProposal
import SpareOne.ConnReach
import SpareOne.Bias
import SpareOne.EdgeProduct
import SpareOne.Concentration

/-! # Approximate counting by independent finite runs

Each draw is the endpoint of the specified lazy tree chain. The sample space
is a finite product of prefix coloring spaces. No independence or sampling
oracle is assumed in the accuracy theorem.
-/

open Finset ColoringFiveQuarters
open scoped Classical
noncomputable section

namespace SpareOne.EdgeOrder

variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] (O : EdgeOrder G)

def spaces (L : V → Finset ℕ) (i : Fin G.edgeFinset.card) :=
  Ω (O.F i.val) L

def run (L : V → Finset ℕ) (q t : ℕ) (σ : V → ℕ)
    (i : Fin G.edgeFinset.card) : (V → ℕ) → ℝ :=
  markovPow (O.spaces L i) (kernel (O.F i.val) L q) t σ

def hit (i : Fin G.edgeFinset.card) (x : V → ℕ) : ℝ :=
  if x (O.x i.val) ≠ x (O.y i.val) then 1 else 0

def estimate (L : V → Finset ℕ) {N : ℕ}
    (ω : Fin G.edgeFinset.card × Fin N → V → ℕ) : ℝ :=
  (∏ v, ((L v).card : ℝ)) * ∏ i, empirical O.hit ω i

variable {L : V → Finset ℕ} {q t N : ℕ} {σ : V → ℕ} {ε : ℝ}

theorem start (hσ : σ ∈ Ω G L) (i : Fin G.edgeFinset.card) :
    σ ∈ O.spaces L i := by
  have h := (mem_Ω_iff _ _ _).mp hσ
  exact (mem_Ω_iff _ _ _).mpr ⟨h.1, fun u v e => h.2 u v (O.le i.val e)⟩

variable [Nonempty V]

theorem law (hs : ∀ i, L i ⊆ range q) (hq : 0 < q)
    (hσ : σ ∈ Ω G L) (t N : ℕ) :
    (∀ ω ∈ trials (O.spaces L) N, 0 ≤ weight (O.run L q t σ) ω) ∧
      (∑ ω ∈ trials (O.spaces L) N, weight (O.run L q t σ) ω) = 1 := by
  have h (i : Fin G.edgeFinset.card) := pow_row
    (kernel_isRevPSD (O.F i.val) L q hs hq) (O.start hσ i) t
  exact ⟨fun _ hω => weight_nonneg (fun i => (h i).1) hω,
    weight_sum _ _ _ (fun i => (h i).2)⟩

theorem bias (hL : ∀ i, G.degree i + 1 ≤ (L i).card)
    (hs : ∀ i, L i ⊆ range q) (hq : 0 < q)
    (hσ : σ ∈ Ω G L) {η : ℝ} (hη : 0 < η)
    (ht : 2 * (Fintype.card V : ℝ) * q *
       ((Fintype.card V : ℝ) * Real.log q + Real.log (1 / η)) ≤ t)
    (i : Fin G.edgeFinset.card) :
    |(∑ x ∈ O.spaces L i, O.run L q t σ i x * O.hit i x) - O.p L i| ≤ η := by
  exact (event_bias_sharp (kernel_isRevPSD (O.F i.val) L q hs hq) (O.start hσ i) t
    (fun x => x (O.x i.val) ≠ x (O.y i.val))).trans
    (sampler_mixing (O.F i.val) L q (O.spare hL i.val) hs hq hη (O.start hσ i) ht)


/-- One batch of independent walks gives a relative approximation with
probability at least three quarters. The case of zero edges is exact. -/
theorem count_success (hL : ∀ i, G.degree i + 1 ≤ (L i).card)
    (hs : ∀ i, L i ⊆ range q) (hq : 0 < q) (hσ : σ ∈ Ω G L)
    (hm : 0 < G.edgeFinset.card) (he : 0 < ε) (he' : ε < 1)
    (ht : 2 * (Fintype.card V : ℝ) * q * ((Fintype.card V : ℝ) * Real.log q +
       Real.log (1 / (ε / (32 * G.edgeFinset.card)))) ≤ t)
    (hN : 4096 * (G.edgeFinset.card : ℝ)^3 / ε^2 ≤ N) :
    3/4 ≤ ∑ ω ∈ trials (O.spaces L) N,
      if |O.estimate L ω - (Ω G L).card| ≤ ε * (Ω G L).card then
        weight (O.run L q t σ) ω else 0 := by
  have h (i : Fin G.edgeFinset.card) := pow_row
    (kernel_isRevPSD (O.F i.val) L q hs hq) (O.start hσ i) t
  apply concentration_of (O.spaces L) (O.run L q t σ) O.hit hm he hN
    (fun i => (h i).1) (fun i => (h i).2)
  · intro i x _
    unfold hit
    split <;> simp
  · intro ω _ hω
    apply O.accuracy hL he he' (empirical O.hit ω)
    intro i
    have hη : 0 < ε / (32 * (G.edgeFinset.card : ℝ)) := by positivity
    have hb := O.bias hL hs hq hσ hη ht i
    exact (abs_sub_le _ _ _).trans ((add_le_add (hω i) hb).trans (by
      have hm' : 0 < (G.edgeFinset.card : ℝ) := by positivity
      field_simp
      linarith))

end SpareOne.EdgeOrder
