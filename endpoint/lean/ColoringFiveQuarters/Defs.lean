import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Subgraph
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Core Definitions for Rapid Mixing of Glauber Dynamics Above (5/4)Δ

This file establishes the finite-probability, graph-coloring, hard-core, and Markov-chain
definitions shared across all modules formalizing Theorem A.

Every finite-state expectation and operator on proper list colorings is formulated directly
on functions `(V → C) → ℝ` averaged over the `Finset` `Ω G L` of proper colorings, avoiding
dependent-type coercion overhead during single- and two-site recolorings.
-/

open scoped BigOperators
open Finset

namespace ColoringFiveQuarters

section FiniteExpectation

variable {α : Type*}

/-- Uniform expectation of `f` over a finite set `S`. -/
noncomputable def finE (S : Finset α) (f : α → ℝ) : ℝ :=
  (∑ x ∈ S, f x) / (S.card : ℝ)

/-- Uniform inner product on `L²(Unif(S))`. -/
noncomputable def finInner (S : Finset α) (f g : α → ℝ) : ℝ :=
  finE S (fun x => f x * g x)

/-- Squared `L²(Unif(S))` norm. -/
noncomputable def finNormSq (S : Finset α) (f : α → ℝ) : ℝ :=
  finInner S f f

/-- Variance under `Unif(S)`. -/
noncomputable def finVar (S : Finset α) (f : α → ℝ) : ℝ :=
  finNormSq S (fun x => f x - finE S f)

lemma finE_const (S : Finset α) (hS : S.Nonempty) (c : ℝ) :
    finE S (fun _ => c) = c := by
  unfold finE
  have hpos : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hS).ne'
  simp [hpos]

lemma finE_add (S : Finset α) (f g : α → ℝ) :
    finE S (fun x => f x + g x) = finE S f + finE S g := by
  unfold finE
  rw [Finset.sum_add_distrib, add_div]

lemma finE_sub (S : Finset α) (f g : α → ℝ) :
    finE S (fun x => f x - g x) = finE S f - finE S g := by
  unfold finE
  rw [Finset.sum_sub_distrib, sub_div]

lemma finE_smul (S : Finset α) (c : ℝ) (f : α → ℝ) :
    finE S (fun x => c * f x) = c * finE S f := by
  unfold finE
  rw [← Finset.mul_sum, mul_div_assoc]

lemma finE_nonneg (S : Finset α) {f : α → ℝ} (hf : ∀ x ∈ S, 0 ≤ f x) :
    0 ≤ finE S f := by
  unfold finE
  exact div_nonneg (Finset.sum_nonneg hf) (Nat.cast_nonneg _)

lemma finE_mono (S : Finset α) {f g : α → ℝ} (hfg : ∀ x ∈ S, f x ≤ g x) :
    finE S f ≤ finE S g := by
  unfold finE
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum hfg) (Nat.cast_nonneg _)

lemma finInner_comm (S : Finset α) (f g : α → ℝ) :
    finInner S f g = finInner S g f := by
  unfold finInner finE
  congr 1
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

lemma finNormSq_nonneg (S : Finset α) (f : α → ℝ) :
    0 ≤ finNormSq S f :=
  finE_nonneg S fun _ _ => mul_self_nonneg _

lemma finVar_nonneg (S : Finset α) (f : α → ℝ) :
    0 ≤ finVar S f :=
  finNormSq_nonneg S _

lemma finVar_eq_sub_sq (S : Finset α) (hS : S.Nonempty) (f : α → ℝ) :
    finVar S f = finNormSq S f - (finE S f) ^ 2 := by
  unfold finVar finNormSq finInner
  have h1 : (fun x => (f x - finE S f) * (f x - finE S f)) =
      (fun x => f x * f x - 2 * finE S f * f x + (finE S f) ^ 2) := by
    ext x; ring
  rw [h1, finE_add, finE_sub, finE_smul, finE_const S hS]
  ring

lemma finInner_sq_le (S : Finset α) (f g : α → ℝ) :
    (finInner S f g) ^ 2 ≤ finNormSq S f * finNormSq S g := by
  unfold finNormSq finInner finE
  by_cases hcard : S.card = 0
  · simp [hcard]
  · rw [div_pow, div_mul_div_comm, ← sq]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    simpa [sq] using Finset.sum_mul_sq_le_sq_mul_sq S f g

lemma finE_sq_le (S : Finset α) (hS : S.Nonempty) (f : α → ℝ) :
    (finE S f) ^ 2 ≤ finNormSq S f := by
  have h := finInner_sq_le S f (fun _ => 1)
  have h1 : finInner S f (fun _ => 1) = finE S f := by
    unfold finInner; simp
  have h2 : finNormSq S (fun _ => 1) = 1 := by
    unfold finNormSq finInner
    simpa using finE_const S hS 1
  rw [h1, h2, mul_one] at h
  exact h

end FiniteExpectation

section GraphColoring

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]

/-- A proper `L`-coloring of a simple graph `G`. -/
def IsProper (G : SimpleGraph V) (L : V → Finset C) (σ : V → C) : Prop :=
  (∀ v, σ v ∈ L v) ∧ (∀ u v, G.Adj u v → σ u ≠ σ v)

instance instDecidableIsProper (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : V → Finset C) (σ : V → C) : Decidable (IsProper G L σ) := by
  unfold IsProper; infer_instance

/-- The finite set of all proper `L`-colorings of `G`. -/
def Ω (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset C) : Finset (V → C) :=
  (Fintype.piFinset L).filter (fun σ => ∀ u v, G.Adj u v → σ u ≠ σ v)

lemma mem_Ω_iff (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset C) (σ : V → C) :
    σ ∈ Ω G L ↔ IsProper G L σ := by
  simp [Ω, IsProper, Fintype.mem_piFinset]

/-- The set of colors available at vertex `v` in coloring `σ`. -/
def avail (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset C)
    (σ : V → C) (v : V) : Finset C :=
  (L v).filter (fun c => ∀ u, G.Adj v u → σ u ≠ c)

/-- Number of available colors at `v` in `σ`. -/
def availCard (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset C)
    (σ : V → C) (v : V) : ℕ :=
  (avail G L σ v).card

/-- Reciprocal availability `p_v(σ) = 1 / a_v(σ)`. -/
noncomputable def pInv (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset C)
    (σ : V → C) (v : V) : ℝ :=
  1 / (availCard G L σ v : ℝ)

/-- Single-site recoloring `σ^{v ← c}`. -/
def recolor (σ : V → C) (v : V) (c : C) : V → C :=
  Function.update σ v c

lemma self_mem_avail {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset C}
    {σ : V → C} (hσ : σ ∈ Ω G L) (v : V) :
    σ v ∈ avail G L σ v := by
  rw [mem_Ω_iff] at hσ
  rw [avail, Finset.mem_filter]
  exact ⟨hσ.1 v, fun u huv => (hσ.2 v u huv).symm⟩

lemma availCard_pos {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset C}
    {σ : V → C} (hσ : σ ∈ Ω G L) (v : V) :
    0 < availCard G L σ v :=
  Finset.card_pos.mpr ⟨σ v, self_mem_avail hσ v⟩

lemma recolor_mem_Ω {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset C}
    {σ : V → C} {v : V} {c : C} (hσ : σ ∈ Ω G L) (hc : c ∈ avail G L σ v) :
    recolor σ v c ∈ Ω G L := by
  rw [mem_Ω_iff] at hσ ⊢
  rw [avail, Finset.mem_filter] at hc
  refine ⟨fun w => ?_, fun u w huw => ?_⟩
  · by_cases h : w = v
    · subst h; simpa [recolor] using hc.1
    · simpa [recolor, h] using hσ.1 w
  · by_cases hu : u = v
    · subst hu
      have hw : w ≠ u := (G.ne_of_adj huw).symm
      simpa [recolor, hw] using (hc.2 w huw).symm
    · by_cases hw : w = v
      · subst hw
        simpa [recolor, hu] using hc.2 u huw.symm
      · simpa [recolor, hu, hw] using hσ.2 u w huw

lemma avail_recolor_same {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset C}
    (σ : V → C) (v : V) (c : C) :
    avail G L (recolor σ v c) v = avail G L σ v := by
  ext b
  simp only [avail, Finset.mem_filter, and_congr_right_iff]
  intro _
  constructor <;> intro h u huv
  · have huv_ne : u ≠ v := (G.ne_of_adj huv).symm
    simpa [recolor, huv_ne] using h u huv
  · have huv_ne : u ≠ v := (G.ne_of_adj huv).symm
    simpa [recolor, huv_ne] using h u huv

omit [DecidableEq V] in
lemma availCard_ge_sub_degree (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : V → Finset C) (σ : V → C) (v : V) :
    (L v).card - G.degree v ≤ availCard G L σ v := by
  unfold availCard avail
  have hsub : (L v) \ ((G.neighborFinset v).image σ) ⊆
      (L v).filter (fun c => ∀ u, G.Adj v u → σ u ≠ c) := by
    intro c hc
    rw [Finset.mem_sdiff, Finset.mem_image] at hc
    rw [Finset.mem_filter]
    refine ⟨hc.1, fun u huv hEq => hc.2 ⟨u, (G.mem_neighborFinset v u).mpr huv, hEq⟩⟩
  calc
    (L v).card - G.degree v
        = (L v).card - (G.neighborFinset v).card := by rw [SimpleGraph.card_neighborFinset_eq_degree]
    _ ≤ (L v).card - ((G.neighborFinset v).image σ).card :=
          Nat.sub_le_sub_left Finset.card_image_le _
    _ ≤ ((L v) \ ((G.neighborFinset v).image σ)).card := Finset.le_card_sdiff _ _
    _ ≤ ((L v).filter (fun c => ∀ u, G.Adj v u → σ u ≠ c)).card := Finset.card_le_card hsub

/-- Single-site heat-bath conditional expectation `P_v`. -/
noncomputable def Pv (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset C)
    (v : V) (f : (V → C) → ℝ) (σ : V → C) : ℝ :=
  (∑ c ∈ avail G L σ v, f (recolor σ v c)) / (availCard G L σ v : ℝ)

/-- Single-site complementary orthogonal projection `Q_v = Id - P_v`. -/
noncomputable def Qv (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset C)
    (v : V) (f : (V → C) → ℝ) (σ : V → C) : ℝ :=
  f σ - Pv G L v f σ

/-- Unit-rate heat-bath Glauber Laplacian `L_G = ∑_v Q_v`. -/
noncomputable def Lop (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset C)
    (f : (V → C) → ℝ) (σ : V → C) : ℝ :=
  ∑ v : V, Qv G L v f σ

/-- Discrete-time heat-bath Glauber operator `P = (1/n) ∑_v P_v`. -/
noncomputable def PheatBath (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset C)
    (f : (V → C) → ℝ) (σ : V → C) : ℝ :=
  (∑ v : V, Pv G L v f σ) / (Fintype.card V : ℝ)

lemma Pv_recolor_same (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset C)
    (v : V) (f : (V → C) → ℝ) (σ : V → C) (c : C) :
    Pv G L v f (recolor σ v c) = Pv G L v f σ := by
  unfold Pv availCard
  rw [avail_recolor_same]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  simp [recolor]

lemma Pv_idem {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset C}
    {σ : V → C} (hσ : σ ∈ Ω G L) (v : V) (f : (V → C) → ℝ) :
    Pv G L v (Pv G L v f) σ = Pv G L v f σ := by
  have hpos : (availCard G L σ v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (availCard_pos hσ v).ne'
  have hcongr : ∑ c ∈ avail G L σ v, Pv G L v f (recolor σ v c) =
      ∑ _c ∈ avail G L σ v, Pv G L v f σ :=
    Finset.sum_congr rfl fun c _ => Pv_recolor_same G L v f σ c
  calc
    Pv G L v (Pv G L v f) σ
        = (∑ c ∈ avail G L σ v, Pv G L v f (recolor σ v c)) / (availCard G L σ v : ℝ) := rfl
    _ = (∑ _c ∈ avail G L σ v, Pv G L v f σ) / (availCard G L σ v : ℝ) := by rw [hcongr]
    _ = ((availCard G L σ v : ℝ) * Pv G L v f σ) / (availCard G L σ v : ℝ) := by
          simp [availCard]
    _ = Pv G L v f σ := by field_simp [hpos]

/-- Reversibility of `P_v` on `Ω G L`: `∑_{σ ∈ Ω} g(σ) (P_v f)(σ) = ∑_{σ ∈ Ω} (P_v g)(σ) f(σ)`. -/
lemma sum_mul_Pv_comm (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset C)
    (v : V) (f g : (V → C) → ℝ) :
    ∑ σ ∈ Ω G L, g σ * Pv G L v f σ = ∑ σ ∈ Ω G L, Pv G L v g σ * f σ := by
  unfold Pv
  simp_rw [mul_div_assoc', Finset.mul_sum, div_mul_eq_mul_div, Finset.sum_mul, Finset.sum_div]
  let S := (Ω G L).sigma (fun σ => avail G L σ v)
  have hswap :
      ∑ p ∈ S, g p.1 * f (recolor p.1 v p.2) / (availCard G L p.1 v : ℝ) =
      ∑ p ∈ S, g (recolor p.1 v p.2) * f p.1 / (availCard G L p.1 v : ℝ) := by
    refine Finset.sum_bij (fun p _ => ⟨recolor p.1 v p.2, p.1 v⟩) ?_ ?_ ?_ ?_
    · rintro ⟨σ, c⟩ hp
      simp only [S, Finset.mem_sigma] at hp ⊢
      refine ⟨recolor_mem_Ω hp.1 hp.2, ?_⟩
      rw [avail_recolor_same]
      exact self_mem_avail hp.1 v
    · rintro ⟨σ₁, c₁⟩ hp₁ ⟨σ₂, c₂⟩ hp₂ hEq
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at hEq
      obtain ⟨hrec, hv⟩ := hEq
      have h1 : σ₁ = σ₂ := by
        ext w
        by_cases hw : w = v
        · subst hw; exact hv
        · have := congrFun hrec w
          simpa [recolor, hw] using this
      subst h1
      have h2 : c₁ = c₂ := by
        have := congrFun hrec v
        simpa [recolor] using this
      subst h2; rfl
    · rintro ⟨τ, b⟩ hτ
      simp only [S, Finset.mem_sigma] at hτ
      refine ⟨⟨recolor τ v b, τ v⟩, ?_, ?_⟩
      · simp only [S, Finset.mem_sigma]
        refine ⟨recolor_mem_Ω hτ.1 hτ.2, ?_⟩
        rw [avail_recolor_same]
        exact self_mem_avail hτ.1 v
      · ext w
        · by_cases hw : w = v
          · subst hw; simp [recolor]
          · simp [recolor, hw]
        · simp [recolor]
    · rintro ⟨σ, c⟩ _
      have hcard : availCard G L (recolor σ v c) v = availCard G L σ v := by
        unfold availCard; rw [avail_recolor_same]
      have hback : recolor (recolor σ v c) v (σ v) = σ := by
        ext w; by_cases hw : w = v <;> simp [recolor, hw]
      rw [hcard, hback]
  simpa [S, Finset.sum_sigma'] using hswap

lemma finInner_Pv_selfAdj (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset C)
    (v : V) (f g : (V → C) → ℝ) :
    finInner (Ω G L) g (Pv G L v f) = finInner (Ω G L) (Pv G L v g) f := by
  unfold finInner finE
  rw [sum_mul_Pv_comm]

lemma finInner_Qv_selfAdj (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset C)
    (v : V) (f g : (V → C) → ℝ) :
    finInner (Ω G L) g (Qv G L v f) = finInner (Ω G L) (Qv G L v g) f := by
  unfold Qv finInner
  have h1 : (fun σ => g σ * (f σ - Pv G L v f σ)) =
      (fun σ => g σ * f σ - g σ * Pv G L v f σ) := by ext σ; ring
  have h2 : (fun σ => (g σ - Pv G L v g σ) * f σ) =
      (fun σ => g σ * f σ - Pv G L v g σ * f σ) := by ext σ; ring
  rw [h1, h2, finE_sub, finE_sub]
  congr 1
  exact finInner_Pv_selfAdj G L v f g

lemma Qv_idem {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset C}
    {σ : V → C} (hσ : σ ∈ Ω G L) (v : V) (f : (V → C) → ℝ) :
    Qv G L v (Qv G L v f) σ = Qv G L v f σ := by
  unfold Qv
  have hsub : Pv G L v (fun τ => f τ - Pv G L v f τ) σ =
      Pv G L v f σ - Pv G L v (Pv G L v f) σ := by
    unfold Pv
    rw [Finset.sum_sub_distrib, sub_div]
  rw [hsub, Pv_idem hσ]
  ring

lemma finInner_Qv_eq_normSq (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset C)
    (v : V) (f : (V → C) → ℝ) :
    finInner (Ω G L) f (Qv G L v f) = finNormSq (Ω G L) (Qv G L v f) := by
  unfold finNormSq
  rw [← finInner_Qv_selfAdj]
  unfold finInner finE
  congr 1
  refine Finset.sum_congr rfl fun σ hσ => ?_
  dsimp only
  rw [Qv_idem hσ]

lemma finInner_Lop_eq_sum_normSq (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset C)
    (f : (V → C) → ℝ) :
    finInner (Ω G L) f (Lop G L f) = ∑ v : V, finNormSq (Ω G L) (Qv G L v f) := by
  unfold finInner Lop finE
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  exact finInner_Qv_eq_normSq G L v f

/-- A unit-rate Poincaré inequality with constant `κ` on `(G, L)`. -/
def HasUnitRateGap (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset C) (κ : ℝ) : Prop :=
  ∀ f : (V → C) → ℝ, κ * finVar (Ω G L) f ≤ finInner (Ω G L) f (Lop G L f)

/-- Static constants of the (5/4)Δ proof. -/
noncomputable def sParam : ℝ := 1 / 4
noncomputable def γ₀ : ℝ := 679 / 250
noncomputable def βParam : ℝ := 499 / 2000
noncomputable def δ₀ : ℝ := 1 / 2500

/-- Normalized neighborhood edge count `z_v = e(G[N(v)]) / Δ²`. -/
noncomputable def zDensity (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ) (v : V) : ℝ :=
  ((G.induce {u : V | G.Adj v u}).edgeFinset.card : ℝ) / (Δ : ℝ) ^ 2

/-- Contraction factor `R_v = 1 - (7/8) z_v`. -/
noncomputable def Rfactor (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ) (v : V) : ℝ :=
  1 - (7 / 8 : ℝ) * zDensity G Δ v

/-- Static vertex activity cap `Λ_v = γ₀ / (R_v Δ)`. -/
noncomputable def Λcap (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ) (v : V) : ℝ :=
  γ₀ / (Rfactor G Δ v * (Δ : ℝ))

/-- Availability threshold `τ_v = 1 + 1 / Λ_v`. -/
noncomputable def τThresh (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ) (v : V) : ℝ :=
  1 + 1 / Λcap G Δ v

end GraphColoring

section HardCore

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- Predicate that a vertex subset is an independent set of `H`. -/
def IsIndep (H : SimpleGraph U) (I : Finset U) : Prop :=
  ∀ u ∈ I, ∀ v ∈ I, ¬ H.Adj u v

instance instDecidableIsIndep (H : SimpleGraph U) [DecidableRel H.Adj] (I : Finset U) :
    Decidable (IsIndep H I) := by
  unfold IsIndep; infer_instance

/-- The finite family of independent sets of `H`. -/
def indepSets (H : SimpleGraph U) [DecidableRel H.Adj] : Finset (Finset U) :=
  Finset.univ.filter (IsIndep H)

lemma empty_mem_indepSets (H : SimpleGraph U) [DecidableRel H.Adj] :
    (∅ : Finset U) ∈ indepSets H := by
  simp [indepSets, IsIndep]

/-- Hard-core weight `∏_{v ∈ I} λ_v`. -/
noncomputable def hcWeight (lam : U → ℝ) (I : Finset U) : ℝ :=
  ∏ v ∈ I, lam v

/-- Hard-core partition function `Z_H(λ)`. -/
noncomputable def hcZ (H : SimpleGraph U) [DecidableRel H.Adj] (lam : U → ℝ) : ℝ :=
  ∑ I ∈ indepSets H, hcWeight lam I

lemma hcZ_pos (H : SimpleGraph U) [DecidableRel H.Adj] {lam : U → ℝ}
    (hlam : ∀ v, 0 < lam v) : 0 < hcZ H lam := by
  unfold hcZ
  have h0 : 0 < hcWeight lam (∅ : Finset U) := by simp [hcWeight]
  have hle : hcWeight lam (∅ : Finset U) ≤ ∑ I ∈ indepSets H, hcWeight lam I :=
    Finset.single_le_sum (f := hcWeight lam)
      (fun I _ => Finset.prod_nonneg fun v _ => (hlam v).le)
      (empty_mem_indepSets H)
  linarith

/-- Hard-core probability mass `ν(I) = hcWeight(I) / Z_H(λ)`. -/
noncomputable def hcProb (H : SimpleGraph U) [DecidableRel H.Adj] (lam : U → ℝ)
    (I : Finset U) : ℝ :=
  hcWeight lam I / hcZ H lam

/-- Expectation under the hard-core measure `ν`. -/
noncomputable def hcE (H : SimpleGraph U) [DecidableRel H.Adj] (lam : U → ℝ)
    (g : Finset U → ℝ) : ℝ :=
  ∑ I ∈ indepSets H, hcProb H lam I * g I

/-- Variance under the hard-core measure `ν`. -/
noncomputable def hcVar (H : SimpleGraph U) [DecidableRel H.Adj] (lam : U → ℝ)
    (g : Finset U → ℝ) : ℝ :=
  hcE H lam (fun I => (g I - hcE H lam g) ^ 2)

/-- Birth probability `b_v = λ_v / (1 + λ_v)`. -/
noncomputable def hcBirthProb (lam : U → ℝ) (v : U) : ℝ :=
  lam v / (1 + lam v)

/-- Unblocked predicate: `v` has no neighbor in `I`. -/
def hcUnblocked (H : SimpleGraph U) (I : Finset U) (v : U) : Prop :=
  ∀ u ∈ I, ¬ H.Adj v u

instance instDecidableHcUnblocked (H : SimpleGraph U) [DecidableRel H.Adj]
    (I : Finset U) (v : U) : Decidable (hcUnblocked H I v) := by
  unfold hcUnblocked; infer_instance

/-- Single-site heat-bath hard-core Dirichlet energy `⟨g, H_v g⟩_ν` in birth form. -/
noncomputable def hcSiteEnergy (H : SimpleGraph U) [DecidableRel H.Adj] (lam : U → ℝ)
    (v : U) (g : Finset U → ℝ) : ℝ :=
  ∑ I ∈ (indepSets H).filter (fun I => v ∉ I ∧ hcUnblocked H I v),
    hcProb H lam I * hcBirthProb lam v * (g (insert v I) - g I) ^ 2

/-- Unit-rate heat-bath hard-core Dirichlet form `⟨g, H g⟩_ν = ∑_v ⟨g, H_v g⟩_ν`. -/
noncomputable def hcDirichlet (H : SimpleGraph U) [DecidableRel H.Adj] (lam : U → ℝ)
    (g : Finset U → ℝ) : ℝ :=
  ∑ v : U, hcSiteEnergy H lam v g

/-- Marginal occupation probability `ν(v ∈ I)`. -/
noncomputable def hcMarg (H : SimpleGraph U) [DecidableRel H.Adj] (lam : U → ℝ) (v : U) : ℝ :=
  hcE H lam (fun I => if v ∈ I then 1 else 0)

/-- Pairwise spin-flip influence `Ψ_ν(r → u) = ν(u ∈ I | r ∈ I) - ν(u ∈ I | r ∉ I)`. -/
noncomputable def hcInf (H : SimpleGraph U) [DecidableRel H.Adj] (lam : U → ℝ)
    (r u : U) : ℝ :=
  if r = u then 0
  else
    (hcE H lam (fun I => if r ∈ I ∧ u ∈ I then 1 else 0)) / hcMarg H lam r
    - (hcE H lam (fun I => if r ∉ I ∧ u ∈ I then 1 else 0)) / (1 - hcMarg H lam r)

end HardCore

end ColoringFiveQuarters
