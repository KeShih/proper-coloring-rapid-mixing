import Potts.Hardness.Ports.AsymTerminalAuxMove2

/-!
# Layer (ii), §3 helpers: assembly of the terminal ratios (02 (3))

Translation of `deficient_terminal_ratios` to joint colourings: the product
`defMass s τ · defMass t τ'` is the `(s, t)`-labelled two-replica mass with joint terminal
arrays `(aJL τ τ', aJR τ τ')` (`defMass_mul_eq`, using `edgeTable_proj1/2` for the labels),
`r_s(τ) r_t(τ') = RJ` (`rTerm_mul_eq`), `Σ_τ r_s(τ) = 1` (`rTerm_sum`), and the numerator is
`Σ_{τ₁, τ₂} [R(τ₁,τ₂) M(τ,τ') - R(τ,τ') M(τ₁,τ₂)]` (`numerator_eq`). Each term divided by
`Z_d` tends to `0` by `relT_all`.
-/

open Finset Filter Topology
open scoped Classical

namespace Potts.Hardness.Ports.AsymTerminal

open Potts.Hardness.Ports

noncomputable section

variable {q d m : ℕ} {B : ℝ}

/-- Joint left terminal array of `(τ, τ')`. -/
def aJL (τ τ' : Fin m → Fin q × Fin q) : Fin m → Fin q × Fin q := fun u => ((τ u).1, (τ' u).1)

/-- Joint right terminal array of `(τ, τ')`. -/
def aJR (τ τ' : Fin m → Fin q × Fin q) : Fin m → Fin q × Fin q := fun u => ((τ u).2, (τ' u).2)

theorem rTerm_mul_eq (F : FinitePhases q) (s t : Fin F.N) (τ τ' : Fin m → Fin q × Fin q) :
    F.rTerm s τ * F.rTerm t τ' = RJ F s t (aJL τ τ') (aJR τ τ') := by
  unfold FinitePhases.rTerm RJ Xs Ys aJL aJR
  rw [← prod_mul_distrib]
  exact prod_congr rfl fun u _ => by ring

theorem rTerm_sum (F : FinitePhases q) (s : Fin F.N) :
    ∑ τ : Fin m → Fin q × Fin q, F.rTerm s τ = 1 := by
  unfold FinitePhases.rTerm
  have h1 : ∑ c : Fin q × Fin q, F.x s c.1 * F.y s c.2 = 1 := by
    rw [Fintype.sum_prod_type, ← sum_mul_sum, F.x_sum, F.y_sum, one_mul]
  rw [← Fintype.sum_pow (fun c : Fin q × Fin q => F.x s c.1 * F.y s c.2), h1, one_pow]

theorem edgeTable_proj1 {n Δ : ℕ} (σ : Cfg n Δ) (x₁ y₁ x₂ y₂ : Fin n → Fin q) :
    edgeTable σ x₁ y₁ = proj1 (edgeTable σ (pairSpin x₁ x₂) (pairSpin y₁ y₂)) := by
  funext a b
  unfold proj1 edgeTable
  simp_rw [← sum_div]
  congr 1
  have hN : #{s : Fin n × Fin Δ | x₁ s.1 = a ∧ y₁ (σ s).1 = b} =
      ∑ a₂ : Fin q, ∑ b₂ : Fin q, #{s : Fin n × Fin Δ | pairSpin x₁ x₂ s.1 = (a, a₂) ∧
        pairSpin y₁ y₂ (σ s).1 = (b, b₂)} := by
    rw [card_eq_sum_card_fiberwise (f := fun s : Fin n × Fin Δ => (x₂ s.1, y₂ (σ s).1))
      (t := univ) (fun _ _ => mem_coe.2 (mem_univ _)), Fintype.sum_prod_type]
    refine sum_congr rfl fun a₂ _ => sum_congr rfl fun b₂ _ => ?_
    congr 1
    ext s
    simp only [mem_filter, mem_univ, true_and, pairSpin, Prod.mk.injEq]
    tauto
  have hN' : ((#{s : Fin n × Fin Δ | _} : ℕ) : ℝ) = _ := congrArg (fun k : ℕ => (k : ℝ)) hN
  push_cast at hN'
  convert hN'
  rfl

theorem edgeTable_proj2 {n Δ : ℕ} (σ : Cfg n Δ) (x₁ y₁ x₂ y₂ : Fin n → Fin q) :
    edgeTable σ x₂ y₂ = proj2 (edgeTable σ (pairSpin x₁ x₂) (pairSpin y₁ y₂)) := by
  funext a b
  unfold proj2 edgeTable
  simp_rw [← sum_div]
  congr 1
  have hN : #{s : Fin n × Fin Δ | x₂ s.1 = a ∧ y₂ (σ s).1 = b} =
      ∑ a₁ : Fin q, ∑ b₁ : Fin q, #{s : Fin n × Fin Δ | pairSpin x₁ x₂ s.1 = (a₁, a) ∧
        pairSpin y₁ y₂ (σ s).1 = (b₁, b)} := by
    rw [card_eq_sum_card_fiberwise (f := fun s : Fin n × Fin Δ => (x₁ s.1, y₁ (σ s).1))
      (t := univ) (fun _ _ => mem_coe.2 (mem_univ _)), Fintype.sum_prod_type]
    refine sum_congr rfl fun a₁ _ => sum_congr rfl fun b₁ _ => ?_
    congr 1
    ext s
    simp only [mem_filter, mem_univ, true_and, pairSpin, Prod.mk.injEq]
    tauto
  have hN' : ((#{s : Fin n × Fin Δ | _} : ℕ) : ℝ) = _ := congrArg (fun k : ℕ => (k : ℝ)) hN
  push_cast at hN'
  convert hN'
  rfl

theorem termOK_iff {n : ℕ} (σ : Cfg n (d + 1)) (e : Fin m → Fin n × Fin (d + 1))
    (τ τ' : Fin m → Fin q × Fin q) (x₁ y₁ x₂ y₂ : Fin n → Fin q) :
    (TermOK σ e τ x₁ y₁ ∧ TermOK σ e τ' x₂ y₂) ↔
      (termL e (pairSpin x₁ x₂) = aJL τ τ' ∧ termR σ e (pairSpin y₁ y₂) = aJR τ τ') := by
  simp only [TermOK, termL, termR, aJL, aJR, pairSpin, funext_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun u => ⟨(h1 u).1, (h2 u).1⟩, fun u => ⟨(h1 u).2, (h2 u).2⟩⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun u => ⟨(h1 u).1, (h2 u).1⟩, fun u => ⟨(h1 u).2, (h2 u).2⟩⟩

theorem defMass_mul_eq (F : FinitePhases q) (s t : Fin F.N) {n : ℕ} (σ : Cfg n (d + 1))
    (e : Fin m → Fin n × Fin (d + 1)) (τ τ' : Fin m → Fin q × Fin q) :
    defMass F B σ e s τ * defMass F B σ e t τ' =
      ∑ X : Fin n → Fin q × Fin q, ∑ Y : Fin n → Fin q × Fin q,
        if termL e X = aJL τ τ' ∧ termR σ e Y = aJR τ τ' ∧ Lab F B s t (edgeTable σ X Y)
        then W2 q B σ e X Y else 0 := by
  have h1 : defMass F B σ e s τ * defMass F B σ e t τ' =
      ∑ x₁ : Fin n → Fin q, ∑ y₁ : Fin n → Fin q, ∑ x₂ : Fin n → Fin q, ∑ y₂ : Fin n → Fin q,
        (if TermOK σ e τ x₁ y₁ ∧ F.IsPhaseOf B (edgeTable σ x₁ y₁) s then
          defWeight B σ e x₁ y₁ else 0) *
        (if TermOK σ e τ' x₂ y₂ ∧ F.IsPhaseOf B (edgeTable σ x₂ y₂) t then
          defWeight B σ e x₂ y₂ else 0) := by
    unfold defMass
    rw [sum_mul]
    refine sum_congr rfl fun x₁ _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun y₁ _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun x₂ _ => ?_
    rw [mul_sum]
  rw [h1, ← sum_four_eq (fun X Y => if termL e X = aJL τ τ' ∧ termR σ e Y = aJR τ τ' ∧
    Lab F B s t (edgeTable σ X Y) then W2 q B σ e X Y else 0)]
  refine sum_congr rfl fun x₁ _ => sum_congr rfl fun y₁ _ => sum_congr rfl fun x₂ _ =>
    sum_congr rfl fun y₂ _ => ?_
  have hL : Lab F B s t (edgeTable σ (pairSpin x₁ x₂) (pairSpin y₁ y₂)) ↔
      (F.IsPhaseOf B (edgeTable σ x₁ y₁) s ∧ F.IsPhaseOf B (edgeTable σ x₂ y₂) t) := by
    rw [Lab, ← edgeTable_proj1, ← edgeTable_proj2]
  have hT := termOK_iff σ e τ τ' x₁ y₁ x₂ y₂
  have hW : defWeight B σ e x₁ y₁ * defWeight B σ e x₂ y₂ =
      W2 q B σ e (pairSpin x₁ x₂) (pairSpin y₁ y₂) := by rw [defWeight_mul]; rfl
  try dsimp only
  by_cases hc : (TermOK σ e τ x₁ y₁ ∧ F.IsPhaseOf B (edgeTable σ x₁ y₁) s) ∧
      (TermOK σ e τ' x₂ y₂ ∧ F.IsPhaseOf B (edgeTable σ x₂ y₂) t)
  · rw [if_pos hc.1, if_pos hc.2, if_pos ⟨(hT.1 ⟨hc.1.1, hc.2.1⟩).1,
      (hT.1 ⟨hc.1.1, hc.2.1⟩).2, hL.2 ⟨hc.1.2, hc.2.2⟩⟩, hW]
  · rw [if_neg (show ¬ (termL e (pairSpin x₁ x₂) = aJL τ τ' ∧
        termR σ e (pairSpin y₁ y₂) = aJR τ τ' ∧
        Lab F B s t (edgeTable σ (pairSpin x₁ x₂) (pairSpin y₁ y₂))) from
      fun h => hc ⟨⟨(hT.2 ⟨h.1, h.2.1⟩).1, (hL.1 h.2.2).1⟩,
        ⟨(hT.2 ⟨h.1, h.2.1⟩).2, (hL.1 h.2.2).2⟩⟩)]
    by_cases h1 : TermOK σ e τ x₁ y₁ ∧ F.IsPhaseOf B (edgeTable σ x₁ y₁) s
    · rw [if_pos h1, if_neg (fun h2 => hc ⟨h1, h2⟩), mul_zero]
    · rw [if_neg h1, zero_mul]

/-- The masses of the frozen statement are labelled joint masses. -/
theorem mass_eq_MJ (F : FinitePhases q) (s t : Fin F.N) (n : ℕ)
    (τ τ' : Fin m → Fin q × Fin q) :
    (∑ σ : Cfg n (d + 1), ∑ e : Fin m → Fin n × Fin (d + 1),
      if DistinctEnds σ e then defMass F B σ e s τ * defMass F B σ e t τ' else 0) =
      MJ F B s t d n (aJL τ τ') (aJR τ τ') := by
  unfold MJ
  calc (∑ σ : Cfg n (d + 1), ∑ e : Fin m → Fin n × Fin (d + 1),
        if DistinctEnds σ e then defMass F B σ e s τ * defMass F B σ e t τ' else 0)
      = ∑ σ : Cfg n (d + 1), ∑ e : Fin m → Fin n × Fin (d + 1),
          ∑ X : Fin n → Fin q × Fin q, ∑ Y : Fin n → Fin q × Fin q,
          (if DistinctEnds σ e ∧ termL e X = aJL τ τ' ∧ termR σ e Y = aJR τ τ' ∧
            Lab F B s t (edgeTable σ X Y) then W2 q B σ e X Y else 0) := by
        refine sum_congr rfl fun σ _ => sum_congr rfl fun e _ => ?_
        by_cases hD : DistinctEnds σ e
        · rw [if_pos hD, defMass_mul_eq]
          refine sum_congr rfl fun X _ => sum_congr rfl fun Y _ => ?_
          by_cases hc : termL e X = aJL τ τ' ∧ termR σ e Y = aJR τ τ' ∧
              Lab F B s t (edgeTable σ X Y)
          · rw [if_pos hc, if_pos ⟨hD, hc⟩]
          · rw [if_neg hc, if_neg (fun h => hc h.2)]
        · rw [if_neg hD]
          symm
          refine sum_eq_zero fun X _ => sum_eq_zero fun Y _ => ?_
          rw [if_neg (fun h => hD h.1)]
    _ = _ := sum_reorder4 _ _ _ _ _

/-- The numerator as a sum of pairwise terms. -/
theorem numerator_eq (F : FinitePhases q) (s t : Fin F.N) (n : ℕ)
    (τ τ' : Fin m → Fin q × Fin q) :
    (∑ σ : Cfg n (d + 1), ∑ e : Fin m → Fin n × Fin (d + 1),
      if DistinctEnds σ e then
        defMass F B σ e s τ * defMass F B σ e t τ' -
          (∑ τ₁ : Fin m → Fin q × Fin q, ∑ τ₂ : Fin m → Fin q × Fin q,
            defMass F B σ e s τ₁ * defMass F B σ e t τ₂) * (F.rTerm s τ * F.rTerm t τ')
      else 0) =
      ∑ τ₁ : Fin m → Fin q × Fin q, ∑ τ₂ : Fin m → Fin q × Fin q,
        (F.rTerm s τ₁ * F.rTerm t τ₂ * MJ F B s t d n (aJL τ τ') (aJR τ τ') -
          F.rTerm s τ * F.rTerm t τ' * MJ F B s t d n (aJL τ₁ τ₂) (aJR τ₁ τ₂)) := by
  set R : ℝ := F.rTerm s τ * F.rTerm t τ' with hR
  have hsplit : (∑ σ : Cfg n (d + 1), ∑ e : Fin m → Fin n × Fin (d + 1),
      if DistinctEnds σ e then
        defMass F B σ e s τ * defMass F B σ e t τ' -
          (∑ τ₁ : Fin m → Fin q × Fin q, ∑ τ₂ : Fin m → Fin q × Fin q,
            defMass F B σ e s τ₁ * defMass F B σ e t τ₂) * R
      else 0) =
      (∑ σ : Cfg n (d + 1), ∑ e : Fin m → Fin n × Fin (d + 1),
        if DistinctEnds σ e then defMass F B σ e s τ * defMass F B σ e t τ' else 0) -
      R * ∑ τ₁ : Fin m → Fin q × Fin q, ∑ τ₂ : Fin m → Fin q × Fin q,
        ∑ σ : Cfg n (d + 1), ∑ e : Fin m → Fin n × Fin (d + 1),
          (if DistinctEnds σ e then defMass F B σ e s τ₁ * defMass F B σ e t τ₂ else 0) := by
    rw [← sum_reorder4 (univ : Finset (Cfg n (d + 1)))
      (univ : Finset (Fin m → Fin n × Fin (d + 1)))
      (univ : Finset (Fin m → Fin q × Fin q)) (univ : Finset (Fin m → Fin q × Fin q))
      (fun σ e τ₁ τ₂ => if DistinctEnds σ e then
        defMass F B σ e s τ₁ * defMass F B σ e t τ₂ else 0)]
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun σ _ => ?_
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun e _ => ?_
    by_cases hD : DistinctEnds σ e
    · simp only [hD, if_true]
      ring
    · simp only [hD, if_false, sum_const_zero, mul_zero, sub_zero]
  rw [hsplit, mass_eq_MJ]
  simp_rw [mass_eq_MJ]
  have hsum : ∑ τ₁ : Fin m → Fin q × Fin q, ∑ τ₂ : Fin m → Fin q × Fin q,
      F.rTerm s τ₁ * F.rTerm t τ₂ = 1 := by
    simp_rw [← mul_sum]
    rw [← sum_mul, rTerm_sum, rTerm_sum, one_mul]
  calc MJ F B s t d n (aJL τ τ') (aJR τ τ') - R * ∑ τ₁ : Fin m → Fin q × Fin q,
        ∑ τ₂ : Fin m → Fin q × Fin q, MJ F B s t d n (aJL τ₁ τ₂) (aJR τ₁ τ₂)
      = (∑ τ₁ : Fin m → Fin q × Fin q, ∑ τ₂ : Fin m → Fin q × Fin q,
          F.rTerm s τ₁ * F.rTerm t τ₂) * MJ F B s t d n (aJL τ τ') (aJR τ τ') -
        R * ∑ τ₁ : Fin m → Fin q × Fin q, ∑ τ₂ : Fin m → Fin q × Fin q,
          MJ F B s t d n (aJL τ₁ τ₂) (aJR τ₁ τ₂) := by rw [hsum, one_mul]
    _ = _ := by simp only [sum_sub_distrib, sum_mul, mul_sum]

/-- **Terminal ratios** (statement of `deficient_terminal_ratios`). -/
theorem terminal_ratios (h : ParamRange q d B) (m : ℕ)
    (s t : Fin (phases h).N) (τ τ' : Fin m → Fin q × Fin q) :
    Tendsto (fun n : ℕ =>
      (∑ σ : Cfg n (d + 1), ∑ e : Fin m → Fin n × Fin (d + 1),
        if DistinctEnds σ e then
          defMass (phases h) B σ e s τ * defMass (phases h) B σ e t τ' -
            (∑ τ₁ : Fin m → Fin q × Fin q, ∑ τ₂ : Fin m → Fin q × Fin q,
              defMass (phases h) B σ e s τ₁ * defMass (phases h) B σ e t τ₂) *
              ((phases h).rTerm s τ * (phases h).rTerm t τ')
        else 0) /
      (∑ σ : Cfg n (d + 1), ∑ e : Fin m → Fin n × Fin (d + 1),
        if DistinctEnds σ e then defZ q B σ e ^ 2 else 0)) atTop (𝓝 0) := by
  have hterm : ∀ τ₁ τ₂ : Fin m → Fin q × Fin q, Tendsto (fun n : ℕ =>
      ((phases h).rTerm s τ₁ * (phases h).rTerm t τ₂ *
          MJ (phases h) B s t d n (aJL τ τ') (aJR τ τ') -
        (phases h).rTerm s τ * (phases h).rTerm t τ' *
          MJ (phases h) B s t d n (aJL τ₁ τ₂) (aJR τ₁ τ₂)) / Zd q d m B n) atTop (𝓝 0) := by
    intro τ₁ τ₂
    rw [rTerm_mul_eq, rTerm_mul_eq]
    exact relT_all h s t (aJL τ τ') (aJR τ τ') (aJL τ₁ τ₂) (aJR τ₁ τ₂)
  have hsum := tendsto_finsetSum (univ : Finset (Fin m → Fin q × Fin q)) fun τ₁ _ =>
    tendsto_finsetSum (univ : Finset (Fin m → Fin q × Fin q)) fun τ₂ _ => hterm τ₁ τ₂
  simp only [sum_const_zero] at hsum
  refine hsum.congr fun n => ?_
  rw [numerator_eq, sum_div]
  refine sum_congr rfl fun τ₁ _ => ?_
  rw [sum_div]
  rfl

end

end Potts.Hardness.Ports.AsymTerminal
