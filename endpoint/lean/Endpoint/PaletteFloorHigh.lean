import Endpoint.PaletteFloorBoundary
import Endpoint.PaletteFloorRare

/-! # Exterior edges at rows with large available palettes

Averaging the degree deficit over the entire island replaces the heavy-color
count in the exterior-degree bound. It suffices to know the edge boundary,
the ordered number of internal nonedges, and the available palettes.
-/

open Finset ColoringFiveQuarters Endpoint.Link

namespace Endpoint.PaletteFloor

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
  (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset C) (Y : Finset V)

noncomputable section

def availableSum (s : V → C) : ℕ :=
  ∑ i ∈ Y, availCard G (fun _ => P) s i

def high (b χ : ℝ) (s : V → C) : Finset V :=
  Y.filter fun i => b * χ * P.card / 4 < (availCard G (fun _ => P) s i : ℝ)

def outgoing (S : Finset V) : ℕ :=
  ∑ i ∈ S, ((G.neighborFinset i) \ Y).card

theorem degree_deficit (s : V → C) :
    Y.card * P.card ≤ availableSum G P Y s + Y.card * Y.card + boundary G Y := by
  have h (i : V) (hi : i ∈ Y) :
      P.card ≤ availCard G (fun _ => P) s i + Y.card + ((G.neighborFinset i) \ Y).card := by
    have hv := availCard_ge_sub_degree G (fun _ => P) s i
    have h1 := induced_degree G Y ⟨i,hi⟩
    have h2 := card_le_univ ((G.induce (Y : Set V)).neighborFinset (⟨i,hi⟩ : Y))
    rw [SimpleGraph.card_neighborFinset_eq_degree] at h2
    have hc : Fintype.card ↥(Y : Set V) = Y.card := Fintype.card_coe Y
    change (G.induce (Y : Set V)).degree (⟨i,hi⟩ : Y) +
        ((G.neighborFinset i) \ Y).card = G.degree i at h1
    omega
  simpa only [availableSum, boundary, sum_add_distrib, sum_const, smul_eq_mul] using
    (sum_le_sum h)

omit [DecidableEq C] in
theorem selected_boundary (hdeg : ∀ i, G.degree i + 2 ≤ P.card)
    (S : Finset V) (hs : S ⊆ Y) :
    outgoing G Y S + S.card * Y.card ≤
      S.card * P.card + orderedMissing (G.induce (Y : Set V)) := by
  let D (i : V) := if hi : i ∈ Y then
    Y.card - 1 - (G.induce (Y : Set V)).degree (⟨i,hi⟩ : Y) else 0
  have hD : ∑ i ∈ Y, D i = orderedMissing (G.induce (Y : Set V)) := by
    have hc : Fintype.card ↥(Y : Set V) = Y.card := Fintype.card_coe Y
    rw [sum_subtype Y (fun _ => Iff.rfl), orderedMissing_eq, hc]
    exact sum_congr rfl fun i _ => dif_pos i.property
  have h (i : V) (hi : i ∈ S) :
      ((G.neighborFinset i) \ Y).card + Y.card ≤ P.card + D i := by
    have h1 := induced_degree G Y ⟨i,hs hi⟩
    change (G.induce (Y : Set V)).degree (⟨i,hs hi⟩ : Y) +
        ((G.neighborFinset i) \ Y).card = G.degree i at h1
    have h2 := hdeg i
    unfold D
    rw [dif_pos (hs hi)]
    omega
  have hh := sum_le_sum h
  simp only [sum_add_distrib, sum_const, smul_eq_mul] at hh
  exact hh.trans (Nat.add_le_add_left ((sum_le_sum_of_subset hs).trans_eq hD) _)

omit [DecidableEq V] in
theorem high_count (b χ : ℝ) (s : V → C) :
    (high G P Y b χ s).card * (b * χ * P.card) ≤
      4 * (availableSum G P Y s : ℝ) := by
  have h (i : V) (hi : i ∈ high G P Y b χ s) :
      b * χ * P.card ≤ 4 * (availCard G (fun _ => P) s i : ℝ) := by
    linarith only [(mem_filter.mp hi).2]
  have hh := sum_le_sum h
  rw [sum_const, nsmul_eq_mul, ← mul_sum] at hh
  refine hh.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  unfold availableSum
  rw [Nat.cast_sum]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.cast_nonneg _)

private theorem combine {A E H q m h B b χ M : ℝ}
    (hb : 0 < b) (_hχ : 0 ≤ χ) (hM : 0 ≤ M)
    (hq : 0 < q) (hm : q ≤ 2 * m) (hh : 0 ≤ h) (hsmall : h ≤ m)
    (hA : 0 ≤ A) (h1 : m * q ≤ A + m * m + E)
    (h2 : B + h * m ≤ h * q + H)
    (h3 : h * (b * χ * q) ≤ 4 * A)
    (h4 : E ≤ M * χ * q ^ 2) :
    B ≤ (1 + 8 * M / b) * A + H := by
  have hm' : 0 < m := by linarith
  have h5 : m * B ≤ h * A + h * E + m * H := by
    linear_combination h * h1 + m * h2
  have h6 : b * (h * E) ≤ 8 * M * m * A := by
    linear_combination b * h * h4 + M * q * h3 + 4 * M * A * hm
  field_simp
  apply le_of_mul_le_mul_left _ hm'
  linear_combination b * h5 + h6 + b * A * hsmall

theorem high_outgoing (hdeg : ∀ i, G.degree i + 2 ≤ P.card)
    (hq : 0 < P.card) (hm : P.card ≤ 2 * Y.card)
    {b χ M : ℝ} (hb : 0 < b) (hχ : 0 ≤ χ) (hM : 0 ≤ M)
    (hedge : (boundary G Y : ℝ) ≤ M * χ * P.card ^ 2) (s : V → C) :
    (outgoing G Y (high G P Y b χ s) : ℝ) ≤
      (1 + 8 * M / b) * availableSum G P Y s + orderedMissing (G.induce (Y : Set V)) := by
  have hs : high G P Y b χ s ⊆ Y := filter_subset _ _
  apply combine (m := (Y.card : ℝ)) hb hχ hM (by exact_mod_cast hq)
    (by exact_mod_cast hm) (by positivity) (by exact_mod_cast card_le_card hs)
    (by positivity) _ _ (high_count G P Y b χ s) hedge
  · exact_mod_cast degree_deficit G P Y s
  · exact_mod_cast selected_boundary G P Y hdeg _ hs

end
end Endpoint.PaletteFloor
