import ColoringFiveQuarters.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# One-Step Affine-Weighted SAW Contraction and Complete Spectral Independence

This file formalizes Theorem 2.2 of the paper:
1. The one-step affine-weighted self-avoiding-walk contraction (`affine_one_step_bound`)
   for padded graphs using the affine degree weight `h(x) = (1 + 7 x) / 8`.
2. Complete spectral independence (`hardCore_complete_SI`) for hard-core models on
   every nonempty induced subgraph of a padded graph under the static activity cap `Λcap`.
-/

open scoped BigOperators
open Finset

namespace ColoringFiveQuarters

section ConstantsAndAlgebra

/-- Affine degree weight `h(x) = (1 + 7x)/8`. -/
noncomputable def hWeight (x : ℝ) : ℝ :=
  (1 + 7 * x) / 8

/-- SAW contraction parameter `ρ = √(γ₀ / e)`. -/
noncomputable def rhoParam : ℝ :=
  Real.sqrt (γ₀ / Real.exp 1)

/-- Spectral independence bound `C_SI = 5 (1 + √8 ρ / (1 - ρ))`. -/
noncomputable def C_SI_val : ℝ :=
  5 * (1 + Real.sqrt 8 * rhoParam / (1 - rhoParam))

/-- Explicit numerical constant `C_hc = 33679`. -/
noncomputable def C_hc : ℝ :=
  33679

lemma hWeight_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ hWeight x := by
  unfold hWeight; linarith

lemma hWeight_ge_inv_eight {x : ℝ} (hx : 0 ≤ x) : (1 / 8 : ℝ) ≤ hWeight x := by
  unfold hWeight; linarith

lemma hWeight_le_one {x : ℝ} (hx : x ≤ 1) : hWeight x ≤ 1 := by
  unfold hWeight; linarith

/-- Key square identity at the critical point `x₀ = 1 - √(2z)`. -/
lemma square_identity (x₀ : ℝ) :
    8 * (1 - (7 / 8 : ℝ) * ((1 - x₀) ^ 2 / 2)) * (1 + 7 * x₀) - 64 * x₀ =
      (1 - x₀) / 2 * (7 * x₀ - 3) ^ 2 := by
  ring

lemma gamma0_pos : 0 < γ₀ := by
  unfold γ₀; norm_num

lemma rhoParam_pos : 0 < rhoParam := by
  unfold rhoParam
  exact Real.sqrt_pos.mpr (div_pos gamma0_pos (Real.exp_pos 1))

lemma rhoParam_sq : rhoParam ^ 2 = γ₀ / Real.exp 1 := by
  unfold rhoParam
  exact Real.sq_sqrt (div_pos gamma0_pos (Real.exp_pos 1)).le

lemma rhoParam_lt_one : rhoParam < 1 := by
  unfold rhoParam
  rw [Real.sqrt_lt' one_pos, one_pow]
  have he : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hγ : γ₀ = 679 / 250 := rfl
  rw [div_lt_one (Real.exp_pos 1)]
  linarith

lemma C_SI_lt_C_hc : C_SI_val < C_hc := by
  unfold C_SI_val C_hc
  have he : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hρ_ub : rhoParam < (9995802 / 10000000 : ℝ) := by
    unfold rhoParam
    rw [Real.sqrt_lt' (by norm_num)]
    rw [div_lt_iff₀ (Real.exp_pos 1)]
    have hγ : γ₀ = 679 / 250 := rfl
    rw [hγ]
    nlinarith
  have h8_ub : Real.sqrt 8 < (282843 / 100000 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have h1mρ_pos : 0 < 1 - rhoParam := sub_pos.mpr rhoParam_lt_one
  have h1mρ_lb : (1 - 9995802 / 10000000 : ℝ) < 1 - rhoParam := by linarith
  have hfrac_lt :
      rhoParam / (1 - rhoParam) <
        (9995802 / 10000000 : ℝ) / (1 - 9995802 / 10000000 : ℝ) := by
    rw [div_lt_div_iff₀ h1mρ_pos (by norm_num)]
    nlinarith
  have hprod_lt :
      Real.sqrt 8 * rhoParam / (1 - rhoParam) <
        (282843 / 100000 : ℝ) * ((9995802 / 10000000 : ℝ) / (1 - 9995802 / 10000000 : ℝ)) := by
    rw [mul_div_assoc]
    exact mul_lt_mul'' h8_ub hfrac_lt (Real.sqrt_nonneg _)
      (div_nonneg rhoParam_pos.le h1mρ_pos.le)
  have hnum :
      5 * (1 + (282843 / 100000 : ℝ) *
        ((9995802 / 10000000 : ℝ) / (1 - 9995802 / 10000000 : ℝ))) < 33679 := by
    norm_num
  linarith

/-- Core 1D scalar inequality for Theorem 2.2(1). -/
private lemma affine_scalar_ineq {x z : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hz0 : 0 ≤ z) (hz1 : z < 1 / 2) :
    min (8 * x) (8 * x - 7 * z + (7 / 2 : ℝ) * (1 - x) ^ 2) ≤
      (1 - (7 / 8 : ℝ) * z) * (1 + 7 * x) := by
  set x₀ : ℝ := 1 - Real.sqrt (2 * z)
  have h2z_nonneg : 0 ≤ 2 * z := by linarith
  have hsqrt_lt : Real.sqrt (2 * z) < 1 := by
    rw [Real.sqrt_lt' one_pos]; linarith
  have hx₀_pos : 0 < x₀ := by simp only [x₀]; linarith
  have hx₀_le : x₀ ≤ 1 := by
    simp only [x₀]; linarith [Real.sqrt_nonneg (2 * z)]
  have hz_eq : z = (1 - x₀) ^ 2 / 2 := by
    have h1 : 1 - x₀ = Real.sqrt (2 * z) := by simp only [x₀]; ring
    rw [h1, Real.sq_sqrt h2z_nonneg]; ring
  by_cases hle : x ≤ x₀
  · refine le_trans (min_le_left _ _) ?_
    have hsq := square_identity x₀
    have h0 : 0 ≤ 8 * (1 - (7 / 8 : ℝ) * ((1 - x₀) ^ 2 / 2)) * (1 + 7 * x₀) - 64 * x₀ := by
      rw [hsq]
      exact mul_nonneg (by linarith) (sq_nonneg _)
    have hbase : 8 * x₀ ≤ (1 - (7 / 8 : ℝ) * z) * (1 + 7 * x₀) := by
      rw [hz_eq]; linarith
    have hpos1 : 0 < 1 + 7 * x := by linarith
    have hpos2 : 0 < 1 + 7 * x₀ := by linarith
    have hmono : 8 * x * (1 + 7 * x₀) ≤ 8 * x₀ * (1 + 7 * x) := by nlinarith
    have hmul : 8 * x * (1 + 7 * x₀) ≤ (1 - (7 / 8 : ℝ) * z) * (1 + 7 * x) * (1 + 7 * x₀) := by
      calc 8 * x * (1 + 7 * x₀)
          ≤ 8 * x₀ * (1 + 7 * x) := hmono
        _ ≤ (1 - (7 / 8 : ℝ) * z) * (1 + 7 * x₀) * (1 + 7 * x) :=
              mul_le_mul_of_nonneg_right hbase hpos1.le
        _ = (1 - (7 / 8 : ℝ) * z) * (1 + 7 * x) * (1 + 7 * x₀) := by ring
    exact le_of_mul_le_mul_right hmul hpos2
  · have hlt : x₀ < x := lt_of_not_ge hle
    refine le_trans (min_le_right _ _) ?_
    have hfac :
        (1 - (7 / 8 : ℝ) * ((1 - x₀) ^ 2 / 2)) * (1 + 7 * x) -
          (8 * x - 7 * ((1 - x₀) ^ 2 / 2) + (7 / 2 : ℝ) * (1 - x) ^ 2) =
        (1 - x) * ((7 * x₀ - 3) ^ 2 / 16 + (7 / 2 : ℝ) * (x - x₀)) := by
      ring
    rw [hz_eq]
    have hnonneg :
        0 ≤ (1 - x) * ((7 * x₀ - 3) ^ 2 / 16 + (7 / 2 : ℝ) * (x - x₀)) := by
      apply mul_nonneg
      · linarith
      · have h1 : 0 ≤ (7 * x₀ - 3) ^ 2 / 16 := by positivity
        linarith
    linarith

end ConstantsAndAlgebra

section GraphBoundsAndPart1

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Handshaking identity on the neighborhood-induced subgraph `F[N_F(v)]`. -/
private lemma twice_card_induce_neighbor_edges (F : SimpleGraph V) [DecidableRel F.Adj] (v : V) :
    2 * (F.induce {u : V | F.Adj v u}).edgeFinset.card =
      ∑ a ∈ F.neighborFinset v, (F.neighborFinset a ∩ F.neighborFinset v).card := by
  let H := F.induce {u : V | F.Adj v u}
  have hhand := H.sum_degrees_eq_twice_card_edges
  rw [← hhand]
  have hdeg_eq : ∀ a : {u : V // F.Adj v u},
      H.degree a = (F.neighborFinset a.1 ∩ F.neighborFinset v).card := by
    intro a
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hmap :
        (H.neighborFinset a).map ⟨Subtype.val, Subtype.val_injective⟩ =
          F.neighborFinset a.1 ∩ F.neighborFinset v := by
      ext b
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk, SimpleGraph.mem_neighborFinset,
        Finset.mem_inter, H, SimpleGraph.induce_adj]
      constructor
      · rintro ⟨⟨x, hx⟩, hax, rfl⟩
        exact ⟨hax, hx⟩
      · rintro ⟨hab, hvb⟩
        exact ⟨⟨b, hvb⟩, hab, rfl⟩
    rw [← hmap, Finset.card_map]
  simp_rw [hdeg_eq]
  refine Finset.sum_bij (fun a _ => a.1) ?_ ?_ ?_ ?_
  · intro a _
    exact (F.mem_neighborFinset v a.1).mpr a.2
  · intro a₁ _ a₂ _ h
    exact Subtype.ext h
  · intro b hb
    exact ⟨⟨b, (F.mem_neighborFinset v b).mp hb⟩, Finset.mem_univ _, rfl⟩
  · intro _ _; rfl

private lemma twice_card_induce_neighbor_edges_le (F : SimpleGraph V) [DecidableRel F.Adj] (v : V) :
    2 * (F.induce {u : V | F.Adj v u}).edgeFinset.card ≤ F.degree v * (F.degree v - 1) := by
  rw [twice_card_induce_neighbor_edges]
  calc
    ∑ a ∈ F.neighborFinset v, (F.neighborFinset a ∩ F.neighborFinset v).card
        ≤ ∑ a ∈ F.neighborFinset v, ((F.neighborFinset v).erase a).card := by
          refine Finset.sum_le_sum fun a _ => Finset.card_le_card fun b hb => ?_
          rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hb
          rw [Finset.mem_erase]
          exact ⟨(F.ne_of_adj hb.1).symm, hb.2⟩
    _ = ∑ _a ∈ F.neighborFinset v, (F.degree v - 1) := by
          refine Finset.sum_congr rfl fun a ha => ?_
          rw [Finset.card_erase_of_mem ha, SimpleGraph.card_neighborFinset_eq_degree]
    _ = F.degree v * (F.degree v - 1) := by
          rw [Finset.sum_const, smul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree]

lemma zDensity_bounds (F : SimpleGraph V) [DecidableRel F.Adj] (Δ : ℕ) (hΔ : 1 ≤ Δ)
    (hdeg : ∀ v, F.degree v ≤ Δ) (v : V) :
    0 ≤ zDensity F Δ v ∧ zDensity F Δ v < 1 / 2 := by
  unfold zDensity
  have hΔpos : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr (by omega)
  constructor
  · positivity
  · rw [div_lt_div_iff₀ (sq_pos_of_pos hΔpos) two_pos]
    have hnat : 2 * (F.induce {u : V | F.Adj v u}).edgeFinset.card < Δ ^ 2 := by
      have h1 := twice_card_induce_neighbor_edges_le F v
      have hd := hdeg v
      by_cases h0 : F.degree v = 0
      · rw [h0] at h1
        have : 0 < Δ ^ 2 := by nlinarith
        omega
      · have hlt : F.degree v * (F.degree v - 1) < F.degree v * F.degree v :=
          Nat.mul_lt_mul_of_pos_left (Nat.sub_lt (Nat.pos_of_ne_zero h0) one_pos)
            (Nat.pos_of_ne_zero h0)
        have hle : F.degree v * F.degree v ≤ Δ ^ 2 := by
          rw [sq]; exact Nat.mul_le_mul hd hd
        omega
    have hcast : ((2 * (F.induce {u : V | F.Adj v u}).edgeFinset.card : ℕ) : ℝ) < ((Δ ^ 2 : ℕ) : ℝ) :=
      Nat.cast_lt.mpr hnat
    push_cast at hcast
    linarith

lemma zDensity_eq_zero_of_deg_le_one (F : SimpleGraph V) [DecidableRel F.Adj] (Δ : ℕ)
    {v : V} (hv : F.degree v ≤ 1) :
    zDensity F Δ v = 0 := by
  have h1 := twice_card_induce_neighbor_edges_le F v
  have h2 : F.degree v * (F.degree v - 1) = 0 := by
    have : F.degree v - 1 = 0 := by omega
    rw [this, mul_zero]
  have h0 : (F.induce {u : V | F.Adj v u}).edgeFinset.card = 0 := by omega
  unfold zDensity
  simp [h0]

lemma Rfactor_bounds (F : SimpleGraph V) [DecidableRel F.Adj] (Δ : ℕ) (hΔ : 1 ≤ Δ)
    (hdeg : ∀ v, F.degree v ≤ Δ) (v : V) :
    9 / 16 < Rfactor F Δ v ∧ Rfactor F Δ v ≤ 1 := by
  have ⟨hz0, hz1⟩ := zDensity_bounds F Δ hΔ hdeg v
  unfold Rfactor
  constructor <;> linarith

lemma Λcap_bounds (F : SimpleGraph V) [DecidableRel F.Adj] (Δ : ℕ) (hΔ : 1 ≤ Δ)
    (hdeg : ∀ v, F.degree v ≤ Δ) (v : V) :
    γ₀ / (Δ : ℝ) ≤ Λcap F Δ v ∧ Λcap F Δ v < 5 / (Δ : ℝ) := by
  have ⟨hRlo, hRhi⟩ := Rfactor_bounds F Δ hΔ hdeg v
  have hRpos : 0 < Rfactor F Δ v := by linarith
  have hΔpos : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr (by omega)
  unfold Λcap
  constructor
  · rw [div_le_div_iff₀ hΔpos (mul_pos hRpos hΔpos)]
    have hγ : 0 < γ₀ := gamma0_pos
    have hmul : Rfactor F Δ v * (Δ : ℝ) ≤ 1 * (Δ : ℝ) :=
      mul_le_mul_of_nonneg_right hRhi hΔpos.le
    nlinarith
  · rw [div_lt_div_iff₀ (mul_pos hRpos hΔpos) hΔpos]
    have hγ : γ₀ = 679 / 250 := rfl
    rw [hγ]
    nlinarith

/-- Sum of degrees inside `ws.toFinset` equals twice the count of backward edges along `ws`. -/
private lemma sum_edges_in_list (F : SimpleGraph V) [DecidableRel F.Adj]
    (ws : List V) (hnd : ws.Nodup) :
    ∑ a ∈ ws.toFinset, (F.neighborFinset a ∩ ws.toFinset).card =
      2 * ∑ i : Fin ws.length, (F.neighborFinset (ws.get i) ∩ (ws.take i.1).toFinset).card := by
  have hsum_list : ∀ f : V → ℕ, ∑ a ∈ ws.toFinset, f a = ∑ i : Fin ws.length, f (ws.get i) := by
    intro f
    refine Finset.sum_bij (fun a ha => ⟨ws.idxOf a, List.idxOf_lt_length_of_mem (List.mem_toFinset.mp ha)⟩)
      ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a₁ ha₁ a₂ ha₂ h
      have h' : ws.idxOf a₁ = ws.idxOf a₂ := congrArg Fin.val h
      have h1 : ws[ws.idxOf a₁]'(List.idxOf_lt_length_of_mem (List.mem_toFinset.mp ha₁)) = a₁ :=
        List.getElem_idxOf _
      have h2 : ws[ws.idxOf a₂]'(List.idxOf_lt_length_of_mem (List.mem_toFinset.mp ha₂)) = a₂ :=
        List.getElem_idxOf _
      rw [← h1, ← h2]
      simp [h']
    · intro i _
      refine ⟨ws.get i, List.mem_toFinset.mpr (List.get_mem ws i), ?_⟩
      ext
      simpa using List.Nodup.idxOf_getElem hnd i.1 i.2
    · intro a ha
      have hget : ws.get ⟨ws.idxOf a, List.idxOf_lt_length_of_mem (List.mem_toFinset.mp ha)⟩ = a :=
        List.getElem_idxOf _
      rw [hget]
  have hcard_all : ∀ i : Fin ws.length,
      (F.neighborFinset (ws.get i) ∩ ws.toFinset).card =
        ∑ j : Fin ws.length, if F.Adj (ws.get i) (ws.get j) then 1 else 0 := by
    intro i
    have hfilt : (ws.toFinset).filter (fun b => F.Adj (ws.get i) b) =
        F.neighborFinset (ws.get i) ∩ ws.toFinset := by
      ext b; simp [SimpleGraph.mem_neighborFinset, and_comm]
    rw [← hfilt, Finset.card_eq_sum_ones, Finset.sum_filter, hsum_list]
  have hcard_take : ∀ i : Fin ws.length,
      (F.neighborFinset (ws.get i) ∩ (ws.take i.1).toFinset).card =
        ∑ j : Fin ws.length, if j.1 < i.1 ∧ F.Adj (ws.get i) (ws.get j) then 1 else 0 := by
    intro i
    have hfilt : (ws.toFinset).filter (fun b => b ∈ (ws.take i.1).toFinset ∧ F.Adj (ws.get i) b) =
        F.neighborFinset (ws.get i) ∩ (ws.take i.1).toFinset := by
      ext b
      simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_inter,
        SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨_, hbt, hab⟩; exact ⟨hab, hbt⟩
      · rintro ⟨hab, hbt⟩; exact ⟨List.mem_of_mem_take hbt, hbt, hab⟩
    rw [← hfilt, Finset.card_eq_sum_ones, Finset.sum_filter, hsum_list]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hmem_iff : ws.get j ∈ (ws.take i.1).toFinset ↔ j.1 < i.1 := by
      rw [List.mem_toFinset, List.mem_iff_getElem]
      constructor
      · rintro ⟨k, hk, hget⟩
        have hk' : k < i.1 := by
          have := List.length_take_le i.1 ws; omega
        have hklt : k < ws.length := by omega
        have hget' : ws[k]'hklt = ws[j.1]'j.2 := by
          simpa [List.getElem_take] using hget
        have hkj : k = j.1 := (List.Nodup.getElem_inj_iff hnd).mp hget'
        omega
      · intro hlt
        refine ⟨j.1, ?_, ?_⟩
        · rw [List.length_take]; omega
        · simp [List.getElem_take]
    exact if_congr (and_congr_left' hmem_iff) rfl rfl
  rw [hsum_list]
  simp_rw [hcard_all, hcard_take]
  have hsplit : ∀ i j : Fin ws.length,
      (if F.Adj (ws.get i) (ws.get j) then (1 : ℕ) else 0) =
      (if j.1 < i.1 ∧ F.Adj (ws.get i) (ws.get j) then 1 else 0) +
      (if i.1 < j.1 ∧ F.Adj (ws.get i) (ws.get j) then 1 else 0) := by
    intro i j
    by_cases hadj : F.Adj (ws.get i) (ws.get j)
    · have hne : i.1 ≠ j.1 := by
        intro heq
        have : ws.get i = ws.get j := by
          have : i = j := Fin.ext heq; rw [this]
        rw [this] at hadj
        exact F.loopless.irrefl _ hadj
      rcases lt_or_gt_of_ne hne with h | h
      · rw [if_pos hadj, if_neg (fun hc => Nat.not_lt_of_gt h hc.1), if_pos ⟨h, hadj⟩, zero_add]
      · rw [if_pos hadj, if_pos ⟨h, hadj⟩, if_neg (fun hc => Nat.not_lt_of_gt h hc.1), add_zero]
    · rw [if_neg hadj, if_neg (fun hc => hadj hc.2), if_neg (fun hc => hadj hc.2), add_zero]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hsymm :
      ∑ i : Fin ws.length, ∑ j : Fin ws.length,
        (if i.1 < j.1 ∧ F.Adj (ws.get i) (ws.get j) then (1 : ℕ) else 0) =
      ∑ i : Fin ws.length, ∑ j : Fin ws.length,
        (if j.1 < i.1 ∧ F.Adj (ws.get i) (ws.get j) then (1 : ℕ) else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    exact if_congr (and_congr_right' (F.adj_comm (ws.get j) (ws.get i))) rfl rfl
  rw [hsymm, two_mul]

private lemma sum_cross_edges_symm (F : SimpleGraph V) [DecidableRel F.Adj] (K D : Finset V) :
    ∑ a ∈ K, (F.neighborFinset a ∩ D).card = ∑ b ∈ D, (F.neighborFinset b ∩ K).card := by
  have h1 : ∀ (A B : Finset V),
      ∑ a ∈ A, (F.neighborFinset a ∩ B).card =
        ∑ a ∈ A, ∑ b ∈ B, if F.Adj a b then 1 else 0 := by
    intro A B
    refine Finset.sum_congr rfl fun a _ => ?_
    have hfilt : B.filter (fun b => F.Adj a b) = F.neighborFinset a ∩ B := by
      ext b; simp [SimpleGraph.mem_neighborFinset, and_comm]
    rw [← hfilt, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [h1 K D, h1 D K, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  exact if_congr (F.adj_comm a b) rfl rfl

/-- **Theorem 2.2(1)**: One-step affine-weighted SAW contraction on padded graphs. -/
theorem affine_one_step_bound
    (F : SimpleGraph V) [DecidableRel F.Adj] (Δ : ℕ) (hΔ : 1 ≤ Δ)
    (hdeg : ∀ v, F.degree v ≤ Δ)
    (hpad : ∀ v, 2 ≤ F.degree v → F.degree v = Δ)
    (U : Finset V) (v : V) (_hv : v ∈ U)
    (ws : List V) (hnd : ws.Nodup)
    (hws : ws.toFinset = F.neighborFinset v ∩ U) :
    let U_i : Fin ws.length → Finset V := fun i => U \ insert v (ws.take i.1).toFinset
    let x_i : Fin ws.length → ℝ := fun i =>
      ((F.neighborFinset (ws.get i) ∩ U_i i).card : ℝ) / (Δ : ℝ)
    ∑ i : Fin ws.length, hWeight (x_i i) ≤
      (Δ : ℝ) * Rfactor F Δ v * hWeight ((ws.length : ℝ) / (Δ : ℝ)) := by
  intro U_i x_i
  have hΔpos : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlen_card : ws.length = (F.neighborFinset v ∩ U).card := by
    rw [← hws, List.toFinset_card_of_nodup hnd]
  have hlen_le_deg : ws.length ≤ F.degree v := by
    rw [hlen_card, ← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_le_card Finset.inter_subset_left
  have hlen_le : ws.length ≤ Δ := le_trans hlen_le_deg (hdeg v)
  have hx_nonneg : 0 ≤ (ws.length : ℝ) / (Δ : ℝ) := by positivity
  have hx_le_one : (ws.length : ℝ) / (Δ : ℝ) ≤ 1 := by
    rw [div_le_one hΔpos]; exact Nat.cast_le.mpr hlen_le
  have hxi_le_one : ∀ i : Fin ws.length, x_i i ≤ 1 := by
    intro i
    show ((F.neighborFinset (ws.get i) ∩ U_i i).card : ℝ) / (Δ : ℝ) ≤ 1
    rw [div_le_one hΔpos]
    exact Nat.cast_le.mpr (le_trans (Finset.card_le_card Finset.inter_subset_left)
      (by rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg _))
  -- Case 1: degree of v is at most 1 (isolated or pendant vertex)
  by_cases hdeg2 : 2 ≤ F.degree v
  swap
  · have hdeg1 : F.degree v ≤ 1 := by omega
    have hR1 : Rfactor F Δ v = 1 := by
      unfold Rfactor
      rw [zDensity_eq_zero_of_deg_le_one F Δ hdeg1]; ring
    rw [hR1, mul_one]
    have hsum_le : ∑ i : Fin ws.length, hWeight (x_i i) ≤ (ws.length : ℝ) := by
      calc ∑ i : Fin ws.length, hWeight (x_i i)
          ≤ ∑ _i : Fin ws.length, (1 : ℝ) := Finset.sum_le_sum fun i _ => hWeight_le_one (hxi_le_one i)
        _ = (ws.length : ℝ) := by simp
    have hx_le_h : (ws.length : ℝ) / (Δ : ℝ) ≤ hWeight ((ws.length : ℝ) / (Δ : ℝ)) := by
      unfold hWeight; linarith
    calc ∑ i : Fin ws.length, hWeight (x_i i)
        ≤ (ws.length : ℝ) := hsum_le
      _ = (Δ : ℝ) * ((ws.length : ℝ) / (Δ : ℝ)) := by field_simp
      _ ≤ (Δ : ℝ) * hWeight ((ws.length : ℝ) / (Δ : ℝ)) :=
            mul_le_mul_of_nonneg_left hx_le_h hΔpos.le
  -- Case 2: F.degree v = Δ
  have hdegv : F.degree v = Δ := hpad v hdeg2
  set K : Finset V := ws.toFinset
  set D : Finset V := F.neighborFinset v \ K
  have hK_sub : K ⊆ F.neighborFinset v := by
    rw [show K = F.neighborFinset v ∩ U from hws]; exact Finset.inter_subset_left
  have hKD_union : K ∪ D = F.neighborFinset v := Finset.union_sdiff_of_subset hK_sub
  have hKD_disj : Disjoint K D := Finset.disjoint_sdiff
  have hD_card : D.card = Δ - ws.length := by
    have h1 : (K ∪ D).card = K.card + D.card := Finset.card_union_of_disjoint hKD_disj
    rw [hKD_union, SimpleGraph.card_neighborFinset_eq_degree, hdegv,
      List.toFinset_card_of_nodup hnd] at h1
    omega
  -- Per-step degree bound: |N(w_i) ∩ U_i| + |N(w_i) ∩ D| + |N(w_i) ∩ take i| ≤ Δ
  have hstep_nat : ∀ i : Fin ws.length,
      (F.neighborFinset (ws.get i) ∩ U_i i).card +
      (F.neighborFinset (ws.get i) ∩ D).card +
      (F.neighborFinset (ws.get i) ∩ (ws.take i.1).toFinset).card ≤ Δ := by
    intro i
    let A₁ := F.neighborFinset (ws.get i) ∩ U_i i
    let A₂ := F.neighborFinset (ws.get i) ∩ D
    let A₃ := F.neighborFinset (ws.get i) ∩ (ws.take i.1).toFinset
    have h12 : Disjoint A₁ A₂ := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      have huU : u ∈ U := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hu1).2).1
      have huD := Finset.mem_sdiff.mp (Finset.mem_inter.mp hu2).2
      apply huD.2
      rw [show K = F.neighborFinset v ∩ U from hws]
      exact Finset.mem_inter.mpr ⟨huD.1, huU⟩
    have h13 : Disjoint A₁ A₃ := by
      rw [Finset.disjoint_left]
      intro u hu1 hu3
      have hnot := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hu1).2).2
      apply hnot
      exact Finset.mem_insert_of_mem (Finset.mem_inter.mp hu3).2
    have h23 : Disjoint A₂ A₃ := by
      rw [Finset.disjoint_left]
      intro u hu2 hu3
      have huD := Finset.mem_sdiff.mp (Finset.mem_inter.mp hu2).2
      apply huD.2
      exact List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp (Finset.mem_inter.mp hu3).2))
    have hunion_sub : A₁ ∪ A₂ ∪ A₃ ⊆ F.neighborFinset (ws.get i) := by
      intro u hu
      rcases Finset.mem_union.mp hu with h12u | h3u
      · rcases Finset.mem_union.mp h12u with h1u | h2u
        · exact (Finset.mem_inter.mp h1u).1
        · exact (Finset.mem_inter.mp h2u).1
      · exact (Finset.mem_inter.mp h3u).1
    have hcard_union : (A₁ ∪ A₂ ∪ A₃).card = A₁.card + A₂.card + A₃.card := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨h13, h23⟩),
        Finset.card_union_of_disjoint h12]
    calc A₁.card + A₂.card + A₃.card
        = (A₁ ∪ A₂ ∪ A₃).card := hcard_union.symm
      _ ≤ (F.neighborFinset (ws.get i)).card := Finset.card_le_card hunion_sub
      _ = F.degree (ws.get i) := SimpleGraph.card_neighborFinset_eq_degree _ _
      _ ≤ Δ := hdeg _
  -- Relate neighborhood edges to backward K-edges, K-D edges, and D-edges
  have hedge_decomp :
      2 * (F.induce {u : V | F.Adj v u}).edgeFinset.card ≤
        2 * (∑ i : Fin ws.length, (F.neighborFinset (ws.get i) ∩ (ws.take i.1).toFinset).card) +
        2 * (∑ i : Fin ws.length, (F.neighborFinset (ws.get i) ∩ D).card) +
        D.card ^ 2 := by
    rw [twice_card_induce_neighbor_edges]
    rw [← hKD_union, Finset.sum_union hKD_disj]
    have hsplit_inter : ∀ a : V,
        (F.neighborFinset a ∩ (K ∪ D)).card =
          (F.neighborFinset a ∩ K).card + (F.neighborFinset a ∩ D).card := by
      intro a
      rw [Finset.inter_union_distrib_left]
      exact Finset.card_union_of_disjoint
        (Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hKD_disj)
    simp_rw [hsplit_inter, Finset.sum_add_distrib]
    have hKK : ∑ a ∈ K, (F.neighborFinset a ∩ K).card =
        2 * ∑ i : Fin ws.length, (F.neighborFinset (ws.get i) ∩ (ws.take i.1).toFinset).card :=
      sum_edges_in_list F ws hnd
    have hKD_eq : ∑ a ∈ K, (F.neighborFinset a ∩ D).card =
        ∑ i : Fin ws.length, (F.neighborFinset (ws.get i) ∩ D).card := by
      refine Finset.sum_bij
        (fun a ha => ⟨ws.idxOf a, List.idxOf_lt_length_of_mem (List.mem_toFinset.mp ha)⟩)
        ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a₁ ha₁ a₂ ha₂ h
        have h' : ws.idxOf a₁ = ws.idxOf a₂ := congrArg Fin.val h
        have h1 : ws[ws.idxOf a₁]'(List.idxOf_lt_length_of_mem (List.mem_toFinset.mp ha₁)) = a₁ :=
          List.getElem_idxOf _
        have h2 : ws[ws.idxOf a₂]'(List.idxOf_lt_length_of_mem (List.mem_toFinset.mp ha₂)) = a₂ :=
          List.getElem_idxOf _
        rw [← h1, ← h2]; simp [h']
      · intro i _
        refine ⟨ws.get i, List.mem_toFinset.mpr (List.get_mem ws i), ?_⟩
        ext; simpa using List.Nodup.idxOf_getElem hnd i.1 i.2
      · intro a ha
        have hget : ws.get ⟨ws.idxOf a, List.idxOf_lt_length_of_mem (List.mem_toFinset.mp ha)⟩ = a :=
          List.getElem_idxOf _
        rw [hget]
    have hDK : ∑ b ∈ D, (F.neighborFinset b ∩ K).card =
        ∑ a ∈ K, (F.neighborFinset a ∩ D).card :=
      (sum_cross_edges_symm F K D).symm
    have hDD : ∑ b ∈ D, (F.neighborFinset b ∩ D).card ≤ D.card ^ 2 := by
      calc ∑ b ∈ D, (F.neighborFinset b ∩ D).card
          ≤ ∑ _b ∈ D, D.card := Finset.sum_le_sum fun _ _ => Finset.card_le_card Finset.inter_subset_right
        _ = D.card * D.card := by simp
        _ = D.card ^ 2 := by rw [sq]
    omega
  -- Sum the per-step degree bound
  have hsum_nat :
      (∑ i : Fin ws.length, (F.neighborFinset (ws.get i) ∩ U_i i).card) +
      (∑ i : Fin ws.length, (F.neighborFinset (ws.get i) ∩ D).card) +
      (∑ i : Fin ws.length, (F.neighborFinset (ws.get i) ∩ (ws.take i.1).toFinset).card) ≤
      ws.length * Δ := by
    calc (∑ i : Fin ws.length, (F.neighborFinset (ws.get i) ∩ U_i i).card) +
         (∑ i : Fin ws.length, (F.neighborFinset (ws.get i) ∩ D).card) +
         (∑ i : Fin ws.length, (F.neighborFinset (ws.get i) ∩ (ws.take i.1).toFinset).card)
        = ∑ i : Fin ws.length,
            ((F.neighborFinset (ws.get i) ∩ U_i i).card +
             (F.neighborFinset (ws.get i) ∩ D).card +
             (F.neighborFinset (ws.get i) ∩ (ws.take i.1).toFinset).card) := by
          simp only [Finset.sum_add_distrib]
      _ ≤ ∑ _i : Fin ws.length, Δ := Finset.sum_le_sum fun i _ => hstep_nat i
      _ = ws.length * Δ := by simp
  -- Combine in ℝ to bound ∑ x_i
  set x : ℝ := (ws.length : ℝ) / (Δ : ℝ)
  set z : ℝ := zDensity F Δ v
  have hsum_xi_1 : ∑ i : Fin ws.length, x_i i ≤ (Δ : ℝ) * x := by
    calc ∑ i : Fin ws.length, x_i i
        ≤ ∑ _i : Fin ws.length, (1 : ℝ) := Finset.sum_le_sum fun i _ => hxi_le_one i
      _ = (ws.length : ℝ) := by simp
      _ = (Δ : ℝ) * x := by simp only [x]; field_simp
  have hsum_xi_2 : ∑ i : Fin ws.length, x_i i ≤ (Δ : ℝ) * (x - z + (1 - x) ^ 2 / 2) := by
    have hnat_comb :
        2 * (∑ i : Fin ws.length, (F.neighborFinset (ws.get i) ∩ U_i i).card) +
          2 * (F.induce {u : V | F.Adj v u}).edgeFinset.card ≤
        2 * (ws.length * Δ) + D.card ^ 2 := by
      omega
    have hcast :
        2 * ((∑ i : Fin ws.length, (F.neighborFinset (ws.get i) ∩ U_i i).card : ℕ) : ℝ) +
          2 * ((F.induce {u : V | F.Adj v u}).edgeFinset.card : ℝ) ≤
        2 * ((ws.length : ℝ) * (Δ : ℝ)) + ((D.card : ℝ) ^ 2) := by
      exact_mod_cast hnat_comb
    have hD_real : (D.card : ℝ) = (1 - x) * (Δ : ℝ) := by
      rw [hD_card, Nat.cast_sub hlen_le]
      simp only [x]; field_simp
    have hsum_eq : ∑ i : Fin ws.length, x_i i =
        ((∑ i : Fin ws.length, (F.neighborFinset (ws.get i) ∩ U_i i).card : ℕ) : ℝ) / (Δ : ℝ) := by
      simp only [x_i, ← Finset.sum_div, Nat.cast_sum]
    rw [hsum_eq, ← sub_nonneg]
    have hmul_pos : 0 < 2 * (Δ : ℝ) := by positivity
    rw [← mul_nonneg_iff_left_nonneg_of_pos hmul_pos]
    have hz_def : z * (Δ : ℝ) ^ 2 = ((F.induce {u : V | F.Adj v u}).edgeFinset.card : ℝ) := by
      simp only [z, zDensity]; field_simp
    have hx_def : x * (Δ : ℝ) = (ws.length : ℝ) := by
      simp only [x]; field_simp
    have hcalc :
        ((Δ : ℝ) * (x - z + (1 - x) ^ 2 / 2) -
          ((∑ i : Fin ws.length, (F.neighborFinset (ws.get i) ∩ U_i i).card : ℕ) : ℝ) / (Δ : ℝ)) *
          (2 * (Δ : ℝ)) =
        2 * ((ws.length : ℝ) * (Δ : ℝ)) + ((D.card : ℝ) ^ 2) -
          (2 * ((∑ i : Fin ws.length, (F.neighborFinset (ws.get i) ∩ U_i i).card : ℕ) : ℝ) +
            2 * ((F.induce {u : V | F.Adj v u}).edgeFinset.card : ℝ)) := by
      rw [hD_real, ← hz_def, ← hx_def]
      field_simp
      ring
    rw [hcalc]
    linarith
  -- Apply the scalar inequality
  have hsum_h :
      ∑ i : Fin ws.length, hWeight (x_i i) =
        ((ws.length : ℝ) + 7 * ∑ i : Fin ws.length, x_i i) / 8 := by
    simp only [hWeight, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hbound1 :
      ∑ i : Fin ws.length, hWeight (x_i i) ≤ (Δ : ℝ) * (8 * x) / 8 := by
    rw [hsum_h]
    have hlen_eq : (ws.length : ℝ) = (Δ : ℝ) * x := by simp only [x]; field_simp
    linarith
  have hbound2 :
      ∑ i : Fin ws.length, hWeight (x_i i) ≤
        (Δ : ℝ) * (8 * x - 7 * z + (7 / 2 : ℝ) * (1 - x) ^ 2) / 8 := by
    rw [hsum_h]
    have hlen_eq : (ws.length : ℝ) = (Δ : ℝ) * x := by simp only [x]; field_simp
    linarith
  have hmin :
      ∑ i : Fin ws.length, hWeight (x_i i) ≤
        (Δ : ℝ) * min (8 * x) (8 * x - 7 * z + (7 / 2 : ℝ) * (1 - x) ^ 2) / 8 := by
    rcases min_cases (8 * x) (8 * x - 7 * z + (7 / 2 : ℝ) * (1 - x) ^ 2) with ⟨hm, _⟩ | ⟨hm, _⟩
    · rw [hm]; exact hbound1
    · rw [hm]; exact hbound2
  have ⟨hz0, hz1⟩ := zDensity_bounds F Δ hΔ hdeg v
  have hscal := affine_scalar_ineq hx_nonneg hx_le_one hz0 hz1
  have hrhs :
      (Δ : ℝ) * ((1 - (7 / 8 : ℝ) * z) * (1 + 7 * x)) / 8 =
        (Δ : ℝ) * Rfactor F Δ v * hWeight x := by
    unfold Rfactor hWeight
    change (Δ : ℝ) * ((1 - (7 / 8 : ℝ) * zDensity F Δ v) * (1 + 7 * x)) / 8 = _
    ring
  calc ∑ i : Fin ws.length, hWeight (x_i i)
      ≤ (Δ : ℝ) * min (8 * x) (8 * x - 7 * z + (7 / 2 : ℝ) * (1 - x) ^ 2) / 8 := hmin
    _ ≤ (Δ : ℝ) * ((1 - (7 / 8 : ℝ) * z) * (1 + 7 * x)) / 8 := by
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hscal hΔpos.le) (by norm_num)
    _ = (Δ : ℝ) * Rfactor F Δ v * hWeight x := hrhs

end GraphBoundsAndPart1

section SubsetHardCore

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Independent sets of `F` contained in `S : Finset V`. -/
private def indepSub (F : SimpleGraph V) [DecidableRel F.Adj] (S : Finset V) : Finset (Finset V) :=
  S.powerset.filter (IsIndep F)

private lemma mem_indepSub {F : SimpleGraph V} [DecidableRel F.Adj] {S I : Finset V} :
    I ∈ indepSub F S ↔ I ⊆ S ∧ IsIndep F I := by
  simp [indepSub, Finset.mem_powerset]

private lemma empty_mem_indepSub (F : SimpleGraph V) [DecidableRel F.Adj] (S : Finset V) :
    (∅ : Finset V) ∈ indepSub F S := by
  simp [mem_indepSub, IsIndep]

/-- Subset hard-core partition function `Z_{F[S]}(λ)`. -/
private noncomputable def subZ (F : SimpleGraph V) [DecidableRel F.Adj]
    (S : Finset V) (lam : V → ℝ) : ℝ :=
  ∑ I ∈ indepSub F S, ∏ w ∈ I, lam w

/-- Contribution to `Z_{F[S]}(λ)` from independent sets containing `v`. -/
private noncomputable def subZIn (F : SimpleGraph V) [DecidableRel F.Adj]
    (S : Finset V) (lam : V → ℝ) (v : V) : ℝ :=
  ∑ I ∈ (indepSub F S).filter (fun I => v ∈ I), ∏ w ∈ I, lam w

/-- Contribution to `Z_{F[S]}(λ)` from independent sets avoiding `v`. -/
private noncomputable def subZOut (F : SimpleGraph V) [DecidableRel F.Adj]
    (S : Finset V) (lam : V → ℝ) (v : V) : ℝ :=
  ∑ I ∈ (indepSub F S).filter (fun I => v ∉ I), ∏ w ∈ I, lam w

/-- Occupation odds `T_{F[S]}(v) = Z(v ∈ I) / Z(v ∉ I)`. -/
private noncomputable def occOdds (F : SimpleGraph V) [DecidableRel F.Adj]
    (S : Finset V) (lam : V → ℝ) (v : V) : ℝ :=
  subZIn F S lam v / subZOut F S lam v

/-- Marginal occupation probability `ξ_{F[S]}(v) = T / (1 + T)`. -/
private noncomputable def xiVal (F : SimpleGraph V) [DecidableRel F.Adj]
    (S : Finset V) (lam : V → ℝ) (v : V) : ℝ :=
  occOdds F S lam v / (1 + occOdds F S lam v)

/-- Influence `Ψ_{F[S]}(v → u)` in subset form. -/
private noncomputable def subInf (F : SimpleGraph V) [DecidableRel F.Adj]
    (S : Finset V) (lam : V → ℝ) (v u : V) : ℝ :=
  (∑ I ∈ (indepSub F S).filter (fun I => v ∈ I ∧ u ∈ I), ∏ w ∈ I, lam w) / subZIn F S lam v
  - (∑ I ∈ (indepSub F S).filter (fun I => v ∉ I ∧ u ∈ I), ∏ w ∈ I, lam w) / subZOut F S lam v

/-- Single-site multiplicative activity perturbation `λ_u ↦ λ_u e^t`. -/
private noncomputable def perturb (lam : V → ℝ) (u : V) (t : ℝ) : V → ℝ :=
  Function.update lam u (lam u * Real.exp t)

omit [Fintype V] in
private lemma perturb_zero (lam : V → ℝ) (u : V) : perturb lam u 0 = lam := by
  ext w
  by_cases hw : w = u
  · subst hw; simp [perturb]
  · simp [perturb, hw]

omit [Fintype V] in
private lemma perturb_pos {S : Finset V} {lam : V → ℝ}
    (hlam : ∀ w ∈ S, 0 < lam w) (u : V) (t : ℝ) :
    ∀ w ∈ S, 0 < perturb lam u t w := by
  intro w hw
  by_cases hwu : w = u
  · subst hwu; simp only [perturb, Function.update_self]
    exact mul_pos (hlam w hw) (Real.exp_pos t)
  · simp only [perturb, Function.update_of_ne hwu]
    exact hlam w hw

private lemma subZ_eq_add (F : SimpleGraph V) [DecidableRel F.Adj]
    (S : Finset V) (lam : V → ℝ) (v : V) :
    subZ F S lam = subZIn F S lam v + subZOut F S lam v := by
  unfold subZ subZIn subZOut
  exact (Finset.sum_filter_add_sum_filter_not (indepSub F S) (fun I => v ∈ I) _).symm

private lemma subZOut_eq (F : SimpleGraph V) [DecidableRel F.Adj]
    (S : Finset V) (lam : V → ℝ) (v : V) :
    subZOut F S lam v = subZ F (S.erase v) lam := by
  unfold subZOut subZ
  congr 1
  ext I
  simp only [Finset.mem_filter, mem_indepSub, Finset.subset_erase]
  tauto

private lemma subZIn_eq (F : SimpleGraph V) [DecidableRel F.Adj]
    (S : Finset V) (lam : V → ℝ) {v : V} (hv : v ∈ S) :
    subZIn F S lam v = lam v * subZ F (S \ insert v (F.neighborFinset v)) lam := by
  unfold subZIn subZ
  rw [Finset.mul_sum]
  refine Finset.sum_bij (fun I _ => I.erase v) ?_ ?_ ?_ ?_
  · intro I hI
    simp only [Finset.mem_filter, mem_indepSub] at hI
    rw [mem_indepSub]
    refine ⟨?_, fun a ha b hb => hI.1.2 a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb)⟩
    intro u hu
    rw [Finset.mem_sdiff, Finset.mem_insert, SimpleGraph.mem_neighborFinset]
    refine ⟨hI.1.1 (Finset.mem_of_mem_erase hu), ?_⟩
    rintro (rfl | hvu)
    · exact (Finset.mem_erase.mp hu).1 rfl
    · exact hI.1.2 v hI.2 u (Finset.mem_of_mem_erase hu) hvu
  · intro I₁ hI₁ I₂ hI₂ hEq
    have hv1 : v ∈ I₁ := (Finset.mem_filter.mp hI₁).2
    have hv2 : v ∈ I₂ := (Finset.mem_filter.mp hI₂).2
    rw [← Finset.insert_erase hv1, ← Finset.insert_erase hv2, hEq]
  · intro J hJ
    rw [mem_indepSub] at hJ
    have hvJ : v ∉ J := fun hvJ => by
      have := (Finset.mem_sdiff.mp (hJ.1 hvJ)).2
      exact this (Finset.mem_insert_self v _)
    refine ⟨insert v J, ?_, Finset.erase_insert hvJ⟩
    rw [Finset.mem_filter, mem_indepSub]
    refine ⟨⟨Finset.insert_subset hv (Finset.Subset.trans hJ.1 Finset.sdiff_subset), ?_⟩,
      Finset.mem_insert_self v J⟩
    intro a ha b hb
    rcases Finset.mem_insert.mp ha with rfl | haJ <;>
      rcases Finset.mem_insert.mp hb with rfl | hbJ
    · exact F.loopless.irrefl _
    · intro hab
      have := (Finset.mem_sdiff.mp (hJ.1 hbJ)).2
      exact this (Finset.mem_insert_of_mem ((F.mem_neighborFinset a b).mpr hab))
    · intro hab
      have := (Finset.mem_sdiff.mp (hJ.1 haJ)).2
      exact this (Finset.mem_insert_of_mem ((F.mem_neighborFinset b a).mpr hab.symm))
    · exact hJ.2 a haJ b hbJ
  · intro I hI
    have hvI : v ∈ I := (Finset.mem_filter.mp hI).2
    exact (Finset.mul_prod_erase I lam hvI).symm

private lemma subZ_pos (F : SimpleGraph V) [DecidableRel F.Adj]
    {S : Finset V} {lam : V → ℝ} (hlam : ∀ w ∈ S, 0 < lam w) :
    0 < subZ F S lam := by
  unfold subZ
  have hle : (∏ w ∈ (∅ : Finset V), lam w) ≤ ∑ I ∈ indepSub F S, ∏ w ∈ I, lam w :=
    Finset.single_le_sum (f := fun I => ∏ w ∈ I, lam w)
      (fun I hI => Finset.prod_nonneg fun w hw => (hlam w ((mem_indepSub.mp hI).1 hw)).le)
      (empty_mem_indepSub F S)
  simp only [Finset.prod_empty] at hle
  linarith

private lemma subZOut_pos (F : SimpleGraph V) [DecidableRel F.Adj]
    {S : Finset V} {lam : V → ℝ} (hlam : ∀ w ∈ S, 0 < lam w) (v : V) :
    0 < subZOut F S lam v := by
  rw [subZOut_eq]
  exact subZ_pos F fun w hw => hlam w (Finset.mem_of_mem_erase hw)

private lemma subZIn_pos (F : SimpleGraph V) [DecidableRel F.Adj]
    {S : Finset V} {lam : V → ℝ} (hlam : ∀ w ∈ S, 0 < lam w) {v : V} (hv : v ∈ S) :
    0 < subZIn F S lam v := by
  rw [subZIn_eq F S lam hv]
  exact mul_pos (hlam v hv) (subZ_pos F fun w hw => hlam w (Finset.mem_sdiff.mp hw).1)

private lemma occOdds_pos (F : SimpleGraph V) [DecidableRel F.Adj]
    {S : Finset V} {lam : V → ℝ} (hlam : ∀ w ∈ S, 0 < lam w) {v : V} (hv : v ∈ S) :
    0 < occOdds F S lam v :=
  div_pos (subZIn_pos F hlam hv) (subZOut_pos F hlam v)

private lemma xiVal_pos (F : SimpleGraph V) [DecidableRel F.Adj]
    {S : Finset V} {lam : V → ℝ} (hlam : ∀ w ∈ S, 0 < lam w) {v : V} (hv : v ∈ S) :
    0 < xiVal F S lam v := by
  have hT := occOdds_pos F hlam hv
  unfold xiVal
  exact div_pos hT (by linarith)

private lemma xiVal_le_occOdds (F : SimpleGraph V) [DecidableRel F.Adj]
    {S : Finset V} {lam : V → ℝ} (hlam : ∀ w ∈ S, 0 < lam w) {v : V} (hv : v ∈ S) :
    xiVal F S lam v ≤ occOdds F S lam v := by
  have hT := occOdds_pos F hlam hv
  unfold xiVal
  rw [div_le_iff₀ (by linarith)]
  nlinarith

private lemma one_add_occOdds (F : SimpleGraph V) [DecidableRel F.Adj]
    {S : Finset V} {lam : V → ℝ} (hlam : ∀ w ∈ S, 0 < lam w) (v : V) :
    1 + occOdds F S lam v = subZ F S lam / subZ F (S.erase v) lam := by
  unfold occOdds
  have hOutPos := subZOut_pos F hlam v
  rw [← subZOut_eq, subZ_eq_add F S lam v]
  field_simp [hOutPos.ne']
  ring

/-- Helper: `ws.get i` belongs to `S \ insert v (ws.take i.1).toFinset`. -/
private lemma get_mem_step_set (F : SimpleGraph V) [DecidableRel F.Adj]
    {S : Finset V} {v : V} {ws : List V} (hnd : ws.Nodup)
    (hws : ws.toFinset = F.neighborFinset v ∩ S) (i : Fin ws.length) :
    ws.get i ∈ S \ insert v (ws.take i.1).toFinset := by
  have hmem : ws.get i ∈ F.neighborFinset v ∩ S := by
    rw [← hws, List.mem_toFinset]; exact List.get_mem ws i
  rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hmem
  rw [Finset.mem_sdiff, Finset.mem_insert, List.mem_toFinset]
  refine ⟨hmem.2, ?_⟩
  rintro (heq | htake)
  · exact F.loopless.irrefl v (heq ▸ hmem.1)
  · rw [List.mem_iff_getElem] at htake
    rcases htake with ⟨k, hk, hget⟩
    have hk' : k < i.1 := by
      have := List.length_take_le i.1 ws; omega
    have hklt : k < ws.length := by omega
    have hget' : ws[k]'hklt = ws[i.1]'i.2 := by
      simpa [List.getElem_take] using hget
    have hki : k = i.1 := (List.Nodup.getElem_inj_iff hnd).mp hget'
    omega

omit [Fintype V] in
/-- Helper: erasing `ws.get i` advances `S \ insert v (ws.take i).toFinset` by one step. -/
private lemma erase_step_set {S : Finset V} {v : V} {ws : List V} (i : Fin ws.length) :
    (S \ insert v (ws.take i.1).toFinset).erase (ws.get i) =
      S \ insert v (ws.take (i.1 + 1)).toFinset := by
  have htake : ws.take (i.1 + 1) = ws.take i.1 ++ [ws.get i] := by
    exact List.take_succ_eq_append_getElem i.2
  ext u
  simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert, List.mem_toFinset,
    htake, List.mem_append, List.mem_singleton]
  tauto

/-- Deletion recursion for hard-core occupation odds `T_{F[S]}(v)`. -/
private lemma occOdds_recursion (F : SimpleGraph V) [DecidableRel F.Adj]
    {S : Finset V} {lam : V → ℝ} (hlam : ∀ w ∈ S, 0 < lam w)
    {v : V} (hv : v ∈ S) {ws : List V} (_hnd : ws.Nodup)
    (hws : ws.toFinset = F.neighborFinset v ∩ S) :
    occOdds F S lam v =
      lam v * ∏ i : Fin ws.length,
        (1 + occOdds F (S \ insert v (ws.take i.1).toFinset) lam (ws.get i))⁻¹ := by
  let Tset : ℕ → Finset V := fun k => S \ insert v (ws.take k).toFinset
  have hZpos : ∀ k, 0 < subZ F (Tset k) lam := fun k =>
    subZ_pos F fun w hw => hlam w (Finset.mem_sdiff.mp hw).1
  -- Telescoping product of `1 + occOdds`
  have htele : ∀ n (hn : n ≤ ws.length),
      ∏ i : Fin n, (1 + occOdds F (Tset i.1) lam (ws.get ⟨i.1, lt_of_lt_of_le i.2 hn⟩)) =
        subZ F (Tset 0) lam / subZ F (Tset n) lam := by
    intro n
    induction n with
    | zero =>
      intro _
      simp [div_self (hZpos 0).ne']
    | succ k ih =>
      intro hkn
      rw [Fin.prod_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (Nat.le_of_succ_le hkn)]
      have hstep := one_add_occOdds F (S := Tset k)
        (fun w hw => hlam w (Finset.mem_sdiff.mp hw).1)
        (ws.get ⟨k, hkn⟩)
      have herase : (Tset k).erase (ws.get ⟨k, hkn⟩) = Tset (k + 1) :=
        erase_step_set ⟨k, hkn⟩
      rw [hstep, herase]
      have hZk : subZ F (Tset k) lam ≠ 0 := (hZpos k).ne'
      have hZk1 : subZ F (Tset (k + 1)) lam ≠ 0 := (hZpos (k + 1)).ne'
      field_simp [hZk, hZk1]
  have hprod := htele ws.length le_rfl
  have hT0 : Tset 0 = S.erase v := by
    ext u; simp [Tset, Finset.mem_erase, Finset.mem_sdiff, and_comm]
  have hTlen : Tset ws.length = S \ insert v (F.neighborFinset v) := by
    ext u
    simp only [Tset, List.take_length, hws, Finset.mem_sdiff, Finset.mem_insert,
      Finset.mem_inter]
    tauto
  rw [Finset.prod_inv_distrib, hprod, hT0, hTlen, inv_div]
  unfold occOdds
  rw [subZIn_eq F S lam hv, subZOut_eq, mul_div_assoc]

/-- Exponential upper bound `T_{F[S]}(v) ≤ λ_v exp(-∑ ξ_i)` and `T_{F[S]}(v) ≤ λ_v`. -/
private lemma occOdds_le_lam_exp (F : SimpleGraph V) [DecidableRel F.Adj]
    {S : Finset V} {lam : V → ℝ} (hlam : ∀ w ∈ S, 0 < lam w)
    {v : V} (hv : v ∈ S) {ws : List V} (hnd : ws.Nodup)
    (hws : ws.toFinset = F.neighborFinset v ∩ S) :
    occOdds F S lam v ≤
      lam v * Real.exp (- ∑ i : Fin ws.length,
        xiVal F (S \ insert v (ws.take i.1).toFinset) lam (ws.get i)) := by
  rw [occOdds_recursion F hlam hv hnd hws, ← Finset.sum_neg_distrib, Real.exp_sum]
  refine mul_le_mul_of_nonneg_left ?_ (hlam v hv).le
  refine Finset.prod_le_prod (fun i _ => ?_) (fun i _ => ?_)
  · have hmem := get_mem_step_set F hnd hws i
    have hT := occOdds_pos F (fun w hw => hlam w (Finset.mem_sdiff.mp hw).1) hmem
    exact inv_nonneg.mpr (by linarith)
  · have hmem := get_mem_step_set F hnd hws i
    have hT := occOdds_pos F (fun w hw => hlam w (Finset.mem_sdiff.mp hw).1) hmem
    set T := occOdds F (S \ insert v (ws.take i.1).toFinset) lam (ws.get i)
    have h1 : (1 + T)⁻¹ = -(T / (1 + T)) + 1 := by
      field_simp [show (1 + T : ℝ) ≠ 0 by linarith]; ring
    have h2 : -(T / (1 + T)) + 1 ≤ Real.exp (-(T / (1 + T))) := Real.add_one_le_exp _
    rw [← h1] at h2
    exact h2

private lemma occOdds_le_lam (F : SimpleGraph V) [DecidableRel F.Adj]
    {S : Finset V} {lam : V → ℝ} (hlam : ∀ w ∈ S, 0 < lam w)
    {v : V} (hv : v ∈ S) :
    occOdds F S lam v ≤ lam v := by
  let ws := (F.neighborFinset v ∩ S).toList
  have hnd : ws.Nodup := Finset.nodup_toList _
  have hws : ws.toFinset = F.neighborFinset v ∩ S := Finset.toList_toFinset _
  have h1 := occOdds_le_lam_exp F hlam hv hnd hws
  have hsum_nonneg : 0 ≤ ∑ i : Fin ws.length,
      xiVal F (S \ insert v (ws.take i.1).toFinset) lam (ws.get i) :=
    Finset.sum_nonneg fun i _ =>
      (xiVal_pos F (fun w hw => hlam w (Finset.mem_sdiff.mp hw).1)
        (get_mem_step_set F hnd hws i)).le
  have hexp_le : Real.exp (- ∑ i : Fin ws.length,
      xiVal F (S \ insert v (ws.take i.1).toFinset) lam (ws.get i)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith)
  calc occOdds F S lam v
      ≤ lam v * Real.exp (- ∑ i : Fin ws.length,
          xiVal F (S \ insert v (ws.take i.1).toFinset) lam (ws.get i)) := h1
    _ ≤ lam v * 1 := mul_le_mul_of_nonneg_left hexp_le (hlam v hv).le
    _ = lam v := mul_one _

/-- 1D derivative of any filtered subset partition function under `λ_u ↦ λ_u e^t` at `t = 0`. -/
private lemma hasDerivAt_subZ_filter (F : SimpleGraph V) [DecidableRel F.Adj]
    (S : Finset V) (lam : V → ℝ) (u : V) (P : Finset V → Prop) [DecidablePred P] :
    HasDerivAt
      (fun t => ∑ I ∈ (indepSub F S).filter P, ∏ w ∈ I, perturb lam u t w)
      (∑ I ∈ (indepSub F S).filter (fun I => P I ∧ u ∈ I), ∏ w ∈ I, lam w)
      0 := by
  have hterm : ∀ I ∈ (indepSub F S).filter P,
      HasDerivAt (fun t => ∏ w ∈ I, perturb lam u t w)
        (if u ∈ I then ∏ w ∈ I, lam w else 0) 0 := by
    intro I _
    by_cases hu : u ∈ I
    · simp only [hu, ↓reduceIte]
      have hfun : (fun t => ∏ w ∈ I, perturb lam u t w) =
          (fun t => (∏ w ∈ I, lam w) * Real.exp t) := by
        ext t
        rw [← Finset.mul_prod_erase I (perturb lam u t) hu,
          ← Finset.mul_prod_erase I lam hu]
        simp only [perturb, Function.update_self]
        have hrest : ∏ w ∈ I.erase u, Function.update lam u (lam u * Real.exp t) w =
            ∏ w ∈ I.erase u, lam w :=
          Finset.prod_congr rfl fun w hw => Function.update_of_ne (Finset.mem_erase.mp hw).1 _ _
        rw [hrest]; ring
      rw [hfun]
      simpa using (Real.hasDerivAt_exp 0).const_mul (∏ w ∈ I, lam w)
    · simp only [hu, ↓reduceIte]
      have hfun : (fun t => ∏ w ∈ I, perturb lam u t w) = fun _ => ∏ w ∈ I, lam w := by
        ext t
        refine Finset.prod_congr rfl fun w hw => ?_
        simp only [perturb]
        exact Function.update_of_ne (fun (heq : w = u) => hu (heq ▸ hw)) _ _
      rw [hfun]
      exact hasDerivAt_const 0 _
  have hsum := HasDerivAt.fun_sum hterm
  have hval :
      ∑ I ∈ (indepSub F S).filter P, (if u ∈ I then ∏ w ∈ I, lam w else 0) =
      ∑ I ∈ (indepSub F S).filter (fun I => P I ∧ u ∈ I), ∏ w ∈ I, lam w := by
    rw [← Finset.sum_filter, Finset.filter_filter]
  simpa [hval] using hsum

/-- 1D derivative of `log T_{F[S]}(v)` with respect to `log λ_u` at `t = 0` equals `subInf`. -/
private lemma hasDerivAt_log_occOdds (F : SimpleGraph V) [DecidableRel F.Adj]
    {S : Finset V} {lam : V → ℝ} (hlam : ∀ w ∈ S, 0 < lam w)
    {v : V} (hv : v ∈ S) (u : V) :
    HasDerivAt (fun t => Real.log (occOdds F S (perturb lam u t) v))
      (subInf F S lam v u) 0 := by
  have hIn := hasDerivAt_subZ_filter F S lam u (fun I => v ∈ I)
  have hOut := hasDerivAt_subZ_filter F S lam u (fun I => v ∉ I)
  have hInPos : subZIn F S (perturb lam u 0) v ≠ 0 := by
    rw [perturb_zero]; exact (subZIn_pos F hlam hv).ne'
  have hOutPos : subZOut F S (perturb lam u 0) v ≠ 0 := by
    rw [perturb_zero]; exact (subZOut_pos F hlam v).ne'
  have hlogIn := hIn.log hInPos
  have hlogOut := hOut.log hOutPos
  have hsub := hlogIn.fun_sub hlogOut
  have hfun : (fun t => Real.log (occOdds F S (perturb lam u t) v)) =
      fun t => Real.log (subZIn F S (perturb lam u t) v) -
        Real.log (subZOut F S (perturb lam u t) v) := by
    ext t
    have hlamt := perturb_pos hlam u t
    unfold occOdds
    exact Real.log_div (subZIn_pos F hlamt hv).ne' (subZOut_pos F hlamt v).ne'
  rw [hfun]
  rw [perturb_zero] at hsub
  exact hsub

/-- Chain-rule recursion for `subInf` along a neighbor deletion ordering `ws`. -/
private lemma subInf_recursion (F : SimpleGraph V) [DecidableRel F.Adj]
    {S : Finset V} {lam : V → ℝ} (hlam : ∀ w ∈ S, 0 < lam w)
    {v : V} (hv : v ∈ S) {u : V} (huv : u ≠ v)
    {ws : List V} (hnd : ws.Nodup) (hws : ws.toFinset = F.neighborFinset v ∩ S) :
    subInf F S lam v u =
      - ∑ i : Fin ws.length,
          xiVal F (S \ insert v (ws.take i.1).toFinset) lam (ws.get i) *
          subInf F (S \ insert v (ws.take i.1).toFinset) lam (ws.get i) u := by
  have hLHS := hasDerivAt_log_occOdds F hlam hv u
  -- Derivative of each `log (1 + T_i(t))` term
  have hterm : ∀ i : Fin ws.length,
      HasDerivAt
        (fun t => Real.log (1 + occOdds F (S \ insert v (ws.take i.1).toFinset) (perturb lam u t) (ws.get i)))
        (xiVal F (S \ insert v (ws.take i.1).toFinset) lam (ws.get i) *
          subInf F (S \ insert v (ws.take i.1).toFinset) lam (ws.get i) u)
        0 := by
    intro i
    let Si := S \ insert v (ws.take i.1).toFinset
    let wi := ws.get i
    have hmem : wi ∈ Si := get_mem_step_set F hnd hws i
    have hlami : ∀ w ∈ Si, 0 < lam w := fun w hw => hlam w (Finset.mem_sdiff.mp hw).1
    have hlogT : HasDerivAt (fun t => Real.log (occOdds F Si (perturb lam u t) wi))
        (subInf F Si lam wi u) 0 :=
      hasDerivAt_log_occOdds F hlami hmem u
    have hT : HasDerivAt (fun t => occOdds F Si (perturb lam u t) wi)
        (occOdds F Si lam wi * subInf F Si lam wi u) 0 := by
      have hexp := hlogT.exp
      have hfun : (fun t => Real.exp (Real.log (occOdds F Si (perturb lam u t) wi))) =
          fun t => occOdds F Si (perturb lam u t) wi := by
        ext t
        exact Real.exp_log (occOdds_pos F (perturb_pos hlami u t) hmem)
      rw [hfun] at hexp
      have h0 : Real.exp (Real.log (occOdds F Si (perturb lam u 0) wi)) = occOdds F Si lam wi := by
        rw [perturb_zero, Real.exp_log (occOdds_pos F hlami hmem)]
      rw [h0] at hexp
      exact hexp
    have h1T : HasDerivAt (fun t => 1 + occOdds F Si (perturb lam u t) wi)
        (occOdds F Si lam wi * subInf F Si lam wi u) 0 := by
      have h := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add hT
      simpa only [zero_add] using h
    have h1Tne : (1 + occOdds F Si (perturb lam u 0) wi) ≠ 0 := by
      rw [perturb_zero]; linarith [occOdds_pos F hlami hmem]
    have hlog1T := h1T.log h1Tne
    have hderiv_eq :
        occOdds F Si lam wi * subInf F Si lam wi u / (1 + occOdds F Si (perturb lam u 0) wi) =
        xiVal F Si lam wi * subInf F Si lam wi u := by
      rw [perturb_zero]; unfold xiVal; ring
    rw [hderiv_eq] at hlog1T
    exact hlog1T
  -- Derivative of `log (perturb lam u t v) - ∑ log (1 + T_i(t))`
  have hconst_lam : HasDerivAt (fun t => Real.log (perturb lam u t v)) 0 0 := by
    have hfun : (fun t => Real.log (perturb lam u t v)) = fun _ => Real.log (lam v) := by
      ext t; simp [perturb, huv.symm]
    rw [hfun]
    exact hasDerivAt_const 0 _
  have hRHS :
      HasDerivAt
        (fun t => Real.log (perturb lam u t v) -
          ∑ i : Fin ws.length,
            Real.log (1 + occOdds F (S \ insert v (ws.take i.1).toFinset) (perturb lam u t) (ws.get i)))
        (- ∑ i : Fin ws.length,
            xiVal F (S \ insert v (ws.take i.1).toFinset) lam (ws.get i) *
            subInf F (S \ insert v (ws.take i.1).toFinset) lam (ws.get i) u)
        0 := by
    have h := hconst_lam.fun_sub (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hterm i)
    simpa only [zero_sub] using h
  -- The two functions agree everywhere on ℝ
  have hfun_eq :
      (fun t => Real.log (occOdds F S (perturb lam u t) v)) =
      (fun t => Real.log (perturb lam u t v) -
        ∑ i : Fin ws.length,
          Real.log (1 + occOdds F (S \ insert v (ws.take i.1).toFinset) (perturb lam u t) (ws.get i))) := by
    ext t
    have hlamt := perturb_pos hlam u t
    rw [occOdds_recursion F hlamt hv hnd hws]
    have hprod_ne :
        (∏ i : Fin ws.length,
          (1 + occOdds F (S \ insert v (ws.take i.1).toFinset) (perturb lam u t) (ws.get i))⁻¹) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
      have hmem := get_mem_step_set F hnd hws i
      have hTi := occOdds_pos F (fun w hw => hlamt w (Finset.mem_sdiff.mp hw).1) hmem
      exact inv_ne_zero (by linarith)
    rw [Real.log_mul (hlamt v hv).ne' hprod_ne, Finset.prod_inv_distrib, Real.log_inv]
    rw [Real.log_prod fun i _ => by
      have hmem := get_mem_step_set F hnd hws i
      have hTi := occOdds_pos F (fun w hw => hlamt w (Finset.mem_sdiff.mp hw).1) hmem
      linarith]
    ring
  rw [hfun_eq] at hLHS
  exact hLHS.unique hRHS

private lemma subInf_self (F : SimpleGraph V) [DecidableRel F.Adj]
    {S : Finset V} {lam : V → ℝ} (hlam : ∀ w ∈ S, 0 < lam w) {v : V} (hv : v ∈ S) :
    subInf F S lam v v = 1 := by
  unfold subInf
  have h1 : (indepSub F S).filter (fun I => v ∈ I ∧ v ∈ I) =
      (indepSub F S).filter (fun I => v ∈ I) := by
    ext I; simp
  have h2 : (indepSub F S).filter (fun I => v ∉ I ∧ v ∈ I) = ∅ := by
    ext I; simp
  rw [h1, h2, Finset.sum_empty, zero_div, sub_zero]
  exact div_self (subZIn_pos F hlam hv).ne'

private lemma subInf_eq_zero_of_not_mem (F : SimpleGraph V) [DecidableRel F.Adj]
    {S : Finset V} (lam : V → ℝ) (v : V) {u : V} (hu : u ∉ S) :
    subInf F S lam v u = 0 := by
  unfold subInf
  have h1 : (indepSub F S).filter (fun I => v ∈ I ∧ u ∈ I) = ∅ := by
    ext I; simp only [Finset.mem_filter, mem_indepSub, Finset.notMem_empty, iff_false]
    rintro ⟨⟨hIS, _⟩, _, huI⟩
    exact hu (hIS huI)
  have h2 : (indepSub F S).filter (fun I => v ∉ I ∧ u ∈ I) = ∅ := by
    ext I; simp only [Finset.mem_filter, mem_indepSub, Finset.notMem_empty, iff_false]
    rintro ⟨⟨hIS, _⟩, _, huI⟩
    exact hu (hIS huI)
  simp [h1, h2]

end SubsetHardCore

section CompleteSI

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Total absolute influence row sum from `v` within `S`. -/
private noncomputable def rowSum (F : SimpleGraph V) [DecidableRel F.Adj]
    (S : Finset V) (lam : V → ℝ) (v : V) : ℝ :=
  ∑ u ∈ S.erase v, |subInf F S lam v u|

private lemma rowSum_le_step (F : SimpleGraph V) [DecidableRel F.Adj]
    {S : Finset V} {lam : V → ℝ} (hlam : ∀ w ∈ S, 0 < lam w)
    {v : V} (hv : v ∈ S) {ws : List V} (hnd : ws.Nodup)
    (hws : ws.toFinset = F.neighborFinset v ∩ S) :
    rowSum F S lam v ≤
      ∑ i : Fin ws.length,
        xiVal F (S \ insert v (ws.take i.1).toFinset) lam (ws.get i) *
          (1 + rowSum F (S \ insert v (ws.take i.1).toFinset) lam (ws.get i)) := by
  unfold rowSum
  calc
    ∑ u ∈ S.erase v, |subInf F S lam v u|
        ≤ ∑ u ∈ S.erase v,
            ∑ i : Fin ws.length,
              xiVal F (S \ insert v (ws.take i.1).toFinset) lam (ws.get i) *
                |subInf F (S \ insert v (ws.take i.1).toFinset) lam (ws.get i) u| := by
          refine Finset.sum_le_sum fun u hu => ?_
          have huv : u ≠ v := (Finset.mem_erase.mp hu).1
          rw [subInf_recursion F hlam hv huv hnd hws, abs_neg]
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ => ?_)
          have hmem := get_mem_step_set F hnd hws i
          have hxi := xiVal_pos F (fun w hw => hlam w (Finset.mem_sdiff.mp hw).1) hmem
          rw [abs_mul, abs_of_pos hxi]
    _ = ∑ i : Fin ws.length,
          xiVal F (S \ insert v (ws.take i.1).toFinset) lam (ws.get i) *
            ∑ u ∈ S.erase v, |subInf F (S \ insert v (ws.take i.1).toFinset) lam (ws.get i) u| := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    _ = ∑ i : Fin ws.length,
          xiVal F (S \ insert v (ws.take i.1).toFinset) lam (ws.get i) *
            (1 + ∑ u ∈ (S \ insert v (ws.take i.1).toFinset).erase (ws.get i),
              |subInf F (S \ insert v (ws.take i.1).toFinset) lam (ws.get i) u|) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          congr 1
          let Si := S \ insert v (ws.take i.1).toFinset
          let wi := ws.get i
          have hsub : Si ⊆ S.erase v := by
            intro u hu
            rw [Finset.mem_sdiff, Finset.mem_insert] at hu
            exact Finset.mem_erase.mpr ⟨fun h => hu.2 (Or.inl h), hu.1⟩
          have hsum_sub :
              ∑ u ∈ S.erase v, |subInf F Si lam wi u| = ∑ u ∈ Si, |subInf F Si lam wi u| :=
            (Finset.sum_subset hsub fun u _ hu => by
              rw [subInf_eq_zero_of_not_mem F lam wi hu, abs_zero]).symm
          have hmem : wi ∈ Si := get_mem_step_set F hnd hws i
          have hlami : ∀ w ∈ Si, 0 < lam w := fun w hw => hlam w (Finset.mem_sdiff.mp hw).1
          rw [hsum_sub, ← Finset.add_sum_erase _ _ hmem, subInf_self F hlami hmem, abs_one]

/-- One-step contraction inequality (eq. `eq:one-step-contract`). -/
private lemma one_step_contraction
    (F : SimpleGraph V) [DecidableRel F.Adj] (Δ : ℕ) (hΔ : 1 ≤ Δ)
    (hdeg : ∀ v, F.degree v ≤ Δ)
    (hpad : ∀ v, 2 ≤ F.degree v → F.degree v = Δ)
    {S : Finset V} {lam : V → ℝ}
    (hlam : ∀ w ∈ S, 0 < lam w ∧ lam w ≤ Λcap F Δ w)
    {v : V} (hv : v ∈ S) {ws : List V} (hnd : ws.Nodup)
    (hws : ws.toFinset = F.neighborFinset v ∩ S) :
    ∑ i : Fin ws.length,
      Real.sqrt (xiVal F S lam v *
          xiVal F (S \ insert v (ws.take i.1).toFinset) lam (ws.get i)) *
        Real.sqrt (hWeight (((F.neighborFinset (ws.get i) ∩
            (S \ insert v (ws.take i.1).toFinset)).card : ℝ) / (Δ : ℝ))) ≤
      rhoParam * Real.sqrt (hWeight (((F.neighborFinset v ∩ S).card : ℝ) / (Δ : ℝ))) := by
  have hlam_pos : ∀ w ∈ S, 0 < lam w := fun w hw => (hlam w hw).1
  have hΔpos : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr (by omega)
  let Si : Fin ws.length → Finset V := fun i => S \ insert v (ws.take i.1).toFinset
  let xi_i : Fin ws.length → ℝ := fun i => xiVal F (Si i) lam (ws.get i)
  let x_i : Fin ws.length → ℝ := fun i =>
    ((F.neighborFinset (ws.get i) ∩ Si i).card : ℝ) / (Δ : ℝ)
  have hxi_pos : 0 < xiVal F S lam v := xiVal_pos F hlam_pos hv
  have hxii_pos : ∀ i, 0 < xi_i i := fun i =>
    xiVal_pos F (fun w hw => hlam_pos w (Finset.mem_sdiff.mp hw).1)
      (get_mem_step_set F hnd hws i)
  have hwi_nonneg : ∀ i, 0 ≤ hWeight (x_i i) := fun i => hWeight_nonneg (by positivity)
  set Ξ : ℝ := ∑ i : Fin ws.length, xi_i i
  have hΞ_nonneg : 0 ≤ Ξ := Finset.sum_nonneg fun i _ => (hxii_pos i).le
  -- Pull √(xiVal F S lam v) out and square both sides
  have hLHS_nonneg : 0 ≤ ∑ i : Fin ws.length,
      Real.sqrt (xiVal F S lam v * xi_i i) * Real.sqrt (hWeight (x_i i)) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hRHS_nonneg :
      0 ≤ rhoParam * Real.sqrt (hWeight (((F.neighborFinset v ∩ S).card : ℝ) / (Δ : ℝ))) :=
    mul_nonneg rhoParam_pos.le (Real.sqrt_nonneg _)
  have hsq :
      (∑ i : Fin ws.length, Real.sqrt (xiVal F S lam v * xi_i i) * Real.sqrt (hWeight (x_i i))) ^ 2 ≤
      (rhoParam * Real.sqrt (hWeight (((F.neighborFinset v ∩ S).card : ℝ) / (Δ : ℝ)))) ^ 2 := by
    have hpull :
        ∑ i : Fin ws.length, Real.sqrt (xiVal F S lam v * xi_i i) * Real.sqrt (hWeight (x_i i)) =
        Real.sqrt (xiVal F S lam v) *
          ∑ i : Fin ws.length, Real.sqrt (xi_i i) * Real.sqrt (hWeight (x_i i)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Real.sqrt_mul hxi_pos.le, mul_assoc]
    rw [hpull, mul_pow, Real.sq_sqrt hxi_pos.le]
    -- Cauchy-Schwarz
    have hCS :
        (∑ i : Fin ws.length, Real.sqrt (xi_i i) * Real.sqrt (hWeight (x_i i))) ^ 2 ≤
        Ξ * ∑ i : Fin ws.length, hWeight (x_i i) := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin ws.length))
        (fun i => Real.sqrt (xi_i i)) (fun i => Real.sqrt (hWeight (x_i i)))
      have h1 : ∑ i : Fin ws.length, Real.sqrt (xi_i i) ^ 2 = Ξ :=
        Finset.sum_congr rfl fun i _ => Real.sq_sqrt (hxii_pos i).le
      have h2 : ∑ i : Fin ws.length, Real.sqrt (hWeight (x_i i)) ^ 2 =
          ∑ i : Fin ws.length, hWeight (x_i i) :=
        Finset.sum_congr rfl fun i _ => Real.sq_sqrt (hwi_nonneg i)
      simpa [h1, h2] using h
    -- Exponential bound on xiVal F S lam v
    have hxi_ub : xiVal F S lam v ≤ Λcap F Δ v * Real.exp (-Ξ) := by
      calc xiVal F S lam v
          ≤ occOdds F S lam v := xiVal_le_occOdds F hlam_pos hv
        _ ≤ lam v * Real.exp (-Ξ) := occOdds_le_lam_exp F hlam_pos hv hnd hws
        _ ≤ Λcap F Δ v * Real.exp (-Ξ) :=
              mul_le_mul_of_nonneg_right (hlam v hv).2 (Real.exp_pos _).le
    -- Ξ * exp (-Ξ) ≤ (exp 1)⁻¹
    have hΞ_exp : Ξ * Real.exp (-Ξ) ≤ (Real.exp 1)⁻¹ := by
      have h1 : Ξ ≤ Real.exp (Ξ - 1) := by
        simpa using Real.add_one_le_exp (Ξ - 1)
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-Ξ)).le
      have h3 : Real.exp (Ξ - 1) * Real.exp (-Ξ) = (Real.exp 1)⁻¹ := by
        rw [← Real.exp_add, show Ξ - 1 + -Ξ = -1 by ring, Real.exp_neg]
      linarith
    -- Part (1): affine one-step bound
    have hpart1 := affine_one_step_bound F Δ hΔ hdeg hpad S v hv ws hnd hws
    have hlen_card : ws.length = (F.neighborFinset v ∩ S).card := by
      rw [← hws, List.toFinset_card_of_nodup hnd]
    have hpart1' :
        ∑ i : Fin ws.length, hWeight (x_i i) ≤
          (Δ : ℝ) * Rfactor F Δ v * hWeight (((F.neighborFinset v ∩ S).card : ℝ) / (Δ : ℝ)) := by
      rw [← hlen_card]
      exact hpart1
    have hRpos : 0 < Rfactor F Δ v := by linarith [(Rfactor_bounds F Δ hΔ hdeg v).1]
    have hΛpos : 0 < Λcap F Δ v := by
      unfold Λcap; exact div_pos gamma0_pos (mul_pos hRpos hΔpos)
    have hsum_h_nonneg : 0 ≤ ∑ i : Fin ws.length, hWeight (x_i i) :=
      Finset.sum_nonneg fun i _ => hwi_nonneg i
    calc
      xiVal F S lam v * (∑ i : Fin ws.length, Real.sqrt (xi_i i) * Real.sqrt (hWeight (x_i i))) ^ 2
          ≤ (Λcap F Δ v * Real.exp (-Ξ)) * (Ξ * ∑ i : Fin ws.length, hWeight (x_i i)) := by
            exact mul_le_mul hxi_ub hCS (sq_nonneg _) (mul_nonneg hΛpos.le (Real.exp_pos _).le)
      _ = Λcap F Δ v * (Ξ * Real.exp (-Ξ)) * (∑ i : Fin ws.length, hWeight (x_i i)) := by ring
      _ ≤ Λcap F Δ v * (Real.exp 1)⁻¹ *
            ((Δ : ℝ) * Rfactor F Δ v * hWeight (((F.neighborFinset v ∩ S).card : ℝ) / (Δ : ℝ))) := by
            have hmid : Λcap F Δ v * (Ξ * Real.exp (-Ξ)) ≤ Λcap F Δ v * (Real.exp 1)⁻¹ :=
              mul_le_mul_of_nonneg_left hΞ_exp hΛpos.le
            exact mul_le_mul hmid hpart1' hsum_h_nonneg
              (mul_nonneg hΛpos.le (inv_nonneg.mpr (Real.exp_pos 1).le))
      _ = (γ₀ / Real.exp 1) * hWeight (((F.neighborFinset v ∩ S).card : ℝ) / (Δ : ℝ)) := by
            unfold Λcap
            field_simp [hRpos.ne', hΔpos.ne', (Real.exp_pos 1).ne']
      _ = (rhoParam * Real.sqrt (hWeight (((F.neighborFinset v ∩ S).card : ℝ) / (Δ : ℝ)))) ^ 2 := by
            rw [mul_pow, rhoParam_sq, Real.sq_sqrt (hWeight_nonneg (by positivity))]
  have := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq hLHS_nonneg, Real.sqrt_sq hRHS_nonneg] at this

/-- Strong-induction bound on `√(ξ_{F[S]}(v)) * rowSum(F, S, λ, v)`. -/
private lemma sqrt_xi_mul_rowSum_le
    (F : SimpleGraph V) [DecidableRel F.Adj] (Δ : ℕ) (hΔ : 1 ≤ Δ)
    (hdeg : ∀ v, F.degree v ≤ Δ)
    (hpad : ∀ v, 2 ≤ F.degree v → F.degree v = Δ) :
    ∀ n (S : Finset V), S.card ≤ n →
    ∀ (lam : V → ℝ), (∀ w ∈ S, 0 < lam w ∧ lam w ≤ Λcap F Δ w) →
    ∀ v ∈ S,
      Real.sqrt (xiVal F S lam v) * rowSum F S lam v ≤
        Real.sqrt (5 / (Δ : ℝ)) * Real.sqrt 8 * (rhoParam / (1 - rhoParam)) *
          Real.sqrt (hWeight (((F.neighborFinset v ∩ S).card : ℝ) / (Δ : ℝ))) := by
  intro n
  induction n with
  | zero =>
    intro S hS _ _ v hv
    have h0 : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hS)
    subst h0; exact False.elim (Finset.notMem_empty v hv)
  | succ k ih =>
    intro S hS lam hlam v hv
    have hlam_pos : ∀ w ∈ S, 0 < lam w := fun w hw => (hlam w hw).1
    have hΔpos : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1mρ_pos : 0 < 1 - rhoParam := sub_pos.mpr rhoParam_lt_one
    let ws := (F.neighborFinset v ∩ S).toList
    have hnd : ws.Nodup := Finset.nodup_toList _
    have hws : ws.toFinset = F.neighborFinset v ∩ S := Finset.toList_toFinset _
    let Si : Fin ws.length → Finset V := fun i => S \ insert v (ws.take i.1).toFinset
    let xi_i : Fin ws.length → ℝ := fun i => xiVal F (Si i) lam (ws.get i)
    let g_i : Fin ws.length → ℝ := fun i =>
      Real.sqrt (hWeight (((F.neighborFinset (ws.get i) ∩ Si i).card : ℝ) / (Δ : ℝ)))
    have hxi_pos : 0 < xiVal F S lam v := xiVal_pos F hlam_pos hv
    -- Step 1: expand rowSum via deletion step
    have hstep := rowSum_le_step F hlam_pos hv hnd hws
    -- Step 2: apply IH and bounds to each child i
    have hchild : ∀ i : Fin ws.length,
        Real.sqrt (xiVal F S lam v) * (xi_i i * (1 + rowSum F (Si i) lam (ws.get i))) ≤
          (Real.sqrt (5 / (Δ : ℝ)) * Real.sqrt 8 * (1 / (1 - rhoParam))) *
            (Real.sqrt (xiVal F S lam v * xi_i i) * g_i i) := by
      intro i
      have hmem : ws.get i ∈ Si i := get_mem_step_set F hnd hws i
      have hSi_sub : Si i ⊆ S.erase v := by
        intro u hu
        rw [Finset.mem_sdiff, Finset.mem_insert] at hu
        exact Finset.mem_erase.mpr ⟨fun h => hu.2 (Or.inl h), hu.1⟩
      have hSi_card : (Si i).card ≤ k := by
        have h1 : (Si i).card ≤ (S.erase v).card := Finset.card_le_card hSi_sub
        rw [Finset.card_erase_of_mem hv] at h1
        omega
      have hlami : ∀ w ∈ Si i, 0 < lam w ∧ lam w ≤ Λcap F Δ w :=
        fun w hw => hlam w (Finset.mem_sdiff.mp hw).1
      have hxii_pos : 0 < xi_i i := xiVal_pos F (fun w hw => (hlami w hw).1) hmem
      have hIH := ih (Si i) hSi_card lam hlami (ws.get i) hmem
      -- Bound √(xi_i i) ≤ √(5/Δ) * √8 * g_i i
      have hxii_lt : xi_i i ≤ 5 / (Δ : ℝ) := by
        calc xi_i i
            ≤ occOdds F (Si i) lam (ws.get i) :=
              xiVal_le_occOdds F (fun w hw => (hlami w hw).1) hmem
          _ ≤ lam (ws.get i) := occOdds_le_lam F (fun w hw => (hlami w hw).1) hmem
          _ ≤ Λcap F Δ (ws.get i) := (hlami _ hmem).2
          _ ≤ 5 / (Δ : ℝ) := (Λcap_bounds F Δ hΔ hdeg _).2.le
      have hsqrt_xii : Real.sqrt (xi_i i) ≤ Real.sqrt (5 / (Δ : ℝ)) := Real.sqrt_le_sqrt hxii_lt
      have hgi_lb : 1 ≤ Real.sqrt 8 * g_i i := by
        have h1 : (1 / 8 : ℝ) ≤ hWeight (((F.neighborFinset (ws.get i) ∩ Si i).card : ℝ) / (Δ : ℝ)) :=
          hWeight_ge_inv_eight (by positivity)
        have h2 : (1 : ℝ) ≤ 8 * hWeight (((F.neighborFinset (ws.get i) ∩ Si i).card : ℝ) / (Δ : ℝ)) := by
          linarith
        have h3 := Real.sqrt_le_sqrt h2
        rw [Real.sqrt_one, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 8)] at h3
        exact h3
      have hterm1 : Real.sqrt (xi_i i) ≤ Real.sqrt (5 / (Δ : ℝ)) * Real.sqrt 8 * g_i i := by
        calc Real.sqrt (xi_i i)
            ≤ Real.sqrt (5 / (Δ : ℝ)) * 1 := by rw [mul_one]; exact hsqrt_xii
          _ ≤ Real.sqrt (5 / (Δ : ℝ)) * (Real.sqrt 8 * g_i i) :=
                mul_le_mul_of_nonneg_left hgi_lb (Real.sqrt_nonneg _)
          _ = Real.sqrt (5 / (Δ : ℝ)) * Real.sqrt 8 * g_i i := by ring
      have hcomb :
          Real.sqrt (xi_i i) + Real.sqrt (xi_i i) * rowSum F (Si i) lam (ws.get i) ≤
            (Real.sqrt (5 / (Δ : ℝ)) * Real.sqrt 8 * (1 / (1 - rhoParam))) * g_i i := by
        have hsum_coef :
            Real.sqrt (5 / (Δ : ℝ)) * Real.sqrt 8 * g_i i +
            Real.sqrt (5 / (Δ : ℝ)) * Real.sqrt 8 * (rhoParam / (1 - rhoParam)) * g_i i =
            (Real.sqrt (5 / (Δ : ℝ)) * Real.sqrt 8 * (1 / (1 - rhoParam))) * g_i i := by
          field_simp [h1mρ_pos.ne']
          ring
        linarith
      have hrew :
          Real.sqrt (xiVal F S lam v) * (xi_i i * (1 + rowSum F (Si i) lam (ws.get i))) =
            Real.sqrt (xiVal F S lam v * xi_i i) *
              (Real.sqrt (xi_i i) + Real.sqrt (xi_i i) * rowSum F (Si i) lam (ws.get i)) := by
        rw [Real.sqrt_mul hxi_pos.le]
        have hsq : Real.sqrt (xi_i i) * Real.sqrt (xi_i i) = xi_i i :=
          Real.mul_self_sqrt hxii_pos.le
        calc Real.sqrt (xiVal F S lam v) * (xi_i i * (1 + rowSum F (Si i) lam (ws.get i)))
            = Real.sqrt (xiVal F S lam v) *
                ((Real.sqrt (xi_i i) * Real.sqrt (xi_i i)) * (1 + rowSum F (Si i) lam (ws.get i))) := by
              rw [hsq]
          _ = Real.sqrt (xiVal F S lam v) * Real.sqrt (xi_i i) *
                (Real.sqrt (xi_i i) + Real.sqrt (xi_i i) * rowSum F (Si i) lam (ws.get i)) := by
              ring
      rw [hrew]
      calc Real.sqrt (xiVal F S lam v * xi_i i) *
              (Real.sqrt (xi_i i) + Real.sqrt (xi_i i) * rowSum F (Si i) lam (ws.get i))
          ≤ Real.sqrt (xiVal F S lam v * xi_i i) *
              ((Real.sqrt (5 / (Δ : ℝ)) * Real.sqrt 8 * (1 / (1 - rhoParam))) * g_i i) :=
            mul_le_mul_of_nonneg_left hcomb (Real.sqrt_nonneg _)
        _ = (Real.sqrt (5 / (Δ : ℝ)) * Real.sqrt 8 * (1 / (1 - rhoParam))) *
              (Real.sqrt (xiVal F S lam v * xi_i i) * g_i i) := by ring
    -- Step 3: sum over i and apply one_step_contraction
    have hcontract := one_step_contraction F Δ hΔ hdeg hpad hlam hv hnd hws
    have hcoef_nonneg : 0 ≤ Real.sqrt (5 / (Δ : ℝ)) * Real.sqrt 8 * (1 / (1 - rhoParam)) := by
      positivity
    calc
      Real.sqrt (xiVal F S lam v) * rowSum F S lam v
          ≤ Real.sqrt (xiVal F S lam v) *
              ∑ i : Fin ws.length, xi_i i * (1 + rowSum F (Si i) lam (ws.get i)) :=
            mul_le_mul_of_nonneg_left hstep (Real.sqrt_nonneg _)
      _ = ∑ i : Fin ws.length,
            Real.sqrt (xiVal F S lam v) * (xi_i i * (1 + rowSum F (Si i) lam (ws.get i))) :=
            Finset.mul_sum _ _ _
      _ ≤ ∑ i : Fin ws.length,
            (Real.sqrt (5 / (Δ : ℝ)) * Real.sqrt 8 * (1 / (1 - rhoParam))) *
              (Real.sqrt (xiVal F S lam v * xi_i i) * g_i i) :=
            Finset.sum_le_sum fun i _ => hchild i
      _ = (Real.sqrt (5 / (Δ : ℝ)) * Real.sqrt 8 * (1 / (1 - rhoParam))) *
            ∑ i : Fin ws.length, Real.sqrt (xiVal F S lam v * xi_i i) * g_i i :=
            (Finset.mul_sum _ _ _).symm
      _ ≤ (Real.sqrt (5 / (Δ : ℝ)) * Real.sqrt 8 * (1 / (1 - rhoParam))) *
            (rhoParam * Real.sqrt (hWeight (((F.neighborFinset v ∩ S).card : ℝ) / (Δ : ℝ)))) :=
            mul_le_mul_of_nonneg_left hcontract hcoef_nonneg
      _ = Real.sqrt (5 / (Δ : ℝ)) * Real.sqrt 8 * (rhoParam / (1 - rhoParam)) *
            Real.sqrt (hWeight (((F.neighborFinset v ∩ S).card : ℝ) / (Δ : ℝ))) := by
            ring

/-- Root row-sum bound `rowSum F U lam r ≤ C_SI_val`. -/
private lemma rowSum_le_C_SI
    (F : SimpleGraph V) [DecidableRel F.Adj] (Δ : ℕ) (hΔ : 1 ≤ Δ)
    (hdeg : ∀ v, F.degree v ≤ Δ)
    (hpad : ∀ v, 2 ≤ F.degree v → F.degree v = Δ)
    (U : Finset V) (lam : V → ℝ)
    (hlam : ∀ w ∈ U, 0 < lam w ∧ lam w ≤ Λcap F Δ w)
    (r : V) (hr : r ∈ U) :
    rowSum F U lam r ≤ C_SI_val := by
  have hlam_pos : ∀ w ∈ U, 0 < lam w := fun w hw => (hlam w hw).1
  have hΔpos : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1mρ_pos : 0 < 1 - rhoParam := sub_pos.mpr rhoParam_lt_one
  let ws := (F.neighborFinset r ∩ U).toList
  have hnd : ws.Nodup := Finset.nodup_toList _
  have hws : ws.toFinset = F.neighborFinset r ∩ U := Finset.toList_toFinset _
  let Ui : Fin ws.length → Finset V := fun i => U \ insert r (ws.take i.1).toFinset
  let xi_i : Fin ws.length → ℝ := fun i => xiVal F (Ui i) lam (ws.get i)
  have hstep := rowSum_le_step F hlam_pos hr hnd hws
  have hterm : ∀ i : Fin ws.length,
      xi_i i * (1 + rowSum F (Ui i) lam (ws.get i)) ≤
        (5 / (Δ : ℝ)) * (1 + Real.sqrt 8 * rhoParam / (1 - rhoParam)) := by
    intro i
    have hmem : ws.get i ∈ Ui i := get_mem_step_set F hnd hws i
    have hlami : ∀ w ∈ Ui i, 0 < lam w ∧ lam w ≤ Λcap F Δ w :=
      fun w hw => hlam w (Finset.mem_sdiff.mp hw).1
    have hxii_pos : 0 < xi_i i := xiVal_pos F (fun w hw => (hlami w hw).1) hmem
    have hxii_ub : xi_i i ≤ 5 / (Δ : ℝ) := by
      calc xi_i i
          ≤ occOdds F (Ui i) lam (ws.get i) :=
            xiVal_le_occOdds F (fun w hw => (hlami w hw).1) hmem
        _ ≤ lam (ws.get i) := occOdds_le_lam F (fun w hw => (hlami w hw).1) hmem
        _ ≤ Λcap F Δ (ws.get i) := (hlami _ hmem).2
        _ ≤ 5 / (Δ : ℝ) := (Λcap_bounds F Δ hΔ hdeg _).2.le
    have hIH := sqrt_xi_mul_rowSum_le F Δ hΔ hdeg hpad (Ui i).card (Ui i) le_rfl lam hlami (ws.get i) hmem
    have hgi_le :
        Real.sqrt (hWeight (((F.neighborFinset (ws.get i) ∩ Ui i).card : ℝ) / (Δ : ℝ))) ≤ 1 := by
      rw [← Real.sqrt_one]
      refine Real.sqrt_le_sqrt (hWeight_le_one ?_)
      rw [div_le_one hΔpos]
      exact Nat.cast_le.mpr (le_trans (Finset.card_le_card Finset.inter_subset_left)
        (by rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg _))
    have hIH' :
        Real.sqrt (xi_i i) * rowSum F (Ui i) lam (ws.get i) ≤
          Real.sqrt (5 / (Δ : ℝ)) * Real.sqrt 8 * (rhoParam / (1 - rhoParam)) := by
      calc Real.sqrt (xi_i i) * rowSum F (Ui i) lam (ws.get i)
          ≤ Real.sqrt (5 / (Δ : ℝ)) * Real.sqrt 8 * (rhoParam / (1 - rhoParam)) *
              Real.sqrt (hWeight (((F.neighborFinset (ws.get i) ∩ Ui i).card : ℝ) / (Δ : ℝ))) := hIH
        _ ≤ Real.sqrt (5 / (Δ : ℝ)) * Real.sqrt 8 * (rhoParam / (1 - rhoParam)) * 1 := by
              refine mul_le_mul_of_nonneg_left hgi_le ?_
              have : 0 ≤ rhoParam / (1 - rhoParam) := div_nonneg rhoParam_pos.le h1mρ_pos.le
              positivity
        _ = Real.sqrt (5 / (Δ : ℝ)) * Real.sqrt 8 * (rhoParam / (1 - rhoParam)) := mul_one _
    have h2 :
        xi_i i * rowSum F (Ui i) lam (ws.get i) ≤
          (5 / (Δ : ℝ)) * (Real.sqrt 8 * rhoParam / (1 - rhoParam)) := by
      have hrew : xi_i i * rowSum F (Ui i) lam (ws.get i) =
          Real.sqrt (xi_i i) * (Real.sqrt (xi_i i) * rowSum F (Ui i) lam (ws.get i)) := by
        rw [← mul_assoc, Real.mul_self_sqrt hxii_pos.le]
      rw [hrew]
      have hsq5 : Real.sqrt (5 / (Δ : ℝ)) * Real.sqrt (5 / (Δ : ℝ)) = 5 / (Δ : ℝ) :=
        Real.mul_self_sqrt (by positivity)
      calc Real.sqrt (xi_i i) * (Real.sqrt (xi_i i) * rowSum F (Ui i) lam (ws.get i))
          ≤ Real.sqrt (5 / (Δ : ℝ)) *
              (Real.sqrt (5 / (Δ : ℝ)) * Real.sqrt 8 * (rhoParam / (1 - rhoParam))) := by
            refine mul_le_mul (Real.sqrt_le_sqrt hxii_ub) hIH' ?_ (Real.sqrt_nonneg _)
            exact mul_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
        _ = (Real.sqrt (5 / (Δ : ℝ)) * Real.sqrt (5 / (Δ : ℝ))) *
              (Real.sqrt 8 * rhoParam / (1 - rhoParam)) := by ring
        _ = (5 / (Δ : ℝ)) * (Real.sqrt 8 * rhoParam / (1 - rhoParam)) := by rw [hsq5]
    linarith
  have hlen_le : ws.length ≤ Δ := by
    have h1 : ws.length = (F.neighborFinset r ∩ U).card := by
      rw [← hws, List.toFinset_card_of_nodup hnd]
    rw [h1]
    exact le_trans (Finset.card_le_card Finset.inter_subset_left)
      (by rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg r)
  have hcoef_nonneg : 0 ≤ 1 + Real.sqrt 8 * rhoParam / (1 - rhoParam) := by
    have : 0 ≤ Real.sqrt 8 * rhoParam / (1 - rhoParam) :=
      div_nonneg (mul_nonneg (Real.sqrt_nonneg _) rhoParam_pos.le) h1mρ_pos.le
    linarith
  calc rowSum F U lam r
      ≤ ∑ i : Fin ws.length, xi_i i * (1 + rowSum F (Ui i) lam (ws.get i)) := hstep
    _ ≤ ∑ _i : Fin ws.length, (5 / (Δ : ℝ)) * (1 + Real.sqrt 8 * rhoParam / (1 - rhoParam)) :=
          Finset.sum_le_sum fun i _ => hterm i
    _ = (ws.length : ℝ) * ((5 / (Δ : ℝ)) * (1 + Real.sqrt 8 * rhoParam / (1 - rhoParam))) := by
          simp
    _ ≤ (Δ : ℝ) * ((5 / (Δ : ℝ)) * (1 + Real.sqrt 8 * rhoParam / (1 - rhoParam))) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlen_le) (mul_nonneg (by positivity) hcoef_nonneg)
    _ = C_SI_val := by
          unfold C_SI_val
          field_simp [hΔpos.ne']

/-- Bridge between `hcInf` on `F.induce (U : Set V)` and `subInf` on `U : Finset V`. -/
private lemma hcInf_eq_subInf
    (F : SimpleGraph V) [DecidableRel F.Adj] (U : Finset V)
    (lam : {u // u ∈ U} → ℝ) (hlam : ∀ u, 0 < lam u)
    (r u : {u // u ∈ U}) (hru : r ≠ u) :
    let lamExt : V → ℝ := fun x => if hx : x ∈ U then lam ⟨x, hx⟩ else 1
    hcInf (F.induce (U : Set V)) lam r u = subInf F U lamExt r.1 u.1 := by
  intro lamExt
  let H := F.induce (U : Set V)
  let emb : {x // x ∈ U} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  -- Bijection between indepSets H and indepSub F U
  have hsum_eq : ∀ (P : Finset {x // x ∈ U} → Prop) [DecidablePred P]
      (Q : Finset V → Prop) [DecidablePred Q]
      (_hPQ : ∀ I : Finset {x // x ∈ U}, P I ↔ Q (I.map emb)),
      ∑ I ∈ indepSets H, (if P I then hcWeight lam I else 0) =
      ∑ J ∈ (indepSub F U).filter Q, ∏ w ∈ J, lamExt w := by
    intro P _ Q _ hPQ
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun I _ => I.map emb) ?_ ?_ ?_ ?_
    · intro I hI
      simp only [Finset.mem_filter, indepSets, Finset.mem_univ, true_and, mem_indepSub] at hI ⊢
      refine ⟨⟨fun x hx => ?_, fun a ha b hb => ?_⟩, (hPQ I).mp hI.2⟩
      · rcases Finset.mem_map.mp hx with ⟨y, _, rfl⟩; exact y.2
      · rcases Finset.mem_map.mp ha with ⟨a', ha', rfl⟩
        rcases Finset.mem_map.mp hb with ⟨b', hb', rfl⟩
        exact hI.1 a' ha' b' hb'
    · intro I₁ _ I₂ _ h
      exact Finset.map_injective emb h
    · intro J hJ
      simp only [Finset.mem_filter, mem_indepSub] at hJ
      let embJ : {x // x ∈ J} ↪ {x // x ∈ U} :=
        ⟨fun x => ⟨x.1, hJ.1.1 x.2⟩, fun a b h =>
          Subtype.ext (congrArg (fun y : {x // x ∈ U} => y.1) h)⟩
      let I : Finset {x // x ∈ U} := J.attach.map embJ
      have hImap : I.map emb = J := by
        ext x
        simp only [I, embJ, emb, Finset.mem_map, Finset.mem_attach, true_and,
          Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨_, ⟨⟨a, ha⟩, rfl⟩, rfl⟩; exact ha
        · intro hx; exact ⟨⟨x, hJ.1.1 hx⟩, ⟨⟨x, hx⟩, rfl⟩, rfl⟩
      refine ⟨I, ?_, hImap⟩
      simp only [Finset.mem_filter, indepSets, Finset.mem_univ, true_and]
      refine ⟨fun a ha b hb => ?_, (hPQ I).mpr (hImap.symm ▸ hJ.2)⟩
      have haJ : a.1 ∈ J := hImap ▸ Finset.mem_map_of_mem emb ha
      have hbJ : b.1 ∈ J := hImap ▸ Finset.mem_map_of_mem emb hb
      exact hJ.1.2 a.1 haJ b.1 hbJ
    · intro I _
      unfold hcWeight
      rw [Finset.prod_map]
      refine Finset.prod_congr rfl fun x _ => ?_
      simp [lamExt, emb, x.2]
  have hZ : hcZ H lam = subZ F U lamExt := by
    have h := hsum_eq (fun _ => True) (fun _ => True) (fun _ => Iff.rfl)
    simpa [hcZ, subZ] using h
  have hZpos : 0 < hcZ H lam := hcZ_pos H hlam
  have hZne : hcZ H lam ≠ 0 := hZpos.ne'
  have hE_ind : ∀ (P : Finset {x // x ∈ U} → Prop) [DecidablePred P]
      (Q : Finset V → Prop) [DecidablePred Q]
      (hPQ : ∀ I : Finset {x // x ∈ U}, P I ↔ Q (I.map emb)),
      hcE H lam (fun I => if P I then 1 else 0) =
        (∑ J ∈ (indepSub F U).filter Q, ∏ w ∈ J, lamExt w) / hcZ H lam := by
    intro P _ Q _ hPQ
    unfold hcE hcProb
    simp_rw [mul_ite, mul_one, mul_zero]
    have hrew : ∀ I, (if P I then hcWeight lam I / hcZ H lam else 0) =
        (if P I then hcWeight lam I else 0) / hcZ H lam := fun I => by
      split_ifs <;> simp
    simp_rw [hrew]
    rw [← Finset.sum_div, hsum_eq P Q hPQ]
  have hmem_emb : ∀ (x : {u // u ∈ U}) (I : Finset {u // u ∈ U}),
      x ∈ I ↔ x.1 ∈ I.map emb := by
    intro x I
    simp only [Finset.mem_map, emb, Function.Embedding.coeFn_mk]
    exact ⟨fun hx => ⟨x, hx, rfl⟩, fun ⟨y, hy, h⟩ => Subtype.ext h ▸ hy⟩
  have hMarg : hcMarg H lam r = subZIn F U lamExt r.1 / hcZ H lam := by
    unfold hcMarg subZIn
    exact hE_ind (fun I => r ∈ I) (fun J => r.1 ∈ J) (fun I => hmem_emb r I)
  have hOneSubMarg : 1 - hcMarg H lam r = subZOut F U lamExt r.1 / hcZ H lam := by
    rw [hMarg]
    have hadd : hcZ H lam = subZIn F U lamExt r.1 + subZOut F U lamExt r.1 := by
      rw [hZ]; exact subZ_eq_add F U lamExt r.1
    field_simp [hZne]
    linarith
  have hInIn : hcE H lam (fun I => if r ∈ I ∧ u ∈ I then 1 else 0) =
      (∑ J ∈ (indepSub F U).filter (fun J => r.1 ∈ J ∧ u.1 ∈ J), ∏ w ∈ J, lamExt w) / hcZ H lam :=
    hE_ind (fun I => r ∈ I ∧ u ∈ I) (fun J => r.1 ∈ J ∧ u.1 ∈ J)
      (fun I => and_congr (hmem_emb r I) (hmem_emb u I))
  have hOutIn : hcE H lam (fun I => if r ∉ I ∧ u ∈ I then 1 else 0) =
      (∑ J ∈ (indepSub F U).filter (fun J => r.1 ∉ J ∧ u.1 ∈ J), ∏ w ∈ J, lamExt w) / hcZ H lam :=
    hE_ind (fun I => r ∉ I ∧ u ∈ I) (fun J => r.1 ∉ J ∧ u.1 ∈ J)
      (fun I => and_congr (not_congr (hmem_emb r I)) (hmem_emb u I))
  unfold hcInf subInf
  rw [if_neg hru, hInIn, hOutIn, hOneSubMarg, hMarg]
  rw [div_div_div_cancel_right₀ hZne, div_div_div_cancel_right₀ hZne]

/-- **Theorem 2.2(2)**: Complete spectral independence for capped hard-core measures on induced
subgraphs of a padded graph. -/
theorem hardCore_complete_SI
    (F : SimpleGraph V) [DecidableRel F.Adj] (Δ : ℕ) (hΔ : 1 ≤ Δ)
    (hdeg : ∀ v, F.degree v ≤ Δ)
    (hpad : ∀ v, 2 ≤ F.degree v → F.degree v = Δ)
    (U : Finset V) (_hU : U.Nonempty)
    (lam : {u // u ∈ U} → ℝ)
    (hlam : ∀ u, 0 < lam u ∧ lam u ≤ Λcap F Δ u.1)
    (r : {u // u ∈ U}) :
    ∑ u ∈ Finset.univ.erase r, |hcInf (F.induce (U : Set V)) lam r u| ≤ C_hc := by
  let lamExt : V → ℝ := fun x => if hx : x ∈ U then lam ⟨x, hx⟩ else 1
  have hlamExt : ∀ w ∈ U, 0 < lamExt w ∧ lamExt w ≤ Λcap F Δ w := by
    intro w hw
    simp only [lamExt, dif_pos hw]
    exact hlam ⟨w, hw⟩
  have hsum_eq :
      ∑ u ∈ Finset.univ.erase r, |hcInf (F.induce (U : Set V)) lam r u| =
        rowSum F U lamExt r.1 := by
    unfold rowSum
    refine Finset.sum_bij (fun u _ => u.1) ?_ ?_ ?_ ?_
    · intro u hu
      have hne : u ≠ r := (Finset.mem_erase.mp hu).1
      exact Finset.mem_erase.mpr ⟨fun h => hne (Subtype.ext h), u.2⟩
    · intro u₁ _ u₂ _ h; exact Subtype.ext h
    · intro x hx
      rw [Finset.mem_erase] at hx
      refine ⟨⟨x, hx.2⟩, Finset.mem_erase.mpr ⟨fun h => hx.1 (congrArg Subtype.val h),
        Finset.mem_univ _⟩, rfl⟩
    · intro u hu
      have hne : r ≠ u := (Finset.mem_erase.mp hu).1.symm
      rw [hcInf_eq_subInf F U lam (fun x => (hlam x).1) r u hne]
  rw [hsum_eq]
  exact le_trans (rowSum_le_C_SI F Δ hΔ hdeg hpad U lamExt hlamExt r.1 r.2) C_SI_lt_C_hc.le

end CompleteSI

end ColoringFiveQuarters
