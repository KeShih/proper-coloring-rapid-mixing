import Endpoint.Geometry
import Endpoint.ExploreTests

/-! # Satellite counts and weights

Each satellite uses at least half a palette of boundary edges of its primary
island. The resulting count controls the total weight of the singleton
choices in one superblock.
-/

namespace Endpoint.Explore

open Finset Geometry Real

section Graph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- An island with boundary at most b q² can have at most 2 b q satellites. -/
theorem satellite_count (Y T : Finset V) {q : ℕ} {b : ℝ} (hq : 0 < q)
    (hbd : edges G Y Yᶜ ≤ b * (q:ℝ)^2) (hT : T ⊆ Yᶜ)
    (hdeg : ∀ v ∈ T, (q:ℝ)/2 ≤ degreeIn G Y v) :
    (T.card:ℝ) ≤ 2*b*q := by
  have hs := (sum_le_sum hdeg).trans (edges_mono_left G hT Y)
  rw [sum_const, nsmul_eq_mul, edges_comm] at hs
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < q)
  linarith only [hs.trans hbd]

/-- A strict majority determines a unique primary island in a disjoint family. -/
theorem satellite_unique (Y Y' : Finset V) (v : V) {q : ℕ} (hd : Bounded G q)
    (hdis : Disjoint Y Y') (h : (q:ℝ)/2 < degreeIn G Y v)
    (h' : (q:ℝ)/2 < degreeIn G Y' v) : False := by
  have hsub : Y' ⊆ Yᶜ := fun _ hx =>
    mem_compl.mpr fun hy => disjoint_left.mp hdis hy hx
  linarith only [h, h'.trans_le (degreeIn_mono G hsub v), degree_split G Y v, hd v]

end Graph

variable {S : Type*} (T : Finset S) (γ : S → ℝ) {q : ℕ} {C ε b u : ℝ}

/-- The factor two is the number of possible user labels. -/
theorem satellite_sum (hq : 0 < q) (hC : 0 ≤ C) (hε : 0 < ε)
    (hγ : ∀ v ∈ T, ε ≤ γ v) (hc : (T.card:ℝ) ≤ 2*b*q) :
    ∑ v ∈ T, 2*C*exp (u+1)/(γ v*q) ≤ 4*C*b*exp (u+1)/ε := by
  calc
    _ ≤ ∑ _v ∈ T, 2*C*exp (u+1)/(ε*q) :=
      sum_le_sum fun v hv => div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_right (hγ v hv) (Nat.cast_nonneg q))
    _ ≤ 2*b*q * (2*C*exp (u+1)/(ε*q)) := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by field_simp; ring

theorem satellite_product (hq : 0 < q) (hC : 0 ≤ C) (hε : 0 < ε)
    (hγ : ∀ v ∈ T, ε ≤ γ v) (hc : (T.card:ℝ) ≤ 2*b*q)
    (hnum : 4*C*b*exp (u+1)/ε ≤ 1) :
    ∏ v ∈ T, (1 + 2*C*exp (u+1)/(γ v*q)) ≤ exp 1 := by
  refine le_trans ?_ (exp_le_exp.mpr ((satellite_sum T γ hq hC hε hγ hc).trans hnum))
  rw [exp_sum]
  refine prod_le_prod ?_ fun _ _ => (add_comm _ _).le.trans (add_one_le_exp _)
  intro v hv
  have hv' := hε.trans_le (hγ v hv)
  positivity

/-- The same budget applies with a smaller contact cost at each site.
This form also applies after deleting a required entrance from the sites. -/
theorem satellite_tilted_sum (p L : S → ℝ) {k : ℕ} (hk : k ≤ 2)
    (hq : 0 < q) (hC : 0 ≤ C) (hε : 0 < ε)
    (hγ : ∀ v ∈ T, ε ≤ γ v) (hc : (T.card:ℝ) ≤ 2*b*q)
    (hp : ∀ v ∈ T, p v ≤ C / (γ v*q)) (hL : ∀ v ∈ T, L v ≤ 1)
    (hnum : 4*C*b*exp (u+1)/ε ≤ 1) :
    ∑ v ∈ T, (k:ℝ) * (p v * exp (u + L v)) ≤ 1 := by
  refine le_trans (sum_le_sum ?_) ((satellite_sum T γ hq hC hε hγ hc).trans hnum)
  intro v hv
  have hv' := hε.trans_le (hγ v hv)
  calc
    _ ≤ (k:ℝ) * (C / (γ v*q) * exp (u + L v)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hp v hv)
        (exp_pos _).le) (Nat.cast_nonneg k)
    _ ≤ 2 * (C / (γ v*q) * exp (u+1)) := by
      have hk' : (k:ℝ) ≤ 2 := by exact_mod_cast hk
      gcongr
      exact hL v hv
    _ = _ := by ring

end Endpoint.Explore
