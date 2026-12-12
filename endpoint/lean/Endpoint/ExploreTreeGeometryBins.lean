import Endpoint.Geometry
import Endpoint.ExploreTests

/-! # Dyadic bins for the discovery tests

Only finitely many indices are needed. At index q, the upper endpoint
q / 2^q is already below every positive integer incidence.
-/

namespace Endpoint.Explore

open Finset Geometry

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The full bin is defined before deleting previously discovered blocks. -/
def incidenceBin (Y P : Finset V) (q : ℕ) (ξ : ℝ) (ℓ : ℕ) : Finset V :=
  P.filter fun v => (1/2 : ℝ)^(ℓ+1) * q < degreeIn G Y v ∧
    degreeIn G Y v ≤ min ((1/2 : ℝ)^ℓ * q) (ξ * q)

private theorem endpoint_antitone (q : ℕ) :
    Antitone (fun n : ℕ => (1/2 : ℝ)^n * q) := by
  intro i j hij
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hij) (Nat.cast_nonneg q)

theorem incidenceBin_disjoint (Y P : Finset V) (q : ℕ) (ξ : ℝ) (T : Finset ℕ) :
    Set.PairwiseDisjoint (T : Set ℕ) (incidenceBin G Y P q ξ) := by
  have ordered {i j : ℕ} (h : i < j) :
      Disjoint (incidenceBin G Y P q ξ i) (incidenceBin G Y P q ξ j) := by
    refine Finset.disjoint_left.mpr fun v hi hj => ?_
    have hi' := (mem_filter.mp hi).2.1
    have hj' := (le_min_iff.mp (mem_filter.mp hj).2.2).1
    exact hi'.not_ge (hj'.trans (endpoint_antitone q h))
  intro i _ j _ hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact ordered h
  · exact (ordered h).symm

/-- The first upper endpoint strictly below the incidence determines
the bin immediately preceding it. -/
theorem incidenceBin_cover (Y P : Finset V) {q ℓ₀ : ℕ} {ξ : ℝ} {v : V}
    (hξ : ξ ≤ (1/2 : ℝ)^ℓ₀) (hv : v ∈ P) (hpos : 0 < degreeIn G Y v)
    (hd : degreeIn G Y v ≤ ξ * q) :
    v ∈ (Ico ℓ₀ q).biUnion (incidenceBin G Y P q ξ) := by
  have hone : 1 ≤ degreeIn G Y v := by
    unfold degreeIn Geometry.size at hpos ⊢
    exact_mod_cast Nat.succ_le_of_lt (Nat.cast_pos.mp hpos)
  have last : (1/2 : ℝ)^q * q < degreeIn G Y v := by
    refine lt_of_lt_of_le ?_ hone
    rw [one_div, inv_pow, inv_mul_lt_iff₀ (by positivity), mul_one]
    exact_mod_cast Nat.lt_two_pow_self (n := q)
  have hex : ∃ n : ℕ, (1/2 : ℝ)^n * q < degreeIn G Y v := ⟨q, last⟩
  have hfirst := Nat.find_spec hex
  have hbefore : ℓ₀ < Nat.find hex := by
    by_contra! h
    exact hfirst.not_ge ((hd.trans (mul_le_mul_of_nonneg_right hξ
      (Nat.cast_nonneg q))).trans (endpoint_antitone q h))
  have hlast := Nat.find_min' hex last
  let ℓ := Nat.find hex - 1
  have he : ℓ + 1 = Nat.find hex := by omega
  refine mem_biUnion.mpr ⟨ℓ, mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
  refine mem_filter.mpr ⟨hv, ?_, le_min ?_ hd⟩
  · rw [he]
    exact hfirst
  · exact le_of_not_gt (Nat.find_min hex (show ℓ < Nat.find hex by omega))

end

end Endpoint.Explore
