import Endpoint.MultiTreeCube
import Endpoint.Walsh

/-! # Walsh energies for actual two-color multigraph components -/

open Finset ColoringFiveQuarters Endpoint.Pinning Endpoint.Forest
open scoped Classical

namespace Endpoint.Multi

noncomputable section

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
  (M : Multi V) (L : V → Finset C) (σ : V → C)

/-- A nonconstant character on the unfrozen orientations of a support cube. -/
abbrev Mode := Σ j : M.Slice L σ, Walsh.Mask (M.Direction L σ j)

def name (j : M.Slice L σ) : M.Direction L σ j ↪ Finset V :=
  ⟨fun D => D.val.val,fun _ _ h => Subtype.ext (Subtype.ext h)⟩

def rows (k : M.Mode L σ) : ↥(Ω M.support L) → ℝ :=
  Walsh.extend (lift k.1) k.2

def trees (k : M.Mode L σ) : Finset (Finset V) :=
  Walsh.marked (M.name L σ k.1) k.2

lemma trees_nonempty (k : M.Mode L σ) : (M.trees L σ k).Nonempty := by
  obtain ⟨i,hi⟩ := k.2.property
  exact ⟨_,mem_map.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩⟩

lemma mark_nonempty (k : M.Mode L σ) {d : Finset V} (hd : d ∈ M.trees L σ k) :
    d.Nonempty := by
  obtain ⟨D,_,rfl⟩ := mem_map.mp hd
  exact (Cube.act D.val).ne

lemma mark_active (k : M.Mode L σ) {d : Finset V} (hd : d ∈ M.trees L σ k)
    (t : M.Direction L σ k.1 → Bool) :
    M.Active L (lift k.1 t).val k.1.1.val.2.1 k.1.1.val.2.2 d := by
  obtain ⟨D,_,he⟩ := mem_map.mp hd
  exact (active_lift_iff k.1 t d).mpr ⟨D,he⟩

/-- The minimum marked-component mass, including possible ties. -/
def weight (w : V → ℝ) (k : M.Mode L σ) : ℝ :=
  (M.trees L σ k).inf' (M.trees_nonempty L σ k) (fun d => ∑ i ∈ d, w i)

lemma weight_pos {w : V → ℝ} (hw : ∀ i, 0 < w i) (k : M.Mode L σ) :
    0 < M.weight L σ w k := by
  unfold weight
  obtain ⟨d,hd,he⟩ := exists_mem_eq_inf' (M.trees_nonempty L σ k) (fun d => ∑ i ∈ d, w i)
  rw [he]
  exact sum_pos (fun i _ => hw i) (M.mark_nonempty L σ k hd)

lemma weight_eq {w : V → ℝ} {c : M.Mode L σ → Finset V}
    (hc : Wins (M.trees L σ) (fun d => ∑ i ∈ d, w i) c) (k : M.Mode L σ) :
    M.weight L σ w k = ∑ i ∈ c k, w i := by
  exact le_antisymm (inf'_le _ (hc k).1) (le_inf' _ _ (hc k).2)

/-- Exact directed inversion identity for a prescribed marked tree. -/
theorem by_tree (f : (V → C) → ℝ) (d : Finset V) :
    (∑ e ∈ M.inversions L σ with changed univ e.1 e.2 = d, (f e.1 - f e.2) ^ 2) =
      4 * ∑ k : M.Mode L σ with d ∈ M.trees L σ k,
        (coeff (M.rows L σ) (fun x => f x.val) k) ^ 2 := by
  rw [sum_filter (fun k : M.Mode L σ => d ∈ M.trees L σ k),
    Fintype.sum_sigma, mul_sum,M.sum_edge L σ (fun e => (f e.1 - f e.2) ^ 2) d]
  refine sum_congr rfl fun j _ => ?_
  refine (Walsh.named_edge (M.name L σ j) d (fun t => f (lift j t).val)).trans ?_
  rw [sum_filter]
  apply congrArg (fun r : ℝ => 4 * r)
  refine sum_congr rfl fun m _ => ?_
  change _ = (if d ∈ Walsh.marked (M.name L σ j) m then
    (coeff (Walsh.extend (lift j)) (fun x => f x.val) m) ^ 2 else 0)
  rw [Walsh.coeff_extend]

/-- Any positive site masses can be used to charge a mode to a lightest tree. -/
theorem energy_le (w : V → ℝ) (hw : ∀ i, 0 < w i) (f : (V → C) → ℝ) :
    4 * (∑ k : M.Mode L σ, (coeff (M.rows L σ) (fun x => f x.val) k) ^ 2 /
      M.weight L σ w k) ≤
      ∑ e ∈ M.inversions L σ,
        (f e.1 - f e.2) ^ 2 / (∑ i ∈ changed univ e.1 e.2, w i) := by
  let W := fun d : Finset V => ∑ i ∈ d, w i
  have hh (k) : ∃ d ∈ M.trees L σ k, ∀ E ∈ M.trees L σ k, W d ≤ W E :=
    exists_min_image _ W (M.trees_nonempty L σ k)
  choose c hc hmin using hh
  have hwin : Wins (M.trees L σ) W c := fun k => ⟨hc k,hmin k⟩
  simp_rw [M.weight_eq L σ hwin]
  exact charge_trees (M.inversions L σ) (fun e => changed univ e.1 e.2)
    (M.trees L σ) c hc (coeff (M.rows L σ) (fun x => f x.val)) W
    (fun d => sum_nonneg fun i _ => (hw i).le) (fun e => f e.1 - f e.2)
    (M.by_tree L σ f)

end

end Endpoint.Multi
