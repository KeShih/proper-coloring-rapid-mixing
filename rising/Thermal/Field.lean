import Thermal.Support
open Finset ColoringFiveQuarters Potts Potts.Sampling
open Optimal (wt)
open Optimal.Field (LV leafList leafGraph leafList_range HasLeaves projected)
noncomputable section
namespace Thermal.Field

private lemma remove_denominator {a b c z : ℝ} (hz : 0 < z)
    (hle : a - b / z ≤ c) : a * z - b ≤ c * z := by
  simpa only [sub_mul, div_mul_cancel₀ _ hz.ne'] using mul_le_mul_of_nonneg_right hle hz.le

theorem softSI {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (A : V → Finset ℕ)
    {B : ℝ} (hB : 0 < B) (h1 : B ≤ 1) (h u : V → ℕ → ℝ) (ρ : V → ℝ)
    (hA : ∀ i, A i ⊆ range q) (hne : (Fintype.piFinset A).Nonempty)
    (hh : ∀ i, ∀ a ∈ A i, 0 < h i a ∧ h i a ≤ 1)
    (hr : ∀ i, 0 < ρ i ∧ ρ i * (∑ a ∈ A i, h i a) ≤
      (∑ a ∈ A i, h i a) - (1 - B) * G.degree i) :
    let T := Fintype.piFinset A
    let W := fun x => B ^ (mono G x).card * wt univ h x
    let g := fun x : V → ℕ => ∑ i, u i (x i)
    (∑ x ∈ T, W x * g x ^ 2) * (∑ x ∈ T, W x) - (∑ x ∈ T, W x * g x)^2 ≤
      (∑ x ∈ T, W x * ∑ i, (u i (x i)) ^ 2 / ρ i) * (∑ x ∈ T, W x) := by
  let w : LV V q → ℝ := Sum.elim (fun i => ρ i * ∑ a ∈ A i, h i a)
    (fun z => effSpare (leafGraph G A q) (leafBeta B h q) (leafList A q) (.inr z))
  let r : LV V q → ℝ := Sum.elim ρ (fun _ => 1)
  let v : LV V q → ℕ → ℝ := Sum.elim u (fun _ => 0)
  have hw : ∀ i, 0 < w i := by
    rintro (i | z)
    · obtain ⟨x, hx⟩ := hne
      exact mul_pos (hr i).1 (sum_pos (fun a ha => (hh i a ha).1)
        ⟨x i, Fintype.mem_piFinset.mp hx i⟩)
    · exact leafSpare_inr_pos G B q hh z
  have hs : ∀ i, w i ≤ effSpare (leafGraph G A q) (leafBeta B h q) (leafList A q) i := by
    rintro (i | z)
    · rw [leafSpare_inl G B h hA]
      exact (hr i).2
    · exact le_rfl
  have hl : HasLeaves (leafGraph G A q) (leafBeta B h q) (leafList A q) w r v := by
    rintro (i | z)
    · exact Or.inr ⟨h i, (hr i).1, rfl, fun a ha => (hh i a ha).1, leaf_exists B G h hA i⟩
    · exact Or.inl rfl
  have hg (x : LV V q → ℕ) : (∑ i, v i (x i)) = ∑ i, u i (x (.inl i)) := by
    rw [Fintype.sum_sum_type]
    simp [v]
  have hu (x : LV V q → ℕ) : (∑ i, v i (x i) ^ 2 / r i) =
      ∑ i, u i (x (.inl i)) ^ 2 / ρ i := by
    rw [Fintype.sum_sum_type]
    simp [v, r]
  have hc := projected (leafList_range hA) (leafBeta_bounds G hB h1 q hh) hw hs hl
  dsimp only at hc ⊢
  simp_rw [hg, hu] at hc
  have hmass := sum_support (G := G) hB hA hh (fun _ => 1)
  simp only [mul_one] at hmass
  rw [hmass, sum_support hB hA hh (fun x => (∑ i, u i (x i)) ^ 2),
    sum_support hB hA hh (fun x => ∑ i, u i (x i)),
    sum_support hB hA hh (fun x => ∑ i, u i (x i) ^ 2 / ρ i)] at hc
  exact remove_denominator (sum_pos (fun x hx =>
    mul_pos (pow_pos hB _) (prod_pos fun i _ => (hh i _ (Fintype.mem_piFinset.mp hx i)).1)) hne) hc


end Thermal.Field
