import Optimal.Field.Leaf
import Optimal.Field.Support
import Optimal.Field.Projected
import Optimal.Field.Pinned

/-! # Weighted spectral independence for pinned colorings

Realize each one-site activity by the edge factor of a permanent leaf.
The forest energy bound and the positive minimum kernel then control
the second moment of every additive observable under the tilted law.
-/

open Finset ColoringFiveQuarters Endpoint.Pinning Potts Potts.Sampling

noncomputable section
namespace Optimal

namespace Field

private lemma remove_denominator {a b c z : ℝ} (hz : 0 < z)
    (hle : a - b / z ≤ c) : a * z - b ≤ c * z := by
  simpa only [sub_mul, div_mul_cancel₀ _ hz.ne'] using mul_le_mul_of_nonneg_right hle hz.le

/-- A list of total activity `m` and degree `d` allows any positive
projection rate at most `(m - d) / m`. -/
theorem listFieldSI : ListFieldSI := by
  intro V _ _ G _ q A h u ρ hA hne hh hr
  let w : LV V q → ℝ := Sum.elim (fun i => ρ i * ∑ a ∈ A i, h i a)
    (fun z => effSpare (leafGraph G A q) (leafBeta h q) (leafList A q) (.inr z))
  let r : LV V q → ℝ := Sum.elim ρ (fun _ => 1)
  let v : LV V q → ℕ → ℝ := Sum.elim u (fun _ => 0)
  have hw : ∀ i, 0 < w i := by
    rintro (i | z)
    · obtain ⟨x, hx⟩ := hne
      exact mul_pos (hr i).1 (sum_pos (fun a ha => (hh i a ha).1)
        ⟨x i, (mem_Ω_iff'.mp hx).1 i⟩)
    · exact leafSpare_inr_pos G q hh z
  have hs : ∀ i, w i ≤ effSpare (leafGraph G A q) (leafBeta h q) (leafList A q) i := by
    rintro (i | z)
    · rw [leafSpare_inl G h hA]
      exact (hr i).2
    · exact le_rfl
  have hl : HasLeaves (leafGraph G A q) (leafBeta h q) (leafList A q) w r v := by
    rintro (i | z)
    · exact Or.inr ⟨h i, (hr i).1, rfl, fun a ha => (hh i a ha).1, leaf_exists G h hA i⟩
    · exact Or.inl rfl
  have hg (x : LV V q → ℕ) : (∑ i, v i (x i)) = ∑ i, u i (x (.inl i)) := by
    rw [Fintype.sum_sum_type]
    simp [v]
  have hu (x : LV V q → ℕ) : (∑ i, v i (x i) ^ 2 / r i) =
      ∑ i, u i (x (.inl i)) ^ 2 / ρ i := by
    rw [Fintype.sum_sum_type]
    simp [v, r]
  have hc := projected (leafList_range hA) (leafBeta_bounds G q hh) hw hs hl
  dsimp only at hc ⊢
  simp_rw [hg, hu] at hc
  have hmass := sum_support (G := G) hA hh (fun _ => 1)
  simp only [mul_one] at hmass
  rw [hmass, sum_support hA hh (fun x => (∑ i, u i (x i)) ^ 2),
    sum_support hA hh (fun x => ∑ i, u i (x i)),
    sum_support hA hh (fun x => ∑ i, u i (x i) ^ 2 / ρ i)] at hc
  exact remove_denominator (sum_pos (fun x hx =>
    prod_pos fun i _ => (hh i _ ((mem_Ω_iff'.mp hx).1 i)).1) hne) hc

end Field

/-- The spectral estimate for simultaneous, bounded tilts on a pinned
ordinary coloring fiber, with rates based on the remaining live degrees. -/
theorem tiltSI_pinned {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ} {s : Finset V}
    {σ : V → ℕ} {α ρ : V → ℝ} (hq : G.maxDegree + 2 ≤ q) (hσ : σ ∈ Ω G (unifList q))
    (ha : ∀ i ∈ s, 0 < α i ∧ α i ≤ 1)
    (hr : ∀ i ∈ s, 0 < ρ i ∧
      ρ i ≤ 1 - ((liveDeg G s i : ℝ) / (((q : ℝ) - G.maxDegree) + liveDeg G s i)) / α i) :
    TiltSI (pinned G (unifList q) s σ) s α ρ :=
  tiltSI_pinned_of_lists Field.listFieldSI hq hσ ha hr

end Optimal
