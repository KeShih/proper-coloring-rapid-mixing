import Optimal.Local
import Optimal.Params
import Optimal.Clip
import Optimal.Dual
import Optimal.Restricted
import Optimal.Dom
import Optimal.Field

/-! # Entropic independence at every feasible pinning -/

open Finset ColoringFiveQuarters Endpoint.Pinning
noncomputable section
namespace Optimal

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ} {κ : ℝ}

omit [DecidableEq V] in
lemma surplus_pos (hq : G.maxDegree + 2 ≤ q) : 0 < (q : ℝ) - G.maxDegree := by
  exact sub_pos.mpr (Nat.cast_lt.mpr (by omega))

omit [DecidableEq V] in
lemma live_ratio (hk : 0 < κ) (hq : G.maxDegree + 2 ≤ q)
    (hκq : κ * q ≤ (q : ℝ) - G.maxDegree) (s : Finset V) (i : V) :
    (liveDeg G s i : ℝ) / ((q : ℝ) - G.maxDegree) ≤ 1 / κ - 1 := by
  have hd : liveDeg G s i ≤ G.maxDegree := by
    refine le_trans ?_ (G.degree_le_maxDegree i)
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact card_le_card fun _ h => (G.mem_neighborFinset _ _).mpr (mem_filter.mp h).2
  have hd' : (liveDeg G s i : ℝ) ≤ G.maxDegree := by exact_mod_cast hd
  rw [le_sub_iff_add_le, le_div_iff₀ hk]
  have hp := surplus_pos hq
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hd' hk.le]

omit [Fintype V] in
private lemma live_pos {s : Finset V} (hn : NoCut G s) (hs : 1 < s.card)
    {i : V} (hi : i ∈ s) : 0 < liveDeg G s i := by
  have hsub : ({i} : Finset V) ⊆ s := singleton_subset_iff.mpr hi
  have hne : (s \ {i}).Nonempty := by
    rw [← card_pos, card_sdiff_of_subset hsub, card_singleton]
    omega
  obtain ⟨a, ha, j, hj, hadj⟩ := hn _ hsub (singleton_nonempty i) hne
  obtain rfl := mem_singleton.mp ha
  exact card_pos.mpr ⟨j, mem_filter.mpr ⟨(mem_sdiff.mp hj).1, hadj⟩⟩

private lemma ratio_eq {S d : ℝ} (hS : 0 < S) (hd : 0 ≤ d) :
    (d / S) / (1 + d / S) = d / (S + d) := by
  field_simp

/-- The entropy weight is uniformly positive and tends to one at small live degree. -/
theorem local_ei (hk : 0 < κ) (hk1 : κ < 1) (hq : G.maxDegree + 2 ≤ q)
    (hκq : κ * q ≤ (q : ℝ) - G.maxDegree) :
    LocalEI G q (κ ^ 2 / 32) ((q : ℝ) - G.maxDegree) := by
  intro s σ hσ hn hs
  let S := (q : ℝ) - G.maxDegree
  let x := fun i => (liveDeg G s i : ℝ) / S
  have hp : 0 < S := surplus_pos hq
  have hx (i) (hi : i ∈ s) : 0 < x i :=
    div_pos (Nat.cast_pos.mpr (live_pos hn hs hi)) hp
  choose! α ρ m M t hclip hρ hlo hhi using fun i (hi : i ∈ s) =>
    exists_params hk hk1 (hx i hi).le (live_ratio hk hq hκq s i) (hx i hi) le_rfl
  have ha : ∀ i ∈ s, 0 < α i ∧ α i ≤ 1 := fun i hi =>
    ⟨(hclip i hi).ha, (hclip i hi).ha1⟩
  have hr : ∀ i ∈ s, 0 < ρ i ∧ ρ i ≤ 1 := fun i hi =>
    ⟨(hclip i hi).hp, (hclip i hi).hp1⟩
  have hsi := tiltSI_pinned (ρ := ρ) hq hσ ha (fun i hi => by
    refine ⟨(hr i hi).1, ?_⟩
    rw [← ratio_eq hp (Nat.cast_nonneg _)]
    exact hρ i hi)
  have hT := pinned_nonempty hσ s
  have hR := restricted_of_si hT ha hr hsi
  have hP := product_of_clip (m := m) (M := M) (t := t) hT (dom_pinned hq hσ) hR hclip
  exact ⟨_, ei_of_product hT (fun i hi => mul_pos (hr i hi).1 (hclip i hi).ht) hP, hlo, hhi⟩

end Optimal
