import Optimal.DomAvoid

/-! # Conditional density bounds under arbitrary feasible pinnings

We work directly in the pinned space. If a color is available in one state,
it remains available in any other state whose live neighbors avoid it. The
two available list sizes differ by at most the number of live neighbors.
-/

open Finset ColoringFiveQuarters Endpoint.Pinning

namespace Optimal

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {q : ℕ} {s : Finset V} {σ x y : V → ℕ} {i : V}

private lemma dom_recolor (hi : i ∈ s) (hx : x ∈ pinned G (unifList q) s σ)
    {a : ℕ} (ha : a ∈ avail G (unifList q) x i) :
    recolor x i a ∈ pinned G (unifList q) s σ := by
  obtain ⟨hxΩ, hxfix⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨recolor_mem_Ω hxΩ ha, fun j hj => ?_⟩
  have hji : j ≠ i := by rintro rfl; contradiction
  simpa [recolor, hji] using hxfix j hj

private lemma dom_transfer (hx : x ∈ pinned G (unifList q) s σ)
    (hy : y ∈ pinned G (unifList q) s σ)
    {a : ℕ} (ha : a ∈ avail G (unifList q) x i)
    (h : ∀ j ∈ s.filter (G.Adj i), y j ≠ a) :
    a ∈ avail G (unifList q) y i := by
  obtain ⟨hal, hav⟩ := mem_filter.mp ha
  refine mem_filter.mpr ⟨hal, fun j hij => ?_⟩
  by_cases hj : j ∈ s
  · exact h j (mem_filter.mpr ⟨hj, hij⟩)
  · rw [(mem_filter.mp hy).2 j hj, ← (mem_filter.mp hx).2 j hj]
    exact hav j hij

private lemma dom_ratio (hq : G.maxDegree + 2 ≤ q) (i : V)
    (hx : x ∈ pinned G (unifList q) s σ) (hy : y ∈ pinned G (unifList q) s σ) :
    (availCard G (unifList q) y i : ℝ) ≤
      (availCard G (unifList q) x i : ℝ) *
        Real.exp ((liveDeg G s i : ℝ) / ((q : ℝ) - G.maxDegree)) := by
  have hsub : avail G (unifList q) y i ⊆
      avail G (unifList q) x i ∪ (s.filter (G.Adj i)).image x := by
    intro a ha
    by_cases hm : a ∈ (s.filter (G.Adj i)).image x
    · exact mem_union_right _ hm
    · exact mem_union_left _ (dom_transfer hy hx ha
        (fun j hj hja => hm (mem_image.mpr ⟨j, hj, hja⟩)))
  have hc : availCard G (unifList q) y i ≤ availCard G (unifList q) x i +
      liveDeg G s i :=
    (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left card_image_le _))
  have hmin : (q : ℝ) - G.maxDegree ≤ (availCard G (unifList q) x i : ℝ) := by
    have hl := availCard_ge_sub_degree G (unifList q) x i
    rw [unifList, card_range] at hl
    have hdi := G.degree_le_maxDegree i
    rw [sub_le_iff_le_add]
    exact_mod_cast (show q ≤ availCard G (unifList q) x i + G.maxDegree by omega)
  have hq' : 0 < (q : ℝ) - G.maxDegree :=
    sub_pos.mpr (by exact_mod_cast (show G.maxDegree < q by omega))
  calc
    _ ≤ (availCard G (unifList q) x i : ℝ) + liveDeg G s i := by exact_mod_cast hc
    _ = (availCard G (unifList q) x i : ℝ) + ((q : ℝ) - G.maxDegree) *
        ((liveDeg G s i : ℝ) / ((q : ℝ) - G.maxDegree)) := by
      rw [mul_div_cancel₀ _ hq'.ne']
    _ ≤ (availCard G (unifList q) x i : ℝ) + (availCard G (unifList q) x i : ℝ) *
        ((liveDeg G s i : ℝ) / ((q : ℝ) - G.maxDegree)) := by
      gcongr
    _ ≤ _ := by
      simpa [mul_add, add_comm] using
        mul_le_mul_of_nonneg_left (Real.add_one_le_exp
          ((liveDeg G s i : ℝ) / ((q : ℝ) - G.maxDegree)))
          (Nat.cast_nonneg (α := ℝ) (availCard G (unifList q) x i))

private lemma dom_Pv_eq (g : ℕ → ℝ) :
    Pv G (unifList q) i (fun z => g (z i)) x =
      (∑ a ∈ avail G (unifList q) x i, g a) / (availCard G (unifList q) x i : ℝ) := by
  simp [Pv, recolor]

private lemma dom_sum (hq : G.maxDegree + 2 ≤ q) (hi : i ∈ s)
    (hx : x ∈ pinned G (unifList q) s σ) (hy : y ∈ pinned G (unifList q) s σ)
    {g : ℕ → ℝ} (hg : ∀ z ∈ pinned G (unifList q) s σ, 0 ≤ g (z i)) :
    (∑ a ∈ avail G (unifList q) x i, g a *
      (if ∀ j ∈ s.filter (G.Adj i), y j ≠ a then (1 : ℝ) else 0)) ≤
      ((availCard G (unifList q) x i : ℝ) *
        Real.exp ((liveDeg G s i : ℝ) / ((q : ℝ) - G.maxDegree))) *
      Pv G (unifList q) i (fun z => g (z i)) y := by
  have hgy : ∀ a ∈ avail G (unifList q) y i, 0 ≤ g a := by
    intro a ha
    simpa [recolor] using hg _ (dom_recolor hi hy ha)
  have hpos : 0 < (availCard G (unifList q) y i : ℝ) :=
    Nat.cast_pos.mpr (availCard_pos (mem_filter.mp hy).1 i)
  rw [dom_Pv_eq]
  calc
    _ ≤ ∑ a ∈ avail G (unifList q) y i, g a := by
      simp only [mul_ite, mul_one, mul_zero, ← sum_filter]
      apply sum_le_sum_of_subset_of_nonneg
      · intro a ha
        exact dom_transfer hx hy (mem_filter.mp ha).1 (mem_filter.mp ha).2
      · exact fun a ha _ => hgy a ha
    _ = (availCard G (unifList q) y i : ℝ) *
        ((∑ a ∈ avail G (unifList q) y i, g a) /
          (availCard G (unifList q) y i : ℝ)) := (mul_div_cancel₀ _ hpos.ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (dom_ratio hq i hx hy)
      (div_nonneg (sum_nonneg hgy) hpos.le)

private lemma dom_Pv (hq : G.maxDegree + 2 ≤ q) (hi : i ∈ s)
    (hx : x ∈ pinned G (unifList q) s σ)
    {g : ℕ → ℝ} (hg : ∀ z ∈ pinned G (unifList q) s σ, 0 ≤ g (z i))
    (havoid : ∀ a : ℕ, 1 ≤
      Real.exp (2 * ((liveDeg G s i : ℝ) / ((q : ℝ) - G.maxDegree))) *
        finE (pinned G (unifList q) s σ) (fun y =>
          if ∀ j ∈ s.filter (G.Adj i), y j ≠ a then (1 : ℝ) else 0)) :
    Pv G (unifList q) i (fun z => g (z i)) x ≤
      Real.exp (3 * ((liveDeg G s i : ℝ) / ((q : ℝ) - G.maxDegree))) *
        finE (pinned G (unifList q) s σ) (fun z => g (z i)) := by
  let T := pinned G (unifList q) s σ
  let A := avail G (unifList q) x i
  let b : ℝ := availCard G (unifList q) x i
  let d := (liveDeg G s i : ℝ) / ((q : ℝ) - G.maxDegree)
  let I (a : ℕ) (y : V → ℕ) : ℝ := if ∀ j ∈ s.filter (G.Adj i), y j ≠ a then 1 else 0
  have hb : 0 < b := Nat.cast_pos.mpr (availCard_pos (mem_filter.mp hx).1 i)
  rw [dom_Pv_eq, div_le_iff₀ hb]
  calc
    _ ≤ Real.exp (2*d) * ∑ a ∈ A, finE T (fun y => g a * I a y) := by
      rw [mul_sum]
      refine sum_le_sum fun a ha => ?_
      have hga : 0 ≤ g a := by simpa [recolor] using hg _ (dom_recolor hi hx ha)
      rw [finE_smul, mul_left_comm]
      exact le_mul_of_one_le_right hga (havoid a)
    _ = Real.exp (2*d) * finE T (fun y => ∑ a ∈ A, g a * I a y) := by
      unfold finE
      rw [← sum_div, sum_comm]
    _ ≤ Real.exp (2*d) * finE T (fun y =>
        (b * Real.exp d) * Pv G (unifList q) i (fun z => g (z i)) y) := by
      exact mul_le_mul_of_nonneg_left
        (finE_mono _ fun y hy => dom_sum hq hi hx hy hg) (Real.exp_pos _).le
    _ = Real.exp (3*d) * finE T (fun z => g (z i)) * b := by
      rw [finE_smul, dom_finE_Pv hi, show 3*d = 2*d + d by ring, Real.exp_add]
      ring

/-- Relative to its marginal, the conditional distribution at a live vertex
costs a factor exponential in its live degree divided by the palette surplus. -/
theorem dom_pinned (hq : G.maxDegree + 2 ≤ q) (hσ : σ ∈ Ω G (unifList q)) :
    Dom (pinned G (unifList q) s σ) s (fun i =>
      Real.exp (3 * ((liveDeg G s i : ℝ) / ((q : ℝ) - G.maxDegree)))) := by
  intro i hi g hg h hh hconst
  rw [← dom_finE_Pv hi (fun x => g (x i) * h x), ← finE_smul]
  refine finE_mono _ fun x hx => ?_
  have hp : Pv G (unifList q) i (fun y => g (y i) * h y) x =
      Pv G (unifList q) i (fun y => g (y i)) x * h x := by
    unfold Pv
    rw [div_mul_eq_mul_div, sum_mul]
    congr 1
    refine sum_congr rfl fun a ha => ?_
    have he := hconst _ (dom_recolor hi hx ha) x hx
      (fun j hj => by simp [recolor, hj])
    exact congrArg (fun r => g (recolor x i a i) * r) he
  rw [hp]
  exact mul_le_mul_of_nonneg_right
    (dom_Pv hq hi hx hg (avoid_pinned hq hσ (s.filter (G.Adj i)) (filter_subset _ _))) (hh x hx)

end Optimal
