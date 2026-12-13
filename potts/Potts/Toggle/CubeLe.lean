import Potts.Toggle.CubeState

/-! # The merge case and the per-cube estimate

`cube_merge` handles two active trees `X ∋ u`, `Y ∋ v` joined by the new
edge; `cube_le` assembles all cases: the excess summed over any old cube
whose endpoint labels both lie in the pair is nonpositive.
-/

open Finset ColoringFiveQuarters

namespace Potts.Toggle

noncomputable section

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]
  {G G' : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel G'.Adj] {u v : V}
  {L : V → Finset ℕ} {w : V → ℝ} {f : (V → ℕ) → ℝ} {a b : ℕ}

theorem cube_merge (h : OneEdge G G' u v) (hw : ∀ i, 0 < w i) {y : V → ℕ}
    (hy' : y ∈ Ω G' L) (hyu : y u = a ∨ y u = b) (hyv : y v = a ∨ y v = b)
    {X Y : Finset V} (hX : X ∈ trees G L y a b) (hY : Y ∈ trees G L y a b)
    (huX : u ∈ X) (hvY : v ∈ Y) (hXY : X ≠ Y) :
    ∑ T ∈ (trees G L y a b).powerset, excess G G' u v L w f a b (flip y a b T) ≤ 0 := by
  set κ := trees G L y a b with hκdef
  set R₀ := (κ.erase X).erase Y with hR₀
  set Z := X ∪ Y with hZdef
  set g : Finset (Finset V) → ℝ := fun T => f (flip y a b T) with hg
  have hne : y u ≠ y v := ((mem_Ω_iff_of_oneEdge h y).mp hy').2
  have ht : trees G' L y a b = insert Z R₀ := trees_merge h hX hY huX hvY hXY
  have hYX : Y ∈ κ.erase X := mem_erase.mpr ⟨fun e => hXY e.symm, hY⟩
  have hκ : κ = insert X (insert Y R₀) := by rw [hR₀, insert_erase hYX, insert_erase hX]
  have hXR : X ∉ R₀ := fun e => notMem_erase X κ (mem_of_mem_erase e)
  have hYR : Y ∉ R₀ := notMem_erase Y _
  have hXYR : X ∉ insert Y R₀ := by
    rw [mem_insert, not_or]; exact ⟨hXY, hXR⟩
  have hvX : v ∉ X := fun hvX => hXY (trees_unique hX hY hvX hvY)
  have huY : u ∉ Y := fun huY => hXY (trees_unique hX hY huX huY)
  have hZR : Z ∉ R₀ := by
    intro hZ
    have hZκ : Z ∈ κ := mem_of_mem_erase (mem_of_mem_erase hZ)
    have := trees_unique hZκ hX (mem_union_left Y huX) huX
    exact hvX (this ▸ mem_union_right X hvY)
  have hZ' : Z ∈ trees G' L y a b := by rw [ht]; exact mem_insert_self Z R₀
  have hRκ : ∀ T ∈ R₀.powerset, T ⊆ κ := fun T hT =>
    (mem_powerset.mp hT).trans ((erase_subset _ _).trans (erase_subset _ _))
  have hRκ' : ∀ T ∈ R₀.powerset, T ⊆ trees G' L y a b := fun T hT => by
    rw [ht]; exact (mem_powerset.mp hT).trans (subset_insert _ _)
  have hflipZ : ∀ T : Finset (Finset V), flip y a b (insert Z T) =
      flip y a b (insert X (insert Y T)) := fun T => flip_insert_union y X Y T
  -- the four kinds of points of the old cube
  have hA : ∀ T ∈ R₀.powerset, excess G G' u v L w f a b (flip y a b T) =
      2 * (cubeOp κ g w T - cubeOp (insert Z R₀) g w T) ^ 2 +
        (pc G' L w f u y a b + pc G' L w f v y a b) -
        (pc G L w f u y a b + pc G L w f v y a b) := by
    intro T hT
    have h1 := hRκ T hT
    have h2 := hRκ' T hT
    rw [excess_of_mem w f (flip_mem hy' h2), pairOp_flip_eq h1, pairOp_flip_eq h2,
      pc_flip u h2, pc_flip v h2, pc_flip u h1, pc_flip v h1, ht]
  have hD : ∀ T ∈ R₀.powerset, excess G G' u v L w f a b (flip y a b (insert X (insert Y T))) =
      2 * (cubeOp κ g w (insert X (insert Y T)) - cubeOp (insert Z R₀) g w (insert Z T)) ^ 2 +
        (pc G' L w f u y a b + pc G' L w f v y a b) -
        (pc G L w f u y a b + pc G L w f v y a b) := by
    intro T hT
    have h1 : insert X (insert Y T) ⊆ κ :=
      insert_subset hX (insert_subset hY (hRκ T hT))
    have h2 : insert Z T ⊆ trees G' L y a b := insert_subset hZ' (hRκ' T hT)
    have hz : flip y a b (insert X (insert Y T)) ∈ Ω G' L := by
      rw [← hflipZ]; exact flip_mem hy' h2
    rw [excess_of_mem w f hz, pairOp_flip_eq h1, ← hflipZ, pairOp_flip_eq h2,
      pc_flip u h2, pc_flip v h2, hflipZ, pc_flip u h1, pc_flip v h1, ht]
  have hB : ∀ T ∈ R₀.powerset, excess G G' u v L w f a b (flip y a b (insert Y T)) =
      -(pc G L w f u y a b + pc G L w f v y a b) := by
    intro T hT
    have h1 : insert Y T ⊆ κ := insert_subset hY (hRκ T hT)
    have hXT : X ∉ insert Y T := by
      rw [mem_insert, not_or]; exact ⟨hXY, fun e => hXR (mem_powerset.mp hT e)⟩
    have hz : flip y a b (insert Y T) ∉ Ω G' L := by
      rw [mem_Ω_iff_of_oneEdge h, flip_at_mem h1 hX huX, if_neg hXT,
        flip_at_mem h1 hY hvY, if_pos (mem_insert_self Y T),
        swap_eq_of_ne hyv hyu (fun e => hne e.symm)]
      exact fun h' => h'.2 rfl
    rw [excess_of_not_mem w f hz, pc_flip u h1, pc_flip v h1]
  have hC : ∀ T ∈ R₀.powerset, excess G G' u v L w f a b (flip y a b (insert X T)) =
      -(pc G L w f u y a b + pc G L w f v y a b) := by
    intro T hT
    have h1 : insert X T ⊆ κ := insert_subset hX (hRκ T hT)
    have hYT : Y ∉ insert X T := by
      rw [mem_insert, not_or]; exact ⟨fun e => hXY e.symm, fun e => hYR (mem_powerset.mp hT e)⟩
    have hz : flip y a b (insert X T) ∉ Ω G' L := by
      rw [mem_Ω_iff_of_oneEdge h, flip_at_mem h1 hX huX, if_pos (mem_insert_self X T),
        flip_at_mem h1 hY hvY, if_neg hYT, swap_eq_of_ne hyu hyv hne]
      exact fun h' => h'.2 rfl
    rw [excess_of_not_mem w f hz, pc_flip u h1, pc_flip v h1]
  -- the abstract merge estimate
  have hmZ : mass w Z = mass w X + mass w Y := by
    unfold mass
    exact sum_union (trees_disjoint hX hY hXY)
  have hmerge := merge_ineq hXR hYR hZR hXY hmZ
    (fun D hD => mass_pos_of_mem hw (show D ∈ κ by rw [hκ]; exact hD))
    huX hvY (mem_union_left Y huX) (mem_union_right X hvY)
    (fun D hD huD => trees_unique (show D ∈ κ by rw [hκ]; exact hD) hX huD huX)
    (fun D hD hvD => trees_unique (show D ∈ κ by rw [hκ]; exact hD) hY hvD hvY)
    (fun D hD huD => trees_unique (show D ∈ trees G' L y a b by rw [ht]; exact hD) hZ' huD
      (mem_union_left Y huX))
    (fun D hD hvD => trees_unique (show D ∈ trees G' L y a b by rw [ht]; exact hD) hZ' hvD
      (mem_union_right X hvY))
    g (fun T _ => by rw [hg]; exact congrArg f (hflipZ T))
  rw [← hκ] at hmerge
  have e1 : cubeCur (insert Z R₀) g w u = pc G' L w f u y a b := by rw [pc_eq_cubeCur, ht]
  have e2 : cubeCur (insert Z R₀) g w v = pc G' L w f v y a b := by rw [pc_eq_cubeCur, ht]
  have e3 : cubeCur κ g w u = pc G L w f u y a b := rfl
  have e4 : cubeCur κ g w v = pc G L w f v y a b := rfl
  rw [e1, e2, e3, e4] at hmerge
  -- split the old cube
  rw [hκ, sum_powerset_insert hXYR, sum_powerset_insert hYR, sum_powerset_insert hYR,
    sum_congr rfl hA, sum_congr rfl hB, sum_congr rfl hC, sum_congr rfl hD]
  simp only [sum_add_distrib, sum_sub_distrib, sum_const, card_powerset, nsmul_eq_mul] at hmerge ⊢
  push_cast
  linarith

/-- The per-cube estimate at an admitted base point. -/
theorem cube_admitted (h : OneEdge G G' u v) (hnadj : ¬ G.Adj u v) (hw : ∀ i, 0 < w i)
    {y : V → ℕ} (hy' : y ∈ Ω G' L) (hyu : y u = a ∨ y u = b) (hyv : y v = a ∨ y v = b) :
    ∑ T ∈ (trees G L y a b).powerset, excess G G' u v L w f a b (flip y a b T) ≤ 0 := by
  by_cases hu : ∃ X ∈ trees G L y a b, u ∈ X
  · obtain ⟨X, hX, huX⟩ := hu
    by_cases hv : ∃ Y ∈ trees G L y a b, v ∈ Y
    · obtain ⟨Y, hY, hvY⟩ := hv
      by_cases hXY : X = Y
      · subst hXY
        exact cube_cycle h hnadj hw hy' hX huX hvY
      · exact cube_merge h hw hy' hyu hyv hX hY huX hvY hXY
    · push Not at hv
      exact cube_half h hw hy' hyu hyv hX huX hv
  · push Not at hu
    by_cases hv : ∃ Y ∈ trees G L y a b, v ∈ Y
    · obtain ⟨Y, hY, hvY⟩ := hv
      have hy'' : y ∈ Ω G' L := hy'
      rw [mem_Ω_iff_of_oneEdge h] at hy''
      have hsym : y ∈ Ω G' L := (mem_Ω_iff_of_oneEdge h.symm y).mpr
        ⟨hy''.1, fun e => hy''.2 e.symm⟩
      simp_rw [← excess_swap (G := G) (G' := G') (u := u) (v := v) L w f a b]
      exact cube_half h.symm hw hsym hyv hyu hY hvY hu
    · push Not at hv
      exact (cube_frozen h hy' hu hv).le

/-- The per-cube estimate: the excess summed over an old cube whose endpoint
labels lie in the pair is nonpositive. -/
theorem cube_le (h : OneEdge G G' u v) (hnadj : ¬ G.Adj u v) (hw : ∀ i, 0 < w i)
    {y : V → ℕ} (hyu : y u = a ∨ y u = b) (hyv : y v = a ∨ y v = b) :
    ∑ T ∈ (trees G L y a b).powerset, excess G G' u v L w f a b (flip y a b T) ≤ 0 := by
  by_cases hadm : ∃ T₀ ∈ (trees G L y a b).powerset, flip y a b T₀ ∈ Ω G' L
  · obtain ⟨T₀, hT₀, hz⟩ := hadm
    rw [sum_rebase (mem_powerset.mp hT₀)]
    exact cube_admitted h hnadj hw hz (flip_mem_pair y T₀ hyu) (flip_mem_pair y T₀ hyv)
  · push Not at hadm
    exact sum_nonpos fun T hT => excess_nonpos_of_not_mem w f (hadm T hT)

end

end Potts.Toggle
