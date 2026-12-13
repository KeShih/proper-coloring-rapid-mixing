import Potts.Toggle.State

/-! # The toggle on one old cube

For a pair `(a,b)` and a proper state `y` of `G` whose endpoints `u, v` both
carry labels of the pair, the excess summed over the `(a,b)` cube through `y`
is nonpositive (`cube_le`). After re-basing at an admitted point, the four
cases of FLAGS.md §2 are: both endpoints frozen (`cube_frozen`), one endpoint
in an active tree and the other frozen (`cube_half`), both in one active tree
(`cube_cycle`), and two active trees merged (`cube_merge`).
-/

open Finset ColoringFiveQuarters

namespace Potts.Toggle

noncomputable section

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]
  {G G' : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel G'.Adj] {u v : V}
  {L : V → Finset ℕ} {w : V → ℝ} {f : (V → ℕ) → ℝ} {a b : ℕ}

theorem pc_eq_zero_of_free {H : SimpleGraph V} [DecidableRel H.Adj] {i : V} {x : V → ℕ}
    (hi : ∀ D ∈ trees H L x a b, i ∉ D) : pc H L w f i x a b = 0 := by
  unfold pc
  refine sum_eq_zero fun S hS => sum_eq_zero fun D hD => if_neg fun h' => ?_
  exact hi D (mem_powerset.mp hS hD) h'.2

theorem swap_mem_pair' {c : ℕ} (hc : c = a ∨ c = b) :
    Equiv.swap a b c = a ∨ Equiv.swap a b c = b := by
  rcases hc with rfl | rfl
  · exact Or.inr (Equiv.swap_apply_left _ _)
  · exact Or.inl (Equiv.swap_apply_right _ _)

theorem flip_mem_pair (x : V → ℕ) (T : Finset (Finset V)) {i : V} (hi : x i = a ∨ x i = b) :
    flip x a b T i = a ∨ flip x a b T i = b := by
  rw [flip_at]
  split_ifs
  · exact swap_mem_pair' hi
  · exact hi

theorem flip_insert_union (x : V → ℕ) (X Y : Finset V) (T : Finset (Finset V)) :
    flip x a b (insert (X ∪ Y) T) = flip x a b (insert X (insert Y T)) := by
  refine flip_congr x a b fun i => ?_
  simp only [mem_insert, exists_eq_or_imp, mem_union, or_assoc]

theorem insert_eq_symmDiff {X : Finset V} {T : Finset (Finset V)} (hX : X ∉ T) :
    symmDiff {X} T = insert X T := by
  ext D
  simp only [mem_symmDiff, mem_singleton, mem_insert]
  constructor
  · rintro (⟨rfl, _⟩ | ⟨h, _⟩)
    · exact Or.inl rfl
    · exact Or.inr h
  · rintro (rfl | h)
    · exact Or.inl ⟨rfl, hX⟩
    · exact Or.inr ⟨h, fun e => hX (e ▸ h)⟩

/-- Sum of the excess over the half `X ∉ T` of an old cube whose tree `X`
disappears, based at an admitted point. -/
theorem half_sum (hw : ∀ i, 0 < w i) {y : V → ℕ}
    (hy' : y ∈ Ω G' L) {X : Finset V} (hX : X ∈ trees G L y a b)
    (ht : trees G' L y a b = (trees G L y a b).erase X)
    (hu : ∀ D ∈ (trees G L y a b).erase X, u ∉ D)
    (hv : ∀ D ∈ (trees G L y a b).erase X, v ∉ D) {i : V} (hiX : i ∈ X) :
    ∑ T ∈ ((trees G L y a b).erase X).powerset, excess G G' u v L w f a b (flip y a b T) ≤
      2 ^ (((trees G L y a b).erase X).card + 1) * pc G L w f i y a b -
        2 ^ ((trees G L y a b).erase X).card * (pc G L w f u y a b + pc G L w f v y a b) := by
  set κ := trees G L y a b with hκdef
  set R₀ := κ.erase X with hR₀
  set g : Finset (Finset V) → ℝ := fun T => f (flip y a b T) with hg
  have hκ : κ = insert X R₀ := (insert_erase hX).symm
  have hXR : X ∉ R₀ := notMem_erase X κ
  have hpu : pc G' L w f u y a b = 0 := pc_eq_zero_of_free (by rw [ht]; exact hu)
  have hpv : pc G' L w f v y a b = 0 := pc_eq_zero_of_free (by rw [ht]; exact hv)
  have hterm : ∀ T ∈ R₀.powerset, excess G G' u v L w f a b (flip y a b T) =
      2 * (cubeOp κ g w T - cubeOp R₀ g w T) ^ 2 -
        (pc G L w f u y a b + pc G L w f v y a b) := by
    intro T hT
    have hT' : T ⊆ trees G' L y a b := by rw [ht]; exact mem_powerset.mp hT
    have hTκ : T ⊆ κ := (mem_powerset.mp hT).trans (erase_subset X κ)
    rw [excess_of_mem w f (flip_mem hy' hT'), pairOp_flip_eq hTκ, pairOp_flip_eq hT',
      pc_flip u hT', pc_flip v hT', pc_flip u hTκ, pc_flip v hTκ, hpu, hpv, ht]
    ring
  have hdrop := drop_ineq hXR hiX
    (fun D hD hiD => trees_unique (show D ∈ κ by rw [hκ]; exact hD) hX hiD hiX)
    (fun D hD => mass_pos_of_mem hw (show D ∈ κ by rw [hκ]; exact hD)) g (w := w)
  rw [← hκ] at hdrop
  rw [sum_congr rfl hterm, sum_sub_distrib, sum_const, card_powerset, nsmul_eq_mul]
  have e : cubeCur κ g w i = pc G L w f i y a b := rfl
  rw [e] at hdrop
  push_cast
  linarith

theorem cube_frozen (h : OneEdge G G' u v) {y : V → ℕ} (hy' : y ∈ Ω G' L)
    (hu : ∀ D ∈ trees G L y a b, u ∉ D) (hv : ∀ D ∈ trees G L y a b, v ∉ D) :
    ∑ T ∈ (trees G L y a b).powerset, excess G G' u v L w f a b (flip y a b T) = 0 := by
  have ht := trees_frozen (x := y) (a := a) (b := b) (L := L) h hu hv
  refine sum_eq_zero fun T hT => ?_
  have hT' : T ⊆ trees G' L y a b := by rw [ht]; exact mem_powerset.mp hT
  refine excess_of_trees_eq w f (flip_mem hy' hT') ?_
  rw [trees_flip hT', trees_flip (mem_powerset.mp hT), ht]

theorem cube_half (h : OneEdge G G' u v) (hw : ∀ i, 0 < w i) {y : V → ℕ}
    (hy' : y ∈ Ω G' L) (hyu : y u = a ∨ y u = b) (hyv : y v = a ∨ y v = b)
    {X : Finset V} (hX : X ∈ trees G L y a b) (huX : u ∈ X)
    (hv : ∀ D ∈ trees G L y a b, v ∉ D) :
    ∑ T ∈ (trees G L y a b).powerset, excess G G' u v L w f a b (flip y a b T) ≤ 0 := by
  set κ := trees G L y a b with hκdef
  have ht := trees_half (L := L) h hyv hX huX hv
  have hne : y u ≠ y v := ((mem_Ω_iff_of_oneEdge h y).mp hy').2
  have hXR : X ∉ κ.erase X := notMem_erase X κ
  have hu' : ∀ D ∈ κ.erase X, u ∉ D := fun D hD huD =>
    (mem_erase.mp hD).1 (trees_unique (mem_erase.mp hD).2 hX huD huX)
  have hv' : ∀ D ∈ κ.erase X, v ∉ D := fun D hD => hv D (mem_erase.mp hD).2
  have hhalf := half_sum (f := f) hw hy' hX ht hu' hv' huX
  have hbad : ∀ T ∈ (κ.erase X).powerset,
      excess G G' u v L w f a b (flip y a b (insert X T)) =
        -(pc G L w f u y a b + pc G L w f v y a b) := by
    intro T hT
    have hTκ : insert X T ⊆ κ :=
      insert_subset hX ((mem_powerset.mp hT).trans (erase_subset X κ))
    have hz : flip y a b (insert X T) ∉ Ω G' L := by
      rw [mem_Ω_iff_of_oneEdge h, flip_at_mem hTκ hX huX, if_pos (mem_insert_self X T),
        flip_at_free hTκ hv, swap_eq_of_ne hyu hyv hne]
      exact fun h' => h'.2 rfl
    rw [excess_of_not_mem w f hz, pc_flip u hTκ, pc_flip v hTκ]
  rw [← insert_erase hX, sum_powerset_insert hXR, sum_congr rfl hbad, sum_const,
    card_powerset, nsmul_eq_mul]
  have hpv := pc_nonneg G L w f v y a b
  have h2 : (0 : ℝ) ≤ 2 ^ (κ.erase X).card := by positivity
  push_cast
  rw [pow_succ] at hhalf
  nlinarith [mul_nonneg h2 hpv]

theorem cube_cycle (h : OneEdge G G' u v) (hnadj : ¬ G.Adj u v) (hw : ∀ i, 0 < w i)
    {y : V → ℕ} (hy' : y ∈ Ω G' L) {X : Finset V} (hX : X ∈ trees G L y a b) (huX : u ∈ X) (hvX : v ∈ X) :
    ∑ T ∈ (trees G L y a b).powerset, excess G G' u v L w f a b (flip y a b T) ≤ 0 := by
  set κ := trees G L y a b with hκdef
  have hy : y ∈ Ω G L := ((mem_Ω_iff_of_oneEdge h y).mp hy').1
  have hne : y u ≠ y v := ((mem_Ω_iff_of_oneEdge h y).mp hy').2
  have ht := trees_cycle (L := L) (x := y) (a := a) (b := b) h hnadj hX huX hvX
  have hXR : X ∉ κ.erase X := notMem_erase X κ
  have hu' : ∀ D ∈ κ.erase X, u ∉ D := fun D hD huD =>
    (mem_erase.mp hD).1 (trees_unique (mem_erase.mp hD).2 hX huD huX)
  have hv' : ∀ D ∈ κ.erase X, v ∉ D := fun D hD hvD =>
    (mem_erase.mp hD).1 (trees_unique (mem_erase.mp hD).2 hX hvD hvX)
  -- the other half, based at `y' = flip y {X}`
  have hXs : ({X} : Finset (Finset V)) ⊆ κ := singleton_subset_iff.mpr hX
  set y' := flip y a b {X} with hy'def
  have htr : trees G L y' a b = κ := trees_flip hXs
  have hX' : X ∈ trees G L y' a b := by rw [htr]; exact hX
  have hy'u : y' u = Equiv.swap a b (y u) := by
    rw [hy'def, flip_at_mem hXs hX huX, if_pos (mem_singleton_self X)]
  have hy'v : y' v = Equiv.swap a b (y v) := by
    rw [hy'def, flip_at_mem hXs hX hvX, if_pos (mem_singleton_self X)]
  have hy'' : y' ∈ Ω G' L := by
    rw [mem_Ω_iff_of_oneEdge h]
    refine ⟨flip_mem hy hXs, ?_⟩
    rw [hy'u, hy'v]
    exact (Equiv.swap a b).injective.ne hne
  have ht' := trees_cycle (L := L) (x := y') (a := a) (b := b) h hnadj hX' huX hvX
  have hhalf1 := half_sum (f := f) hw hy' hX ht hu' hv' huX
  have hhalf2 := half_sum (f := f) hw hy'' hX' ht' (by rw [htr]; exact hu')
    (by rw [htr]; exact hv') hvX
  rw [htr, pc_flip u hXs, pc_flip v hXs] at hhalf2
  have hsecond : ∀ T ∈ (κ.erase X).powerset,
      excess G G' u v L w f a b (flip y a b (insert X T)) =
        excess G G' u v L w f a b (flip y' a b T) := by
    intro T hT
    have hTκ : T ⊆ κ := (mem_powerset.mp hT).trans (erase_subset X κ)
    have hXT : X ∉ T := fun e => hXR (mem_powerset.mp hT e)
    rw [hy'def, flip_flip hXs hTκ, insert_eq_symmDiff hXT]
  rw [← insert_erase hX, sum_powerset_insert hXR, sum_congr rfl hsecond]
  rw [pow_succ] at hhalf1 hhalf2
  linarith

end

end Potts.Toggle
