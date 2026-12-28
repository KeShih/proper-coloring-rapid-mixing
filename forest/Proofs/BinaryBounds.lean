import Targets.Counting

/-! A binary palette. We expand it only below a polynomial cutoff.
For larger palettes, counting all assignments gives the required relative error. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset
namespace Forest.Binary

def full (g : PaletteInput) : CountInput :=
  ⟨g.toNetwork, fun _ => range g.q, fun _ _ => 0⟩

theorem valid (g : PaletteInput) (hg : degMax g.graph ≤ g.q) : (full g).valid := by
  refine ⟨by simp [CountInput.factors, full], fun i => ?_⟩
  have h : (nbr g.graph i).card ≤ g.q :=
    (le_sup (f := fun v => (nbr g.graph v).card) (mem_univ i)).trans hg
  simpa [CountInput.effective, full] using (Nat.cast_le.mpr h : ((nbr g.graph i).card : ℚ) ≤ g.q)

/-- Reading a coloring as a list assignment preserves the weight even for an empty palette. -/
theorem full_Z (g : PaletteInput) : (full g).Z = ordinary.Z g := by
  symm
  change (∑ x : Coloring g.n g.q, (0 : ℚ) ^ mono g.graph x) =
    ∑ y ∈ Fintype.piFinset (full g).L, (full g).edgeWeight y
  refine sum_bij (fun x _ i => (x i).val) ?_ ?_ ?_ ?_
  · intro x _
    exact Fintype.mem_piFinset.mpr fun i => mem_range.mpr (x i).isLt
  · intro x _ x' _ he
    exact funext fun i => Fin.ext (congrFun he i)
  · intro y hy
    exact ⟨fun i => ⟨y i, mem_range.mp (Fintype.mem_piFinset.mp hy i)⟩, mem_univ _, rfl⟩
  · intro x _
    unfold mono
    rw [← prod_const, prod_filter]
    simp [CountInput.edgeWeight, CountInput.activeEdges, full, Fin.val_inj]

/-- The paper tests this inequality in binary before expanding any palette. -/
def big (g : PaletteInput) (η : ℚ) : Prop := 2 * ((edges g.graph).card : ℚ) < η * g.q

instance (g : PaletteInput) (η : ℚ) : Decidable (big g η) := by unfold big; infer_instance

/-- A size bound for preprocessing, including on auxiliary data with no promise. -/
def cutoff (n l : ℕ) : ℕ := 2 * (n * n) * l

/-- Recolor the second endpoint freely. The first endpoint remembers its original color. -/
private theorem collision {n q : ℕ} (u v : Fin n) (huv : u ≠ v) :
    ((univ : Finset (Coloring n q)).filter (fun x => x u = x v)).card * q ≤ q ^ n := by
  let S := (univ : Finset (Coloring n q)).filter (fun x => x u = x v)
  have h : (S ×ˢ (univ : Finset (Fin q))).card ≤ (univ : Finset (Coloring n q)).card := by
    refine card_le_card_of_injOn (fun x => Function.update x.1 v x.2) (fun _ _ => mem_univ _) ?_
    intro x hx y hy e
    have he : ∀ i, i ≠ v → x.1 i = y.1 i := fun i hi => by
      simpa [Function.update_of_ne hi] using congrFun e i
    refine Prod.ext (funext fun i => ?_) (by simpa using congrFun e v)
    by_cases hi : i = v
    · subst i
      rw [← (mem_filter.mp (mem_product.mp hx).1).2, ← (mem_filter.mp (mem_product.mp hy).1).2]
      exact he u huv
    · exact he i hi
  simpa [S, Coloring, Fintype.card_fun] using h

private theorem bad_bound (g : PaletteInput) :
    ((g.q : ℚ) ^ g.n - ordinary.Z g) * g.q ≤ ((edges g.graph).card : ℚ) * (g.q : ℚ) ^ g.n ∧
      0 ≤ (g.q : ℚ) ^ g.n - ordinary.Z g := by
  let U := (univ : Finset (Coloring g.n g.q))
  let C := U.filter (fun x => mono g.graph x = 0)
  let B := U \ C
  let S := fun e : Fin g.n × Fin g.n => U.filter (fun x => x e.1 = x e.2)
  have hc : ordinary.Z g = (C.card : ℚ) := by
    change (∑ x ∈ U, (0 : ℚ) ^ mono g.graph x) = _
    unfold C
    rw [← sum_boole]
    refine sum_congr rfl fun x _ => ?_
    by_cases h : mono g.graph x = 0
    · simp [h]
    · simp [h, zero_pow h]
  have cover : B ⊆ (edges g.graph).biUnion S := by
    intro x hx
    have hm : mono g.graph x ≠ 0 := fun h =>
      (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨mem_univ _, h⟩)
    obtain ⟨e, he⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hm)
    exact mem_biUnion.mpr ⟨e, (mem_filter.mp he).1, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp he).2⟩⟩
  have bound : B.card * g.q ≤ (edges g.graph).card * g.q ^ g.n := by
    calc
      _ ≤ (∑ e ∈ edges g.graph, (S e).card) * g.q :=
        Nat.mul_le_mul_right _ ((card_le_card cover).trans card_biUnion_le)
      _ = ∑ e ∈ edges g.graph, (S e).card * g.q := sum_mul _ _ _
      _ ≤ ∑ _e ∈ edges g.graph, g.q ^ g.n := sum_le_sum fun e he =>
        collision e.1 e.2 (mem_filter.mp he).2.1.ne
      _ = (edges g.graph).card * g.q ^ g.n := by rw [sum_const, smul_eq_mul]
  have cnt : B.card + C.card = g.q ^ g.n := by
    have h : B.card + C.card = U.card := card_sdiff_add_card_eq_card (filter_subset _ _)
    simpa [U, Coloring, Fintype.card_fun] using h
  have eq : (g.q : ℚ) ^ g.n - ordinary.Z g = B.card := by
    rw [hc, sub_eq_iff_eq_add']
    exact_mod_cast (show g.q ^ g.n = C.card + B.card by omega)
  rw [eq]
  exact ⟨by exact_mod_cast bound, Nat.cast_nonneg _⟩

theorem below (g : PaletteInput) {η : ℚ} (hη : unitError η) (h : ¬big g η) :
    g.q ≤ cutoff g.n ⌈1 / η⌉₊ := by
  have hm : (edges g.graph).card ≤ g.n * g.n := by simpa using card_le_univ (edges g.graph)
  have hn : ((edges g.graph).card : ℚ) ≤ g.n * g.n := by exact_mod_cast hm
  have ht := mul_le_mul_of_nonneg_left ((div_le_iff₀ hη.1).mp (Nat.le_ceil (1 / η)))
    (by positivity : 0 ≤ 2 * (g.n * g.n : ℚ))
  have hle : η * g.q ≤ 2 * ((edges g.graph).card : ℚ) := le_of_not_gt h
  have : (g.q : ℚ) ≤ 2 * (g.n * g.n : ℚ) * (⌈1 / η⌉₊ : ℚ) := by
    apply le_of_mul_le_mul_right _ hη.1
    linarith only [hn, ht, hle]
  unfold cutoff
  exact_mod_cast this

theorem q_pos {g : PaletteInput} {η : ℚ} (hη : unitError η) (h : big g η) :
    (0 : ℚ) < g.q := by
  unfold big at h
  exact pos_of_mul_pos_right (lt_of_le_of_lt (by positivity) h) hη.1.le

theorem large (g : PaletteInput) {η : ℚ} (hη : unitError η) (h : big g η) :
    0 < ordinary.Z g ∧ |(g.q : ℚ)^g.n - ordinary.Z g| ≤ η * ordinary.Z g := by
  have hq0 := q_pos hη h
  obtain ⟨h₀,h₁⟩ := hη
  unfold big at h
  obtain ⟨hb, hn⟩ := bad_bound g
  have hp : 0 < (g.q : ℚ)^g.n := pow_pos hq0 _
  have hd : 2 * ((g.q : ℚ)^g.n - ordinary.Z g) ≤ η * (g.q : ℚ)^g.n := by
    apply le_of_mul_le_mul_right _ hq0
    linarith [mul_lt_mul_of_pos_right h hp]
  rw [abs_of_nonneg hn]
  constructor
  · linarith [mul_lt_mul_of_pos_right h₁ hp]
  · linarith [mul_nonneg hn (sub_nonneg.mpr h₁.le)]

end Forest.Binary
