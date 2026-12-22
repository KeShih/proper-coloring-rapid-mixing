import Rising

/-!
# Tilting overlapping observations

Observation indices need not be independent and their supports need not be
disjoint. The perturbed coordinates are given the exact cost of a multiplier
whose minimum is 1 - α. All costs on untouched coordinates are unchanged,
including after feasible pinnings.
-/

open Finset Function Thermal
noncomputable section
namespace Rising.Shift
variable {X I : Type} [DecidableEq I] {μ : Mass X} {T : Finset X}
  {A : I → X → ℕ} {s b : Finset I} {k α : I → ℝ}

theorem Diag.on_subset (h : Diag μ T A s k) {v : Finset I} (hv : v ⊆ s) {r : I → ℝ}
    (hr : ∀ i ∈ v, k i = r i) : Diag μ T A v r := by
  intro u
  let w := fun i a => if i ∈ v then u i a else 0
  have el : (fun x => ∑ j ∈ s, w j (A j x)) = fun x => ∑ j ∈ v, u j (A j x) := by
    funext x
    rw [← sum_subset hv (f := fun j => w j (A j x)) (fun j _ hj => by simp [w,hj])]
    exact sum_congr rfl fun j hj => if_pos hj
  have er : (fun x => ∑ j ∈ s, k j * w j (A j x) ^ 2) =
      fun x => ∑ j ∈ v, r j * u j (A j x) ^ 2 := by
    funext x
    rw [← sum_subset hv (f := fun j => k j * w j (A j x)^2) (fun j _ hj => by simp [w,hj])]
    exact sum_congr rfl fun j hj => by simp [w,hj,hr j hj]
  exact el ▸ er ▸ h w

omit [DecidableEq I] in
theorem Diag.center (h : Diag μ T A s k) (hT : T.Nonempty) (u : I → ℕ → ℝ) :
    V μ T (fun x => ∑ i ∈ s, u i (A i x)) ≤
      ∑ i ∈ s, k i * V μ T (fun x => u i (A i x)) := by
  let m := fun i => E μ T (fun x => u i (A i x))
  let w := fun i a => u i a - m i
  have h₁ := h w
  have he (i : I) : V μ T (fun x => u i (A i x)) =
      E μ T (fun x => w i (A i x) ^ 2) := by
    rw [← shift hT _ _ (m i)]
    unfold V
    rw [E_sub, E_const _ _ hT]
    simp [w,m]
  have hv : V μ T (fun x => ∑ i ∈ s, w i (A i x)) =
      V μ T (fun x => ∑ i ∈ s, u i (A i x)) := by
    simp only [w,sum_sub_distrib]
    exact shift hT μ _ _
  rw [← hv]
  simp_rw [he]
  rw [weighted_mean]
  exact h₁

def price (k α : ℝ) := (1-α)*k / (1-α*k)

/-- The exact cost update applies even if some untouched costs are one. -/
theorem Hereditary.perturb (h : Hereditary μ T A s k)
    {w : I → ℕ → ℝ} (hp : ∀ i j, 0 < w i j)
    (hb : b ⊆ s) (hk : ∀ i ∈ b, 1 < k i)
    (ha : ∀ i ∈ b, α i < 1 ∧ α i * k i < 1)
    (hw : ∀ i ∈ b, ∀ x ∈ T, 1 - α i ≤ w i (A i x) ∧ w i (A i x) ≤ 1) :
    Hereditary (tilted μ A b w hp) T A s
      (fun i => if i ∈ b then price (k i) (α i) else k i) := by
  induction b using Finset.induction_on with
  | empty =>
    have he : tilted μ A ∅ w hp = μ := mass_ext fun x => by simp [tilted]
    simpa only [he,notMem_empty,if_false] using h
  | @insert i b hi ih =>
    obtain ⟨his,hbs⟩ := insert_subset_iff.mp hb
    have him : i ∈ insert i b := mem_insert_self _ _
    let v := fun j => if j ∈ b then price (k j) (α j) else k j
    have hvi : v i = k i := if_neg hi
    have h' : Hereditary (tilted μ A b w hp) T A s v :=
      ih hbs (fun j hj => hk j (mem_insert_of_mem hj))
        (fun j hj => ha j (mem_insert_of_mem hj))
        (fun j hj => hw j (mem_insert_of_mem hj))
    have hu : update v i (price (k i) (α i)) =
        fun j => if j ∈ insert i b then price (k j) (α j) else k j := by
      ext j
      by_cases hj : j = i
      · simp [hj]
      · simp [v,hj,update_of_ne]
    have he : tilted μ A (insert i b) w hp =
        change (tilted μ A b w hp) (fun x => w i (A i x)) (fun _ => hp _ _) :=
      mass_ext fun x => by simp only [tilted,change,prod_insert hi]; ring
    let r := (1-α i*k i) / ((1-α i)*k i)
    have hki := hk i him
    have hki' := one_pos.trans_le hki.le
    obtain ⟨hai,hak⟩ := ha i him
    have hw₀ := sub_pos.mpr hai
    have hr : 0 < r := div_pos (sub_pos.mpr hak) (mul_pos hw₀ hki')
    have hr' : r ≤ 1 - ((v i - 1)/v i)/(1-α i) := by
      rw [hvi]
      unfold r
      apply le_of_eq
      field_simp
      ring
    have hp' : price (k i) (α i) = 1 / r := by rw [one_div]; exact (inv_div _ _).symm
    rw [he,← hu,hp']
    exact h'.step his (hvi.symm ▸ hki) hw₀ hr hr' _ (hw i him) (fun _ _ e => congrArg _ e)

/-- All visible variance prices persist, even when the hidden tilted
observations share sites. -/
theorem perturb_visible (h : Hereditary μ T A s k) {w : I → ℕ → ℝ}
    (hp : ∀ i j, 0 < w i j) (hb : b ⊆ s) (hk : ∀ i ∈ b, 1 < k i)
    (ha : ∀ i ∈ b, α i < 1 ∧ α i * k i < 1)
    (hw : ∀ i ∈ b, ∀ x ∈ T, 1 - α i ≤ w i (A i x) ∧ w i (A i x) ≤ 1)
    {v : Finset I} (hv : v ⊆ s) (hd : Disjoint v b)
    {p : Finset I} (hp' : p ⊆ s) {x : X} (hx : x ∈ T) (u : I → ℕ → ℝ) :
    let ν := tilted μ A b w hp
    let U := restrict T A p x
    V ν U (fun y => ∑ i ∈ v, u i (A i y)) ≤
      ∑ i ∈ v, k i * V ν U (fun y => u i (A i y)) := by
  have hstep := h.perturb hp hb hk ha hw p hp' x hx
  have hsub : Diag (tilted μ A b w hp) (restrict T A p x) A v k :=
    hstep.on_subset hv fun i hi => if_neg (disjoint_left.mp hd hi)
  exact hsub.center ⟨x,mem_filter.mpr ⟨hx,fun _ _ => rfl⟩⟩ u

end Rising.Shift
end

