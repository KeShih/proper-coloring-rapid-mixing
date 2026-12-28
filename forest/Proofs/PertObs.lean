import Targets.Observations
import Proofs.PertTilt

/-! The variance bound for local observations under an arbitrary pinning. Pinned sites
have palettes with a single color. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset
namespace Forest.Pert

variable {n q : ℕ}

theorem weight_nn {A : ListModel n q} (hA : A.data) (x : Coloring n q) : 0 ≤ A.weight x := by
  refine mul_nonneg (prod_nonneg fun i _ => ?_) (prod_nonneg fun e he => ?_)
  · split_ifs with h
    · exact ((hA.1 i).2 _ h).1.le
    · exact le_rfl
  · split_ifs
    · exact (hA.2 _ _ (mem_filter.mp he).2.2).2.1
    · exact zero_le_one

theorem weight_mem {A : ListModel n q} {x : Coloring n q} (h : A.weight x ≠ 0) (i : Fin n) :
    x i ∈ A.palette i := by
  by_contra hi
  exact h (mul_eq_zero_of_left (prod_eq_zero (mem_univ i) (if_neg hi)) _)

/-- Any finite family of observations. The scopes may contain inactive sites. -/
theorem obs (hNL : Forest.NonlinearGeneral) {A : ListModel n q} (hA : A.valid)
    {ι : Type} [Fintype ι] (T : ι → Finset (Fin n)) (t c : ι → ℝ) (u : ι → Weight n q)
    (ht : ∀ j, 0 < t j)
    (hcap : ∀ i, A.active i → (∑ j, if i ∈ T j then t j else 0) ≤ A.spare i)
    (hc0 : ∀ j, 0 ≤ c j)
    (hc : ∀ j, ((T j).filter A.active).Nonempty → A.price ((T j).filter A.active) ≤ c j)
    (hu : ∀ j x y, (∀ i ∈ T j, x i = y i) → u j x = u j y) :
    vr A.weight (fun x => ∑ j, u j x) ≤ ∑ j, c j / t j * vr A.weight (u j) := by
  have hnn := weight_nn hA.1
  have hpos := hA.2.1
  obtain ⟨x₀, hx₀⟩ : ∃ x, A.weight x ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hpos.ne' (sum_eq_zero fun x _ => hc x)
  let mrg : Coloring n q → Coloring n q := fun x i => if A.active i then x i else x₀ i
  have hmrg : ∀ x, A.weight x ≠ 0 → mrg x = x := by
    intro x hx
    funext i
    simp only [mrg]
    split_ifs with hi
    · rfl
    · exact card_le_one.mp (not_lt.mp hi) _ (weight_mem hx₀ i) _ (weight_mem hx i)
  let good : ι → Prop := fun j => ((T j).filter A.active).Nonempty
  let e : Fin (Fintype.card {j // good j}) ≃ {j // good j} := (Fintype.equivFin _).symm
  let O : Readings n q :=
    { m := Fintype.card {j // good j}
      S := fun a => (T (e a)).filter A.active
      t := fun a => t (e a)
      u := fun a x => u (e a) (mrg x) }
  have hsub : ∀ f : ι → ℝ, ∑ a, f (e a) = ∑ j ∈ univ.filter good, f j := by
    intro f
    rw [Equiv.sum_comp e (fun j : {j // good j} => f j)]
    exact (sum_subtype _ (fun j => by simp) f).symm
  have hO : O.admissible A := by
    refine ⟨fun a => ⟨(e a).2, fun i hi => (mem_filter.mp hi).2, ht _, fun x y hxy => ?_⟩,
      fun i hi => ?_⟩
    · refine hu _ _ _ fun i hi => ?_
      simp only [mrg]
      split_ifs with h
      · exact hxy i (mem_filter.mpr ⟨hi, h⟩)
      · rfl
    · refine le_trans ?_ (hcap i hi)
      have h1 : ∀ a, (if i ∈ O.S a then O.t a else 0) =
          (fun j => if i ∈ T j then t j else 0) (e a) := fun a => by
        simp only [O, mem_filter, hi, and_true]
      rw [sum_congr rfl fun a _ => h1 a]
      refine (hsub fun j => if i ∈ T j then t j else 0).trans_le ?_
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun j _ _ => by
        split_ifs; exacts [(ht j).le, le_rfl]
  have key := hNL n q A hA O hO ∅ (by simp) (fun _ => 0) (fun v w _ _ j _ => by simp)
  unfold Readings.cost at key
  rw [var_eq hnn, div_le_iff₀ hpos, sum_mul] at key
  have h2 : vr A.weight (O.replace ∅ fun _ => 0) = vr A.weight (fun x => ∑ j, u j x) := by
    rw [← vr_add_const hnn _ (∑ j ∈ univ.filter fun j => ¬ good j, u j x₀)]
    refine vr_congr fun x hx => ?_
    simp only [Readings.replace, zero_add, sdiff_empty]
    rw [← sum_filter_add_sum_filter_not univ good (fun j => u j x), ← hsub]
    congr 1
    · exact sum_congr rfl fun a _ => by simp only [O, hmrg x hx]
    · refine sum_congr rfl fun j hj => hu _ _ _ fun i hi => ?_
      have hj' := (mem_filter.mp hj).2
      have : ¬ A.active i := fun h => hj' ⟨i, mem_filter.mpr ⟨hi, h⟩⟩
      exact card_le_one.mp (not_lt.mp this) _ (weight_mem hx₀ i) _ (weight_mem hx i)
  rw [h2] at key
  refine key.trans ?_
  have h3 : ∀ a, A.price (O.S a) / O.t a * var A.weight (O.u a) * mass A.weight ≤
      (fun j => c j / t j * vr A.weight (u j)) (e a) := by
    intro a
    have h4 : var A.weight (O.u a) * mass A.weight = vr A.weight (u (e a)) := by
      rw [var_eq hnn, div_mul_cancel₀ _ hpos.ne']
      exact vr_congr fun x hx => by simp only [O, hmrg x hx]
    rw [mul_assoc, h4]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (hc _ (e a).2) (ht _).le) (vr_nn hnn _)
  refine (sum_le_sum fun a _ => h3 a).trans ?_
  refine (hsub fun j => c j / t j * vr A.weight (u j)).trans_le ?_
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun j _ _ =>
    mul_nonneg (div_nonneg (hc0 j) (ht j).le) (vr_nn hnn _)

/-- Pinned sites keep one color. -/
def pinM (A : ListModel n q) (U : Finset (Fin n)) (x : Coloring n q) : ListModel n q :=
  { A with palette := fun i => if i ∈ U then A.palette i else {x i} }

theorem pinM_weight {A : ListModel n q} (U : Finset (Fin n)) {x : Coloring n q}
    (hx : A.weight x ≠ 0) : (pinM A U x).weight = pin A.weight U x := by
  funext y
  unfold pin
  split_ifs with hy
  · unfold ListModel.weight
    refine congrArg₂ _ (prod_congr rfl fun i _ => ?_) rfl
    by_cases hi : i ∈ U
    · simp [pinM, hi]
    · simp [pinM, hi, hy i hi, weight_mem hx i]
  · simp only [agreeOff, not_forall] at hy
    obtain ⟨i, hi, hne⟩ := hy
    exact mul_eq_zero_of_left (prod_eq_zero (mem_univ i) (by simp [pinM, hi, hne])) _

theorem pin_nn {W : Weight n q} (hW : ∀ x, 0 ≤ W x) (U : Finset (Fin n)) (x y : Coloring n q) :
    0 ≤ pin W U x y := by unfold pin; split_ifs; exacts [hW y, le_rfl]

theorem pin_mass {W : Weight n q} (hW : ∀ x, 0 ≤ W x) (U : Finset (Fin n)) {x : Coloring n q}
    (hx : 0 < W x) : 0 < mass (pin W U x) :=
  sum_pos' (fun y _ => pin_nn hW U x y) ⟨x, mem_univ x, by
    rw [pin, if_pos (show agreeOff U x x from fun _ _ => rfl)]; exact hx⟩

theorem base (hNL : Forest.NonlinearGeneral) {A : ListModel n q} (hA : A.data)
    {ι : Type} [Fintype ι] (T : ι → Finset (Fin n)) (t c : ι → ℝ) (u : ι → Weight n q)
    (ht : ∀ j, 0 < t j) (hcap : ∀ i, (∑ j, if i ∈ T j then t j else 0) ≤ A.spare i)
    (hc0 : ∀ j, 0 ≤ c j) (hc1 : ∀ j, ∀ i ∈ T j, A.activity i ≤ c j)
    (hc2 : ∀ j, 1 < (T j).card → ((T j).card : ℝ) * A.unionSize (T j) ≤ c j)
    (hu : ∀ j x y, (∀ i ∈ T j, x i = y i) → u j x = u j y)
    (U : Finset (Fin n)) {x : Coloring n q} (hx : 0 < A.weight x) :
    vr (pin A.weight U x) (fun y => ∑ j, u j y) ≤
      ∑ j, c j / t j * vr (pin A.weight U x) (u j) := by
  rw [← pinM_weight U hx.ne']
  have hact : ∀ i, (pinM A U x).active i → i ∈ U := by
    intro i hi
    by_contra h
    simp [ListModel.active, pinM, h] at hi
  have hpal : ∀ i, (pinM A U x).palette i ⊆ A.palette i := by
    intro i
    simp only [pinM]
    split_ifs
    · rfl
    · exact singleton_subset_iff.mpr (weight_mem hx.ne' i)
  have hac : ∀ i ∈ U, (pinM A U x).activity i = A.activity i := by
    intro i hi
    simp [ListModel.activity, pinM, hi]
  have hsp : ∀ i ∈ U, (pinM A U x).spare i = A.spare i := by
    intro i hi
    unfold ListModel.spare
    rw [hac i hi]; rfl
  refine obs hNL (A := pinM A U x) ⟨⟨fun i => ⟨?_, fun a ha => (hA.1 i).2 a (hpal i ha)⟩, fun i j h => hA.2 i j h⟩, ?_, ?_⟩ T t c u ht
    (fun i hi => ?_) hc0 (fun j hj => ?_) hu
  · simp only [pinM]
    split_ifs
    · exact (hA.1 i).1
    · exact singleton_nonempty _
  · rw [pinM_weight U hx.ne']; exact pin_mass (weight_nn hA) U hx
  · intro i hi
    rw [hsp i (hact i hi)]
    exact (sum_nonneg fun j _ => by split_ifs; exacts [(ht j).le, le_rfl]).trans (hcap i)
  · rw [hsp i (hact i hi)]; exact hcap i
  · set S := (T j).filter (pinM A U x).active with hS
    have hST : S ⊆ T j := filter_subset _ _
    unfold ListModel.price
    split_ifs with h1
    · obtain ⟨i, hi⟩ := card_eq_one.mp h1
      have him : i ∈ S := by rw [hi]; exact mem_singleton_self i
      rw [hi, sum_singleton, hac i (hact i (mem_filter.mp him).2)]
      exact hc1 j i (hST him)
    · have h2 : 1 < S.card := by
        have := card_pos.mpr hj; omega
      refine le_trans ?_ (hc2 j (h2.trans_le (card_le_card hST)))
      have h3 : (pinM A U x).unionSize S ≤ A.unionSize (T j) := card_le_card fun a ha => by
        obtain ⟨i, hi, ha⟩ := mem_biUnion.mp ha
        exact mem_biUnion.mpr ⟨i, hST hi, hpal i ha⟩
      have h4 : min S.card ((pinM A U x).unionSize S - 1) ≤ (T j).card :=
        (min_le_left _ _).trans (card_le_card hST)
      rw [mul_comm]
      exact_mod_cast Nat.mul_le_mul h4 h3

end Forest.Pert
